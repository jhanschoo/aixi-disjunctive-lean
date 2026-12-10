#!/usr/bin/env python3
"""Interactive & CLI bootstrap for collaborators using Claude Code, Codex CLI, or Antigravity.

Features:
1. Detects system RAM & CPU cores and configures safe Lean concurrency limits (`max_lean_workers`,
   ~4–8 GiB RAM per Lean + Mathlib + KolmogorovMathlib process).
2. Creates or syncs the isolated External Verifier Vault (`~/.local/share/aixi-disjunctive-verifier/`
   with `frozen-judge/` and `mcp_verifier.py` exposing `aixi-verifier-mcp`).
3. Generates gitignored machine-local configs:
   - `AGENTS.local.md` (read by Codex, Claude Code, and Antigravity)
   - `.mcp.json` (Claude Code `lean-lsp` + `aixi-verifier-mcp`)
   - `.codex/config.toml` (OpenAI Codex CLI `multi_agent`, thread caps, custom agents, and MCPs)
   - `GEMINI.md` (if using Antigravity and not already present)
4. Prompts the collaborator for autoformalization session options (harness, native multi-agent team
   vs. prover+critic vs. solo sprint, target track/lemmas, and verification gate) and prints a
   ready-to-run launch command + kickoff prompt.

Examples:
  python3 scripts/setup_collaborator.py
  python3 scripts/setup_collaborator.py --plan-only
  python3 scripts/setup_collaborator.py --non-interactive --harness claude --max-lean-workers 2
"""

from __future__ import annotations

import argparse
import json
import os
import platform
import shutil
import stat
import subprocess
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
DEFAULT_VAULT = Path.home() / ".local" / "share" / "aixi-disjunctive-verifier"
ELAN_BIN_DEFAULT = Path.home() / ".elan" / "bin"

FROZEN_REL_LOCK = (
    "AixiDisjunctive/Spec",
    "AixiDisjunctive/Spec.lean",
    "AixiDisjunctive/Challenge.lean",
    "vendor/uai-lean",
    "comparator.json",
    "lakefile.toml",
    "lake-manifest.json",
    "lean-toolchain",
)

MCP_VERIFIER_TEMPLATE = r'''#!/usr/bin/env python3
"""Isolated External Verifier MCP Server (`aixi-verifier-mcp`) for `aixi-disjunctive-lean`.

Exposes 5 tools over stdio JSON-RPC 2.0 (supporting both newline-delimited JSON-RPC and
Content-Length framing):
  - get_formalization_status
  - verify_lemma_module
  - submit_challenge_solution
  - post_wiki_idea
  - post_conference_entry
"""

from __future__ import annotations

import datetime as dt
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

VAULT_DIR = Path(__file__).resolve().parent
FROZEN_JUDGE = VAULT_DIR / "frozen-judge"
DEFAULT_REPO = Path(__DEFAULT_REPO_REPR__)
ELAN_BIN = os.environ.get("ELAN_BIN", str(Path.home() / ".elan" / "bin"))

TOOLS = [
    {
        "name": "get_formalization_status",
        "description": "Return current AIXI disjunctive wiki status, remaining sorry lemmas, and verified helper modules.",
        "inputSchema": {"type": "object", "properties": {}, "additionalProperties": False},
    },
    {
        "name": "verify_lemma_module",
        "description": "Independently verify a standalone Lean helper module against frozen AixiDisjunctive.Spec (0 sorry, standard axioms only) and publish to wiki/lean/.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "source_path": {"type": "string", "description": "Absolute path to candidate .lean file"},
                "target_wiki_name": {"type": "string", "description": "Alphanumeric module name under wiki/lean/"},
                "summary": {"type": "string", "description": "Short summary of proved lemmas"},
            },
            "required": ["source_path", "target_wiki_name", "summary"],
        },
    },
    {
        "name": "submit_challenge_solution",
        "description": "Submit AixiDisjunctive/Decomposition.lean and Solution.lean from a workspace to the isolated frozen judge (runs lake comparator when progress_only is false).",
        "inputSchema": {
            "type": "object",
            "properties": {
                "solution_repo": {"type": "string", "description": "Absolute path to candidate repository/worktree"},
                "summary": {"type": "string", "description": "Short summary of verified progress or complete proof"},
                "progress_only": {
                    "type": "boolean",
                    "description": "If true, checks Decomposition builds with strictly fewer sorrys; if false (default), runs full lake comparator gate.",
                },
            },
            "required": ["solution_repo", "summary"],
        },
    },
    {
        "name": "post_wiki_idea",
        "description": "Record a reviewed verified, promising, or dead-end note in wiki/ideas/.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "category": {"type": "string", "enum": ["verified", "promising", "dead-end"]},
                "slug": {"type": "string", "description": "Lowercase hyphenated filename slug"},
                "title": {"type": "string"},
                "content": {"type": "string"},
            },
            "required": ["category", "slug", "title", "content"],
        },
    },
    {
        "name": "post_conference_entry",
        "description": "Post a threaded conference proposal, critique, endorsement, proof-plan, or dead-end-alert to wiki/conferences/.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "session_id": {"type": "string"},
                "team": {"type": "string"},
                "role_type": {
                    "type": "string",
                    "enum": ["proposal", "critique", "endorsement", "proof-plan", "dead-end-alert"],
                },
                "reply_to": {"type": "string", "description": "Required for non-opening posts, e.g. 'Post #1'"},
                "body": {"type": "string"},
            },
            "required": ["session_id", "team", "role_type", "body"],
        },
    },
]


def _env() -> dict[str, str]:
    e = os.environ.copy()
    e["PATH"] = f"{ELAN_BIN}:{e.get('PATH', '')}"
    return e


def _link_or_copy_tree(src: Path, dst: Path) -> None:
    if src.stat().st_dev == dst.parent.stat().st_dev:
        res = subprocess.run(["cp", "-al", str(src), str(dst)], capture_output=True, text=True)
        if res.returncode == 0:
            return
        shutil.rmtree(dst, ignore_errors=True)
    shutil.copytree(src, dst, symlinks=True)


def _stage_judge_sandbox(need_bwrap: bool = True) -> Path:
    tmp = Path(tempfile.mkdtemp(prefix=".aixi_judge_", dir=str(VAULT_DIR)))
    for item in FROZEN_JUDGE.iterdir():
        if item.name in (".git", ".lake"):
            continue
        dst = tmp / item.name
        if item.is_dir():
            shutil.copytree(item, dst)
        else:
            shutil.copy2(item, dst)
    (tmp / ".lake").mkdir(parents=True, exist_ok=True)
    if (FROZEN_JUDGE / ".lake" / "config").is_dir():
        shutil.copytree(FROZEN_JUDGE / ".lake" / "config", tmp / ".lake" / "config")
    if (FROZEN_JUDGE / ".lake" / "packages").exists():
        if need_bwrap:
            _link_or_copy_tree(FROZEN_JUDGE / ".lake" / "packages", tmp / ".lake" / "packages")
        else:
            os.symlink((FROZEN_JUDGE / ".lake" / "packages").resolve(), tmp / ".lake" / "packages")
    if (FROZEN_JUDGE / ".lake" / "build").exists():
        _link_or_copy_tree(FROZEN_JUDGE / ".lake" / "build", tmp / ".lake" / "build")
    return tmp


def _append_history(repo: Path, line: str) -> None:
    hist = repo / "wiki" / "history.md"
    hist.parent.mkdir(parents=True, exist_ok=True)
    ts = dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%d %H:%M UTC")
    with open(hist, "a", encoding="utf-8") as f:
        f.write(f"- [{ts}] {line}\n")


def _purge_candidate_build_artifacts(tmp: Path) -> None:
    """Unlink prebuilt candidate .olean/.ilean/.trace/.c/.o artifacts inherited via cp -al from
    FROZEN_JUDGE/.lake/build so `lake build` compiles the staged candidate sources into fresh
    inodes without reading stale .olean files or mutating FROZEN_JUDGE hardlinks."""
    for sub in (("lib", "lean"), ("ir",)):
        base = tmp.joinpath(".lake", "build", *sub)
        if not base.is_dir():
            continue
        for root_file in base.glob("AixiDisjunctive.*"):
            if root_file.is_file() or root_file.is_symlink():
                root_file.unlink()
        pkg_dir = base / "AixiDisjunctive"
        if not pkg_dir.is_dir():
            continue
        for stem in ("Decomposition", "Solution"):
            for f in pkg_dir.glob(f"{stem}.*"):
                if f.is_file() or f.is_symlink():
                    f.unlink()
        proofs_dir = pkg_dir / "Proofs"
        if proofs_dir.is_symlink():
            proofs_dir.unlink()
        elif proofs_dir.is_dir():
            shutil.rmtree(proofs_dir)


def _sync_best_snapshot(tmp: Path, st: dict, comparator_passed: bool) -> None:
    best_dir = DEFAULT_REPO / "wiki" / "best"
    best_dir.mkdir(parents=True, exist_ok=True)
    shutil.copy2(tmp / "AixiDisjunctive" / "Decomposition.lean", best_dir / "Decomposition.lean")
    shutil.copy2(tmp / "AixiDisjunctive" / "Solution.lean", best_dir / "Solution.lean")
    cand_proofs = tmp / "AixiDisjunctive" / "Proofs"
    best_proofs = best_dir / "Proofs"
    if best_proofs.exists():
        shutil.rmtree(best_proofs)
    if cand_proofs.is_dir():
        shutil.copytree(cand_proofs, best_proofs)
    best_payload = {
        "remaining_sorry_count": st["remaining_sorry_count"],
        "remaining_sorry_declarations": st["remaining_sorry_declarations"],
        "comparator_passed": comparator_passed,
    }
    (best_dir / "STATUS.json").write_text(json.dumps(best_payload, indent=2) + "\n", encoding="utf-8")


def tool_get_formalization_status() -> dict:
    trusted_script = FROZEN_JUDGE / "scripts" / "verify_local.py"
    repo_script = DEFAULT_REPO / "scripts" / "verify_local.py"
    if not repo_script.is_file():
        return {"error": f"Missing {repo_script}"}
    if hashlib.sha256(repo_script.read_bytes()).digest() != hashlib.sha256(trusted_script.read_bytes()).digest():
        return {"error": "Integrity check failed: workspace scripts/verify_local.py differs from frozen-judge"}
    proc = subprocess.run(
        [sys.executable, str(repo_script), "--status"],
        cwd=str(DEFAULT_REPO),
        env=_env(),
        capture_output=True,
        text=True,
        timeout=300,
    )
    if proc.returncode != 0:
        return {"error": (proc.stderr or proc.stdout).strip()}
    status = json.loads(proc.stdout)
    lean_dir = DEFAULT_REPO / "wiki" / "lean"
    mods = sorted(p.name for p in lean_dir.glob("*.lean")) if lean_dir.is_dir() else []
    best_path = DEFAULT_REPO / "wiki" / "best" / "STATUS.json"
    best = json.loads(best_path.read_text(encoding="utf-8")) if best_path.is_file() else {}
    return {"status": status, "verified_modules": mods, "best_status": best}


def tool_verify_lemma_module(args: dict) -> dict:
    src = Path(args["source_path"]).resolve()
    name = args["target_wiki_name"].strip()
    summary = args["summary"].strip()
    if not re.fullmatch(r"[A-Za-z0-9_]+", name):
        return {"accepted": False, "error": f"Invalid target_wiki_name: {name!r}"}
    if not src.is_file():
        return {"accepted": False, "error": f"source_path not found: {src}"}

    tmp = _stage_judge_sandbox(need_bwrap=False)
    try:
        cand = tmp / "wiki" / "lean" / f"{name}.lean"
        cand.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src, cand)
        proc = subprocess.run(
            [sys.executable, str(tmp / "scripts" / "verify_local.py"), "--check-module", str(cand)],
            cwd=str(tmp),
            env=_env(),
            capture_output=True,
            text=True,
            timeout=300,
        )
        if proc.returncode != 0:
            return {"accepted": False, "diagnostics": (proc.stderr or proc.stdout).strip()}
    finally:
        shutil.rmtree(tmp, ignore_errors=True)

    dst = DEFAULT_REPO / "wiki" / "lean" / f"{name}.lean"
    dst.parent.mkdir(parents=True, exist_ok=True)
    if src != dst.resolve():
        shutil.copy2(src, dst)
    _append_history(DEFAULT_REPO, f"Verified module `wiki/lean/{name}.lean`: {summary}")
    return {"accepted": True, "module": f"wiki/lean/{name}.lean", "summary": summary}


def tool_submit_challenge_solution(args: dict) -> dict:
    sol_repo = Path(args["solution_repo"]).resolve()
    summary = args["summary"].strip()
    progress_only = bool(args.get("progress_only", False))
    if not sol_repo.is_dir():
        return {"accepted": False, "error": f"solution_repo not found: {sol_repo}"}

    tmp = _stage_judge_sandbox(need_bwrap=not progress_only)
    try:
        for rel in ("AixiDisjunctive/Decomposition.lean", "AixiDisjunctive/Solution.lean"):
            cand = sol_repo / rel
            if not cand.is_file():
                return {"accepted": False, "error": f"Missing {rel} in {sol_repo}"}
            dst = tmp / rel
            os.chmod(dst, 0o644)
            shutil.copy2(cand, dst)
        for opt_dir in ("AixiDisjunctive/Proofs", "wiki/lean"):
            sdir = sol_repo / opt_dir
            if sdir.is_dir():
                ddir = tmp / opt_dir
                if ddir.exists():
                    shutil.rmtree(ddir)
                shutil.copytree(sdir, ddir)

        _purge_candidate_build_artifacts(tmp)
        build_proc = subprocess.run(
            ["lake", "build", "AixiDisjunctive.Decomposition", "AixiDisjunctive.Solution"],
            cwd=str(tmp),
            env=_env(),
            capture_output=True,
            text=True,
            timeout=600,
        )
        if build_proc.returncode != 0:
            return {
                "accepted": False,
                "comparator_passed": False,
                "diagnostics": (build_proc.stderr or build_proc.stdout).strip()[-4000:],
            }

        st_proc = subprocess.run(
            [sys.executable, str(tmp / "scripts" / "verify_local.py"), "--status"],
            cwd=str(tmp),
            env=_env(),
            capture_output=True,
            text=True,
            timeout=300,
        )
        if st_proc.returncode != 0:
            return {"accepted": False, "comparator_passed": False, "diagnostics": (st_proc.stderr or st_proc.stdout).strip()}
        st = json.loads(st_proc.stdout)

        if progress_only:
            best_file = DEFAULT_REPO / "wiki" / "best" / "STATUS.json"
            prev_best = 999999
            if best_file.is_file():
                prev_best = json.loads(best_file.read_text(encoding="utf-8")).get("remaining_sorry_count", 999999)
            improved = st["remaining_sorry_count"] <= prev_best
            if improved:
                _sync_best_snapshot(tmp, st, comparator_passed=False)
                _append_history(DEFAULT_REPO, f"Progress checkpoint ({st['remaining_sorry_count']} sorrys remaining): {summary}")
            return {"accepted": improved, "progress_only": True, "status": st}

        comp_proc = subprocess.run(
            ["lake", "comparator", "--config", "comparator.json"],
            cwd=str(tmp),
            env=_env(),
            capture_output=True,
            text=True,
            timeout=600,
        )
        passed = comp_proc.returncode == 0 and st["remaining_sorry_count"] == 0
        if passed:
            _sync_best_snapshot(tmp, st, comparator_passed=True)
            _append_history(DEFAULT_REPO, f"CHALLENGE SOLVED (`lake comparator` passed): {summary}")
        return {
            "accepted": passed,
            "comparator_passed": passed,
            "status": st,
            "comparator_output": (comp_proc.stdout + "\n" + comp_proc.stderr).strip()[-4000:],
        }
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def tool_post_wiki_idea(args: dict) -> dict:
    cat = args["category"]
    slug = re.sub(r"[^a-z0-9-]+", "-", args["slug"].lower()).strip("-")
    title = args["title"].strip()
    content = args["content"].strip()
    if cat not in ("verified", "promising", "dead-end") or not slug:
        return {"accepted": False, "error": "Invalid category or slug"}
    path = DEFAULT_REPO / "wiki" / "ideas" / cat / f"{slug}.md"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(f"# {title}\n\n- **Category:** `{cat}`\n\n{content}\n", encoding="utf-8")
    _append_history(DEFAULT_REPO, f"Posted `{cat}` note `wiki/ideas/{cat}/{slug}.md`: {title}")
    return {"accepted": True, "path": str(path.relative_to(DEFAULT_REPO))}


def tool_post_conference_entry(args: dict) -> dict:
    sid = re.sub(r"[^A-Za-z0-9_-]+", "-", args["session_id"]).strip("-")
    team = args["team"].strip()
    rtype = args["role_type"].strip()
    reply_to = (args.get("reply_to") or "").strip()
    body = args["body"].strip()
    cpath = DEFAULT_REPO / "wiki" / "conferences" / f"{sid}.md"
    cpath.parent.mkdir(parents=True, exist_ok=True)
    existing = cpath.read_text(encoding="utf-8") if cpath.is_file() else f"# Conference {sid}\n"
    post_num = len(re.findall(r"(?m)^## Post #\d+", existing)) + 1
    if post_num > 1 and not reply_to:
        return {"accepted": False, "error": "reply_to is required for non-opening conference posts"}
    hdr_reply = f" (reply to {reply_to})" if reply_to else " (opening)"
    entry = f"\n## Post #{post_num} — `{team}` · `{rtype}`{hdr_reply}\n{body}\n"
    cpath.write_text(existing.rstrip() + "\n" + entry, encoding="utf-8")
    return {"accepted": True, "post_number": post_num, "path": str(cpath.relative_to(DEFAULT_REPO))}


def handle_request(req: dict) -> dict | None:
    method = req.get("method")
    req_id = req.get("id")
    params = req.get("params") or {}

    if req_id is None:
        return None
    if method == "initialize":
        return {
            "jsonrpc": "2.0",
            "id": req_id,
            "result": {
                "protocolVersion": params.get("protocolVersion", "2024-11-05"),
                "capabilities": {"tools": {}},
                "serverInfo": {"name": "aixi-verifier-mcp", "version": "1.0.0"},
            },
        }
    if method == "ping":
        return {"jsonrpc": "2.0", "id": req_id, "result": {}}
    if method == "tools/list":
        return {"jsonrpc": "2.0", "id": req_id, "result": {"tools": TOOLS}}
    if method == "tools/call":
        tname = params.get("name")
        targs = params.get("arguments") or {}
        try:
            if tname == "get_formalization_status":
                res = tool_get_formalization_status()
            elif tname == "verify_lemma_module":
                res = tool_verify_lemma_module(targs)
            elif tname == "submit_challenge_solution":
                res = tool_submit_challenge_solution(targs)
            elif tname == "post_wiki_idea":
                res = tool_post_wiki_idea(targs)
            elif tname == "post_conference_entry":
                res = tool_post_conference_entry(targs)
            else:
                return {"jsonrpc": "2.0", "id": req_id, "error": {"code": -32601, "message": f"Unknown tool: {tname}"}}
            return {
                "jsonrpc": "2.0",
                "id": req_id,
                "result": {"content": [{"type": "text", "text": json.dumps(res)}]},
            }
        except Exception as exc:  # noqa: BLE001
            return {
                "jsonrpc": "2.0",
                "id": req_id,
                "result": {"content": [{"type": "text", "text": json.dumps({"accepted": False, "error": str(exc)})}], "isError": True},
            }
    return {"jsonrpc": "2.0", "id": req_id, "error": {"code": -32601, "message": f"Method not found: {method}"}}


def main() -> int:
    stdin = sys.stdin.buffer
    stdout = sys.stdout.buffer
    while True:
        first = stdin.readline()
        if not first:
            break
        stripped = first.strip()
        if not stripped:
            continue
        if stripped.lower().startswith(b"content-length:"):
            length = int(stripped.split(b":", 1)[1].strip())
            while True:
                hdr = stdin.readline()
                if not hdr or hdr in (b"\r\n", b"\n"):
                    break
            body = stdin.read(length)
            req = json.loads(body.decode("utf-8"))
            resp = handle_request(req)
            if resp is not None:
                raw = json.dumps(resp).encode("utf-8")
                stdout.write(f"Content-Length: {len(raw)}\r\n\r\n".encode("ascii") + raw)
                stdout.flush()
        else:
            req = json.loads(stripped.decode("utf-8"))
            resp = handle_request(req)
            if resp is not None:
                stdout.write((json.dumps(resp) + "\n").encode("utf-8"))
                stdout.flush()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
'''


def detect_ram_gib() -> int:
    try:
        if hasattr(os, "sysconf") and "SC_PAGE_SIZE" in os.sysconf_names and "SC_PHYS_PAGES" in os.sysconf_names:
            total = os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES")
            if total > 0:
                return max(4, round(total / (1024**3)))
    except (ValueError, OSError):
        pass
    if platform.system() == "Darwin":
        try:
            out = subprocess.check_output(["sysctl", "-n", "hw.memsize"], text=True).strip()
            return max(4, round(int(out) / (1024**3)))
        except Exception:  # noqa: BLE001
            pass
    return 16


def recommend_max_workers(ram_gib: int) -> int:
    if ram_gib < 24:
        return 1
    if ram_gib < 48:
        return 2
    if ram_gib < 80:
        return 3
    if ram_gib < 120:
        return 4
    return 6


def prompt_choice(question: str, options: list[tuple[str, str]], default_idx: int = 0) -> str:
    print(f"\n{question}")
    for idx, (key, label) in enumerate(options, start=1):
        marker = " (default)" if (idx - 1) == default_idx else ""
        print(f"  [{idx}] {label}{marker}")
    while True:
        ans = input(f"Select 1-{len(options)} [{default_idx + 1}]: ").strip()
        if not ans:
            return options[default_idx][0]
        if ans.isdigit() and 1 <= int(ans) <= len(options):
            return options[int(ans) - 1][0]
        for key, _ in options:
            if ans.lower() == key.lower():
                return key
        print("  Invalid choice, please try again.")


def prompt_int(question: str, default_val: int, min_val: int = 1, max_val: int = 32) -> int:
    while True:
        ans = input(f"{question} [{default_val}]: ").strip()
        if not ans:
            return default_val
        if ans.isdigit() and min_val <= int(ans) <= max_val:
            return int(ans)
        print(f"  Please enter an integer between {min_val} and {max_val}.")


def make_writable_tree(root: Path) -> None:
    if not root.exists():
        return
    for dirpath, _, filenames in os.walk(root):
        dp = Path(dirpath)
        try:
            os.chmod(dp, stat.S_IMODE(dp.stat().st_mode) | stat.S_IWUSR | stat.S_IXUSR)
        except OSError:
            pass
        for fn in filenames:
            fp = dp / fn
            if not fp.is_symlink():
                try:
                    os.chmod(fp, stat.S_IMODE(fp.stat().st_mode) | stat.S_IWUSR)
                except OSError:
                    pass


def lock_frozen_in_judge(judge_dir: Path) -> None:
    for rel in FROZEN_REL_LOCK:
        target = judge_dir / rel
        if target.is_file():
            os.chmod(target, 0o444)
        elif target.is_dir():
            for root, _, files in os.walk(target):
                for fn in files:
                    fp = Path(root) / fn
                    if not fp.is_symlink():
                        os.chmod(fp, 0o444)


def setup_vault(vault_dir: Path, elan_bin: Path, build_if_needed: bool, overwrite_mcp: bool) -> None:
    judge = vault_dir / "frozen-judge"
    mcp_script = vault_dir / "mcp_verifier.py"
    vault_dir.mkdir(parents=True, exist_ok=True)

    print(f"\n==> Staging isolated frozen judge at {judge} ...")
    make_writable_tree(judge)
    judge.mkdir(parents=True, exist_ok=True)

    copy_items = (
        "AixiDisjunctive",
        "AixiDisjunctive.lean",
        "vendor",
        "scripts",
        "wiki",
        "comparator.json",
        "lakefile.toml",
        "lake-manifest.json",
        "lean-toolchain",
    )
    for name in copy_items:
        src = REPO / name
        dst = judge / name
        if not src.exists():
            continue
        if dst.exists():
            if dst.is_dir() and not dst.is_symlink():
                shutil.rmtree(dst)
            else:
                dst.unlink()
        if src.is_dir():
            shutil.copytree(src, dst)
        else:
            shutil.copy2(src, dst)

    (judge / ".lake").mkdir(parents=True, exist_ok=True)
    same_fs = REPO.stat().st_dev == judge.stat().st_dev
    repo_pkgs = REPO / ".lake" / "packages"
    judge_pkgs = judge / ".lake" / "packages"
    if repo_pkgs.is_dir():
        if judge_pkgs.is_symlink():
            judge_pkgs.unlink()
        elif judge_pkgs.exists():
            shutil.rmtree(judge_pkgs)
        linked = False
        if same_fs:
            res = subprocess.run(["cp", "-al", str(repo_pkgs), str(judge_pkgs)], capture_output=True, text=True)
            if res.returncode == 0:
                linked = True
            else:
                shutil.rmtree(judge_pkgs, ignore_errors=True)
        if not linked:
            os.symlink(repo_pkgs, judge_pkgs)

    repo_cfg = REPO / ".lake" / "config"
    judge_cfg = judge / ".lake" / "config"
    if repo_cfg.is_dir():
        if judge_cfg.is_symlink():
            judge_cfg.unlink()
        elif judge_cfg.exists():
            shutil.rmtree(judge_cfg)
        shutil.copytree(repo_cfg, judge_cfg)

    repo_build = REPO / ".lake" / "build"
    judge_build = judge / ".lake" / "build"
    if repo_build.is_dir():
        if judge_build.is_symlink():
            judge_build.unlink()
        elif judge_build.exists():
            shutil.rmtree(judge_build)
        linked = False
        if same_fs:
            res = subprocess.run(["cp", "-al", str(repo_build), str(judge_build)], capture_output=True, text=True)
            if res.returncode == 0:
                linked = True
            else:
                shutil.rmtree(judge_build, ignore_errors=True)
        if not linked:
            os.symlink(repo_build, judge_build)
    elif build_if_needed:
        print("==> Running `lake build` inside frozen-judge (first-time cache build) ...")
        env = os.environ.copy()
        env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"
        subprocess.run(["lake", "build"], cwd=str(judge), env=env, check=True)

    lock_frozen_in_judge(judge)
    install_mcp_server(vault_dir, overwrite_mcp)


def install_mcp_server(vault_dir: Path, overwrite_mcp: bool) -> None:
    vault_dir.mkdir(parents=True, exist_ok=True)
    mcp_script = vault_dir / "mcp_verifier.py"
    if overwrite_mcp or not mcp_script.is_file():
        rendered = MCP_VERIFIER_TEMPLATE.replace("__DEFAULT_REPO_REPR__", repr(str(REPO)))
        mcp_script.write_text(rendered, encoding="utf-8")
        os.chmod(mcp_script, 0o755)
        print(f"==> Installed MCP verifier server at {mcp_script}")
    else:
        print(f"==> Preserved existing MCP verifier server at {mcp_script} (pass --overwrite-mcp to replace)")


def write_local_configs(
    harness: str,
    ram_gib: int,
    cores: int,
    max_workers: int,
    quota_tier: str,
    vault_dir: Path,
    elan_bin: Path,
    overwrite_local: bool,
) -> None:
    mcp_script = vault_dir / "mcp_verifier.py"

    agents_local = REPO / "AGENTS.local.md"
    if overwrite_local or not agents_local.is_file():
        agents_local.write_text(
            f"# Local Workspace Rules\n\n"
            f"Machine-local overrides ({ram_gib} GiB RAM, {cores} CPU cores, `{quota_tier}` quota tier).\n\n"
            f"## Hardware & Environment\n\n"
            f"- **Maximum {max_workers} concurrent Lean worker(s) (`max_lean_workers = {max_workers}`):** "
            f"Never launch more than {max_workers} parallel Lean proof agent(s) or concurrent `lake build` / `lean-lsp` "
            f"processes on this {ram_gib} GiB RAM machine (~4–8 GiB RAM per Lean + Mathlib + KolmogorovMathlib process).\n"
            f"- **Quota tier (`{quota_tier}`):** "
            + (
                "Prefer single-lemma or sequential prover+critic loops to conserve API/subscription tokens.\n"
                if quota_tier == "conservative"
                else "Native multi-agent teams are permitted up to the concurrent Lean worker cap above.\n"
            )
            + f"- **Elan toolchain path:** Ensure `{elan_bin}` is on `PATH` when invoking `lake` or `lean`.\n"
            f"- **External verifier vault:** `{vault_dir}` (`mcp_verifier.py` + `frozen-judge/`).\n",
            encoding="utf-8",
        )
        print(f"==> Wrote {agents_local.relative_to(REPO)} (max_lean_workers = {max_workers})")
    else:
        print(f"==> Preserved existing {agents_local.relative_to(REPO)} (pass --overwrite-local to regenerate)")

    if harness in ("claude", "all"):
        mcp_json = REPO / ".mcp.json"
        mcp_payload = {
            "mcpServers": {
                "lean-lsp": {
                    "command": "uvx",
                    "args": ["lean-lsp-mcp"],
                    "env": {
                        "LEAN_PROJECT_PATH": str(REPO),
                        "PATH": f"{elan_bin}:{os.environ.get('PATH', '')}",
                    },
                },
                "aixi-verifier-mcp": {
                    "command": sys.executable,
                    "args": [str(mcp_script)],
                    "env": {
                        "ELAN_BIN": str(elan_bin),
                    },
                },
            }
        }
        mcp_json.write_text(json.dumps(mcp_payload, indent=2) + "\n", encoding="utf-8")
        print(f"==> Wrote {mcp_json.relative_to(REPO)} for Claude Code (`lean-lsp` + `aixi-verifier-mcp`)")

    if harness in ("codex", "all"):
        codex_dir = REPO / ".codex"
        codex_dir.mkdir(parents=True, exist_ok=True)
        codex_cfg = codex_dir / "config.toml"
        max_threads = max(1, max_workers + (0 if quota_tier == "conservative" else 1))
        codex_cfg.write_text(
            f"# Generated by scripts/setup_collaborator.py (gitignored)\n\n"
            f"[features]\n"
            f"multi_agent = true\n"
            f"hooks = true\n\n"
            f"[agents]\n"
            f"enabled = true\n"
            f"max_concurrent_threads_per_session = {max_threads}\n"
            f"max_threads = {max_threads}\n"
            f"max_depth = 2\n\n"
            f"[agents.prover_measure]\n"
            f'config_file = ".codex/agents/prover-measure.toml"\n'
            f'description = "Track A Lean 4 prover (L2, L2b, L4, L5)."\n\n'
            f"[agents.prover_computability]\n"
            f'config_file = ".codex/agents/prover-computability.toml"\n'
            f'description = "Track B Lean 4 prover (L6, L7)."\n\n'
            f"[agents.critic_verifier]\n"
            f'config_file = ".codex/agents/critic-verifier.toml"\n'
            f'description = "Clean-context mathematical critic and formal verification auditor."\n\n'
            f"[mcp_servers.lean-lsp]\n"
            f'command = "uvx"\n'
            f'args = ["lean-lsp-mcp"]\n\n'
            f"[mcp_servers.lean-lsp.env]\n"
            f'LEAN_PROJECT_PATH = "{REPO.as_posix()}"\n\n'
            f"[mcp_servers.aixi-verifier-mcp]\n"
            f'command = "{Path(sys.executable).as_posix()}"\n'
            f'args = ["{mcp_script.as_posix()}"]\n',
            encoding="utf-8",
        )
        print(f"==> Wrote {codex_cfg.relative_to(REPO)} for OpenAI Codex CLI (max_threads = {max_threads})")

    if harness in ("antigravity", "all"):
        gemini_md = REPO / "GEMINI.md"
        if not gemini_md.is_file():
            gemini_md.write_text(
                "# Antigravity & Gemini Local Rules\n\n"
                "@[Local Rules](AGENTS.local.md)\n\n"
                "- **Always share build caches in shared workspaces:** Run `bash scripts/share_lake_cache.sh` before `lake` or `lean-lsp`.\n"
                "- **Model tier discipline:** Never use `flash_lite` for Lean proving or mathematical critique.\n",
                encoding="utf-8",
            )
            print(f"==> Wrote {gemini_md.relative_to(REPO)} for Antigravity")


def load_open_lemmas() -> list[str]:
    status_file = REPO / "wiki" / "best" / "STATUS.json"
    if not status_file.is_file():
        return [
            "L2_greedy_attains_bestReturnForever",
            "L2b_bayesian_return_lower_bound",
            "L4_aixi_return_tendsto_zero_ae",
            "L5_true_env_posterior_pos_ae",
            "L6_password_env_valid_and_agrees",
            "L7_password_env_bestReturn_pos",
        ]
    decls = json.loads(status_file.read_text(encoding="utf-8")).get("remaining_sorry_declarations", [])
    short = [d.split(".")[-1] for d in decls]
    # Filter out derived assembly theorems L3 and aixi_minimal_reward_disjunctive_ae
    leaf = [
        d for d in short
        if d not in ("L3_optimal_return_lower_bound", "aixi_minimal_reward_disjunctive_ae")
    ]
    return leaf or short


def interactive_session_planner(default_harness: str, max_workers: int, quota_tier: str) -> None:
    open_lemmas = load_open_lemmas()
    print("\n" + "=" * 72)
    print("AUTOFORMALIZATION WORK OPTIONS")
    print("=" * 72)
    print("Currently open leaf lemmas in `AixiDisjunctive/Decomposition.lean`:")
    for lm in open_lemmas:
        track = "Track B (Computability/Password)" if lm.startswith(("L6", "L7")) else "Track A (Measure/Bellman)"
        print(f"  - {lm}  [{track}]")

    h_default = {"claude": 0, "codex": 1, "antigravity": 2}.get(default_harness, 0)
    chosen_harness = prompt_choice(
        "1. Which AI coding harness are you launching for this session?",
        [
            ("claude", "Claude Code (Agent Teams + worktree subagents)"),
            ("codex", "OpenAI Codex CLI (Multi-Agent `spawn_agent` + `.codex/agents/`)"),
            ("antigravity", "Google Antigravity (`/teamwork` Long Proof blueprint)"),
        ],
        default_idx=h_default,
    )

    mode_default = 0 if (max_workers >= 2 and quota_tier != "conservative") else (1 if quota_tier != "conservative" else 2)
    chosen_mode = prompt_choice(
        f"2. Select autoformalization execution mode (machine cap: max_lean_workers = {max_workers}):",
        [
            ("team", f"Native Multi-Agent Team (parallel Track A + Track B provers + critic/auditor; needs >=2 workers)"),
            ("prover-critic", "Adversarial Prover + Critic Loop (1 Lean prover worktree + 1 clean-context auditor; >=16 GiB RAM)"),
            ("solo", "Solo Focused Lemma Sprint (single session, lowest RAM & token usage)"),
        ],
        default_idx=mode_default,
    )
    if chosen_mode == "team" and max_workers < 2:
        print("  [Note] max_lean_workers is 1 on this machine; constraining team prompt to 1 active Lean prover at a time.")

    chosen_scope = prompt_choice(
        "3. Select formalization target scope:",
        [
            ("balanced", "Auto-balanced next pair (`L2_greedy_attains_bestReturnForever` + `L7_password_env_bestReturn_pos`)"),
            ("track-a", "Track A — Measure Theory, Bellman Returns & Posteriors (`L2`, `L2b`, `L4`, `L5`)"),
            ("track-b", "Track B — Partrec Computability & Password Environments (`L6`, `L7`)"),
            ("single", "Pick one specific open lemma"),
        ],
        default_idx=0 if chosen_mode == "team" else 3,
    )

    target_desc = {
        "balanced": "`L2_greedy_attains_bestReturnForever` (Track A) and `L7_password_env_bestReturn_pos` (Track B)",
        "track-a": "Track A open lemmas (`L2_greedy_attains_bestReturnForever`, `L2b_bayesian_return_lower_bound`, `L5_true_env_posterior_pos_ae`, `L4_aixi_return_tendsto_zero_ae`)",
        "track-b": "Track B open lemmas (`L7_password_env_bestReturn_pos`, `L6_password_env_valid_and_agrees`)",
    }.get(chosen_scope, "")
    if chosen_scope == "single":
        picked = prompt_choice(
            "   Choose the target lemma:",
            [(lm, lm) for lm in open_lemmas],
            default_idx=0,
        )
        target_desc = f"`{picked}`"

    chosen_gate = prompt_choice(
        "4. Select verification & deliverable gate:",
        [
            ("module", "Bank standalone `sorry`-free helper module(s) in `wiki/lean/` via `verify_lemma_module` (Recommended)"),
            ("integrate", "Integrate into `AixiDisjunctive/Decomposition.lean` and run `submit_challenge_solution(progress_only=True)`"),
            ("final", "Close all remaining `sorry`s to 0 and pass full `lake comparator` (`submit_challenge_solution(progress_only=False)`)"),
        ],
        default_idx=0,
    )

    gate_instr = {
        "module": "Develop standalone `sorry`-free helper module(s) in `wiki/lean/`, verify locally with `python3 scripts/verify_local.py --check-module <file>`, and bank them via `aixi-verifier-mcp` `verify_lemma_module`.",
        "integrate": "Bank helper module(s) in `wiki/lean/`, wire them into `AixiDisjunctive/Decomposition.lean`, and submit a checkpoint via `aixi-verifier-mcp` `submit_challenge_solution(progress_only=True)`.",
        "final": "Close all remaining `sorry`s in `AixiDisjunctive/Decomposition.lean` and pass the full `lake comparator` gate via `aixi-verifier-mcp` `submit_challenge_solution(progress_only=False)`.",
    }[chosen_gate]

    effective_workers = min(max_workers, 1 if chosen_mode != "team" else max_workers)

    print("\n" + "=" * 72)
    print(f"READY-TO-RUN LAUNCH PLAN ({chosen_harness.upper()})")
    print("=" * 72)

    if chosen_harness == "claude":
        print("\n1. Start Claude Code in the repository root:")
        print("   claude\n")
        if chosen_mode == "team":
            prompt = (
                f"Spawn an Agent Team to tackle {target_desc}. "
                f"Hard resource cap: at most {effective_workers} concurrent Lean prover teammate(s) active at once "
                f"(per AGENTS.local.md), plus a read-only `critic-verifier` teammate. "
                f"Every worktree teammate MUST run `bash scripts/share_lake_cache.sh` first before `lake` or `lean-lsp`, "
                f"and NEVER touch frozen `AixiDisjunctive/Spec/` or `Challenge.lean`. {gate_instr}"
            )
        elif chosen_mode == "prover-critic":
            sub = "prover-computability" if ("L6" in target_desc or "L7" in target_desc and "L2" not in target_desc) else "prover-measure"
            prompt = (
                f"Delegate proving {target_desc} to the `{sub}` worktree subagent (max 1 active Lean worker; "
                f"run `bash scripts/share_lake_cache.sh` first), then have `critic-verifier` audit the candidate proof "
                f"from a clean context. {gate_instr}"
            )
        else:
            prompt = (
                f"Work directly on {target_desc} in a single-worker focused sprint using `lean-lsp` "
                f"(following `.claude/skills/lean-aixi-proving/SKILL.md`). {gate_instr}"
            )
        print("2. Paste this kickoff prompt (or run `/autoformalize` anytime to re-choose):")
        print(f"\n   {prompt}\n")

    elif chosen_harness == "codex":
        print("\n1. Start OpenAI Codex CLI in the repository root (and trust `.codex/hooks.json` via `/hooks` on first run):")
        print("   codex\n")
        if chosen_mode == "team":
            prompt = (
                f"Use native multi-agent `spawn_agent` (`prover_measure`, `prover_computability`, and `critic_verifier`) "
                f"to prove {target_desc}. Respect `AGENTS.local.md` (at most {effective_workers} concurrent Lean compilation "
                f"worker(s); run `bash scripts/share_lake_cache.sh` in any git worktree; assign disjoint `wiki/lean/` files; "
                f"never modify frozen `Spec/` or `Challenge.lean`). {gate_instr}"
            )
        elif chosen_mode == "prover-critic":
            role = "prover_computability" if ("L6" in target_desc or "L7" in target_desc and "L2" not in target_desc) else "prover_measure"
            prompt = (
                f"Spawn `{role}` to prove {target_desc} (1 active Lean worker), then spawn `critic_verifier` to audit "
                f"edge cases and run verification. {gate_instr}"
            )
        else:
            prompt = (
                f"Prove {target_desc} in a single-agent focused session using `lean-lsp` "
                f"(following `.agents/skills/lean-aixi-proving/SKILL.md`). {gate_instr}"
            )
        print("2. Paste this kickoff prompt (or invoke `$autoformalize` anytime):")
        print(f"\n   {prompt}\n")

    else:
        print("\n1. In Antigravity, start a conversation in this workspace:")
        if chosen_mode == "team":
            prompt = (
                f"/teamwork Prove {target_desc} in benchmark integrity mode. "
                f"Scoping constraints: (1) max {effective_workers} concurrent Lean workers on this machine (AGENTS.local.md), "
                f"(2) run `bash scripts/share_lake_cache.sh` first in every new git worktree, "
                f"(3) never modify frozen `AixiDisjunctive/Spec/` or `Challenge.lean`, "
                f"(4) wire the Auditor gate to `python3 scripts/verify_local.py` and `aixi-verifier-mcp`. {gate_instr}"
            )
        elif chosen_mode == "prover-critic":
            prompt = (
                f"Run a 1-prover + 1-critic loop on {target_desc} using `workspace: \"share\"` "
                f"(running `bash scripts/share_lake_cache.sh` first, max 1 Lean worker). {gate_instr}"
            )
        else:
            prompt = (
                f"Prove {target_desc} directly in this session using `lean-lsp` "
                f"(following `lean-aixi-proving`). {gate_instr}"
            )
        print("2. Paste this kickoff command/prompt:")
        print(f"\n   {prompt}\n")


def main() -> int:
    ap = argparse.ArgumentParser(description="Setup collaborator vault, resource limits, MCPs, and session options.")
    ap.add_argument("--harness", choices=["all", "claude", "codex", "antigravity"], default=None)
    ap.add_argument("--ram-gb", type=int, default=None, help="Override detected system RAM in GiB")
    ap.add_argument("--max-lean-workers", type=int, default=None, help="Max concurrent Lean workers")
    ap.add_argument("--quota-tier", choices=["conservative", "balanced", "unrestricted"], default=None)
    ap.add_argument("--vault-dir", type=Path, default=DEFAULT_VAULT, help="Path for external verifier vault")
    ap.add_argument("--elan-bin", type=Path, default=ELAN_BIN_DEFAULT, help="Path to ~/.elan/bin")
    ap.add_argument("--skip-vault", action="store_true", help="Skip creating/updating the external verifier vault")
    ap.add_argument("--build-vault", action="store_true", help="Run `lake build` in frozen-judge if repo cache missing")
    ap.add_argument("--overwrite-mcp", action="store_true", help="Overwrite existing mcp_verifier.py in vault")
    ap.add_argument("--overwrite-local", action="store_true", help="Overwrite existing AGENTS.local.md")
    ap.add_argument("--plan-only", action="store_true", help="Only run the interactive autoformalization work planner")
    ap.add_argument("--non-interactive", action="store_true", help="Use defaults/flags without interactive prompts")
    args = ap.parse_args()

    detected_ram = args.ram_gb or detect_ram_gib()
    cores = os.cpu_count() or 4
    rec_workers = args.max_lean_workers or recommend_max_workers(detected_ram)
    interactive = sys.stdin.isatty() and not args.non_interactive

    if args.plan_only:
        interactive_session_planner(args.harness or "claude", rec_workers, args.quota_tier or "balanced")
        return 0

    print(f"Detected hardware: ~{detected_ram} GiB RAM, {cores} CPU cores -> recommended max_lean_workers = {rec_workers}")

    if interactive:
        harness = args.harness or prompt_choice(
            "Which AI coding harness(es) should be configured on this machine?",
            [
                ("all", "All harnesses (Claude Code + OpenAI Codex CLI + Antigravity)"),
                ("claude", "Claude Code only (`.mcp.json` + `AGENTS.local.md`)"),
                ("codex", "OpenAI Codex CLI only (`.codex/config.toml` + `AGENTS.local.md`)"),
                ("antigravity", "Google Antigravity only (`GEMINI.md` + `AGENTS.local.md`)"),
            ],
            default_idx=0,
        )
        max_workers = args.max_lean_workers or prompt_int(
            f"Max concurrent Lean workers (~4-8 GiB RAM each; recommended {rec_workers} for {detected_ram} GiB RAM)",
            default_val=rec_workers,
            min_val=1,
            max_val=16,
        )
        quota_tier = args.quota_tier or prompt_choice(
            "Select your API / subscription token quota tier:",
            [
                ("balanced", "Balanced (2-track parallel teams + critic gates)"),
                ("conservative", "Conservative (prefer 1 prover at a time to save tokens)"),
                ("unrestricted", "Unrestricted (long-horizon multi-milestone autonomous teams)"),
            ],
            default_idx=0 if max_workers >= 2 else 1,
        )
    else:
        harness = args.harness or "all"
        max_workers = rec_workers
        quota_tier = args.quota_tier or ("balanced" if max_workers >= 2 else "conservative")

    if not args.skip_vault:
        setup_vault(args.vault_dir.resolve(), args.elan_bin.resolve(), args.build_vault, args.overwrite_mcp)
    elif args.overwrite_mcp:
        install_mcp_server(args.vault_dir.resolve(), overwrite_mcp=True)

    write_local_configs(
        harness=harness,
        ram_gib=detected_ram,
        cores=cores,
        max_workers=max_workers,
        quota_tier=quota_tier,
        vault_dir=args.vault_dir.resolve(),
        elan_bin=args.elan_bin.resolve(),
        overwrite_local=args.overwrite_local,
    )

    if interactive:
        interactive_session_planner(harness if harness != "all" else "claude", max_workers, quota_tier)
    else:
        print("\nSetup complete. Run `python3 scripts/setup_collaborator.py --plan-only` anytime to choose autoformalization session options.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
