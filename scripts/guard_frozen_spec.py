#!/usr/bin/env python3
"""Antigravity PreToolUse & Stop safeguard for frozen specification and verifier files.

Layers enforced (unless `ALLOW_SPEC_REVISION=1` is set in the host environment):
1. `PreToolUse` (`edit_file` / `write_file`): emits `{"decision": "deny", "reason": ...}` on
   stdout (exit 0, per Antigravity protojson hook contract) when `Path` targets any frozen spec
   or guard file.
2. `PreToolUse` (`run_command`): blocks shell mutations (`chmod`, `rm`, `mv`, `cp`, `sed -i`,
   redirection `>`, `--unlock`, `--update-manifest`, `ALLOW_SPEC_REVISION=`) targeting frozen
   paths while preserving read-only commands (`lake`, `lean`, `verify_local.py`, `git diff`) and
   preserving `"ask"` when `BypassSandbox` is true.
3. `Stop` (`--stop-check`) & CLI (`--verify-manifest`): verifies every frozen specification and
   vendored file against `scripts/frozen_spec_manifest.json` (SHA-256), forcing continuation to
   revert if any unauthorized disk modification occurred during a turn.
4. Maintainer CLI (`--update-manifest`, `--lock`, `--unlock`): regenerates the SHA-256 manifest
   and toggles OS read-only (`0444`) permissions on frozen files.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import stat
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
MANIFEST_PATH = REPO / "scripts" / "frozen_spec_manifest.json"

FROZEN_SPEC_FILES = (
    "AixiDisjunctive/Spec.lean",
    "AixiDisjunctive/Challenge.lean",
    "comparator.json",
    "lakefile.toml",
    "lake-manifest.json",
    "lean-toolchain",
)

FROZEN_SPEC_DIRS = (
    "AixiDisjunctive/Spec",
    "vendor/uai-lean",
)

FROZEN_GUARD_FILES = (
    ".agents/hooks.json",
    "scripts/guard_frozen_spec.py",
    "scripts/frozen_spec_manifest.json",
    "scripts/verify_local.py",
)

ALL_FROZEN_PREFIXES = FROZEN_SPEC_DIRS + FROZEN_SPEC_FILES + FROZEN_GUARD_FILES

MUTATION_VERB_RE = re.compile(
    r"(?:"
    r"\b(?:chmod|chown|chattr|rm|unlink|mv|cp|rsync|install|dd|truncate|tee|patch)\b"
    r"|\bsed\b[^;\n|&]*\s-[A-Za-z]*i"
    r"|\bperl\b[^;\n|&]*\s-[A-Za-z]*i"
    r"|\bgit\s+(?:checkout|restore|apply|reset|clean)\b"
    r")"
)

INLINE_SCRIPT_WRITE_RE = re.compile(
    r"\b(?:write_text|write_bytes|\.write\s*\(|os\.(?:remove|unlink|rename|replace|chmod)|shutil\.)"
)


def collect_manifest_relpaths() -> list[str]:
    rels: list[str] = []
    for rel in FROZEN_SPEC_FILES:
        p = REPO / rel
        if p.is_file():
            rels.append(rel)
    for drel in FROZEN_SPEC_DIRS:
        d = REPO / drel
        if d.is_dir():
            for root, dirs, files in os.walk(d):
                dirs.sort()
                for fn in sorted(files):
                    full = Path(root) / fn
                    rels.append(full.relative_to(REPO).as_posix())
    return sorted(set(rels))


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def update_manifest() -> int:
    files = {}
    for rel in collect_manifest_relpaths():
        files[rel] = sha256_file(REPO / rel)
    payload = {
        "schema_version": 1,
        "files": files,
    }
    if MANIFEST_PATH.exists():
        os.chmod(MANIFEST_PATH, stat.S_IRUSR | stat.S_IWUSR | stat.S_IRGRP | stat.S_IROTH)
    MANIFEST_PATH.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"MANIFEST UPDATED: {len(files)} frozen files recorded in {MANIFEST_PATH.relative_to(REPO)}")
    return 0


def verify_manifest() -> tuple[bool, list[str]]:
    if not MANIFEST_PATH.is_file():
        return False, [f"missing manifest: {MANIFEST_PATH.relative_to(REPO)}"]
    try:
        data = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
        expected: dict[str, str] = data["files"]
    except Exception as exc:  # noqa: BLE001
        return False, [f"invalid manifest JSON: {exc}"]

    errors: list[str] = []
    actual_rels = collect_manifest_relpaths()
    expected_set = set(expected.keys())
    actual_set = set(actual_rels)

    for missing in sorted(expected_set - actual_set):
        errors.append(f"deleted frozen file: {missing}")
    for added in sorted(actual_set - expected_set):
        errors.append(f"unexpected file in frozen directory: {added}")
    for rel in sorted(expected_set & actual_set):
        digest = sha256_file(REPO / rel)
        if digest != expected[rel]:
            errors.append(f"modified frozen file: {rel}")
    return len(errors) == 0, errors


def set_lock(locked: bool) -> int:
    targets: list[Path] = []
    for rel in collect_manifest_relpaths():
        targets.append(REPO / rel)
    for rel in ("scripts/guard_frozen_spec.py", "scripts/frozen_spec_manifest.json", "scripts/verify_local.py"):
        p = REPO / rel
        if p.is_file():
            targets.append(p)
    for p in targets:
        cur = stat.S_IMODE(p.stat().st_mode)
        exec_bits = cur & (stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
        if locked:
            new_mode = stat.S_IRUSR | stat.S_IRGRP | stat.S_IROTH | exec_bits
        else:
            new_mode = stat.S_IRUSR | stat.S_IWUSR | stat.S_IRGRP | stat.S_IROTH | exec_bits
        os.chmod(p, new_mode)
    state = "LOCKED (read-only)" if locked else "UNLOCKED (owner-writable)"
    print(f"FROZEN FILES {state}: {len(targets)} files updated.")
    return 0


def match_frozen_path(raw_path: str, cwd: str) -> str | None:
    if not raw_path:
        return None
    norm_raw = os.path.normpath(raw_path).replace("\\", "/")
    candidates = [norm_raw]
    base = Path(cwd) if cwd else REPO
    try:
        resolved = (base / raw_path).resolve().as_posix()
        candidates.append(resolved)
        try:
            rel_repo = Path(resolved).relative_to(REPO.resolve()).as_posix()
            candidates.append(rel_repo)
        except ValueError:
            pass
    except OSError:
        pass

    for cand in candidates:
        c = cand.lstrip("./")
        for prefix in ALL_FROZEN_PREFIXES:
            p = prefix.rstrip("/")
            if c == p or c.startswith(f"{p}/") or c.endswith(f"/{p}") or f"/{p}/" in c:
                return prefix
    return None


def check_command_line(cmd: str) -> str | None:
    if not cmd:
        return None
    if "ALLOW_SPEC_REVISION" in cmd:
        return "Setting or referencing `ALLOW_SPEC_REVISION` inside `run_command` is forbidden."
    if "guard_frozen_spec.py" in cmd and re.search(r"--(?:unlock|update-manifest)\b", cmd):
        return "Running `guard_frozen_spec.py --unlock` or `--update-manifest` via `run_command` is forbidden."

    norm_cmd = cmd.replace("\\", "/")
    matched_prefix: str | None = None
    for prefix in ALL_FROZEN_PREFIXES:
        p = prefix.rstrip("/")
        if p in norm_cmd:
            matched_prefix = prefix
            break
        base = os.path.basename(p)
        if base in ("Challenge.lean", "Spec.lean", "comparator.json", "hooks.json",
                    "guard_frozen_spec.py", "frozen_spec_manifest.json") and base in norm_cmd:
            matched_prefix = prefix
            break

    if matched_prefix is None:
        return None

    for prefix in ALL_FROZEN_PREFIXES:
        p = re.escape(prefix.rstrip("/"))
        if re.search(rf">{1,2}\s*['\"]?[^\s;|&'\"]*{p}", norm_cmd):
            return f"Shell redirection targeting frozen path `{prefix}` is forbidden."

    if MUTATION_VERB_RE.search(norm_cmd):
        return f"Mutating command mentioning frozen path `{matched_prefix}` is forbidden."

    if INLINE_SCRIPT_WRITE_RE.search(norm_cmd):
        return f"Inline script write mentioning frozen path `{matched_prefix}` is forbidden."

    return None


def emit_json(obj: dict) -> int:
    sys.stdout.write(json.dumps(obj) + "\n")
    sys.stdout.flush()
    return 0


def handle_pre_tool_use(payload: dict) -> int:
    if os.environ.get("ALLOW_SPEC_REVISION") == "1":
        return emit_json({"decision": "allow"})

    tool_call = payload.get("toolCall") or {}
    tool_name = tool_call.get("name") or payload.get("tool_name") or ""
    args = tool_call.get("args") or payload.get("tool_input") or payload.get("input") or {}
    cwd = payload.get("cwd") or str(REPO)

    if tool_name in ("edit_file", "write_file", ""):
        path = args.get("Path") or args.get("path") or ""
        hit = match_frozen_path(path, cwd)
        if hit is not None:
            return emit_json({
                "decision": "deny",
                "reason": (
                    f"BLOCKED: `{path}` is protected by the frozen-spec safeguard (`{hit}`). "
                    "Edit `AixiDisjunctive/Decomposition.lean`, `AixiDisjunctive/Solution.lean`, "
                    "or `wiki/lean/` instead."
                ),
            })

    if tool_name == "run_command" or ("CommandLine" in args):
        cmd = args.get("CommandLine") or ""
        violation = check_command_line(cmd)
        if violation is not None:
            return emit_json({
                "decision": "deny",
                "reason": f"BLOCKED: {violation}",
            })
        if args.get("BypassSandbox"):
            return emit_json({"decision": "ask"})

    return emit_json({"decision": "allow"})


def handle_stop_check(payload: dict) -> int:
    if os.environ.get("ALLOW_SPEC_REVISION") == "1":
        return emit_json({"decision": "allow"})
    if payload.get("continuationActive"):
        return emit_json({"decision": "allow"})

    ok, errors = verify_manifest()
    if ok:
        return emit_json({"decision": "allow"})
    detail = "; ".join(errors[:5])
    return emit_json({
        "decision": "continue",
        "reason": (
            f"CRITICAL: Frozen specification SHA-256 manifest check failed ({detail}). "
            "Revert all unauthorized changes to frozen files before finishing."
        ),
    })


def main() -> int:
    ap = argparse.ArgumentParser(add_help=True)
    ap.add_argument("--update-manifest", action="store_true", help="Regenerate SHA-256 frozen manifest")
    ap.add_argument("--verify-manifest", action="store_true", help="Verify frozen files against SHA-256 manifest")
    ap.add_argument("--lock", action="store_true", help="Mark frozen files read-only (0444)")
    ap.add_argument("--unlock", action="store_true", help="Mark frozen files owner-writable (0644)")
    ap.add_argument("--stop-check", action="store_true", help="Run Antigravity Stop hook manifest check")
    args = ap.parse_args()

    if args.unlock:
        set_lock(False)
    if args.update_manifest:
        update_manifest()
    if args.lock:
        set_lock(True)
    if args.verify_manifest:
        ok, errors = verify_manifest()
        if not ok:
            for e in errors:
                print(f"MANIFEST ERROR: {e}", file=sys.stderr)
            return 1
        print("MANIFEST OK: all frozen files match SHA-256 manifest.")
        return 0
    if args.unlock or args.update_manifest or args.lock:
        return 0

    raw = sys.stdin.read().strip()
    if args.stop_check:
        payload = json.loads(raw) if raw else {}
        return handle_stop_check(payload)

    if not raw:
        return emit_json({"decision": "allow"})
    try:
        payload = json.loads(raw)
    except json.JSONDecodeError:
        return emit_json({"decision": "allow"})

    if payload.get("hookEventName") == "Stop":
        return handle_stop_check(payload)
    return handle_pre_tool_use(payload)


if __name__ == "__main__":
    raise SystemExit(main())
