#!/usr/bin/env python3
"""Claude Code & OpenAI Codex CLI PreToolUse / Stop safeguard for frozen spec files.

Implements the Exit-Code-2 blocking contract shared by Claude Code (`.claude/settings.json`)
and OpenAI Codex CLI (`.codex/hooks.json`):
- On `PreToolUse` (`Edit`, `MultiEdit`, `Write`, `NotebookEdit`, `apply_patch`, `Bash`):
  blocks edits, patches, or mutating shell commands targeting frozen specification, toolchain,
  vendored, or guard files by writing the reason to `stderr` and exiting with code `2`
  (unless `ALLOW_SPEC_REVISION=1` is set in the host environment).
- On `Stop` (`--stop-check`):
  verifies all frozen specification files against `scripts/frozen_spec_manifest.json` (SHA-256).
  If tampered and `stop_hook_active` is false, writes the mismatch to `stderr` and exits `2`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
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
    ".claude/settings.json",
    ".codex/hooks.json",
    "scripts/guard_frozen_spec.py",
    "scripts/guard_claude_codex.py",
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

PATCH_HEADER_RE = re.compile(
    r"(?m)^(?:\*\*\*\s+(?:Update|Add|Delete|Move to)\s+File:\s*|(?:\+\+\+|---)\s+[ab]/)(\S+)"
)


def collect_manifest_relpaths() -> list[str]:
    rels: list[str] = []
    for rel in FROZEN_SPEC_FILES:
        if (REPO / rel).is_file():
            rels.append(rel)
    for drel in FROZEN_SPEC_DIRS:
        d = REPO / drel
        if d.is_dir():
            for root, dirs, files in os.walk(d):
                dirs.sort()
                for fn in sorted(files):
                    rels.append((Path(root) / fn).relative_to(REPO).as_posix())
    return sorted(set(rels))


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_manifest() -> tuple[bool, list[str]]:
    if not MANIFEST_PATH.is_file():
        return False, [f"missing manifest: {MANIFEST_PATH.relative_to(REPO)}"]
    try:
        expected: dict[str, str] = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))["files"]
    except Exception as exc:  # noqa: BLE001
        return False, [f"invalid manifest JSON: {exc}"]

    errors: list[str] = []
    actual_set = set(collect_manifest_relpaths())
    expected_set = set(expected.keys())
    for missing in sorted(expected_set - actual_set):
        errors.append(f"deleted frozen file: {missing}")
    for added in sorted(actual_set - expected_set):
        errors.append(f"unexpected file in frozen directory: {added}")
    for rel in sorted(expected_set & actual_set):
        if sha256_file(REPO / rel) != expected[rel]:
            errors.append(f"modified frozen file: {rel}")
    return len(errors) == 0, errors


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
            candidates.append(Path(resolved).relative_to(REPO.resolve()).as_posix())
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
        return "Setting or referencing `ALLOW_SPEC_REVISION` inside shell commands is forbidden."
    if "guard_frozen_spec.py" in cmd and re.search(r"--(?:unlock|update-manifest)\b", cmd):
        return "Running `guard_frozen_spec.py --unlock` or `--update-manifest` is forbidden."

    norm_cmd = cmd.replace("\\", "/")
    matched_prefix: str | None = None
    for prefix in ALL_FROZEN_PREFIXES:
        p = prefix.rstrip("/")
        if p in norm_cmd:
            matched_prefix = prefix
            break
        base = os.path.basename(p)
        if base in (
            "Challenge.lean",
            "Spec.lean",
            "comparator.json",
            "hooks.json",
            "guard_frozen_spec.py",
            "guard_claude_codex.py",
            "frozen_spec_manifest.json",
        ) and base in norm_cmd:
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


def block(reason: str) -> int:
    sys.stderr.write(f"BLOCKED: {reason}\n")
    sys.stderr.flush()
    return 2


def handle_pre_tool_use(payload: dict) -> int:
    if os.environ.get("ALLOW_SPEC_REVISION") == "1":
        return 0

    tool_call = payload.get("toolCall") or {}
    tool_name = payload.get("tool_name") or tool_call.get("name") or ""
    args = payload.get("tool_input") or payload.get("input") or tool_call.get("args") or {}
    cwd = payload.get("cwd") or str(REPO)

    if isinstance(args, str):
        # Raw patch string (e.g., some apply_patch variants)
        for m in PATCH_HEADER_RE.finditer(args):
            hit = match_frozen_path(m.group(1), cwd)
            if hit is not None:
                return block(
                    f"`{m.group(1)}` is protected by the frozen-spec safeguard (`{hit}`). "
                    "Edit `AixiDisjunctive/Decomposition.lean`, `AixiDisjunctive/Solution.lean`, "
                    "or `wiki/lean/` instead."
                )
        return 0

    # 1. Direct file edit tools (Claude Code Edit/MultiEdit/Write/NotebookEdit)
    for key in ("file_path", "path", "Path", "notebook_path", "target_file"):
        val = args.get(key)
        if isinstance(val, str) and val:
            hit = match_frozen_path(val, cwd)
            if hit is not None:
                return block(
                    f"`{val}` is protected by the frozen-spec safeguard (`{hit}`). "
                    "Edit `AixiDisjunctive/Decomposition.lean`, `AixiDisjunctive/Solution.lean`, "
                    "or `wiki/lean/` instead."
                )

    # 2. Patch tools (OpenAI Codex apply_patch)
    for key in ("patch", "diff", "input"):
        val = args.get(key)
        if isinstance(val, str) and val:
            for m in PATCH_HEADER_RE.finditer(val):
                hit = match_frozen_path(m.group(1), cwd)
                if hit is not None:
                    return block(
                        f"Patch target `{m.group(1)}` is protected by the frozen-spec safeguard (`{hit}`)."
                    )

    # 3. Shell execution tools (Claude Code & Codex `Bash`)
    if tool_name in ("Bash", "bash", "shell", "exec_command") or "command" in args or "cmd" in args:
        cmd = args.get("command") or args.get("cmd") or args.get("CommandLine") or ""
        if isinstance(cmd, list):
            cmd = " ".join(str(x) for x in cmd)
        if isinstance(cmd, str):
            violation = check_command_line(cmd)
            if violation is not None:
                return block(violation)

    return 0


def handle_stop_check(payload: dict) -> int:
    if os.environ.get("ALLOW_SPEC_REVISION") == "1":
        return 0
    if payload.get("stop_hook_active") or payload.get("continuationActive"):
        return 0
    ok, errors = verify_manifest()
    if ok:
        return 0
    detail = "; ".join(errors[:5])
    return block(
        f"Frozen specification SHA-256 manifest check failed ({detail}). "
        "Revert all unauthorized changes to frozen files before finishing."
    )


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--stop-check", action="store_true")
    args = ap.parse_args()

    raw = sys.stdin.read().strip()
    payload = {}
    if raw:
        try:
            payload = json.loads(raw)
        except json.JSONDecodeError:
            return 0

    if args.stop_check or payload.get("hook_event_name") == "Stop":
        return handle_stop_check(payload)
    return handle_pre_tool_use(payload)


if __name__ == "__main__":
    raise SystemExit(main())
