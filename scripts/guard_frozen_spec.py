#!/usr/bin/env python3
"""PreToolUse hook guarding frozen specification and verifier files.

Reads Antigravity PreToolUse JSON on stdin and exits non-zero if `edit_file`
or `write_file` targets frozen files (`AixiDisjunctive/Spec/`,
`AixiDisjunctive/Challenge.lean`, `vendor/uai-lean/`, or `comparator.json`)
unless `ALLOW_SPEC_REVISION=1` is set.
"""

from __future__ import annotations

import json
import os
import sys

FROZEN_PREFIXES = (
    "AixiDisjunctive/Spec/",
    "AixiDisjunctive/Spec.lean",
    "AixiDisjunctive/Challenge.lean",
    "vendor/uai-lean/",
    "comparator.json",
    "lakefile.toml",
    "lake-manifest.json",
    "lean-toolchain",
)


def main() -> int:
    if os.environ.get("ALLOW_SPEC_REVISION") == "1":
        return 0
    raw = sys.stdin.read().strip()
    if not raw:
        return 0
    try:
        payload = json.loads(raw)
    except json.JSONDecodeError:
        return 0
    tool_input = payload.get("tool_input") or payload.get("input") or {}
    path = tool_input.get("Path") or tool_input.get("path") or ""
    if not path:
        return 0
    norm = path.replace("\\", "/")
    for prefix in FROZEN_PREFIXES:
        if f"/{prefix}" in norm or norm.startswith(prefix) or norm.endswith(f"/{prefix.rstrip('/')}"):
            sys.stderr.write(
                f"BLOCKED: `{path}` is part of the frozen specification (`{prefix}`). "
                "Edit `AixiDisjunctive/Decomposition.lean`, `AixiDisjunctive/Solution.lean`, "
                "or `wiki/lean/` instead.\n"
            )
            return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
