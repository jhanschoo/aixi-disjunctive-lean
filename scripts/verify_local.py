#!/usr/bin/env python3
"""Local Lean audit, axiom/sorry sweep, and specification integrity checker.

Usage:
  python3 scripts/verify_local.py --check-spec
  python3 scripts/verify_local.py --check-module wiki/lean/MinimalValue.lean
  python3 scripts/verify_local.py --status
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ELAN_BIN = "/home/jhanschoo/.elan/bin"

FORBIDDEN_PATTERNS = [
    ("axiom declaration", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b")),
    ("opaque declaration", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?opaque\b")),
    ("@[implemented_by]", re.compile(r"@\[[^\]]*\bimplemented_by\b")),
    ("@[extern]", re.compile(r"@\[[^\]]*\bextern\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("Lean.ofReduceBool", re.compile(r"\bLean\.ofReduceBool\b")),
]

SWEEP_TEMPLATE = r"""
{imports}

open Lean

namespace AixiLocalSweep

def allowedAxioms : List Name := [`propext, `Classical.choice, `Quot.sound{extra_axioms}]

def inScope (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some idx =>
    match env.header.moduleNames[idx.toNat]? with
    | none => false
    | some m => {module_pred}

def usedConstants (ci : ConstantInfo) : Array Name :=
  let fromType := ci.type.getUsedConstants
  match ci.value? (allowOpaque := true) with
  | none => fromType
  | some v => fromType ++ v.getUsedConstants

def reachableAxioms (env : Environment) (seen : NameSet) (start : Name) :
    NameSet × Array Name := Id.run do
  let mut seen := seen
  let mut found : Array Name := #[]
  let mut stack : Array Name := #[start]
  while _h : stack.size > 0 do
    let n := stack[stack.size - 1]!
    stack := stack.pop
    if seen.contains n then
      continue
    seen := seen.insert n
    match env.find? n with
    | none => pure ()
    | some (.axiomInfo ax) =>
      unless allowedAxioms.contains ax.name do
        found := found.push ax.name
    | some ci =>
      for c in usedConstants ci do
        unless seen.contains c do
          stack := stack.push c
  return (seen, found)

run_cmd do
  let env ← Lean.getEnv
  let mut seen : NameSet := {}
  let mut checked : Nat := 0
  let mut sorryDecls : Array Name := #[]
  let mut badAxioms : Array (Name × Array Name) := #[]
  for (n, ci) in env.constants.toList do
    let isTarget := match ci with
      | .thmInfo _ => true
      | .defnInfo _ => true
      | _ => false
    if isTarget && inScope env n && !(Lean.isPrivateName n) && !n.isInternal then
      checked := checked + 1
      let (_, found) := reachableAxioms env {} n
      if !found.isEmpty then
        if found.all (· == `sorryAx) then
          sorryDecls := sorryDecls.push n
        else
          badAxioms := badAxioms.push (n, found)
  IO.println s!"SWEEP_CHECKED:{checked}"
  for s in sorryDecls do
    IO.println s!"SWEEP_SORRY:{s}"
  for (n, axs) in badAxioms do
    IO.println s!"SWEEP_BAD_AXIOM:{n}:{axs}"
  if !badAxioms.isEmpty then
    Lean.logError m!"disallowed axioms found: {badAxioms}"

end AixiLocalSweep
"""


def strip_lean_comments(text: str) -> str:
    """Strip Lean line (`--`) and nested block (`/- ... -/`) comments, preserving newlines."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_line = False
    in_str = False
    while i < n:
        ch = text[i]
        nxt = text[i : i + 2]
        if in_line:
            if ch == "\n":
                in_line = False
                out.append("\n")
            i += 1
            continue
        if depth > 0:
            if nxt == "/-":
                depth += 1
                i += 2
            elif nxt == "-/":
                depth -= 1
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                i += 1
            continue
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(text[i + 1])
                i += 2
            elif ch == '"':
                in_str = False
                i += 1
            else:
                i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(ch)
            i += 1
        elif nxt == "--":
            in_line = True
            i += 2
        elif nxt == "/-":
            depth = 1
            i += 2
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def scan_forbidden(paths: list[str]) -> list[str]:
    findings: list[str] = []
    for p in paths:
        with open(p, "r", encoding="utf-8") as f:
            raw = f.read()
        clean = strip_lean_comments(raw)
        for label, pat in FORBIDDEN_PATTERNS:
            for m in pat.finditer(clean):
                line = clean[: m.start()].count("\n") + 1
                findings.append(f"{os.path.relpath(p, REPO)}:{line}: forbidden {label}")
    return findings


def run_env_lean(path: str, cwd: str = REPO) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    env["PATH"] = f"{ELAN_BIN}:{env.get('PATH', '')}"
    return subprocess.run(
        ["lake", "env", "lean", path],
        cwd=cwd,
        env=env,
        capture_output=True,
        text=True,
    )


def run_sweep(imports: list[str], module_pred: str, allow_sorry: bool = False,
              cwd: str = REPO) -> tuple[int, list[str], list[str], str]:
    src = (
        SWEEP_TEMPLATE.replace("{imports}", "\n".join(f"import {m}" for m in imports))
        .replace("{extra_axioms}", ", `sorryAx" if allow_sorry else "")
        .replace("{module_pred}", module_pred)
    )
    fd, tmp_path = tempfile.mkstemp(suffix=".lean", dir=cwd, prefix=".local_sweep_")
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            f.write(src)
        proc = run_env_lean(tmp_path, cwd=cwd)
    finally:
        if os.path.exists(tmp_path):
            os.unlink(tmp_path)
    checked = 0
    sorry_decls: list[str] = []
    bad_axioms: list[str] = []
    combined = proc.stdout + "\n" + proc.stderr
    for line in combined.splitlines():
        if line.startswith("SWEEP_CHECKED:"):
            checked = int(line.split(":", 1)[1].strip())
        elif line.startswith("SWEEP_SORRY:"):
            sorry_decls.append(line.split(":", 1)[1].strip())
        elif line.startswith("SWEEP_BAD_AXIOM:"):
            bad_axioms.append(line.split(":", 1)[1].strip())
    if proc.returncode != 0 and not bad_axioms:
        bad_axioms.append(f"lean exited {proc.returncode}: {combined.strip()}")
    return checked, sorry_decls, bad_axioms, combined


def check_spec() -> int:
    if os.environ.get("ALLOW_SPEC_REVISION") != "1":
        guard = os.path.join(REPO, "scripts", "guard_frozen_spec.py")
        mproc = subprocess.run(
            [sys.executable, guard, "--verify-manifest"],
            cwd=REPO,
            capture_output=True,
            text=True,
        )
        if mproc.returncode != 0:
            sys.stderr.write(mproc.stderr or mproc.stdout)
            return 1
    spec_files = [
        os.path.join(REPO, "AixiDisjunctive", "Spec.lean"),
        os.path.join(REPO, "AixiDisjunctive", "Challenge.lean"),
    ]
    for root, _, files in os.walk(os.path.join(REPO, "AixiDisjunctive", "Spec")):
        for fn in sorted(files):
            if fn.endswith(".lean"):
                spec_files.append(os.path.join(root, fn))
    findings = scan_forbidden(spec_files)
    if findings:
        print("\n".join(findings), file=sys.stderr)
        return 1
    pred = "`AixiDisjunctive.Spec == m || (`AixiDisjunctive.Spec).isPrefixOf m"
    checked, sorry_decls, bad_axioms, _ = run_sweep(["AixiDisjunctive.Spec"], pred)
    if sorry_decls or bad_axioms:
        print(f"SPEC CHECK FAILED: sorry={sorry_decls} bad_axioms={bad_axioms}", file=sys.stderr)
        return 1
    print(f"SPEC OK: {checked} declarations checked, 0 sorryAx, standard axioms only.")
    return 0


def check_module(path: str) -> int:
    abs_path = os.path.abspath(path if os.path.isabs(path) else os.path.join(REPO, path))
    if not os.path.exists(abs_path):
        print(f"ERROR: file not found: {abs_path}", file=sys.stderr)
        return 1
    findings = scan_forbidden([abs_path])
    if findings:
        print("\n".join(findings), file=sys.stderr)
        return 1
    with open(abs_path, "r", encoding="utf-8") as f:
        code = f.read()
    # Check both direct compilation (preserving sorry warnings) and disallowed axioms
    if re.search(r"\bsorry\b", strip_lean_comments(code)):
        print(f"ERROR: `sorry` found in {abs_path}", file=sys.stderr)
        return 1
    fd, tmp_path = tempfile.mkstemp(suffix=".lean", dir=REPO, prefix=".mod_check_")
    try:
        sweep_code = code + """

section ModuleAxiomAudit
open Lean in
run_cmd do
  let env ← Lean.getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut bad : Array (Name × Name) := #[]
  for (n, ci) in env.constants.toList do
    if env.getModuleIdxFor? n |>.isNone then
      let isTarget := match ci with | .thmInfo _ => true | .defnInfo _ => true | _ => false
      if isTarget && !(Lean.isPrivateName n) && !n.isInternal then
        let mut stack := ci.type.getUsedConstants ++
          (match ci.value? (allowOpaque := true) with | some v => v.getUsedConstants | none => #[])
        let mut seen : NameSet := {}
        while _h : stack.size > 0 do
          let c := stack[stack.size - 1]!
          stack := stack.pop
          if seen.contains c then continue
          seen := seen.insert c
          match env.find? c with
          | some (.axiomInfo ax) =>
            unless allowed.contains ax.name do bad := bad.push (n, ax.name)
          | some cci =>
            for d in cci.type.getUsedConstants ++
                (match cci.value? (allowOpaque := true) with | some v => v.getUsedConstants | none => #[]) do
              unless seen.contains d do stack := stack.push d
          | none => pure ()
  if !bad.isEmpty then
    Lean.logError m!"disallowed axioms in module: {bad}"
end ModuleAxiomAudit
"""
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            f.write(sweep_code)
        proc = run_env_lean(tmp_path)
    finally:
        if os.path.exists(tmp_path):
            os.unlink(tmp_path)
    if proc.returncode != 0 or "error:" in (proc.stdout + proc.stderr):
        print(proc.stdout + proc.stderr, file=sys.stderr)
        return 1
    print(f"MODULE OK: {os.path.relpath(abs_path, REPO)} compiled cleanly with standard axioms only.")
    return 0


def print_status() -> int:
    targets = [
        os.path.join(REPO, "AixiDisjunctive", "Decomposition.lean"),
        os.path.join(REPO, "AixiDisjunctive", "Solution.lean"),
    ]
    findings = scan_forbidden(targets)
    if findings:
        print("\n".join(findings), file=sys.stderr)
        return 1
    pred = "(`AixiDisjunctive.Decomposition == m || `AixiDisjunctive.Solution == m || (`AixiDisjunctive.Proofs).isPrefixOf m)"
    checked, sorry_decls, bad_axioms, _ = run_sweep(
        ["AixiDisjunctive.Decomposition", "AixiDisjunctive.Solution"], pred
    )
    if bad_axioms:
        print(f"STATUS ERROR: disallowed axioms: {bad_axioms}", file=sys.stderr)
        return 1
    payload = {
        "checked_declarations": checked,
        "remaining_sorry_count": len(sorry_decls),
        "remaining_sorry_declarations": sorted(sorry_decls),
    }
    print(json.dumps(payload, indent=2))
    return 0


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--check-spec", action="store_true")
    ap.add_argument("--check-module", default=None)
    ap.add_argument("--status", action="store_true")
    args = ap.parse_args()
    if args.check_spec:
        return check_spec()
    if args.check_module:
        return check_module(args.check_module)
    if args.status:
        return print_status()
    ap.print_help()
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
