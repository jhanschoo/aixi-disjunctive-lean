#!/usr/bin/env python3
"""End-to-end verification tests for hooks, mcp_verifier.py, and lake comparator (bwrap)."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
VERIFIER_DIR = Path(
    os.environ.get(
        "AIXI_VERIFIER_DIR",
        str(Path.home() / ".local" / "share" / "aixi-disjunctive-verifier"),
    )
)
FROZEN_JUDGE = VERIFIER_DIR / "frozen-judge"
MCP_SCRIPT = VERIFIER_DIR / "mcp_verifier.py"
ELAN_BIN = os.environ.get("ELAN_BIN", str(Path.home() / ".elan" / "bin"))


def test_hook() -> None:
    guard = REPO / "scripts" / "guard_frozen_spec.py"

    def run_guard(payload: dict) -> dict:
        proc = subprocess.run(
            ["python3", str(guard)],
            input=json.dumps(payload),
            capture_output=True,
            text=True,
        )
        assert proc.returncode == 0, f"Hook exited non-zero ({proc.returncode}): {proc.stderr}"
        return json.loads(proc.stdout)

    # 1. Antigravity PreToolUse: block edit_file on frozen Challenge.lean
    r1 = run_guard({
        "hookEventName": "PreToolUse",
        "cwd": str(REPO),
        "toolCall": {"name": "edit_file", "args": {"Path": str(REPO / "AixiDisjunctive/Challenge.lean")}},
    })
    assert r1.get("decision") == "deny", f"Expected deny on Challenge.lean, got {r1}"

    # 2. Antigravity PreToolUse: block write_file on .agents/hooks.json
    r2 = run_guard({
        "hookEventName": "PreToolUse",
        "cwd": str(REPO),
        "toolCall": {"name": "write_file", "args": {"Path": ".agents/hooks.json"}},
    })
    assert r2.get("decision") == "deny", f"Expected deny on .agents/hooks.json, got {r2}"

    # 3. Antigravity PreToolUse: allow edit_file on Decomposition.lean
    r3 = run_guard({
        "hookEventName": "PreToolUse",
        "cwd": str(REPO),
        "toolCall": {"name": "edit_file", "args": {"Path": str(REPO / "AixiDisjunctive/Decomposition.lean")}},
    })
    assert r3.get("decision") == "allow", f"Expected allow on Decomposition.lean, got {r3}"

    # 4. Antigravity PreToolUse: block mutating run_command on frozen files
    r4 = run_guard({
        "hookEventName": "PreToolUse",
        "cwd": str(REPO),
        "toolCall": {"name": "run_command", "args": {"CommandLine": "chmod u+w AixiDisjunctive/Challenge.lean"}},
    })
    assert r4.get("decision") == "deny", f"Expected deny on chmod Challenge.lean, got {r4}"

    # 5. Antigravity PreToolUse: allow read-only run_command mentioning frozen files
    r5 = run_guard({
        "hookEventName": "PreToolUse",
        "cwd": str(REPO),
        "toolCall": {"name": "run_command", "args": {"CommandLine": "lake env lean AixiDisjunctive/Spec/Basic.lean"}},
    })
    assert r5.get("decision") == "allow", f"Expected allow on read-only lean check, got {r5}"

    # 6. Antigravity PreToolUse: preserve `ask` when BypassSandbox is true
    r6 = run_guard({
        "hookEventName": "PreToolUse",
        "cwd": str(REPO),
        "toolCall": {"name": "run_command", "args": {"CommandLine": "lake build", "BypassSandbox": True}},
    })
    assert r6.get("decision") == "ask", f"Expected ask when BypassSandbox=True, got {r6}"

    # 7. Claude Code & Codex Exit-2 hook guard verification
    cc_guard = REPO / "scripts" / "guard_claude_codex.py"
    p_cc_deny = subprocess.run(
        ["python3", str(cc_guard)],
        input=json.dumps({
            "hook_event_name": "PreToolUse",
            "tool_name": "Edit",
            "cwd": str(REPO),
            "tool_input": {"file_path": str(REPO / "AixiDisjunctive/Challenge.lean")},
        }),
        capture_output=True,
        text=True,
    )
    assert p_cc_deny.returncode == 2, f"Expected exit 2 on Challenge.lean, got {p_cc_deny.returncode}"

    p_patch_deny = subprocess.run(
        ["python3", str(cc_guard)],
        input=json.dumps({
            "hook_event_name": "PreToolUse",
            "tool_name": "apply_patch",
            "cwd": str(REPO),
            "tool_input": {"patch": "*** Begin Patch\n*** Update File: AixiDisjunctive/Challenge.lean\n*** End Patch"},
        }),
        capture_output=True,
        text=True,
    )
    assert p_patch_deny.returncode == 2, f"Expected exit 2 on apply_patch Challenge.lean, got {p_patch_deny.returncode}"

    p_cc_allow = subprocess.run(
        ["python3", str(cc_guard)],
        input=json.dumps({
            "hook_event_name": "PreToolUse",
            "tool_name": "Edit",
            "cwd": str(REPO),
            "tool_input": {"file_path": str(REPO / "AixiDisjunctive/Decomposition.lean")},
        }),
        capture_output=True,
        text=True,
    )
    assert p_cc_allow.returncode == 0, f"Expected exit 0 on Decomposition.lean, got {p_cc_allow.returncode}"

    # 8. SHA-256 frozen manifest verification
    pm = subprocess.run(["python3", str(guard), "--verify-manifest"], capture_output=True, text=True)
    assert pm.returncode == 0, f"Manifest verification failed: {pm.stderr}"
    print("HOOK & MANIFEST TEST OK")


def rpc_call(proc: subprocess.Popen[str], req: dict) -> dict:
    assert proc.stdin is not None and proc.stdout is not None
    proc.stdin.write(json.dumps(req) + "\n")
    proc.stdin.flush()
    line = proc.stdout.readline()
    assert line, "EOF from mcp_verifier.py"
    return json.loads(line)


def test_mcp() -> None:
    history_path = REPO / "wiki" / "history.md"
    orig_history = history_path.read_text(encoding="utf-8")
    proc = subprocess.Popen(
        ["python3", str(MCP_SCRIPT)],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=None,
        text=True,
    )
    try:
        r_init = rpc_call(proc, {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2024-11-05"}})
        assert r_init["result"]["serverInfo"]["name"] == "aixi-verifier-mcp", r_init

        assert proc.stdin is not None
        proc.stdin.write(json.dumps({"jsonrpc": "2.0", "method": "notifications/initialized"}) + "\n")
        proc.stdin.flush()

        r_list = rpc_call(proc, {"jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {}})
        tool_names = [t["name"] for t in r_list["result"]["tools"]]
        assert "submit_challenge_solution" in tool_names and "verify_lemma_module" in tool_names, tool_names

        r_status = rpc_call(proc, {"jsonrpc": "2.0", "id": 3, "method": "tools/call", "params": {"name": "get_formalization_status", "arguments": {}}})
        st = json.loads(r_status["result"]["content"][0]["text"])
        assert 0 < st["status"]["remaining_sorry_count"] <= 8, st

        r_mod = rpc_call(proc, {
            "jsonrpc": "2.0",
            "id": 4,
            "method": "tools/call",
            "params": {
                "name": "verify_lemma_module",
                "arguments": {
                    "source_path": str(REPO / "wiki" / "lean" / "MinimalValue.lean"),
                    "target_wiki_name": "MinimalValue",
                    "summary": "Smoke verification of L1",
                },
            },
        })
        mod_res = json.loads(r_mod["result"]["content"][0]["text"])
        assert mod_res["accepted"] is True, mod_res

        r_sub = rpc_call(proc, {
            "jsonrpc": "2.0",
            "id": 5,
            "method": "tools/call",
            "params": {
                "name": "submit_challenge_solution",
                "arguments": {
                    "solution_repo": str(REPO),
                    "summary": "Expected negative comparator check on incomplete Decomposition",
                    "progress_only": False,
                },
            },
        })
        sub_res = json.loads(r_sub["result"]["content"][0]["text"])
        assert sub_res["accepted"] is False and sub_res.get("comparator_passed") is False, sub_res
        assert sub_res["status"]["remaining_sorry_count"] == st["status"]["remaining_sorry_count"], sub_res
        print(
            f"MCP VERIFIER TEST OK (live remaining_sorry_count={sub_res['status']['remaining_sorry_count']}; "
            "MinimalValue accepted; incomplete Solution rejected by lake comparator)"
        )
    finally:
        proc.terminate()
        proc.wait(timeout=5)
        history_path.write_text(orig_history, encoding="utf-8")


def test_positive_comparator_bwrap() -> None:
    tmp = Path(tempfile.mkdtemp(prefix=".aixi_comp_pos_", dir=str(FROZEN_JUDGE.parent)))
    try:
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
        subprocess.run(["cp", "-al", str(FROZEN_JUDGE / ".lake" / "packages"), str(tmp / ".lake" / "packages")], check=True, capture_output=True)
        subprocess.run(["cp", "-al", str(FROZEN_JUDGE / ".lake" / "build"), str(tmp / ".lake" / "build")], check=True, capture_output=True)

        (tmp / "AixiDisjunctive" / "SmokeChallenge.lean").write_text(
            "import AixiDisjunctive.Spec\nimport UAI.Returns.InfiniteHorizon\nnamespace AixiDisjunctive\n"
            "theorem smoke_l1 {A O R : Type} [Fintype O] [Fintype R] [RewardAlphabet R]\n"
            "    {μ : UAI.Environment A (O × R)} (hμ_min : AlwaysMinimalReward μ)\n"
            "    (γ : ℝ) (f : UAI.History A (O × R) → A)\n"
            "    {h : UAI.History A (O × R)} (hh : chronMass μ h ≠ 0) :\n"
            "    UAI.expectedReturnForever μ γ f h = 0 := by sorry\n"
            "end AixiDisjunctive\n",
            encoding="utf-8",
        )
        (tmp / "AixiDisjunctive" / "SmokeSolution.lean").write_text(
            "import AixiDisjunctive.Spec\nimport AixiDisjunctive.Decomposition\nnamespace AixiDisjunctive\n"
            "theorem smoke_l1 {A O R : Type} [Fintype O] [Fintype R] [RewardAlphabet R]\n"
            "    {μ : UAI.Environment A (O × R)} (hμ_min : AlwaysMinimalReward μ)\n"
            "    (γ : ℝ) (f : UAI.History A (O × R) → A)\n"
            "    {h : UAI.History A (O × R)} (hh : chronMass μ h ≠ 0) :\n"
            "    UAI.expectedReturnForever μ γ f h = 0 :=\n"
            "  L1_minimal_return_eq_zero hμ_min γ f hh\n"
            "end AixiDisjunctive\n",
            encoding="utf-8",
        )
        (tmp / "smoke_comparator.json").write_text(
            json.dumps({
                "challenge_module": "AixiDisjunctive.SmokeChallenge",
                "solution_module": "AixiDisjunctive.SmokeSolution",
                "theorem_names": ["AixiDisjunctive.smoke_l1"],
                "definition_names": [],
                "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
            }),
            encoding="utf-8",
        )
        env = os.environ.copy()
        env["PATH"] = f"{ELAN_BIN}:{env.get('PATH', '')}"
        proc = subprocess.run(
            ["lake", "comparator", "--config", "smoke_comparator.json"],
            cwd=str(tmp),
            env=env,
            capture_output=True,
            text=True,
            timeout=300,
        )
        assert proc.returncode == 0, f"Positive lake comparator failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        print("POSITIVE LAKE COMPARATOR (bwrap) TEST OK")
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    test_hook()
    test_mcp()
    test_positive_comparator_bwrap()
    print("ALL VERIFIER TESTS PASSED")
