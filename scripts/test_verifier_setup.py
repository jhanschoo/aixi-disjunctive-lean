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

REPO = Path("/home/jhanschoo/src/aixi-disjunctive-lean")
FROZEN_JUDGE = Path("/home/jhanschoo/.local/share/aixi-disjunctive-verifier/frozen-judge")
MCP_SCRIPT = Path("/home/jhanschoo/.local/share/aixi-disjunctive-verifier/mcp_verifier.py")
ELAN_BIN = "/home/jhanschoo/.elan/bin"


def test_hook() -> None:
    guard = REPO / "scripts" / "guard_frozen_spec.py"
    blocked_inp = json.dumps({"tool_input": {"Path": str(REPO / "AixiDisjunctive/Challenge.lean")}})
    p1 = subprocess.run(["python3", str(guard)], input=blocked_inp, capture_output=True, text=True)
    assert p1.returncode != 0, "Expected guard_frozen_spec.py to block Challenge.lean"

    allowed_inp = json.dumps({"tool_input": {"Path": str(REPO / "AixiDisjunctive/Decomposition.lean")}})
    p2 = subprocess.run(["python3", str(guard)], input=allowed_inp, capture_output=True, text=True)
    assert p2.returncode == 0, f"Expected guard_frozen_spec.py to allow Decomposition.lean, got {p2.stderr}"
    print("HOOK TEST OK")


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
        stderr=subprocess.PIPE,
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
        assert st["status"]["remaining_sorry_count"] == 8, st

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
        print("MCP VERIFIER TEST OK (MinimalValue accepted; incomplete Solution rejected by lake comparator)")
    finally:
        proc.terminate()
        proc.wait(timeout=5)
        history_path.write_text(orig_history, encoding="utf-8")


def test_positive_comparator_bwrap() -> None:
    tmp = Path(tempfile.mkdtemp(prefix="aixi_comp_pos_"))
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
        subprocess.run(["cp", "-al", str(FROZEN_JUDGE / ".lake" / "packages"), str(tmp / ".lake" / "packages")], check=True)
        subprocess.run(["cp", "-al", str(FROZEN_JUDGE / ".lake" / "build"), str(tmp / ".lake" / "build")], check=True)

        (tmp / "AixiDisjunctive" / "SmokeChallenge.lean").write_text(
            "import AixiDisjunctive.Spec\nimport UAI.Returns.InfiniteHorizon\nnamespace AixiDisjunctive\n"
            "theorem smoke_l1 {A O R : Type} [Fintype O] [Fintype R] [RewardAlphabet R]\n"
            "    {μ : UAI.Environment A (O × R)} (hμ_min : AlwaysMinimalReward μ)\n"
            "    (γ : ℝ) (f : UAI.History A (O × R) → A) (h : UAI.History A (O × R)) :\n"
            "    UAI.expectedReturnForever μ γ f h = 0 := by sorry\n"
            "end AixiDisjunctive\n",
            encoding="utf-8",
        )
        (tmp / "AixiDisjunctive" / "SmokeSolution.lean").write_text(
            "import AixiDisjunctive.Spec\nimport AixiDisjunctive.Decomposition\nnamespace AixiDisjunctive\n"
            "theorem smoke_l1 {A O R : Type} [Fintype O] [Fintype R] [RewardAlphabet R]\n"
            "    {μ : UAI.Environment A (O × R)} (hμ_min : AlwaysMinimalReward μ)\n"
            "    (γ : ℝ) (f : UAI.History A (O × R) → A) (h : UAI.History A (O × R)) :\n"
            "    UAI.expectedReturnForever μ γ f h = 0 :=\n"
            "  L1_minimal_return_eq_zero hμ_min γ f h\n"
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
