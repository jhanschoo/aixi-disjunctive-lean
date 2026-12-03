---
name: run-formalization-epoch
description: >-
  Run one quota- and RAM-bounded multi-agent formalization epoch (Track A + Track B +
  cross-team conference + external verifier gate) targeting open lemmas in
  AixiDisjunctive/Decomposition.lean. Use when the user asks to run an epoch, advance the
  AIXI formalization, or orchestrate parallel provers via run_workflow.
---

# Run One AIXI Formalization Epoch

This skill executes a bounded 2-track research epoch adapted to 31 GiB RAM and personal quotas.

## Procedure

1. **Preflight & Seed**:
   - Call `aixi-verifier-mcp` `get_formalization_status` (or read `wiki/README.md` and
     `wiki/best/STATUS.json`).
   - Read `wiki/ideas/dead-end/` and the latest file under `wiki/conferences/`.
2. **Execute Workflow Epoch (`run_workflow`)**:
   - Call `run_workflow` with `ScriptPath: "/home/jhanschoo/src/aixi-disjunctive-lean/workflows/formalize_epoch.py"`.
   - Optionally pass `Args: {"track_a_target": "L2_greedy_attains_bestReturnForever", "track_b_target": "L7_password_env_bestReturn_pos", "session_id": "session-001"}`.
   - Never run more than 2 concurrent Lean workers (`parallel` over at most 2 tracks).
3. **Verify & Bank Results**:
   - For any standalone helper `.lean` file produced by Track A or Track B, submit it via
     `verify_lemma_module` so it is audited in the isolated `frozen-judge` sandbox and saved to
     `wiki/lean/`.
   - If new lemmas in `AixiDisjunctive/Decomposition.lean` compile cleanly, submit via
     `submit_challenge_solution(solution_repo=..., progress_only=True, ...)` to update
     `wiki/best/`; once all `sorry`s are `0`, run `submit_challenge_solution(progress_only=False)`
     to pass the full `lake comparator` gate.
4. **Record Conference & Dead Ends**:
   - Ensure both tracks' critique exchange is logged via `post_conference_entry` and any failed
     proof attempt is recorded via `post_wiki_idea(category="dead-end", ...)`.
