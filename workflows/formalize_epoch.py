"""Dynamic workflow for one quota- and RAM-bounded AIXI formalization epoch.

Adapted from Shirobokov et al. (2026) for Antigravity on 31 GiB RAM / personal quotas:
- Phase 1: Seed from wiki (status, dead ends, recent conference).
- Phase 2: Parallel 2-track sprint (Track A: Measure/Value, Track B: Computability/Password)
           with `workspace="share"` and error-isolated `try/except` wrappers so a stalled track
           never cancels the other track.
- Phase 3: Cross-track conference critique (Track A critiques Track B and vice versa).
- Phase 4: Summary & verification instructions for the parent coordinator.
"""

import json

REPO = "/home/jhanschoo/src/aixi-disjunctive-lean"

track_a_target = args.get("track_a_target", "L2_greedy_attains_bestReturnForever")
track_b_target = args.get("track_b_target", "L7_password_env_bestReturn_pos")
session_id = args.get("session_id", "session-001")
worker_model = args.get("worker_model", "inherit")

RESULT_SCHEMA = {
    "type": "object",
    "properties": {
        "track": {"type": "string"},
        "target_lemma": {"type": "string"},
        "status": {"type": "string", "enum": ["proved", "partial", "blocked"]},
        "candidate_file": {"type": "string"},
        "summary": {"type": "string"},
        "dead_end_note": {"type": "string"},
    },
    "required": ["track", "target_lemma", "status", "candidate_file", "summary"],
}

CRITIQUE_SCHEMA = {
    "type": "object",
    "properties": {
        "reviewer": {"type": "string"},
        "critique": {"type": "string"},
        "suggested_fix": {"type": "string"},
    },
    "required": ["reviewer", "critique", "suggested_fix"],
}


async def run_safe_agent(prompt: str, schema: dict, role: str, workspace: str = "share"):
    try:
        return await agent(
            prompt=prompt,
            schema=schema,
            role=role,
            workspace=workspace,
            model=worker_model,
        )
    except Exception as exc:  # noqa: BLE001
        return {
            "track": role,
            "target_lemma": "unknown",
            "status": "blocked",
            "candidate_file": "",
            "summary": f"Agent failed with exception: {exc}",
            "dead_end_note": str(exc),
        }


phase("Seed from Wiki")
wiki_brief = await agent(
    prompt=(
        f"Read {REPO}/wiki/README.md, {REPO}/wiki/best/STATUS.json, all files under "
        f"{REPO}/wiki/ideas/dead-end/, and the latest file under {REPO}/wiki/conferences/. "
        "Return a concise 15-line digest of open lemmas, verified helper modules, and known "
        "traps/dead ends to avoid."
    ),
    schema={"type": "string"},
    role="Wiki Seed Summarizer",
    workspace="inherit",
    model="flash",
)
log("Wiki digest ready.")

phase("Parallel 2-Track Proof Sprint")
track_a_prompt = f"""You are Track A Prover (Measure Theory, Value Convergence & Bayesian Posteriors).
Wiki context:
{wiki_brief}

Instructions:
1. First run `bash scripts/share_lake_cache.sh` in your working directory so you reuse prebuilt .olean caches (do NOT rebuild Mathlib).
2. Read `AixiDisjunctive/Spec.lean`, `AixiDisjunctive/Decomposition.lean`, and `wiki/ideas/promising/greedy-policy-attains-forever-value.md`.
3. Target lemma: `{track_a_target}`.
4. Write a self-contained, `sorry`-free helper Lean file (e.g. `wiki/lean/TrackAHelper.lean` or `AixiDisjunctive/Proofs/TrackA.lean`) proving `{track_a_target}` (or the sharpest nontrivial sub-lemmas toward it), using `lean-lsp` and `PATH="/home/jhanschoo/.elan/bin:$PATH" lake env lean <file>` to iterate fast.
5. Check your file with `python3 scripts/verify_local.py --check-module <file>`.
6. Do NOT modify `AixiDisjunctive/Spec/` or `AixiDisjunctive/Challenge.lean`.
7. Call `finish` with your structured result JSON."""

track_b_prompt = f"""You are Track B Prover (Computability & Password-Protected Environments).
Wiki context:
{wiki_brief}

Instructions:
1. First run `bash scripts/share_lake_cache.sh` in your working directory so you reuse prebuilt .olean caches (do NOT rebuild Mathlib).
2. Read `AixiDisjunctive/Spec.lean`, `AixiDisjunctive/Decomposition.lean`, and `wiki/ideas/promising/partrec-password-env-roadmap.md`.
3. Target lemma: `{track_b_target}`.
4. Write a self-contained, `sorry`-free helper Lean file (e.g. `wiki/lean/TrackBHelper.lean` or `AixiDisjunctive/Proofs/TrackB.lean`) proving `{track_b_target}` (or the sharpest nontrivial sub-lemmas toward it), using `lean-lsp` and `PATH="/home/jhanschoo/.elan/bin:$PATH" lake env lean <file>` to iterate fast.
5. Check your file with `python3 scripts/verify_local.py --check-module <file>`.
6. Do NOT modify `AixiDisjunctive/Spec/` or `AixiDisjunctive/Challenge.lean`.
7. Call `finish` with your structured result JSON."""

results = await parallel(
    [
        ("Track A", track_a_target, track_a_prompt),
        ("Track B", track_b_target, track_b_prompt),
    ],
    lambda item: run_safe_agent(
        prompt=item[2],
        schema=RESULT_SCHEMA,
        role=f"{item[0]} ({item[1]})",
        workspace="share",
    ),
)
log("Sprint results:", json.dumps(results, indent=2))

phase("Cross-Track Conference Critique")
critiques = await parallel(
    [
        ("Track A Critiques Track B", results[1]),
        ("Track B Critiques Track A", results[0]),
    ],
    lambda item: agent(
        prompt=(
            f"Read {REPO}/wiki/ideas/dead-end/ and inspect the other track's epoch report:\n"
            f"{json.dumps(item[1], indent=2)}\n"
            "If candidate_file exists, inspect it. Identify any missing hypotheses, "
            "Lean API pitfalls, or proof-architecture simplifications, and propose a concrete fix."
        ),
        schema=CRITIQUE_SCHEMA,
        role=item[0],
        workspace="inherit",
        model="flash",
    ),
)
log("Conference critiques:", json.dumps(critiques, indent=2))

{
    "session_id": session_id,
    "sprint_results": results,
    "critiques": critiques,
}
