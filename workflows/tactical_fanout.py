"""Lightweight flash-tier tactical fan-out over alternative proof sketches for one sub-lemma."""

import json

lemma_name = args["lemma_name"]
context_file = args.get("context_file", "AixiDisjunctive/Decomposition.lean")
sketches = args.get(
    "sketches",
    [
        "Direct induction / filter_upwards / monotone convergence",
        "Rewrite into helper lemma using existing Mathlib/UAI/KolmogorovMathlib theorem",
    ],
)[:2]  # Hard cap at 2 concurrent workers for 31 GiB RAM

SCHEMA = {
    "type": "object",
    "properties": {
        "sketch": {"type": "string"},
        "worked": {"type": "boolean"},
        "lean_snippet": {"type": "string"},
        "notes": {"type": "string"},
    },
    "required": ["sketch", "worked", "lean_snippet", "notes"],
}

phase(f"Tactical Fanout: {lemma_name}")
outcomes = await parallel(
    sketches,
    lambda s: agent(
        prompt=(
            f"Run `bash scripts/share_lake_cache.sh`, inspect `{context_file}`, and test "
            f"proving `{lemma_name}` using this proof strategy:\n{s}\n"
            "Use `lean-lsp` (`lean_multi_attempt` / `lean_goal`) or `lake env lean` on a "
            "scratch file under `/tmp/`. Do NOT edit frozen `Spec/` or `Challenge.lean`."
        ),
        schema=SCHEMA,
        role=f"Tactical ({s[:28]})",
        workspace="share",
        model="flash",
    ),
)
log(json.dumps(outcomes, indent=2))
outcomes
