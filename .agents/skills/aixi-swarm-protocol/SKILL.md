---
name: aixi-swarm-protocol
description: >-
  Coordinate an interactive /swarm session for proving AixiDisjunctive lemmas with at most 2
  parallel Lean provers and 1 read-only critic/verifier. Use only when the user explicitly
  invokes /swarm in this repository.
---

# AIXI Formalization Swarm Protocol

When the user launches `/swarm` in `/home/jhanschoo/src/aixi-disjunctive-lean`:

## Roster (Max 2 Lean Writers to Stay Under 31 GiB RAM)

1. **`prover-measure`** (`workspace: "share"`):
   - Owns Track A (`L2_greedy_attains_bestReturnForever`, `L2b_bayesian_return_lower_bound`,
     `L4_aixi_return_tendsto_zero_ae`, `L5_true_env_posterior_pos_ae`).
   - First command MUST be `bash scripts/share_lake_cache.sh`.
   - Develops proofs in standalone `wiki/lean/<Module>.lean` files first, testing via
     `lean-lsp` or `lake env lean`.
2. **`prover-computability`** (`workspace: "share"`):
   - Owns Track B (`L6_password_env_valid_and_agrees`, `L7_password_env_bestReturn_pos`).
   - First command MUST be `bash scripts/share_lake_cache.sh`.
   - Develops proofs in standalone `wiki/lean/<Module>.lean` files first.
3. **`critic-verifier`** (`workspace: "inherit"`, optional `model: "flash"`):
   - Reads `wiki/` and both provers' proposals, critiques gaps/subtle edge cases (`0 < γ`,
     `ℝ≥0∞` division by `0`, `Primcodable` vs `Encodable`), runs `aixi-verifier-mcp` tools
     (`verify_lemma_module`, `submit_challenge_solution`, `post_conference_entry`), and records
     dead ends (`post_wiki_idea`).

## Rules

- Coordinator loads `swarm_pane` skill before adding workers and writes the swarm plan JSON.
- Workers NEVER edit `AixiDisjunctive/Spec/` or `AixiDisjunctive/Challenge.lean`.
- Every 30–60 minutes (or when either prover finishes a lemma or hits a blocker), hold a
  1-round cross-track critique on the swarm board and mirror the exchange into
  `wiki/conferences/` via `post_conference_entry`.
