---
name: autoformalize
description: >-
  Interactive entrypoint for AIXI Disjunctive autoformalization across Antigravity, Claude Code,
  and OpenAI Codex CLI. Inspects open lemmas and local hardware limits, prompts the collaborator
  for target scope, orchestration mode (native multi-agent team vs. prover+critic vs. solo), and
  verification gate, then launches the chosen workflow safely.
---

# Interactive Autoformalization Launcher (`/autoformalize`)

Use this skill whenever the user invokes `/autoformalize` or asks to start/continue autoformalization without having already specified all options.

## Step 1: Read Live Status & Machine Resource Limits

1. Read `wiki/best/STATUS.json` (or call `aixi-verifier-mcp` `get_formalization_status`) and `wiki/ideas/dead-end/` to list which of `L2`, `L2b`, `L4`, `L5` (Track A) and `L6`, `L7` (Track B) remain open.
2. Read `AGENTS.local.md` (if present) to check this machine's **`max_lean_workers`** RAM cap (~4–8 GiB RAM per concurrent Lean + Mathlib + KolmogorovMathlib process). If `AGENTS.local.md` is missing, advise running `python3 scripts/setup_collaborator.py` first or assume `max_lean_workers = 1` until confirmed.

## Step 2: Prompt the Collaborator for Autoformalization Options

Before spawning subagents or running heavy `lake` builds, ask the user (using `AskUserQuestion` / `ask_question` if available, otherwise a concise numbered prompt) to select:

1. **Orchestration Mode** *(recommend the highest tier compatible with `max_lean_workers`)*:
   - **Native Multi-Agent Team** *(requires `max_lean_workers >= 2`)*:
     - *Antigravity:* Recommend invoking `/teamwork` (*Long Proof* blueprint, *benchmark* integrity mode, max `N` concurrent Lean workers, `bash scripts/share_lake_cache.sh` in every worktree, Auditor wired to `aixi-verifier-mcp`).
     - *Claude Code:* Spawn an **Agent Team** (`CLAUDE_CODE_EXPERIMENTAL_AGENT_TEAMS=1`) or parallel worktree subagents (`prover-measure` + `prover-computability`, gated by `critic-verifier`), capping concurrent Lean provers at `max_lean_workers`.
     - *OpenAI Codex CLI:* Use native **`spawn_agent`** multi-agent orchestration (`prover_measure`, `prover_computability`, `critic_verifier` from `.codex/agents/`), respecting `[agents] max_threads`.
   - **Adversarial Prover + Critic Loop** *(works with `max_lean_workers >= 1`, ≥ 16 GiB RAM)*:
     1 Lean prover worktree paired sequentially with a clean-context `critic-verifier`.
   - **Solo Focused Lemma Sprint** *(lowest token & RAM footprint, 1 Lean worker)*:
     Direct interactive proving on a single lemma in the current session using `lean-lsp`.

2. **Target Scope**:
   - **Auto-balanced** (next easiest open Track A + Track B lemmas: e.g. `L2` and `L7` first, then `L2b` and `L6`, then `L5` and `L4`),
   - **Track A only** (Measure Theory, Bellman Returns & Posteriors: `L2`, `L2b`, `L4`, `L5`),
   - **Track B only** (Partrec Computability & Password Environments: `L6`, `L7`), or
   - **Specific single lemma** chosen by the user.

3. **Verification & Deliverable Gate**:
   - **Bank standalone helper module first (Recommended):** Prove a `sorry`-free module in `wiki/lean/<Name>.lean` and verify via `verify_lemma_module` (`verify_local.py --check-module`),
   - **Integrate into `AixiDisjunctive/Decomposition.lean`:** Wire banked helpers into `Decomposition.lean` and run `submit_challenge_solution(progress_only=True)`, or
   - **Final Challenge Gate:** Close remaining `sorry`s to `0` and pass full `lake comparator` via `submit_challenge_solution(progress_only=False)`.

## Step 3: Execute Under Guardrails

- In every git worktree, run `bash scripts/share_lake_cache.sh` before `lake` or `lean-lsp`.
- Never exceed `max_lean_workers` simultaneous Lean processes.
- Never modify frozen files (`AixiDisjunctive/Spec/`, `AixiDisjunctive/Spec.lean`, `AixiDisjunctive/Challenge.lean`, `vendor/uai-lean/`, `comparator.json`).
