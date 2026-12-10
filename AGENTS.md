# AIXI Disjunctive Formalization — Workspace Rules

This repository formalizes Theorem `disjunctive sequence` from `docs/reference/leuenberger_2026_main.tex` in Lean 4 (`v4.35.0`), adapted from Shirobokov et al. (2026).

## 1. Specification Integrity & Anti-Gaming (MANDATORY)

- **Never modify frozen files:** `AixiDisjunctive/Spec/`, `AixiDisjunctive/Spec.lean`, `AixiDisjunctive/Challenge.lean`, `vendor/uai-lean/`, `comparator.json`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `.agents/hooks.json`, `.claude/settings.json`, `.codex/hooks.json`, `scripts/guard_frozen_spec.py`, `scripts/guard_claude_codex.py`, `scripts/frozen_spec_manifest.json`, and `scripts/verify_local.py`. (Enforced via read-only file modes, SHA-256 manifest checks, harness `PreToolUse` & `Stop` hooks, and the external `aixi-verifier-mcp` vault.)
- **Forbidden constructs:** Never use `axiom`, `opaque`, `@[implemented_by]`, `@[extern]`, `native_decide`, or `Lean.ofReduceBool`. Only standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`) are permitted.
- **No `sorry` in completed modules:** Modules submitted to `wiki/lean/` via `verify_lemma_module` and final submissions to `submit_challenge_solution` must have zero `sorry`s. Only `AixiDisjunctive/Challenge.lean` (frozen) and open sub-goals in `AixiDisjunctive/Decomposition.lean` may use `sorry` during intermediate progress.
- **Authoritative verification:** Only results accepted by `aixi-verifier-mcp` (`verify_lemma_module` or `submit_challenge_solution`) count as verified wiki records.

## 2. Build, Resource Limits & Multi-Agent Orchestration

- **Obey machine-local resource limits (`AGENTS.local.md`):** Before spawning parallel Lean workers or concurrent `lake` / `lean-lsp` processes, read `AGENTS.local.md` (created by `python3 scripts/setup_collaborator.py`) and never exceed its `max_lean_workers` cap (~4–8 GiB RAM per Lean + Mathlib + KolmogorovMathlib process).
- **Use native multi-agent orchestration (capped by `max_lean_workers`):**
  - **Antigravity:** Use `/teamwork` (*Long Proof* blueprint, *benchmark* integrity mode) for multi-lemma campaigns.
  - **Claude Code:** Use native **Agent Teams** (`CLAUDE_CODE_EXPERIMENTAL_AGENT_TEAMS=1` in `.claude/settings.json`) and the worktree-isolated subagents in `.claude/agents/` (`prover-measure`, `prover-computability`, `critic-verifier`).
  - **OpenAI Codex CLI:** Use native **Multi-Agent (`spawn_agent`)** configured in `.codex/config.toml` and `.codex/agents/` (`prover_measure`, `prover_computability`, `critic_verifier`).
  - **Prompt for options when unspecified (`/autoformalize`):** If the user asks to run autoformalization without specifying target lemmas or team mode, follow `.agents/skills/autoformalize/SKILL.md` to prompt them for orchestration mode, target track/lemma, and verification gate first.
- **Always share build caches in new worktrees:** Whenever entering a `git worktree` directory, run `bash scripts/share_lake_cache.sh` before invoking `lake` or `lean-lsp`.
- **Fast inner loop first:** Use `lean-lsp` (`lean_goal`, `lean_diagnostic_messages`, `lean_multi_attempt`, `lean_local_search`, `lean_loogle`, `lean_leansearch`, `lean_hammer_premise`, `lean_verify`) and single-file `PATH="$HOME/.elan/bin:$PATH" lake env lean <file>` rather than full `lake build`.

## 3. Shared Wiki & Conference Workflow

- **Seed clean before every epoch:** Read `wiki/README.md`, `wiki/best/STATUS.json`, `wiki/ideas/dead-end/`, and the latest file in `wiki/conferences/` before editing Lean code.
- **Bank verified modules early:** Prove standalone lemmas in `wiki/lean/*.lean` and verify them with `verify_lemma_module` before wiring them into `AixiDisjunctive/Decomposition.lean`.
- **Structured conferences:** Use `post_conference_entry` (`proposal`, `critique`, `endorsement`, `proof-plan`, `dead-end-alert`) with explicit `reply_to` references instead of standalone status spam.
- **Record dead ends:** Whenever an approach fails due to a mathematical or API obstruction, record a short note via `post_wiki_idea(category="dead-end", ...)`.

## 4. Git & Commits

- Every commit MUST follow Conventional Commits 1.0.0 (e.g., `feat(proof): prove L7 password env return lower bound`).
