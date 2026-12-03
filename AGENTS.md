# AIXI Disjunctive Formalization — Workspace Rules

This repository formalizes Theorem `disjunctive sequence` from `docs/reference/leuenberger_2026_main.tex` in Lean 4 (`v4.35.0`), adapted from Shirobokov et al. (2026) for Antigravity on a 31 GiB RAM / 20-core workstation and personal usage quotas.

## 1. Specification Integrity & Anti-Gaming (MANDATORY)

- **Never modify frozen files:** `AixiDisjunctive/Spec/`, `AixiDisjunctive/Spec.lean`, `AixiDisjunctive/Challenge.lean`, `vendor/uai-lean/`, `comparator.json`, `lakefile.toml`, `lake-manifest.json`, and `lean-toolchain`. (Enforced by `.agents/hooks.json` and the external `aixi-verifier-mcp` sandbox.)
- **Forbidden constructs:** Never use `axiom`, `opaque`, `@[implemented_by]`, `@[extern]`, `native_decide`, or `Lean.ofReduceBool`. Only standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`) are permitted.
- **No `sorry` in completed modules:** Modules submitted to `wiki/lean/` via `verify_lemma_module` and final submissions to `submit_challenge_solution` must have zero `sorry`s. Only `AixiDisjunctive/Challenge.lean` (frozen) and open sub-goals in `AixiDisjunctive/Decomposition.lean` may use `sorry` during intermediate progress.
- **Authoritative verification:** Only results accepted by `aixi-verifier-mcp` (`verify_lemma_module` or `submit_challenge_solution`) count as verified wiki records.

## 2. Hardware & Quota Discipline (31 GiB RAM, 20 Cores)

- **Maximum 2 concurrent Lean workers:** Never launch more than 2 parallel Lean proof agents or concurrent `lake build` processes (each Lean + Mathlib + KolmogorovMathlib process uses ~4–8 GiB RAM).
- **Always share build caches in new worktrees:** Whenever entering a `workspace: "share"` or `git worktree` directory, run `bash scripts/share_lake_cache.sh` before invoking `lake` or `lean-lsp`.
- **Fast inner loop first:** Use `lean-lsp` (`lean_goal`, `lean_diagnostic_messages`, `lean_multi_attempt`, `lean_local_search`, `lean_loogle`, `lean_leansearch`, `lean_hammer_premise`, `lean_verify`) and single-file `PATH="/home/jhanschoo/.elan/bin:$PATH" lake env lean <file>` rather than full `lake build`.
- **Use lighter models for tactical search:** Use `flash` / `flash_lite` for high-iteration tactic search or syntax repair, reserving `pro`/frontier models for measure-theoretic architecture, conference critiques, and hard `Partrec.Code` proofs.

## 3. Shared Wiki & Conference Workflow

- **Seed clean before every epoch:** Read `wiki/README.md`, `wiki/best/STATUS.json`, `wiki/ideas/dead-end/`, and the latest file in `wiki/conferences/` before editing Lean code.
- **Bank verified modules early:** Prove standalone lemmas in `wiki/lean/*.lean` and verify them with `verify_lemma_module` before wiring them into `AixiDisjunctive/Decomposition.lean`.
- **Structured conferences:** Use `post_conference_entry` (`proposal`, `critique`, `endorsement`, `proof-plan`, `dead-end-alert`) with explicit `reply_to` references instead of standalone status spam.
- **Record dead ends:** Whenever an approach fails due to a mathematical or API obstruction, record a short note via `post_wiki_idea(category="dead-end", ...)`.

## 4. Git & Commits

- Always set `GIT_CONFIG_GLOBAL=/home/jhanschoo/.agent.gitconfig` on `git` commands when not already set in the environment.
- Every commit MUST follow Conventional Commits 1.0.0 (e.g., `feat(proof): prove L7 password env return lower bound`).
