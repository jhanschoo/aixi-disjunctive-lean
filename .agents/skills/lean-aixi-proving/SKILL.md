---
name: lean-aixi-proving
description: >-
  Domain cheatsheet mapping UAI (vendored uai-lean), KolmogorovMathlib, Cslib, and Mathlib
  Ionescu–Tulcea / Partrec APIs to the open lemmas L2–L7 in AixiDisjunctive/Decomposition.lean.
  Use when proving any lemma in AixiDisjunctive or wiki/lean/.
---

# Lean 4 AIXI Proving Cheatsheet

## Key Modules & Symbols

- **Rewards & Environments (`AixiDisjunctive/Spec/Basic.lean`, `UAI/Setup/Rewards.lean`)**:
  - `RewardAlphabet.val`, `RewardAlphabet.rMin` (`val = 0`), `RewardAlphabet.rMax` (`val = 1`),
    `rewardsInUnitInterval_percept : UAI.RewardsInUnitInterval (O × R)`.
  - `IsSafeEnvironment μ`, `AlwaysMinimalReward μ`, `passwordEnv μ α`, `passwordEnv_isSafe`.
- **Infinite-Horizon Value & Bellman (`UAI/Returns/InfiniteHorizon.lean`, `UAI/Optimality/InfiniteHorizon.lean`)**:
  - `UAI.expectedReturn`, `UAI.expectedReturnForever`, `UAI.bestReturn`, `UAI.bestReturnForever`.
  - `UAI.bestActionForever`, `UAI.returnOfActionForever_bestActionForever`, `UAI.bestReturnForever_bellman`.
  - `UAI.tendsto_expectedReturnForever`, `UAI.expectedReturnForever_le_bestReturnForever`.
- **Bayesian Mixture (`AixiDisjunctive/Spec/BayesianAIXI.lean`)**:
  - `chronMass`, `chronMass_extend`, `mixtureChronMass`, `posteriorWeight`, `bayesianUniversalEnv`.
- **Kolmogorov & Kraft (`AixiDisjunctive/Spec/ComputableEnv.lean`, `KolmogorovMathlib`)**:
  - `IsComputableEnvironmentIndex`, `IsComputableEnvironmentIndex.env_eq`, `CompSafeEnv`.
  - `KolmogorovMathlib/Solomonoff/MeasureIndex.lean` (pattern for `Nat.Partrec.Code.exists_code`
    and `Denumerable.ofNat Nat.Partrec.Code`).
  - `KolmogorovMathlib/Solomonoff/Convergence.lean` (`ae_tendsto_zero_of_sum_prefixExpectation_sq_le`
    and `lintegral_tsum`).
- **Trajectories (`AixiDisjunctive/Spec/TrajectoryMeasure.lean`, `Mathlib.Probability.Kernel.IonescuTulcea.Traj`)**:
  - `trajectoryMeasure`, `prefixHistory`, `actionStream`.
  - `ProbabilityTheory.Kernel.traj_map_frestrictLe` / `partialTraj` for cylinder probabilities.

## Verification Loop

1. Use `lean-lsp` (`lean_goal`, `lean_diagnostic_messages`, `lean_multi_attempt`, `lean_local_search`).
2. Test standalone files fast: `PATH="/home/jhanschoo/.elan/bin:$PATH" lake env lean wiki/lean/<File>.lean`.
3. Audit axioms locally: `python3 scripts/verify_local.py --check-module wiki/lean/<File>.lean`.
4. Submit to isolated gate via `aixi-verifier-mcp`: `verify_lemma_module` / `submit_challenge_solution`.
