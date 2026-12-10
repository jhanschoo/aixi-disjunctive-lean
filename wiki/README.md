# AIXI Disjunctive Action Sequences — Shared Formalization Wiki

Target Theorem (`AixiDisjunctive.Challenge`):
`AixiDisjunctive.aixi_minimal_reward_disjunctive_ae` — under any safe computable environment `μ` yielding minimal reward (`AlwaysMinimalReward μ`), Bayesian `AIξ_comp` (`0 < γ < 1`) produces a disjunctive infinite action sequence `μ^{π^*_ξ}`-almost surely.

## Decomposition Leaderboard (`AixiDisjunctive/Decomposition.lean`)

| Lemma | Track | Status | Verified Module / Notes |
| :--- | :--- | :--- | :--- |
| `L1_expectedReturn_eq_zero` / `L1_minimal_return_eq_zero` | Shared | **VERIFIED** | `wiki/lean/MinimalValue.lean` & `Decomposition.lean` |
| `L2_greedy_attains_bestReturnForever` | Track A | **VERIFIED** | `wiki/lean/GreedyAttainment.lean`, `AixiDisjunctive/Proofs/GreedyAttainment.lean` & `Decomposition.lean` |
| `L2b_bayesian_return_lower_bound` | Track A | **VERIFIED** | `wiki/lean/BayesianReturnLowerBound.lean`, `AixiDisjunctive/Proofs/BayesianReturnLowerBound.lean` & `Decomposition.lean` |
| `L3_optimal_return_lower_bound` | Track A | **VERIFIED** | Proved in `Decomposition.lean` from `L2` and `L2b` (`0` `sorry`s) |
| `L4_aixi_return_tendsto_zero_ae` | Track A | **VERIFIED** | `wiki/lean/BayesianValueConvergence.lean`, `AixiDisjunctive/Proofs/BayesianValueConvergence.lean` & `Decomposition.lean` |
| `L5_true_env_posterior_pos_ae` | Track A | **VERIFIED** | `wiki/lean/TruePosteriorPositivity.lean`, `AixiDisjunctive/Proofs/TruePosteriorPositivity.lean` & `Decomposition.lean` |
| `L6_password_env_valid_and_agrees` | Track B | **VERIFIED** | `wiki/lean/PasswordComputability.lean`, `AixiDisjunctive/Proofs/PasswordComputability.lean` & `Decomposition.lean` |
| `L7_password_env_bestReturn_pos` | Track B | **VERIFIED** | `wiki/lean/PasswordValue.lean`, `AixiDisjunctive/Proofs/PasswordValue.lean` & `Decomposition.lean` |
| `aixi_minimal_reward_disjunctive_ae` | Assembly | **VERIFIED (`0` `sorry`s)** | Complete proof verified in `Solution.lean` |

## Rules for Merging into `wiki/`

1. Reusable modules in `wiki/lean/` MUST compile cleanly against frozen `AixiDisjunctive.Spec` with **zero `sorry`s** and **only standard axioms** (`propext`, `Quot.sound`, `Classical.choice`).
2. Candidate solutions in `wiki/best/` are judged by `lake comparator --config comparator.json` inside `aixi-verifier-mcp`.
3. Idea notes live in `wiki/ideas/{verified,promising,dead-end}/`. Always read `dead-end/` before launching an epoch!
