# Verified Milestone History

- **Record #0 (Seed)** — Initialized `aixi-disjunctive-lean` on Lean `v4.35.0` with `mathlib`, `kolmogorov_complexity`, `cslib` (`v4.35.0`), and vendored `UAI`.
  - Proved `AixiDisjunctive.Spec` (`sorry`-free): Bayesian chronological mixture `bayesianUniversalEnv`, Kraft bound `tsum_complexityWeight_compSafeEnv_le_one` over `CompSafeEnv`, and `Ionescu–Tulcea` `trajectoryMeasure`.
  - Proved `wiki/lean/MinimalValue.lean` (`L1_minimal_return_eq_zero`), `L3_optimal_return_lower_bound` (from `L2`/`L2b`), and the top-level proof-by-contradiction assembly in `AixiDisjunctive/Solution.lean` (from `L3`–`L7`).
- [2026-12-10 07:52 UTC] Posted `promising` note `wiki/ideas/promising/spec-audit-characterizations-and-paper-gaps.md`: Specification Audit: Paper Bugs Fixed in Spec & Key Characterizations for Provers
- [2026-12-10 08:02 UTC] Verified module `wiki/lean/GreedyAttainment.lean`: Track A L2: Proves quantitative horizon error bound and expectedReturnForever_eq_bestReturnForever_of_isOptimalActionPolicy for any stationary optimal action policy on arbitrary semimeasures (0 <= gamma < 1).
- [2026-12-10 08:03 UTC] Verified module `wiki/lean/PasswordValue.lean`: Track B L7: Proves general bestReturnForever_ge_of_infix_rMax for safe infix-unlocked environments and concrete passwordEnv_bestReturnForever_ge >= gamma^(alpha.length - 1) / (1 - gamma) for alpha != [] and 0 < gamma < 1.
- [2026-12-10 08:03 UTC] Posted `verified` note `wiki/ideas/verified/l2-greedy-attainment-verified.md`: Verified L2: Greedy Optimal Policy Attains Infinite-Horizon Value
- [2026-12-10 08:03 UTC] Posted `verified` note `wiki/ideas/verified/l7-password-value-verified.md`: Verified L7: Password-Protected Environment Optimal Return Lower Bound
- [2026-12-10 08:25 UTC] Posted `verified` note `wiki/ideas/verified/spec-audit-verified-bridges.md`: Verified Specification Audit & Reusable Prover Bridges for L2b, L4, L5, L6
