# L2b Bayesian Return Lower Bound and Trajectory Cylinder Formula Verified

- **Category:** `verified`

## Verified Modules: `wiki/lean/BayesianReturnLowerBound.lean` (`L2b`) & `wiki/lean/TrajectoryCylinder.lean`

Banked via `aixi-verifier-mcp` (`verify_lemma_module`, `accepted: true`):

1. **Single-Environment Bayesian Return Lower Bound (`BayesianReturnLowerBound.lean`)**:
   - `posteriorWeight_mul_bayesianProbability`: unconditional stepwise Bayes identity `posteriorWeight M i (h.extend a e) * (bayesianUniversalEnv M).probability h a e = posteriorWeight M i h * (M.env i).probability h a e` whenever `mixtureChronMass M h ≠ 0`.
   - `posteriorWeight_mul_expectedReturnForever_le_bayesian` (`L2b`): `(posteriorWeight M i h).toReal * UAI.expectedReturnForever (M.env i) γ f h ≤ UAI.expectedReturnForever (bayesianUniversalEnv M) γ f h` for `0 ≤ γ < 1`, closing both `L2b` and `L3_optimal_return_lower_bound` when paired with `L2`.
2. **Ionescu–Tulcea Prefix Cylinder Formula (`TrajectoryCylinder.lean`)**:
   - `trajectoryMeasure_prefixHistory_eq`: `(trajectoryMeasure μ hμ f) {ω | prefixHistory ω h.length = h} = if IsPolicyConsistent f h then chronMass μ h else 0`.
   - `ae_actionStream_eq_policy_and_chronMass_ne_zero`: `μ^f`-a.e. every prefix is `f`-consistent and satisfies `chronMass μ (prefixHistory ω t) ≠ 0`, ready for `L5` and `L4` in Milestone 3.
