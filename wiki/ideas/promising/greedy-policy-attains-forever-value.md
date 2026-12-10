# Promising Strategy: Track A (`L2`, `L2b`, `L4`, `L5`)

- **Category:** `promising`
- **Target Lemmas:** `L2_greedy_attains_bestReturnForever`, `L2b_bayesian_return_lower_bound`, `L4_aixi_return_tendsto_zero_ae`, `L5_true_env_posterior_pos_ae`

## Strategy for `L2` (`expectedReturnForever ν γ f h = bestReturnForever ν γ h` for `hf : IsOptimalActionPolicy ν γ f`)

1. Unroll `UAI.bestReturnForever ν γ h` once via `(hf h).symm` (`bestReturnForever ν γ h = returnOfActionForever ν γ h (f h)`) to get:
   `V^*(h) = ∑ e, ν(e | h, f h) * (r(e) + γ * V^*(h · (f h, e)))`.
2. Induct on `n : ℕ` to show `|V^*(h) - expectedReturn ν γ (Policy.ofStationary f) n h| ≤ γ^n / (1 - γ)` uniformly over all `h`.
3. Take `n → ∞` using `0 ≤ γ < 1` (`tendsto_pow_atTop_nhds_zero_of_lt_one`) and `UAI.tendsto_expectedReturnForever`.

## Strategy for `L2b` (Single-Term Posterior Lower Bound)

1. Prove by induction on `n` that for every `h`, `f`, and `n`:
   `posteriorWeight M i h * ENNReal.ofReal (UAI.expectedReturn (M.env i) γ (Policy.ofStationary f) n h) ≤ ...`
   or directly in `ℝ`: `(posteriorWeight M i h).toReal * expectedReturn (M.env i) ... n h ≤ expectedReturn (bayesianUniversalEnv M) ... n h`.
   Key identity (avoiding infinite sums in `ℝ`): for `ξ(h) > 0`,
   `(M.weight i * chronMass (M.env i) h / ξ(h)) * (M.env i).probabilityReal h a e ≤ (bayesianUniversalEnv M).probabilityReal h a e * (posteriorWeight M i (h.extend a e)).toReal` — actually equality holds on the `i`-th term! Wait: `(M.weight i * ν_i(h · ae) / ξ(h)) = (ξ(h · ae) / ξ(h)) * (M.weight i * ν_i(h · ae) / ξ(h · ae))`!
   By induction on `n`, the RHS telescopes cleanly across `h.extend (f h) e`!
2. Pass to `n → ∞` via `UAI.tendsto_expectedReturnForever`.

## Strategy for `L4` & `L5` (Measure Theory on `trajectoryMeasure`)

- Use `ProbabilityTheory.Kernel.trajMeasure` prefix cylinder probabilities (`partialTraj` / `map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure` in `Mathlib.Probability.Kernel.IonescuTulcea.Traj`):
  - Show that on prefix cylinders of length `t`, `(trajectoryMeasure μ hμ_safe f) {ω | prefixHistory ω t = h} = chronMass μ h` (when `h` agrees with `f`, and `0` otherwise).
  - For `L5`: Define `Z_t(ω) := (chronMass (bayesianUniversalEnv M) (prefixHistory ω t) / chronMass μ (prefixHistory ω t)).toReal` (the inverse likelihood ratio, or `(posteriorWeight M μComp ...)`). Show `(Z_t)` is a nonnegative supermartingale (or bounded `L¹` expectation `∫ Z_t ∂μ^f ≤ 1 / M.weight μComp`), hence converges a.s. to a finite limit (`< ⊤`), so `w(μ | h_{<t}) = M.weight μComp / Z_t` stays bounded below by a positive constant a.e.
  - Note: `KolmogorovMathlib.Solomonoff.Convergence` (`ae_tendsto_zero_of_sum_prefixExpectation_sq_le` + `lintegral_tsum`) provides an alternative direct `ENNReal` KL-telescoping proof avoiding heavy Mathlib martingale machinery if preferred!
