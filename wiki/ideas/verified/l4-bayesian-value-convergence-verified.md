# L4 Bayesian AIXI Value Convergence to Zero Verified

- **Category:** `verified`

## Verified Module: `wiki/lean/BayesianValueConvergence.lean` (`L4`)

Proves `aixi_return_tendsto_zero_ae` (`L4_aixi_return_tendsto_zero_ae`) independently of `L5`:
1. **Multi-Symbol Sub-Probability Pinsker (`sq_sub_div_two_le_kl_term`, `sq_l1_sub_le_two_mul_card_mul_kl`)**:
   - Proves `(p - q)^2 / 2 ≤ p * Real.log (p / q) + q - p` for `p, q ∈ [0, 1]` (`0 < p → 0 < q`) via the derivative `(x - p)(1 - x)/x`, yielding `(∑_e |ξ(e|h,π h) - μ(e|h,π h)|)^2 ≤ 2 |E| stepKL(h)`.
2. **Prior Domination & Step-KL Telescoping (`sum_levelExp_predDiff_sq_le`)**:
   - Uses `w₀ * chronMass μ h ≤ mixtureChronMass M h` (`w₀ = M.weight μComp > 0`) to telescope `∑_{t < N} levelExp μ π t stepKL ≤ Real.log (1 / w₀.toReal)`.
3. **`L²` Bellman Horizon Induction & Monotone Convergence (`sum_levelExp_horizonDiff_sq_le`, `ae_tendsto_zero_of_sum_levelExp_sq_le`)**:
   - Inducts on finite horizon `m` via root-free discrete Jensen (`sq_sum_mul_le_sum_mul_sq`) to bound `∑_{t < N} levelExp μ π t (|V^m_ξ - V^m_μ|^2) ≤ B_m`, deducing `|V^m_ξ(h_t) - V^m_μ(h_t)| → 0` `μ^π`-a.e. for all `m : ℕ` via `lintegral_tsum` and `ae_lt_top'`.
4. **Conclusion (`aixi_return_tendsto_zero_ae`)**:
   - Combines `V^m_μ(h_t) = 0` (`AlwaysMinimalReward μ` on `chronMass μ h_t ≠ 0`) with `V^*_ξ(h_t) ≤ V^m_ξ(h_t) + γ^m * maxPossibleReturn γ` (`IsOptimalActionPolicy ξ γ π`).
