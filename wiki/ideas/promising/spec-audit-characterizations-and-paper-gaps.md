# Specification Audit: Paper Bugs Fixed in Spec & Key Characterizations for Provers

- **Category:** `promising`

## Paper Bugs & Misalignments Identified Against `docs/reference/leuenberger_2026_main.tex`

1. **Missing `0 < γ` hypothesis & flawed counterfactual limit in Paper Theorem 20 (lines 1645–1718):**
   - On line 1711, Leuenberger claims that along the counterfactual trajectory where `α` never appears, `lim_{k → ∞} V^{*ν_μ^α}_{kγ} = r_max`. In fact, at any history `h_{<k}` before `α` has unlocked (e.g. with no non-empty prefix of `α` at the tail of `h_{<k}`), typing `α` yields `|α| - 1` steps of `r_min` before `r_max` unlocks, so normalized `V^*` is `(1 - γ^(|α|-1)) r_min + γ^(|α|-1) r_max` (unnormalized `γ^(|α|-1) / (1 - γ)`), NOT `r_max` when `|α| ≥ 2`.
   - Consequently, when `γ = 0` and `|α| ≥ 2`, `V^{*ν_μ^α}([]) = r_min = 0` and Theorem 20 fails. `Challenge.lean` (`hγ0 : 0 < γ`) and `L7` (`γ^(α.length - 1) / (1 - γ) ≤ bestReturnForever`) fix this bug.
2. **Complexity weight exponent typo in Paper Def. 7 & Def. 14 (lines 818, 1325):**
   - Paper writes `ξ_comp := ∑_{ν ∈ M_comp} ν · 2^{K(ν)}` (missing minus sign; cf. `2^{-K(μ)}` on line 632). `ComputableEnv.lean` uses `2^{-K(ν)}` (`Kolmogorov.complexityWeight`).
3. **Subnormalized prior vs. posterior sum-to-1 tension in Paper Def. 1 & Lemma 15 (lines 588, 1346):**
   - Kraft's inequality gives `W := ∑_ν 2^{-K(ν)} < 1` strictly, so `w(ν | ε) = 2^{-K(ν)}` and `∑_ν w(ν | h) = 1` cannot hold simultaneously without normalizing by `ξ(ε) = W`. `BayesianAIXI.posteriorWeight M i h = (M.weight i * chronMass (M.env i) h) / mixtureChronMass M h` normalizes at all `h` (including `h = []`), making `tsum_posteriorWeight_eq_one` hold everywhere `mixtureChronMass M h ≠ 0`.
4. **Unconditioned history sum typo in Paper Def. 6 & Def. 14 (lines 809, 1320):**
   - Paper defines safe environments via `∀ t, ∑_{h_{1:t}} ν(h_{1:t}) = 1`; summing over all action-percept pairs of length `t` actually yields `|A|^t`. Proper safety conditions on each fixed action sequence (captured step-wise by `IsSafeEnvironment`).

## Critical Spec Semantic Characterizations for Proving Track (`L4`, `L5`, `L6`)

- **Trap Alert (`chronMass (bayesianUniversalEnv M) ≠ mixtureChronMass M`):**
  Because `chronMass ξ [] = 1` while `mixtureChronMass M [] = ∑' i, M.weight i` (strictly `< 1` for `compSafeMixture`), `chronMass (bayesianUniversalEnv M) h` does **not** equal `mixtureChronMass M h`! Instead, whenever `mixtureChronMass M [] ≠ 0`,
  `chronMass (bayesianUniversalEnv M) h * mixtureChronMass M [] = mixtureChronMass M h` for **all** `h`.
- **Multiple minimal-reward symbols in `RewardAlphabet R`:**
  `RewardAlphabet R` permits distinct symbols `r₀ ≠ rMin` with `val r₀ = 0`, and `AlwaysMinimalReward μ` constrains `val r ≠ 0 → chronMass = 0`. Pre-unlock `passwordEnv` must therefore copy `μ` (as `Decomposition.lean` does) rather than forcing `r = rMin`.
- **`bayesianUniversalEnv M` is only safe on reachable histories:**
  At histories with `mixtureChronMass M h = 0`, `(bayesianUniversalEnv M).probability h a e = 0`, so `¬ IsSafeEnvironment (bayesianUniversalEnv M)` whenever a zero-mass history exists, whereas `∑ e, ξ.probability h a e = 1` at all `h` with `mixtureChronMass M h ≠ 0` when all `M.env i` are safe.
- **Exact Ionescu–Tulcea cylinder formula (`TrajectoryMeasure`):**
  `trajectoryMeasure μ hμ f {ω | prefixHistory ω h.length = h} = if IsPolicyConsistent f h then chronMass μ h else 0` (no off-by-one between `Finset.Iic n` in `stepKernel` and `Fin t` in `prefixHistory`).
