# L5 True Environment Posterior Positivity Verified via Martingale Convergence

- **Category:** `verified`

## Verified Module: `wiki/lean/TruePosteriorPositivity.lean` (`L5`)

Proves `true_env_posterior_pos_ae` (`L5_true_env_posterior_pos_ae`):
1. Constructs the discrete prefix-projection filtration `prefixFiltration` (`ℱ t = MeasurableSpace.comap (prefixProj t) inferInstance`), decomposing every `ℱ t`-measurable event into a finite disjoint union of cylinder atoms `{ω | prefixHistory ω t = List.ofFn σ}`.
2. Proves the likelihood-ratio process `Z_t(ω) = (mixtureChronMass M (prefixHistory ω t)).toReal / (chronMass μ (prefixHistory ω t)).toReal` (on policy-consistent positive-mass prefixes, `0` otherwise) is a non-negative `ℱ`-supermartingale under `trajectoryMeasure μ hμ_safe f` (`supermartingale_of_setIntegral_succ_le`) with `eLpNorm (-Z_t) 1 P ≤ 1`.
3. Applies Doob's convergence theorem (`Submartingale.exists_ae_tendsto_of_bdd`) to obtain pathwise upper bounds `Z_t(ω) ≤ B` `P`-a.e., inverting `Z_t` with `0 < (M.weight μComp).toReal` (`computableEnvComplexity_ne_top`) to conclude `ENNReal.ofReal ((M.weight μComp).toReal / B) ≤ posteriorWeight M μComp (prefixHistory ω t)` for all `t : ℕ` `P`-a.e.
