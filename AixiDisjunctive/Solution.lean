/-
Copyright (c) 2026 AIXI Disjunctive Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AIXI Disjunctive Formalization Contributors
-/
import AixiDisjunctive.Spec
import AixiDisjunctive.Decomposition

/-!
# Solution for `AixiDisjunctive.aixi_minimal_reward_disjunctive_ae`

This module proves the exact theorem statement in `AixiDisjunctive.Challenge` using only standard
Lean axioms (`propext`, `Quot.sound`, `Classical.choice`), assembling the completed modular proof
decomposition (`L1`–`L7`) from `AixiDisjunctive.Decomposition` with zero `sorry`s.
-/

namespace AixiDisjunctive

open MeasureTheory Filter Topology
open scoped ENNReal

/-- **Main Challenge Theorem** (assembled from `L3`–`L7`). -/
theorem aixi_minimal_reward_disjunctive_ae
    {A O R : Type*}
    [Fintype A] [Nontrivial A] [DecidableEq A] [Primcodable A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [Fintype O] [Nonempty O] [Primcodable O]
    [MeasurableSpace O] [DiscreteMeasurableSpace O]
    [Fintype R] [Primcodable R]
    [MeasurableSpace R] [DiscreteMeasurableSpace R]
    [RewardAlphabet R]
    (U : Kolmogorov.Map) (hU : Kolmogorov.IsOptimalPrefixConditional U)
    (μ : UAI.Environment A (O × R))
    (hμ_safe : IsSafeEnvironment μ)
    (hμ_comp : IsComputableEnvironment μ)
    (hμ_min : AlwaysMinimalReward μ)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (π : UAI.History A (O × R) → A)
    (hπ : IsOptimalActionPolicy
      (bayesianUniversalEnv (compSafeMixture U hU.isPrefixDecompressor)) γ π) :
    ∀ᵐ ω ∂(trajectoryMeasure μ hμ_safe π),
      actionStream ω ∈ (disjunctiveOmegaLanguage A).toSet := by
  classical
  let M := compSafeMixture (A := A) (E := O × R) U hU.isPrefixDecompressor
  let ξ := bayesianUniversalEnv M
  let μComp : CompSafeEnv A (O × R) := CompSafeEnv.mk μ hμ_safe hμ_comp
  have hL4 := L4_aixi_return_tendsto_zero_ae U hU μ hμ_safe hμ_comp hμ_min hγ0.le hγ1 π hπ
  have hL5 := L5_true_env_posterior_pos_ae U hU μ hμ_safe hμ_comp π
  filter_upwards [hL4, hL5] with ω hω_ret hω_post
  rcases hω_post with ⟨cμ, hcμ_pos, hcμ_bound⟩
  rw [mem_disjunctiveOmegaLanguage_iff]
  by_contra h_not_disj
  unfold IsDisjunctive at h_not_disj
  push Not at h_not_disj
  rcases h_not_disj with ⟨α, hα_never⟩
  have hα_ne : α ≠ [] := by
    intro h_empty
    have h0 := hα_never 0
    simp [h_empty] at h0
  obtain ⟨hν_comp, hν_agree⟩ := L6_password_env_valid_and_agrees μ hμ_comp α
  have hν_safe : IsSafeEnvironment (passwordEnv μ α) := passwordEnv_isSafe hμ_safe α
  let νComp : CompSafeEnv A (O × R) := CompSafeEnv.mk (passwordEnv μ α) hν_safe hν_comp
  have hwν_ne_top : M.weight νComp ≠ ⊤ :=
    Kolmogorov.complexityWeight_ne_top _
  have hwν_pos : 0 < M.weight νComp := by
    change 0 < Kolmogorov.complexityWeight (computableEnvComplexity U νComp)
    exact (Kolmogorov.complexityWeight_pos_iff _).mpr
      (computableEnvComplexity_ne_top U hU νComp)
  have hwν_real_pos : 0 < (M.weight νComp).toReal :=
    ENNReal.toReal_pos hwν_pos.ne' hwν_ne_top
  let δ : ℝ := (M.weight νComp).toReal * cμ * (γ ^ (α.length - 1) / (1 - γ))
  have hγ_pow_pos : 0 < γ ^ (α.length - 1) / (1 - γ) :=
    div_pos (pow_pos hγ0 _) (sub_pos.mpr hγ1)
  have hδ_pos : 0 < δ := mul_pos (mul_pos hwν_real_pos hcμ_pos) hγ_pow_pos
  have h_chron_muComp : chronMass (M.env μComp) = chronMass μ :=
    chronMass_compSafeEnv_mk μ hμ_safe hμ_comp
  have h_chron_nuComp : chronMass (M.env νComp) = chronMass (passwordEnv μ α) :=
    chronMass_compSafeEnv_mk (passwordEnv μ α) hν_safe hν_comp
  have h_lower : ∀ t : ℕ, δ ≤ UAI.bestReturnForever ξ γ (prefixHistory ω t) := by
    intro t
    let h := prefixHistory ω t
    have hμ_le_one : M.weight μComp ≤ 1 := Kolmogorov.complexityWeight_le_one _
    have h_chron_eq : chronMass (M.env νComp) h = chronMass (M.env μComp) h := by
      rw [h_chron_nuComp, h_chron_muComp]
      exact hν_agree ω hα_never t
    have h_post_mu_le_ratio :
        posteriorWeight M μComp h ≤ chronMass (M.env μComp) h / mixtureChronMass M h := by
      unfold posteriorWeight
      rw [div_eq_mul_inv, div_eq_mul_inv]
      gcongr
      calc M.weight μComp * chronMass (M.env μComp) h
          ≤ 1 * chronMass (M.env μComp) h := by gcongr
        _ = chronMass (M.env μComp) h := one_mul _
    have h_post_nu_lower :
        M.weight νComp * ENNReal.ofReal cμ ≤ posteriorWeight M νComp h := by
      calc M.weight νComp * ENNReal.ofReal cμ
          ≤ M.weight νComp * posteriorWeight M μComp h := by
            gcongr
            exact hcμ_bound t
        _ ≤ M.weight νComp * (chronMass (M.env μComp) h / mixtureChronMass M h) := by
            gcongr
        _ = (M.weight νComp * chronMass (M.env νComp) h) / mixtureChronMass M h := by
            rw [h_chron_eq, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
        _ = posteriorWeight M νComp h := rfl
    have h_mu_mass_pos : chronMass (M.env μComp) h ≠ 0 := by
      intro hmass0
      have hc_le := hcμ_bound t
      have hc_eq0 : posteriorWeight M μComp h = 0 := by
        unfold posteriorWeight
        rw [hmass0, mul_zero, ENNReal.zero_div]
      rw [hc_eq0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hc_le
      linarith
    have h_nu_mass_pos : chronMass (M.env νComp) h ≠ 0 := by
      rwa [h_chron_eq]
    have h_post_nu_pos : mixtureChronMass M h ≠ 0 := by
      intro hmix0
      have hprod0 : M.weight μComp * chronMass (M.env μComp) h = 0 := by
        refine le_antisymm ?_ bot_le
        calc M.weight μComp * chronMass (M.env μComp) h
            ≤ mixtureChronMass M h :=
              ENNReal.le_tsum (f := fun j => M.weight j * chronMass (M.env j) h) μComp
          _ = 0 := hmix0
      have hc_le := hcμ_bound t
      have hc_eq0 : posteriorWeight M μComp h = 0 := by
        unfold posteriorWeight
        rw [hprod0, ENNReal.zero_div]
      rw [hc_eq0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hc_le
      linarith
    have h_post_nu_le_one : posteriorWeight M νComp h ≤ 1 := by
      calc posteriorWeight M νComp h
          ≤ ∑' i, posteriorWeight M i h :=
            ENNReal.le_tsum (f := fun i => posteriorWeight M i h) νComp
        _ = 1 := tsum_posteriorWeight_eq_one M h_post_nu_pos
    have h_post_nu_ne_top : posteriorWeight M νComp h ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top h_post_nu_le_one
    have h_toReal_lower :
        (M.weight νComp).toReal * cμ ≤ (posteriorWeight M νComp h).toReal := by
      have h_ofReal :
          ENNReal.ofReal ((M.weight νComp).toReal * cμ) ≤ posteriorWeight M νComp h := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hwν_ne_top]
        exact h_post_nu_lower
      exact (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top h_post_nu_ne_top).mpr h_ofReal
        |>.trans' (by rw [ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg hcμ_pos.le)])
    have h_best_eq :
        UAI.bestReturnForever (M.env νComp) γ h =
          UAI.bestReturnForever (passwordEnv μ α) γ h :=
      bestReturnForever_eq_of_chronMass_eq h_chron_nuComp γ h_nu_mass_pos
    have hL7 := L7_password_env_bestReturn_pos μ hμ_safe α hα_ne hγ0 hγ1 h
    have hL3 := L3_optimal_return_lower_bound M νComp
      rewardsInUnitInterval_percept hγ0.le hγ1 h
    rw [h_best_eq] at hL3
    have h_mul1 :
        (M.weight νComp).toReal * cμ * (γ ^ (α.length - 1) / (1 - γ)) ≤
          (posteriorWeight M νComp h).toReal * (γ ^ (α.length - 1) / (1 - γ)) :=
      mul_le_mul_of_nonneg_right h_toReal_lower hγ_pow_pos.le
    have h_mul2 :
        (posteriorWeight M νComp h).toReal * (γ ^ (α.length - 1) / (1 - γ)) ≤
          (posteriorWeight M νComp h).toReal * UAI.bestReturnForever (passwordEnv μ α) γ h :=
      mul_le_mul_of_nonneg_left hL7 ENNReal.toReal_nonneg
    exact le_trans (le_trans h_mul1 h_mul2) hL3
  have hδ_le_zero : δ ≤ 0 := ge_of_tendsto hω_ret (Eventually.of_forall h_lower)
  linarith

end AixiDisjunctive
