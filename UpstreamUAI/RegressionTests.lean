import UAI
import Mathlib.Data.Fintype.BigOperators

/-!
# Regression Tests for `UAI` Upstream PRs (#1–#8)

Concrete `sorry`-free end-to-end verification covering every issue fixed in PRs 1–3:
1. (#3, #7) Finite product percepts `Unit × Bool` via `instHasRewardProdOfHasReward` alongside
   backwards-compatible `instHasRewardProd` for `Unit × ℝ`, plus Lean `v4.35.0` elaboration.
2. (#1) 2-bandit falsification test: `bayesianCombine` updates posteriors to `(0, 1)`, predicts
   `(M.bayesianCombine).probability h₁ false true = 1`, and learns optimal action `false` via
   `bestActionForever`, whereas `staticStepCombine` remains stuck at `3/5` and picks `true`.
3. (#2, #5, #6) `expectedReturnForever_aixi`, `aixi_isOptimalActionPolicy`,
   `aixi_bestReturnForever_dominates`, `Policy.ofHorizonIndependent`, and
   `isOptimalActionPolicy_iff_expectedReturnForever_eq` across two distinct tie-breaking policies.
4. (#4) Chronological extensionality (`Environment.chronSetoid`, `probability_eq_of_chronMass_eq`,
   `expectedReturn_eq_of_chronMass_eq`, `bestReturn_eq_of_chronMass_eq`,
   `expectedReturnForever_eq_of_chronMass_eq`, `bestReturnForever_eq_of_chronMass_eq`) across two
   unequal environments differing only on an unreachable zero-mass branch.
5. (#8) Negative rewards `[-1, 0]` (`reward false = -1`, `reward true = 0`):
   - On constant `-1` environment: `bestReturnForever = -(1 - γ)⁻¹ < 0`, Bellman equation
     `-(1 - γ)⁻¹ = -1 + γ * -(1 - γ)⁻¹`, and rollout attainment
     `expectedReturnForever_bestActionForever`;
   - On 2-step password environment unlocking `0` after `[true, true]`:
     `returnOfActionForever` at `[]` strictly prefers `true` (`-1`) over `false` (`≤ -1 - γ`).
-/

namespace UAIRegressionTests

open Filter Topology
open scoped ENNReal BigOperators

/-! ## Test 1 (#3, #7): Product Percept `HasReward` Synthesis and `Unit × Bool` -/

section ProductPercepts

#check (inferInstance : UAI.HasReward (Unit × ℝ))

section WithBoolReward
variable [UAI.HasReward Bool]
#check (inferInstance : UAI.HasReward (Unit × Bool))
#check (inferInstance : Fintype (Unit × Bool))
end WithBoolReward

local instance instProdTestBoolReward : UAI.HasReward Bool where
  reward b := if b then 1 else 0

theorem unit_bool_prod_reward_check :
    UAI.RewardsInUnitInterval (Unit × Bool) ∧
      UAI.reward ((), true) = (1 : ℝ) ∧
      UAI.reward ((), false) = (0 : ℝ) := by
  have hb : UAI.RewardsInUnitInterval Bool := fun b => by
    cases b <;> simp [UAI.reward]
  exact ⟨UAI.rewardsInUnitInterval_prod hb, by simp [UAI.reward], by simp [UAI.reward]⟩

end ProductPercepts

/-! ## Test 2 (#1): 2-Bandit Falsification — `bayesianCombine` vs. `staticStepCombine` -/

section TwoBanditFalsification

local instance instBanditBoolReward : UAI.HasReward Bool where
  reward b := if b then 1 else 0

/-- Bandit `ν₀`: deterministically emits `e = a` (`false ↦ false`, `true ↦ true`). -/
noncomputable def bandit0 : UAI.Environment Bool Bool where
  probability _ a e := if e = a then 1 else 0
  totalProbabilityAtMostOne _ a := by cases a <;> simp

/-- Bandit `ν₁`: deterministically emits `e = !a` (`false ↦ true`, `true ↦ false`). -/
noncomputable def bandit1 : UAI.Environment Bool Bool where
  probability _ a e := if e = !a then 1 else 0
  totalProbabilityAtMostOne _ a := by cases a <;> simp

private theorem three_fifths_add_two_fifths :
    ((3 : ℝ≥0∞) / 5) + ((2 : ℝ≥0∞) / 5) = 1 := by
  simp only [div_eq_mul_inv, ← add_mul]
  have h32 : (3 : ℝ≥0∞) + 2 = 5 := by norm_num
  rw [h32]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

/-- 2-bandit mixture placing prior `3/5` on `bandit0` and `2/5` on `bandit1`. -/
noncomputable def twoBanditMixture : UAI.WeightedMixture Bool Bool Bool where
  weight b := if b then (2 : ℝ≥0∞) / 5 else (3 : ℝ≥0∞) / 5
  env b := if b then bandit1 else bandit0
  weight_le_one := by
    rw [tsum_fintype, Fintype.sum_bool]
    simpa [add_comm] using three_fifths_add_two_fifths.le

/-- 1-step history `[(false, true)]` falsifying `bandit0` and confirming `bandit1`. -/
def falsifyingHist : UAI.History Bool Bool :=
  [(false, true)]

private theorem two_fifths_ne_zero : ((2 : ℝ≥0∞) / 5) ≠ 0 := by
  simp [div_eq_mul_inv]

private theorem two_fifths_ne_top : ((2 : ℝ≥0∞) / 5) ≠ ⊤ :=
  ENNReal.div_ne_top (by norm_num) (by norm_num)

private theorem falsifyingHist_chronMass :
    bandit0.chronMass falsifyingHist = 0 ∧
      bandit1.chronMass falsifyingHist = 1 ∧
      twoBanditMixture.mixtureChronMass falsifyingHist = (2 : ℝ≥0∞) / 5 := by
  have hext : falsifyingHist = UAI.History.extend ([] : UAI.History Bool Bool) false true := rfl
  have hc0 : bandit0.chronMass falsifyingHist = 0 := by
    rw [hext, UAI.Environment.chronMass_extend]
    simp [bandit0]
  have hc1 : bandit1.chronMass falsifyingHist = 1 := by
    rw [hext, UAI.Environment.chronMass_extend]
    simp [bandit1]
  have hm : twoBanditMixture.mixtureChronMass falsifyingHist = (2 : ℝ≥0∞) / 5 := by
    unfold UAI.WeightedMixture.mixtureChronMass
    rw [tsum_fintype, Fintype.sum_bool]
    simp [twoBanditMixture, hc0, hc1]
  exact ⟨hc0, hc1, hm⟩

private theorem mixtureChronMass_of_falsified0
    {h' : UAI.History Bool Bool} (hc0 : bandit0.chronMass h' = 0)
    (hc1 : bandit1.chronMass h' = 1) :
    twoBanditMixture.mixtureChronMass h' = (2 : ℝ≥0∞) / 5 := by
  unfold UAI.WeightedMixture.mixtureChronMass
  rw [tsum_fintype, Fintype.sum_bool]
  simp [twoBanditMixture, hc0, hc1]

/-- After 1-step falsification `falsifyingHist = [(false, true)]`,
`twoBanditMixture.bayesianCombine` assigns probability `1` to `(false, true)` and
`bestActionForever` chooses the optimal action `false`, whereas
`twoBanditMixture.staticStepCombine` remains stuck at `3/5` on `(true, true)` and
chooses the suboptimal action `true`. -/
theorem twoBandit_falsification_bayesianCombine_learns_vs_staticStepCombine
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (twoBanditMixture.bayesianCombine).probability falsifyingHist false true = 1 ∧
      (twoBanditMixture.staticStepCombine).probability falsifyingHist true true =
        (3 : ℝ≥0∞) / 5 ∧
      UAI.bestActionForever twoBanditMixture.bayesianCombine γ falsifyingHist = false ∧
      UAI.bestActionForever twoBanditMixture.staticStepCombine γ falsifyingHist = true := by
  have hrew : UAI.RewardsInUnitInterval Bool := fun b => by
    cases b <;> simp [UAI.reward]
  obtain ⟨hc0_init, hc1_init, hm_init⟩ := falsifyingHist_chronMass
  have hbayes_prob_of : ∀ {h' : UAI.History Bool Bool},
      bandit0.chronMass h' = 0 → bandit1.chronMass h' = 1 →
      ∀ (a e : Bool),
        (twoBanditMixture.bayesianCombine).probabilityReal h' a e =
          if e = !a then 1 else 0 := by
    intro h' hc0 hc1 a e
    have hm : twoBanditMixture.mixtureChronMass h' = (2 : ℝ≥0∞) / 5 :=
      mixtureChronMass_of_falsified0 hc0 hc1
    have hc0_ext : bandit0.chronMass (h'.extend a e) = 0 := by
      rw [UAI.Environment.chronMass_extend, hc0, zero_mul]
    have hc1_ext : bandit1.chronMass (h'.extend a e) = if e = !a then 1 else 0 := by
      rw [UAI.Environment.chronMass_extend, hc1, one_mul]
      rfl
    have hm_ext : twoBanditMixture.mixtureChronMass (h'.extend a e) =
        if e = !a then (2 : ℝ≥0∞) / 5 else 0 := by
      unfold UAI.WeightedMixture.mixtureChronMass
      rw [tsum_fintype, Fintype.sum_bool]
      cases hbool : (e == !a) <;>
        simp [twoBanditMixture, hc0_ext, hc1_ext,
          show (e = !a) ↔ (e == !a) = true from beq_iff_eq.symm, hbool]
    simp only [UAI.Environment.probabilityReal, UAI.WeightedMixture.bayesianCombine_probability,
      hm, two_fifths_ne_zero, ↓reduceIte, hm_ext]
    by_cases he : e = !a
    · simp [he, ENNReal.div_self two_fifths_ne_zero two_fifths_ne_top]
    · simp [he]
  have hbayes_prob :
      (twoBanditMixture.bayesianCombine).probability falsifyingHist false true = 1 := by
    simp only [UAI.WeightedMixture.bayesianCombine_probability, hm_init, two_fifths_ne_zero,
      ↓reduceIte]
    have hc0_ext : bandit0.chronMass (falsifyingHist.extend false true) = 0 := by
      rw [UAI.Environment.chronMass_extend, hc0_init, zero_mul]
    have hc1_ext : bandit1.chronMass (falsifyingHist.extend false true) = 1 := by
      rw [UAI.Environment.chronMass_extend, hc1_init, one_mul]
      simp [bandit1]
    rw [mixtureChronMass_of_falsified0 hc0_ext hc1_ext]
    exact ENNReal.div_self two_fifths_ne_zero two_fifths_ne_top
  have hstatic_prob :
      (twoBanditMixture.staticStepCombine).probability falsifyingHist true true =
        (3 : ℝ≥0∞) / 5 := by
    rw [UAI.WeightedMixture.staticStepCombine_probability, tsum_fintype, Fintype.sum_bool]
    simp [twoBanditMixture, bandit0, bandit1]
  have hbayes_opt :
      UAI.bestActionForever twoBanditMixture.bayesianCombine γ falsifyingHist = false := by
    have hbest_n : ∀ (n : ℕ) (h' : UAI.History Bool Bool),
        bandit0.chronMass h' = 0 → bandit1.chronMass h' = 1 →
          UAI.bestReturn twoBanditMixture.bayesianCombine γ n h' =
            ∑ i ∈ Finset.range n, γ ^ i := by
      intro n
      induction n with
      | zero => intro h' _ _; simp
      | succ n ih =>
        intro h' hc0 hc1
        rw [UAI.bestReturn_succ]
        have hact_f :
            UAI.returnOfAction twoBanditMixture.bayesianCombine γ n h' false =
              ∑ i ∈ Finset.range (n + 1), γ ^ i := by
          unfold UAI.returnOfAction
          rw [Fintype.sum_bool, hbayes_prob_of hc0 hc1 false true,
            hbayes_prob_of hc0 hc1 false false]
          have hc0' : bandit0.chronMass (h'.extend false true) = 0 := by
            rw [UAI.Environment.chronMass_extend, hc0, zero_mul]
          have hc1' : bandit1.chronMass (h'.extend false true) = 1 := by
            rw [UAI.Environment.chronMass_extend, hc1, one_mul]
            simp [bandit1]
          rw [ih _ hc0' hc1']
          simp only [Bool.not_false, ↓reduceIte, one_mul, Bool.false_eq_true, zero_mul, add_zero,
            UAI.reward]
          rw [add_comm (1 : ℝ), geom_sum_succ]
        have hact_t :
            UAI.returnOfAction twoBanditMixture.bayesianCombine γ n h' true =
              γ * ∑ i ∈ Finset.range n, γ ^ i := by
          unfold UAI.returnOfAction
          rw [Fintype.sum_bool, hbayes_prob_of hc0 hc1 true true,
            hbayes_prob_of hc0 hc1 true false]
          have hc0' : bandit0.chronMass (h'.extend true false) = 0 := by
            rw [UAI.Environment.chronMass_extend, hc0, zero_mul]
          have hc1' : bandit1.chronMass (h'.extend true false) = 1 := by
            rw [UAI.Environment.chronMass_extend, hc1, one_mul]
            simp [bandit1]
          rw [ih _ hc0' hc1']
          simp [UAI.reward]
        refine le_antisymm ?_ ?_
        · refine Finset.sup'_le _ _ fun a _ => ?_
          cases a with
          | false => rw [hact_f]
          | true =>
            rw [hact_t]
            have hS : γ * ∑ i ∈ Finset.range n, γ ^ i ≤ 1 + γ * ∑ i ∈ Finset.range n, γ ^ i := by
              linarith
            simpa only [add_comm (1 : ℝ), geom_sum_succ] using hS
        · rw [← hact_f]
          exact Finset.le_sup'
            (UAI.returnOfAction twoBanditMixture.bayesianCombine γ n h') (Finset.mem_univ false)
    have hbest_forever : ∀ (h' : UAI.History Bool Bool),
        bandit0.chronMass h' = 0 → bandit1.chronMass h' = 1 →
          UAI.bestReturnForever twoBanditMixture.bayesianCombine γ h' = (1 - γ)⁻¹ := by
      intro h' hc0 hc1
      have hseq : UAI.bestReturnSeq twoBanditMixture.bayesianCombine γ h' =
          fun n => ∑ i ∈ Finset.range n, γ ^ i := by
        funext n
        exact hbest_n n h' hc0 hc1
      have ht1 := UAI.tendsto_bestReturnForever (ν := twoBanditMixture.bayesianCombine)
        hrew hγ0 hγ1 h'
      rw [hseq] at ht1
      exact tendsto_nhds_unique ht1 (hasSum_geometric_of_lt_one hγ0 hγ1).tendsto_sum_nat
    have hc0_ft : bandit0.chronMass (falsifyingHist.extend false true) = 0 := by
      rw [UAI.Environment.chronMass_extend, hc0_init, zero_mul]
    have hc1_ft : bandit1.chronMass (falsifyingHist.extend false true) = 1 := by
      rw [UAI.Environment.chronMass_extend, hc1_init, one_mul]; simp [bandit1]
    have hc0_tf : bandit0.chronMass (falsifyingHist.extend true false) = 0 := by
      rw [UAI.Environment.chronMass_extend, hc0_init, zero_mul]
    have hc1_tf : bandit1.chronMass (falsifyingHist.extend true false) = 1 := by
      rw [UAI.Environment.chronMass_extend, hc1_init, one_mul]; simp [bandit1]
    have hq_f :
        UAI.returnOfActionForever twoBanditMixture.bayesianCombine γ falsifyingHist false =
          1 + γ * (1 - γ)⁻¹ := by
      unfold UAI.returnOfActionForever
      rw [Fintype.sum_bool, hbayes_prob_of hc0_init hc1_init false true,
        hbayes_prob_of hc0_init hc1_init false false, hbest_forever _ hc0_ft hc1_ft]
      simp [UAI.reward]
    have hq_t :
        UAI.returnOfActionForever twoBanditMixture.bayesianCombine γ falsifyingHist true =
          γ * (1 - γ)⁻¹ := by
      unfold UAI.returnOfActionForever
      rw [Fintype.sum_bool, hbayes_prob_of hc0_init hc1_init true true,
        hbayes_prob_of hc0_init hc1_init true false, hbest_forever _ hc0_tf hc1_tf]
      simp [UAI.reward]
    have hmax := UAI.bestActionForever_max twoBanditMixture.bayesianCombine γ falsifyingHist false
    cases hact : UAI.bestActionForever twoBanditMixture.bayesianCombine γ falsifyingHist with
    | false => rfl
    | true =>
      rw [hact, hq_t, hq_f] at hmax
      linarith
  have hstatic_opt :
      UAI.bestActionForever twoBanditMixture.staticStepCombine γ falsifyingHist = true := by
    have hstatic_prob_real : ∀ (h' : UAI.History Bool Bool) (a e : Bool),
        (twoBanditMixture.staticStepCombine).probabilityReal h' a e =
          if e = a then 3 / 5 else 2 / 5 := by
      intro h' a e
      unfold UAI.Environment.probabilityReal
      rw [UAI.WeightedMixture.staticStepCombine_probability, tsum_fintype, Fintype.sum_bool]
      cases a <;> cases e <;>
        simp [twoBanditMixture, bandit0, bandit1, ENNReal.toReal_div]
    have hbest_n : ∀ (n : ℕ) (h' : UAI.History Bool Bool),
        UAI.bestReturn twoBanditMixture.staticStepCombine γ n h' =
          (3 / 5 : ℝ) * ∑ i ∈ Finset.range n, γ ^ i := by
      intro n
      induction n with
      | zero => intro h'; simp
      | succ n ih =>
        intro h'
        rw [UAI.bestReturn_succ]
        have hact_t :
            UAI.returnOfAction twoBanditMixture.staticStepCombine γ n h' true =
              (3 / 5 : ℝ) * ∑ i ∈ Finset.range (n + 1), γ ^ i := by
          unfold UAI.returnOfAction
          rw [Fintype.sum_bool, hstatic_prob_real h' true true, hstatic_prob_real h' true false,
            ih (h'.extend true true), ih (h'.extend true false)]
          simp only [↓reduceIte, Bool.false_eq_true, UAI.reward]
          rw [add_comm (1 : ℝ), geom_sum_succ]
          ring
        have hact_f :
            UAI.returnOfAction twoBanditMixture.staticStepCombine γ n h' false =
              (2 / 5 : ℝ) + γ * ((3 / 5 : ℝ) * ∑ i ∈ Finset.range n, γ ^ i) := by
          unfold UAI.returnOfAction
          rw [Fintype.sum_bool, hstatic_prob_real h' false true, hstatic_prob_real h' false false,
            ih (h'.extend false true), ih (h'.extend false false)]
          simp [UAI.reward]
          ring
        refine le_antisymm ?_ ?_
        · refine Finset.sup'_le _ _ fun a _ => ?_
          cases a with
          | true => rw [hact_t]
          | false =>
            rw [hact_f]
            have hle : (2 / 5 : ℝ) + γ * ((3 / 5 : ℝ) * ∑ i ∈ Finset.range n, γ ^ i) ≤
                (3 / 5 : ℝ) * (γ * ∑ i ∈ Finset.range n, γ ^ i + 1) := by
              linarith
            simpa only [geom_sum_succ] using hle
        · rw [← hact_t]
          exact Finset.le_sup'
            (UAI.returnOfAction twoBanditMixture.staticStepCombine γ n h') (Finset.mem_univ true)
    have hbest_forever : ∀ h' : UAI.History Bool Bool,
        UAI.bestReturnForever twoBanditMixture.staticStepCombine γ h' =
          (3 / 5 : ℝ) * (1 - γ)⁻¹ := by
      intro h'
      have hseq : UAI.bestReturnSeq twoBanditMixture.staticStepCombine γ h' =
          fun n => (3 / 5 : ℝ) * ∑ i ∈ Finset.range n, γ ^ i := by
        funext n
        exact hbest_n n h'
      have ht1 := UAI.tendsto_bestReturnForever (ν := twoBanditMixture.staticStepCombine)
        hrew hγ0 hγ1 h'
      rw [hseq] at ht1
      exact tendsto_nhds_unique ht1
        (((hasSum_geometric_of_lt_one hγ0 hγ1).tendsto_sum_nat).const_mul (3 / 5 : ℝ))
    have hq_t :
        UAI.returnOfActionForever twoBanditMixture.staticStepCombine γ falsifyingHist true =
          (3 / 5 : ℝ) + γ * ((3 / 5 : ℝ) * (1 - γ)⁻¹) := by
      unfold UAI.returnOfActionForever
      rw [Fintype.sum_bool, hstatic_prob_real falsifyingHist true true,
        hstatic_prob_real falsifyingHist true false, hbest_forever, hbest_forever]
      simp [UAI.reward]
      ring
    have hq_f :
        UAI.returnOfActionForever twoBanditMixture.staticStepCombine γ falsifyingHist false =
          (2 / 5 : ℝ) + γ * ((3 / 5 : ℝ) * (1 - γ)⁻¹) := by
      unfold UAI.returnOfActionForever
      rw [Fintype.sum_bool, hstatic_prob_real falsifyingHist false true,
        hstatic_prob_real falsifyingHist false false, hbest_forever, hbest_forever]
      simp [UAI.reward]
      ring
    have hmax := UAI.bestActionForever_max twoBanditMixture.staticStepCombine γ falsifyingHist true
    cases hact : UAI.bestActionForever twoBanditMixture.staticStepCombine γ falsifyingHist with
    | true => rfl
    | false =>
      rw [hact, hq_f, hq_t] at hmax
      linarith
  exact ⟨hbayes_prob, hstatic_prob, hbayes_opt, hstatic_opt⟩

end TwoBanditFalsification

/-! ## Test 3 (#2, #5, #6): AIXI Attainment, `IsOptimalActionPolicy`, & Tie-Breaking -/

section OptimalActionPoliciesAndAIXI

local instance instUnitBoolHasReward : UAI.HasReward Bool where
  reward b := if b then 1 else 0

/-- Deterministic environment always emitting `((), false)` (zero reward for every action). -/
noncomputable def tiedZeroEnv : UAI.Environment Bool (Unit × Bool) where
  probability _ _ p := if p = ((), false) then 1 else 0
  totalProbabilityAtMostOne _ _ := by simp [Finset.sum_ite_eq']

private theorem sum_unit_bool (g : Unit × Bool → ℝ) :
    (∑ e : Unit × Bool, g e) = g ((), false) + g ((), true) := by
  rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool, add_comm]

/-- Two distinct deterministic policies both satisfy `IsOptimalActionPolicy` on
`tiedZeroEnv` and attain `expectedReturnForever = bestReturnForever` via
`isOptimalActionPolicy_iff_expectedReturnForever_eq`. -/
theorem two_distinct_optimal_policies_attain_bestReturnForever :
    ∃ (π₁ π₂ : UAI.History Bool (Unit × Bool) → Bool),
      π₁ ≠ π₂ ∧
        UAI.IsOptimalActionPolicy tiedZeroEnv (1 / 2) π₁ ∧
        UAI.IsOptimalActionPolicy tiedZeroEnv (1 / 2) π₂ ∧
        (∀ h, UAI.expectedReturnForever tiedZeroEnv (1 / 2) π₁ h =
          UAI.bestReturnForever tiedZeroEnv (1 / 2) h) ∧
        (∀ h, UAI.expectedReturnForever tiedZeroEnv (1 / 2) π₂ h =
          UAI.bestReturnForever tiedZeroEnv (1 / 2) h) := by
  let π₁ : UAI.History Bool (Unit × Bool) → Bool := fun _ => false
  let π₂ : UAI.History Bool (Unit × Bool) → Bool := fun _ => true
  have hne : π₁ ≠ π₂ := by
    intro heq
    have h0 := congr_fun heq []
    simp [π₁, π₂] at h0
  have hexp0 : ∀ (f : UAI.History Bool (Unit × Bool) → Bool) (n : ℕ)
      (h : UAI.History Bool (Unit × Bool)),
      UAI.expectedReturn tiedZeroEnv (1 / 2) (UAI.Policy.ofHorizonIndependent f) n h = 0 := by
    intro f n
    induction n with
    | zero => intro h; simp
    | succ n ih =>
      intro h
      rw [UAI.expectedReturn_succ, sum_unit_bool]
      have hp_f : tiedZeroEnv.probabilityReal h (f h) ((), false) = 1 := by
        simp [UAI.Environment.probabilityReal, tiedZeroEnv]
      have hp_t : tiedZeroEnv.probabilityReal h (f h) ((), true) = 0 := by
        simp [UAI.Environment.probabilityReal, tiedZeroEnv]
      rw [UAI.Policy.ofHorizonIndependent_apply, hp_f, hp_t,
        ih (h.extend (f h) ((), false)), ih (h.extend (f h) ((), true))]
      simp [UAI.reward]
  have hbest0 : ∀ (n : ℕ) (h : UAI.History Bool (Unit × Bool)),
      UAI.bestReturn tiedZeroEnv (1 / 2) n h = 0 := by
    intro n
    induction n with
    | zero => intro h; simp
    | succ n ih =>
      intro h
      rw [UAI.bestReturn_succ]
      have hact : ∀ a : Bool, UAI.returnOfAction tiedZeroEnv (1 / 2) n h a = 0 := by
        intro a
        unfold UAI.returnOfAction
        rw [sum_unit_bool]
        have hp_f : tiedZeroEnv.probabilityReal h a ((), false) = 1 := by
          simp [UAI.Environment.probabilityReal, tiedZeroEnv]
        have hp_t : tiedZeroEnv.probabilityReal h a ((), true) = 0 := by
          simp [UAI.Environment.probabilityReal, tiedZeroEnv]
        rw [hp_f, hp_t, ih (h.extend a ((), false)), ih (h.extend a ((), true))]
        simp [UAI.reward]
      simp_rw [hact]
      exact Finset.sup'_const Finset.univ_nonempty 0
  have heq_ret : ∀ (f : UAI.History Bool (Unit × Bool) → Bool)
      (h : UAI.History Bool (Unit × Bool)),
      UAI.expectedReturnForever tiedZeroEnv (1 / 2) f h =
        UAI.bestReturnForever tiedZeroEnv (1 / 2) h := by
    intro f h
    unfold UAI.expectedReturnForever UAI.expectedReturnSeq UAI.bestReturnForever UAI.bestReturnSeq
    simp_rw [hexp0 f, hbest0]
  have hiff₁ := (UAI.isOptimalActionPolicy_iff_expectedReturnForever_eq
    (ν := tiedZeroEnv) (γ := 1 / 2) (by norm_num) (by norm_num) π₁).mpr (heq_ret π₁)
  have hiff₂ := (UAI.isOptimalActionPolicy_iff_expectedReturnForever_eq
    (ν := tiedZeroEnv) (γ := 1 / 2) (by norm_num) (by norm_num) π₂).mpr (heq_ret π₂)
  exact ⟨π₁, π₂, hne, hiff₁, hiff₂, heq_ret π₁, heq_ret π₂⟩

/-- End-to-end check for `expectedReturnForever_aixi`, `aixi_isOptimalActionPolicy`,
`Policy.ofHorizonIndependent`, and `aixi_bestReturnForever_dominates`. -/
theorem aixi_rollout_and_dominance_check
    (U : Kolmogorov.Map) (hU : Kolmogorov.IsPrefixDecompressor U)
    (z : Kolmogorov.BitString)
    (env : Kolmogorov.BitString → UAI.Environment Bool (Unit × Bool))
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (x : Kolmogorov.BitString) (h : UAI.History Bool (Unit × Bool)) :
    UAI.aixi U hU z env γ =
        UAI.Policy.ofHorizonIndependent
          (UAI.bestActionForever (UAI.universalEnvironment U hU z env) γ) ∧
      UAI.IsOptimalActionPolicy (UAI.universalEnvironment U hU z env) γ
        (UAI.bestActionForever (UAI.universalEnvironment U hU z env) γ) ∧
      UAI.expectedReturnForever (UAI.universalEnvironment U hU z env) γ
          (UAI.bestActionForever (UAI.universalEnvironment U hU z env) γ) h =
        UAI.bestReturnForever (UAI.universalEnvironment U hU z env) γ h ∧
      ((UAI.complexityMixture U hU z env).posteriorWeight x h).toReal *
          UAI.bestReturnForever (env x) γ h ≤
        UAI.bestReturnForever (UAI.universalEnvironment U hU z env) γ h := by
  have hrew : UAI.RewardsInUnitInterval (Unit × Bool) :=
    UAI.rewardsInUnitInterval_prod (fun b => by cases b <;> simp [UAI.reward])
  exact ⟨rfl, UAI.aixi_isOptimalActionPolicy U hU z env hγ0 hγ1,
    UAI.expectedReturnForever_aixi U hU z env hγ0 hγ1 h,
    UAI.aixi_bestReturnForever_dominates U hU z env hrew hγ0 hγ1 x h⟩

end OptimalActionPoliciesAndAIXI

/-! ## Test 4 (#4): Chronological Extensionality on Unreachable Zero-Mass Branches -/

section ChronologicalExtensionalityTest

local instance instExtBoolHasReward : UAI.HasReward Bool where
  reward b := if b then 1 else 0

/-- Environment 1: deterministically emits `false` everywhere, including on the
unreachable branch `[(false, true)]`. -/
noncomputable def envUnreachable0 : UAI.Environment Bool Bool where
  probability _ _ e := if e = false then 1 else 0
  totalProbabilityAtMostOne _ _ := by simp

/-- Environment 2: identical to `envUnreachable0` everywhere *except* on the
unreachable zero-mass history `[(false, true)]`, where it emits `true`. -/
noncomputable def envUnreachable1 : UAI.Environment Bool Bool where
  probability h _ e :=
    if h = [(false, true)] then (if e = true then 1 else 0)
    else (if e = false then 1 else 0)
  totalProbabilityAtMostOne h _ := by
    by_cases hh : h = [(false, true)] <;> simp [hh]

private theorem chronMass_envUnreachable0_eq (h : UAI.History Bool Bool) :
    envUnreachable0.chronMass h = if h.all (fun p => !p.2) then 1 else 0 := by
  induction h using List.reverseRecOn with
  | nil => simp
  | append_singleton h ae ih =>
    rcases ae with ⟨a, e⟩
    have hext : h ++ [(a, e)] = UAI.History.extend h a e := rfl
    rw [hext, UAI.Environment.chronMass_extend, ih]
    have hall : (UAI.History.extend h a e).all (fun p => !p.2) =
        (h.all (fun p => !p.2) && !e) := by
      simp [UAI.History.extend]
    rw [hall]
    cases hb : h.all (fun p => !p.2) <;> cases e <;> simp [envUnreachable0]

private theorem chronMass_envUnreachable1_eq (h : UAI.History Bool Bool) :
    envUnreachable1.chronMass h = if h.all (fun p => !p.2) then 1 else 0 := by
  induction h using List.reverseRecOn with
  | nil => simp
  | append_singleton h ae ih =>
    rcases ae with ⟨a, e⟩
    have hext : h ++ [(a, e)] = UAI.History.extend h a e := rfl
    rw [hext, UAI.Environment.chronMass_extend, ih]
    have hall : (UAI.History.extend h a e).all (fun p => !p.2) =
        (h.all (fun p => !p.2) && !e) := by
      simp [UAI.History.extend]
    rw [hall]
    cases hb : h.all (fun p => !p.2)
    · simp
    · have hne : h ≠ [(false, true)] := by
        intro heq
        subst heq
        simp at hb
      cases e <;> simp [envUnreachable1, hne]

/-- `envUnreachable0 ≠ envUnreachable1`, yet they belong to the same
`Environment.chronSetoid` equivalence class and therefore induce identical
`expectedReturn`, `bestReturn`, `expectedReturnForever`, and `bestReturnForever`
at every reachable history (e.g. `[]`). -/
theorem chronExtensionality_unreachable_branch_test
    (γ : ℝ) (π : UAI.Policy Bool Bool) (f : UAI.History Bool Bool → Bool) (n : ℕ) :
    envUnreachable0 ≠ envUnreachable1 ∧
      (UAI.Environment.chronSetoid Bool Bool).r envUnreachable0 envUnreachable1 ∧
      UAI.expectedReturn envUnreachable0 γ π n [] =
        UAI.expectedReturn envUnreachable1 γ π n [] ∧
      UAI.bestReturn envUnreachable0 γ n [] =
        UAI.bestReturn envUnreachable1 γ n [] ∧
      UAI.expectedReturnForever envUnreachable0 γ f [] =
        UAI.expectedReturnForever envUnreachable1 γ f [] ∧
      UAI.bestReturnForever envUnreachable0 γ [] =
        UAI.bestReturnForever envUnreachable1 γ [] := by
  have hne : envUnreachable0 ≠ envUnreachable1 := by
    intro h
    have hp := congr_arg (fun ν : UAI.Environment Bool Bool =>
      ν.probability [(false, true)] false true) h
    simp [envUnreachable0, envUnreachable1] at hp
  have heq : envUnreachable0.chronMass = envUnreachable1.chronMass := by
    funext h
    rw [chronMass_envUnreachable0_eq, chronMass_envUnreachable1_eq]
  have h0 : envUnreachable0.chronMass [] ≠ 0 := by simp
  exact ⟨hne, heq,
    UAI.expectedReturn_eq_of_chronMass_eq heq γ π n h0,
    UAI.bestReturn_eq_of_chronMass_eq heq γ n h0,
    UAI.expectedReturnForever_eq_of_chronMass_eq heq γ f h0,
    UAI.bestReturnForever_eq_of_chronMass_eq heq γ h0⟩

end ChronologicalExtensionalityTest

/-! ## Test 5 (#8): Negative Rewards `[-1, 0]` (`reward false = -1, reward true = 0`) -/

section NegativeRewardsTests

local instance instNegBoolHasReward : UAI.HasReward Bool where
  reward b := if b then 0 else -1

/-- Deterministic environment emitting `false` (`reward = -1`) at every step. -/
noncomputable def constNegOneEnv : UAI.Environment Bool Bool where
  probability _ _ e := if e = false then 1 else 0
  totalProbabilityAtMostOne _ _ := by simp

private theorem bestReturn_constNegOneEnv (γ : ℝ) :
    ∀ (n : ℕ) (h : UAI.History Bool Bool),
      UAI.bestReturn constNegOneEnv γ n h = -∑ i ∈ Finset.range n, γ ^ i := by
  intro n
  induction n with
  | zero => intro h; simp
  | succ n ih =>
    intro h
    rw [UAI.bestReturn_succ]
    have hact : ∀ a : Bool, UAI.returnOfAction constNegOneEnv γ n h a =
        -∑ i ∈ Finset.range (n + 1), γ ^ i := by
      intro a
      unfold UAI.returnOfAction
      rw [Fintype.sum_bool]
      have hp_f : constNegOneEnv.probabilityReal h a false = 1 := by
        simp [UAI.Environment.probabilityReal, constNegOneEnv]
      have hp_t : constNegOneEnv.probabilityReal h a true = 0 := by
        simp [UAI.Environment.probabilityReal, constNegOneEnv]
      rw [hp_f, hp_t, ih (h.extend a true), ih (h.extend a false)]
      simp only [UAI.reward, ↓reduceIte, Bool.false_eq_true, zero_mul, zero_add, one_mul]
      rw [geom_sum_succ]
      ring
    simp_rw [hact]
    exact Finset.sup'_const Finset.univ_nonempty _

/-- Under negative rewards `[-1, 0]`, on `constNegOneEnv` for every `0 ≤ γ < 1`:
1. `bestReturnForever constNegOneEnv γ h = -(1 - γ)⁻¹ < 0` (NOT clamped to `0`!);
2. `bestReturnForever_bellman_of_lt_one` holds: `-(1 - γ)⁻¹ = -1 + γ * -(1 - γ)⁻¹`;
3. `expectedReturnForever_bestActionForever` holds (`expectedReturnForever = -(1 - γ)⁻¹`). -/
theorem negative_reward_constNegOne_bellman_and_attainment
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (h : UAI.History Bool Bool) :
    UAI.bestReturnForever constNegOneEnv γ h = -(1 - γ)⁻¹ ∧
      UAI.bestReturnForever constNegOneEnv γ h < 0 ∧
      -(1 - γ)⁻¹ = (-1 : ℝ) + γ * -(1 - γ)⁻¹ ∧
      UAI.bestReturnForever constNegOneEnv γ h =
        Finset.univ.sup' Finset.univ_nonempty
          (UAI.returnOfActionForever constNegOneEnv γ h) ∧
      UAI.expectedReturnForever constNegOneEnv γ
          (UAI.bestActionForever constNegOneEnv γ) h = -(1 - γ)⁻¹ := by
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ1.ne'
  have hbf : UAI.bestReturnForever constNegOneEnv γ h = -(1 - γ)⁻¹ := by
    have ht1 := UAI.tendsto_bestReturnForever_of_lt_one (ν := constNegOneEnv) hγ0 hγ1 h
    have hseq : UAI.bestReturnSeq constNegOneEnv γ h =
        fun n => -∑ i ∈ Finset.range n, γ ^ i := by
      funext n
      exact bestReturn_constNegOneEnv γ n h
    rw [hseq] at ht1
    exact tendsto_nhds_unique ht1 ((hasSum_geometric_of_lt_one hγ0 hγ1).tendsto_sum_nat.neg)
  have hneg : UAI.bestReturnForever constNegOneEnv γ h < 0 := by
    rw [hbf]
    have hpos : 0 < (1 - γ)⁻¹ := inv_pos.mpr (sub_pos.mpr hγ1)
    linarith
  have hbell_eq : -(1 - γ)⁻¹ = (-1 : ℝ) + γ * -(1 - γ)⁻¹ := by
    field_simp [h1γ]
    ring
  have hbell := UAI.bestReturnForever_bellman_of_lt_one (ν := constNegOneEnv) hγ0 hγ1 h
  have hatt : UAI.expectedReturnForever constNegOneEnv γ
      (UAI.bestActionForever constNegOneEnv γ) h = -(1 - γ)⁻¹ := by
    rw [UAI.expectedReturnForever_bestActionForever hγ0 hγ1 h, hbf]
  exact ⟨hbf, hneg, hbell_eq, hbell, hatt⟩

/-- 2-step password environment (`α = [true, true]`) with rewards in `[-1, 0]`:
emits `((), true)` (reward `0`) once `[true, true]` has appeared as a contiguous
infix of the action sequence `h.map Prod.fst ++ [a]`, and `((), false)` (reward `-1`)
beforehand. -/
noncomputable def twoStepPasswordNegEnv : UAI.Environment Bool (Unit × Bool) where
  probability h a p :=
    if [true, true] <:+: (h.map Prod.fst ++ [a]) then
      if p = ((), true) then 1 else 0
    else
      if p = ((), false) then 1 else 0
  totalProbabilityAtMostOne h a := by
    by_cases hinf : [true, true] <:+: (h.map Prod.fst ++ [a]) <;>
      simp [hinf, Finset.sum_ite_eq']

private theorem sum_unit_bool' (g : Unit × Bool → ℝ) :
    (∑ e : Unit × Bool, g e) = g ((), false) + g ((), true) := by
  rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool, add_comm]

private theorem bestReturn_nonpos_of_nonpos_reward
    {A E : Type*} [Fintype A] [Nonempty A] [Fintype E] [UAI.HasReward E]
    (hnonpos : ∀ e : E, UAI.reward e ≤ 0)
    (ν : UAI.Environment A E) {γ : ℝ} (hγ0 : 0 ≤ γ) :
    ∀ (n : ℕ) (h : UAI.History A E), UAI.bestReturn ν γ n h ≤ 0 := by
  intro n
  induction n with
  | zero => intro h; simp
  | succ n ih =>
    intro h
    rw [UAI.bestReturn_succ]
    refine Finset.sup'_le _ _ fun a _ => ?_
    unfold UAI.returnOfAction
    refine Finset.sum_nonpos fun e _ => ?_
    refine mul_nonpos_of_nonneg_of_nonpos (ν.probabilityReal_nonneg h a e) ?_
    have hv : γ * UAI.bestReturn ν γ n (h.extend a e) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hγ0 (ih _)
    linarith [hnonpos e]

/-- On `twoStepPasswordNegEnv` with negative rewards `[-1, 0]`, for every `0 < γ < 1`,
one-step lookahead `returnOfActionForever` at `[]` strictly prefers `true` (`-1`,
progressing toward the 2-step password) over `false` (`≤ -1 - γ`). -/
theorem negative_reward_twoStepPassword_prefers_true
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    UAI.returnOfActionForever twoStepPasswordNegEnv γ [] true = -1 ∧
      UAI.returnOfActionForever twoStepPasswordNegEnv γ [] false ≤ -1 - γ ∧
      UAI.returnOfActionForever twoStepPasswordNegEnv γ [] false <
        UAI.returnOfActionForever twoStepPasswordNegEnv γ [] true := by
  have hnonpos : ∀ e : Unit × Bool, UAI.reward e ≤ 0 := by
    rintro ⟨⟨⟩, b⟩
    cases b <;> simp [UAI.reward]
  have h_unlocked : ∀ (n : ℕ) (h' : UAI.History Bool (Unit × Bool)),
      [true, true] <:+: h'.map Prod.fst →
        UAI.bestReturn twoStepPasswordNegEnv γ n h' = 0 := by
    intro n
    induction n with
    | zero => intro h' _; simp
    | succ n ih =>
      intro h' hinf
      have h_inf_ext : ∀ a : Bool, [true, true] <:+: (h'.map Prod.fst ++ [a]) := by
        intro a
        rcases hinf with ⟨s, t, ht⟩
        exact ⟨s, t ++ [a], by simpa [List.append_assoc] using congr_arg (· ++ [a]) ht⟩
      rw [UAI.bestReturn_succ]
      have hact : ∀ a : Bool, UAI.returnOfAction twoStepPasswordNegEnv γ n h' a = 0 := by
        intro a
        unfold UAI.returnOfAction
        rw [sum_unit_bool']
        have hp_f : twoStepPasswordNegEnv.probabilityReal h' a ((), false) = 0 := by
          simp [UAI.Environment.probabilityReal, twoStepPasswordNegEnv, h_inf_ext a]
        have hp_t : twoStepPasswordNegEnv.probabilityReal h' a ((), true) = 1 := by
          simp [UAI.Environment.probabilityReal, twoStepPasswordNegEnv, h_inf_ext a]
        have hinf_next : [true, true] <:+: (h'.extend a ((), true)).map Prod.fst := by
          simpa [UAI.History.extend] using h_inf_ext a
        rw [hp_f, hp_t, ih _ hinf_next]
        simp [UAI.reward]
      simp_rw [hact]
      exact Finset.sup'_const Finset.univ_nonempty 0
  let h_true1 : UAI.History Bool (Unit × Bool) := [(true, ((), false))]
  have h_oneTrue_best : ∀ n : ℕ, UAI.bestReturn twoStepPasswordNegEnv γ n h_true1 = 0 := by
    intro n
    cases n with
    | zero => simp
    | succ n =>
      have hinf1 : [true, true] <:+: (h_true1.map Prod.fst ++ [true]) :=
        ⟨[], [], by simp [h_true1]⟩
      have hinf_next : [true, true] <:+: (h_true1.extend true ((), true)).map Prod.fst := by
        simpa [UAI.History.extend] using hinf1
      have hret_t : UAI.returnOfAction twoStepPasswordNegEnv γ n h_true1 true = 0 := by
        unfold UAI.returnOfAction
        rw [sum_unit_bool']
        have hp_f : twoStepPasswordNegEnv.probabilityReal h_true1 true ((), false) = 0 := by
          simp [UAI.Environment.probabilityReal, twoStepPasswordNegEnv, hinf1]
        have hp_t : twoStepPasswordNegEnv.probabilityReal h_true1 true ((), true) = 1 := by
          simp [UAI.Environment.probabilityReal, twoStepPasswordNegEnv, hinf1]
        rw [hp_f, hp_t, h_unlocked n _ hinf_next]
        simp [UAI.reward]
      refine le_antisymm
        (bestReturn_nonpos_of_nonpos_reward hnonpos twoStepPasswordNegEnv hγ0.le _ _) ?_
      rw [← hret_t]
      exact UAI.returnOfAction_le_bestReturn twoStepPasswordNegEnv γ n h_true1 true
  have hbf_true1 : UAI.bestReturnForever twoStepPasswordNegEnv γ h_true1 = 0 := by
    have ht :=
      UAI.tendsto_bestReturnForever_of_lt_one (ν := twoStepPasswordNegEnv) hγ0.le hγ1 h_true1
    have hseq : UAI.bestReturnSeq twoStepPasswordNegEnv γ h_true1 = fun _ => (0 : ℝ) := by
      funext n
      exact h_oneTrue_best n
    rw [hseq] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  let h_false1 : UAI.History Bool (Unit × Bool) := [(false, ((), false))]
  have hbf_false1_le : UAI.bestReturnForever twoStepPasswordNegEnv γ h_false1 ≤ -1 := by
    rw [UAI.bestReturnForever_bellman_of_lt_one hγ0.le hγ1 h_false1]
    refine Finset.sup'_le _ _ fun a _ => ?_
    unfold UAI.returnOfActionForever
    rw [sum_unit_bool']
    have hnot : ¬ ([true, true] <:+: (h_false1.map Prod.fst ++ [a])) := by
      cases a <;> decide
    have hp_f : twoStepPasswordNegEnv.probabilityReal h_false1 a ((), false) = 1 := by
      simp [UAI.Environment.probabilityReal, twoStepPasswordNegEnv, hnot]
    have hp_t : twoStepPasswordNegEnv.probabilityReal h_false1 a ((), true) = 0 := by
      simp [UAI.Environment.probabilityReal, twoStepPasswordNegEnv, hnot]
    have h_cont_le :
        UAI.bestReturnForever twoStepPasswordNegEnv γ (h_false1.extend a ((), false)) ≤ 0 :=
      le_of_tendsto (UAI.tendsto_bestReturnForever_of_lt_one hγ0.le hγ1 _)
        (Eventually.of_forall fun n =>
          bestReturn_nonpos_of_nonpos_reward hnonpos twoStepPasswordNegEnv hγ0.le n _)
    rw [hp_f, hp_t]
    have hmul :
        γ * UAI.bestReturnForever twoStepPasswordNegEnv γ (h_false1.extend a ((), false)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hγ0.le h_cont_le
    simp only [UAI.reward, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero, one_mul]
    linarith
  have hnot_true : ¬ ([true, true] <:+: ([true] : List Bool)) := by decide
  have hnot_false : ¬ ([true, true] <:+: ([false] : List Bool)) := by decide
  have hq_true : UAI.returnOfActionForever twoStepPasswordNegEnv γ [] true = -1 := by
    unfold UAI.returnOfActionForever
    rw [sum_unit_bool']
    have hp_f : twoStepPasswordNegEnv.probabilityReal [] true ((), false) = 1 := by
      simp [UAI.Environment.probabilityReal, twoStepPasswordNegEnv, hnot_true]
    have hp_t : twoStepPasswordNegEnv.probabilityReal [] true ((), true) = 0 := by
      simp [UAI.Environment.probabilityReal, twoStepPasswordNegEnv, hnot_true]
    change twoStepPasswordNegEnv.probabilityReal [] true ((), false) *
          (UAI.reward ((), false) + γ * UAI.bestReturnForever twoStepPasswordNegEnv γ h_true1) +
        twoStepPasswordNegEnv.probabilityReal [] true ((), true) *
          (UAI.reward ((), true) + γ * UAI.bestReturnForever twoStepPasswordNegEnv γ
            (UAI.History.extend ([] : UAI.History Bool (Unit × Bool)) true ((), true))) = -1
    rw [hp_f, hp_t, hbf_true1]
    simp [UAI.reward]
  have hq_false_le : UAI.returnOfActionForever twoStepPasswordNegEnv γ [] false ≤ -1 - γ := by
    unfold UAI.returnOfActionForever
    rw [sum_unit_bool']
    have hp_f : twoStepPasswordNegEnv.probabilityReal [] false ((), false) = 1 := by
      simp [UAI.Environment.probabilityReal, twoStepPasswordNegEnv, hnot_false]
    have hp_t : twoStepPasswordNegEnv.probabilityReal [] false ((), true) = 0 := by
      simp [UAI.Environment.probabilityReal, twoStepPasswordNegEnv, hnot_false]
    change twoStepPasswordNegEnv.probabilityReal [] false ((), false) *
          (UAI.reward ((), false) + γ * UAI.bestReturnForever twoStepPasswordNegEnv γ h_false1) +
        twoStepPasswordNegEnv.probabilityReal [] false ((), true) *
          (UAI.reward ((), true) + γ * UAI.bestReturnForever twoStepPasswordNegEnv γ
            (UAI.History.extend ([] : UAI.History Bool (Unit × Bool)) false ((), true))) ≤ -1 - γ
    rw [hp_f, hp_t]
    have hmul : γ * UAI.bestReturnForever twoStepPasswordNegEnv γ h_false1 ≤ γ * (-1) :=
      mul_le_mul_of_nonneg_left hbf_false1_le hγ0.le
    simp only [UAI.reward, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero, one_mul]
    linarith
  exact ⟨hq_true, hq_false_le, by linarith⟩

end NegativeRewardsTests

end UAIRegressionTests

#print axioms UAIRegressionTests.unit_bool_prod_reward_check
#print axioms UAIRegressionTests.twoBandit_falsification_bayesianCombine_learns_vs_staticStepCombine
#print axioms UAIRegressionTests.two_distinct_optimal_policies_attain_bestReturnForever
#print axioms UAIRegressionTests.aixi_rollout_and_dominance_check
#print axioms UAIRegressionTests.chronExtensionality_unreachable_branch_test
#print axioms UAIRegressionTests.negative_reward_constNegOne_bellman_and_attainment
#print axioms UAIRegressionTests.negative_reward_twoStepPassword_prefers_true
