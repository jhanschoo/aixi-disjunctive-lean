import AixiDisjunctive.Spec.BayesianAIXI
import Mathlib.Data.Fintype.BigOperators

/-!
# Specification Audit — `AixiDisjunctive.Spec.BayesianAIXI`

Adversarial audit of `AixiDisjunctive/Spec/BayesianAIXI.lean` against
`docs/reference/leuenberger_2026_main.tex` and `vendor/uai-lean`:

1. **2-Bandit Bayesian Learning vs. `UAI.WeightedMixture.combine` Static-Weight Failure**:
   - Concrete 2-bandit mixture `twoBanditMixture` (`weights 3/5, 2/5`): after falsifying history
     `h₁ = [(false, false)]`, `posteriorWeight` updates to `(0, 1)` and `bayesianUniversalEnv`
     predicts `1`, whereas `UAI.WeightedMixture.combine` stays stuck at `2/5 ≠ 1`.
2. **Exact Stepwise Bayes' Rule** (Paper Def. 12, lines 1288–1295 / Hutter Eq. 3.7):
   - `posteriorWeight_mul_bayesianProbability` holds for *all* `(a, e)` whenever
     `mixtureChronMass M h ≠ 0`, yielding `bayesianUniversalEnv_probability_eq_tsum_posteriorWeight`.
3. **Subnormalized Prior Scaling Identity & Trap Witness**:
   - `chronMass_bayesianUniversalEnv_mul_empty`:
     `chronMass (bayesianUniversalEnv M) h * mixtureChronMass M [] = mixtureChronMass M h` for all `h`;
   - Concrete subnormalized mixture (`∑ w_i = 1/2`) witnessing
     `chronMass (bayesianUniversalEnv M) [] ≠ mixtureChronMass M []` and
     `posteriorWeight M i [] ≠ M.weight i` (exposing Paper Def. 1 line 588 vs. Lemma 15 line 1346).
4. **Reachable-Only Safety of `bayesianUniversalEnv M`**:
   - `bayesianUniversalEnv_sum_probability_eq_one_of_safe` at `mixtureChronMass M h ≠ 0`, vs.
     `not_isSafeEnvironment_bayesianUniversalEnv_zeroMass` when a zero-mass history exists.
5. **Paper Theorem 32 (`\label{disjunctive sequence}`) Proof Step Line 1711 `γ = 0` Refutation & Full `IsOptimalActionPolicy` Characterization**:
   - `twoStepPasswordEnv` (`α = [true, true]`): at `γ = 0`, `bestReturnForever = 0` at `[]` and along
     the entire non-exploring trajectory `(false)^k`, directly refuting Paper line 1711's
     counterfactual value-limit step (`lim V^{*ν_μ^α} = r_max`, i.e., `L7`) when `γ = 0`;
   - `isOptimalActionPolicy_iff_expectedReturnForever_eq`: full `Iff` characterization for `0 ≤ γ < 1`,
     non-uniqueness of optimal policies under tied actions, and vacuity on `0`-mass histories.
-/

namespace AixiDisjunctive.SpecAudit

open Filter Topology
open scoped ENNReal BigOperators

/-! ## 1. Concrete 2-Bandit Bayesian Learning vs. `UAI.WeightedMixture.combine` -/

/-- Bandit `ν₀`: deterministically emits `e = !a` (`true` on `false`, `false` on `true`). -/
noncomputable def banditEnv0 : UAI.Environment Bool Bool where
  probability _ a e := if e = !a then 1 else 0
  totalProbabilityAtMostOne _ a := by
    cases a <;> simp

/-- Bandit `ν₁`: deterministically emits `e = a` (`false` on `false`, `true` on `true`). -/
noncomputable def banditEnv1 : UAI.Environment Bool Bool where
  probability _ a e := if e = a then 1 else 0
  totalProbabilityAtMostOne _ a := by
    cases a <;> simp

private theorem three_fifths_add_two_fifths :
    ((3 : ℝ≥0∞) / 5) + ((2 : ℝ≥0∞) / 5) = 1 := by
  simp only [div_eq_mul_inv, ← add_mul]
  have h32 : (3 : ℝ≥0∞) + 2 = 5 := by norm_num
  rw [h32]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

/-- 2-bandit mixture putting prior weight `3/5` on `banditEnv0` and `2/5` on `banditEnv1`. -/
noncomputable def twoBanditMixture : UAI.WeightedMixture Bool Bool Bool where
  weight b := if b then (2 : ℝ≥0∞) / 5 else (3 : ℝ≥0∞) / 5
  env b := if b then banditEnv1 else banditEnv0
  weight_le_one := by
    rw [tsum_fintype]
    have hsum : (∑ b : Bool, (if b then (2 : ℝ≥0∞) / 5 else (3 : ℝ≥0∞) / 5)) =
        ((3 : ℝ≥0∞) / 5) + ((2 : ℝ≥0∞) / 5) := by
      simp [add_comm]
    rw [hsum, three_fifths_add_two_fifths]

/-- 1-step interaction history falsifying `banditEnv0` and confirming `banditEnv1`. -/
def falsifyingHist : UAI.History Bool Bool :=
  [(false, false)]

private theorem two_fifths_ne_zero : ((2 : ℝ≥0∞) / 5) ≠ 0 := by
  simp [div_eq_mul_inv]

private theorem two_fifths_ne_top : ((2 : ℝ≥0∞) / 5) ≠ ⊤ := by
  apply ENNReal.div_ne_top (by norm_num) (by norm_num)

private theorem mixtureChronMass_twoBandit_falsifyingHist :
    mixtureChronMass twoBanditMixture falsifyingHist = (2 : ℝ≥0∞) / 5 := by
  unfold mixtureChronMass
  rw [tsum_fintype]
  have hext : falsifyingHist = UAI.History.extend ([] : UAI.History Bool Bool) false false := rfl
  simp [twoBanditMixture, hext, chronMass_extend, banditEnv0, banditEnv1]

/-- After observing `falsifyingHist = [(false, false)]`, `bayesianUniversalEnv` updates the
posterior to `(0, 1)` and predicts `e = true` on `a = true` with probability `1`, whereas
`UAI.WeightedMixture.combine` ignores history and predicts `2/5 ≠ 1`. -/
theorem twoBandit_bayesian_learns_while_combine_fails :
    posteriorWeight twoBanditMixture false falsifyingHist = 0 ∧
      posteriorWeight twoBanditMixture true falsifyingHist = 1 ∧
      (bayesianUniversalEnv twoBanditMixture).probability falsifyingHist true true = 1 ∧
      (twoBanditMixture.combine).probability falsifyingHist true true = (2 : ℝ≥0∞) / 5 ∧
      (twoBanditMixture.combine).probability falsifyingHist true true ≠ 1 := by
  have hm1 : mixtureChronMass twoBanditMixture falsifyingHist = (2 : ℝ≥0∞) / 5 :=
    mixtureChronMass_twoBandit_falsifyingHist
  have he1 : falsifyingHist = UAI.History.extend ([] : UAI.History Bool Bool) false false := rfl
  have hc0 : chronMass banditEnv0 falsifyingHist = 0 := by
    rw [he1, chronMass_extend]; simp [banditEnv0]
  have hc1 : chronMass banditEnv1 falsifyingHist = 1 := by
    rw [he1, chronMass_extend]; simp [banditEnv1]
  have hm2 : mixtureChronMass twoBanditMixture
      (UAI.History.extend falsifyingHist true true) = (2 : ℝ≥0∞) / 5 := by
    unfold mixtureChronMass
    rw [tsum_fintype, Fintype.sum_bool]
    simp only [twoBanditMixture, ↓reduceIte, Bool.false_eq_true, chronMass_extend, hc0, hc1]
    simp [banditEnv1]
  have hcomb : (twoBanditMixture.combine).probability falsifyingHist true true =
      (2 : ℝ≥0∞) / 5 := by
    rw [UAI.WeightedMixture.combine_probability, tsum_fintype]
    simp [twoBanditMixture, banditEnv0, banditEnv1]
  refine ⟨?_, ?_, ?_, hcomb, ?_⟩
  · unfold posteriorWeight
    rw [hm1]
    simp [twoBanditMixture, hc0]
  · unfold posteriorWeight
    rw [hm1]
    have hnum : twoBanditMixture.weight true * chronMass (twoBanditMixture.env true) falsifyingHist =
        (2 : ℝ≥0∞) / 5 := by
      change ((2 : ℝ≥0∞) / 5) * chronMass banditEnv1 falsifyingHist = (2 : ℝ≥0∞) / 5
      rw [hc1, mul_one]
    rw [hnum]
    exact ENNReal.div_self two_fifths_ne_zero two_fifths_ne_top
  · simp only [bayesianUniversalEnv_probability, hm1, two_fifths_ne_zero, ↓reduceIte, hm2]
    exact ENNReal.div_self two_fifths_ne_zero two_fifths_ne_top
  · rw [hcomb]
    intro h1
    have hmul := congr_arg (· * (5 : ℝ≥0∞)) h1
    simp only [div_eq_mul_inv, mul_assoc, one_mul] at hmul
    rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one] at hmul
    norm_num at hmul

/-! ## 2. Exact Stepwise Bayes' Rule (Paper Def. 12 / Hutter Eq. 3.7) -/

/-- **Stepwise Bayes' Rule** (Paper Def. 12, lines 1288–1295): at any history `h` with
`mixtureChronMass M h ≠ 0`, `w(i | h·ae) · ξ(e | h, a) = w(i | h) · ν_i(e | h, a)` holds for *all*
`a` and `e` (including zero-probability extensions). -/
theorem posteriorWeight_mul_bayesianProbability {A E ι : Type*} [Fintype E]
    (M : UAI.WeightedMixture A E ι) (i : ι)
    {h : UAI.History A E} (hpos : mixtureChronMass M h ≠ 0) (a : A) (e : E) :
    posteriorWeight M i (h.extend a e) * (bayesianUniversalEnv M).probability h a e =
      posteriorWeight M i h * (M.env i).probability h a e := by
  simp only [bayesianUniversalEnv_probability, hpos, ↓reduceIte]
  by_cases hext : mixtureChronMass M (h.extend a e) = 0
  · have hterm_le : M.weight i * chronMass (M.env i) (h.extend a e) ≤
        mixtureChronMass M (h.extend a e) :=
      ENNReal.le_tsum (f := fun j => M.weight j * chronMass (M.env j) (h.extend a e)) i
    rw [hext, nonpos_iff_eq_zero, chronMass_extend, ← mul_assoc] at hterm_le
    have hrhs : posteriorWeight M i h * (M.env i).probability h a e = 0 := by
      simp only [posteriorWeight, div_eq_mul_inv]
      calc ((M.weight i * chronMass (M.env i) h) * (mixtureChronMass M h)⁻¹) *
              (M.env i).probability h a e
          = ((M.weight i * chronMass (M.env i) h) * (M.env i).probability h a e) *
              (mixtureChronMass M h)⁻¹ := by
            rw [mul_assoc, mul_comm (mixtureChronMass M h)⁻¹, ← mul_assoc]
        _ = 0 := by simp [hterm_le]
    simp [hext, hrhs]
  · simp only [posteriorWeight, div_eq_mul_inv, chronMass_extend]
    have htop : mixtureChronMass M (h.extend a e) ≠ ⊤ := mixtureChronMass_ne_top M (h.extend a e)
    calc ((M.weight i * (chronMass (M.env i) h * (M.env i).probability h a e)) *
            (mixtureChronMass M (h.extend a e))⁻¹) *
            (mixtureChronMass M (h.extend a e) * (mixtureChronMass M h)⁻¹)
        = (M.weight i * (chronMass (M.env i) h * (M.env i).probability h a e)) *
            ((mixtureChronMass M (h.extend a e))⁻¹ * mixtureChronMass M (h.extend a e)) *
            (mixtureChronMass M h)⁻¹ := by
          simp only [mul_assoc]
      _ = (M.weight i * (chronMass (M.env i) h * (M.env i).probability h a e)) *
            (mixtureChronMass M h)⁻¹ := by
          rw [ENNReal.inv_mul_cancel hext htop, mul_one]
      _ = ((M.weight i * chronMass (M.env i) h) * (mixtureChronMass M h)⁻¹) *
            (M.env i).probability h a e := by
          rw [← mul_assoc (M.weight i),
            mul_right_comm (M.weight i * chronMass (M.env i) h)
              ((M.env i).probability h a e) (mixtureChronMass M h)⁻¹]

/-- Posterior-mixture representation of `bayesianUniversalEnv`: whenever `mixtureChronMass M h ≠ 0`,
`ξ(e | h, a) = ∑' i, w(i | h) · ν_i(e | h, a)`. -/
theorem bayesianUniversalEnv_probability_eq_tsum_posteriorWeight {A E ι : Type*} [Fintype E]
    (M : UAI.WeightedMixture A E ι)
    {h : UAI.History A E} (hpos : mixtureChronMass M h ≠ 0) (a : A) (e : E) :
    (bayesianUniversalEnv M).probability h a e =
      ∑' i, posteriorWeight M i h * (M.env i).probability h a e := by
  simp only [bayesianUniversalEnv_probability, hpos, ↓reduceIte, posteriorWeight, div_eq_mul_inv]
  have hrw : ∀ i : ι,
      ((M.weight i * chronMass (M.env i) h) * (mixtureChronMass M h)⁻¹) *
          (M.env i).probability h a e =
        (M.weight i * chronMass (M.env i) (h.extend a e)) * (mixtureChronMass M h)⁻¹ := by
    intro i
    rw [chronMass_extend, ← mul_assoc (M.weight i),
      mul_assoc (M.weight i * chronMass (M.env i) h),
      mul_comm (mixtureChronMass M h)⁻¹, ← mul_assoc]
  simp_rw [hrw, ENNReal.tsum_mul_right]
  rfl

/-! ## 3. Subnormalized Prior Scaling Identity & Trap Witness -/

/-- **Global Normalization Identity**: for *every* weighted mixture `M` and *every* history `h`,
`chronMass (bayesianUniversalEnv M) h * mixtureChronMass M [] = mixtureChronMass M h`. -/
theorem chronMass_bayesianUniversalEnv_mul_empty {A E ι : Type*} [Fintype E]
    (M : UAI.WeightedMixture A E ι) (h : UAI.History A E) :
    chronMass (bayesianUniversalEnv M) h * mixtureChronMass M [] = mixtureChronMass M h := by
  induction h using List.reverseRecOn with
  | nil => simp
  | append_singleton h ae ih =>
    rcases ae with ⟨a, e⟩
    have hext : h ++ [(a, e)] = UAI.History.extend h a e := rfl
    rw [hext, chronMass_extend, mul_right_comm, ih, bayesianUniversalEnv_probability]
    by_cases hm : mixtureChronMass M h = 0
    · have hle : mixtureChronMass M (UAI.History.extend h a e) ≤ mixtureChronMass M h := by
        calc mixtureChronMass M (UAI.History.extend h a e)
            ≤ ∑ e' : E, mixtureChronMass M (UAI.History.extend h a e') :=
              Finset.single_le_sum
                (f := fun e' => mixtureChronMass M (UAI.History.extend h a e'))
                (fun _ _ => zero_le) (Finset.mem_univ e)
          _ ≤ mixtureChronMass M h := sum_mixtureChronMass_extend_le M h a
      rw [hm, nonpos_iff_eq_zero] at hle
      simp [hm, hle]
    · simp only [hm, ↓reduceIte, div_eq_mul_inv]
      rw [mul_comm (mixtureChronMass M (UAI.History.extend h a e)), ← mul_assoc,
        ENNReal.mul_inv_cancel hm (mixtureChronMass_ne_top M h), one_mul]

/-- Concrete subnormalized 1-element mixture with total prior weight `1/2 < 1`. -/
noncomputable def halfWeightMixture : UAI.WeightedMixture Bool Bool Unit where
  weight _ := (1 : ℝ≥0∞) / 2
  env _ := banditEnv1
  weight_le_one := by
    rw [tsum_fintype]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [ENNReal.div_le_iff_le_mul (by norm_num) (by norm_num)]
    norm_num

/-- **Subnormalized Prior Trap Witness** (exposing Paper Def. 1 line 588 vs. Lemma 15 line 1346):
when total prior weight `∑ i, M.weight i < 1`, `chronMass (bayesianUniversalEnv M) [] = 1` does
*not* equal `mixtureChronMass M []`, and `posteriorWeight M i []` does *not* equal `M.weight i`
(because `posteriorWeight` normalizes by `mixtureChronMass M []` so posterior weights sum to `1`). -/
theorem subnormalized_prior_chronMass_and_posterior_mismatch :
    (∑' i : Unit, halfWeightMixture.weight i) = (1 : ℝ≥0∞) / 2 ∧
      chronMass (bayesianUniversalEnv halfWeightMixture) [] ≠
        mixtureChronMass halfWeightMixture [] ∧
      posteriorWeight halfWeightMixture () [] ≠ halfWeightMixture.weight () := by
  have hw : (∑' i : Unit, halfWeightMixture.weight i) = (1 : ℝ≥0∞) / 2 := by
    rw [tsum_fintype]; simp [halfWeightMixture]
  have hm : mixtureChronMass halfWeightMixture [] = (1 : ℝ≥0∞) / 2 := by
    unfold mixtureChronMass; rw [tsum_fintype]; simp [halfWeightMixture]
  have hne1 : ((1 : ℝ≥0∞) / 2) ≠ 1 := by
    intro h1
    have hmul := congr_arg (· * (2 : ℝ≥0∞)) h1
    simp only [div_eq_mul_inv, one_mul] at hmul
    rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num)] at hmul
    norm_num at hmul
  have hne0 : ((1 : ℝ≥0∞) / 2) ≠ 0 := by simp [div_eq_mul_inv]
  have hnetop : ((1 : ℝ≥0∞) / 2) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  refine ⟨hw, ?_, ?_⟩
  · rw [chronMass_empty, hm]
    exact hne1.symm
  · have hpost : posteriorWeight halfWeightMixture () [] = 1 := by
      unfold posteriorWeight
      rw [hm, chronMass_empty, mul_one]
      exact ENNReal.div_self hne0 hnetop
    rw [hpost]
    exact hne1.symm

/-! ## 4. Reachable-Only Safety of `bayesianUniversalEnv M` -/

/-- When every component environment `M.env i` is safe, next-step mixture masses sum to the current
mixture mass. -/
theorem sum_mixtureChronMass_extend_eq_of_safe {A E ι : Type*} [Fintype E]
    (M : UAI.WeightedMixture A E ι) (hsafe : ∀ i : ι, IsSafeEnvironment (M.env i))
    (h : UAI.History A E) (a : A) :
    (∑ e : E, mixtureChronMass M (h.extend a e)) = mixtureChronMass M h := by
  calc ∑ e : E, mixtureChronMass M (h.extend a e)
      = ∑' (e : E), ∑' i, M.weight i * chronMass (M.env i) (h.extend a e) :=
        (tsum_fintype _).symm
    _ = ∑' i, ∑' (e : E), M.weight i * chronMass (M.env i) (h.extend a e) :=
        ENNReal.tsum_comm
    _ = ∑' i, ∑ e : E, M.weight i * (chronMass (M.env i) h * (M.env i).probability h a e) := by
        refine tsum_congr fun i => ?_
        rw [tsum_fintype]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [chronMass_extend]
    _ = ∑' i, (M.weight i * chronMass (M.env i) h) * ∑ e : E, (M.env i).probability h a e := by
        refine tsum_congr fun i => ?_
        simp_rw [← mul_assoc]
        rw [Finset.mul_sum]
    _ = ∑' i, (M.weight i * chronMass (M.env i) h) * 1 := by
        refine tsum_congr fun i => ?_
        rw [hsafe i h a]
    _ = mixtureChronMass M h := by simp [mixtureChronMass]

/-- At every reachable history (`mixtureChronMass M h ≠ 0`), a mixture of safe environments has
conditional probabilities summing to `1`. -/
theorem bayesianUniversalEnv_sum_probability_eq_one_of_safe {A E ι : Type*} [Fintype E]
    (M : UAI.WeightedMixture A E ι) (hsafe : ∀ i : ι, IsSafeEnvironment (M.env i))
    {h : UAI.History A E} (hpos : mixtureChronMass M h ≠ 0) (a : A) :
    (∑ e : E, (bayesianUniversalEnv M).probability h a e) = 1 := by
  simp only [bayesianUniversalEnv_probability, hpos, ↓reduceIte, div_eq_mul_inv]
  rw [← Finset.sum_mul, sum_mixtureChronMass_extend_eq_of_safe M hsafe h a]
  exact ENNReal.mul_inv_cancel hpos (mixtureChronMass_ne_top M h)

/-- Mixture of a single safe deterministic environment (`banditEnv1`), which assigns `0` mass to
`[(false, true)]`. -/
noncomputable def zeroMassSafeMixture : UAI.WeightedMixture Bool Bool Unit where
  weight _ := 1
  env _ := banditEnv1
  weight_le_one := by rw [tsum_fintype]; simp

/-- Even when *every* component environment in `M` is safe, `bayesianUniversalEnv M` fails global
`IsSafeEnvironment` whenever a zero-mass history exists (where conditional probabilities default to
`0`). -/
theorem not_isSafeEnvironment_bayesianUniversalEnv_zeroMass :
    (∀ i : Unit, IsSafeEnvironment (zeroMassSafeMixture.env i)) ∧
      mixtureChronMass zeroMassSafeMixture [(false, true)] = 0 ∧
      ¬ IsSafeEnvironment (bayesianUniversalEnv zeroMassSafeMixture) := by
  have hsafe : ∀ i : Unit, IsSafeEnvironment (zeroMassSafeMixture.env i) := by
    intro _ h a
    cases a <;> simp [zeroMassSafeMixture, banditEnv1]
  have hm0 : mixtureChronMass zeroMassSafeMixture [(false, true)] = 0 := by
    unfold mixtureChronMass
    rw [tsum_fintype]
    have hext : ([(false, true)] : UAI.History Bool Bool) =
        UAI.History.extend ([] : UAI.History Bool Bool) false true := rfl
    simp [zeroMassSafeMixture, hext, chronMass_extend, banditEnv1]
  refine ⟨hsafe, hm0, ?_⟩
  intro hξ
  have h1 := hξ [(false, true)] false
  simp [bayesianUniversalEnv_probability, hm0] at h1

/-! ## 5. Paper Theorem 20 Missing `0 < γ` Counterexample & `IsOptimalActionPolicy` -/

/-- Local binary `RewardAlphabet` instance for Section 5 counterexamples. -/
local instance instLocalRewardAlphabetBool : RewardAlphabet Bool where
  val b := if b then 1 else 0
  rMin := false
  rMax := true
  val_rMin := by simp
  val_rMax := by simp
  val_bounds b := by cases b <;> simp

/-- Concrete 2-step password environment (`α = [true, true]`): emits `((), true)` (`reward = 1`)
iff `[true, true]` occurs as an infix of the action sequence `h.map Prod.fst ++ [a]`, and
`((), false)` (`reward = 0`) otherwise. -/
noncomputable def twoStepPasswordEnv : UAI.Environment Bool (Unit × Bool) where
  probability h a p :=
    if [true, true] <:+: (h.map Prod.fst ++ [a]) then
      if p = ((), true) then 1 else 0
    else
      if p = ((), false) then 1 else 0
  totalProbabilityAtMostOne h a := by
    by_cases hinf : [true, true] <:+: (h.map Prod.fst ++ [a]) <;>
      simp [hinf, Finset.sum_ite_eq']

private theorem not_two_trues_infix_replicate_false_append (k : ℕ) (a : Bool) :
    ¬ ([true, true] <:+: (List.replicate k false ++ [a])) := by
  have hrep : ∀ m : ℕ, List.count true (List.replicate m false) = 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => simpa [List.replicate_succ, List.count_cons] using ih
  rintro ⟨s, t, hst⟩
  have hcount := congr_arg (List.count true) hst
  simp only [List.count_append, hrep k] at hcount
  have hlhs : List.count true ([true, true] : List Bool) = 2 := by decide
  have hrhs : List.count true [a] ≤ 1 := by cases a <;> decide
  omega

/-- Along any history `h` whose action projection is `false^k` (including `k = 0`, `h = []`),
a myopic agent (`γ = 0`) in `twoStepPasswordEnv` has `bestReturnForever = 0` — directly refuting
Paper Theorem 32 (`\label{disjunctive sequence}`) proof line 1711
(`lim_{k → ∞} V^{*ν_μ^α}_{kγ} = r_max`) and showing `L7` fails when `γ = 0`! -/
theorem twoStepPasswordEnv_bestReturnForever_gamma_zero (k : ℕ) :
    UAI.bestReturnForever twoStepPasswordEnv 0
      (List.replicate k (false, ((), false))) = 0 := by
  let hk : UAI.History Bool (Unit × Bool) := List.replicate k (false, ((), false))
  have hmap : hk.map Prod.fst = List.replicate k false := by
    simp [hk, List.map_replicate]
  have hbest_n : ∀ n : ℕ, UAI.bestReturn twoStepPasswordEnv 0 n hk = 0 := by
    intro n
    cases n with
    | zero => simp
    | succ m =>
      rw [UAI.bestReturn_succ]
      have hact : ∀ a : Bool, UAI.returnOfAction twoStepPasswordEnv 0 m hk a = 0 := by
        intro a
        unfold UAI.returnOfAction
        have hnot : ¬ ([true, true] <:+: (hk.map Prod.fst ++ [a])) := by
          rw [hmap]
          exact not_two_trues_infix_replicate_false_append k a
        refine Finset.sum_eq_zero fun e _ => ?_
        rcases e with ⟨⟨⟩, r⟩
        cases r with
        | false =>
          simp [RewardAlphabet.val]
        | true =>
          have hp0 : twoStepPasswordEnv.probability hk a ((), true) = 0 := by
            simp [twoStepPasswordEnv, hnot]
          simp [UAI.Environment.probabilityReal, hp0]
      simp_rw [hact]
      exact Finset.sup'_const Finset.univ_nonempty 0
  change UAI.bestReturnForever twoStepPasswordEnv 0 hk = 0
  unfold UAI.bestReturnForever UAI.bestReturnSeq
  simp_rw [hbest_n]
  exact ciSup_const

/-- Corollary at the empty history `[]`: `bestReturnForever twoStepPasswordEnv 0 [] = 0`. -/
theorem twoStepPasswordEnv_bestReturnForever_gamma_zero_empty :
    UAI.bestReturnForever twoStepPasswordEnv 0 [] = 0 :=
  twoStepPasswordEnv_bestReturnForever_gamma_zero 0

/-- Stationary policy Bellman evaluation equation for `UAI.expectedReturnForever`. -/
theorem expectedReturnForever_bellman {A E : Type*} [Fintype E] [UAI.HasReward E]
    {ν : UAI.Environment A E} {γ : ℝ}
    (hb : UAI.RewardsInUnitInterval E) (hγ : 0 ≤ γ) (hγ1 : γ < 1)
    (f : UAI.History A E → A) (h : UAI.History A E) :
    UAI.expectedReturnForever ν γ f h =
      ∑ e : E, ν.probabilityReal h (f h) e *
        (UAI.reward e + γ * UAI.expectedReturnForever ν γ f (h.extend (f h) e)) := by
  have ht1 : Tendsto (fun n => UAI.expectedReturnSeq ν γ f h (n + 1)) atTop
      (𝓝 (UAI.expectedReturnForever ν γ f h)) :=
    (UAI.tendsto_expectedReturnForever hb hγ hγ1 f h).comp (tendsto_add_atTop_nat 1)
  have ht2 : Tendsto (fun n => UAI.expectedReturnSeq ν γ f h (n + 1)) atTop
      (𝓝 (∑ e : E, ν.probabilityReal h (f h) e *
        (UAI.reward e + γ * UAI.expectedReturnForever ν γ f (h.extend (f h) e)))) := by
    have hfun : (fun n => UAI.expectedReturnSeq ν γ f h (n + 1)) =
        fun n => ∑ e : E, ν.probabilityReal h (f h) e *
          (UAI.reward e + γ * UAI.expectedReturnSeq ν γ f (h.extend (f h) e) n) := by
      funext n
      rfl
    rw [hfun]
    refine tendsto_finsetSum _ fun e _ => ?_
    refine Tendsto.const_mul _ ?_
    refine Tendsto.const_add _ ?_
    exact (UAI.tendsto_expectedReturnForever hb hγ hγ1 f (h.extend (f h) e)).const_mul γ
  exact tendsto_nhds_unique ht1 ht2

/-- **Full Optimality Characterization (`Iff`)**: for `0 ≤ γ < 1` and rewards in `[0, 1]`,
`IsOptimalActionPolicy ν γ f` holds if and only if `f` achieves `bestReturnForever` at all
histories. -/
theorem isOptimalActionPolicy_iff_expectedReturnForever_eq
    {A E : Type*} [Fintype A] [Nonempty A] [Fintype E] [UAI.HasReward E]
    {ν : UAI.Environment A E} {γ : ℝ}
    (hb : UAI.RewardsInUnitInterval E) (hγ : 0 ≤ γ) (hγ1 : γ < 1)
    (f : UAI.History A E → A) :
    IsOptimalActionPolicy ν γ f ↔
      ∀ h : UAI.History A E,
        UAI.expectedReturnForever ν γ f h = UAI.bestReturnForever ν γ h := by
  refine ⟨?_, isOptimalActionPolicy_of_expectedReturnForever_eq hb hγ hγ1⟩
  intro hf
  have hmax_nonneg : 0 ≤ UAI.maxPossibleReturn γ := by
    unfold UAI.maxPossibleReturn
    exact inv_nonneg.mpr (by linarith)
  have hgap : ∀ (k : ℕ) (h : UAI.History A E),
      UAI.bestReturnForever ν γ h - UAI.expectedReturnForever ν γ f h ≤
        γ ^ k * UAI.maxPossibleReturn γ := by
    intro k
    induction k with
    | zero =>
      intro h
      rw [pow_zero, one_mul]
      have h1 := UAI.bestReturnForever_le_maxPossible (ν := ν) hb hγ hγ1 h
      have h2 := UAI.expectedReturnForever_nonneg (ν := ν) hb hγ hγ1 f h
      linarith
    | succ k ih =>
      intro h
      rw [← hf h, UAI.returnOfActionForever, expectedReturnForever_bellman hb hγ hγ1 f h,
        ← Finset.sum_sub_distrib]
      have hterm : ∀ e ∈ (Finset.univ : Finset E),
          ν.probabilityReal h (f h) e *
              (UAI.reward e + γ * UAI.bestReturnForever ν γ (h.extend (f h) e)) -
            ν.probabilityReal h (f h) e *
              (UAI.reward e + γ * UAI.expectedReturnForever ν γ f (h.extend (f h) e)) ≤
            ν.probabilityReal h (f h) e * (γ ^ (k + 1) * UAI.maxPossibleReturn γ) := by
        intro e _
        have hsub :
            ν.probabilityReal h (f h) e *
                (UAI.reward e + γ * UAI.bestReturnForever ν γ (h.extend (f h) e)) -
              ν.probabilityReal h (f h) e *
                (UAI.reward e + γ * UAI.expectedReturnForever ν γ f (h.extend (f h) e)) =
              ν.probabilityReal h (f h) e *
                (γ * (UAI.bestReturnForever ν γ (h.extend (f h) e) -
                  UAI.expectedReturnForever ν γ f (h.extend (f h) e))) := by
          ring
        rw [hsub]
        refine mul_le_mul_of_nonneg_left ?_ (ν.probabilityReal_nonneg h (f h) e)
        calc γ * (UAI.bestReturnForever ν γ (h.extend (f h) e) -
                UAI.expectedReturnForever ν γ f (h.extend (f h) e))
            ≤ γ * (γ ^ k * UAI.maxPossibleReturn γ) :=
              mul_le_mul_of_nonneg_left (ih (h.extend (f h) e)) hγ
          _ = γ ^ (k + 1) * UAI.maxPossibleReturn γ := by ring
      calc (∑ e : E, (ν.probabilityReal h (f h) e *
                (UAI.reward e + γ * UAI.bestReturnForever ν γ (h.extend (f h) e)) -
              ν.probabilityReal h (f h) e *
                (UAI.reward e + γ * UAI.expectedReturnForever ν γ f (h.extend (f h) e))))
          ≤ ∑ e : E, ν.probabilityReal h (f h) e * (γ ^ (k + 1) * UAI.maxPossibleReturn γ) :=
            Finset.sum_le_sum hterm
        _ = (∑ e : E, ν.probabilityReal h (f h) e) * (γ ^ (k + 1) * UAI.maxPossibleReturn γ) := by
            rw [← Finset.sum_mul]
        _ ≤ 1 * (γ ^ (k + 1) * UAI.maxPossibleReturn γ) :=
            mul_le_mul_of_nonneg_right (ν.sum_probabilityReal_le_one h (f h))
              (mul_nonneg (pow_nonneg hγ (k + 1)) hmax_nonneg)
        _ = γ ^ (k + 1) * UAI.maxPossibleReturn γ := one_mul _
  intro h
  refine le_antisymm (UAI.expectedReturnForever_le_bestReturnForever hb hγ hγ1 f h) ?_
  have htend : Tendsto (fun k : ℕ => γ ^ k * UAI.maxPossibleReturn γ) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ hγ1).mul_const (UAI.maxPossibleReturn γ)
  have hle0 : UAI.bestReturnForever ν γ h - UAI.expectedReturnForever ν γ f h ≤ 0 :=
    ge_of_tendsto htend (Eventually.of_forall fun k => hgap k h)
  linarith

/-- Zero-reward environment where every action is tied at return `0`. -/
noncomputable def tiedZeroEnv : UAI.Environment Bool (Unit × Bool) where
  probability _ _ p := if p = ((), false) then 1 else 0
  totalProbabilityAtMostOne _ _ := by simp [Finset.sum_ite_eq']

/-- Under tied action-values, `IsOptimalActionPolicy` admits multiple distinct deterministic
policies (`π₁ ≠ π₂`), confirming `Challenge.lean` quantifies over *all* tie-breaking rules rather
than only `Classical.choose`. -/
theorem exists_two_distinct_optimalActionPolicies :
    ∃ (π₁ π₂ : UAI.History Bool (Unit × Bool) → Bool),
      π₁ ≠ π₂ ∧
        IsOptimalActionPolicy tiedZeroEnv (1 / 2) π₁ ∧
        IsOptimalActionPolicy tiedZeroEnv (1 / 2) π₂ := by
  let π₁ : UAI.History Bool (Unit × Bool) → Bool := fun _ => false
  let π₂ : UAI.History Bool (Unit × Bool) → Bool := fun _ => true
  have hne : π₁ ≠ π₂ := by
    intro heq
    have h0 := congr_fun heq []
    simp [π₁, π₂] at h0
  have hexp0 : ∀ (f : UAI.History Bool (Unit × Bool) → Bool) (n : ℕ)
      (h : UAI.History Bool (Unit × Bool)),
      UAI.expectedReturn tiedZeroEnv (1 / 2) (UAI.Policy.ofStationary f) n h = 0 := by
    intro f n
    induction n with
    | zero => intro h; simp
    | succ n ih =>
      intro h
      rw [UAI.expectedReturn_succ]
      refine Finset.sum_eq_zero fun e _ => ?_
      rcases e with ⟨⟨⟩, r⟩
      cases r with
      | false =>
        simp only [UAI.Policy.ofStationary_apply]
        rw [ih (h.extend (f h) ((), false))]
        simp [RewardAlphabet.val]
      | true =>
        have hp0 : tiedZeroEnv.probability h (f h) ((), true) = 0 := by simp [tiedZeroEnv]
        simp [UAI.Environment.probabilityReal, hp0]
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
        refine Finset.sum_eq_zero fun e _ => ?_
        rcases e with ⟨⟨⟩, r⟩
        cases r with
        | false =>
          rw [ih (h.extend a ((), false))]
          simp [RewardAlphabet.val]
        | true =>
          have hp0 : tiedZeroEnv.probability h a ((), true) = 0 := by simp [tiedZeroEnv]
          simp [UAI.Environment.probabilityReal, hp0]
      simp_rw [hact]
      exact Finset.sup'_const Finset.univ_nonempty 0
  have hopt : ∀ f : UAI.History Bool (Unit × Bool) → Bool,
      IsOptimalActionPolicy tiedZeroEnv (1 / 2) f := by
    intro f
    apply isOptimalActionPolicy_of_expectedReturnForever_eq
      rewardsInUnitInterval_percept (by norm_num) (by norm_num)
    intro h
    unfold UAI.expectedReturnForever UAI.expectedReturnSeq UAI.bestReturnForever UAI.bestReturnSeq
    simp_rw [hexp0 f, hbest0]
  exact ⟨π₁, π₂, hne, hopt π₁, hopt π₂⟩

/-- At any history `h` with `mixtureChronMass M h = 0`, `bayesianUniversalEnv M` assigns `0`
one-step probability to all percepts, so *every* action `a` trivially attains `bestReturnForever`
(`0 = 0`) at `h`. -/
theorem returnOfActionForever_eq_bestReturnForever_of_mixtureChronMass_eq_zero
    {A E ι : Type*} [Fintype A] [Nonempty A] [Fintype E] [UAI.HasReward E]
    (M : UAI.WeightedMixture A E ι) (γ : ℝ)
    {h : UAI.History A E} (hm0 : mixtureChronMass M h = 0) (a : A) :
    UAI.returnOfActionForever (bayesianUniversalEnv M) γ h a = 0 ∧
      UAI.bestReturnForever (bayesianUniversalEnv M) γ h = 0 := by
  have hp0 : ∀ (a' : A) (e : E),
      (bayesianUniversalEnv M).probabilityReal h a' e = 0 := by
    intro a' e
    simp [UAI.Environment.probabilityReal, hm0]
  have hret0 : UAI.returnOfActionForever (bayesianUniversalEnv M) γ h a = 0 := by
    unfold UAI.returnOfActionForever
    simp [hp0]
  have hbest_n : ∀ n : ℕ, UAI.bestReturn (bayesianUniversalEnv M) γ n h = 0 := by
    intro n
    cases n with
    | zero => simp
    | succ m =>
      rw [UAI.bestReturn_succ]
      have hact : ∀ a' : A, UAI.returnOfAction (bayesianUniversalEnv M) γ m h a' = 0 := by
        intro a'
        unfold UAI.returnOfAction
        simp [hp0]
      simp_rw [hact]
      simp
  refine ⟨hret0, ?_⟩
  unfold UAI.bestReturnForever UAI.bestReturnSeq
  simp_rw [hbest_n]
  exact ciSup_const

end AixiDisjunctive.SpecAudit

#print axioms AixiDisjunctive.SpecAudit.twoBandit_bayesian_learns_while_combine_fails
#print axioms AixiDisjunctive.SpecAudit.posteriorWeight_mul_bayesianProbability
#print axioms AixiDisjunctive.SpecAudit.bayesianUniversalEnv_probability_eq_tsum_posteriorWeight
#print axioms AixiDisjunctive.SpecAudit.chronMass_bayesianUniversalEnv_mul_empty
#print axioms AixiDisjunctive.SpecAudit.subnormalized_prior_chronMass_and_posterior_mismatch
#print axioms AixiDisjunctive.SpecAudit.bayesianUniversalEnv_sum_probability_eq_one_of_safe
#print axioms AixiDisjunctive.SpecAudit.not_isSafeEnvironment_bayesianUniversalEnv_zeroMass
#print axioms AixiDisjunctive.SpecAudit.twoStepPasswordEnv_bestReturnForever_gamma_zero
#print axioms AixiDisjunctive.SpecAudit.twoStepPasswordEnv_bestReturnForever_gamma_zero_empty
#print axioms AixiDisjunctive.SpecAudit.expectedReturnForever_bellman
#print axioms AixiDisjunctive.SpecAudit.isOptimalActionPolicy_iff_expectedReturnForever_eq
#print axioms AixiDisjunctive.SpecAudit.exists_two_distinct_optimalActionPolicies
#print axioms AixiDisjunctive.SpecAudit.returnOfActionForever_eq_bestReturnForever_of_mixtureChronMass_eq_zero
