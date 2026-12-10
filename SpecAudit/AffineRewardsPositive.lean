import AixiDisjunctive.Solution
import Mathlib.Data.Fintype.BigOperators

/-!
# Positive Affine Reward Transformations (`r'(e) = a * r(e) + b`, `a > 0`)

Investigates positive affine reward transformations `r'(e) = a * r(e) + b` (`a > 0`) across both
`vendor/uai-lean`'s `ciSup` (`⨆ n : ℕ`) infinite-horizon value definition and true limit value
theory (`lim_{n → ∞}`), as well as deficient semimeasures vs. safe environments:

1. **Finite-Horizon Affine Decomposition & Failure of Shift Invariance on Deficient Semimeasures**:
   - `expectedReturn_affine_eq`:
     `expectedReturnAffine a b ν γ π n h =`
     `a * UAI.expectedReturn ν γ π n h + b * survivalMass ν γ π n h`
     for *every* environment `ν` (safe or deficient).
   - `survivalMass_eq_geom_sum_of_isSafe` and `survivalMass_bayesianUniversalEnv_eq_geom_sum`:
     for safe environments (and reachable histories of safe mixtures), `survivalMass` equals
     `∑ i ∈ Finset.range n, γ ^ i`, independent of policy and history.
   - `semimeasure_negative_shift_induces_suicide` (Martin, Everitt & Hutter 2016):
     On a 2-action deficient semimeasure `ν_mortality`, `[0, 1]` rewards strictly prefer surviving,
     whereas shifting to `[-1, 0]` (`a = 1, b = -1`) reverses the preference to suicide/halting!

2. **`UAI` `ciSup` (`⨆ n : ℕ`) Phase Boundary at `b = 0`**:
   - When `a > 0` and `b ≥ 0`, `bestReturnForeverAffine` and `returnOfActionForeverAffine` on
     `bayesianUniversalEnv M` preserve exact affine equivalence,
     `IsOptimalActionPolicyAffine ↔ IsOptimalActionPolicy`
     (`uai_ciSup_nonneg_shift_optimalPolicy_iff`), and `uai_ciSup_nonneg_shift_disjunctive_ae`
     holds.
   - When `b < 0` (e.g. `a = 1, b = -1`, mapping `[0, 1] → [-1, 0]`), `UAI.bestReturnForever`
     (`⨆ n : ℕ`) is clamped to `0` by the `n = 0` horizon
     (`uai_ciSup_neg_shift_clamps_and_breaks_bellman`), breaking the Bellman fixed-point equation,
     making `IsOptimalActionPolicy` vacuous on `constMinEnv`,
     and rendering one-step lookahead completely blind to 2-step passwords
     (`uai_ciSup_neg_shift_blind_to_two_step_password`).

3. **True Limit Value Theory (`bestReturnLimAffine`) & Universal Positive-Affine Disjunctiveness**:
   - Defining `bestReturnLimAffine := limUnder atTop (fun n => bestReturnAffine ... n h)` restores
     exact affine covariance `a * V^*_ν(h) + b / (1 - γ)` for **all** `a > 0` and **all** `b : ℝ`
     (including negative ranges `[-1, 0]`), satisfies the Bellman fixed-point equation
     (`bestReturnLimAffine_bellman`), and proves
     `aixi_minimal_reward_disjunctive_ae_of_positive_affine`.
   - `lim_neg_shift_distinguishes_two_step_password`: unlike `UAI.bestReturnForever`, true limit
     lookahead strictly prefers typing the first step of `[true, true]` over doing nothing on
     `[-1, 0]`.

4. **Shifted `L3` (Theorem 27) vs. Unshifted `L3` Failure When `b < 0`**:
   - `shifted_L3_optimal_return_lower_bound`: subtracting `b / (1 - γ)` gives the exact valid
     inequality `w(i | h) * (V^*_{lim, i}(h) - b / (1 - γ)) ≤ V^*_{lim, ξ}(h) - b / (1 - γ)`
     for all `a > 0, b : ℝ` at reachable histories.
   - `unshifted_L3_fails_for_neg_shift`: exhibits `negShiftMixture` on `[-1, 0]` where omitting the
     `- b / (1 - γ)` shift strictly violates the inequality at `[]` for every `0 ≤ γ < 1`.
-/

namespace AixiDisjunctive.SpecAudit

open MeasureTheory Filter Topology
open scoped ENNReal BigOperators

/-! ## 0. Positive Affine Reward Transformer & Explicit Wrappers -/

section AffineWrappers

/-- Positive-affine reward transformation `r'(e) = a * r(e) + b` on `[base : UAI.HasReward E]`. -/
@[instance_reducible]
def affineHasReward (E : Type*) [base : UAI.HasReward E] (a b : ℝ) : UAI.HasReward E where
  reward e := a * @UAI.reward E base e + b

/-- Finite-horizon expected return under `affineHasReward E a b`. -/
noncomputable def expectedReturnAffine
    {A E : Type*} [Fintype E] [base : UAI.HasReward E]
    (a b : ℝ) (ν : UAI.Environment A E) (γ : ℝ) (π : UAI.Policy A E)
    (n : ℕ) (h : UAI.History A E) : ℝ :=
  @UAI.expectedReturn A E _ (affineHasReward E a b) ν γ π n h

/-- Finite-horizon Q-value (`UAI.returnOfAction`) under `affineHasReward E a b`. -/
noncomputable def returnOfActionAffine
    {A E : Type*} [Fintype A] [Nonempty A] [Fintype E] [base : UAI.HasReward E]
    (a b : ℝ) (ν : UAI.Environment A E) (γ : ℝ) (n : ℕ)
    (h : UAI.History A E) (act : A) : ℝ :=
  @UAI.returnOfAction A E _ _ _ (affineHasReward E a b) ν γ n h act

/-- Finite-horizon optimal return (`UAI.bestReturn`) under `affineHasReward E a b`. -/
noncomputable def bestReturnAffine
    {A E : Type*} [Fintype A] [Nonempty A] [Fintype E] [base : UAI.HasReward E]
    (a b : ℝ) (ν : UAI.Environment A E) (γ : ℝ) (n : ℕ) (h : UAI.History A E) : ℝ :=
  @UAI.bestReturn A E _ _ _ (affineHasReward E a b) ν γ n h

/-- Infinite-horizon stationary expected return (`UAI.expectedReturnForever`) under
`affineHasReward E a b`. -/
noncomputable def expectedReturnForeverAffine
    {A E : Type*} [Fintype E] [base : UAI.HasReward E]
    (a b : ℝ) (ν : UAI.Environment A E) (γ : ℝ) (f : UAI.History A E → A)
    (h : UAI.History A E) : ℝ :=
  @UAI.expectedReturnForever A E _ (affineHasReward E a b) ν γ f h

/-- Infinite-horizon `ciSup` optimal return (`UAI.bestReturnForever`) under
`affineHasReward E a b`. -/
noncomputable def bestReturnForeverAffine
    {A E : Type*} [Fintype A] [Nonempty A] [Fintype E] [base : UAI.HasReward E]
    (a b : ℝ) (ν : UAI.Environment A E) (γ : ℝ) (h : UAI.History A E) : ℝ :=
  @UAI.bestReturnForever A E _ _ _ (affineHasReward E a b) ν γ h

/-- Infinite-horizon `ciSup` Q-value (`UAI.returnOfActionForever`) under `affineHasReward E a b`. -/
noncomputable def returnOfActionForeverAffine
    {A E : Type*} [Fintype A] [Nonempty A] [Fintype E] [base : UAI.HasReward E]
    (a b : ℝ) (ν : UAI.Environment A E) (γ : ℝ) (h : UAI.History A E) (act : A) : ℝ :=
  @UAI.returnOfActionForever A E _ _ _ (affineHasReward E a b) ν γ h act

/-- Greedy Bellman optimality predicate (`IsOptimalActionPolicy`) under `affineHasReward E a b`. -/
def IsOptimalActionPolicyAffine
    {A E : Type*} [Fintype A] [Nonempty A] [Fintype E] [base : UAI.HasReward E]
    (a b : ℝ) (ν : UAI.Environment A E) (γ : ℝ) (f : UAI.History A E → A) : Prop :=
  @IsOptimalActionPolicy A E _ _ _ (affineHasReward E a b) ν γ f

private theorem finset_sup'_const_mul_add {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {a : ℝ} (ha : 0 ≤ a) (c : ℝ) (f : ι → ℝ) :
    s.sup' hs (fun x => a * f x + c) = a * s.sup' hs f + c := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le hs _ fun x hx => ?_
    have hle : f x ≤ s.sup' hs f := Finset.le_sup' f hx
    have hmul : a * f x ≤ a * s.sup' hs f := mul_le_mul_of_nonneg_left hle ha
    linarith
  · obtain ⟨x₀, hx₀, hmax⟩ := Finset.exists_mem_eq_sup' hs f
    rw [hmax]
    exact Finset.le_sup' (fun x => a * f x + c) hx₀

end AffineWrappers

/-- Local binary `RewardAlphabet Bool`: `false ↦ 0`, `true ↦ 1`. -/
local instance instAffineBoolRewardAlphabet : RewardAlphabet Bool where
  val b := if b then 1 else 0
  rMin := false
  rMax := true
  val_rMin := by simp
  val_rMax := by simp
  val_bounds b := by cases b <;> simp

private theorem sum_unit_bool (g : Unit × Bool → ℝ) :
    (∑ e : Unit × Bool, g e) = g ((), false) + g ((), true) := by
  rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool, add_comm]

/-! ## 1. Finite-Horizon Affine Decomposition & Deficient Semimeasures -/

section FiniteHorizonAffine

/-- Discounted survival probability mass collected over `n` steps from `h` under `π` in `ν`
(equivalently, finite-horizon expected return with unit reward `1` everywhere). -/
noncomputable def survivalMass
    {A E : Type*} [Fintype E]
    (ν : UAI.Environment A E) (γ : ℝ) (π : UAI.Policy A E) :
    ℕ → UAI.History A E → ℝ
  | 0, _ => 0
  | n + 1, h =>
      ∑ e : E, ν.probabilityReal h (π (n + 1) h) e *
        (1 + γ * survivalMass ν γ π n (h.extend (π (n + 1) h) e))

@[simp]
theorem survivalMass_zero {A E : Type*} [Fintype E]
    (ν : UAI.Environment A E) (γ : ℝ) (π : UAI.Policy A E) (h : UAI.History A E) :
    survivalMass ν γ π 0 h = 0 := rfl

theorem survivalMass_succ {A E : Type*} [Fintype E]
    (ν : UAI.Environment A E) (γ : ℝ) (π : UAI.Policy A E) (n : ℕ) (h : UAI.History A E) :
    survivalMass ν γ π (n + 1) h =
      ∑ e : E, ν.probabilityReal h (π (n + 1) h) e *
        (1 + γ * survivalMass ν γ π n (h.extend (π (n + 1) h) e)) := rfl

/-- **Finite-Horizon Affine Return Decomposition**: holds for *every* environment `ν` (whether a
safe probability measure or a deficient semimeasure). -/
theorem expectedReturn_affine_eq
    {A E : Type*} [Fintype E] [base : UAI.HasReward E]
    (a b : ℝ) (ν : UAI.Environment A E) (γ : ℝ) (π : UAI.Policy A E) :
    ∀ (n : ℕ) (h : UAI.History A E),
      expectedReturnAffine a b ν γ π n h =
        a * UAI.expectedReturn ν γ π n h + b * survivalMass ν γ π n h := by
  intro n
  induction n with
  | zero =>
    intro h
    simp [expectedReturnAffine]
  | succ n ih =>
    intro h
    unfold expectedReturnAffine
    rw [@UAI.expectedReturn_succ A E _ (affineHasReward E a b) ν γ π n h]
    rw [UAI.expectedReturn_succ, survivalMass_succ]
    have hstep : ∀ e : E,
        ν.probabilityReal h (π (n + 1) h) e *
            (@UAI.reward E (affineHasReward E a b) e +
              γ * @UAI.expectedReturn A E _ (affineHasReward E a b) ν γ π n
                (h.extend (π (n + 1) h) e)) =
          a * (ν.probabilityReal h (π (n + 1) h) e *
              (@UAI.reward E base e +
                γ * @UAI.expectedReturn A E _ base ν γ π n (h.extend (π (n + 1) h) e))) +
            b * (ν.probabilityReal h (π (n + 1) h) e *
              (1 + γ * survivalMass ν γ π n (h.extend (π (n + 1) h) e))) := by
      intro e
      have h_ih : @UAI.expectedReturn A E _ (affineHasReward E a b) ν γ π n
            (h.extend (π (n + 1) h) e) =
          a * UAI.expectedReturn ν γ π n (h.extend (π (n + 1) h) e) +
            b * survivalMass ν γ π n (h.extend (π (n + 1) h) e) :=
        ih (h.extend (π (n + 1) h) e)
      change ν.probabilityReal h (π (n + 1) h) e *
          ((a * @UAI.reward E base e + b) +
            γ * @UAI.expectedReturn A E _ (affineHasReward E a b) ν γ π n
              (h.extend (π (n + 1) h) e)) = _
      rw [h_ih]
      ring
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- For any safe environment (`IsSafeEnvironment ν`), `survivalMass` equals the exact geometric
sum `∑ i ∈ Finset.range n, γ ^ i`, independent of policy `π` and history `h`. -/
theorem survivalMass_eq_geom_sum_of_isSafe
    {A E : Type*} [Fintype E]
    {ν : UAI.Environment A E} (hν : IsSafeEnvironment ν)
    (γ : ℝ) (π : UAI.Policy A E) :
    ∀ (n : ℕ) (h : UAI.History A E),
      survivalMass ν γ π n h = ∑ i ∈ Finset.range n, γ ^ i := by
  intro n
  induction n with
  | zero =>
    intro h
    simp
  | succ n ih =>
    intro h
    rw [survivalMass_succ]
    have hterm : ∀ e : E,
        ν.probabilityReal h (π (n + 1) h) e *
            (1 + γ * survivalMass ν γ π n (h.extend (π (n + 1) h) e)) =
          ν.probabilityReal h (π (n + 1) h) e * (1 + γ * ∑ i ∈ Finset.range n, γ ^ i) := by
      intro e
      rw [ih (h.extend (π (n + 1) h) e)]
    simp_rw [hterm]
    rw [← Finset.sum_mul, Proofs.sum_probabilityReal_eq_one hν h (π (n + 1) h), one_mul,
      add_comm (1 : ℝ), geom_sum_succ]

private theorem sum_mixtureChronMass_extend_eq_of_safe
    {A E ι : Type*} [Fintype E]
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

/-- At any reachable history (`mixtureChronMass M h ≠ 0`) of a safe mixture, the Bayesian
universal environment's real next-percept probabilities sum to `1`. -/
theorem bayesianUniversalEnv_sum_probabilityReal_eq_one_of_safe
    {A E ι : Type*} [Fintype E]
    (M : UAI.WeightedMixture A E ι) (hsafe : ∀ i : ι, IsSafeEnvironment (M.env i))
    {h : UAI.History A E} (hpos : mixtureChronMass M h ≠ 0) (act : A) :
    ∑ e : E, (bayesianUniversalEnv M).probabilityReal h act e = 1 := by
  have hsum_enn : (∑ e : E, (bayesianUniversalEnv M).probability h act e) = 1 := by
    simp only [bayesianUniversalEnv_probability, hpos, ↓reduceIte, div_eq_mul_inv]
    rw [← Finset.sum_mul, sum_mixtureChronMass_extend_eq_of_safe M hsafe h act]
    exact ENNReal.mul_inv_cancel hpos (mixtureChronMass_ne_top M h)
  have hne : ∀ e ∈ (Finset.univ : Finset E),
      (bayesianUniversalEnv M).probability h act e ≠ ⊤ := fun e _ =>
    (bayesianUniversalEnv M).probability_ne_top h act e
  unfold UAI.Environment.probabilityReal
  rw [← ENNReal.toReal_sum hne, hsum_enn, ENNReal.toReal_one]

/-- Along any reachable history (`mixtureChronMass M h ≠ 0`) of a safe mixture, `survivalMass`
under `bayesianUniversalEnv M` equals `∑ i ∈ Finset.range n, γ ^ i`. -/
theorem survivalMass_bayesianUniversalEnv_eq_geom_sum
    {A E ι : Type*} [Fintype E]
    (M : UAI.WeightedMixture A E ι) (hsafe : ∀ i : ι, IsSafeEnvironment (M.env i))
    (γ : ℝ) (π : UAI.Policy A E) :
    ∀ (n : ℕ) {h : UAI.History A E}, mixtureChronMass M h ≠ 0 →
      survivalMass (bayesianUniversalEnv M) γ π n h = ∑ i ∈ Finset.range n, γ ^ i := by
  intro n
  induction n with
  | zero =>
    intro h _
    simp
  | succ n ih =>
    intro h hpos
    rw [survivalMass_succ]
    have hterm : ∀ e : E,
        (bayesianUniversalEnv M).probabilityReal h (π (n + 1) h) e *
            (1 + γ * survivalMass (bayesianUniversalEnv M) γ π n
              (h.extend (π (n + 1) h) e)) =
          (bayesianUniversalEnv M).probabilityReal h (π (n + 1) h) e *
            (1 + γ * ∑ i ∈ Finset.range n, γ ^ i) := by
      intro e
      by_cases he : mixtureChronMass M (h.extend (π (n + 1) h) e) = 0
      · have hp0 : (bayesianUniversalEnv M).probabilityReal h (π (n + 1) h) e = 0 := by
          simp [UAI.Environment.probabilityReal, bayesianUniversalEnv_probability, hpos, he]
        simp [hp0]
      · rw [ih he]
    simp_rw [hterm]
    rw [← Finset.sum_mul,
      bayesianUniversalEnv_sum_probabilityReal_eq_one_of_safe M hsafe hpos (π (n + 1) h),
      one_mul, add_comm, geom_sum_succ]

/-- At any zero-mass history (`mixtureChronMass M h = 0`), `survivalMass` under
`bayesianUniversalEnv M` vanishes. -/
theorem survivalMass_bayesianUniversalEnv_eq_zero
    {A E ι : Type*} [Fintype E]
    (M : UAI.WeightedMixture A E ι) (γ : ℝ) (π : UAI.Policy A E)
    (n : ℕ) {h : UAI.History A E} (hm0 : mixtureChronMass M h = 0) :
    survivalMass (bayesianUniversalEnv M) γ π n h = 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [survivalMass_succ]
    refine Finset.sum_eq_zero fun e _ => ?_
    simp [UAI.Environment.probabilityReal, bayesianUniversalEnv_probability, hm0]

/-- At any zero-mass history (`mixtureChronMass M h = 0`), `expectedReturnAffine` under
`bayesianUniversalEnv M` vanishes for all `a, b : ℝ`. -/
theorem expectedReturnAffine_bayesianUniversalEnv_eq_zero
    {A E ι : Type*} [Fintype E] [UAI.HasReward E]
    (a b : ℝ) (M : UAI.WeightedMixture A E ι) (γ : ℝ) (π : UAI.Policy A E)
    (n : ℕ) {h : UAI.History A E} (hm0 : mixtureChronMass M h = 0) :
    expectedReturnAffine a b (bayesianUniversalEnv M) γ π n h = 0 := by
  cases n with
  | zero => simp [expectedReturnAffine]
  | succ n =>
    unfold expectedReturnAffine
    rw [@UAI.expectedReturn_succ A E _ (affineHasReward E a b)]
    refine Finset.sum_eq_zero fun e _ => ?_
    simp [UAI.Environment.probabilityReal, bayesianUniversalEnv_probability, hm0]

section DeficientMortality

/-- Local base `HasReward Bool`: `false ↦ 0`, `true ↦ 1`. -/
local instance instAffineBoolHasReward : UAI.HasReward Bool where
  reward b := if b then 1 else 0

/-- Two-action deficient semimeasure (`ν_mortality`):
- action `false` ("survive") transitions uniformly to `{false, true}` (total mass `1`, expected
  base step reward `1/2`);
- action `true` ("suicide / halt") drops all probability mass (`0 ≤ 1`). -/
noncomputable def ν_mortality : UAI.Environment Bool Bool where
  probability _ a _ := if a then 0 else (1 : ℝ≥0∞) / 2
  totalProbabilityAtMostOne _ a := by
    cases a with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Fintype.sum_bool]
      rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]

private theorem ν_mortality_survive_probReal (h : UAI.History Bool Bool) (e : Bool) :
    ν_mortality.probabilityReal h false e = 1 / 2 := by
  unfold UAI.Environment.probabilityReal
  change ((1 : ℝ≥0∞) / 2).toReal = 1 / 2
  rw [ENNReal.toReal_div, ENNReal.toReal_one]
  norm_num

private theorem ν_mortality_suicide_probReal (h : UAI.History Bool Bool) (e : Bool) :
    ν_mortality.probabilityReal h true e = 0 := by
  simp [UAI.Environment.probabilityReal, ν_mortality]

private theorem expectedReturn_ν_mortality_survive (γ : ℝ) :
    ∀ (n : ℕ) (h : UAI.History Bool Bool),
      UAI.expectedReturn ν_mortality γ (UAI.Policy.const false) n h =
        (1 / 2 : ℝ) * ∑ i ∈ Finset.range n, γ ^ i := by
  intro n
  induction n with
  | zero => intro h; simp
  | succ n ih =>
    intro h
    rw [UAI.expectedReturn_succ, Fintype.sum_bool]
    simp only [UAI.Policy.const_apply, ν_mortality_survive_probReal, ih]
    change (1 / 2 : ℝ) * (1 + γ * ((1 / 2 : ℝ) * ∑ i ∈ Finset.range n, γ ^ i)) +
        (1 / 2 : ℝ) * (0 + γ * ((1 / 2 : ℝ) * ∑ i ∈ Finset.range n, γ ^ i)) =
      (1 / 2 : ℝ) * ∑ i ∈ Finset.range (n + 1), γ ^ i
    rw [geom_sum_succ]
    ring

private theorem survivalMass_ν_mortality_survive (γ : ℝ) :
    ∀ (n : ℕ) (h : UAI.History Bool Bool),
      survivalMass ν_mortality γ (UAI.Policy.const false) n h =
        ∑ i ∈ Finset.range n, γ ^ i := by
  intro n
  induction n with
  | zero => intro h; simp
  | succ n ih =>
    intro h
    rw [survivalMass_succ, Fintype.sum_bool]
    simp only [UAI.Policy.const_apply, ν_mortality_survive_probReal, ih]
    rw [geom_sum_succ]
    ring

private theorem expectedReturn_ν_mortality_suicide (γ : ℝ) (n : ℕ) (h : UAI.History Bool Bool) :
    UAI.expectedReturn ν_mortality γ (UAI.Policy.const true) n h = 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [UAI.expectedReturn_succ]
    simp [ν_mortality_suicide_probReal]

private theorem survivalMass_ν_mortality_suicide (γ : ℝ) (n : ℕ) (h : UAI.History Bool Bool) :
    survivalMass ν_mortality γ (UAI.Policy.const true) n h = 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [survivalMass_succ]
    simp [ν_mortality_suicide_probReal]

/-- **Failure of Shift Invariance on Deficient Semimeasures** (Martin, Everitt & Hutter 2016):
On `ν_mortality`, for every `0 ≤ γ < 1` and `n ≥ 1`, under `[0, 1]` base rewards surviving
(`Policy.const false`) strictly beats halting (`Policy.const true`), whereas under the negative
shift `a = 1, b = -1` (`[0, 1] → [-1, 0]`), halting (`0`) strictly beats surviving
(`-(1/2) * ∑ i ∈ Finset.range n, γ ^ i < 0`). -/
theorem semimeasure_negative_shift_induces_suicide
    {γ : ℝ} (hγ0 : 0 ≤ γ) (_hγ1 : γ < 1) {n : ℕ} (hn : 1 ≤ n)
    (h : UAI.History Bool Bool) :
    UAI.expectedReturn ν_mortality γ (UAI.Policy.const true) n h <
        UAI.expectedReturn ν_mortality γ (UAI.Policy.const false) n h ∧
      expectedReturnAffine 1 (-1) ν_mortality γ (UAI.Policy.const false) n h <
        expectedReturnAffine 1 (-1) ν_mortality γ (UAI.Policy.const true) n h ∧
      expectedReturnAffine 1 (-1) ν_mortality γ (UAI.Policy.const true) n h = 0 ∧
      expectedReturnAffine 1 (-1) ν_mortality γ (UAI.Policy.const false) n h =
        -(1 / 2 : ℝ) * ∑ i ∈ Finset.range n, γ ^ i := by
  have hgeom_ge_one : (1 : ℝ) ≤ ∑ i ∈ Finset.range n, γ ^ i := by
    have h0 : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    calc (1 : ℝ) = γ ^ 0 := (pow_zero γ).symm
      _ ≤ ∑ i ∈ Finset.range n, γ ^ i :=
        Finset.single_le_sum (fun i _ => pow_nonneg hγ0 i) h0
  have hgeom_pos : 0 < ∑ i ∈ Finset.range n, γ ^ i := lt_of_lt_of_le one_pos hgeom_ge_one
  have hbase_surv :
      UAI.expectedReturn ν_mortality γ (UAI.Policy.const false) n h =
        (1 / 2 : ℝ) * ∑ i ∈ Finset.range n, γ ^ i :=
    expectedReturn_ν_mortality_survive γ n h
  have hbase_suic :
      UAI.expectedReturn ν_mortality γ (UAI.Policy.const true) n h = 0 :=
    expectedReturn_ν_mortality_suicide γ n h
  have hshift_suic :
      expectedReturnAffine 1 (-1) ν_mortality γ (UAI.Policy.const true) n h = 0 := by
    rw [expectedReturn_affine_eq, hbase_suic, survivalMass_ν_mortality_suicide]
    ring
  have hshift_surv :
      expectedReturnAffine 1 (-1) ν_mortality γ (UAI.Policy.const false) n h =
        -(1 / 2 : ℝ) * ∑ i ∈ Finset.range n, γ ^ i := by
    rw [expectedReturn_affine_eq, hbase_surv, survivalMass_ν_mortality_survive]
    ring
  refine ⟨?_, ?_, hshift_suic, hshift_surv⟩
  · rw [hbase_suic, hbase_surv]
    linarith
  · rw [hshift_surv, hshift_suic]
    linarith

end DeficientMortality

end FiniteHorizonAffine

/-! ## 2. Exact Finite-Horizon `bestReturnAffine` & `UAI` `ciSup` Phase Boundary at `b = 0` -/

section BestReturnAffineFinite

/-- On any safe environment `ν`, finite-horizon optimal affine return scales and shifts by
`a` and `b * ∑ i ∈ Finset.range n, γ ^ i` whenever `0 ≤ a` (for *arbitrary* `b : ℝ`). -/
theorem bestReturnAffine_eq_of_isSafe
    {A E : Type*} [Fintype A] [Nonempty A] [Fintype E] [base : UAI.HasReward E]
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    {ν : UAI.Environment A E} (hν : IsSafeEnvironment ν) (γ : ℝ) :
    ∀ (n : ℕ) (h : UAI.History A E),
      bestReturnAffine a b ν γ n h =
        a * UAI.bestReturn ν γ n h + b * ∑ i ∈ Finset.range n, γ ^ i := by
  intro n
  induction n with
  | zero =>
    intro h
    simp [bestReturnAffine]
  | succ n ih =>
    intro h
    unfold bestReturnAffine
    rw [@UAI.bestReturn_succ A E _ _ _ (affineHasReward E a b) ν γ n h, UAI.bestReturn_succ]
    have hact :
        (@UAI.returnOfAction A E _ _ _ (affineHasReward E a b) ν γ n h) =
          fun act => a * UAI.returnOfAction ν γ n h act +
            b * ∑ i ∈ Finset.range (n + 1), γ ^ i := by
      funext act
      unfold UAI.returnOfAction
      have hterm : ∀ e : E,
          ν.probabilityReal h act e *
              (@UAI.reward E (affineHasReward E a b) e +
                γ * @UAI.bestReturn A E _ _ _ (affineHasReward E a b) ν γ n (h.extend act e)) =
            a * (ν.probabilityReal h act e *
                (@UAI.reward E base e + γ * UAI.bestReturn ν γ n (h.extend act e))) +
              (b * (1 + γ * ∑ i ∈ Finset.range n, γ ^ i)) * ν.probabilityReal h act e := by
        intro e
        have h_ih : @UAI.bestReturn A E _ _ _ (affineHasReward E a b) ν γ n (h.extend act e) =
            a * UAI.bestReturn ν γ n (h.extend act e) + b * ∑ i ∈ Finset.range n, γ ^ i :=
          ih (h.extend act e)
        change ν.probabilityReal h act e *
            ((a * @UAI.reward E base e + b) +
              γ * @UAI.bestReturn A E _ _ _ (affineHasReward E a b) ν γ n (h.extend act e)) = _
        rw [h_ih]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
        Proofs.sum_probabilityReal_eq_one hν h act, mul_one]
      rw [add_comm (1 : ℝ), geom_sum_succ]
    rw [hact]
    exact finset_sup'_const_mul_add Finset.univ Finset.univ_nonempty ha _ _

/-- **Finite-Horizon Optimal Affine Value on `bayesianUniversalEnv M`** (reachable histories):
for any safe mixture `M`, `0 ≤ a`, and **arbitrary `b : ℝ` (including `b < 0`)**,
`bestReturnAffine a b (bayesianUniversalEnv M) γ n h = a * UAI.bestReturn ... + b * ∑ γ^i`
whenever `mixtureChronMass M h ≠ 0`. -/
theorem bestReturnAffine_bayesianUniversalEnv_eq
    {A E ι : Type*} [Fintype A] [Nonempty A] [Fintype E] [base : UAI.HasReward E]
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (M : UAI.WeightedMixture A E ι) (hsafe : ∀ i : ι, IsSafeEnvironment (M.env i))
    (γ : ℝ) :
    ∀ (n : ℕ) {h : UAI.History A E}, mixtureChronMass M h ≠ 0 →
      bestReturnAffine a b (bayesianUniversalEnv M) γ n h =
        a * UAI.bestReturn (bayesianUniversalEnv M) γ n h + b * ∑ i ∈ Finset.range n, γ ^ i := by
  intro n
  induction n with
  | zero =>
    intro h _
    simp [bestReturnAffine]
  | succ n ih =>
    intro h hpos
    unfold bestReturnAffine
    rw [@UAI.bestReturn_succ A E _ _ _ (affineHasReward E a b), UAI.bestReturn_succ]
    have hact :
        (@UAI.returnOfAction A E _ _ _ (affineHasReward E a b)
            (bayesianUniversalEnv M) γ n h) =
          fun act =>
            a * UAI.returnOfAction (bayesianUniversalEnv M) γ n h act +
              b * ∑ i ∈ Finset.range (n + 1), γ ^ i := by
      funext act
      unfold UAI.returnOfAction
      have hterm : ∀ e : E,
          (bayesianUniversalEnv M).probabilityReal h act e *
              (@UAI.reward E (affineHasReward E a b) e +
                γ * @UAI.bestReturn A E _ _ _ (affineHasReward E a b)
                  (bayesianUniversalEnv M) γ n (h.extend act e)) =
            a * ((bayesianUniversalEnv M).probabilityReal h act e *
                (@UAI.reward E base e +
                  γ * UAI.bestReturn (bayesianUniversalEnv M) γ n (h.extend act e))) +
              (b * (1 + γ * ∑ i ∈ Finset.range n, γ ^ i)) *
                (bayesianUniversalEnv M).probabilityReal h act e := by
        intro e
        by_cases he : mixtureChronMass M (h.extend act e) = 0
        · have hp0 : (bayesianUniversalEnv M).probabilityReal h act e = 0 := by
            simp [UAI.Environment.probabilityReal, bayesianUniversalEnv_probability, hpos, he]
          simp [hp0]
        · have h_ih :
              @UAI.bestReturn A E _ _ _ (affineHasReward E a b)
                  (bayesianUniversalEnv M) γ n (h.extend act e) =
                a * UAI.bestReturn (bayesianUniversalEnv M) γ n (h.extend act e) +
                  b * ∑ i ∈ Finset.range n, γ ^ i :=
            ih he
          change (bayesianUniversalEnv M).probabilityReal h act e *
              ((a * @UAI.reward E base e + b) +
                γ * @UAI.bestReturn A E _ _ _ (affineHasReward E a b)
                  (bayesianUniversalEnv M) γ n (h.extend act e)) = _
          rw [h_ih]
          ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
        bayesianUniversalEnv_sum_probabilityReal_eq_one_of_safe M hsafe hpos act, mul_one]
      rw [add_comm (1 : ℝ), geom_sum_succ]
    rw [hact]
    exact finset_sup'_const_mul_add Finset.univ Finset.univ_nonempty ha _ _

/-- At any zero-mass history (`mixtureChronMass M h = 0`), `bestReturnAffine` under
`bayesianUniversalEnv M` vanishes for every horizon `n` and all `a, b : ℝ`. -/
theorem bestReturnAffine_bayesianUniversalEnv_eq_zero
    {A E ι : Type*} [Fintype A] [Nonempty A] [Fintype E] [UAI.HasReward E]
    (a b : ℝ) (M : UAI.WeightedMixture A E ι) (γ : ℝ)
    (n : ℕ) {h : UAI.History A E} (hm0 : mixtureChronMass M h = 0) :
    bestReturnAffine a b (bayesianUniversalEnv M) γ n h = 0 := by
  cases n with
  | zero => simp [bestReturnAffine]
  | succ n =>
    unfold bestReturnAffine
    rw [@UAI.bestReturn_succ A E _ _ _ (affineHasReward E a b)]
    have hact : ∀ act : A,
        @UAI.returnOfAction A E _ _ _ (affineHasReward E a b)
          (bayesianUniversalEnv M) γ n h act = 0 := by
      intro act
      unfold UAI.returnOfAction
      refine Finset.sum_eq_zero fun e _ => ?_
      simp [UAI.Environment.probabilityReal, bayesianUniversalEnv_probability, hm0]
    simp_rw [hact]
    exact Finset.sup'_const Finset.univ_nonempty 0

end BestReturnAffineFinite

section UAIciSupPhaseBoundary

/-- When `a ≥ 0` and `b ≥ 0`, `bestReturnForeverAffine` on `bayesianUniversalEnv M` at any
reachable history equals `a * UAI.bestReturnForever ... + b / (1 - γ)`. -/
theorem bestReturnForeverAffine_bayesianUniversalEnv_eq_of_nonneg
    {A E ι : Type*} [Fintype A] [Nonempty A] [Fintype E] [base : UAI.HasReward E]
    {a b : ℝ} (ha : 0 ≤ a) (hb_nonneg : 0 ≤ b)
    (M : UAI.WeightedMixture A E ι) (hsafe : ∀ i : ι, IsSafeEnvironment (M.env i))
    (hrew : UAI.RewardsInUnitInterval E) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {h : UAI.History A E} (hpos : mixtureChronMass M h ≠ 0) :
    bestReturnForeverAffine a b (bayesianUniversalEnv M) γ h =
      a * UAI.bestReturnForever (bayesianUniversalEnv M) γ h + b / (1 - γ) := by
  let ξ := bayesianUniversalEnv M
  let s : ℕ → ℝ := fun n => bestReturnAffine a b ξ γ n h
  have hs_eq : ∀ n : ℕ,
      s n = a * UAI.bestReturn ξ γ n h + b * ∑ i ∈ Finset.range n, γ ^ i := fun n =>
    bestReturnAffine_bayesianUniversalEnv_eq ha b M hsafe γ n hpos
  have hgeom_mono : Monotone (fun n : ℕ => ∑ i ∈ Finset.range n, γ ^ i) := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [Finset.sum_range_succ]
    linarith [pow_nonneg hγ0 n]
  have hs_mono : Monotone s := by
    intro m n hmn
    rw [hs_eq m, hs_eq n]
    have h1 : a * UAI.bestReturn ξ γ m h ≤ a * UAI.bestReturn ξ γ n h :=
      mul_le_mul_of_nonneg_left (UAI.bestReturnSeq_monotone (ν := ξ) hrew hγ0 h hmn) ha
    have h2 : b * ∑ i ∈ Finset.range m, γ ^ i ≤ b * ∑ i ∈ Finset.range n, γ ^ i :=
      mul_le_mul_of_nonneg_left (hgeom_mono hmn) hb_nonneg
    linarith
  have hs_bdd : BddAbove (Set.range s) := by
    refine ⟨a * UAI.maxPossibleReturn γ + b * (1 - γ)⁻¹, ?_⟩
    rintro x ⟨n, rfl⟩
    rw [hs_eq n]
    have hsummable : Summable fun i : ℕ => γ ^ i := summable_geometric_of_lt_one hγ0 hγ1
    have hgeom_le : ∑ i ∈ Finset.range n, γ ^ i ≤ (1 - γ)⁻¹ := by
      calc ∑ i ∈ Finset.range n, γ ^ i
          ≤ ∑' i : ℕ, γ ^ i := hsummable.sum_le_tsum _ fun i _ => pow_nonneg hγ0 i
        _ = (1 - γ)⁻¹ := tsum_geometric_of_lt_one hγ0 hγ1
    have h1 : a * UAI.bestReturn ξ γ n h ≤ a * UAI.maxPossibleReturn γ :=
      mul_le_mul_of_nonneg_left (UAI.bestReturn_le_maxPossible hrew hγ0 hγ1 n h) ha
    have h2 : b * ∑ i ∈ Finset.range n, γ ^ i ≤ b * (1 - γ)⁻¹ :=
      mul_le_mul_of_nonneg_left hgeom_le hb_nonneg
    linarith
  have ht_ciSup : Tendsto s atTop (𝓝 (⨆ n : ℕ, s n)) :=
    tendsto_atTop_ciSup hs_mono hs_bdd
  have ht_lim : Tendsto s atTop (𝓝 (a * UAI.bestReturnForever ξ γ h + b / (1 - γ))) := by
    have hfun : s = fun n => a * UAI.bestReturnSeq ξ γ h n + b * ∑ i ∈ Finset.range n, γ ^ i :=
      funext hs_eq
    rw [hfun, div_eq_mul_inv]
    exact ((UAI.tendsto_bestReturnForever (ν := ξ) hrew hγ0 hγ1 h).const_mul a).add
      (((hasSum_geometric_of_lt_one hγ0 hγ1).tendsto_sum_nat).const_mul b)
  exact tendsto_nhds_unique ht_ciSup ht_lim

/-- At any zero-mass history (`mixtureChronMass M h = 0`), `bestReturnForeverAffine` and
`returnOfActionForeverAffine` on `bayesianUniversalEnv M` are both `0`. -/
theorem bestReturnForeverAffine_and_returnOfActionForeverAffine_eq_zero
    {A E ι : Type*} [Fintype A] [Nonempty A] [Fintype E] [UAI.HasReward E]
    (a b : ℝ) (M : UAI.WeightedMixture A E ι) (γ : ℝ)
    {h : UAI.History A E} (hm0 : mixtureChronMass M h = 0) (act : A) :
    bestReturnForeverAffine a b (bayesianUniversalEnv M) γ h = 0 ∧
      returnOfActionForeverAffine a b (bayesianUniversalEnv M) γ h act = 0 := by
  refine ⟨?_, ?_⟩
  · unfold bestReturnForeverAffine UAI.bestReturnForever UAI.bestReturnSeq
    have hzero :
        (fun n => @UAI.bestReturn A E _ _ _ (affineHasReward E a b)
            (bayesianUniversalEnv M) γ n h) =
          fun _ => (0 : ℝ) := by
      funext n
      exact bestReturnAffine_bayesianUniversalEnv_eq_zero a b M γ n hm0
    rw [hzero]
    exact ciSup_const
  · unfold returnOfActionForeverAffine UAI.returnOfActionForever
    refine Finset.sum_eq_zero fun e _ => ?_
    simp [UAI.Environment.probabilityReal, bayesianUniversalEnv_probability, hm0]

/-- When `a ≥ 0`, `b ≥ 0`, and `0 ≤ γ < 1`, `returnOfActionForeverAffine` on
`bayesianUniversalEnv M` at any reachable history equals
`a * UAI.returnOfActionForever ... + b / (1 - γ)`. -/
theorem returnOfActionForeverAffine_bayesianUniversalEnv_eq_of_nonneg
    {A E ι : Type*} [Fintype A] [Nonempty A] [Fintype E] [base : UAI.HasReward E]
    {a b : ℝ} (ha : 0 ≤ a) (hb_nonneg : 0 ≤ b)
    (M : UAI.WeightedMixture A E ι) (hsafe : ∀ i : ι, IsSafeEnvironment (M.env i))
    (hrew : UAI.RewardsInUnitInterval E) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {h : UAI.History A E} (hpos : mixtureChronMass M h ≠ 0) (act : A) :
    returnOfActionForeverAffine a b (bayesianUniversalEnv M) γ h act =
      a * UAI.returnOfActionForever (bayesianUniversalEnv M) γ h act + b / (1 - γ) := by
  let ξ := bayesianUniversalEnv M
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ1.ne'
  unfold returnOfActionForeverAffine UAI.returnOfActionForever
  have hterm : ∀ e : E,
      ξ.probabilityReal h act e *
          (@UAI.reward E (affineHasReward E a b) e +
            γ * @UAI.bestReturnForever A E _ _ _ (affineHasReward E a b) ξ γ (h.extend act e)) =
        a * (ξ.probabilityReal h act e *
            (@UAI.reward E base e + γ * UAI.bestReturnForever ξ γ (h.extend act e))) +
          (b / (1 - γ)) * ξ.probabilityReal h act e := by
    intro e
    by_cases he : mixtureChronMass M (h.extend act e) = 0
    · have hp0 : ξ.probabilityReal h act e = 0 := by
        simp [ξ, UAI.Environment.probabilityReal, bayesianUniversalEnv_probability, hpos, he]
      simp [hp0]
    · have hbest :
          @UAI.bestReturnForever A E _ _ _ (affineHasReward E a b) ξ γ (h.extend act e) =
            a * UAI.bestReturnForever ξ γ (h.extend act e) + b / (1 - γ) :=
        bestReturnForeverAffine_bayesianUniversalEnv_eq_of_nonneg
          ha hb_nonneg M hsafe hrew hγ0 hγ1 he
      change ξ.probabilityReal h act e *
          ((a * @UAI.reward E base e + b) +
            γ * @UAI.bestReturnForever A E _ _ _ (affineHasReward E a b) ξ γ (h.extend act e)) = _
      rw [hbest]
      have hshift : b + γ * (b / (1 - γ)) = b / (1 - γ) := by
        field_simp [h1γ]
        ring
      calc ξ.probabilityReal h act e *
            ((a * @UAI.reward E base e + b) +
              γ * (a * UAI.bestReturnForever ξ γ (h.extend act e) + b / (1 - γ)))
          = a * (ξ.probabilityReal h act e *
                (@UAI.reward E base e + γ * UAI.bestReturnForever ξ γ (h.extend act e))) +
              (b + γ * (b / (1 - γ))) * ξ.probabilityReal h act e := by ring
        _ = _ := by rw [hshift]
  refine (Finset.sum_congr rfl fun e _ => hterm e).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    bayesianUniversalEnv_sum_probabilityReal_eq_one_of_safe M hsafe hpos act, mul_one]

private theorem returnOfActionForever_eq_bestReturnForever_of_zero
    {A E ι : Type*} [Fintype A] [Nonempty A] [Fintype E] [UAI.HasReward E]
    (M : UAI.WeightedMixture A E ι) (γ : ℝ)
    {h : UAI.History A E} (hm0 : mixtureChronMass M h = 0) (act : A) :
    UAI.returnOfActionForever (bayesianUniversalEnv M) γ h act = 0 ∧
      UAI.bestReturnForever (bayesianUniversalEnv M) γ h = 0 := by
  refine ⟨?_, ?_⟩
  · unfold UAI.returnOfActionForever
    refine Finset.sum_eq_zero fun e _ => ?_
    simp [UAI.Environment.probabilityReal, bayesianUniversalEnv_probability, hm0]
  · unfold UAI.bestReturnForever UAI.bestReturnSeq
    have hzero : (fun n => UAI.bestReturn (bayesianUniversalEnv M) γ n h) = fun _ => (0 : ℝ) := by
      funext n
      cases n with
      | zero => simp
      | succ m =>
        rw [UAI.bestReturn_succ]
        have hact : ∀ a' : A, UAI.returnOfAction (bayesianUniversalEnv M) γ m h a' = 0 := by
          intro a'
          unfold UAI.returnOfAction
          refine Finset.sum_eq_zero fun e _ => ?_
          simp [UAI.Environment.probabilityReal, bayesianUniversalEnv_probability, hm0]
        simp_rw [hact]
        exact Finset.sup'_const Finset.univ_nonempty 0
    rw [hzero]
    exact ciSup_const

/-- **Positive-Scale Nonnegative-Shift Optimality Equivalence (`ciSup` Theory)**:
For `a > 0` and `b ≥ 0` (nonnegative shifted reward range `[b, a + b] ⊆ [0, ∞)`),
`IsOptimalActionPolicyAffine a b (bayesianUniversalEnv M) γ π` holds if and only if
`IsOptimalActionPolicy (bayesianUniversalEnv M) γ π`. -/
theorem uai_ciSup_nonneg_shift_optimalPolicy_iff
    {A E ι : Type*} [Fintype A] [Nonempty A] [Fintype E] [UAI.HasReward E]
    {a b : ℝ} (ha : 0 < a) (hb_nonneg : 0 ≤ b)
    (M : UAI.WeightedMixture A E ι) (hsafe : ∀ i : ι, IsSafeEnvironment (M.env i))
    (hrew : UAI.RewardsInUnitInterval E) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : UAI.History A E → A) :
    IsOptimalActionPolicyAffine a b (bayesianUniversalEnv M) γ π ↔
      IsOptimalActionPolicy (bayesianUniversalEnv M) γ π := by
  constructor
  · intro hopt h
    by_cases hm0 : mixtureChronMass M h = 0
    · obtain ⟨h1, h2⟩ := returnOfActionForever_eq_bestReturnForever_of_zero M γ hm0 (π h)
      rw [h1, h2]
    · have hq := hopt h
      change returnOfActionForeverAffine a b (bayesianUniversalEnv M) γ h (π h) =
        bestReturnForeverAffine a b (bayesianUniversalEnv M) γ h at hq
      rw [returnOfActionForeverAffine_bayesianUniversalEnv_eq_of_nonneg
            ha.le hb_nonneg M hsafe hrew hγ0 hγ1 hm0 (π h),
          bestReturnForeverAffine_bayesianUniversalEnv_eq_of_nonneg
            ha.le hb_nonneg M hsafe hrew hγ0 hγ1 hm0] at hq
      have hmul : a * UAI.returnOfActionForever (bayesianUniversalEnv M) γ h (π h) =
          a * UAI.bestReturnForever (bayesianUniversalEnv M) γ h := by linarith
      exact mul_left_cancel₀ ha.ne' hmul
  · intro hopt h
    by_cases hm0 : mixtureChronMass M h = 0
    · obtain ⟨hbest0, hret0⟩ :=
        bestReturnForeverAffine_and_returnOfActionForeverAffine_eq_zero a b M γ hm0 (π h)
      change returnOfActionForeverAffine a b (bayesianUniversalEnv M) γ h (π h) =
        bestReturnForeverAffine a b (bayesianUniversalEnv M) γ h
      rw [hret0, hbest0]
    · change returnOfActionForeverAffine a b (bayesianUniversalEnv M) γ h (π h) =
        bestReturnForeverAffine a b (bayesianUniversalEnv M) γ h
      rw [returnOfActionForeverAffine_bayesianUniversalEnv_eq_of_nonneg
            ha.le hb_nonneg M hsafe hrew hγ0 hγ1 hm0 (π h),
          bestReturnForeverAffine_bayesianUniversalEnv_eq_of_nonneg
            ha.le hb_nonneg M hsafe hrew hγ0 hγ1 hm0,
          hopt h]

/-- **Main Disjunctiveness Theorem under `UAI`'s `ciSup` Optimal Policy for `a > 0, b ≥ 0`**:
Any optimal policy under `affineHasReward (O × R) a b` with `0 < a` and `0 ≤ b` emits a
disjunctive infinite action sequence `μ^π`-almost surely. -/
theorem uai_ciSup_nonneg_shift_disjunctive_ae
    {A O R : Type*}
    [Fintype A] [Nontrivial A] [DecidableEq A] [Primcodable A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [Fintype O] [Nonempty O] [Primcodable O]
    [MeasurableSpace O] [DiscreteMeasurableSpace O]
    [Fintype R] [Primcodable R]
    [MeasurableSpace R] [DiscreteMeasurableSpace R]
    [RewardAlphabet R]
    {a b : ℝ} (ha : 0 < a) (hb_nonneg : 0 ≤ b)
    (U : Kolmogorov.Map) (hU : Kolmogorov.IsOptimalPrefixConditional U)
    (μ : UAI.Environment A (O × R))
    (hμ_safe : IsSafeEnvironment μ)
    (hμ_comp : IsComputableEnvironment μ)
    (hμ_min : AlwaysMinimalReward μ)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (π : UAI.History A (O × R) → A)
    (hπ : IsOptimalActionPolicyAffine a b
      (bayesianUniversalEnv (compSafeMixture U hU.isPrefixDecompressor)) γ π) :
    ∀ᵐ ω ∂(trajectoryMeasure μ hμ_safe π),
      actionStream ω ∈ (disjunctiveOmegaLanguage A).toSet := by
  have hπ_base :
      IsOptimalActionPolicy
        (bayesianUniversalEnv (compSafeMixture U hU.isPrefixDecompressor)) γ π :=
    (uai_ciSup_nonneg_shift_optimalPolicy_iff ha hb_nonneg
      (compSafeMixture U hU.isPrefixDecompressor)
      (fun q => q.env_isSafe) rewardsInUnitInterval_percept hγ0.le hγ1 π).mp hπ
  exact AixiDisjunctive.aixi_minimal_reward_disjunctive_ae
    U hU μ hμ_safe hμ_comp hμ_min hγ0 hγ1 π hπ_base

section NegativeShiftBreakage

/-- Deterministic safe minimal-reward environment emitting `((), false)` (`reward = 0`) forever. -/
noncomputable def constMinEnv : UAI.Environment Bool (Unit × Bool) where
  probability _ _ p := if p = ((), false) then 1 else 0
  totalProbabilityAtMostOne _ _ := by simp [Finset.sum_ite_eq']

theorem constMinEnv_isSafe : IsSafeEnvironment constMinEnv := by
  intro h a
  simp [constMinEnv, Finset.sum_ite_eq']

private theorem constMinEnv_probReal_false (h : UAI.History Bool (Unit × Bool)) (a : Bool) :
    constMinEnv.probabilityReal h a ((), false) = 1 := by
  simp [UAI.Environment.probabilityReal, constMinEnv]

private theorem constMinEnv_probReal_true (h : UAI.History Bool (Unit × Bool)) (a : Bool) :
    constMinEnv.probabilityReal h a ((), true) = 0 := by
  simp [UAI.Environment.probabilityReal, constMinEnv]

private theorem bestReturn_constMinEnv_eq_zero (γ : ℝ) :
    ∀ (n : ℕ) (h : UAI.History Bool (Unit × Bool)), UAI.bestReturn constMinEnv γ n h = 0 := by
  intro n
  induction n with
  | zero => intro h; simp
  | succ n ih =>
    intro h
    rw [UAI.bestReturn_succ]
    have hact : ∀ a : Bool, UAI.returnOfAction constMinEnv γ n h a = 0 := by
      intro a
      unfold UAI.returnOfAction
      rw [sum_unit_bool]
      simp [constMinEnv_probReal_false, constMinEnv_probReal_true, ih, RewardAlphabet.val]
    simp_rw [hact]
    exact Finset.sup'_const Finset.univ_nonempty 0

/-- **`UAI` `ciSup` Clamping & Bellman Breakdown for `b < 0` (`a = 1, b = -1`)**:
On `constMinEnv` (base reward `0`, shifted reward `-1`), for every `0 ≤ γ < 1`:
1. Finite-horizon `bestReturnAffine 1 (-1) constMinEnv γ n [] = -∑ i ∈ Finset.range n, γ ^ i < 0`
   for all `n ≥ 1`, converging to `-(1 - γ)⁻¹ < 0`;
2. Yet `bestReturnForeverAffine 1 (-1) constMinEnv γ [] = 0` (clamped at `n = 0`);
3. Every action has `returnOfActionForeverAffine 1 (-1) constMinEnv γ [] act = -1 ≠ 0`
   (the Bellman fixed-point equation fails);
4. No policy satisfies `IsOptimalActionPolicyAffine 1 (-1) constMinEnv γ π` (vacuous/empty). -/
theorem uai_ciSup_neg_shift_clamps_and_breaks_bellman
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (∀ {n : ℕ}, 1 ≤ n →
      bestReturnAffine 1 (-1) constMinEnv γ n [] = -∑ i ∈ Finset.range n, γ ^ i ∧
        bestReturnAffine 1 (-1) constMinEnv γ n [] < 0) ∧
      Tendsto (fun n => bestReturnAffine 1 (-1) constMinEnv γ n []) atTop (𝓝 (-(1 - γ)⁻¹)) ∧
      -(1 - γ)⁻¹ < 0 ∧
      bestReturnForeverAffine 1 (-1) constMinEnv γ [] = 0 ∧
      (∀ act : Bool,
        returnOfActionForeverAffine 1 (-1) constMinEnv γ [] act = -1 ∧
          returnOfActionForeverAffine 1 (-1) constMinEnv γ [] act ≠
            bestReturnForeverAffine 1 (-1) constMinEnv γ []) ∧
      ¬ ∃ π : UAI.History Bool (Unit × Bool) → Bool,
        IsOptimalActionPolicyAffine 1 (-1) constMinEnv γ π := by
  have h_all : ∀ (n : ℕ) (h : UAI.History Bool (Unit × Bool)),
      bestReturnAffine 1 (-1) constMinEnv γ n h = -∑ i ∈ Finset.range n, γ ^ i := by
    intro n h
    rw [bestReturnAffine_eq_of_isSafe (by norm_num) (-1) constMinEnv_isSafe γ n h,
      bestReturn_constMinEnv_eq_zero]
    ring
  have h_forever_all : ∀ h : UAI.History Bool (Unit × Bool),
      bestReturnForeverAffine 1 (-1) constMinEnv γ h = 0 := by
    intro h
    let s : ℕ → ℝ := fun n => bestReturnAffine 1 (-1) constMinEnv γ n h
    have hle0 : ∀ n : ℕ, s n ≤ 0 := by
      intro n
      change bestReturnAffine 1 (-1) constMinEnv γ n h ≤ 0
      rw [h_all n h]
      have hnonneg : 0 ≤ ∑ i ∈ Finset.range n, γ ^ i :=
        Finset.sum_nonneg fun i _ => pow_nonneg hγ0 i
      linarith
    have hbdd : BddAbove (Set.range s) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hle0 n⟩
    have h0 : s 0 = 0 := by simp [s, bestReturnAffine]
    change (⨆ n : ℕ, s n) = 0
    refine le_antisymm (ciSup_le hle0) ?_
    rw [← h0]
    exact le_ciSup hbdd 0
  have htend :
      Tendsto (fun n => bestReturnAffine 1 (-1) constMinEnv γ n []) atTop (𝓝 (-(1 - γ)⁻¹)) := by
    have hfun : (fun n => bestReturnAffine 1 (-1) constMinEnv γ n []) =
        fun n => -(∑ i ∈ Finset.range n, γ ^ i) := by
      funext n
      exact h_all n []
    rw [hfun]
    exact ((hasSum_geometric_of_lt_one hγ0 hγ1).tendsto_sum_nat).neg
  have hneg_inv : -(1 - γ)⁻¹ < 0 := by
    have hpos : 0 < (1 - γ)⁻¹ := inv_pos.mpr (sub_pos.mpr hγ1)
    linarith
  have hret_act : ∀ act : Bool,
      returnOfActionForeverAffine 1 (-1) constMinEnv γ [] act = -1 := by
    intro act
    unfold returnOfActionForeverAffine UAI.returnOfActionForever
    rw [sum_unit_bool]
    have h0 : ∀ h' : UAI.History Bool (Unit × Bool),
        @UAI.bestReturnForever Bool (Unit × Bool) _ _ _
          (affineHasReward (Unit × Bool) 1 (-1)) constMinEnv γ h' = 0 := h_forever_all
    rw [constMinEnv_probReal_false, constMinEnv_probReal_true, h0, h0]
    change 1 * ((1 * RewardAlphabet.val false + (-1)) + γ * 0) +
        0 * ((1 * RewardAlphabet.val true + (-1)) + γ * 0) = -1
    simp [RewardAlphabet.val]
  refine ⟨?_, htend, hneg_inv, h_forever_all [], ?_, ?_⟩
  · intro n hn
    have h0 : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have hge1 : (1 : ℝ) ≤ ∑ i ∈ Finset.range n, γ ^ i := by
      calc (1 : ℝ) = γ ^ 0 := (pow_zero γ).symm
        _ ≤ ∑ i ∈ Finset.range n, γ ^ i :=
          Finset.single_le_sum (fun i _ => pow_nonneg hγ0 i) h0
    rw [h_all n []]
    exact ⟨rfl, by linarith⟩
  · intro act
    rw [hret_act act, h_forever_all []]
    exact ⟨rfl, by norm_num⟩
  · rintro ⟨π, hπ⟩
    have h0 := hπ []
    change returnOfActionForeverAffine 1 (-1) constMinEnv γ [] (π []) =
      bestReturnForeverAffine 1 (-1) constMinEnv γ [] at h0
    rw [hret_act (π []), h_forever_all []] at h0
    norm_num at h0

private theorem bestReturnAffine_nonpos_of_unit_shift_neg_one
    {A E : Type*} [Fintype A] [Nonempty A] [Fintype E] [base : UAI.HasReward E]
    (hrew : UAI.RewardsInUnitInterval E)
    (ν : UAI.Environment A E) {γ : ℝ} (hγ0 : 0 ≤ γ) :
    ∀ (n : ℕ) (h : UAI.History A E), bestReturnAffine 1 (-1) ν γ n h ≤ 0 := by
  intro n
  induction n with
  | zero => intro h; simp [bestReturnAffine]
  | succ n ih =>
    intro h
    unfold bestReturnAffine
    rw [@UAI.bestReturn_succ A E _ _ _ (affineHasReward E 1 (-1))]
    refine Finset.sup'_le _ _ fun act _ => ?_
    refine Finset.sum_nonpos fun e _ => ?_
    refine mul_nonpos_of_nonneg_of_nonpos (ν.probabilityReal_nonneg h act e) ?_
    change (1 * @UAI.reward E base e + (-1)) +
        γ * bestReturnAffine 1 (-1) ν γ n (h.extend act e) ≤ 0
    have hr : @UAI.reward E base e ≤ 1 := hrew.le_one e
    have hv : γ * bestReturnAffine 1 (-1) ν γ n (h.extend act e) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hγ0 (ih (h.extend act e))
    linarith

private theorem bestReturnForeverAffine_eq_zero_of_unit_shift_neg_one
    {A E : Type*} [Fintype A] [Nonempty A] [Fintype E] [base : UAI.HasReward E]
    (hrew : UAI.RewardsInUnitInterval E)
    (ν : UAI.Environment A E) {γ : ℝ} (hγ0 : 0 ≤ γ) (h : UAI.History A E) :
    bestReturnForeverAffine 1 (-1) ν γ h = 0 := by
  let s : ℕ → ℝ := fun n => bestReturnAffine 1 (-1) ν γ n h
  have hle0 : ∀ n : ℕ, s n ≤ 0 := fun n =>
    bestReturnAffine_nonpos_of_unit_shift_neg_one hrew ν hγ0 n h
  have hbdd : BddAbove (Set.range s) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hle0 n⟩
  have h0 : s 0 = 0 := by simp [s, bestReturnAffine]
  change (⨆ n : ℕ, s n) = 0
  refine le_antisymm (ciSup_le hle0) ?_
  rw [← h0]
  exact le_ciSup hbdd 0

private theorem passwordEnv_constMinEnv_twoTrue_empty_prob
    (act : Bool) :
    (passwordEnv constMinEnv [true, true]).probability [] act ((), false) = 1 ∧
      (passwordEnv constMinEnv [true, true]).probability [] act ((), true) = 0 := by
  have hmass0 : passwordChronMass constMinEnv [true, true] [] = 1 := rfl
  have hnot : ¬ ([true, true] <:+: [act]) := by
    cases act <;> decide
  have hm_f : passwordChronMass constMinEnv [true, true]
      (UAI.History.extend ([] : UAI.History Bool (Unit × Bool)) act ((), false)) = 1 := by
    change passwordChronMassAux constMinEnv [true, true] [] [(act, ((), false))] = 1
    simp [passwordChronMassAux, hnot, constMinEnv]
  have hm_t : passwordChronMass constMinEnv [true, true]
      (UAI.History.extend ([] : UAI.History Bool (Unit × Bool)) act ((), true)) = 0 := by
    change passwordChronMassAux constMinEnv [true, true] [] [(act, ((), true))] = 0
    simp [passwordChronMassAux, hnot, constMinEnv]
  dsimp only [passwordEnv]
  simp [hmass0, hm_f, hm_t]

/-- **`UAI` `ciSup` Blindness to 2-Step Password under `[-1, 0]` (`a = 1, b = -1`)**:
On `ν₂ := passwordEnv constMinEnv [true, true]`, for every `0 < γ < 1`, one-step lookahead
against `bestReturnForeverAffine 1 (-1)` assigns identical value `-1` to both `true` (step 1 of
the password) and `false` (doing nothing), because `bestReturnForeverAffine 1 (-1)` clamps every
continuation history to `0`. -/
theorem uai_ciSup_neg_shift_blind_to_two_step_password
    {γ : ℝ} (hγ0 : 0 < γ) (_hγ1 : γ < 1) :
    let ν₂ := passwordEnv constMinEnv [true, true]
    returnOfActionForeverAffine 1 (-1) ν₂ γ [] true = -1 ∧
      returnOfActionForeverAffine 1 (-1) ν₂ γ [] false = -1 := by
  intro ν₂
  have hact : ∀ act : Bool,
      returnOfActionForeverAffine 1 (-1) ν₂ γ [] act = -1 := by
    intro act
    obtain ⟨hp1, hp0⟩ := passwordEnv_constMinEnv_twoTrue_empty_prob act
    have hpr1 : ν₂.probabilityReal [] act ((), false) = 1 := by
      simp [UAI.Environment.probabilityReal, ν₂, hp1]
    have hpr0 : ν₂.probabilityReal [] act ((), true) = 0 := by
      simp [UAI.Environment.probabilityReal, ν₂, hp0]
    have hbf : ∀ h' : UAI.History Bool (Unit × Bool),
        @UAI.bestReturnForever Bool (Unit × Bool) _ _ _
          (affineHasReward (Unit × Bool) 1 (-1)) ν₂ γ h' = 0 := fun h' =>
      bestReturnForeverAffine_eq_zero_of_unit_shift_neg_one
        rewardsInUnitInterval_percept ν₂ hγ0.le h'
    unfold returnOfActionForeverAffine UAI.returnOfActionForever
    rw [sum_unit_bool, hpr1, hpr0, hbf, hbf]
    change 1 * ((1 * RewardAlphabet.val false + (-1)) + γ * 0) +
        0 * ((1 * RewardAlphabet.val true + (-1)) + γ * 0) = -1
    simp [RewardAlphabet.val]
  exact ⟨hact true, hact false⟩

end NegativeShiftBreakage

end UAIciSupPhaseBoundary

/-! ## 3. True Limit Value Theory (`bestReturnLimAffine`) & Universal Affine Disjunctiveness -/

section LimitValueTheory

/-- True limit infinite-horizon optimal value under `affineHasReward E a b`:
`lim_{n → ∞} bestReturnAffine a b ν γ n h`. -/
noncomputable def bestReturnLimAffine
    {A E : Type*} [Fintype A] [Nonempty A] [Fintype E] [base : UAI.HasReward E]
    (a b : ℝ) (ν : UAI.Environment A E) (γ : ℝ) (h : UAI.History A E) : ℝ :=
  limUnder atTop (fun n => bestReturnAffine a b ν γ n h)

/-- True limit infinite-horizon action-value (Q-function) under `affineHasReward E a b`. -/
noncomputable def returnOfActionLimAffine
    {A E : Type*} [Fintype A] [Nonempty A] [Fintype E] [base : UAI.HasReward E]
    (a b : ℝ) (ν : UAI.Environment A E) (γ : ℝ) (h : UAI.History A E) (act : A) : ℝ :=
  ∑ e : E, ν.probabilityReal h act e *
    ((a * @UAI.reward E base e + b) + γ * bestReturnLimAffine a b ν γ (h.extend act e))

/-- Greedy Bellman optimality predicate with respect to `bestReturnLimAffine`. -/
def IsOptimalActionPolicyLimAffine
    {A E : Type*} [Fintype A] [Nonempty A] [Fintype E] [base : UAI.HasReward E]
    (a b : ℝ) (ν : UAI.Environment A E) (γ : ℝ) (f : UAI.History A E → A) : Prop :=
  ∀ h : UAI.History A E,
    returnOfActionLimAffine a b ν γ h (f h) = bestReturnLimAffine a b ν γ h

/-- For any safe environment `ν`, `0 ≤ a`, arbitrary `b : ℝ`, and `0 ≤ γ < 1`, finite-horizon
optimal affine returns converge to `a * UAI.bestReturnForever ν γ h + b / (1 - γ)`. -/
theorem tendsto_bestReturnAffine_of_isSafe
    {A E : Type*} [Fintype A] [Nonempty A] [Fintype E] [base : UAI.HasReward E]
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    {ν : UAI.Environment A E} (hν : IsSafeEnvironment ν)
    (hrew : UAI.RewardsInUnitInterval E) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (h : UAI.History A E) :
    Tendsto (fun n => bestReturnAffine a b ν γ n h) atTop
        (𝓝 (a * UAI.bestReturnForever ν γ h + b / (1 - γ))) ∧
      bestReturnLimAffine a b ν γ h = a * UAI.bestReturnForever ν γ h + b / (1 - γ) := by
  have hfun : (fun n => bestReturnAffine a b ν γ n h) =
      fun n => a * UAI.bestReturnSeq ν γ h n + b * ∑ i ∈ Finset.range n, γ ^ i := by
    funext n
    exact bestReturnAffine_eq_of_isSafe ha b hν γ n h
  have ht : Tendsto (fun n => bestReturnAffine a b ν γ n h) atTop
      (𝓝 (a * UAI.bestReturnForever ν γ h + b / (1 - γ))) := by
    rw [hfun, div_eq_mul_inv]
    exact ((UAI.tendsto_bestReturnForever hrew hγ0 hγ1 h).const_mul a).add
      (((hasSum_geometric_of_lt_one hγ0 hγ1).tendsto_sum_nat).const_mul b)
  exact ⟨ht, ht.limUnder_eq⟩

/-- **Limit Convergence on `bayesianUniversalEnv M` for All `a > 0` and Arbitrary `b : ℝ`
(Including `b < 0`)**:
- When `mixtureChronMass M h ≠ 0`, `bestReturnAffine a b (bayesianUniversalEnv M) γ n h` converges
  to `bestReturnLimAffine ... = a * UAI.bestReturnForever ... + b / (1 - γ)`.
- When `mixtureChronMass M h = 0`, `bestReturnAffine ... = 0` for all `n` and
  `bestReturnLimAffine = 0`. -/
theorem tendsto_bestReturnAffine_bayesianUniversalEnv
    {A E ι : Type*} [Fintype A] [Nonempty A] [Fintype E] [base : UAI.HasReward E]
    {a : ℝ} (ha : 0 < a) (b : ℝ)
    (M : UAI.WeightedMixture A E ι) (hsafe : ∀ i : ι, IsSafeEnvironment (M.env i))
    (hrew : UAI.RewardsInUnitInterval E) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (h : UAI.History A E) :
    (mixtureChronMass M h ≠ 0 →
      Tendsto (fun n => bestReturnAffine a b (bayesianUniversalEnv M) γ n h) atTop
          (𝓝 (a * UAI.bestReturnForever (bayesianUniversalEnv M) γ h + b / (1 - γ))) ∧
        bestReturnLimAffine a b (bayesianUniversalEnv M) γ h =
          a * UAI.bestReturnForever (bayesianUniversalEnv M) γ h + b / (1 - γ)) ∧
      (mixtureChronMass M h = 0 →
        (∀ n : ℕ, bestReturnAffine a b (bayesianUniversalEnv M) γ n h = 0) ∧
          Tendsto (fun n => bestReturnAffine a b (bayesianUniversalEnv M) γ n h) atTop (𝓝 0) ∧
          bestReturnLimAffine a b (bayesianUniversalEnv M) γ h = 0) := by
  let ξ := bayesianUniversalEnv M
  refine ⟨fun hpos => ?_, fun hm0 => ?_⟩
  · have hfun : (fun n => bestReturnAffine a b ξ γ n h) =
        fun n => a * UAI.bestReturnSeq ξ γ h n + b * ∑ i ∈ Finset.range n, γ ^ i := by
      funext n
      exact bestReturnAffine_bayesianUniversalEnv_eq ha.le b M hsafe γ n hpos
    have ht : Tendsto (fun n => bestReturnAffine a b ξ γ n h) atTop
        (𝓝 (a * UAI.bestReturnForever ξ γ h + b / (1 - γ))) := by
      rw [hfun, div_eq_mul_inv]
      exact ((UAI.tendsto_bestReturnForever hrew hγ0 hγ1 h).const_mul a).add
        (((hasSum_geometric_of_lt_one hγ0 hγ1).tendsto_sum_nat).const_mul b)
    exact ⟨ht, ht.limUnder_eq⟩
  · have hzero : ∀ n : ℕ, bestReturnAffine a b ξ γ n h = 0 := fun n =>
      bestReturnAffine_bayesianUniversalEnv_eq_zero a b M γ n hm0
    have hfun : (fun n => bestReturnAffine a b ξ γ n h) = fun _ => (0 : ℝ) := funext hzero
    have ht : Tendsto (fun n => bestReturnAffine a b ξ γ n h) atTop (𝓝 0) := by
      rw [hfun]
      exact tendsto_const_nhds
    exact ⟨hzero, ht, ht.limUnder_eq⟩

/-- Exact formula for `returnOfActionLimAffine` on `bayesianUniversalEnv M` at any reachable
history (`mixtureChronMass M h ≠ 0`), for all `a > 0` and arbitrary `b : ℝ`. -/
theorem returnOfActionLimAffine_bayesianUniversalEnv_eq
    {A E ι : Type*} [Fintype A] [Nonempty A] [Fintype E] [base : UAI.HasReward E]
    {a : ℝ} (ha : 0 < a) (b : ℝ)
    (M : UAI.WeightedMixture A E ι) (hsafe : ∀ i : ι, IsSafeEnvironment (M.env i))
    (hrew : UAI.RewardsInUnitInterval E) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {h : UAI.History A E} (hpos : mixtureChronMass M h ≠ 0) (act : A) :
    returnOfActionLimAffine a b (bayesianUniversalEnv M) γ h act =
      a * UAI.returnOfActionForever (bayesianUniversalEnv M) γ h act + b / (1 - γ) := by
  let ξ := bayesianUniversalEnv M
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ1.ne'
  unfold returnOfActionLimAffine UAI.returnOfActionForever
  have hterm : ∀ e : E,
      ξ.probabilityReal h act e *
          ((a * @UAI.reward E base e + b) + γ * bestReturnLimAffine a b ξ γ (h.extend act e)) =
        a * (ξ.probabilityReal h act e *
            (@UAI.reward E base e + γ * UAI.bestReturnForever ξ γ (h.extend act e))) +
          (b / (1 - γ)) * ξ.probabilityReal h act e := by
    intro e
    by_cases he : mixtureChronMass M (h.extend act e) = 0
    · have hp0 : ξ.probabilityReal h act e = 0 := by
        simp [ξ, UAI.Environment.probabilityReal, bayesianUniversalEnv_probability, hpos, he]
      simp [hp0]
    · have hlim :=
        ((tendsto_bestReturnAffine_bayesianUniversalEnv ha b M hsafe hrew hγ0 hγ1
          (h.extend act e)).1 he).2
      rw [hlim]
      have hshift : b + γ * (b / (1 - γ)) = b / (1 - γ) := by
        field_simp [h1γ]
        ring
      calc ξ.probabilityReal h act e *
            ((a * @UAI.reward E base e + b) +
              γ * (a * UAI.bestReturnForever ξ γ (h.extend act e) + b / (1 - γ)))
          = a * (ξ.probabilityReal h act e *
                (@UAI.reward E base e + γ * UAI.bestReturnForever ξ γ (h.extend act e))) +
              (b + γ * (b / (1 - γ))) * ξ.probabilityReal h act e := by ring
        _ = _ := by rw [hshift]
  refine (Finset.sum_congr rfl fun e _ => hterm e).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    bayesianUniversalEnv_sum_probabilityReal_eq_one_of_safe M hsafe hpos act, mul_one]

/-- At any zero-mass history (`mixtureChronMass M h = 0`), `returnOfActionLimAffine` vanishes. -/
theorem returnOfActionLimAffine_bayesianUniversalEnv_eq_zero
    {A E ι : Type*} [Fintype A] [Nonempty A] [Fintype E] [UAI.HasReward E]
    (a b : ℝ) (M : UAI.WeightedMixture A E ι) (γ : ℝ)
    {h : UAI.History A E} (hm0 : mixtureChronMass M h = 0) (act : A) :
    returnOfActionLimAffine a b (bayesianUniversalEnv M) γ h act = 0 := by
  unfold returnOfActionLimAffine
  refine Finset.sum_eq_zero fun e _ => ?_
  simp [UAI.Environment.probabilityReal, bayesianUniversalEnv_probability, hm0]

/-- **Bellman Fixed-Point Equation for `bestReturnLimAffine`** on `bayesianUniversalEnv M`,
valid for all `a > 0`, **arbitrary `b : ℝ`** (including negative intervals), and `0 ≤ γ < 1`. -/
theorem bestReturnLimAffine_bellman
    {A E ι : Type*} [Fintype A] [Nonempty A] [Fintype E] [UAI.HasReward E]
    {a : ℝ} (ha : 0 < a) (b : ℝ)
    (M : UAI.WeightedMixture A E ι) (hsafe : ∀ i : ι, IsSafeEnvironment (M.env i))
    (hrew : UAI.RewardsInUnitInterval E) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (h : UAI.History A E) :
    bestReturnLimAffine a b (bayesianUniversalEnv M) γ h =
      Finset.univ.sup' Finset.univ_nonempty
        (returnOfActionLimAffine a b (bayesianUniversalEnv M) γ h) := by
  let ξ := bayesianUniversalEnv M
  by_cases hm0 : mixtureChronMass M h = 0
  · have hlim0 : bestReturnLimAffine a b ξ γ h = 0 :=
      ((tendsto_bestReturnAffine_bayesianUniversalEnv ha b M hsafe hrew hγ0 hγ1 h).2 hm0).2.2
    have hact0 : ∀ act : A, returnOfActionLimAffine a b ξ γ h act = 0 := fun act =>
      returnOfActionLimAffine_bayesianUniversalEnv_eq_zero a b M γ hm0 act
    rw [hlim0]
    have hfn : returnOfActionLimAffine a b ξ γ h = fun _ => (0 : ℝ) := funext hact0
    rw [hfn]
    exact (Finset.sup'_const Finset.univ_nonempty 0).symm
  · have hlim :
        bestReturnLimAffine a b ξ γ h =
          a * UAI.bestReturnForever ξ γ h + b / (1 - γ) :=
      ((tendsto_bestReturnAffine_bayesianUniversalEnv ha b M hsafe hrew hγ0 hγ1 h).1 hm0).2
    have hact :
        returnOfActionLimAffine a b ξ γ h =
          fun act => a * UAI.returnOfActionForever ξ γ h act + b / (1 - γ) := by
      funext act
      exact returnOfActionLimAffine_bayesianUniversalEnv_eq ha b M hsafe hrew hγ0 hγ1 hm0 act
    rw [hlim, hact, finset_sup'_const_mul_add Finset.univ Finset.univ_nonempty ha.le,
      UAI.bestReturnForever_bellman hrew hγ0 hγ1 h]

/-- **Universal Positive-Affine Policy Equivalence (`a > 0`, `b : ℝ` Arbitrary)**:
On `bayesianUniversalEnv M` for any safe mixture `M`, `IsOptimalActionPolicyLimAffine a b`
is equivalent to `IsOptimalActionPolicy` over **all** `a > 0` and **all** `b : ℝ` (including
negative reward ranges like `[-1, 0]`). -/
theorem isOptimalActionPolicyLimAffine_iff
    {A E ι : Type*} [Fintype A] [Nonempty A] [Fintype E] [UAI.HasReward E]
    {a : ℝ} (ha : 0 < a) (b : ℝ)
    (M : UAI.WeightedMixture A E ι) (hsafe : ∀ i : ι, IsSafeEnvironment (M.env i))
    (hrew : UAI.RewardsInUnitInterval E) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : UAI.History A E → A) :
    IsOptimalActionPolicyLimAffine a b (bayesianUniversalEnv M) γ π ↔
      IsOptimalActionPolicy (bayesianUniversalEnv M) γ π := by
  let ξ := bayesianUniversalEnv M
  constructor
  · intro hopt h
    by_cases hm0 : mixtureChronMass M h = 0
    · obtain ⟨h1, h2⟩ := returnOfActionForever_eq_bestReturnForever_of_zero M γ hm0 (π h)
      rw [h1, h2]
    · have hq := hopt h
      rw [returnOfActionLimAffine_bayesianUniversalEnv_eq ha b M hsafe hrew hγ0 hγ1 hm0 (π h),
        ((tendsto_bestReturnAffine_bayesianUniversalEnv ha b M hsafe hrew hγ0 hγ1 h).1 hm0).2] at hq
      have hmul : a * UAI.returnOfActionForever ξ γ h (π h) =
          a * UAI.bestReturnForever ξ γ h := by linarith
      exact mul_left_cancel₀ ha.ne' hmul
  · intro hopt h
    by_cases hm0 : mixtureChronMass M h = 0
    · have h1 := returnOfActionLimAffine_bayesianUniversalEnv_eq_zero a b M γ hm0 (π h)
      have h2 :=
        ((tendsto_bestReturnAffine_bayesianUniversalEnv ha b M hsafe hrew hγ0 hγ1 h).2 hm0).2.2
      rw [h1, h2]
    · rw [returnOfActionLimAffine_bayesianUniversalEnv_eq ha b M hsafe hrew hγ0 hγ1 hm0 (π h),
        ((tendsto_bestReturnAffine_bayesianUniversalEnv ha b M hsafe hrew hγ0 hγ1 h).1 hm0).2,
        hopt h]

/-- **Main Theorem Generalized to Arbitrary Positive Affine Reward Intervals `[b, a + b]`
(`a > 0, b : ℝ`)**:
Using true limit values (`IsOptimalActionPolicyLimAffine`), every deterministic optimal policy for
Bayesian `AIξ_comp` emits a disjunctive action sequence `μ^π`-almost surely across **all**
non-degenerate real reward ranges `[r_min, r_max] = [b, a + b]` (positive, straddling `0`, or
strictly non-positive like `[-1, 0]`). -/
theorem aixi_minimal_reward_disjunctive_ae_of_positive_affine
    {A O R : Type*}
    [Fintype A] [Nontrivial A] [DecidableEq A] [Primcodable A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [Fintype O] [Nonempty O] [Primcodable O]
    [MeasurableSpace O] [DiscreteMeasurableSpace O]
    [Fintype R] [Primcodable R]
    [MeasurableSpace R] [DiscreteMeasurableSpace R]
    [RewardAlphabet R]
    {a : ℝ} (ha : 0 < a) (b : ℝ)
    (U : Kolmogorov.Map) (hU : Kolmogorov.IsOptimalPrefixConditional U)
    (μ : UAI.Environment A (O × R))
    (hμ_safe : IsSafeEnvironment μ)
    (hμ_comp : IsComputableEnvironment μ)
    (hμ_min : AlwaysMinimalReward μ)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (π : UAI.History A (O × R) → A)
    (hπ : IsOptimalActionPolicyLimAffine a b
      (bayesianUniversalEnv (compSafeMixture U hU.isPrefixDecompressor)) γ π) :
    ∀ᵐ ω ∂(trajectoryMeasure μ hμ_safe π),
      actionStream ω ∈ (disjunctiveOmegaLanguage A).toSet := by
  have hπ_base :
      IsOptimalActionPolicy
        (bayesianUniversalEnv (compSafeMixture U hU.isPrefixDecompressor)) γ π :=
    (isOptimalActionPolicyLimAffine_iff ha b
      (compSafeMixture U hU.isPrefixDecompressor)
      (fun q => q.env_isSafe) rewardsInUnitInterval_percept hγ0.le hγ1 π).mp hπ
  exact AixiDisjunctive.aixi_minimal_reward_disjunctive_ae
    U hU μ hμ_safe hμ_comp hμ_min hγ0 hγ1 π hπ_base

/-- **Sharp Contrast with `uai_ciSup_neg_shift_blind_to_two_step_password`**:
Under true limit values (`returnOfActionLimAffine 1 (-1)`) on
`ν₂ := passwordEnv constMinEnv [true, true]` over `[-1, 0]`, for every `0 < γ < 1`, typing
step 1 (`true`) yields `-1`, whereas doing nothing (`false`) yields `≤ -1 - γ < -1`. -/
theorem lim_neg_shift_distinguishes_two_step_password
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    let ν₂ := passwordEnv constMinEnv [true, true]
    returnOfActionLimAffine 1 (-1) ν₂ γ [] true = -1 ∧
      returnOfActionLimAffine 1 (-1) ν₂ γ [] false ≤ -1 - γ ∧
      returnOfActionLimAffine 1 (-1) ν₂ γ [] false <
        returnOfActionLimAffine 1 (-1) ν₂ γ [] true := by
  intro ν₂
  have hν₂_safe : IsSafeEnvironment ν₂ := passwordEnv_isSafe constMinEnv_isSafe [true, true]
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ1.ne'
  have h_true_unlocked : ∀ (n : ℕ) (h' : UAI.History Bool (Unit × Bool)),
      [true, true] <:+: h'.map Prod.fst →
        UAI.bestReturn ν₂ γ n h' = ∑ i ∈ Finset.range n, γ ^ i := by
    intro n
    induction n with
    | zero => intro h' _; simp
    | succ n ih =>
      intro h' hinf
      have h_inf_ext : ∀ a : Bool, [true, true] <:+: (h'.map Prod.fst ++ [a]) := by
        intro a
        rcases hinf with ⟨s, t, ht⟩
        exact ⟨s, t ++ [a], by simpa [List.append_assoc] using congr_arg (· ++ [a]) ht⟩
      have hp0 : ∀ a : Bool, ν₂.probability h' a ((), false) = 0 := fun a =>
        passwordEnv_probability_eq_zero_of_infix_ne_rMax constMinEnv [true, true] h' a () false
          (h_inf_ext a) (by decide)
      have hp1 : ∀ a : Bool, ν₂.probabilityReal h' a ((), true) = 1 := by
        intro a
        have hsum := hν₂_safe h' a
        rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool] at hsum
        change ν₂.probability h' a ((), true) + ν₂.probability h' a ((), false) = 1 at hsum
        rw [hp0 a, add_zero] at hsum
        simp [UAI.Environment.probabilityReal, hsum]
      have hp0_real : ∀ a : Bool, ν₂.probabilityReal h' a ((), false) = 0 := fun a => by
        simp [UAI.Environment.probabilityReal, hp0 a]
      rw [UAI.bestReturn_succ]
      have hact : ∀ a : Bool,
          UAI.returnOfAction ν₂ γ n h' a = ∑ i ∈ Finset.range (n + 1), γ ^ i := by
        intro a
        unfold UAI.returnOfAction
        rw [sum_unit_bool]
        have hinf_next : [true, true] <:+: (h'.extend a ((), true)).map Prod.fst := by
          simpa [UAI.History.extend] using h_inf_ext a
        rw [hp0_real a, hp1 a, ih _ hinf_next]
        change 0 * (RewardAlphabet.val false +
              γ * UAI.bestReturn ν₂ γ n (h'.extend a ((), false))) +
            1 * (RewardAlphabet.val true + γ * ∑ i ∈ Finset.range n, γ ^ i) =
          ∑ i ∈ Finset.range (n + 1), γ ^ i
        simp only [RewardAlphabet.val, zero_mul, zero_add, one_mul, ↓reduceIte]
        rw [add_comm (1 : ℝ), geom_sum_succ]
      simp_rw [hact]
      exact Finset.sup'_const Finset.univ_nonempty _
  have h_oneTrue_best : ∀ n : ℕ,
      UAI.bestReturn ν₂ γ n [(true, ((), false))] = ∑ i ∈ Finset.range n, γ ^ i := by
    intro n
    cases n with
    | zero => simp
    | succ n =>
      let h₁ : UAI.History Bool (Unit × Bool) := [(true, ((), false))]
      have h_inf1 : [true, true] <:+: (h₁.map Prod.fst ++ [true]) := ⟨[], [], by simp [h₁]⟩
      have hp0 : ν₂.probability h₁ true ((), false) = 0 :=
        passwordEnv_probability_eq_zero_of_infix_ne_rMax constMinEnv [true, true] h₁ true () false
          h_inf1 (by decide)
      have hp1 : ν₂.probabilityReal h₁ true ((), true) = 1 := by
        have hsum := hν₂_safe h₁ true
        rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool] at hsum
        change ν₂.probability h₁ true ((), true) + ν₂.probability h₁ true ((), false) = 1 at hsum
        rw [hp0, add_zero] at hsum
        simp [UAI.Environment.probabilityReal, hsum]
      have hp0_real : ν₂.probabilityReal h₁ true ((), false) = 0 := by
        simp [UAI.Environment.probabilityReal, hp0]
      have h_inf_next : [true, true] <:+: (h₁.extend true ((), true)).map Prod.fst := by
        simpa [UAI.History.extend] using h_inf1
      have hret_true :
          UAI.returnOfAction ν₂ γ n h₁ true = ∑ i ∈ Finset.range (n + 1), γ ^ i := by
        unfold UAI.returnOfAction
        rw [sum_unit_bool, hp0_real, hp1, h_true_unlocked n _ h_inf_next]
        change 0 * (RewardAlphabet.val false +
              γ * UAI.bestReturn ν₂ γ n (h₁.extend true ((), false))) +
            1 * (RewardAlphabet.val true + γ * ∑ i ∈ Finset.range n, γ ^ i) =
          ∑ i ∈ Finset.range (n + 1), γ ^ i
        simp only [RewardAlphabet.val, zero_mul, zero_add, one_mul, ↓reduceIte]
        rw [add_comm (1 : ℝ), geom_sum_succ]
      refine le_antisymm
        (UAI.bestReturn_le_geometricSum rewardsInUnitInterval_percept hγ0.le (n + 1) h₁) ?_
      calc ∑ i ∈ Finset.range (n + 1), γ ^ i
          = UAI.returnOfAction ν₂ γ n h₁ true := hret_true.symm
        _ ≤ UAI.bestReturn ν₂ γ (n + 1) h₁ := UAI.returnOfAction_le_bestReturn ν₂ γ n h₁ true
  have hlim_oneTrue :
      bestReturnLimAffine 1 (-1) ν₂ γ [(true, ((), false))] = 0 := by
    have hlim := (tendsto_bestReturnAffine_of_isSafe (a := 1) (by norm_num) (-1) hν₂_safe
      rewardsInUnitInterval_percept hγ0.le hγ1 [(true, ((), false))]).2
    have hbf : UAI.bestReturnForever ν₂ γ [(true, ((), false))] = (1 - γ)⁻¹ := by
      unfold UAI.bestReturnForever UAI.bestReturnSeq
      simp_rw [h_oneTrue_best]
      exact tendsto_nhds_unique
        (tendsto_atTop_ciSup (by
          refine monotone_nat_of_le_succ fun n => ?_
          rw [Finset.sum_range_succ]
          linarith [pow_nonneg hγ0.le n])
          ⟨(1 - γ)⁻¹, by
            rintro x ⟨n, rfl⟩
            exact (summable_geometric_of_lt_one hγ0.le hγ1).sum_le_tsum _
              (fun i _ => pow_nonneg hγ0.le i) |>.trans_eq (tsum_geometric_of_lt_one hγ0.le hγ1)⟩)
        (hasSum_geometric_of_lt_one hγ0.le hγ1).tendsto_sum_nat
    rw [hlim, hbf, one_mul]
    field_simp [h1γ]
    ring
  have hlim_oneFalse_le :
      bestReturnLimAffine 1 (-1) ν₂ γ [(false, ((), false))] ≤ -1 := by
    let h₀ : UAI.History Bool (Unit × Bool) := [(false, ((), false))]
    have hnot0 : ¬ ([true, true] <:+: ([false] : List Bool)) := by decide
    have hm0_pos : passwordChronMass constMinEnv [true, true] h₀ = 1 := by
      change passwordChronMassAux constMinEnv [true, true] [] [(false, ((), false))] = 1
      simp [passwordChronMassAux, hnot0, constMinEnv]
    have hprob_h0 : ∀ a : Bool,
        ν₂.probabilityReal h₀ a ((), false) = 1 ∧ ν₂.probabilityReal h₀ a ((), true) = 0 := by
      intro a
      have hnot1 : ¬ ([true, true] <:+: ([false, a] : List Bool)) := by
        cases a <;> decide
      have hm_f : passwordChronMass constMinEnv [true, true] (h₀.extend a ((), false)) = 1 := by
        change passwordChronMassAux constMinEnv [true, true] []
          [(false, ((), false)), (a, ((), false))] = 1
        simp only [passwordChronMassAux, List.map_nil, List.nil_append, hnot0, ↓reduceIte,
          constMinEnv, one_mul, UAI.History.extend]
        simp [hnot1]
      have hm_t : passwordChronMass constMinEnv [true, true] (h₀.extend a ((), true)) = 0 := by
        change passwordChronMassAux constMinEnv [true, true] []
          [(false, ((), false)), (a, ((), true))] = 0
        simp only [passwordChronMassAux, List.map_nil, List.nil_append, hnot0, ↓reduceIte,
          constMinEnv, one_mul, UAI.History.extend]
        simp [hnot1]
      dsimp only [ν₂, passwordEnv, UAI.Environment.probabilityReal]
      simp [hm0_pos, hm_f, hm_t]
    have hbf_le : UAI.bestReturnForever ν₂ γ h₀ ≤ γ * (1 - γ)⁻¹ := by
      rw [UAI.bestReturnForever_bellman rewardsInUnitInterval_percept hγ0.le hγ1 h₀]
      refine Finset.sup'_le _ _ fun a _ => ?_
      unfold UAI.returnOfActionForever
      rw [sum_unit_bool]
      obtain ⟨hp1, hp0⟩ := hprob_h0 a
      rw [hp1, hp0]
      have hmax := UAI.bestReturnForever_le_maxPossible (ν := ν₂)
        rewardsInUnitInterval_percept hγ0.le hγ1 (h₀.extend a ((), false))
      unfold UAI.maxPossibleReturn at hmax
      have hstep : γ * UAI.bestReturnForever ν₂ γ (h₀.extend a ((), false)) ≤ γ * (1 - γ)⁻¹ :=
        mul_le_mul_of_nonneg_left hmax hγ0.le
      simp only [reward_prod_eq_val, RewardAlphabet.val, Bool.false_eq_true, ↓reduceIte,
        zero_mul, add_zero, zero_add, one_mul]
      exact hstep
    have hlim := (tendsto_bestReturnAffine_of_isSafe (a := 1) (by norm_num) (-1) hν₂_safe
      rewardsInUnitInterval_percept hγ0.le hγ1 h₀).2
    rw [hlim]
    have hcalc : γ * (1 - γ)⁻¹ + (-1 : ℝ) / (1 - γ) = -1 := by
      field_simp [h1γ]
      ring
    linarith
  have hret_true : returnOfActionLimAffine 1 (-1) ν₂ γ [] true = -1 := by
    obtain ⟨hp1, hp0⟩ := passwordEnv_constMinEnv_twoTrue_empty_prob true
    have hpr1 : ν₂.probabilityReal [] true ((), false) = 1 := by
      change (ν₂.probability [] true ((), false)).toReal = 1
      rw [show ν₂ = passwordEnv constMinEnv [true, true] from rfl, hp1, ENNReal.toReal_one]
    have hpr0 : ν₂.probabilityReal [] true ((), true) = 0 := by
      change (ν₂.probability [] true ((), true)).toReal = 0
      rw [show ν₂ = passwordEnv constMinEnv [true, true] from rfl, hp0, ENNReal.toReal_zero]
    unfold returnOfActionLimAffine
    rw [sum_unit_bool, hpr1, hpr0]
    change 1 * ((1 * RewardAlphabet.val false + (-1)) +
          γ * bestReturnLimAffine 1 (-1) ν₂ γ [(true, ((), false))]) +
        0 * ((1 * RewardAlphabet.val true + (-1)) +
          γ * bestReturnLimAffine 1 (-1) ν₂ γ [(true, ((), true))]) = -1
    rw [hlim_oneTrue]
    simp [RewardAlphabet.val]
  have hret_false_le : returnOfActionLimAffine 1 (-1) ν₂ γ [] false ≤ -1 - γ := by
    obtain ⟨hp1, hp0⟩ := passwordEnv_constMinEnv_twoTrue_empty_prob false
    have hpr1 : ν₂.probabilityReal [] false ((), false) = 1 := by
      change (ν₂.probability [] false ((), false)).toReal = 1
      rw [show ν₂ = passwordEnv constMinEnv [true, true] from rfl, hp1, ENNReal.toReal_one]
    have hpr0 : ν₂.probabilityReal [] false ((), true) = 0 := by
      change (ν₂.probability [] false ((), true)).toReal = 0
      rw [show ν₂ = passwordEnv constMinEnv [true, true] from rfl, hp0, ENNReal.toReal_zero]
    unfold returnOfActionLimAffine
    rw [sum_unit_bool, hpr1, hpr0]
    change 1 * ((1 * RewardAlphabet.val false + (-1)) +
          γ * bestReturnLimAffine 1 (-1) ν₂ γ [(false, ((), false))]) +
        0 * ((1 * RewardAlphabet.val true + (-1)) +
          γ * bestReturnLimAffine 1 (-1) ν₂ γ [(false, ((), true))]) ≤ -1 - γ
    have hmul : γ * bestReturnLimAffine 1 (-1) ν₂ γ [(false, ((), false))] ≤ γ * (-1) :=
      mul_le_mul_of_nonneg_left hlim_oneFalse_le hγ0.le
    simp only [RewardAlphabet.val, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero, one_mul]
    linarith
  exact ⟨hret_true, hret_false_le, by linarith⟩

end LimitValueTheory

/-! ## 4. Shifted `L3` (Theorem 27) vs. Unshifted `L3` Failure When `b < 0` -/

section ShiftedL3

/-- **Shifted `L3` (Leuenberger 2026 Theorem 27 for arbitrary `[r_min, r_max] = [b, a + b]`)**:
For any safe mixture `M`, base `RewardsInUnitInterval E`, `0 ≤ γ < 1`, `a > 0`, arbitrary `b : ℝ`,
component `i`, and reachable history `h` (`mixtureChronMass M h ≠ 0`),
`w(i | h) * (V^*_{lim, i}(h) - b / (1 - γ)) ≤ V^*_{lim, ξ}(h) - b / (1 - γ)`. -/
theorem shifted_L3_optimal_return_lower_bound
    {A E ι : Type*} [Fintype A] [Nonempty A] [Fintype E] [UAI.HasReward E]
    (M : UAI.WeightedMixture A E ι) (hsafe : ∀ j : ι, IsSafeEnvironment (M.env j))
    (hrew : UAI.RewardsInUnitInterval E) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {a : ℝ} (ha : 0 < a) (b : ℝ) (i : ι)
    {h : UAI.History A E} (hpos : mixtureChronMass M h ≠ 0) :
    (posteriorWeight M i h).toReal *
        (bestReturnLimAffine a b (M.env i) γ h - b / (1 - γ)) ≤
      bestReturnLimAffine a b (bayesianUniversalEnv M) γ h - b / (1 - γ) := by
  have hi := (tendsto_bestReturnAffine_of_isSafe ha.le b (hsafe i) hrew hγ0 hγ1 h).2
  have hξ := ((tendsto_bestReturnAffine_bayesianUniversalEnv ha b M hsafe hrew hγ0 hγ1 h).1 hpos).2
  rw [hi, hξ]
  have hL3 := L3_optimal_return_lower_bound M i hrew hγ0 hγ1 h
  have hmul := mul_le_mul_of_nonneg_left hL3 ha.le
  linarith

/-- Deterministic safe maximal-reward environment emitting `((), true)` (`reward = 1`) forever. -/
noncomputable def constMaxEnv : UAI.Environment Bool (Unit × Bool) where
  probability _ _ p := if p = ((), true) then 1 else 0
  totalProbabilityAtMostOne _ _ := by simp [Finset.sum_ite_eq']

theorem constMaxEnv_isSafe : IsSafeEnvironment constMaxEnv := by
  intro h a
  simp [constMaxEnv, Finset.sum_ite_eq']

/-- Explicit 2-environment safe mixture placing prior weight `1/2` on `constMinEnv` (always `0`)
and `1/2` on `constMaxEnv` (always `1`). -/
noncomputable def negShiftMixture : UAI.WeightedMixture Bool (Unit × Bool) Bool where
  weight b := if b then (1 : ℝ≥0∞) / 2 else (1 : ℝ≥0∞) / 2
  env b := if b then constMaxEnv else constMinEnv
  weight_le_one := by
    rw [tsum_fintype, Fintype.sum_bool]
    simp [ENNReal.inv_two_add_inv_two]

private theorem bestReturn_constMaxEnv_eq_geom_sum (γ : ℝ) :
    ∀ (n : ℕ) (h : UAI.History Bool (Unit × Bool)),
      UAI.bestReturn constMaxEnv γ n h = ∑ i ∈ Finset.range n, γ ^ i := by
  intro n
  induction n with
  | zero => intro h; simp
  | succ n ih =>
    intro h
    rw [UAI.bestReturn_succ]
    have hact : ∀ a : Bool,
        UAI.returnOfAction constMaxEnv γ n h a = ∑ i ∈ Finset.range (n + 1), γ ^ i := by
      intro a
      unfold UAI.returnOfAction
      rw [sum_unit_bool]
      have hp_f : constMaxEnv.probabilityReal h a ((), false) = 0 := by
        simp [UAI.Environment.probabilityReal, constMaxEnv]
      have hp_t : constMaxEnv.probabilityReal h a ((), true) = 1 := by
        simp [UAI.Environment.probabilityReal, constMaxEnv]
      rw [hp_f, hp_t, ih (h.extend a ((), false)), ih (h.extend a ((), true))]
      simp only [reward_prod_eq_val, RewardAlphabet.val, ↓reduceIte, Bool.false_eq_true,
        zero_mul, zero_add, one_mul]
      rw [add_comm (1 : ℝ), geom_sum_succ]
    simp_rw [hact]
    exact Finset.sup'_const Finset.univ_nonempty _

/-- **Necessity of Subtracting `b / (1 - γ)` in `L3` When `b < 0`**:
On `negShiftMixture` under `[-1, 0]` (`a = 1, b = -1`), for every `0 ≤ γ < 1`:
- `constMaxEnv` (`i = true`) has `bestReturnLimAffine 1 (-1) constMaxEnv γ [] = 0`, so
  `(posteriorWeight negShiftMixture true []).toReal *`
  `bestReturnLimAffine 1 (-1) constMaxEnv γ [] = 0`;
- Yet `bestReturnLimAffine 1 (-1) (bayesianUniversalEnv negShiftMixture) γ [] ≤ -1 / 2 < 0`,
strictly violating the unshifted `L3` inequality! -/
theorem unshifted_L3_fails_for_neg_shift
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (∀ j : Bool, IsSafeEnvironment (negShiftMixture.env j)) ∧
      mixtureChronMass negShiftMixture [] ≠ 0 ∧
      bestReturnLimAffine 1 (-1) (negShiftMixture.env true) γ [] = 0 ∧
      (posteriorWeight negShiftMixture true []).toReal = 1 / 2 ∧
      bestReturnLimAffine 1 (-1) (bayesianUniversalEnv negShiftMixture) γ [] ≤ -1 / 2 ∧
      bestReturnLimAffine 1 (-1) (bayesianUniversalEnv negShiftMixture) γ [] <
        (posteriorWeight negShiftMixture true []).toReal *
          bestReturnLimAffine 1 (-1) (negShiftMixture.env true) γ [] := by
  have hsafe : ∀ j : Bool, IsSafeEnvironment (negShiftMixture.env j) := by
    intro j
    cases j with
    | false => exact constMinEnv_isSafe
    | true => exact constMaxEnv_isSafe
  have hm_empty : mixtureChronMass negShiftMixture [] = 1 := by
    unfold mixtureChronMass
    rw [tsum_fintype, Fintype.sum_bool]
    simp [negShiftMixture, ENNReal.inv_two_add_inv_two]
  have hpos : mixtureChronMass negShiftMixture [] ≠ 0 := by
    rw [hm_empty]
    exact one_ne_zero
  have hpost : (posteriorWeight negShiftMixture true []).toReal = 1 / 2 := by
    unfold posteriorWeight
    rw [hm_empty, chronMass_empty, mul_one, div_one]
    change ((1 : ℝ≥0∞) / 2).toReal = 1 / 2
    rw [ENNReal.toReal_div, ENNReal.toReal_one]
    norm_num
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ1.ne'
  have hlim_true :
      bestReturnLimAffine 1 (-1) (negShiftMixture.env true) γ [] = 0 := by
    change bestReturnLimAffine 1 (-1) constMaxEnv γ [] = 0
    have hlim := (tendsto_bestReturnAffine_of_isSafe (a := 1) (by norm_num) (-1) constMaxEnv_isSafe
      rewardsInUnitInterval_percept hγ0 hγ1 []).2
    have hbf : UAI.bestReturnForever constMaxEnv γ [] = (1 - γ)⁻¹ := by
      unfold UAI.bestReturnForever UAI.bestReturnSeq
      simp_rw [bestReturn_constMaxEnv_eq_geom_sum]
      exact tendsto_nhds_unique
        (tendsto_atTop_ciSup (by
          refine monotone_nat_of_le_succ fun n => ?_
          rw [Finset.sum_range_succ]
          linarith [pow_nonneg hγ0 n])
          ⟨(1 - γ)⁻¹, by
            rintro x ⟨n, rfl⟩
            exact (summable_geometric_of_lt_one hγ0 hγ1).sum_le_tsum _
              (fun i _ => pow_nonneg hγ0 i) |>.trans_eq (tsum_geometric_of_lt_one hγ0 hγ1)⟩)
        (hasSum_geometric_of_lt_one hγ0 hγ1).tendsto_sum_nat
    rw [hlim, hbf, one_mul]
    field_simp [h1γ]
    ring
  have hlim_xi_le :
      bestReturnLimAffine 1 (-1) (bayesianUniversalEnv negShiftMixture) γ [] ≤ -1 / 2 := by
    let ξ := bayesianUniversalEnv negShiftMixture
    have hprob_empty : ∀ (act r : Bool),
        ξ.probabilityReal [] act ((), r) = 1 / 2 := by
      intro act r
      have hm_ext : mixtureChronMass negShiftMixture
          (UAI.History.extend ([] : UAI.History Bool (Unit × Bool)) act ((), r)) =
          (1 : ℝ≥0∞) / 2 := by
        unfold mixtureChronMass
        rw [tsum_fintype, Fintype.sum_bool]
        simp only [negShiftMixture, chronMass_extend, chronMass_empty, one_mul]
        cases r with
        | false => simp [constMinEnv, constMaxEnv]
        | true => simp [constMinEnv, constMaxEnv]
      unfold UAI.Environment.probabilityReal
      change ((bayesianUniversalEnv negShiftMixture).probability [] act ((), r)).toReal = 1 / 2
      simp only [bayesianUniversalEnv_probability, hm_empty, hm_ext]
      norm_num
    have hbf_xi_le : UAI.bestReturnForever ξ γ [] ≤ 1 / 2 + γ * (1 - γ)⁻¹ := by
      rw [UAI.bestReturnForever_bellman rewardsInUnitInterval_percept hγ0 hγ1 []]
      refine Finset.sup'_le _ _ fun act _ => ?_
      unfold UAI.returnOfActionForever
      rw [sum_unit_bool, hprob_empty act false, hprob_empty act true]
      have hf_max := UAI.bestReturnForever_le_maxPossible (ν := ξ)
        rewardsInUnitInterval_percept hγ0 hγ1
        (UAI.History.extend ([] : UAI.History Bool (Unit × Bool)) act ((), false))
      have ht_max := UAI.bestReturnForever_le_maxPossible (ν := ξ)
        rewardsInUnitInterval_percept hγ0 hγ1
        (UAI.History.extend ([] : UAI.History Bool (Unit × Bool)) act ((), true))
      unfold UAI.maxPossibleReturn at hf_max ht_max
      have hf_le : γ * UAI.bestReturnForever ξ γ
          (UAI.History.extend ([] : UAI.History Bool (Unit × Bool)) act ((), false)) ≤
          γ * (1 - γ)⁻¹ :=
        mul_le_mul_of_nonneg_left hf_max hγ0
      have ht_le : γ * UAI.bestReturnForever ξ γ
          (UAI.History.extend ([] : UAI.History Bool (Unit × Bool)) act ((), true)) ≤
          γ * (1 - γ)⁻¹ :=
        mul_le_mul_of_nonneg_left ht_max hγ0
      simp only [reward_prod_eq_val, RewardAlphabet.val, Bool.false_eq_true, ↓reduceIte, zero_add]
      linarith
    have hlim_xi := ((tendsto_bestReturnAffine_bayesianUniversalEnv (a := 1) (by norm_num) (-1)
      negShiftMixture hsafe rewardsInUnitInterval_percept hγ0 hγ1 []).1 hpos).2
    rw [hlim_xi, one_mul]
    have hcalc : (1 / 2 : ℝ) + γ * (1 - γ)⁻¹ + (-1 : ℝ) / (1 - γ) = -1 / 2 := by
      field_simp [h1γ]
      ring
    linarith
  refine ⟨hsafe, hpos, hlim_true, hpost, hlim_xi_le, ?_⟩
  rw [hpost, hlim_true, mul_zero]
  linarith

end ShiftedL3

end AixiDisjunctive.SpecAudit

#print axioms AixiDisjunctive.SpecAudit.expectedReturn_affine_eq
#print axioms AixiDisjunctive.SpecAudit.survivalMass_eq_geom_sum_of_isSafe
#print axioms AixiDisjunctive.SpecAudit.survivalMass_bayesianUniversalEnv_eq_geom_sum
#print axioms AixiDisjunctive.SpecAudit.survivalMass_bayesianUniversalEnv_eq_zero
#print axioms AixiDisjunctive.SpecAudit.expectedReturnAffine_bayesianUniversalEnv_eq_zero
#print axioms AixiDisjunctive.SpecAudit.semimeasure_negative_shift_induces_suicide
#print axioms AixiDisjunctive.SpecAudit.bestReturnAffine_eq_of_isSafe
#print axioms AixiDisjunctive.SpecAudit.bestReturnAffine_bayesianUniversalEnv_eq
#print axioms AixiDisjunctive.SpecAudit.bestReturnAffine_bayesianUniversalEnv_eq_zero
#print axioms AixiDisjunctive.SpecAudit.bestReturnForeverAffine_bayesianUniversalEnv_eq_of_nonneg
#print axioms
  AixiDisjunctive.SpecAudit.returnOfActionForeverAffine_bayesianUniversalEnv_eq_of_nonneg
#print axioms AixiDisjunctive.SpecAudit.uai_ciSup_nonneg_shift_optimalPolicy_iff
#print axioms AixiDisjunctive.SpecAudit.uai_ciSup_nonneg_shift_disjunctive_ae
#print axioms AixiDisjunctive.SpecAudit.uai_ciSup_neg_shift_clamps_and_breaks_bellman
#print axioms AixiDisjunctive.SpecAudit.uai_ciSup_neg_shift_blind_to_two_step_password
#print axioms AixiDisjunctive.SpecAudit.tendsto_bestReturnAffine_of_isSafe
#print axioms AixiDisjunctive.SpecAudit.tendsto_bestReturnAffine_bayesianUniversalEnv
#print axioms AixiDisjunctive.SpecAudit.returnOfActionLimAffine_bayesianUniversalEnv_eq
#print axioms AixiDisjunctive.SpecAudit.bestReturnLimAffine_bellman
#print axioms AixiDisjunctive.SpecAudit.isOptimalActionPolicyLimAffine_iff
#print axioms AixiDisjunctive.SpecAudit.aixi_minimal_reward_disjunctive_ae_of_positive_affine
#print axioms AixiDisjunctive.SpecAudit.lim_neg_shift_distinguishes_two_step_password
#print axioms AixiDisjunctive.SpecAudit.shifted_L3_optimal_return_lower_bound
#print axioms AixiDisjunctive.SpecAudit.unshifted_L3_fails_for_neg_shift
