import AixiDisjunctive.Spec
import AixiDisjunctive.Proofs.BayesianReturnLowerBound
import AixiDisjunctive.Proofs.TrajectoryCylinder
import KolmogorovMathlib.Prefix.OptimalExistence
import KolmogorovMathlib.Prefix.Combinators
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Fintype.BigOperators

/-!
# Affine Reward Transformations: Zero-Scale Collapse & Negative-Scale Order Reversal

This standalone specification-audit and discovery module investigates affine reward transformations
`r'(e) = a * r(e) + b` on the AIXI disjunctive-action framework, resolving both degenerate (`a = 0`)
and order-reversing (`a < 0`) cases (including a constructive formal solution to **Leuenberger 2026,
Open Problem 3**):

1. **Part 1 — Zero-Scale Degenerate Affine Transformation (`a = 0, b ∈ ℝ`)**:
   - At `a = 0, b = 0` (`zeroHasReward E`, matching `affineHasReward hR 0 0`),
     `UAI.RewardsInUnitInterval E` holds, and for every environment `ν`, discount `γ`, and history
     `h`, `bestReturnForever ν γ h = 0` and `returnOfActionForever ν γ h act = 0`.
   - Hence every constant policy `fun _ => a₀` satisfies `IsOptimalActionPolicy`, and under
     `[Nontrivial A]`, **`zero_scale_allows_optimal_non_disjunctive_ae`** proves it generates a
     non-disjunctive action stream almost surely under *every* safe environment `μ`.
   - More generally, for any `b ∈ ℝ` and `0 ≤ γ < 1` on any mixture `M` of safe environments,
     finite-horizon returns `returnOfAction` and `bestReturn` converge to the action-independent
     limit `b / (1 - γ)` on reachable histories (`mixtureChronMass M h ≠ 0`) and `0` on `0`-mass
     histories (`zero_scale_arbitrary_b_limit_optimal_non_disjunctive_ae`), and for `b ≥ 0` the
     constant policy literally satisfies `IsOptimalActionPolicy`
     (`const_isOptimalActionPolicy_of_nonneg_constReward`).

2. **Part 2 — Negative-Scale / Order-Reversing Affine Transformation (`a = -1, b = 1`,
   `r'(e) = -r(e) + 1`) & Eternal Maximal Reward Non-Disjunctiveness (Leuenberger 2026,
   Open Problem 3)**:
   - Under `flippedRewardAlphabetBool` (`true ↦ 0, false ↦ 1`, verified equal to
     `(-1) * (if p.2 then 1 else 0) + 1` in `flipped_reward_eq_neg_one_mul_add_one`), the safe
     computable environment `constMinEnv` eternally emits the *maximal* reward `1` (`rMax = false`).
   - We construct a safe computable trap environment `trapOnTrueEnv` (emitting maximal reward `1`
     while only `false` actions are played, and minimal reward `0` forever once `true` is played),
     and an optimal conditional prefix decompressor `U_bias` via `Kolmogorov.taggedUnion` giving
     prior weights `≥ 1/2` to `trapOnTrueEnv` and `≥ 1/4` to `constMinEnv`.
   - Using a two-component Bayesian return lower bound (`posteriorWeight_pair_expectedReturnForever_le`)
     at `γ = 1/4`, we prove `returnOfActionForever ξ (1/4) h true ≤ 5/6 < 1 ≤ returnOfActionForever ξ (1/4) h false`
     along every `(false, ((), false))^t` history, forcing *every* optimal policy `π` of `AIξ_comp`
     to choose `false` forever in `constMinEnv` (**`negative_scale_eternal_maximal_reward_not_disjunctive_ae`**).
-/

namespace AixiDisjunctive.SpecAudit

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal BigOperators

/-! ## Shared Trajectory & Mixture Helpers -/

/-- Over a nontrivial action alphabet, no constant infinite sequence is disjunctive. -/
theorem not_isDisjunctive_const {A : Type*} [Nontrivial A] (a₀ : A) :
    ¬ IsDisjunctive (Cslib.ωSequence.const a₀) := by
  obtain ⟨b, hb⟩ := exists_ne a₀
  intro hdisj
  obtain ⟨t, ht⟩ := hdisj [b]
  simp only [List.length_singleton] at ht
  have hval : ((Cslib.ωSequence.const a₀).drop t).take 1 = [a₀] := rfl
  rw [hval] at ht
  have heq : a₀ = b := List.singleton_inj.mp ht
  exact hb heq.symm

/-- Every constant policy produces a non-disjunctive action stream almost surely under any safe
environment when `[Nontrivial A]`. -/
theorem const_policy_not_disjunctive_ae {A E : Type*}
    [Fintype A] [Nontrivial A] [DecidableEq A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [Fintype E] [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (μ : UAI.Environment A E) (hμ : IsSafeEnvironment μ) (a₀ : A) :
    ∀ᵐ ω ∂(trajectoryMeasure μ hμ (fun _ => a₀)),
      actionStream ω ∉ (disjunctiveOmegaLanguage A).toSet := by
  have hae := Proofs.ae_actionStream_eq_policy_and_chronMass_ne_zero μ hμ (fun _ => a₀)
  filter_upwards [hae] with ω hω
  have hconst : actionStream ω = Cslib.ωSequence.const a₀ :=
    DFunLike.ext (actionStream ω) (Cslib.ωSequence.const a₀) fun t => (hω t).1
  rw [mem_disjunctiveOmegaLanguage_iff, hconst]
  exact not_isDisjunctive_const a₀

/-- When every component environment in `M` is safe, next-step mixture masses sum to the current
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
real-valued conditional probabilities summing to `1`. -/
theorem bayesianUniversalEnv_sum_probabilityReal_eq_one_of_safe {A E ι : Type*} [Fintype E]
    [UAI.HasReward E] (M : UAI.WeightedMixture A E ι)
    (hsafe : ∀ i : ι, IsSafeEnvironment (M.env i))
    {h : UAI.History A E} (hpos : mixtureChronMass M h ≠ 0) (a : A) :
    ∑ e : E, (bayesianUniversalEnv M).probabilityReal h a e = 1 := by
  have hsum_enn : (∑ e : E, (bayesianUniversalEnv M).probability h a e) = 1 := by
    simp only [bayesianUniversalEnv_probability, hpos, ↓reduceIte, div_eq_mul_inv]
    rw [← Finset.sum_mul, sum_mixtureChronMass_extend_eq_of_safe M hsafe h a]
    exact ENNReal.mul_inv_cancel hpos (mixtureChronMass_ne_top M h)
  have hne_top : ∀ e ∈ (Finset.univ : Finset E),
      (bayesianUniversalEnv M).probability h a e ≠ ⊤ :=
    fun e _ => (bayesianUniversalEnv M).probability_ne_top h a e
  calc ∑ e : E, (bayesianUniversalEnv M).probabilityReal h a e
      = (∑ e : E, (bayesianUniversalEnv M).probability h a e).toReal :=
        (ENNReal.toReal_sum hne_top).symm
    _ = (1 : ℝ≥0∞).toReal := by rw [hsum_enn]
    _ = 1 := ENNReal.toReal_one

/-! ## Part 1: Zero-Scale Degenerate Affine Transformation (`a = 0, b ∈ ℝ`) -/

/-- Affine transformation `r'(e) = a * r(e) + b` of an existing `UAI.HasReward E`. -/
@[instance_reducible]
def affineHasReward {E : Type*} (hR : UAI.HasReward E) (a b : ℝ) : UAI.HasReward E where
  reward e := a * hR.reward e + b

/-- Identically zero reward function `e ↦ 0` (`a = 0, b = 0`). -/
@[instance_reducible]
def zeroHasReward (E : Type*) : UAI.HasReward E where
  reward _ := 0

/-- Constant reward function `e ↦ b` (`a = 0, b : ℝ`). -/
@[instance_reducible]
def constHasReward (E : Type*) (b : ℝ) : UAI.HasReward E where
  reward _ := b

@[simp]
theorem reward_affineHasReward {E : Type*} (hR : UAI.HasReward E) (a b : ℝ) (e : E) :
    @UAI.reward E (affineHasReward hR a b) e = a * @UAI.reward E hR e + b := rfl

@[simp]
theorem reward_zeroHasReward {E : Type*} (e : E) :
    @UAI.reward E (zeroHasReward E) e = 0 := rfl

@[simp]
theorem reward_constHasReward {E : Type*} (b : ℝ) (e : E) :
    @UAI.reward E (constHasReward E b) e = b := rfl

@[simp]
theorem affineHasReward_zero_scale {E : Type*} (hR : UAI.HasReward E) (b : ℝ) :
    affineHasReward hR 0 b = constHasReward E b := by
  cases hR
  simp [affineHasReward, constHasReward]

@[simp]
theorem constHasReward_zero (E : Type*) :
    constHasReward E 0 = zeroHasReward E := rfl

/-- Any reward instance satisfying `∀ e, reward e = 0` satisfies `UAI.RewardsInUnitInterval E`. -/
theorem rewardsInUnitInterval_of_reward_eq_zero {E : Type*} [UAI.HasReward E]
    (hz : ∀ e : E, UAI.reward e = 0) : UAI.RewardsInUnitInterval E := by
  intro e
  rw [hz e]
  exact ⟨le_rfl, zero_le_one⟩

/-- Constant zero reward satisfies `UAI.RewardsInUnitInterval E`. -/
theorem zeroHasReward_inUnitInterval (E : Type*) :
    @UAI.RewardsInUnitInterval E (zeroHasReward E) :=
  @rewardsInUnitInterval_of_reward_eq_zero E (zeroHasReward E) (fun _ => rfl)

/-- Under any `UAI.HasReward E` with identically zero rewards, finite-horizon expected return is
identically `0`. -/
theorem expectedReturn_eq_zero_of_reward_eq_zero {A E : Type*} [Fintype E] [UAI.HasReward E]
    (hz : ∀ e : E, UAI.reward e = 0) (ν : UAI.Environment A E) (γ : ℝ) (π : UAI.Policy A E) :
    ∀ (n : ℕ) (h : UAI.History A E), UAI.expectedReturn ν γ π n h = 0 := by
  intro n
  induction n with
  | zero =>
    intro h
    simp
  | succ n ih =>
    intro h
    rw [UAI.expectedReturn_succ]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [ih, hz e]
    simp

/-- Under any `UAI.HasReward E` with identically zero rewards, finite-horizon `bestReturn` is
identically `0`. -/
theorem bestReturn_eq_zero_of_reward_eq_zero {A E : Type*} [Fintype A] [Nonempty A] [Fintype E]
    [UAI.HasReward E] (hz : ∀ e : E, UAI.reward e = 0) (ν : UAI.Environment A E) (γ : ℝ) :
    ∀ (n : ℕ) (h : UAI.History A E), UAI.bestReturn ν γ n h = 0 := by
  intro n
  induction n with
  | zero =>
    intro h
    simp
  | succ n ih =>
    intro h
    rw [UAI.bestReturn_succ]
    have hact : ∀ a : A, UAI.returnOfAction ν γ n h a = 0 := by
      intro a
      unfold UAI.returnOfAction
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [ih, hz e]
      simp
    simp_rw [hact]
    exact Finset.sup'_const Finset.univ_nonempty 0

/-- Under any `UAI.HasReward E` with identically zero rewards, `bestReturnForever ν γ h = 0` for
every environment `ν`, discount `γ : ℝ`, and history `h`. -/
theorem bestReturnForever_eq_zero_of_reward_eq_zero {A E : Type*} [Fintype A] [Nonempty A]
    [Fintype E] [UAI.HasReward E] (hz : ∀ e : E, UAI.reward e = 0)
    (ν : UAI.Environment A E) (γ : ℝ) (h : UAI.History A E) :
    UAI.bestReturnForever ν γ h = 0 := by
  unfold UAI.bestReturnForever UAI.bestReturnSeq
  simp_rw [bestReturn_eq_zero_of_reward_eq_zero hz]
  exact ciSup_const

/-- Under `zeroHasReward E`, `bestReturnForever ν γ h = 0` for every environment `ν`, discount
`γ : ℝ`, and history `h`. -/
theorem bestReturnForever_eq_zero_of_zeroReward {A E : Type*} [Fintype A] [Nonempty A] [Fintype E]
    (ν : UAI.Environment A E) (γ : ℝ) (h : UAI.History A E) :
    @UAI.bestReturnForever A E _ _ _ (zeroHasReward E) ν γ h = 0 :=
  @bestReturnForever_eq_zero_of_reward_eq_zero A E _ _ _ (zeroHasReward E) (fun _ => rfl) ν γ h

/-- Under any `UAI.HasReward E` with identically zero rewards, `returnOfActionForever ν γ h act = 0`
for every environment `ν`, discount `γ : ℝ`, history `h`, and action `act`. -/
theorem returnOfActionForever_eq_zero_of_reward_eq_zero {A E : Type*}
    [Fintype A] [Nonempty A] [Fintype E] [UAI.HasReward E]
    (hz : ∀ e : E, UAI.reward e = 0)
    (ν : UAI.Environment A E) (γ : ℝ) (h : UAI.History A E) (act : A) :
    UAI.returnOfActionForever ν γ h act = 0 := by
  unfold UAI.returnOfActionForever
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [hz e, bestReturnForever_eq_zero_of_reward_eq_zero hz ν γ (h.extend act e)]
  simp

/-- Under `zeroHasReward E`, `returnOfActionForever ν γ h act = 0` for every environment `ν`,
discount `γ : ℝ`, history `h`, and action `act`. -/
theorem returnOfActionForever_eq_zero_of_zeroReward {A E : Type*}
    [Fintype A] [Nonempty A] [Fintype E]
    (ν : UAI.Environment A E) (γ : ℝ) (h : UAI.History A E) (act : A) :
    @UAI.returnOfActionForever A E _ _ _ (zeroHasReward E) ν γ h act = 0 :=
  @returnOfActionForever_eq_zero_of_reward_eq_zero A E _ _ _ (zeroHasReward E)
    (fun _ => rfl) ν γ h act

/-- Under any `UAI.HasReward E` with identically zero rewards, *every* constant policy `fun _ => a₀`
satisfies `IsOptimalActionPolicy ν γ (fun _ => a₀)` for every environment `ν` and discount `γ`. -/
theorem const_isOptimalActionPolicy_of_reward_eq_zero {A E : Type*}
    [Fintype A] [Nonempty A] [Fintype E] [UAI.HasReward E]
    (hz : ∀ e : E, UAI.reward e = 0)
    (ν : UAI.Environment A E) (γ : ℝ) (a₀ : A) :
    IsOptimalActionPolicy ν γ (fun _ => a₀) := by
  intro h
  have hbest : UAI.bestReturnForever ν γ h = 0 := by
    unfold UAI.bestReturnForever UAI.bestReturnSeq
    simp_rw [bestReturn_eq_zero_of_reward_eq_zero hz]
    exact ciSup_const
  have hbest_ext : ∀ e : E, UAI.bestReturnForever ν γ (h.extend a₀ e) = 0 := by
    intro e
    unfold UAI.bestReturnForever UAI.bestReturnSeq
    simp_rw [bestReturn_eq_zero_of_reward_eq_zero hz]
    exact ciSup_const
  rw [hbest]
  unfold UAI.returnOfActionForever
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [hz e, hbest_ext e]
  simp

/-- Under `zeroHasReward E`, *every* constant policy `fun _ => a₀` satisfies
`IsOptimalActionPolicy ν γ (fun _ => a₀)` for every environment `ν` and discount `γ`. -/
theorem const_isOptimalActionPolicy_of_zeroReward {A E : Type*}
    [Fintype A] [Nonempty A] [Fintype E]
    (ν : UAI.Environment A E) (γ : ℝ) (a₀ : A) :
    letI : UAI.HasReward E := zeroHasReward E
    IsOptimalActionPolicy ν γ (fun _ => a₀) :=
  @const_isOptimalActionPolicy_of_reward_eq_zero A E _ _ _ (zeroHasReward E) (fun _ => rfl) ν γ a₀

/-- **Part 1 Headline (`a = 0, b = 0`)**: Under the degenerate zero-scale affine transformation
`r'(e) = 0 * r(e) + 0 = 0`, `UAI.RewardsInUnitInterval` holds, and for any prefix decompressor `U`
and any discount `γ : ℝ`, there exists an `AIξ_comp`-optimal deterministic policy `π = fun _ => a₀`
which produces a non-disjunctive action sequence almost surely under *every* safe environment `μ`. -/
theorem zero_scale_allows_optimal_non_disjunctive_ae
    {A O R : Type*}
    [Fintype A] [Nontrivial A] [DecidableEq A] [Primcodable A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [Fintype O] [Primcodable O] [MeasurableSpace O] [DiscreteMeasurableSpace O]
    [Fintype R] [Primcodable R] [MeasurableSpace R] [DiscreteMeasurableSpace R]
    [RewardAlphabet R]
    (U : Kolmogorov.Map) (hU : Kolmogorov.IsPrefixDecompressor U) (γ : ℝ) :
    letI : UAI.HasReward (O × R) := affineHasReward instHasRewardProdOfRewardAlphabet 0 0
    UAI.RewardsInUnitInterval (O × R) ∧
      ∃ π : UAI.History A (O × R) → A,
        IsOptimalActionPolicy (bayesianUniversalEnv (compSafeMixture U hU)) γ π ∧
          ∀ (μ : UAI.Environment A (O × R)) (hμ_safe : IsSafeEnvironment μ),
            ∀ᵐ ω ∂(trajectoryMeasure μ hμ_safe π),
              actionStream ω ∉ (disjunctiveOmegaLanguage A).toSet := by
  let _inst : UAI.HasReward (O × R) := affineHasReward instHasRewardProdOfRewardAlphabet 0 0
  have hz : ∀ e : O × R, UAI.reward e = 0 := fun e => by
    change (0 : ℝ) * _ + 0 = 0
    ring
  have hunit : UAI.RewardsInUnitInterval (O × R) := rewardsInUnitInterval_of_reward_eq_zero hz
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  refine ⟨hunit, fun _ => a₀, ?_, fun μ hμ_safe => const_policy_not_disjunctive_ae μ hμ_safe a₀⟩
  exact const_isOptimalActionPolicy_of_reward_eq_zero hz (bayesianUniversalEnv (compSafeMixture U hU)) γ a₀

section ZeroScaleArbitraryB

private theorem bayesianUniversalEnv_probReal_eq_zero_of_extend_zero
    {A E ι : Type*} [Fintype E] [UAI.HasReward E]
    (M : UAI.WeightedMixture A E ι) (h : UAI.History A E) (a : A) (e : E)
    (h0 : mixtureChronMass M (h.extend a e) = 0) :
    (bayesianUniversalEnv M).probabilityReal h a e = 0 := by
  unfold UAI.Environment.probabilityReal
  by_cases hm : mixtureChronMass M h = 0
  · simp [bayesianUniversalEnv_probability, hm]
  · simp [bayesianUniversalEnv_probability, hm, h0]

/-- Under any constant reward `∀ e, reward e = b`, on any mixture `M` of safe environments,
finite-horizon `expectedReturn` under `bayesianUniversalEnv M` is `0` at `0`-mass histories and
`b * ∑ i ∈ range n, γ ^ i` at reachable histories, independent of the policy `π`. -/
theorem expectedReturn_constReward_bayesian_eq {A E ι : Type*} [Fintype E] [UAI.HasReward E]
    (M : UAI.WeightedMixture A E ι) (hsafe : ∀ i : ι, IsSafeEnvironment (M.env i))
    {b : ℝ} (hb_const : ∀ e : E, UAI.reward e = b) (γ : ℝ) (π : UAI.Policy A E) :
    ∀ (n : ℕ) (h : UAI.History A E),
      UAI.expectedReturn (bayesianUniversalEnv M) γ π n h =
        if mixtureChronMass M h = 0 then 0 else b * ∑ i ∈ Finset.range n, γ ^ i := by
  intro n
  induction n with
  | zero =>
    intro h
    by_cases hm : mixtureChronMass M h = 0 <;> simp [hm]
  | succ n ih =>
    intro h
    rw [UAI.expectedReturn_succ]
    by_cases hm : mixtureChronMass M h = 0
    · simp only [hm, ↓reduceIte]
      refine Finset.sum_eq_zero fun e _ => ?_
      have hp0 : (bayesianUniversalEnv M).probabilityReal h (π (n + 1) h) e = 0 := by
        simp [UAI.Environment.probabilityReal, hm]
      simp [hp0]
    · simp only [hm, ↓reduceIte]
      let S := ∑ i ∈ Finset.range n, γ ^ i
      have hterm : ∀ e ∈ (Finset.univ : Finset E),
          (bayesianUniversalEnv M).probabilityReal h (π (n + 1) h) e *
              (UAI.reward e +
                γ * UAI.expectedReturn (bayesianUniversalEnv M) γ π n
                  (h.extend (π (n + 1) h) e)) =
            (bayesianUniversalEnv M).probabilityReal h (π (n + 1) h) e * (b + γ * (b * S)) := by
        intro e _
        rw [ih (h.extend (π (n + 1) h) e), hb_const e]
        by_cases hext : mixtureChronMass M (h.extend (π (n + 1) h) e) = 0
        · have hp0 := bayesianUniversalEnv_probReal_eq_zero_of_extend_zero M h (π (n + 1) h) e hext
          simp [hp0]
        · simp [hext, S]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
        bayesianUniversalEnv_sum_probabilityReal_eq_one_of_safe M hsafe hm (π (n + 1) h),
        one_mul]
      have hgeom : γ * S + 1 = ∑ i ∈ Finset.range (n + 1), γ ^ i := geom_sum_succ.symm
      calc b + γ * (b * S) = b * (γ * S + 1) := by ring
        _ = b * ∑ i ∈ Finset.range (n + 1), γ ^ i := by rw [hgeom]

/-- Under any constant reward `∀ e, reward e = b`, on any mixture `M` of safe environments,
finite-horizon `returnOfAction` and `bestReturn` under `bayesianUniversalEnv M` are independent of
the action and equal `if mixtureChronMass M h = 0 then 0 else b * ∑ i ∈ range n, γ ^ i`. -/
theorem bestReturn_and_returnOfAction_constReward_bayesian_eq {A E ι : Type*}
    [Fintype A] [Nonempty A] [Fintype E] [UAI.HasReward E]
    (M : UAI.WeightedMixture A E ι) (hsafe : ∀ i : ι, IsSafeEnvironment (M.env i))
    {b : ℝ} (hb_const : ∀ e : E, UAI.reward e = b) (γ : ℝ) :
    ∀ (n : ℕ) (h : UAI.History A E),
      UAI.bestReturn (bayesianUniversalEnv M) γ n h =
          (if mixtureChronMass M h = 0 then 0 else b * ∑ i ∈ Finset.range n, γ ^ i) ∧
        ∀ act : A,
          UAI.returnOfAction (bayesianUniversalEnv M) γ n h act =
            if mixtureChronMass M h = 0 then 0 else b * ∑ i ∈ Finset.range (n + 1), γ ^ i := by
  intro n
  induction n with
  | zero =>
    intro h
    refine ⟨by by_cases hm : mixtureChronMass M h = 0 <;> simp [hm], fun act => ?_⟩
    unfold UAI.returnOfAction
    by_cases hm : mixtureChronMass M h = 0
    · simp only [hm, ↓reduceIte]
      refine Finset.sum_eq_zero fun e _ => ?_
      have hp0 : (bayesianUniversalEnv M).probabilityReal h act e = 0 := by
        simp [UAI.Environment.probabilityReal, hm]
      simp [hp0]
    · simp only [hm, ↓reduceIte]
      have hterm : ∀ e ∈ (Finset.univ : Finset E),
          (bayesianUniversalEnv M).probabilityReal h act e *
              (UAI.reward e + γ * UAI.bestReturn (bayesianUniversalEnv M) γ 0 (h.extend act e)) =
            (bayesianUniversalEnv M).probabilityReal h act e * b := by
        intro e _
        rw [hb_const e]
        simp
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
        bayesianUniversalEnv_sum_probabilityReal_eq_one_of_safe M hsafe hm act, one_mul]
      simp
  | succ n ih =>
    intro h
    have hbest :
        UAI.bestReturn (bayesianUniversalEnv M) γ (n + 1) h =
          if mixtureChronMass M h = 0 then 0 else b * ∑ i ∈ Finset.range (n + 1), γ ^ i := by
      rw [UAI.bestReturn_succ]
      have hact : ∀ a : A, UAI.returnOfAction (bayesianUniversalEnv M) γ n h a =
          if mixtureChronMass M h = 0 then 0 else b * ∑ i ∈ Finset.range (n + 1), γ ^ i :=
        (ih h).2
      simp_rw [hact]
      exact Finset.sup'_const Finset.univ_nonempty _
    refine ⟨hbest, fun act => ?_⟩
    unfold UAI.returnOfAction
    by_cases hm : mixtureChronMass M h = 0
    · simp only [hm, ↓reduceIte]
      refine Finset.sum_eq_zero fun e _ => ?_
      have hp0 : (bayesianUniversalEnv M).probabilityReal h act e = 0 := by
        simp [UAI.Environment.probabilityReal, hm]
      simp [hp0]
    · simp only [hm, ↓reduceIte]
      let S := ∑ i ∈ Finset.range (n + 1), γ ^ i
      have hterm : ∀ e ∈ (Finset.univ : Finset E),
          (bayesianUniversalEnv M).probabilityReal h act e *
              (UAI.reward e +
                γ * UAI.bestReturn (bayesianUniversalEnv M) γ (n + 1) (h.extend act e)) =
            (bayesianUniversalEnv M).probabilityReal h act e * (b + γ * (b * S)) := by
        intro e _
        by_cases hext : mixtureChronMass M (h.extend act e) = 0
        · have hp0 := bayesianUniversalEnv_probReal_eq_zero_of_extend_zero M h act e hext
          simp [hp0]
        · have hext_val :
              UAI.bestReturn (bayesianUniversalEnv M) γ (n + 1) (h.extend act e) = b * S := by
            rw [UAI.bestReturn_succ]
            have hact_ext : ∀ a' : A,
                UAI.returnOfAction (bayesianUniversalEnv M) γ n (h.extend act e) a' = b * S := by
              intro a'
              simpa [hext, S] using (ih (h.extend act e)).2 a'
            simp_rw [hact_ext]
            exact Finset.sup'_const Finset.univ_nonempty _
          rw [hext_val, hb_const e]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
        bayesianUniversalEnv_sum_probabilityReal_eq_one_of_safe M hsafe hm act, one_mul]
      have hgeom : γ * S + 1 = ∑ i ∈ Finset.range (n + 2), γ ^ i := geom_sum_succ.symm
      calc b + γ * (b * S) = b * (γ * S + 1) := by ring
        _ = b * ∑ i ∈ Finset.range (n + 2), γ ^ i := by rw [hgeom]

/-- For *any* `b : ℝ` (including `b < 0`) and `0 ≤ γ < 1`, under any constant reward `∀ e, reward e = b`
on any mixture `M` of safe environments, both `returnOfAction` (for every action `act`) and
`bestReturn` converge to the exact same action-independent limit
`(if mixtureChronMass M h = 0 then 0 else b / (1 - γ))`. -/
theorem tendsto_returnOfAction_and_bestReturn_constReward {A E ι : Type*}
    [Fintype A] [Nonempty A] [Fintype E] [UAI.HasReward E]
    (M : UAI.WeightedMixture A E ι) (hsafe : ∀ i : ι, IsSafeEnvironment (M.env i))
    {b : ℝ} (hb_const : ∀ e : E, UAI.reward e = b)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (h : UAI.History A E) (act : A) :
    let L : ℝ := if mixtureChronMass M h = 0 then 0 else b / (1 - γ)
    Tendsto (fun n => UAI.returnOfAction (bayesianUniversalEnv M) γ n h act) atTop (𝓝 L) ∧
      Tendsto (fun n => UAI.bestReturn (bayesianUniversalEnv M) γ n h) atTop (𝓝 L) := by
  intro L
  have hgeom : Tendsto (fun n => ∑ i ∈ Finset.range n, γ ^ i) atTop (𝓝 (1 - γ)⁻¹) :=
    (hasSum_geometric_of_lt_one hγ0 hγ1).tendsto_sum_nat
  have hlim : Tendsto (fun n => b * ∑ i ∈ Finset.range n, γ ^ i) atTop (𝓝 (b / (1 - γ))) := by
    rw [div_eq_mul_inv]
    exact hgeom.const_mul b
  have hret_fun :
      (fun n => UAI.returnOfAction (bayesianUniversalEnv M) γ n h act) =
        fun n => if mixtureChronMass M h = 0 then 0 else b * ∑ i ∈ Finset.range (n + 1), γ ^ i := by
    funext n
    exact (bestReturn_and_returnOfAction_constReward_bayesian_eq M hsafe hb_const γ n h).2 act
  have hbest_fun :
      (fun n => UAI.bestReturn (bayesianUniversalEnv M) γ n h) =
        fun n => if mixtureChronMass M h = 0 then 0 else b * ∑ i ∈ Finset.range n, γ ^ i := by
    funext n
    exact (bestReturn_and_returnOfAction_constReward_bayesian_eq M hsafe hb_const γ n h).1
  rw [hret_fun, hbest_fun]
  by_cases hm : mixtureChronMass M h = 0
  · simp [L, hm]
  · simp only [L, hm, ↓reduceIte]
    exact ⟨hlim.comp (tendsto_add_atTop_nat 1), hlim⟩

/-- When `0 ≤ b` and `0 ≤ γ < 1`, under `a = 0, b : ℝ` every constant policy literally satisfies
`IsOptimalActionPolicy (bayesianUniversalEnv (compSafeMixture U hU)) γ (fun _ => a₀)`. -/
theorem const_isOptimalActionPolicy_of_nonneg_constReward {A O R : Type*}
    [Fintype A] [Nonempty A] [DecidableEq A] [Primcodable A]
    [Fintype O] [Primcodable O] [Fintype R] [Primcodable R]
    [RewardAlphabet R]
    (U : Kolmogorov.Map) (hU : Kolmogorov.IsPrefixDecompressor U)
    {b γ : ℝ} (hb0 : 0 ≤ b) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (a₀ : A) :
    letI : UAI.HasReward (O × R) := affineHasReward instHasRewardProdOfRewardAlphabet 0 b
    IsOptimalActionPolicy
      (bayesianUniversalEnv (compSafeMixture (A := A) (E := O × R) U hU)) γ (fun _ => a₀) := by
  let _inst : UAI.HasReward (O × R) := affineHasReward instHasRewardProdOfRewardAlphabet 0 b
  have hb_const : ∀ e : O × R, UAI.reward e = b := fun e => by
    change (0 : ℝ) * _ + b = b
    ring
  let M := compSafeMixture (A := A) (E := O × R) U hU
  have hsafe : ∀ q : CompSafeEnv A (O × R), IsSafeEnvironment (M.env q) :=
    fun q => q.env_isSafe
  have hbest_val : ∀ h : UAI.History A (O × R),
      UAI.bestReturnForever (bayesianUniversalEnv M) γ h =
        if mixtureChronMass M h = 0 then 0 else b / (1 - γ) := by
    intro h
    have hfun : UAI.bestReturnSeq (bayesianUniversalEnv M) γ h =
        fun n => if mixtureChronMass M h = 0 then 0 else b * ∑ i ∈ Finset.range n, γ ^ i := by
      funext n
      exact (bestReturn_and_returnOfAction_constReward_bayesian_eq M hsafe hb_const γ n h).1
    have hmono : Monotone (UAI.bestReturnSeq (bayesianUniversalEnv M) γ h) := by
      rw [hfun]
      intro m n hmn
      by_cases hm : mixtureChronMass M h = 0
      · simp [hm]
      · simp only [hm, ↓reduceIte]
        refine mul_le_mul_of_nonneg_left ?_ hb0
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
          fun i _ _ => pow_nonneg hγ0 i
    have htend := (tendsto_returnOfAction_and_bestReturn_constReward M hsafe hb_const hγ0 hγ1 h a₀).2
    have hsup : Tendsto (UAI.bestReturnSeq (bayesianUniversalEnv M) γ h) atTop
        (𝓝 (UAI.bestReturnForever (bayesianUniversalEnv M) γ h)) := by
      refine tendsto_atTop_ciSup hmono ?_
      by_cases hm : mixtureChronMass M h = 0
      · refine ⟨0, ?_⟩
        rintro _ ⟨n, rfl⟩
        rw [hfun]
        simp [hm]
      · refine ⟨b / (1 - γ), ?_⟩
        rintro _ ⟨n, rfl⟩
        rw [hfun]
        simp only [hm, ↓reduceIte]
        rw [div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ hb0
        have hsum : Summable (fun i : ℕ => γ ^ i) := summable_geometric_of_lt_one hγ0 hγ1
        calc ∑ i ∈ Finset.range n, γ ^ i
            ≤ ∑' i : ℕ, γ ^ i := hsum.sum_le_tsum _ (fun i _ => pow_nonneg hγ0 i)
          _ = (1 - γ)⁻¹ := tsum_geometric_of_lt_one hγ0 hγ1
    exact tendsto_nhds_unique hsup htend
  intro h
  rw [hbest_val h]
  unfold UAI.returnOfActionForever
  by_cases hm : mixtureChronMass M h = 0
  · have hm' : mixtureChronMass (compSafeMixture (A := A) (E := O × R) U hU) h = 0 := hm
    simp [hm, hm', UAI.Environment.probabilityReal]
  · simp only [hm, ↓reduceIte]
    have hterm : ∀ e ∈ (Finset.univ : Finset (O × R)),
        (bayesianUniversalEnv M).probabilityReal h a₀ e *
            (UAI.reward e +
              γ * UAI.bestReturnForever (bayesianUniversalEnv M) γ (h.extend a₀ e)) =
          (bayesianUniversalEnv M).probabilityReal h a₀ e * (b + γ * (b / (1 - γ))) := by
      intro e _
      by_cases hext : mixtureChronMass M (h.extend a₀ e) = 0
      · have hp0 := bayesianUniversalEnv_probReal_eq_zero_of_extend_zero M h a₀ e hext
        simp [hp0]
      · rw [hbest_val (h.extend a₀ e), hb_const e]
        simp [hext]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
      bayesianUniversalEnv_sum_probabilityReal_eq_one_of_safe M hsafe hm a₀, one_mul]
    have hne : (1 - γ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hγ1)
    field_simp [hne]
    ring

/-- **General Zero-Scale Limit Optimality (`a = 0, b : ℝ`)**: For *every* `b : ℝ` (including `b < 0`)
and `0 ≤ γ < 1`, under `r'(e) = 0 * r(e) + b = b`, every action achieves the exact same
limit-defined return (`b / (1 - γ)` at reachable histories and `0` at `0`-mass histories), so a
constant policy `π = fun _ => a₀` is limit-optimal and generates a non-disjunctive action sequence
almost surely under every safe environment `μ`. -/
theorem zero_scale_arbitrary_b_limit_optimal_non_disjunctive_ae
    {A O R : Type*}
    [Fintype A] [Nontrivial A] [DecidableEq A] [Primcodable A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [Fintype O] [Primcodable O] [MeasurableSpace O] [DiscreteMeasurableSpace O]
    [Fintype R] [Primcodable R] [MeasurableSpace R] [DiscreteMeasurableSpace R]
    [RewardAlphabet R]
    (U : Kolmogorov.Map) (hU : Kolmogorov.IsPrefixDecompressor U)
    (b : ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    letI : UAI.HasReward (O × R) := affineHasReward instHasRewardProdOfRewardAlphabet 0 b
    let M := compSafeMixture (A := A) (E := O × R) U hU
    ∃ π : UAI.History A (O × R) → A,
      (∀ (h : UAI.History A (O × R)) (act : A),
        let L : ℝ := if mixtureChronMass M h = 0 then 0 else b / (1 - γ)
        Tendsto (fun n => UAI.returnOfAction (bayesianUniversalEnv M) γ n h act) atTop (𝓝 L) ∧
          Tendsto (fun n => UAI.bestReturn (bayesianUniversalEnv M) γ n h) atTop (𝓝 L)) ∧
      (∀ (μ : UAI.Environment A (O × R)) (hμ_safe : IsSafeEnvironment μ),
        ∀ᵐ ω ∂(trajectoryMeasure μ hμ_safe π),
          actionStream ω ∉ (disjunctiveOmegaLanguage A).toSet) := by
  let _inst : UAI.HasReward (O × R) := affineHasReward instHasRewardProdOfRewardAlphabet 0 b
  have hb_const : ∀ e : O × R, UAI.reward e = b := fun e => by
    change (0 : ℝ) * _ + b = b
    ring
  let M := compSafeMixture (A := A) (E := O × R) U hU
  have hsafe : ∀ q : CompSafeEnv A (O × R), IsSafeEnvironment (M.env q) :=
    fun q => q.env_isSafe
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  refine ⟨fun _ => a₀, fun h act => ?_,
    fun μ hμ_safe => const_policy_not_disjunctive_ae μ hμ_safe a₀⟩
  exact tendsto_returnOfAction_and_bestReturn_constReward M hsafe hb_const hγ0 hγ1 h act

end ZeroScaleArbitraryB

/-! ## Part 2: Negative-Scale Order Reversal (`a = -1, b = 1`) & Open Problem 3 -/

section NegativeScaleReversal

/-- Order-reversing `RewardAlphabet Bool` obtained from standard binary `false ↦ 0, true ↦ 1`
via the negative-scale affine map `r'(b) = -r(b) + 1`: `false ↦ 1` (`rMax`) and
`true ↦ 0` (`rMin`). -/
@[instance_reducible]
def flippedRewardAlphabetBool : RewardAlphabet Bool where
  val b := if b then 0 else 1
  rMin := true
  rMax := false
  val_rMin := by simp
  val_rMax := by simp
  val_bounds b := by cases b <;> simp

@[simp]
theorem val_flippedRewardAlphabetBool (b : Bool) :
    @RewardAlphabet.val Bool flippedRewardAlphabetBool b = if b then 0 else 1 := rfl

@[simp]
theorem rMin_flippedRewardAlphabetBool :
    @RewardAlphabet.rMin Bool flippedRewardAlphabetBool = true := rfl

@[simp]
theorem rMax_flippedRewardAlphabetBool :
    @RewardAlphabet.rMax Bool flippedRewardAlphabetBool = false := rfl

@[simp]
theorem reward_flippedRewardAlphabetBool (p : Unit × Bool) :
    @UAI.reward (Unit × Bool) (@instHasRewardProdOfRewardAlphabet Unit Bool flippedRewardAlphabetBool) p =
      if p.2 then 0 else 1 := rfl

/-- Explicit verification that `flippedRewardAlphabetBool` induces `r'(o, b) = (-1) * (if b then 1 else 0) + 1`. -/
theorem flipped_reward_eq_neg_one_mul_add_one (p : Unit × Bool) :
    @UAI.reward (Unit × Bool)
      (@instHasRewardProdOfRewardAlphabet Unit Bool flippedRewardAlphabetBool) p =
      (-1 : ℝ) * (if p.2 then 1 else 0) + 1 := by
  rcases p with ⟨⟨⟩, b⟩
  cases b <;> simp

/-- Deterministic safe environment always emitting `((), false)`. Under the flipped reward
`flippedRewardAlphabetBool`, `false = RewardAlphabet.rMax` has maximal reward `1` at every history
and every action. -/
noncomputable def constMinEnv : UAI.Environment Bool (Unit × Bool) where
  probability _ _ p := if p = ((), false) then 1 else 0
  totalProbabilityAtMostOne _ _ := by simp [Finset.sum_ite_eq']

theorem constMinEnv_isSafe : IsSafeEnvironment constMinEnv := by
  intro h a
  simp [constMinEnv, Finset.sum_ite_eq']

theorem constMinEnv_always_flipped_rMax (h : UAI.History Bool (Unit × Bool)) (a : Bool) :
    letI : RewardAlphabet Bool := flippedRewardAlphabetBool
    constMinEnv.probability h a ((), RewardAlphabet.rMax) = 1 := by
  let _inst : RewardAlphabet Bool := flippedRewardAlphabetBool
  change constMinEnv.probability h a ((), false) = 1
  simp [constMinEnv]

/-- Boolean check whether every percept recorded in `h` had `false` reward symbol. -/
def allFalseHistory (h : UAI.History Bool (Unit × Bool)) : Bool :=
  h.foldr (fun p acc => (!p.2.2) && acc) true

private theorem allFalseHistory_append_singleton (h : UAI.History Bool (Unit × Bool))
    (a : Bool) (e : Unit × Bool) :
    allFalseHistory (h ++ [(a, e)]) = (allFalseHistory h && (!e.2)) := by
  induction h with
  | nil => simp [allFalseHistory]
  | cons hd tl ih =>
    simp only [List.cons_append, allFalseHistory, List.foldr_cons] at ih ⊢
    rw [ih, Bool.and_assoc]

private theorem chronMass_constMinEnv_eq (h : UAI.History Bool (Unit × Bool)) :
    chronMass constMinEnv h = if allFalseHistory h then 1 else 0 := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h ae ih =>
    rcases ae with ⟨a, ⟨⟨⟩, r⟩⟩
    have hext : h ++ [(a, ((), r))] = UAI.History.extend h a ((), r) := rfl
    rw [allFalseHistory_append_singleton, hext, chronMass_extend, ih]
    cases h_all : allFalseHistory h <;> cases r <;> simp [constMinEnv]

/-- Boolean check whether no `true` action has occurred in `h`. -/
def noTrueAction (h : UAI.History Bool (Unit × Bool)) : Bool :=
  h.foldr (fun p acc => (!p.1) && acc) true

private theorem noTrueAction_append_singleton (h : UAI.History Bool (Unit × Bool))
    (a : Bool) (e : Unit × Bool) :
    noTrueAction (h ++ [(a, e)]) = (noTrueAction h && (!a)) := by
  induction h with
  | nil => simp [noTrueAction]
  | cons hd tl ih =>
    simp only [List.cons_append, noTrueAction, List.foldr_cons] at ih ⊢
    rw [ih, Bool.and_assoc]

/-- Safe computable **trap-on-`true` environment**: as long as `noTrueAction h && (!a)` is `true`,
it emits `((), false)` (flipped reward `1`) with probability `1`; once action `true` is ever taken,
it emits `((), true)` (flipped reward `0`) forever with probability `1`. -/
noncomputable def trapOnTrueEnv : UAI.Environment Bool (Unit × Bool) where
  probability h a p :=
    if noTrueAction h && (!a) then
      if p = ((), false) then 1 else 0
    else
      if p = ((), true) then 1 else 0
  totalProbabilityAtMostOne h a := by
    by_cases hc : noTrueAction h && (!a) = true <;> simp [Finset.sum_ite_eq']

theorem trapOnTrueEnv_isSafe : IsSafeEnvironment trapOnTrueEnv := by
  intro h a
  by_cases hc : noTrueAction h && (!a) = true <;> simp [trapOnTrueEnv, Finset.sum_ite_eq']

/-- Primitive-recursive equality test as a `Bool`. -/
private theorem primrec_decide_eq {α : Type*} [Primcodable α] [DecidableEq α] :
    Primrec (fun p : α × α => decide (p.1 = p.2)) := by
  obtain ⟨_, h⟩ := (Primrec.eq : PrimrecRel (@Eq α))
  exact h.of_eq (fun p => by congr 1)

/-- Left-to-right state `(validSoFar, noTrueSoFar)` tracking chronological consistency with
`trapOnTrueEnv`. -/
def trapState (h : UAI.History Bool (Unit × Bool)) : Bool × Bool :=
  h.foldl (fun st p => (st.1 && decide (p.2.2 = !(st.2 && !p.1)), st.2 && !p.1)) (true, true)

/-- Boolean check whether `chronMass trapOnTrueEnv h = 1`. -/
def validTrapHistory (h : UAI.History Bool (Unit × Bool)) : Bool :=
  (trapState h).1

private theorem trapState_append_singleton (h : UAI.History Bool (Unit × Bool))
    (a r : Bool) :
    trapState (h ++ [(a, ((), r))]) =
      ((trapState h).1 && decide (r = !((trapState h).2 && !a)), (trapState h).2 && !a) := by
  simp [trapState, List.foldl_append]

private theorem trapState_snd_eq_noTrueAction (h : UAI.History Bool (Unit × Bool)) :
    (trapState h).2 = noTrueAction h := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h ae ih =>
    rcases ae with ⟨a, ⟨⟨⟩, r⟩⟩
    rw [trapState_append_singleton, noTrueAction_append_singleton, ih]

private theorem chronMass_trapOnTrueEnv_eq (h : UAI.History Bool (Unit × Bool)) :
    chronMass trapOnTrueEnv h = if validTrapHistory h then 1 else 0 := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h ae ih =>
    rcases ae with ⟨a, ⟨⟨⟩, r⟩⟩
    have hext : h ++ [(a, ((), r))] = UAI.History.extend h a ((), r) := rfl
    rw [hext, chronMass_extend, ih]
    simp only [validTrapHistory, UAI.History.extend, trapState_append_singleton,
      trapState_snd_eq_noTrueAction]
    by_cases hv : (trapState h).1 = true <;> by_cases hnt : noTrueAction h = true <;>
      cases a <;> cases r <;> simp [trapOnTrueEnv, hv, hnt]

/-- Primitive-recursive `2^s` helper `pow2Rec s = 2 ^ s`. -/
private def pow2Rec (s : ℕ) : ℕ :=
  Nat.rec 1 (fun _ ih => ih + ih) s

private theorem pow2Rec_eq_pow (s : ℕ) : pow2Rec s = 2 ^ s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    change pow2Rec s + pow2Rec s = 2 ^ (s + 1)
    rw [ih, Nat.pow_succ]
    omega

private theorem pow2Rec_primrec : Primrec pow2Rec := by
  unfold pow2Rec
  exact Primrec.nat_rec' Primrec.id (Primrec.const 1)
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

/-- Shared computability helper: any environment whose chronological mass equals
`if P h then 1 else 0` for a primitive-recursive `P` is `IsComputableEnvironment`. -/
private theorem isComputable_of_primrec_chronMass_bool
    {ν : UAI.Environment Bool (Unit × Bool)}
    (P : UAI.History Bool (Unit × Bool) → Bool)
    (hP : Primrec P)
    (hcm : ∀ h, chronMass ν h = if P h then 1 else 0) :
    IsComputableEnvironment ν := by
  let approx : UAI.History Bool (Unit × Bool) → ℕ → ℕ :=
    fun h s => if P h then pow2Rec s else 0
  have happ_comp : Computable₂ approx :=
    ((Primrec.cond (hP.comp Primrec.fst) (pow2Rec_primrec.comp Primrec.snd)
      (Primrec.const 0)).of_eq (fun _ => cond_eq_ite _ _ _)).to_comp
  let DecType := UAI.History Bool (Unit × Bool) × ℕ
  have hcomp_nat : Computable (fun n : ℕ =>
      approx ((Encodable.decode n : Option DecType).getD ([], 0)).1
        ((Encodable.decode n : Option DecType).getD ([], 0)).2) := by
    have hd : Computable (fun n : ℕ =>
        (Encodable.decode n : Option DecType).getD ([], 0)) :=
      Computable.option_getD Computable.decode (Computable.const ([], 0))
    exact happ_comp.comp (Computable.fst.comp hd) (Computable.snd.comp hd)
  rcases Nat.Partrec.Code.exists_code.mp hcomp_nat.partrec with ⟨e, he⟩
  refine ⟨Encodable.encode e, fun h s => ?_⟩
  have hdyad : Kolmogorov.dyadicValue (approx h s) s = chronMass ν h := by
    rw [hcm]
    dsimp only [approx]
    cases P h with
    | false =>
      unfold Kolmogorov.dyadicValue
      simp
    | true =>
      simp only [↓reduceIte, pow2Rec_eq_pow]
      unfold Kolmogorov.dyadicValue
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact ENNReal.mul_inv_cancel (pow_ne_zero s (by norm_num)) (ENNReal.pow_ne_top (by norm_num))
  refine ⟨approx h s, ?_, ?_, ?_⟩
  · rw [Denumerable.ofNat_encode e]
    have he2 := congr_fun he (Encodable.encode (h, s))
    have hd2 : (Encodable.decode (Encodable.encode (h, s)) : Option DecType).getD ([], 0) =
        (h, s) := by
      rw [Encodable.encodek]
      rfl
    have heval : e.eval (Encodable.encode (h, s)) = Part.some (approx h s) := by
      rw [he2]
      simp
      exact congr_arg₂ approx (congr_arg Prod.fst hd2) (congr_arg Prod.snd hd2)
    rw [heval]
    exact Part.mem_some _
  · rw [hdyad]
    exact le_self_add
  · rw [hdyad]
    exact le_self_add

private theorem allFalseHistory_primrec : Primrec allFalseHistory := by
  unfold allFalseHistory
  have hh : Primrec₂ (fun (_ : UAI.History Bool (Unit × Bool))
      (pa : (Bool × (Unit × Bool)) × Bool) => (!pa.1.2.2) && pa.2) :=
    Primrec.and.comp
      (Primrec.not.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.id (Primrec.const true) hh

private theorem validTrapHistory_primrec : Primrec validTrapHistory := by
  unfold validTrapHistory trapState
  have hst1 : Primrec (fun x : UAI.History Bool (Unit × Bool) × (Bool × Bool) × (Bool × Unit × Bool) =>
      x.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hst2 : Primrec (fun x : UAI.History Bool (Unit × Bool) × (Bool × Bool) × (Bool × Unit × Bool) =>
      x.2.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hp1 : Primrec (fun x : UAI.History Bool (Unit × Bool) × (Bool × Bool) × (Bool × Unit × Bool) =>
      x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hp2 : Primrec (fun x : UAI.History Bool (Unit × Bool) × (Bool × Bool) × (Bool × Unit × Bool) =>
      x.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hnt : Primrec (fun x : UAI.History Bool (Unit × Bool) × (Bool × Bool) × (Bool × Unit × Bool) =>
      x.2.1.2 && !x.2.2.1) := Primrec.and.comp hst2 (Primrec.not.comp hp1)
  have heq : Primrec (fun x : UAI.History Bool (Unit × Bool) × (Bool × Bool) × (Bool × Unit × Bool) =>
      decide (x.2.2.2.2 = !(x.2.1.2 && !x.2.2.1))) :=
    primrec_decide_eq.comp (hp2.pair (Primrec.not.comp hnt))
  have hstep : Primrec₂ (fun (_ : UAI.History Bool (Unit × Bool))
      (sp : (Bool × Bool) × (Bool × Unit × Bool)) =>
      (sp.1.1 && decide (sp.2.2.2 = !(sp.1.2 && !sp.2.1)), sp.1.2 && !sp.2.1)) :=
    (Primrec.and.comp hst1 heq).pair hnt
  exact Primrec.fst.comp (Primrec.list_foldl Primrec.id (Primrec.const (true, true)) hstep)

theorem constMinEnv_isComputable : IsComputableEnvironment constMinEnv :=
  isComputable_of_primrec_chronMass_bool allFalseHistory allFalseHistory_primrec
    chronMass_constMinEnv_eq

theorem trapOnTrueEnv_isComputable : IsComputableEnvironment trapOnTrueEnv :=
  isComputable_of_primrec_chronMass_bool validTrapHistory validTrapHistory_primrec
    chronMass_trapOnTrueEnv_eq

/-! ### Biased Optimal Prefix Decompressor `U_bias` -/

/-- Singleton prefix machine emitting `out` solely on the empty program `[]`. -/
def singleEmptyProgram (out : Kolmogorov.BitString) : Kolmogorov.Map := fun pr =>
  if pr.1.isEmpty then Part.some out else Part.none

private theorem singleEmptyProgram_isPrefixMachine (out : Kolmogorov.BitString) :
    Kolmogorov.IsPrefixMachine (singleEmptyProgram out) := by
  intro y p hp q hq _hpre
  cases p with
  | nil =>
    cases q with
    | nil => rfl
    | cons _ _ => exact False.elim hq
  | cons _ _ => exact False.elim hp

private theorem singleEmptyProgram_partrec (out : Kolmogorov.BitString) :
    Partrec (fun pr : Kolmogorov.BitString × Kolmogorov.BitString =>
      singleEmptyProgram out pr) := by
  have hcond : Computable (fun pr : Kolmogorov.BitString × Kolmogorov.BitString =>
      pr.1.isEmpty) :=
    ((Primrec.to_comp primrec_decide_eq).comp
      (Computable.fst.pair (Computable.const []))).of_eq
      (fun pr => by cases pr.1 <;> rfl)
  exact (Partrec.cond hcond (Computable.const out).partrec Partrec.none).of_eq (fun pr => by
    simp only [singleEmptyProgram]
    cases pr.1.isEmpty <;> rfl)

private theorem enumeratedPrefixMachine_isPrefixMachine (i : ℕ) :
    Kolmogorov.IsPrefixMachine (Kolmogorov.enumeratedPrefixMachine i) := by
  unfold Kolmogorov.enumeratedPrefixMachine
  cases (Encodable.decode i : Option Nat.Partrec.Code) with
  | none =>
    intro _ _ hp
    exact False.elim hp
  | some c =>
    exact Kolmogorov.prefixFiltered_isPrefixMachine c

private theorem universalPrefixMachine_isPrefixMachine :
    Kolmogorov.IsPrefixMachine Kolmogorov.universalPrefixMachine :=
  Kolmogorov.taggedUnion_isPrefixMachine enumeratedPrefixMachine_isPrefixMachine

private theorem universalPrefixMachine_isOptimalPrefixConditional :
    Kolmogorov.IsOptimalPrefixConditional Kolmogorov.universalPrefixMachine := by
  refine ⟨⟨Kolmogorov.universalPrefixMachine_isDecompressor,
    universalPrefixMachine_isPrefixMachine⟩, fun M hM => ?_⟩
  obtain ⟨c, hc⟩ := Kolmogorov.exists_code_of_isDecompressor M hM.isDecompressor
  let i := Encodable.encode c
  have heq : Kolmogorov.enumeratedPrefixMachine i = M := by
    unfold Kolmogorov.enumeratedPrefixMachine
    rw [Encodable.encodek]
    exact Kolmogorov.prefixFiltered_eq_of_isPrefixDecompressor c hM hc
  refine ⟨i + 1, fun x y => ?_⟩
  have hle := Kolmogorov.taggedUnion_KP_le Kolmogorov.enumeratedPrefixMachine i x y
  rwa [heq] at hle

/-- Computable index witness `c_trap` for `trapOnTrueEnv`. -/
noncomputable def c_trap : ℕ := Classical.choose trapOnTrueEnv_isComputable

private theorem c_trap_spec : IsComputableEnvironmentIndex trapOnTrueEnv c_trap :=
  Classical.choose_spec trapOnTrueEnv_isComputable

/-- Computable index witness `c_const` for `constMinEnv`. -/
noncomputable def c_const : ℕ := Classical.choose constMinEnv_isComputable

private theorem c_const_spec : IsComputableEnvironmentIndex constMinEnv c_const :=
  Classical.choose_spec constMinEnv_isComputable

/-- Parameterized family placing `c₀` at tag `0`, `c₁` at tag `1`, and fallback `U₀` at tag `2`. -/
def biasFamilyGen (U₀ : Kolmogorov.Map) (c₀ c₁ : ℕ) : ℕ → Kolmogorov.Map
  | 0 => singleEmptyProgram (Kolmogorov.natToBitString c₀)
  | 1 => singleEmptyProgram (Kolmogorov.natToBitString c₁)
  | 2 => U₀
  | _ + 3 => fun _ => Part.none

/-- Family of prefix machines placing `c_trap` at tag `0` (`1` bit), `c_const` at tag `1`
(`2` bits), and `Kolmogorov.universalPrefixMachine` at tag `2` (`3` bits). -/
def biasFamily (c₀ c₁ : ℕ) : ℕ → Kolmogorov.Map :=
  biasFamilyGen Kolmogorov.universalPrefixMachine c₀ c₁

/-- Biased optimal conditional prefix decompressor `U_bias`. -/
noncomputable def U_bias : Kolmogorov.Map :=
  Kolmogorov.taggedUnion (biasFamily c_trap c_const)

private theorem biasFamilyGen_isPrefixMachine (U₀ : Kolmogorov.Map)
    (hU₀ : Kolmogorov.IsPrefixMachine U₀) (c₀ c₁ i : ℕ) :
    Kolmogorov.IsPrefixMachine (biasFamilyGen U₀ c₀ c₁ i) := by
  match i with
  | 0 => exact singleEmptyProgram_isPrefixMachine _
  | 1 => exact singleEmptyProgram_isPrefixMachine _
  | 2 => exact hU₀
  | _ + 3 =>
    intro _ _ hp
    exact False.elim hp

private theorem partrec_branch_eq_nat {α σ : Type*} [Primcodable α] [Primcodable σ]
    (idx : α → ℕ) (hidx : Computable idx) (k : ℕ)
    {f g : α →. σ} (hf : Partrec f) (hg : Partrec g) :
    Partrec (fun a => if idx a = k then f a else g a) := by
  have hc : Computable (fun a => decide (idx a = k)) :=
    (Primrec.to_comp primrec_decide_eq).comp (hidx.pair (Computable.const k))
  exact (Partrec.cond hc hf hg).of_eq (fun a => by simp [cond_eq_ite])

private theorem biasFamilyGen_uniform_partrec (U₀ : Kolmogorov.Map)
    (hU₀ : Kolmogorov.isDecompressor U₀) (c₀ c₁ : ℕ) :
    Partrec (fun t : ℕ × Kolmogorov.BitString × Kolmogorov.BitString =>
      biasFamilyGen U₀ c₀ c₁ t.1 t.2) := by
  have hp0 : Partrec (fun t : ℕ × Kolmogorov.BitString × Kolmogorov.BitString =>
      singleEmptyProgram (Kolmogorov.natToBitString c₀) t.2) :=
    (singleEmptyProgram_partrec (Kolmogorov.natToBitString c₀)).comp Computable.snd
  have hp1 : Partrec (fun t : ℕ × Kolmogorov.BitString × Kolmogorov.BitString =>
      singleEmptyProgram (Kolmogorov.natToBitString c₁) t.2) :=
    (singleEmptyProgram_partrec (Kolmogorov.natToBitString c₁)).comp Computable.snd
  have hp2 : Partrec (fun t : ℕ × Kolmogorov.BitString × Kolmogorov.BitString => U₀ t.2) :=
    hU₀.comp Computable.snd
  have h2 := partrec_branch_eq_nat Prod.fst Computable.fst 2 hp2 Partrec.none
  have h1 := partrec_branch_eq_nat Prod.fst Computable.fst 1 hp1 h2
  have h0 := partrec_branch_eq_nat Prod.fst Computable.fst 0 hp0 h1
  refine h0.of_eq fun t => ?_
  rcases t with ⟨i, pr⟩
  rcases i with _ | _ | _ | i <;> rfl

/-- `U_bias` is an optimal conditional prefix decompressor (`IsOptimalPrefixConditional U_bias`). -/
theorem U_bias_isOptimalPrefixConditional :
    Kolmogorov.IsOptimalPrefixConditional U_bias := by
  have hdecomp : Kolmogorov.isDecompressor U_bias :=
    Kolmogorov.taggedUnion_isDecompressor_of_uniform
      (biasFamilyGen_uniform_partrec Kolmogorov.universalPrefixMachine
        Kolmogorov.universalPrefixMachine_isDecompressor c_trap c_const)
  have hpref : Kolmogorov.IsPrefixMachine U_bias :=
    Kolmogorov.taggedUnion_isPrefixMachine
      (biasFamilyGen_isPrefixMachine Kolmogorov.universalPrefixMachine
        universalPrefixMachine_isPrefixMachine c_trap c_const)
  refine ⟨⟨hdecomp, hpref⟩, fun M hM => ?_⟩
  obtain ⟨c, hc⟩ := universalPrefixMachine_isOptimalPrefixConditional.invariance hM
  refine ⟨c + 3, fun x y => ?_⟩
  have h2 := Kolmogorov.taggedUnion_KP_le (biasFamily c_trap c_const) 2 x y
  calc Kolmogorov.KP U_bias x y
      ≤ Kolmogorov.KP Kolmogorov.universalPrefixMachine x y + ((2 + 1 : ℕ) : ENat) := h2
    _ ≤ (Kolmogorov.KP M x y + (c : ENat)) + (3 : ENat) := add_le_add (hc x y) le_rfl
    _ = Kolmogorov.KP M x y + ((c + 3 : ℕ) : ENat) := by
        rw [Nat.cast_add, add_assoc]
        rfl

/-! ### Two-Component Bayesian Lower Bound (`L2b` Pair) -/

/-- Two-component single-step Bayesian probability domination: for distinct indices `i₁ ≠ i₂`,
`w(i₁ | h) · ν_{i₁}(e | h, a) + w(i₂ | h) · ν_{i₂}(e | h, a) ≤ ξ(e | h, a)`. -/
theorem posteriorWeight_pair_mul_probabilityReal_le {A E ι : Type*} [Fintype E] [UAI.HasReward E]
    (M : UAI.WeightedMixture A E ι) {i₁ i₂ : ι} (hne : i₁ ≠ i₂)
    {h : UAI.History A E} (hpos : mixtureChronMass M h ≠ 0) (a : A) (e : E) :
    (posteriorWeight M i₁ h).toReal * (M.env i₁).probabilityReal h a e +
      (posteriorWeight M i₂ h).toReal * (M.env i₂).probabilityReal h a e ≤
      (bayesianUniversalEnv M).probabilityReal h a e := by
  classical
  have hsum_pw_le : ∀ h' : UAI.History A E,
      posteriorWeight M i₁ h' + posteriorWeight M i₂ h' ≤ 1 := by
    intro h'
    by_cases hm' : mixtureChronMass M h' = 0
    · have h1 : M.weight i₁ * chronMass (M.env i₁) h' ≤ mixtureChronMass M h' :=
        ENNReal.le_tsum (f := fun j => M.weight j * chronMass (M.env j) h') i₁
      have h2 : M.weight i₂ * chronMass (M.env i₂) h' ≤ mixtureChronMass M h' :=
        ENNReal.le_tsum (f := fun j => M.weight j * chronMass (M.env j) h') i₂
      rw [hm', nonpos_iff_eq_zero] at h1 h2
      simp [posteriorWeight, h1, h2]
    · calc posteriorWeight M i₁ h' + posteriorWeight M i₂ h'
          = ∑ j ∈ ({i₁, i₂} : Finset ι), posteriorWeight M j h' := by
            rw [Finset.sum_pair hne]
        _ ≤ ∑' j, posteriorWeight M j h' := ENNReal.sum_le_tsum _
        _ = 1 := tsum_posteriorWeight_eq_one M hm'
  have hle_enn :
      posteriorWeight M i₁ h * (M.env i₁).probability h a e +
        posteriorWeight M i₂ h * (M.env i₂).probability h a e ≤
        (bayesianUniversalEnv M).probability h a e := by
    rw [← Proofs.posteriorWeight_mul_bayesianProbability M i₁ hpos a e,
      ← Proofs.posteriorWeight_mul_bayesianProbability M i₂ hpos a e, ← add_mul]
    calc (posteriorWeight M i₁ (h.extend a e) + posteriorWeight M i₂ (h.extend a e)) *
            (bayesianUniversalEnv M).probability h a e
        ≤ 1 * (bayesianUniversalEnv M).probability h a e := by
          gcongr
          exact hsum_pw_le (h.extend a e)
      _ = (bayesianUniversalEnv M).probability h a e := one_mul _
  have hrhs_top : (bayesianUniversalEnv M).probability h a e ≠ ⊤ :=
    (bayesianUniversalEnv M).probability_ne_top h a e
  have hlhs_top :
      posteriorWeight M i₁ h * (M.env i₁).probability h a e +
        posteriorWeight M i₂ h * (M.env i₂).probability h a e ≠ ⊤ :=
    ne_top_of_le_ne_top hrhs_top hle_enn
  have h1_top : posteriorWeight M i₁ h * (M.env i₁).probability h a e ≠ ⊤ :=
    ne_top_of_le_ne_top hlhs_top le_self_add
  have h2_top : posteriorWeight M i₂ h * (M.env i₂).probability h a e ≠ ⊤ :=
    ne_top_of_le_ne_top hlhs_top le_add_self
  unfold UAI.Environment.probabilityReal
  rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul, ← ENNReal.toReal_add h1_top h2_top]
  exact (ENNReal.toReal_le_toReal hlhs_top hrhs_top).mpr hle_enn

/-- Two-component finite-horizon Bayesian expected return lower bound (`i₁ ≠ i₂`). -/
theorem posteriorWeight_pair_expectedReturn_le {A E ι : Type*} [Fintype E] [UAI.HasReward E]
    (M : UAI.WeightedMixture A E ι) {i₁ i₂ : ι} (hne : i₁ ≠ i₂) {γ : ℝ}
    (hb : UAI.RewardsInUnitInterval E) (hγ : 0 ≤ γ) (f : UAI.History A E → A) :
    ∀ (n : ℕ) (h : UAI.History A E),
      (posteriorWeight M i₁ h).toReal *
          UAI.expectedReturn (M.env i₁) γ (UAI.Policy.ofStationary f) n h +
        (posteriorWeight M i₂ h).toReal *
          UAI.expectedReturn (M.env i₂) γ (UAI.Policy.ofStationary f) n h ≤
        UAI.expectedReturn (bayesianUniversalEnv M) γ (UAI.Policy.ofStationary f) n h := by
  intro n
  induction n with
  | zero =>
    intro h
    simp
  | succ n ih =>
    intro h
    by_cases hpos : mixtureChronMass M h = 0
    · have h1 : M.weight i₁ * chronMass (M.env i₁) h ≤ mixtureChronMass M h :=
        ENNReal.le_tsum (f := fun j => M.weight j * chronMass (M.env j) h) i₁
      have h2 : M.weight i₂ * chronMass (M.env i₂) h ≤ mixtureChronMass M h :=
        ENNReal.le_tsum (f := fun j => M.weight j * chronMass (M.env j) h) i₂
      rw [hpos, nonpos_iff_eq_zero] at h1 h2
      have hpw1 : posteriorWeight M i₁ h = 0 := by simp [posteriorWeight, h1]
      have hpw2 : posteriorWeight M i₂ h = 0 := by simp [posteriorWeight, h2]
      rw [hpw1, hpw2, ENNReal.toReal_zero, zero_mul, zero_mul, add_zero]
      exact UAI.expectedReturn_nonneg hb hγ (n + 1) h
    · rw [UAI.expectedReturn_succ, UAI.expectedReturn_succ, UAI.expectedReturn_succ,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      simp only [UAI.Policy.ofStationary_apply]
      refine Finset.sum_le_sum fun e _ => ?_
      have hprob_le := posteriorWeight_pair_mul_probabilityReal_le M hne hpos (f h) e
      have hrew_le :
          ((posteriorWeight M i₁ h).toReal * (M.env i₁).probabilityReal h (f h) e +
            (posteriorWeight M i₂ h).toReal * (M.env i₂).probabilityReal h (f h) e) *
            UAI.reward e ≤
            (bayesianUniversalEnv M).probabilityReal h (f h) e * UAI.reward e :=
        mul_le_mul_of_nonneg_right hprob_le (hb.nonneg e)
      have hb1 :
          (posteriorWeight M i₁ (h.extend (f h) e)).toReal *
              (bayesianUniversalEnv M).probabilityReal h (f h) e =
            (posteriorWeight M i₁ h).toReal * (M.env i₁).probabilityReal h (f h) e := by
        unfold UAI.Environment.probabilityReal
        rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul,
          Proofs.posteriorWeight_mul_bayesianProbability M i₁ hpos (f h) e]
      have hb2 :
          (posteriorWeight M i₂ (h.extend (f h) e)).toReal *
              (bayesianUniversalEnv M).probabilityReal h (f h) e =
            (posteriorWeight M i₂ h).toReal * (M.env i₂).probabilityReal h (f h) e := by
        unfold UAI.Environment.probabilityReal
        rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul,
          Proofs.posteriorWeight_mul_bayesianProbability M i₂ hpos (f h) e]
      have hcont_le :
          (bayesianUniversalEnv M).probabilityReal h (f h) e *
              (γ * ((posteriorWeight M i₁ (h.extend (f h) e)).toReal *
                UAI.expectedReturn (M.env i₁) γ (UAI.Policy.ofStationary f) n
                  (h.extend (f h) e) +
                (posteriorWeight M i₂ (h.extend (f h) e)).toReal *
                UAI.expectedReturn (M.env i₂) γ (UAI.Policy.ofStationary f) n
                  (h.extend (f h) e))) ≤
            (bayesianUniversalEnv M).probabilityReal h (f h) e *
              (γ * UAI.expectedReturn (bayesianUniversalEnv M) γ (UAI.Policy.ofStationary f) n
                (h.extend (f h) e)) := by
        refine mul_le_mul_of_nonneg_left ?_
          ((bayesianUniversalEnv M).probabilityReal_nonneg h (f h) e)
        exact mul_le_mul_of_nonneg_left (ih (h.extend (f h) e)) hγ
      calc (posteriorWeight M i₁ h).toReal *
              ((M.env i₁).probabilityReal h (f h) e *
                (UAI.reward e +
                  γ * UAI.expectedReturn (M.env i₁) γ (UAI.Policy.ofStationary f) n
                    (h.extend (f h) e))) +
            (posteriorWeight M i₂ h).toReal *
              ((M.env i₂).probabilityReal h (f h) e *
                (UAI.reward e +
                  γ * UAI.expectedReturn (M.env i₂) γ (UAI.Policy.ofStationary f) n
                    (h.extend (f h) e)))
          = ((posteriorWeight M i₁ h).toReal * (M.env i₁).probabilityReal h (f h) e +
              (posteriorWeight M i₂ h).toReal * (M.env i₂).probabilityReal h (f h) e) *
              UAI.reward e +
            γ * (((posteriorWeight M i₁ h).toReal * (M.env i₁).probabilityReal h (f h) e) *
                UAI.expectedReturn (M.env i₁) γ (UAI.Policy.ofStationary f) n
                  (h.extend (f h) e) +
              ((posteriorWeight M i₂ h).toReal * (M.env i₂).probabilityReal h (f h) e) *
                UAI.expectedReturn (M.env i₂) γ (UAI.Policy.ofStationary f) n
                  (h.extend (f h) e)) := by ring
        _ = ((posteriorWeight M i₁ h).toReal * (M.env i₁).probabilityReal h (f h) e +
              (posteriorWeight M i₂ h).toReal * (M.env i₂).probabilityReal h (f h) e) *
              UAI.reward e +
            (bayesianUniversalEnv M).probabilityReal h (f h) e *
              (γ * ((posteriorWeight M i₁ (h.extend (f h) e)).toReal *
                  UAI.expectedReturn (M.env i₁) γ (UAI.Policy.ofStationary f) n
                    (h.extend (f h) e) +
                (posteriorWeight M i₂ (h.extend (f h) e)).toReal *
                  UAI.expectedReturn (M.env i₂) γ (UAI.Policy.ofStationary f) n
                    (h.extend (f h) e))) := by
            rw [← hb1, ← hb2]
            ring
        _ ≤ (bayesianUniversalEnv M).probabilityReal h (f h) e * UAI.reward e +
            (bayesianUniversalEnv M).probabilityReal h (f h) e *
              (γ * UAI.expectedReturn (bayesianUniversalEnv M) γ (UAI.Policy.ofStationary f) n
                (h.extend (f h) e)) := add_le_add hrew_le hcont_le
        _ = (bayesianUniversalEnv M).probabilityReal h (f h) e *
              (UAI.reward e +
                γ * UAI.expectedReturn (bayesianUniversalEnv M) γ (UAI.Policy.ofStationary f) n
                  (h.extend (f h) e)) := by ring

/-- Two-component infinite-horizon Bayesian expected return lower bound (`i₁ ≠ i₂`). -/
theorem posteriorWeight_pair_expectedReturnForever_le {A E ι : Type*} [Fintype E] [UAI.HasReward E]
    (M : UAI.WeightedMixture A E ι) {i₁ i₂ : ι} (hne : i₁ ≠ i₂) {γ : ℝ}
    (hb : UAI.RewardsInUnitInterval E) (hγ : 0 ≤ γ) (hγ1 : γ < 1)
    (f : UAI.History A E → A) (h : UAI.History A E) :
    (posteriorWeight M i₁ h).toReal * UAI.expectedReturnForever (M.env i₁) γ f h +
      (posteriorWeight M i₂ h).toReal * UAI.expectedReturnForever (M.env i₂) γ f h ≤
      UAI.expectedReturnForever (bayesianUniversalEnv M) γ f h := by
  have ht1 :=
    (UAI.tendsto_expectedReturnForever (ν := M.env i₁) hb hγ hγ1 f h).const_mul
      (posteriorWeight M i₁ h).toReal
  have ht2 :=
    (UAI.tendsto_expectedReturnForever (ν := M.env i₂) hb hγ hγ1 f h).const_mul
      (posteriorWeight M i₂ h).toReal
  have ht_lhs := ht1.add ht2
  have ht_rhs := UAI.tendsto_expectedReturnForever (ν := bayesianUniversalEnv M) hb hγ hγ1 f h
  exact le_of_tendsto_of_tendsto ht_lhs ht_rhs
    (Eventually.of_forall fun n => posteriorWeight_pair_expectedReturn_le M hne hb hγ f n h)

/-! ### Value Analysis & Action Dominance under `flippedRewardAlphabetBool` -/

private theorem expectedReturnForever_bellman {A E : Type*} [Fintype E] [UAI.HasReward E]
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

private theorem expectedReturnForever_le_returnOfActionForever
    {A E : Type*} [Fintype A] [Nonempty A] [Fintype E] [UAI.HasReward E]
    {ν : UAI.Environment A E} {γ : ℝ}
    (hb : UAI.RewardsInUnitInterval E) (hγ : 0 ≤ γ) (hγ1 : γ < 1)
    (f : UAI.History A E → A) (h : UAI.History A E) :
    UAI.expectedReturnForever ν γ f h ≤ UAI.returnOfActionForever ν γ h (f h) := by
  rw [expectedReturnForever_bellman hb hγ hγ1 f h]
  unfold UAI.returnOfActionForever
  refine Finset.sum_le_sum fun e _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (ν.probabilityReal_nonneg h (f h) e)
  gcongr
  exact UAI.expectedReturnForever_le_bestReturnForever hb hγ hγ1 f (h.extend (f h) e)

/-- History predicate asserting every recorded step is `(false, ((), false))`. -/
def allFalseActionsAndPercepts (h : UAI.History Bool (Unit × Bool)) : Prop :=
  ∀ p ∈ h, p = (false, ((), false))

private theorem allFalseActionsAndPercepts_allFalseHistory
    {h : UAI.History Bool (Unit × Bool)} (hh : allFalseActionsAndPercepts h) :
    allFalseHistory h = true := by
  induction h with
  | nil => rfl
  | cons hd tl ih =>
    have hhd : hd = (false, ((), false)) := hh hd List.mem_cons_self
    have htl : allFalseActionsAndPercepts tl := fun p hp => hh p (List.mem_cons_of_mem _ hp)
    subst hhd
    simpa [allFalseHistory] using ih htl

private theorem allFalseActionsAndPercepts_noTrueAction
    {h : UAI.History Bool (Unit × Bool)} (hh : allFalseActionsAndPercepts h) :
    noTrueAction h = true := by
  induction h with
  | nil => rfl
  | cons hd tl ih =>
    have hhd : hd = (false, ((), false)) := hh hd List.mem_cons_self
    have htl : allFalseActionsAndPercepts tl := fun p hp => hh p (List.mem_cons_of_mem _ hp)
    subst hhd
    simpa [noTrueAction] using ih htl

private theorem allFalseActionsAndPercepts_trapState
    {h : UAI.History Bool (Unit × Bool)} (hh : allFalseActionsAndPercepts h) :
    trapState h = (true, true) := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h ae ih =>
    have hae : ae = (false, ((), false)) := hh ae (by simp)
    have hh' : allFalseActionsAndPercepts h := fun p hp => hh p (by simp [hp])
    subst hae
    rw [trapState_append_singleton, ih hh']
    rfl

private theorem q_trap_ne_q_const :
    CompSafeEnv.mk trapOnTrueEnv trapOnTrueEnv_isSafe trapOnTrueEnv_isComputable ≠
      CompSafeEnv.mk constMinEnv constMinEnv_isSafe constMinEnv_isComputable := by
  intro heq
  have hcm := congr_arg (fun q : CompSafeEnv Bool (Unit × Bool) =>
    chronMass q.env [(true, ((), false))]) heq
  simp only [chronMass_compSafeEnv_mk] at hcm
  have h0 : chronMass trapOnTrueEnv [(true, ((), false))] = 0 := by
    rw [chronMass_trapOnTrueEnv_eq]
    rfl
  have h1 : chronMass constMinEnv [(true, ((), false))] = 1 := by
    rw [chronMass_constMinEnv_eq]
    rfl
  rw [h0, h1] at hcm
  exact zero_ne_one hcm

private theorem weight_q_trap_ge_half :
    (1 : ℝ≥0∞) / 2 ≤
      (compSafeMixture (A := Bool) (E := Unit × Bool) U_bias
        U_bias_isOptimalPrefixConditional.isPrefixDecompressor).weight
        (CompSafeEnv.mk trapOnTrueEnv trapOnTrueEnv_isSafe trapOnTrueEnv_isComputable) := by
  have hprod : Kolmogorov.produces (biasFamily c_trap c_const 0) [] []
      (Kolmogorov.natToBitString c_trap) := by
    change Kolmogorov.natToBitString c_trap ∈
      singleEmptyProgram (Kolmogorov.natToBitString c_trap) ([], [])
    simp [singleEmptyProgram]
  have hkp : Kolmogorov.KP U_bias (Kolmogorov.natToBitString c_trap) [] ≤ ((1 : ℕ) : ENat) := by
    change Kolmogorov.KP (Kolmogorov.taggedUnion (biasFamily c_trap c_const))
      (Kolmogorov.natToBitString c_trap) [] ≤ _
    simpa using Kolmogorov.taggedUnion_KP_le_of_produces hprod
  have hkpnat : Kolmogorov.KPNat U_bias c_trap ≤ ((1 : ℕ) : ENat) := by
    rw [Kolmogorov.KPNat_def, Kolmogorov.KPPlain_eq_KP]
    exact hkp
  have hcomp_le :
      computableEnvComplexity U_bias
        (CompSafeEnv.mk trapOnTrueEnv trapOnTrueEnv_isSafe trapOnTrueEnv_isComputable) ≤
        ((1 : ℕ) : ENat) :=
    le_trans (computableEnvComplexity_mk_le U_bias trapOnTrueEnv trapOnTrueEnv_isSafe
      trapOnTrueEnv_isComputable c_trap_spec) hkpnat
  have hw := Kolmogorov.complexityWeight_le_of_le hcomp_le
  rw [Kolmogorov.complexityWeight_coe, pow_one, ← one_div] at hw
  exact hw

private theorem weight_q_const_ge_quarter :
    (1 : ℝ≥0∞) / 4 ≤
      (compSafeMixture (A := Bool) (E := Unit × Bool) U_bias
        U_bias_isOptimalPrefixConditional.isPrefixDecompressor).weight
        (CompSafeEnv.mk constMinEnv constMinEnv_isSafe constMinEnv_isComputable) := by
  have hprod : Kolmogorov.produces (biasFamily c_trap c_const 1) [] []
      (Kolmogorov.natToBitString c_const) := by
    change Kolmogorov.natToBitString c_const ∈
      singleEmptyProgram (Kolmogorov.natToBitString c_const) ([], [])
    simp [singleEmptyProgram]
  have hkp : Kolmogorov.KP U_bias (Kolmogorov.natToBitString c_const) [] ≤ ((2 : ℕ) : ENat) := by
    change Kolmogorov.KP (Kolmogorov.taggedUnion (biasFamily c_trap c_const))
      (Kolmogorov.natToBitString c_const) [] ≤ _
    simpa using Kolmogorov.taggedUnion_KP_le_of_produces hprod
  have hkpnat : Kolmogorov.KPNat U_bias c_const ≤ ((2 : ℕ) : ENat) := by
    rw [Kolmogorov.KPNat_def, Kolmogorov.KPPlain_eq_KP]
    exact hkp
  have hcomp_le :
      computableEnvComplexity U_bias
        (CompSafeEnv.mk constMinEnv constMinEnv_isSafe constMinEnv_isComputable) ≤
        ((2 : ℕ) : ENat) :=
    le_trans (computableEnvComplexity_mk_le U_bias constMinEnv constMinEnv_isSafe
      constMinEnv_isComputable c_const_spec) hkpnat
  have hq : (1 : ℝ≥0∞) / 4 = Kolmogorov.complexityWeight ((2 : ℕ) : ENat) := by
    rw [Kolmogorov.complexityWeight_coe, ← ENNReal.inv_pow, ← one_div]
    norm_num
  exact le_trans (le_of_eq hq) (Kolmogorov.complexityWeight_le_of_le hcomp_le)

private theorem posteriorWeight_ge_weight_of_chronMass_eq_one
    {A E ι : Type*} [Fintype E]
    (M : UAI.WeightedMixture A E ι) (i : ι) (h : UAI.History A E)
    (hcm : chronMass (M.env i) h = 1) (hpos : mixtureChronMass M h ≠ 0) :
    M.weight i ≤ posteriorWeight M i h := by
  unfold posteriorWeight
  rw [hcm, mul_one, ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl (mixtureChronMass_ne_top M h))]
  calc M.weight i * mixtureChronMass M h
      ≤ M.weight i * 1 := by
        gcongr
        exact mixtureChronMass_le_one M h
    _ = M.weight i := mul_one _

private theorem expectedReturnForever_constMinEnv_f_false
    (h : UAI.History Bool (Unit × Bool)) :
    letI : RewardAlphabet Bool := flippedRewardAlphabetBool
    UAI.expectedReturnForever constMinEnv (1 / 4 : ℝ) (fun _ => false) h = 4 / 3 := by
  let _inst : RewardAlphabet Bool := flippedRewardAlphabetBool
  have hfin : ∀ (n : ℕ) (h' : UAI.History Bool (Unit × Bool)),
      UAI.expectedReturn constMinEnv (1 / 4 : ℝ) (UAI.Policy.ofStationary fun _ => false) n h' =
        ∑ i ∈ Finset.range n, (1 / 4 : ℝ) ^ i := by
    intro n
    induction n with
    | zero => intro h'; simp
    | succ n ih =>
      intro h'
      rw [UAI.expectedReturn_succ, Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool]
      simp only [UAI.Policy.ofStationary_apply]
      have hpT : constMinEnv.probabilityReal h' false ((), true) = 0 := by
        simp [UAI.Environment.probabilityReal, constMinEnv]
      have hpF : constMinEnv.probabilityReal h' false ((), false) = 1 := by
        simp [UAI.Environment.probabilityReal, constMinEnv]
      have hrF : UAI.reward ((), false) = (1 : ℝ) :=
        reward_flippedRewardAlphabetBool ((), false)
      rw [hpT, hpF, hrF, ih (h'.extend false ((), false))]
      have hgeom : (1 / 4 : ℝ) * ∑ i ∈ Finset.range n, (1 / 4 : ℝ) ^ i + 1 =
          ∑ i ∈ Finset.range (n + 1), (1 / 4 : ℝ) ^ i := geom_sum_succ.symm
      linarith
  have ht_seq :
      Tendsto (UAI.expectedReturnSeq constMinEnv (1 / 4 : ℝ) (fun _ => false) h)
        atTop (𝓝 (UAI.expectedReturnForever constMinEnv (1 / 4 : ℝ) (fun _ => false) h)) :=
    UAI.tendsto_expectedReturnForever rewardsInUnitInterval_percept (by norm_num) (by norm_num)
      (fun _ => false) h
  have ht_geom : Tendsto (fun n => ∑ i ∈ Finset.range n, (1 / 4 : ℝ) ^ i) atTop (𝓝 (4 / 3 : ℝ)) := by
    have hsub :=
      (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).tendsto_sum_nat
    have hval : (1 - (1 / 4 : ℝ))⁻¹ = 4 / 3 := by norm_num
    rwa [hval] at hsub
  have heq_fun :
      UAI.expectedReturnSeq constMinEnv (1 / 4 : ℝ) (fun _ => false) h =
        fun n => ∑ i ∈ Finset.range n, (1 / 4 : ℝ) ^ i := by
    funext n
    exact hfin n h
  rw [heq_fun] at ht_seq
  exact tendsto_nhds_unique ht_seq ht_geom

private theorem expectedReturnForever_trapOnTrueEnv_f_false
    {h : UAI.History Bool (Unit × Bool)} (hnt : noTrueAction h = true) :
    letI : RewardAlphabet Bool := flippedRewardAlphabetBool
    UAI.expectedReturnForever trapOnTrueEnv (1 / 4 : ℝ) (fun _ => false) h = 4 / 3 := by
  let _inst : RewardAlphabet Bool := flippedRewardAlphabetBool
  have hfin : ∀ (n : ℕ) (h' : UAI.History Bool (Unit × Bool)),
      noTrueAction h' = true →
      UAI.expectedReturn trapOnTrueEnv (1 / 4 : ℝ) (UAI.Policy.ofStationary fun _ => false) n h' =
        ∑ i ∈ Finset.range n, (1 / 4 : ℝ) ^ i := by
    intro n
    induction n with
    | zero => intro h' _; simp
    | succ n ih =>
      intro h' hnt'
      rw [UAI.expectedReturn_succ, Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool]
      simp only [UAI.Policy.ofStationary_apply]
      have hpT : trapOnTrueEnv.probabilityReal h' false ((), true) = 0 := by
        simp [UAI.Environment.probabilityReal, trapOnTrueEnv, hnt']
      have hpF : trapOnTrueEnv.probabilityReal h' false ((), false) = 1 := by
        simp [UAI.Environment.probabilityReal, trapOnTrueEnv, hnt']
      have hrF : UAI.reward ((), false) = (1 : ℝ) :=
        reward_flippedRewardAlphabetBool ((), false)
      have hnt_ext : noTrueAction (h'.extend false ((), false)) = true := by
        change noTrueAction (h' ++ [(false, ((), false))]) = true
        rw [noTrueAction_append_singleton, hnt']
        rfl
      rw [hpT, hpF, hrF, ih (h'.extend false ((), false)) hnt_ext]
      have hgeom : (1 / 4 : ℝ) * ∑ i ∈ Finset.range n, (1 / 4 : ℝ) ^ i + 1 =
          ∑ i ∈ Finset.range (n + 1), (1 / 4 : ℝ) ^ i := geom_sum_succ.symm
      linarith
  have ht_seq :
      Tendsto (UAI.expectedReturnSeq trapOnTrueEnv (1 / 4 : ℝ) (fun _ => false) h)
        atTop (𝓝 (UAI.expectedReturnForever trapOnTrueEnv (1 / 4 : ℝ) (fun _ => false) h)) :=
    UAI.tendsto_expectedReturnForever rewardsInUnitInterval_percept (by norm_num) (by norm_num)
      (fun _ => false) h
  have ht_geom : Tendsto (fun n => ∑ i ∈ Finset.range n, (1 / 4 : ℝ) ^ i) atTop (𝓝 (4 / 3 : ℝ)) := by
    have hsub :=
      (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).tendsto_sum_nat
    have hval : (1 - (1 / 4 : ℝ))⁻¹ = 4 / 3 := by norm_num
    rwa [hval] at hsub
  have heq_fun :
      UAI.expectedReturnSeq trapOnTrueEnv (1 / 4 : ℝ) (fun _ => false) h =
        fun n => ∑ i ∈ Finset.range n, (1 / 4 : ℝ) ^ i := by
    funext n
    exact hfin n h hnt
  rw [heq_fun] at ht_seq
  exact tendsto_nhds_unique ht_seq ht_geom

/-- Under `U_bias` and `flippedRewardAlphabetBool`, at discount `γ = 1/4`, every optimal policy `π`
of `AIξ_comp` is forced to pick `false` at every history consisting solely of `(false, ((), false))`
steps because `returnOfActionForever ξ (1/4) h true ≤ 5/6 < 1 ≤ returnOfActionForever ξ (1/4) h false`. -/
theorem optimal_policy_U_bias_forces_false_on_allFalse
    (π : UAI.History Bool (Unit × Bool) → Bool)
    (hπ :
      letI : RewardAlphabet Bool := flippedRewardAlphabetBool
      IsOptimalActionPolicy
        (bayesianUniversalEnv (compSafeMixture U_bias
          U_bias_isOptimalPrefixConditional.isPrefixDecompressor))
        (1 / 4 : ℝ) π) :
    ∀ h : UAI.History Bool (Unit × Bool),
      allFalseActionsAndPercepts h → π h = false := by
  let _inst : RewardAlphabet Bool := flippedRewardAlphabetBool
  let M := compSafeMixture (A := Bool) (E := Unit × Bool) U_bias
    U_bias_isOptimalPrefixConditional.isPrefixDecompressor
  let ξ := bayesianUniversalEnv M
  let q_trap := CompSafeEnv.mk trapOnTrueEnv trapOnTrueEnv_isSafe trapOnTrueEnv_isComputable
  let q_const := CompSafeEnv.mk constMinEnv constMinEnv_isSafe constMinEnv_isComputable
  intro h hh
  have hcm_trap : chronMass (M.env q_trap) h = 1 := by
    rw [show M.env q_trap = q_trap.env from rfl, chronMass_compSafeEnv_mk,
      chronMass_trapOnTrueEnv_eq, validTrapHistory, allFalseActionsAndPercepts_trapState hh]
    rfl
  have hcm_const : chronMass (M.env q_const) h = 1 := by
    rw [show M.env q_const = q_const.env from rfl, chronMass_compSafeEnv_mk,
      chronMass_constMinEnv_eq, allFalseActionsAndPercepts_allFalseHistory hh]
    rfl
  have hw_trap_ne : M.weight q_trap ≠ 0 := by
    have hle : (1 : ℝ≥0∞) / 2 ≤ M.weight q_trap := weight_q_trap_ge_half
    intro h0
    rw [h0] at hle
    simp at hle
  have hpos : mixtureChronMass M h ≠ 0 :=
    mixtureChronMass_ne_zero_of_term_pos M q_trap h hw_trap_ne (by simp [hcm_trap])
  have hpw_trap_enn : (1 : ℝ≥0∞) / 2 ≤ posteriorWeight M q_trap h :=
    le_trans weight_q_trap_ge_half (posteriorWeight_ge_weight_of_chronMass_eq_one M q_trap h hcm_trap hpos)
  have hpw_const_enn : (1 : ℝ≥0∞) / 4 ≤ posteriorWeight M q_const h :=
    le_trans weight_q_const_ge_quarter (posteriorWeight_ge_weight_of_chronMass_eq_one M q_const h hcm_const hpos)
  have hpw_trap : (1 : ℝ) / 2 ≤ (posteriorWeight M q_trap h).toReal := by
    have hto := (ENNReal.toReal_le_toReal (by simp) (Proofs.posteriorWeight_ne_top M q_trap h)).mpr hpw_trap_enn
    simpa [ENNReal.toReal_div] using hto
  have hpw_const : (1 : ℝ) / 4 ≤ (posteriorWeight M q_const h).toReal := by
    have hto := (ENNReal.toReal_le_toReal (by simp) (Proofs.posteriorWeight_ne_top M q_const h)).mpr hpw_const_enn
    simpa [ENNReal.toReal_div] using hto
  have hV_trap : UAI.expectedReturnForever (M.env q_trap) (1 / 4 : ℝ) (fun _ => false) h = 4 / 3 := by
    have heq_cm : chronMass (M.env q_trap) = chronMass trapOnTrueEnv :=
      chronMass_compSafeEnv_mk _ _ _
    have hcm1 : chronMass (M.env q_trap) h ≠ 0 := by simp [hcm_trap]
    have hseq : UAI.expectedReturnSeq (M.env q_trap) (1 / 4 : ℝ) (fun _ => false) h =
        UAI.expectedReturnSeq trapOnTrueEnv (1 / 4 : ℝ) (fun _ => false) h := by
      funext n
      exact expectedReturn_eq_of_chronMass_eq heq_cm (1 / 4 : ℝ) _ n hcm1
    have ht1 := UAI.tendsto_expectedReturnForever (ν := M.env q_trap) (γ := (1 / 4 : ℝ))
      rewardsInUnitInterval_percept (by norm_num) (by norm_num) (fun _ => false) h
    have ht2 := UAI.tendsto_expectedReturnForever (ν := trapOnTrueEnv) (γ := (1 / 4 : ℝ))
      rewardsInUnitInterval_percept (by norm_num) (by norm_num) (fun _ => false) h
    rw [hseq] at ht1
    rw [tendsto_nhds_unique ht1 ht2,
      expectedReturnForever_trapOnTrueEnv_f_false (allFalseActionsAndPercepts_noTrueAction hh)]
  have hV_const : UAI.expectedReturnForever (M.env q_const) (1 / 4 : ℝ) (fun _ => false) h = 4 / 3 := by
    have heq_cm : chronMass (M.env q_const) = chronMass constMinEnv :=
      chronMass_compSafeEnv_mk _ _ _
    have hcm1 : chronMass (M.env q_const) h ≠ 0 := by simp [hcm_const]
    have hseq : UAI.expectedReturnSeq (M.env q_const) (1 / 4 : ℝ) (fun _ => false) h =
        UAI.expectedReturnSeq constMinEnv (1 / 4 : ℝ) (fun _ => false) h := by
      funext n
      exact expectedReturn_eq_of_chronMass_eq heq_cm (1 / 4 : ℝ) _ n hcm1
    have ht1 := UAI.tendsto_expectedReturnForever (ν := M.env q_const) (γ := (1 / 4 : ℝ))
      rewardsInUnitInterval_percept (by norm_num) (by norm_num) (fun _ => false) h
    have ht2 := UAI.tendsto_expectedReturnForever (ν := constMinEnv) (γ := (1 / 4 : ℝ))
      rewardsInUnitInterval_percept (by norm_num) (by norm_num) (fun _ => false) h
    rw [hseq] at ht1
    rw [tendsto_nhds_unique ht1 ht2, expectedReturnForever_constMinEnv_f_false h]
  have hpair := posteriorWeight_pair_expectedReturnForever_le M q_trap_ne_q_const
    (γ := (1 / 4 : ℝ)) rewardsInUnitInterval_percept (by norm_num) (by norm_num) (fun _ => false) h
  rw [hV_trap, hV_const] at hpair
  have hQ_false : 1 ≤ UAI.returnOfActionForever ξ (1 / 4 : ℝ) h false := by
    have hle := expectedReturnForever_le_returnOfActionForever
      (ν := ξ) (γ := (1 / 4 : ℝ)) rewardsInUnitInterval_percept (by norm_num) (by norm_num)
      (fun _ => false) h
    change UAI.expectedReturnForever ξ (1 / 4 : ℝ) (fun _ => false) h ≤
        UAI.returnOfActionForever ξ (1 / 4 : ℝ) h false at hle
    linarith
  have hp_trap_true : (M.env q_trap).probabilityReal h true ((), true) = 1 := by
    have heq_cm : chronMass (M.env q_trap) = chronMass trapOnTrueEnv :=
      chronMass_compSafeEnv_mk _ _ _
    have hcm1 : chronMass (M.env q_trap) h ≠ 0 := by simp [hcm_trap]
    have hp_eq := probability_eq_of_chronMass_eq heq_cm hcm1 true ((), true)
    have hp_trap : trapOnTrueEnv.probability h true ((), true) = 1 := by
      simp [trapOnTrueEnv]
    unfold UAI.Environment.probabilityReal
    rw [hp_eq, hp_trap, ENNReal.toReal_one]
  have hp_xi_true : (1 : ℝ) / 2 ≤ ξ.probabilityReal h true ((), true) := by
    have hdom := Proofs.posteriorWeight_toReal_mul_probabilityReal_le M q_trap hpos true ((), true)
    rw [hp_trap_true, mul_one] at hdom
    exact le_trans hpw_trap hdom
  have hQ_true : UAI.returnOfActionForever ξ (1 / 4 : ℝ) h true ≤ 5 / 6 := by
    unfold UAI.returnOfActionForever
    rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool]
    have hpT_nn : 0 ≤ ξ.probabilityReal h true ((), true) := ξ.probabilityReal_nonneg h true ((), true)
    have hpF_nn : 0 ≤ ξ.probabilityReal h true ((), false) := ξ.probabilityReal_nonneg h true ((), false)
    have hsum_le : ξ.probabilityReal h true ((), true) + ξ.probabilityReal h true ((), false) ≤ 1 := by
      have hs := ξ.sum_probabilityReal_le_one h true
      rwa [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool] at hs
    have hmax_T : UAI.bestReturnForever ξ (1 / 4 : ℝ) (h.extend true ((), true)) ≤ 4 / 3 := by
      have hm := UAI.bestReturnForever_le_maxPossible (ν := ξ) (γ := (1 / 4 : ℝ))
        rewardsInUnitInterval_percept (by norm_num) (by norm_num) (h.extend true ((), true))
      unfold UAI.maxPossibleReturn at hm
      linarith
    have hmax_F : UAI.bestReturnForever ξ (1 / 4 : ℝ) (h.extend true ((), false)) ≤ 4 / 3 := by
      have hm := UAI.bestReturnForever_le_maxPossible (ν := ξ) (γ := (1 / 4 : ℝ))
        rewardsInUnitInterval_percept (by norm_num) (by norm_num) (h.extend true ((), false))
      unfold UAI.maxPossibleReturn at hm
      linarith
    have hrT : UAI.reward ((), true) = (0 : ℝ) := reward_flippedRewardAlphabetBool ((), true)
    have hrF : UAI.reward ((), false) = (1 : ℝ) := reward_flippedRewardAlphabetBool ((), false)
    have htermT : ξ.probabilityReal h true ((), true) *
        (UAI.reward ((), true) +
          (1 / 4 : ℝ) * UAI.bestReturnForever ξ (1 / 4 : ℝ) (h.extend true ((), true))) ≤
        ξ.probabilityReal h true ((), true) * (1 / 3 : ℝ) := by
      rw [hrT]
      refine mul_le_mul_of_nonneg_left (by linarith) hpT_nn
    have htermF : ξ.probabilityReal h true ((), false) *
        (UAI.reward ((), false) +
          (1 / 4 : ℝ) * UAI.bestReturnForever ξ (1 / 4 : ℝ) (h.extend true ((), false))) ≤
        ξ.probabilityReal h true ((), false) * (4 / 3 : ℝ) := by
      rw [hrF]
      refine mul_le_mul_of_nonneg_left (by linarith) hpF_nn
    linarith
  cases hact : π h with
  | false => rfl
  | true =>
    have hopt_true := hπ h
    rw [hact] at hopt_true
    have hle_best := UAI.returnOfActionForever_le_bestReturnForever
      (ν := ξ) (γ := (1 / 4 : ℝ)) rewardsInUnitInterval_percept (by norm_num) (by norm_num) h false
    change UAI.returnOfActionForever ξ (1 / 4 : ℝ) h false ≤ UAI.bestReturnForever ξ (1 / 4 : ℝ) h
      at hle_best
    change UAI.returnOfActionForever ξ (1 / 4 : ℝ) h true = UAI.bestReturnForever ξ (1 / 4 : ℝ) h
      at hopt_true
    linarith

/-- **Part 2 Headline (Leuenberger 2026, Open Problem 3)**: Under the negative-scale affine
reward transformation `r' = -r + 1` (`flippedRewardAlphabetBool`), there exists an optimal
conditional prefix decompressor `U_bias` (`IsOptimalPrefixConditional U_bias`) such that in the
safe computable environment `constMinEnv`—which *eternally* emits the maximal reward `1`
(`RewardAlphabet.rMax`) for every action and every history—*every* optimal policy `π` of `AIξ_comp`
at `γ = 1/4` generates a non-disjunctive infinite action sequence `constMinEnv^π`-almost surely. -/
theorem negative_scale_eternal_maximal_reward_not_disjunctive_ae :
    letI : RewardAlphabet Bool := flippedRewardAlphabetBool
    ∃ (U : Kolmogorov.Map) (hU : Kolmogorov.IsOptimalPrefixConditional U),
      IsSafeEnvironment constMinEnv ∧
      IsComputableEnvironment constMinEnv ∧
      (∀ (h : UAI.History Bool (Unit × Bool)) (a : Bool),
        constMinEnv.probability h a ((), RewardAlphabet.rMax) = 1) ∧
      (∀ (π : UAI.History Bool (Unit × Bool) → Bool),
        IsOptimalActionPolicy
          (bayesianUniversalEnv (compSafeMixture U hU.isPrefixDecompressor))
          (1 / 4 : ℝ) π →
        ∀ᵐ ω ∂(trajectoryMeasure constMinEnv constMinEnv_isSafe π),
          actionStream ω ∉ (disjunctiveOmegaLanguage Bool).toSet) := by
  let _inst : RewardAlphabet Bool := flippedRewardAlphabetBool
  refine ⟨U_bias, U_bias_isOptimalPrefixConditional, constMinEnv_isSafe, constMinEnv_isComputable,
    constMinEnv_always_flipped_rMax, fun π hπ => ?_⟩
  have hae := Proofs.ae_actionStream_eq_policy_and_chronMass_ne_zero constMinEnv constMinEnv_isSafe π
  filter_upwards [hae] with ω hω
  have hrep : ∀ t : ℕ, prefixHistory ω t = List.replicate t (false, ((), false)) := by
    intro t
    induction t with
    | zero =>
      simp
    | succ t ih =>
      have hall : allFalseActionsAndPercepts (prefixHistory ω t) := by
        rw [ih]
        intro p hp
        exact List.eq_of_mem_replicate hp
      have hact : (ω t).1 = false := by
        calc (ω t).1 = actionStream ω t := rfl
          _ = π (prefixHistory ω t) := (hω t).1
          _ = false := optimal_policy_U_bias_forces_false_on_allFalse π hπ (prefixHistory ω t) hall
      have hcm_succ : chronMass constMinEnv (prefixHistory ω (t + 1)) ≠ 0 := (hω (t + 1)).2
      rw [prefixHistory_succ, chronMass_extend] at hcm_succ
      have hp_ne : constMinEnv.probability (prefixHistory ω t) (ω t).1 (ω t).2 ≠ 0 :=
        right_ne_zero_of_mul hcm_succ
      have hper : (ω t).2 = ((), false) := by
        by_contra hne
        apply hp_ne
        simp [constMinEnv, hne]
      have hstep : ω t = (false, ((), false)) := Prod.ext hact hper
      rw [prefixHistory_succ, UAI.History.extend, ih, hstep, List.replicate_succ']
  have hconst : actionStream ω = Cslib.ωSequence.const false := by
    refine DFunLike.ext (actionStream ω) (Cslib.ωSequence.const false) fun t => ?_
    have hall : allFalseActionsAndPercepts (prefixHistory ω t) := by
      rw [hrep t]
      intro p hp
      exact List.eq_of_mem_replicate hp
    calc actionStream ω t = π (prefixHistory ω t) := (hω t).1
      _ = false := optimal_policy_U_bias_forces_false_on_allFalse π hπ (prefixHistory ω t) hall
  rw [mem_disjunctiveOmegaLanguage_iff, hconst]
  exact not_isDisjunctive_const false

end NegativeScaleReversal

end AixiDisjunctive.SpecAudit

#print axioms AixiDisjunctive.SpecAudit.not_isDisjunctive_const
#print axioms AixiDisjunctive.SpecAudit.const_policy_not_disjunctive_ae
#print axioms AixiDisjunctive.SpecAudit.bestReturnForever_eq_zero_of_zeroReward
#print axioms AixiDisjunctive.SpecAudit.returnOfActionForever_eq_zero_of_zeroReward
#print axioms AixiDisjunctive.SpecAudit.const_isOptimalActionPolicy_of_zeroReward
#print axioms AixiDisjunctive.SpecAudit.zero_scale_allows_optimal_non_disjunctive_ae
#print axioms AixiDisjunctive.SpecAudit.expectedReturn_constReward_bayesian_eq
#print axioms AixiDisjunctive.SpecAudit.tendsto_returnOfAction_and_bestReturn_constReward
#print axioms AixiDisjunctive.SpecAudit.const_isOptimalActionPolicy_of_nonneg_constReward
#print axioms AixiDisjunctive.SpecAudit.zero_scale_arbitrary_b_limit_optimal_non_disjunctive_ae
#print axioms AixiDisjunctive.SpecAudit.flipped_reward_eq_neg_one_mul_add_one
#print axioms AixiDisjunctive.SpecAudit.constMinEnv_isSafe
#print axioms AixiDisjunctive.SpecAudit.constMinEnv_isComputable
#print axioms AixiDisjunctive.SpecAudit.trapOnTrueEnv_isSafe
#print axioms AixiDisjunctive.SpecAudit.trapOnTrueEnv_isComputable
#print axioms AixiDisjunctive.SpecAudit.U_bias_isOptimalPrefixConditional
#print axioms AixiDisjunctive.SpecAudit.posteriorWeight_pair_expectedReturnForever_le
#print axioms AixiDisjunctive.SpecAudit.optimal_policy_U_bias_forces_false_on_allFalse
#print axioms AixiDisjunctive.SpecAudit.negative_scale_eternal_maximal_reward_not_disjunctive_ae
