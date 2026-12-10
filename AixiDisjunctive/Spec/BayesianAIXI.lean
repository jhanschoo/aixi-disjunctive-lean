import AixiDisjunctive.Spec.Basic
import UAI.UniversalPrior.Mixtures
import UAI.Agent.InfiniteHorizon

/-!
# Bayesian Universal Mixture Environment and Optimal Policies

`UAI.WeightedMixture.combine` in `uai-lean` forms a static convex combination of one-step
conditional probabilities `∑' i, w i * ν_i(e | h, a)` without updating weights `w(ν_i | h)` on
the interaction history `h`. For genuine Bayesian reinforcement learning (Solomonoff / AIXI),
the universal mixture `ξ` is the chronological mixture over history probabilities (`chronMass`),
whose conditional probabilities are the ratio `ξ(h · ae) / ξ(h)` — equivalently, weighting each
environment `ν_i` by its Bayesian posterior `w(ν_i | h) = w_i · ν_i(h) / ξ(h)`.

This module defines:
* `mixtureChronMass M h`: the mixture history mass `ξ(h) = ∑' i, w_i · ν_i(h)`;
* `posteriorWeight M i h`: the Bayesian posterior weight `w(ν_i | h)`;
* `bayesianUniversalEnv M`: the proper chronological Bayesian mixture environment
  `ξ : Environment A E`;
* Chronological extensionality theorems (`bestReturnForever_eq_of_chronMass_eq`, etc.) showing
  that values and optimal returns at any reachable history depend only on `chronMass`;
* `IsOptimalActionPolicy ν γ f`: the class of all deterministic policies maximizing the
  unbounded-horizon Bellman action-return (including `bayesianAixiAction M γ` as well as every
  alternative tie-breaking rule).
-/

namespace AixiDisjunctive

open Filter Topology
open scoped ENNReal BigOperators

section ChronologicalExtensionality

variable {A E : Type*} [Fintype E]

/-- Two environments with the same `chronMass` have identical one-step conditional probabilities
at every reachable history (`chronMass ν₁ h ≠ 0`). -/
theorem probability_eq_of_chronMass_eq
    {ν₁ ν₂ : UAI.Environment A E} (heq : chronMass ν₁ = chronMass ν₂)
    {h : UAI.History A E} (hh : chronMass ν₁ h ≠ 0) (a : A) (e : E) :
    ν₁.probability h a e = ν₂.probability h a e := by
  have h_ext : chronMass ν₁ (h.extend a e) = chronMass ν₂ (h.extend a e) :=
    congr_fun heq (h.extend a e)
  have h_base : chronMass ν₁ h = chronMass ν₂ h := congr_fun heq h
  rw [chronMass_extend, chronMass_extend, ← h_base] at h_ext
  rw [mul_comm (chronMass ν₁ h), mul_comm (chronMass ν₁ h)] at h_ext
  exact (ENNReal.mul_left_inj hh (chronMass_ne_top ν₁ h)).mp h_ext

/-- Finite-horizon expected return at any reachable history depends only on `chronMass`. -/
theorem expectedReturn_eq_of_chronMass_eq [UAI.HasReward E]
    {ν₁ ν₂ : UAI.Environment A E} (heq : chronMass ν₁ = chronMass ν₂)
    (γ : ℝ) (π : UAI.Policy A E) :
    ∀ (n : ℕ) {h : UAI.History A E}, chronMass ν₁ h ≠ 0 →
      UAI.expectedReturn ν₁ γ π n h = UAI.expectedReturn ν₂ γ π n h := by
  intro n
  induction n with
  | zero =>
    intro h _
    simp
  | succ n ih =>
    intro h hh
    rw [UAI.expectedReturn_succ, UAI.expectedReturn_succ]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hp := probability_eq_of_chronMass_eq heq hh (π (n + 1) h) e
    by_cases hp0 : ν₁.probability h (π (n + 1) h) e = 0
    · have hp0' : ν₂.probability h (π (n + 1) h) e = 0 := hp.symm.trans hp0
      simp [UAI.Environment.probabilityReal, hp0, hp0']
    · have hh' : chronMass ν₁ (h.extend (π (n + 1) h) e) ≠ 0 := by
        rw [chronMass_extend]
        exact mul_ne_zero hh hp0
      simp only [UAI.Environment.probabilityReal, hp, ih hh']

/-- Finite-horizon optimal return at any reachable history depends only on `chronMass`. -/
theorem bestReturn_eq_of_chronMass_eq [Fintype A] [Nonempty A] [UAI.HasReward E]
    {ν₁ ν₂ : UAI.Environment A E} (heq : chronMass ν₁ = chronMass ν₂)
    (γ : ℝ) :
    ∀ (n : ℕ) {h : UAI.History A E}, chronMass ν₁ h ≠ 0 →
      UAI.bestReturn ν₁ γ n h = UAI.bestReturn ν₂ γ n h := by
  intro n
  induction n with
  | zero =>
    intro h _
    simp
  | succ n ih =>
    intro h hh
    rw [UAI.bestReturn_succ, UAI.bestReturn_succ]
    have hfun : UAI.returnOfAction ν₁ γ n h = UAI.returnOfAction ν₂ γ n h := by
      funext a
      unfold UAI.returnOfAction
      refine Finset.sum_congr rfl fun e _ => ?_
      have hp := probability_eq_of_chronMass_eq heq hh a e
      by_cases hp0 : ν₁.probability h a e = 0
      · have hp0' : ν₂.probability h a e = 0 := hp.symm.trans hp0
        simp [UAI.Environment.probabilityReal, hp0, hp0']
      · have hh' : chronMass ν₁ (h.extend a e) ≠ 0 := by
          rw [chronMass_extend]
          exact mul_ne_zero hh hp0
        simp only [UAI.Environment.probabilityReal, hp, ih hh']
    rw [hfun]

/-- Unbounded-horizon optimal return at any reachable history depends only on `chronMass`. -/
theorem bestReturnForever_eq_of_chronMass_eq [Fintype A] [Nonempty A] [UAI.HasReward E]
    {ν₁ ν₂ : UAI.Environment A E} (heq : chronMass ν₁ = chronMass ν₂)
    (γ : ℝ) {h : UAI.History A E} (hh : chronMass ν₁ h ≠ 0) :
    UAI.bestReturnForever ν₁ γ h = UAI.bestReturnForever ν₂ γ h := by
  unfold UAI.bestReturnForever UAI.bestReturnSeq
  congr 1
  funext n
  exact bestReturn_eq_of_chronMass_eq heq γ n hh

end ChronologicalExtensionality

section BayesianMixture

variable {A E ι : Type*} [Fintype E]

/-- Chronological mixture history mass `ξ(h) = ∑' i, M.weight i * chronMass (M.env i) h`. -/
noncomputable def mixtureChronMass (M : UAI.WeightedMixture A E ι) (h : UAI.History A E) :
    ℝ≥0∞ :=
  ∑' i, M.weight i * chronMass (M.env i) h

/-- Mixture history mass is at most `1`. -/
theorem mixtureChronMass_le_one (M : UAI.WeightedMixture A E ι) (h : UAI.History A E) :
    mixtureChronMass M h ≤ 1 := by
  calc mixtureChronMass M h
      ≤ ∑' i, M.weight i * 1 := by
        refine ENNReal.tsum_le_tsum fun i => ?_
        exact mul_le_mul_right (chronMass_le_one (M.env i) h) (M.weight i)
    _ = ∑' i, M.weight i := by simp
    _ ≤ 1 := M.weight_le_one

/-- Mixture history mass is never `⊤`. -/
theorem mixtureChronMass_ne_top (M : UAI.WeightedMixture A E ι) (h : UAI.History A E) :
    mixtureChronMass M h ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (mixtureChronMass_le_one M h)

/-- Sum of next-step mixture masses is bounded by the current mixture mass. -/
theorem sum_mixtureChronMass_extend_le (M : UAI.WeightedMixture A E ι)
    (h : UAI.History A E) (a : A) :
    ∑ e : E, mixtureChronMass M (h.extend a e) ≤ mixtureChronMass M h := by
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
    _ ≤ ∑' i, (M.weight i * chronMass (M.env i) h) * 1 := by
        refine ENNReal.tsum_le_tsum fun i => ?_
        exact mul_le_mul_right ((M.env i).totalProbabilityAtMostOne h a) _
    _ = mixtureChronMass M h := by simp [mixtureChronMass]

/-- Bayesian posterior weight `w(i | h) = w_i · ν_i(h) / ξ(h)` of environment `i` after `h`. -/
noncomputable def posteriorWeight (M : UAI.WeightedMixture A E ι) (i : ι)
    (h : UAI.History A E) : ℝ≥0∞ :=
  (M.weight i * chronMass (M.env i) h) / mixtureChronMass M h

/-- **The Bayesian universal environment `ξ`**: conditional next-percept probabilities are given
by `ξ(h · ae) / ξ(h)` (and `0` when `ξ(h) = 0`), matching Eq. (2.11) / (3.7) of Hutter (2005). -/
noncomputable def bayesianUniversalEnv (M : UAI.WeightedMixture A E ι) : UAI.Environment A E where
  probability h a e :=
    if mixtureChronMass M h = 0 then 0
    else mixtureChronMass M (h.extend a e) / mixtureChronMass M h
  totalProbabilityAtMostOne := by
    intro h a
    by_cases h0 : mixtureChronMass M h = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← div_eq_mul_inv]
      exact ENNReal.div_le_of_le_mul (by
        rw [one_mul]
        exact sum_mixtureChronMass_extend_le M h a)

@[simp]
theorem bayesianUniversalEnv_probability (M : UAI.WeightedMixture A E ι)
    (h : UAI.History A E) (a : A) (e : E) :
    (bayesianUniversalEnv M).probability h a e =
      if mixtureChronMass M h = 0 then 0
      else mixtureChronMass M (h.extend a e) / mixtureChronMass M h :=
  rfl

/-- Posterior weights sum to `1` whenever `mixtureChronMass M h ≠ 0`. -/
theorem tsum_posteriorWeight_eq_one (M : UAI.WeightedMixture A E ι)
    {h : UAI.History A E} (hpos : mixtureChronMass M h ≠ 0) :
    ∑' i, posteriorWeight M i h = 1 := by
  simp only [posteriorWeight, div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right]
  change mixtureChronMass M h * (mixtureChronMass M h)⁻¹ = 1
  exact ENNReal.mul_inv_cancel hpos (mixtureChronMass_ne_top M h)

/-- Posterior domination: if `M.weight i > 0` and `chronMass (M.env i) h > 0`, then
`mixtureChronMass M h ≠ 0`. -/
theorem mixtureChronMass_ne_zero_of_term_pos (M : UAI.WeightedMixture A E ι) (i : ι)
    (h : UAI.History A E) (hw : M.weight i ≠ 0) (hν : chronMass (M.env i) h ≠ 0) :
    mixtureChronMass M h ≠ 0 := by
  have hle : M.weight i * chronMass (M.env i) h ≤ mixtureChronMass M h :=
    ENNReal.le_tsum (f := fun j => M.weight j * chronMass (M.env j) h) i
  intro h0
  rw [h0, nonpos_iff_eq_zero] at hle
  rcases mul_eq_zero.mp hle with h1 | h2
  · exact hw h1
  · exact hν h2

end BayesianMixture

section BayesianAIXI

variable {A E ι : Type*} [Fintype A] [Nonempty A] [Fintype E] [UAI.HasReward E]

/-- A deterministic policy `f : UAI.History A E → A` is *optimal* for environment `ν` and
discount `γ` if at every history `h`, its chosen action `f h` attains the optimal unbounded-horizon
Bellman return (`Q^*_ν(h, f h) = V^*_ν(h)`). Unlike `UAI.bestActionForever`, this predicate imposes
no particular tie-breaking convention when multiple actions are tied for the maximum. -/
def IsOptimalActionPolicy (ν : UAI.Environment A E) (γ : ℝ)
    (f : UAI.History A E → A) : Prop :=
  ∀ h : UAI.History A E,
    UAI.returnOfActionForever ν γ h (f h) = UAI.bestReturnForever ν γ h

/-- Any policy attaining the optimal unbounded-horizon value `V^f_ν(h) = V^*_ν(h)` at all histories
satisfies `IsOptimalActionPolicy ν γ f`. -/
theorem isOptimalActionPolicy_of_expectedReturnForever_eq
    {ν : UAI.Environment A E} {γ : ℝ}
    (hb : UAI.RewardsInUnitInterval E) (hγ : 0 ≤ γ) (hγ1 : γ < 1)
    {f : UAI.History A E → A}
    (hf : ∀ h : UAI.History A E,
      UAI.expectedReturnForever ν γ f h = UAI.bestReturnForever ν γ h) :
    IsOptimalActionPolicy ν γ f := by
  intro h
  have ht1 : Tendsto (fun n => UAI.expectedReturnSeq ν γ f h (n + 1)) atTop
      (𝓝 (UAI.expectedReturnForever ν γ f h)) :=
    (UAI.tendsto_expectedReturnForever hb hγ hγ1 f h).comp (tendsto_add_atTop_nat 1)
  have ht2 : Tendsto (fun n => UAI.expectedReturnSeq ν γ f h (n + 1)) atTop
      (𝓝 (UAI.returnOfActionForever ν γ h (f h))) := by
    have hfun : (fun n => UAI.expectedReturnSeq ν γ f h (n + 1)) =
        fun n => ∑ e : E, ν.probabilityReal h (f h) e *
          (UAI.reward e + γ * UAI.expectedReturnSeq ν γ f (h.extend (f h) e) n) := by
      funext n
      rfl
    rw [hfun]
    unfold UAI.returnOfActionForever
    refine tendsto_finsetSum _ fun e _ => ?_
    refine Tendsto.const_mul _ ?_
    refine Tendsto.const_add _ ?_
    rw [← hf (h.extend (f h) e)]
    exact (UAI.tendsto_expectedReturnForever hb hγ hγ1 f (h.extend (f h) e)).const_mul γ
  rw [← hf h]
  exact tendsto_nhds_unique ht2 ht1

/-- Canonical `Classical.choose` greedy action taken by Bayesian AIXI (`AIξ`) with mixture `M`
and discount `γ`. -/
noncomputable def bayesianAixiAction (M : UAI.WeightedMixture A E ι) (γ : ℝ) :
    UAI.History A E → A :=
  UAI.bestActionForever (bayesianUniversalEnv M) γ

/-- Stationary optimal policy of Bayesian AIXI (`AIξ`) with mixture `M` and discount `γ`. -/
noncomputable def bayesianAixiPolicy (M : UAI.WeightedMixture A E ι) (γ : ℝ) :
    UAI.Policy A E :=
  UAI.bestPolicyForever (bayesianUniversalEnv M) γ

/-- `bayesianAixiAction M γ` satisfies `IsOptimalActionPolicy` (witnessing non-vacuity of the
class of `ξ`-optimal policies). -/
theorem bayesianAixiAction_isOptimalActionPolicy
    (M : UAI.WeightedMixture A E ι) {γ : ℝ}
    (hb : UAI.RewardsInUnitInterval E) (hγ : 0 ≤ γ) (hγ1 : γ < 1) :
    IsOptimalActionPolicy (bayesianUniversalEnv M) γ (bayesianAixiAction M γ) :=
  fun h => UAI.returnOfActionForever_bestActionForever hb hγ hγ1 h

end BayesianAIXI

end AixiDisjunctive
