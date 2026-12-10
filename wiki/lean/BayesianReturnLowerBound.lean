import AixiDisjunctive.Spec.BayesianAIXI
import UAI.Returns.InfiniteHorizon

/-!
# Reusable Wiki Module: Single-Environment Bayesian Return Lower Bound (`L2b`)

Proves the stepwise Bayes' rule identity for `bayesianUniversalEnv M` and deduces the finite- and
infinite-horizon single-environment return lower bounds:
- `posteriorWeight_mul_bayesianProbability`:
  `w(i | h · ae) · ξ(e | h, a) = w(i | h) · ν_i(e | h, a)` whenever `mixtureChronMass M h ≠ 0`.
- `posteriorWeight_le_one` and `posteriorWeight_ne_top` for all histories `h`.
- `posteriorWeight_toReal_mul_probabilityReal_le`:
  `(posteriorWeight M i h).toReal * (M.env i).probabilityReal h a e ≤ (bayesianUniversalEnv M).probabilityReal h a e`
  whenever `mixtureChronMass M h ≠ 0`.
- `posteriorWeight_mul_expectedReturn_le_bayesian`: finite-horizon expected return domination.
- `posteriorWeight_mul_expectedReturnForever_le_bayesian` (`L2b`): infinite-horizon expected return
  domination under any stationary policy `f` for `0 ≤ γ < 1`.
-/

namespace AixiDisjunctive.Wiki

open Filter Topology
open scoped ENNReal BigOperators

/-- **Stepwise Bayes' Rule**: at any history `h` with `mixtureChronMass M h ≠ 0`,
`w(i | h · ae) · ξ(e | h, a) = w(i | h) · ν_i(e | h, a)` holds for all `(a, e)`. -/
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

/-- Posterior weight `w(i | h)` is at most `1` at every history `h` (including unreachable
histories where `mixtureChronMass M h = 0`). -/
theorem posteriorWeight_le_one {A E ι : Type*} [Fintype E]
    (M : UAI.WeightedMixture A E ι) (i : ι) (h : UAI.History A E) :
    posteriorWeight M i h ≤ 1 := by
  by_cases hpos : mixtureChronMass M h = 0
  · have hterm : M.weight i * chronMass (M.env i) h ≤ mixtureChronMass M h :=
      ENNReal.le_tsum (f := fun j => M.weight j * chronMass (M.env j) h) i
    rw [hpos, nonpos_iff_eq_zero] at hterm
    simp [posteriorWeight, hterm]
  · calc posteriorWeight M i h
        ≤ ∑' j, posteriorWeight M j h :=
          ENNReal.le_tsum (f := fun j => posteriorWeight M j h) i
      _ = 1 := tsum_posteriorWeight_eq_one M hpos

/-- Posterior weight `w(i | h)` is never `⊤`. -/
theorem posteriorWeight_ne_top {A E ι : Type*} [Fintype E]
    (M : UAI.WeightedMixture A E ι) (i : ι) (h : UAI.History A E) :
    posteriorWeight M i h ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (posteriorWeight_le_one M i h)

/-- Single-step real probability domination: whenever `mixtureChronMass M h ≠ 0`,
`w(i | h) · ν_i(e | h, a) ≤ ξ(e | h, a)` in `ℝ`. -/
theorem posteriorWeight_toReal_mul_probabilityReal_le
    {A E ι : Type*} [Fintype E] [UAI.HasReward E]
    (M : UAI.WeightedMixture A E ι) (i : ι)
    {h : UAI.History A E} (hpos : mixtureChronMass M h ≠ 0) (a : A) (e : E) :
    (posteriorWeight M i h).toReal * (M.env i).probabilityReal h a e ≤
      (bayesianUniversalEnv M).probabilityReal h a e := by
  have hle : posteriorWeight M i h * (M.env i).probability h a e ≤
      (bayesianUniversalEnv M).probability h a e := by
    rw [← posteriorWeight_mul_bayesianProbability M i hpos a e]
    calc posteriorWeight M i (h.extend a e) * (bayesianUniversalEnv M).probability h a e
        ≤ 1 * (bayesianUniversalEnv M).probability h a e := by
          gcongr
          exact posteriorWeight_le_one M i (h.extend a e)
      _ = (bayesianUniversalEnv M).probability h a e := one_mul _
  have hrhs_top : (bayesianUniversalEnv M).probability h a e ≠ ⊤ :=
    (bayesianUniversalEnv M).probability_ne_top h a e
  have hlhs_top : posteriorWeight M i h * (M.env i).probability h a e ≠ ⊤ :=
    ne_top_of_le_ne_top hrhs_top hle
  unfold UAI.Environment.probabilityReal
  rw [← ENNReal.toReal_mul]
  exact (ENNReal.toReal_le_toReal hlhs_top hrhs_top).mpr hle

/-- Finite-horizon Bayesian expected return lower bound under any stationary policy `f`. -/
theorem posteriorWeight_mul_expectedReturn_le_bayesian
    {A E ι : Type*} [Fintype E] [UAI.HasReward E]
    (M : UAI.WeightedMixture A E ι) (i : ι) {γ : ℝ}
    (hb : UAI.RewardsInUnitInterval E) (hγ : 0 ≤ γ)
    (f : UAI.History A E → A) :
    ∀ (n : ℕ) (h : UAI.History A E),
      (posteriorWeight M i h).toReal *
        UAI.expectedReturn (M.env i) γ (UAI.Policy.ofStationary f) n h ≤
        UAI.expectedReturn (bayesianUniversalEnv M) γ (UAI.Policy.ofStationary f) n h := by
  intro n
  induction n with
  | zero =>
    intro h
    simp
  | succ n ih =>
    intro h
    by_cases hpos : mixtureChronMass M h = 0
    · have hterm : M.weight i * chronMass (M.env i) h ≤ mixtureChronMass M h :=
        ENNReal.le_tsum (f := fun j => M.weight j * chronMass (M.env j) h) i
      rw [hpos, nonpos_iff_eq_zero] at hterm
      have hpw : posteriorWeight M i h = 0 := by simp [posteriorWeight, hterm]
      rw [hpw, ENNReal.toReal_zero, zero_mul]
      exact UAI.expectedReturn_nonneg hb hγ (n + 1) h
    · rw [UAI.expectedReturn_succ, UAI.expectedReturn_succ, Finset.mul_sum]
      simp only [UAI.Policy.ofStationary_apply]
      refine Finset.sum_le_sum fun e _ => ?_
      have hprob_le :
          (posteriorWeight M i h).toReal * (M.env i).probabilityReal h (f h) e ≤
            (bayesianUniversalEnv M).probabilityReal h (f h) e :=
        posteriorWeight_toReal_mul_probabilityReal_le M i hpos (f h) e
      have hrew_le :
          ((posteriorWeight M i h).toReal * (M.env i).probabilityReal h (f h) e) * UAI.reward e ≤
            (bayesianUniversalEnv M).probabilityReal h (f h) e * UAI.reward e :=
        mul_le_mul_of_nonneg_right hprob_le (hb.nonneg e)
      have hbayes_real :
          (posteriorWeight M i (h.extend (f h) e)).toReal *
              (bayesianUniversalEnv M).probabilityReal h (f h) e =
            (posteriorWeight M i h).toReal * (M.env i).probabilityReal h (f h) e := by
        unfold UAI.Environment.probabilityReal
        rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul,
          posteriorWeight_mul_bayesianProbability M i hpos (f h) e]
      have hcont_le :
          (bayesianUniversalEnv M).probabilityReal h (f h) e *
              (γ * ((posteriorWeight M i (h.extend (f h) e)).toReal *
                UAI.expectedReturn (M.env i) γ (UAI.Policy.ofStationary f) n
                  (h.extend (f h) e))) ≤
            (bayesianUniversalEnv M).probabilityReal h (f h) e *
              (γ * UAI.expectedReturn (bayesianUniversalEnv M) γ (UAI.Policy.ofStationary f) n
                (h.extend (f h) e)) := by
        refine mul_le_mul_of_nonneg_left ?_
          ((bayesianUniversalEnv M).probabilityReal_nonneg h (f h) e)
        exact mul_le_mul_of_nonneg_left (ih (h.extend (f h) e)) hγ
      calc (posteriorWeight M i h).toReal *
              ((M.env i).probabilityReal h (f h) e *
                (UAI.reward e +
                  γ * UAI.expectedReturn (M.env i) γ (UAI.Policy.ofStationary f) n
                    (h.extend (f h) e)))
          = ((posteriorWeight M i h).toReal * (M.env i).probabilityReal h (f h) e) *
              UAI.reward e +
            ((posteriorWeight M i h).toReal * (M.env i).probabilityReal h (f h) e) *
              (γ * UAI.expectedReturn (M.env i) γ (UAI.Policy.ofStationary f) n
                (h.extend (f h) e)) := by
            ring
        _ = ((posteriorWeight M i h).toReal * (M.env i).probabilityReal h (f h) e) *
              UAI.reward e +
            (bayesianUniversalEnv M).probabilityReal h (f h) e *
              (γ * ((posteriorWeight M i (h.extend (f h) e)).toReal *
                UAI.expectedReturn (M.env i) γ (UAI.Policy.ofStationary f) n
                  (h.extend (f h) e))) := by
            rw [← hbayes_real]
            ring
        _ ≤ (bayesianUniversalEnv M).probabilityReal h (f h) e * UAI.reward e +
            (bayesianUniversalEnv M).probabilityReal h (f h) e *
              (γ * UAI.expectedReturn (bayesianUniversalEnv M) γ (UAI.Policy.ofStationary f) n
                (h.extend (f h) e)) :=
            add_le_add hrew_le hcont_le
        _ = (bayesianUniversalEnv M).probabilityReal h (f h) e *
              (UAI.reward e +
                γ * UAI.expectedReturn (bayesianUniversalEnv M) γ (UAI.Policy.ofStationary f) n
                  (h.extend (f h) e)) := by
            ring

/-- **L2b (Track A)**: Single-environment Bayesian return lower bound: weighting `M.env i`'s
infinite-horizon return under stationary policy `f` by its posterior weight `w(i | h)` is at
most the infinite-horizon return under `bayesianUniversalEnv M`. -/
theorem posteriorWeight_mul_expectedReturnForever_le_bayesian
    {A E ι : Type*} [Fintype E] [UAI.HasReward E]
    (M : UAI.WeightedMixture A E ι) (i : ι) {γ : ℝ}
    (hb : UAI.RewardsInUnitInterval E) (hγ : 0 ≤ γ) (hγ1 : γ < 1)
    (f : UAI.History A E → A) (h : UAI.History A E) :
    (posteriorWeight M i h).toReal * UAI.expectedReturnForever (M.env i) γ f h ≤
      UAI.expectedReturnForever (bayesianUniversalEnv M) γ f h := by
  have ht_lhs :
      Tendsto (fun n : ℕ => (posteriorWeight M i h).toReal *
          UAI.expectedReturnSeq (M.env i) γ f h n)
        atTop (𝓝 ((posteriorWeight M i h).toReal * UAI.expectedReturnForever (M.env i) γ f h)) :=
    (UAI.tendsto_expectedReturnForever hb hγ hγ1 f h).const_mul (posteriorWeight M i h).toReal
  have ht_rhs :
      Tendsto (UAI.expectedReturnSeq (bayesianUniversalEnv M) γ f h)
        atTop (𝓝 (UAI.expectedReturnForever (bayesianUniversalEnv M) γ f h)) :=
    UAI.tendsto_expectedReturnForever hb hγ hγ1 f h
  exact le_of_tendsto_of_tendsto ht_lhs ht_rhs
    (Eventually.of_forall fun n =>
      posteriorWeight_mul_expectedReturn_le_bayesian M i hb hγ f n h)

end AixiDisjunctive.Wiki
