import UAI.UniversalPrior.Mixtures
import UAI.Agent.InfiniteHorizon

/-!
# Bayesian Universal Mixture Environment and Bayesian AIXI

`UAI.WeightedMixture.combine` in `uai-lean` forms a static convex combination of one-step
conditional probabilities `∑' i, w i * ν_i(e | h, a)` without updating weights `w(ν_i | h)` on
the interaction history `h`. For genuine Bayesian reinforcement learning (Solomonoff / AIXI),
the universal mixture `ξ` is the chronological mixture over history probabilities, whose
conditional probabilities are the ratio `ξ(h · ae) / ξ(h)` — equivalently, weighting each
environment `ν_i` by its Bayesian posterior `w(ν_i | h) = w_i · ν_i(h) / ξ(h)`.

This module defines:
* `chronMass ν h`: the chronological probability `ν(h)` of history `h` under `ν`;
* `mixtureChronMass M h`: the mixture history mass `ξ(h) = ∑' i, w_i · ν_i(h)`;
* `posteriorWeight M i h`: the Bayesian posterior weight `w(ν_i | h)`;
* `bayesianUniversalEnv M`: the proper chronological Bayesian mixture environment
  `ξ : Environment A E`;
* `bayesianAixiAction M γ` and `bayesianAixiPolicy M γ`: greedy unbounded-horizon policies
  acting against `bayesianUniversalEnv M`.
-/

namespace AixiDisjunctive

open scoped ENNReal BigOperators

section ChronologicalMass

variable {A E : Type*} [Fintype E]

/-- Auxiliary chronological probability mass starting from an already-accumulated prefix `acc`. -/
noncomputable def chronMassAux (ν : UAI.Environment A E) (acc : UAI.History A E) :
    UAI.History A E → ℝ≥0∞
  | [] => 1
  | (a, e) :: rest => ν.probability acc a e * chronMassAux ν (acc.extend a e) rest

/-- Chronological probability mass `ν(h)` of a finite interaction history `h`. -/
noncomputable def chronMass (ν : UAI.Environment A E) (h : UAI.History A E) : ℝ≥0∞ :=
  chronMassAux ν [] h

@[simp]
theorem chronMass_empty (ν : UAI.Environment A E) : chronMass ν [] = 1 := rfl

private theorem chronMassAux_append_singleton (ν : UAI.Environment A E)
    (acc rest : UAI.History A E) (a : A) (e : E) :
    chronMassAux ν acc (rest ++ [(a, e)]) =
      chronMassAux ν acc rest * ν.probability (acc ++ rest) a e := by
  induction rest generalizing acc with
  | nil =>
    simp [chronMassAux]
  | cons hd tl ih =>
    rcases hd with ⟨a', e'⟩
    simp only [List.cons_append, chronMassAux]
    rw [ih (acc.extend a' e'), UAI.History.extend, List.append_assoc, mul_assoc]
    rfl

/-- Chain rule for chronological history mass: `ν(h · ae) = ν(h) · ν(e | h, a)`. -/
@[simp]
theorem chronMass_extend (ν : UAI.Environment A E) (h : UAI.History A E) (a : A) (e : E) :
    chronMass ν (h.extend a e) = chronMass ν h * ν.probability h a e := by
  simpa [chronMass, UAI.History.extend] using chronMassAux_append_singleton ν [] h a e

/-- Chronological probability mass of any history is at most `1`. -/
theorem chronMass_le_one (ν : UAI.Environment A E) (h : UAI.History A E) :
    chronMass ν h ≤ 1 := by
  induction h using List.reverseRecOn with
  | nil => simp
  | append_singleton h ae ih =>
    rcases ae with ⟨a, e⟩
    have hext : h ++ [(a, e)] = UAI.History.extend h a e := rfl
    rw [hext, chronMass_extend]
    calc chronMass ν h * ν.probability h a e
        ≤ 1 * 1 := mul_le_mul' ih (ν.probability_le_one h a e)
      _ = 1 := one_mul 1

/-- Chronological probability mass is never `⊤`. -/
theorem chronMass_ne_top (ν : UAI.Environment A E) (h : UAI.History A E) :
    chronMass ν h ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (chronMass_le_one ν h)

end ChronologicalMass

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

/-- Greedy action taken by Bayesian AIXI (`AIξ`) with mixture `M` and discount `γ`. -/
noncomputable def bayesianAixiAction (M : UAI.WeightedMixture A E ι) (γ : ℝ) :
    UAI.History A E → A :=
  UAI.bestActionForever (bayesianUniversalEnv M) γ

/-- Stationary optimal policy of Bayesian AIXI (`AIξ`) with mixture `M` and discount `γ`. -/
noncomputable def bayesianAixiPolicy (M : UAI.WeightedMixture A E ι) (γ : ℝ) :
    UAI.Policy A E :=
  UAI.bestPolicyForever (bayesianUniversalEnv M) γ

end BayesianAIXI

end AixiDisjunctive
