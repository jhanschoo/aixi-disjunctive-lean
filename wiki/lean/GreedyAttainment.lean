import AixiDisjunctive.Spec.BayesianAIXI
import UAI.Optimality.InfiniteHorizon

/-!
# Reusable Wiki Module: Greedy Policy Attainment of Infinite-Horizon Optimal Value (`L2`)

Proves that any deterministic stationary policy `f : UAI.History A E → A` satisfying
`IsOptimalActionPolicy ν γ f` (`returnOfActionForever ν γ h (f h) = bestReturnForever ν γ h` at
all histories `h`) attains the unbounded-horizon optimal value:
`expectedReturnForever ν γ f h = bestReturnForever ν γ h`.

We first prove the quantitative finite-horizon truncation bound
`bestReturnForever ν γ h ≤ expectedReturn ν γ (Policy.ofStationary f) n h + γ ^ n * maxPossibleReturn γ`
by induction on `n`, and then pass to the `n → ∞` limit for `0 ≤ γ < 1`.
-/

namespace AixiDisjunctive.Wiki

open Filter Topology
open scoped BigOperators

/-- Quantitative finite-horizon truncation upper bound for any stationary policy satisfying
`IsOptimalActionPolicy ν γ f`. -/
theorem bestReturnForever_le_expectedReturn_add_error
    {A E : Type*} [Fintype A] [Nonempty A] [Fintype E] [UAI.HasReward E]
    (ν : UAI.Environment A E) {γ : ℝ}
    (hb : UAI.RewardsInUnitInterval E) (hγ : 0 ≤ γ) (hγ1 : γ < 1)
    {f : UAI.History A E → A} (hf : IsOptimalActionPolicy ν γ f) :
    ∀ (n : ℕ) (h : UAI.History A E),
      UAI.bestReturnForever ν γ h ≤
        UAI.expectedReturn ν γ (UAI.Policy.ofStationary f) n h +
          γ ^ n * UAI.maxPossibleReturn γ := by
  have hmax_nonneg : 0 ≤ UAI.maxPossibleReturn γ := by
    unfold UAI.maxPossibleReturn
    exact inv_nonneg.mpr (by linarith)
  intro n
  induction n with
  | zero =>
    intro h
    simp only [UAI.expectedReturn_zero, pow_zero, one_mul, zero_add]
    exact UAI.bestReturnForever_le_maxPossible hb hγ hγ1 h
  | succ n ih =>
    intro h
    rw [← hf h]
    unfold UAI.returnOfActionForever
    have hterm : ∀ e ∈ (Finset.univ : Finset E),
        ν.probabilityReal h (f h) e *
            (UAI.reward e + γ * UAI.bestReturnForever ν γ (h.extend (f h) e)) ≤
          ν.probabilityReal h (f h) e *
            (UAI.reward e +
              γ * UAI.expectedReturn ν γ (UAI.Policy.ofStationary f) n (h.extend (f h) e)) +
          ν.probabilityReal h (f h) e * (γ ^ (n + 1) * UAI.maxPossibleReturn γ) := by
      intro e _
      have hstep : γ * UAI.bestReturnForever ν γ (h.extend (f h) e) ≤
          γ * (UAI.expectedReturn ν γ (UAI.Policy.ofStationary f) n (h.extend (f h) e) +
            γ ^ n * UAI.maxPossibleReturn γ) :=
        mul_le_mul_of_nonneg_left (ih (h.extend (f h) e)) hγ
      have hrew :
          ν.probabilityReal h (f h) e *
              (UAI.reward e +
                γ * (UAI.expectedReturn ν γ (UAI.Policy.ofStationary f) n (h.extend (f h) e) +
                  γ ^ n * UAI.maxPossibleReturn γ)) =
            ν.probabilityReal h (f h) e *
              (UAI.reward e +
                γ * UAI.expectedReturn ν γ (UAI.Policy.ofStationary f) n (h.extend (f h) e)) +
            ν.probabilityReal h (f h) e * (γ ^ (n + 1) * UAI.maxPossibleReturn γ) := by
        rw [pow_succ']
        ring
      rw [← hrew]
      refine mul_le_mul_of_nonneg_left ?_ (ν.probabilityReal_nonneg h (f h) e)
      linarith
    have herr_nonneg : 0 ≤ γ ^ (n + 1) * UAI.maxPossibleReturn γ :=
      mul_nonneg (pow_nonneg hγ (n + 1)) hmax_nonneg
    calc ∑ e : E, ν.probabilityReal h (f h) e *
            (UAI.reward e + γ * UAI.bestReturnForever ν γ (h.extend (f h) e))
        ≤ ∑ e : E,
            (ν.probabilityReal h (f h) e *
              (UAI.reward e +
                γ * UAI.expectedReturn ν γ (UAI.Policy.ofStationary f) n (h.extend (f h) e)) +
            ν.probabilityReal h (f h) e * (γ ^ (n + 1) * UAI.maxPossibleReturn γ)) :=
          Finset.sum_le_sum hterm
      _ = (∑ e : E, ν.probabilityReal h (f h) e *
              (UAI.reward e +
                γ * UAI.expectedReturn ν γ (UAI.Policy.ofStationary f) n (h.extend (f h) e))) +
            (∑ e : E, ν.probabilityReal h (f h) e) * (γ ^ (n + 1) * UAI.maxPossibleReturn γ) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = UAI.expectedReturn ν γ (UAI.Policy.ofStationary f) (n + 1) h +
            (∑ e : E, ν.probabilityReal h (f h) e) * (γ ^ (n + 1) * UAI.maxPossibleReturn γ) := by
          rw [UAI.expectedReturn_succ]
          rfl
      _ ≤ UAI.expectedReturn ν γ (UAI.Policy.ofStationary f) (n + 1) h +
            1 * (γ ^ (n + 1) * UAI.maxPossibleReturn γ) := by
          gcongr
          exact ν.sum_probabilityReal_le_one h (f h)
      _ = UAI.expectedReturn ν γ (UAI.Policy.ofStationary f) (n + 1) h +
            γ ^ (n + 1) * UAI.maxPossibleReturn γ := by
          rw [one_mul]

/-- **L2 (Track A)**: Any deterministic policy `f` satisfying `IsOptimalActionPolicy ν γ f`
attains `UAI.bestReturnForever ν γ h`. -/
theorem expectedReturnForever_eq_bestReturnForever_of_isOptimalActionPolicy
    {A E : Type*} [Fintype A] [Nonempty A] [Fintype E] [UAI.HasReward E]
    (ν : UAI.Environment A E) {γ : ℝ}
    (hb : UAI.RewardsInUnitInterval E) (hγ : 0 ≤ γ) (hγ1 : γ < 1)
    {f : UAI.History A E → A} (hf : IsOptimalActionPolicy ν γ f)
    (h : UAI.History A E) :
    UAI.expectedReturnForever ν γ f h = UAI.bestReturnForever ν γ h := by
  refine le_antisymm (UAI.expectedReturnForever_le_bestReturnForever hb hγ hγ1 f h) ?_
  have ht_ret : Tendsto (UAI.expectedReturnSeq ν γ f h) atTop
      (𝓝 (UAI.expectedReturnForever ν γ f h)) :=
    UAI.tendsto_expectedReturnForever hb hγ hγ1 f h
  have ht_err : Tendsto (fun n : ℕ => γ ^ n * UAI.maxPossibleReturn γ) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hγ hγ1).mul_const (UAI.maxPossibleReturn γ)
  have ht_sum : Tendsto
      (fun n : ℕ => UAI.expectedReturn ν γ (UAI.Policy.ofStationary f) n h +
        γ ^ n * UAI.maxPossibleReturn γ)
      atTop (𝓝 (UAI.expectedReturnForever ν γ f h)) := by
    simpa only [UAI.expectedReturnSeq, add_zero] using ht_ret.add ht_err
  exact le_of_tendsto_of_tendsto tendsto_const_nhds ht_sum
    (Eventually.of_forall fun n =>
      bestReturnForever_le_expectedReturn_add_error ν hb hγ hγ1 hf n h)

end AixiDisjunctive.Wiki
