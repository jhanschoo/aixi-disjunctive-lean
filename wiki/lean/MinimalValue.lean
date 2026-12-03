import AixiDisjunctive.Spec.Basic
import UAI.Returns.InfiniteHorizon

/-!
# Reusable Wiki Module: Minimal-Reward Value Collapse (`L1`)

Proves that under any environment `μ` satisfying `AlwaysMinimalReward μ`, every stationary
policy achieves expected return `0` at every finite horizon and in the infinite-horizon limit.
-/

namespace AixiDisjunctive.Wiki

open scoped BigOperators

/-- Finite-horizon expected return vanishes under `AlwaysMinimalReward μ`. -/
theorem expectedReturn_eq_zero_of_alwaysMinimalReward
    {A O R : Type*} [Fintype O] [Fintype R] [RewardAlphabet R]
    {μ : UAI.Environment A (O × R)} (hμ_min : AlwaysMinimalReward μ)
    (γ : ℝ) (f : UAI.History A (O × R) → A) :
    ∀ (n : ℕ) (h : UAI.History A (O × R)),
      UAI.expectedReturn μ γ (UAI.Policy.ofStationary f) n h = 0 := by
  intro n
  induction n with
  | zero =>
    intro h
    simp
  | succ n ih =>
    intro h
    rw [UAI.expectedReturn_succ]
    refine Finset.sum_eq_zero fun e _ => ?_
    rcases e with ⟨o, r⟩
    by_cases hr : r = RewardAlphabet.rMin
    · subst hr
      simp [reward_prod_eq_val, RewardAlphabet.val_rMin, ih _]
    · have hprob : μ.probability h (f h) (o, r) = 0 := hμ_min h (f h) o r hr
      simp [UAI.Environment.probabilityReal, hprob]

/-- Infinite-horizon expected return vanishes under `AlwaysMinimalReward μ`. -/
theorem expectedReturnForever_eq_zero_of_alwaysMinimalReward
    {A O R : Type*} [Fintype O] [Fintype R] [RewardAlphabet R]
    {μ : UAI.Environment A (O × R)} (hμ_min : AlwaysMinimalReward μ)
    (γ : ℝ) (f : UAI.History A (O × R) → A) (h : UAI.History A (O × R)) :
    UAI.expectedReturnForever μ γ f h = 0 := by
  unfold UAI.expectedReturnForever UAI.expectedReturnSeq
  have hzero : (fun n => UAI.expectedReturn μ γ (UAI.Policy.ofStationary f) n h) =
      fun _ => (0 : ℝ) := by
    funext n
    exact expectedReturn_eq_zero_of_alwaysMinimalReward hμ_min γ f n h
  rw [hzero]
  exact ciSup_const

end AixiDisjunctive.Wiki
