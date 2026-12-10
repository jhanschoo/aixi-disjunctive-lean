import AixiDisjunctive.Spec.Basic
import UAI.Returns.InfiniteHorizon

/-!
# Reusable Wiki Module: Minimal-Reward Value Collapse (`L1`)

Proves that under any environment `μ` satisfying `AlwaysMinimalReward μ`, every stationary
policy achieves expected return `0` at every reachable history (`chronMass μ h ≠ 0`), both at
every finite horizon and in the infinite-horizon limit.
-/

namespace AixiDisjunctive.Wiki

open scoped BigOperators

/-- Finite-horizon expected return vanishes at every reachable history under
`AlwaysMinimalReward μ`. -/
theorem expectedReturn_eq_zero_of_alwaysMinimalReward
    {A O R : Type*} [Fintype O] [Fintype R] [RewardAlphabet R]
    {μ : UAI.Environment A (O × R)} (hμ_min : AlwaysMinimalReward μ)
    (γ : ℝ) (f : UAI.History A (O × R) → A) :
    ∀ (n : ℕ) {h : UAI.History A (O × R)}, chronMass μ h ≠ 0 →
      UAI.expectedReturn μ γ (UAI.Policy.ofStationary f) n h = 0 := by
  intro n
  induction n with
  | zero =>
    intro h _
    simp
  | succ n ih =>
    intro h hh
    rw [UAI.expectedReturn_succ]
    refine Finset.sum_eq_zero fun e _ => ?_
    rcases e with ⟨o, r⟩
    by_cases hp : μ.probability h (f h) (o, r) = 0
    · simp [UAI.Environment.probabilityReal, hp]
    · have hh' : chronMass μ (h.extend (f h) (o, r)) ≠ 0 := by
        rw [chronMass_extend]
        exact mul_ne_zero hh hp
      have hval : RewardAlphabet.val r = 0 := by
        by_contra hr
        exact hh' (hμ_min h (f h) o r hr)
      simp [reward_prod_eq_val, hval, ih hh']

/-- Infinite-horizon expected return vanishes at every reachable history under
`AlwaysMinimalReward μ`. -/
theorem expectedReturnForever_eq_zero_of_alwaysMinimalReward
    {A O R : Type*} [Fintype O] [Fintype R] [RewardAlphabet R]
    {μ : UAI.Environment A (O × R)} (hμ_min : AlwaysMinimalReward μ)
    (γ : ℝ) (f : UAI.History A (O × R) → A)
    {h : UAI.History A (O × R)} (hh : chronMass μ h ≠ 0) :
    UAI.expectedReturnForever μ γ f h = 0 := by
  unfold UAI.expectedReturnForever UAI.expectedReturnSeq
  have hzero : (fun n => UAI.expectedReturn μ γ (UAI.Policy.ofStationary f) n h) =
      fun _ => (0 : ℝ) := by
    funext n
    exact expectedReturn_eq_zero_of_alwaysMinimalReward hμ_min γ f n hh
  rw [hzero]
  exact ciSup_const

end AixiDisjunctive.Wiki
