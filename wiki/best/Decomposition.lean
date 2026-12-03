import AixiDisjunctive.Spec
import UAI.Returns.InfiniteHorizon

/-!
# Modular Proof Decomposition (`L1`–`L7`)

This file decomposes `AixiDisjunctive.aixi_minimal_reward_disjunctive_ae` into seven lemmas
mirroring Section 5 of Leuenberger (2026), split across two parallel research tracks:

* **Track A (Measure Theory, Value Convergence & Bayesian Posteriors)**:
  * `L1_minimal_return_eq_zero` (**PROVED**) — minimal-reward environments give value `0`;
  * `L2_greedy_attains_bestReturnForever` — stationary greedy policy attains `bestReturnForever`;
  * `L2b_bayesian_return_lower_bound` — single-term posterior lower bound on
    `expectedReturnForever`;
  * `L3_optimal_return_lower_bound` (**PROVED from L2 & L2b**) — `w(ν|h) · V^*_ν(h) ≤ V^*_ξ(h)`;
  * `L4_aixi_return_tendsto_zero_ae` — `V^*_ξ(h_{<t}) → 0` `μ^f`-a.e. (Leike Cor. 4.20);
  * `L5_true_env_posterior_pos_ae` — `w(μ | h_{<t})` stays bounded above `0` `μ^f`-a.e.
* **Track B (Computability & Password-Protected Environments)**:
  * `L6_password_env_valid_and_agrees` — `passwordEnv μ α` is computable and matches `μ` on
    prefix mass whenever `α` has not appeared;
  * `L7_password_env_bestReturn_pos` — optimal value of `passwordEnv μ α` is at least
    `γ^(α.length - 1) / (1 - γ)` whenever `α ≠ []`.

Note: `L1` is also archived as a standalone verified module in `wiki/lean/MinimalValue.lean`.
-/

namespace AixiDisjunctive

open MeasureTheory Filter Topology
open scoped ENNReal BigOperators

section MinimalValue

/-- **L1 (Verified)**: Finite-horizon expected return vanishes under `AlwaysMinimalReward μ`. -/
theorem L1_expectedReturn_eq_zero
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

/-- **L1 (Verified)**: Infinite-horizon expected return vanishes under `AlwaysMinimalReward μ`. -/
theorem L1_minimal_return_eq_zero
    {A O R : Type*} [Fintype O] [Fintype R] [RewardAlphabet R]
    {μ : UAI.Environment A (O × R)} (hμ_min : AlwaysMinimalReward μ)
    (γ : ℝ) (f : UAI.History A (O × R) → A) (h : UAI.History A (O × R)) :
    UAI.expectedReturnForever μ γ f h = 0 := by
  unfold UAI.expectedReturnForever UAI.expectedReturnSeq
  have hzero : (fun n => UAI.expectedReturn μ γ (UAI.Policy.ofStationary f) n h) =
      fun _ => (0 : ℝ) := by
    funext n
    exact L1_expectedReturn_eq_zero hμ_min γ f n h
  rw [hzero]
  exact ciSup_const

end MinimalValue

section TrackA

/-- **L2 (Track A)**: The greedy stationary policy `UAI.bestActionForever ν γ` attains
`UAI.bestReturnForever ν γ h`. -/
theorem L2_greedy_attains_bestReturnForever
    {A E : Type*} [Fintype A] [Nonempty A] [Fintype E] [UAI.HasReward E]
    (ν : UAI.Environment A E) {γ : ℝ}
    (hb : UAI.RewardsInUnitInterval E) (hγ : 0 ≤ γ) (hγ1 : γ < 1)
    (h : UAI.History A E) :
    UAI.expectedReturnForever ν γ (UAI.bestActionForever ν γ) h =
      UAI.bestReturnForever ν γ h := by
  sorry

/-- **L2b (Track A)**: Single-environment Bayesian return lower bound: weighting `M.env i`'s
infinite-horizon return under stationary policy `f` by its posterior weight `w(i | h)` is at
most the infinite-horizon return under `bayesianUniversalEnv M`. -/
theorem L2b_bayesian_return_lower_bound
    {A E ι : Type*} [Fintype E] [UAI.HasReward E]
    (M : UAI.WeightedMixture A E ι) (i : ι) {γ : ℝ}
    (hb : UAI.RewardsInUnitInterval E) (hγ : 0 ≤ γ) (hγ1 : γ < 1)
    (f : UAI.History A E → A) (h : UAI.History A E) :
    (posteriorWeight M i h).toReal * UAI.expectedReturnForever (M.env i) γ f h ≤
      UAI.expectedReturnForever (bayesianUniversalEnv M) γ f h := by
  sorry

/-- **L3 (Verified from L2 & L2b)**: Inequality between optimal values of `ξ` and any component
`M.env i` (Leuenberger 2026, Theorem `optimal values inequality xi nu my theorem`, simplified
with `r_min = 0`). -/
theorem L3_optimal_return_lower_bound
    {A E ι : Type*} [Fintype A] [Nonempty A] [Fintype E] [UAI.HasReward E]
    (M : UAI.WeightedMixture A E ι) (i : ι) {γ : ℝ}
    (hb : UAI.RewardsInUnitInterval E) (hγ : 0 ≤ γ) (hγ1 : γ < 1)
    (h : UAI.History A E) :
    (posteriorWeight M i h).toReal * UAI.bestReturnForever (M.env i) γ h ≤
      UAI.bestReturnForever (bayesianUniversalEnv M) γ h := by
  let f : UAI.History A E → A := UAI.bestActionForever (M.env i) γ
  calc (posteriorWeight M i h).toReal * UAI.bestReturnForever (M.env i) γ h
      = (posteriorWeight M i h).toReal * UAI.expectedReturnForever (M.env i) γ f h := by
        rw [L2_greedy_attains_bestReturnForever (M.env i) hb hγ hγ1 h]
    _ ≤ UAI.expectedReturnForever (bayesianUniversalEnv M) γ f h :=
        L2b_bayesian_return_lower_bound M i hb hγ hγ1 f h
    _ ≤ UAI.bestReturnForever (bayesianUniversalEnv M) γ h :=
        UAI.expectedReturnForever_le_bestReturnForever hb hγ hγ1 f h

/-- **L4 (Track A)**: Along trajectories generated by `μ` and Bayesian `AIξ`, `V^*_ξ(h_{<t})`
converges to `0` almost surely (Leike 2016 Corollary 4.20 + `L1_minimal_return_eq_zero`). -/
theorem L4_aixi_return_tendsto_zero_ae
    {A O R : Type}
    [Fintype A] [Nonempty A] [DecidableEq A] [Primcodable A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [Fintype O] [Primcodable O]
    [MeasurableSpace O] [DiscreteMeasurableSpace O]
    [Fintype R] [Primcodable R]
    [MeasurableSpace R] [DiscreteMeasurableSpace R]
    [RewardAlphabet R]
    (U : Kolmogorov.Map) (hU : Kolmogorov.IsOptimalPrefixConditional U)
    (μ : UAI.Environment A (O × R))
    (hμ_safe : IsSafeEnvironment μ)
    (hμ_comp : IsComputableEnvironment μ)
    (hμ_min : AlwaysMinimalReward μ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∀ᵐ ω ∂(trajectoryMeasure μ hμ_safe
        (bayesianAixiAction (compSafeMixture U hU.isPrefixDecompressor) γ)),
      Tendsto
        (fun t => UAI.bestReturnForever
          (bayesianUniversalEnv (compSafeMixture U hU.isPrefixDecompressor))
          γ (prefixHistory ω t))
        atTop (𝓝 0) := by
  sorry

/-- **L5 (Track A)**: Along trajectories of a safe computable environment `μ`, the Bayesian
posterior weight of `μ` remains bounded away from `0` almost surely. -/
theorem L5_true_env_posterior_pos_ae
    {A O R : Type}
    [Fintype A] [Nonempty A] [DecidableEq A] [Primcodable A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [Fintype O] [Primcodable O]
    [MeasurableSpace O] [DiscreteMeasurableSpace O]
    [Fintype R] [Primcodable R]
    [MeasurableSpace R] [DiscreteMeasurableSpace R]
    [RewardAlphabet R]
    (U : Kolmogorov.Map) (hU : Kolmogorov.IsOptimalPrefixConditional U)
    (μ : UAI.Environment A (O × R))
    (hμ_safe : IsSafeEnvironment μ)
    (hμ_comp : IsComputableEnvironment μ)
    (f : UAI.History A (O × R) → A) :
    ∀ᵐ ω ∂(trajectoryMeasure μ hμ_safe f),
      ∃ c : ℝ, 0 < c ∧ ∀ t : ℕ,
        ENNReal.ofReal c ≤
          posteriorWeight (compSafeMixture U hU.isPrefixDecompressor)
            ⟨μ, hμ_safe, hμ_comp⟩ (prefixHistory ω t) := by
  sorry

end TrackA

section TrackB

/-- **L6 (Track B)**: For any computable safe environment `μ` yielding minimal reward and any
finite action string `α : List A`, the password-protected environment `passwordEnv μ α` is
computable; moreover, along any trajectory `ω` whose action stream never contains `α`, the
chronological mass of `passwordEnv μ α` equals that of `μ` at every prefix `prefixHistory ω t`. -/
theorem L6_password_env_valid_and_agrees
    {A O R : Type*}
    [Primcodable A]
    [Fintype O] [Primcodable O]
    [Fintype R] [Primcodable R]
    [RewardAlphabet R]
    (μ : UAI.Environment A (O × R))
    (hμ_comp : IsComputableEnvironment μ)
    (hμ_min : AlwaysMinimalReward μ)
    (α : List A) :
    IsComputableEnvironment (passwordEnv μ α) ∧
      ∀ (ω : ℕ → A × (O × R)),
        (∀ t : ℕ, ((actionStream ω).drop t).take α.length ≠ α) →
        ∀ t : ℕ, chronMass (passwordEnv μ α) (prefixHistory ω t) =
          chronMass μ (prefixHistory ω t) := by
  sorry

/-- **L7 (Track B)**: Whenever `μ` is safe and `α ≠ []`, the optimal infinite-horizon return of
`passwordEnv μ α` from any history `h` is at least `γ ^ (α.length - 1) / (1 - γ) > 0`. -/
theorem L7_password_env_bestReturn_pos
    {A O R : Type*}
    [Fintype A] [Nonempty A] [Fintype O] [Fintype R] [RewardAlphabet R]
    (μ : UAI.Environment A (O × R)) (hμ_safe : IsSafeEnvironment μ)
    (α : List A) (hα : α ≠ [])
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (h : UAI.History A (O × R)) :
    γ ^ (α.length - 1) / (1 - γ) ≤ UAI.bestReturnForever (passwordEnv μ α) γ h := by
  sorry

end TrackB

end AixiDisjunctive
