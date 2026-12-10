import AixiDisjunctive.Spec

/-!
# Challenge Specification

This file states the target theorem `AixiDisjunctive.aixi_minimal_reward_disjunctive_ae`,
formalizing Theorem `disjunctive sequence` of Leuenberger (2026):

> Under any safe, computable chronological environment `μ` whose reachable histories always yield
> minimal reward (`0`), any optimal policy `π^*_ξ` for Bayesian `AIξ_comp` (acting against the
> complexity-weighted Bayesian mixture over the extensional class of safe computable chronological
> environments) with discount factor `0 < γ < 1` generates a disjunctive infinite action sequence
> `μ^{π^*_ξ}`-almost surely.

This file is judged by `lake comparator --config comparator.json` against
`AixiDisjunctive.Solution`.
-/

namespace AixiDisjunctive

open MeasureTheory

/-- **Main Challenge Theorem** (Leuenberger 2026, Theorem `disjunctive sequence`):
If a safe environment `μ` with computable chronological mass (`IsComputableEnvironment μ`) always
returns minimal numerical reward on reachable histories (`AlwaysMinimalReward μ`), then every
deterministic optimal policy `π` for Bayesian `AIξ_comp` (with discount `0 < γ < 1`) generates a
disjunctive action sequence `μ^π`-almost surely. -/
theorem aixi_minimal_reward_disjunctive_ae
    {A O R : Type*}
    [Fintype A] [Nontrivial A] [DecidableEq A] [Primcodable A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [Fintype O] [Nonempty O] [Primcodable O]
    [MeasurableSpace O] [DiscreteMeasurableSpace O]
    [Fintype R] [Primcodable R]
    [MeasurableSpace R] [DiscreteMeasurableSpace R]
    [RewardAlphabet R]
    (U : Kolmogorov.Map) (hU : Kolmogorov.IsOptimalPrefixConditional U)
    (μ : UAI.Environment A (O × R))
    (hμ_safe : IsSafeEnvironment μ)
    (hμ_comp : IsComputableEnvironment μ)
    (hμ_min : AlwaysMinimalReward μ)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (π : UAI.History A (O × R) → A)
    (hπ : IsOptimalActionPolicy
      (bayesianUniversalEnv (compSafeMixture U hU.isPrefixDecompressor)) γ π) :
    ∀ᵐ ω ∂(trajectoryMeasure μ hμ_safe π),
      actionStream ω ∈ (disjunctiveOmegaLanguage A).toSet := by
  sorry

end AixiDisjunctive
