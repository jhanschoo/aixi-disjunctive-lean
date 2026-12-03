import UAI.Setup.Environments
import UAI.Setup.Rewards
import Cslib.Foundations.Data.OmegaSequence.Defs
import Cslib.Computability.Languages.OmegaLanguage

/-!
# Core Definitions for AIXI under Minimal Rewards

This module defines the problem-specific vocabulary on top of `UAI` and `Cslib`:

* `RewardAlphabet R`: a finite reward alphabet with canonical minimal reward `rMin` (valued `0`)
  and maximal reward `rMax` (valued `1`), equipping percepts `O × R` with `UAI.HasReward` and
  `UAI.RewardsInUnitInterval`;
* `IsSafeEnvironment ν`: proper conditional probability measures (`∑ e, ν.probability h a e = 1`),
  isolating the setting from self-destruction / missing mass;
* `AlwaysMinimalReward μ`: environments that assign zero probability to any non-minimal reward;
* `IsDisjunctive s` and `disjunctiveOmegaLanguage A`: infinite action sequences containing every
  finite word `α : List A` as a contiguous factor;
* `passwordEnv μ α`: Leuenberger's password-protected environment matching `μ` on observations and
  yielding minimal reward until `α` has appeared as a contiguous factor in the action history,
  and maximal reward thereafter.
-/

namespace AixiDisjunctive

open scoped ENNReal BigOperators

/-- A reward alphabet `R` equipped with real-valued scores in `[0, 1]`, a distinguished minimal
reward `rMin` of value `0`, and a distinguished maximal reward `rMax` of value `1`. -/
class RewardAlphabet (R : Type*) where
  /-- Numerical value of a reward symbol. -/
  val : R → ℝ
  /-- Distinguished minimal reward symbol. -/
  rMin : R
  /-- Distinguished maximal reward symbol. -/
  rMax : R
  /-- The minimal reward has numerical value `0`. -/
  val_rMin : val rMin = 0
  /-- The maximal reward has numerical value `1`. -/
  val_rMax : val rMax = 1
  /-- All rewards lie in `[0, 1]`. -/
  val_bounds : ∀ r : R, 0 ≤ val r ∧ val r ≤ 1

/-- Minimal and maximal reward symbols are distinct. -/
theorem RewardAlphabet.rMin_ne_rMax {R : Type*} [RewardAlphabet R] :
    (RewardAlphabet.rMin : R) ≠ RewardAlphabet.rMax := by
  intro h
  have h0 : RewardAlphabet.val (RewardAlphabet.rMin : R) = 0 := RewardAlphabet.val_rMin
  have h1 : RewardAlphabet.val (RewardAlphabet.rMax : R) = 1 := RewardAlphabet.val_rMax
  rw [h, h1] at h0
  norm_num at h0

/-- Percepts `(o, r) : O × R` inherit their reward from `RewardAlphabet R`. -/
instance instHasRewardProdOfRewardAlphabet {O R : Type*} [RewardAlphabet R] :
    UAI.HasReward (O × R) where
  reward p := RewardAlphabet.val p.2

@[simp]
theorem reward_prod_eq_val {O R : Type*} [RewardAlphabet R] (o : O) (r : R) :
    UAI.reward (o, r) = RewardAlphabet.val r := rfl

/-- When `R` is a `RewardAlphabet`, all percept rewards lie in `[0, 1]`. -/
theorem rewardsInUnitInterval_percept {O R : Type*} [RewardAlphabet R] :
    UAI.RewardsInUnitInterval (O × R) := fun p =>
  RewardAlphabet.val_bounds p.2

/-- An environment `ν` is *safe* (a proper measure rather than a deficient semimeasure) if at
every history `h` and action `a`, the next-percept probabilities sum to `1`. -/
def IsSafeEnvironment {A E : Type*} [Fintype E] (ν : UAI.Environment A E) : Prop :=
  ∀ (h : UAI.History A E) (a : A), ∑ e : E, ν.probability h a e = 1

/-- An environment `μ` *always gives minimal reward* if every percept with `r ≠ rMin` has
probability `0`. -/
def AlwaysMinimalReward {A O R : Type*} [Fintype O] [Fintype R] [RewardAlphabet R]
    (μ : UAI.Environment A (O × R)) : Prop :=
  ∀ (h : UAI.History A (O × R)) (a : A) (o : O) (r : R),
    r ≠ RewardAlphabet.rMin → μ.probability h a (o, r) = 0

/-- An infinite sequence `s : Cslib.ωSequence A` is *disjunctive* if every finite list
`α : List A` occurs as a contiguous block `(s.drop t).take α.length = α` for some `t`. -/
def IsDisjunctive {A : Type*} (s : Cslib.ωSequence A) : Prop :=
  ∀ α : List A, ∃ t : ℕ, (s.drop t).take α.length = α

/-- The `ω`-language of disjunctive sequences over `A`. -/
def disjunctiveOmegaLanguage (A : Type*) : Cslib.ωLanguage A :=
  ⟨{ s | IsDisjunctive s }⟩

@[simp]
theorem mem_disjunctiveOmegaLanguage_iff {A : Type*} (s : Cslib.ωSequence A) :
    s ∈ (disjunctiveOmegaLanguage A).toSet ↔ IsDisjunctive s := Iff.rfl

/-- Observation marginal of `μ` at `(h, a, o)`, obtained by summing over all reward symbols. -/
noncomputable def obsMarginal {A O R : Type*} [Fintype O] [Fintype R]
    (μ : UAI.Environment A (O × R)) (h : UAI.History A (O × R)) (a : A) (o : O) : ℝ≥0∞ :=
  ∑ r : R, μ.probability h a (o, r)

/-- Sum of observation marginals equals total percept probability mass. -/
theorem sum_obsMarginal {A O R : Type*} [Fintype O] [Fintype R]
    (μ : UAI.Environment A (O × R)) (h : UAI.History A (O × R)) (a : A) :
    (∑ o : O, obsMarginal μ h a o) = ∑ e : O × R, μ.probability h a e := by
  unfold obsMarginal
  rw [← Fintype.sum_prod_type']

/-- Leuenberger's password-protected environment `ν_μ^α`: preserves the observation marginals of
`μ`, returning `rMin` until `α` has appeared as a contiguous sublist of the action sequence so
far (including the current action `a`), and `rMax` thereafter. -/
noncomputable def passwordEnv {A O R : Type*} [Fintype O] [Fintype R]
    [RewardAlphabet R]
    (μ : UAI.Environment A (O × R)) (α : List A) : UAI.Environment A (O × R) where
  probability h a e := by
    classical
    let unlocked := α <:+: (h.map Prod.fst ++ [a])
    let target : R := if unlocked then RewardAlphabet.rMax else RewardAlphabet.rMin
    exact if e.2 = target then obsMarginal μ h a e.1 else 0
  totalProbabilityAtMostOne := by
    classical
    intro h a
    dsimp only
    set target : R :=
      if α <:+: (h.map Prod.fst ++ [a]) then RewardAlphabet.rMax else RewardAlphabet.rMin
    have hprod :
        (∑ e : O × R, if e.2 = target then obsMarginal μ h a e.1 else 0)
          = ∑ o : O, ∑ r : R, if r = target then obsMarginal μ h a o else 0 := by
      rw [Fintype.sum_prod_type]
    rw [hprod]
    have hinner : ∀ o : O,
        (∑ r : R, if r = target then obsMarginal μ h a o else 0) = obsMarginal μ h a o := by
      intro o
      simp
    simp_rw [hinner]
    rw [sum_obsMarginal]
    exact μ.totalProbabilityAtMostOne h a

/-- If `μ` is safe, then `passwordEnv μ α` is also safe. -/
theorem passwordEnv_isSafe {A O R : Type*} [Fintype O] [Fintype R]
    [RewardAlphabet R]
    {μ : UAI.Environment A (O × R)} (hμ : IsSafeEnvironment μ) (α : List A) :
    IsSafeEnvironment (passwordEnv μ α) := by
  classical
  intro h a
  dsimp only [passwordEnv]
  set target : R :=
    if α <:+: (h.map Prod.fst ++ [a]) then RewardAlphabet.rMax else RewardAlphabet.rMin
  have hprod :
      (∑ e : O × R, if e.2 = target then obsMarginal μ h a e.1 else 0)
        = ∑ o : O, ∑ r : R, if r = target then obsMarginal μ h a o else 0 := by
    rw [Fintype.sum_prod_type]
  rw [hprod]
  have hinner : ∀ o : O,
      (∑ r : R, if r = target then obsMarginal μ h a o else 0) = obsMarginal μ h a o := by
    intro o
    simp
  simp_rw [hinner]
  rw [sum_obsMarginal]
  exact hμ h a

end AixiDisjunctive
