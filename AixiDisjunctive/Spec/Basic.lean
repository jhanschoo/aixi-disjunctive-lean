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
* `chronMass ν h`: the chronological probability `ν(h)` of finite interaction history `h` under `ν`;
* `AlwaysMinimalReward μ`: environments whose reachable histories only ever emit minimal numerical
  reward (`RewardAlphabet.val r = 0`);
* `IsDisjunctive s` and `disjunctiveOmegaLanguage A`: infinite action sequences containing every
  finite word `α : List A` as a contiguous factor.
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

/-- An environment `μ` *always gives minimal reward* if every reachable percept has numerical
reward `0` (i.e. extending any history `h` by `(a, (o, r))` with `RewardAlphabet.val r ≠ 0` has
chronological probability mass `0`). -/
def AlwaysMinimalReward {A O R : Type*} [Fintype O] [Fintype R] [RewardAlphabet R]
    (μ : UAI.Environment A (O × R)) : Prop :=
  ∀ (h : UAI.History A (O × R)) (a : A) (o : O) (r : R),
    RewardAlphabet.val r ≠ 0 → chronMass μ (h.extend a (o, r)) = 0

/-- At any reachable history (`chronMass μ h ≠ 0`), an `AlwaysMinimalReward` environment assigns
probability `0` to every percept with non-zero numerical reward. -/
theorem AlwaysMinimalReward.probability_eq_zero_of_chronMass_ne_zero
    {A O R : Type*} [Fintype O] [Fintype R] [RewardAlphabet R]
    {μ : UAI.Environment A (O × R)} (hμ_min : AlwaysMinimalReward μ)
    {h : UAI.History A (O × R)} (hh : chronMass μ h ≠ 0)
    (a : A) (o : O) {r : R} (hr : RewardAlphabet.val r ≠ 0) :
    μ.probability h a (o, r) = 0 := by
  have h0 := hμ_min h a o r hr
  rw [chronMass_extend] at h0
  exact (mul_eq_zero.mp h0).resolve_left hh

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

end AixiDisjunctive
