import AixiDisjunctive.Spec.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Encodable.Basic

/-!
# Specification Audit — `AixiDisjunctive.Spec.Basic`

Adversarial audit of `AixiDisjunctive/Spec/Basic.lean` against
`docs/reference/leuenberger_2026_main.tex`:

1. **Concrete `RewardAlphabet` witnesses**:
   - Binary `RewardAlphabet Bool` (`false ↦ 0`, `true ↦ 1`);
   - Interior-valued `RewardAlphabet (Fin 3)` (`0 ↦ 0`, `1 ↦ 1/2`, `2 ↦ 1`);
   - Degenerate multi-minimal `MultiMinR` (`0 ↦ 0`, `1 ↦ 0`, `2 ↦ 1`, `rMin = 0`, `rMax = 2`) and
     a deterministic safe environment `μ_altMin` emitting `((), 1)` (`1 ≠ rMin`), proving
     `IsSafeEnvironment μ_altMin ∧ AlwaysMinimalReward μ_altMin ∧ ∀ h a, μ_altMin.probability h a ((), rMin) = 0`.
2. **Chronological reachability invariance of `AlwaysMinimalReward`**:
   - Environment `μ_unreach` emitting `rMax` (`val = 1`) on an unreachable zero-mass history still
     satisfies `AlwaysMinimalReward μ_unreach` while refuting naive pointwise zero-probability.
3. **`IsSafeEnvironment` properties & Paper Def. 6 / Def. 14 comparison**:
   - `isSafeEnvironment_nonempty_percept` & vacuity under `IsEmpty O` (justifying `[Nonempty O]`);
   - `chronMass_sum_fixed_actions_eq_one` vs. `chronMass_sum_all_histories_eq_card_pow` and
     `chronMass_sum_len_one_ne_one` (exposing Paper lines 809 & 1320's unconditioned sum typo
     `∑_{h_{1:t}} ν(h_{1:t}) = 1`);
   - `ν_leaky`: environment summing to `1` over all fixed action sequences yet `¬ IsSafeEnvironment ν_leaky`.
4. **`IsDisjunctive` & `disjunctiveOmegaLanguage` edge cases**:
   - `isDisjunctive_of_subsingleton` (justifying `[Nontrivial A]` in `Challenge.lean`);
   - `not_isDisjunctive_const` (no constant sequence is disjunctive when `[Nontrivial A]`);
   - `exists_disjunctive_bool` (explicit constructive disjunctive `ωSequence Bool`).
-/

namespace AixiDisjunctive.SpecAudit

open scoped ENNReal BigOperators

/-! ## 1. Concrete `RewardAlphabet` Witnesses -/

/-- Canonical binary `RewardAlphabet` on `Bool`: `false ↦ 0`, `true ↦ 1`. -/
instance instRewardAlphabetBool : RewardAlphabet Bool where
  val b := if b then 1 else 0
  rMin := false
  rMax := true
  val_rMin := by simp
  val_rMax := by simp
  val_bounds b := by cases b <;> simp

/-- Three-element `RewardAlphabet` on `Fin 3` with a strict interior reward (`1 ↦ 1/2`). -/
noncomputable instance instRewardAlphabetFin3 : RewardAlphabet (Fin 3) where
  val i := match i.1 with
    | 0 => 0
    | 1 => 1 / 2
    | _ => 1
  rMin := 0
  rMax := 2
  val_rMin := by simp
  val_rMax := by simp
  val_bounds i := by
    fin_cases i <;> norm_num

/-- `instRewardAlphabetFin3` genuinely attains a reward strictly inside `(0, 1)`. -/
theorem interiorRewardAlphabetFin3_has_strict_interior :
    ∃ r : Fin 3,
      0 < RewardAlphabet.val r ∧
      RewardAlphabet.val r < 1 := by
  refine ⟨1, ?_, ?_⟩ <;> norm_num [RewardAlphabet.val]

/-- Three-symbol reward alphabet with *two distinct* minimal-value symbols (`r0 ↦ 0` and
`altZero ↦ 0`), distinguished `rMin = r0`, and `rMax = r1 ↦ 1`. -/
inductive MultiMinR : Type
  | r0 : MultiMinR
  | altZero : MultiMinR
  | r1 : MultiMinR
  deriving DecidableEq

instance : Fintype MultiMinR where
  elems := {.r0, .altZero, .r1}
  complete x := by cases x <;> decide

instance instRewardAlphabetMultiMinR : RewardAlphabet MultiMinR where
  val
    | .r0 => 0
    | .altZero => 0
    | .r1 => 1
  rMin := .r0
  rMax := .r1
  val_rMin := by simp
  val_rMax := by simp
  val_bounds r := by
    cases r <;> simp

/-- Deterministic environment on `MultiMinR` that always emits `((), altZero)` where
`altZero ≠ RewardAlphabet.rMin` yet `RewardAlphabet.val altZero = 0`. -/
noncomputable def μ_altMin : UAI.Environment Bool (Unit × MultiMinR) where
  probability _ _ p := if p = ((), MultiMinR.altZero) then 1 else 0
  totalProbabilityAtMostOne _ _ := by
    simp [Finset.sum_ite_eq']

/-- `μ_altMin` is safe and satisfies `AlwaysMinimalReward` even though it assigns probability `0`
to the distinguished symbol `RewardAlphabet.rMin` everywhere. This confirms that
`AlwaysMinimalReward` tests numerical `RewardAlphabet.val r ≠ 0` rather than syntactic `r ≠ rMin`,
and explains why pre-unlock `passwordEnv μ α` must preserve `μ` rather than forcing `rMin`. -/
theorem μ_altMin_safe_minimal_and_avoids_rMin :
    MultiMinR.altZero ≠ (RewardAlphabet.rMin : MultiMinR) ∧
      IsSafeEnvironment μ_altMin ∧
      AlwaysMinimalReward μ_altMin ∧
      ∀ (h : UAI.History Bool (Unit × MultiMinR)) (a : Bool),
        μ_altMin.probability h a ((), RewardAlphabet.rMin) = 0 := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro h a
    simp [μ_altMin, Finset.sum_ite_eq']
  · intro h a o r hr
    rw [chronMass_extend]
    have hne : r ≠ MultiMinR.altZero := by
      intro heq
      subst heq
      exact hr (by simp [RewardAlphabet.val])
    have hp : μ_altMin.probability h a (o, r) = 0 := by
      simp [μ_altMin, hne]
    simp [hp]
  · intro h a
    have hne : (RewardAlphabet.rMin : MultiMinR) ≠ MultiMinR.altZero := by decide
    simp [μ_altMin, hne]

/-! ## 2. Chronological Reachability Invariance of `AlwaysMinimalReward` -/

/-- Unreachable 1-step history where `((), true)` (`rMax`) was supposedly emitted at step 0. -/
def unreachableMaxHist : UAI.History Bool (Unit × Bool) :=
  [(false, ((), true))]

/-- Safe environment that emits `((), false)` (`val = 0`) at all histories except the unreachable
history `unreachableMaxHist`, where it emits `((), true)` (`val = 1`). -/
noncomputable def μ_unreach : UAI.Environment Bool (Unit × Bool) where
  probability h _ p :=
    if h = unreachableMaxHist then
      if p = ((), true) then 1 else 0
    else
      if p = ((), false) then 1 else 0
  totalProbabilityAtMostOne h _ := by
    by_cases hh : h = unreachableMaxHist <;> simp [hh, Finset.sum_ite_eq']

theorem μ_unreach_isSafe : IsSafeEnvironment μ_unreach := by
  intro h a
  by_cases hh : h = unreachableMaxHist <;> simp [μ_unreach, hh, Finset.sum_ite_eq']

theorem chronMass_μ_unreach_unreachableMaxHist :
    chronMass μ_unreach unreachableMaxHist = 0 := by
  have hext : unreachableMaxHist =
      UAI.History.extend ([] : UAI.History Bool (Unit × Bool)) false ((), true) := rfl
  rw [hext, chronMass_extend]
  have hne : ([] : UAI.History Bool (Unit × Bool)) ≠ unreachableMaxHist := by decide
  simp [μ_unreach, hne]

/-- `μ_unreach` satisfies `AlwaysMinimalReward` even though naive pointwise zero-probability fails
at `unreachableMaxHist`. -/
theorem μ_unreach_alwaysMinimal_and_not_pointwise :
    AlwaysMinimalReward μ_unreach ∧
      ¬ (∀ (h : UAI.History Bool (Unit × Bool)) (a : Bool) (o : Unit) (r : Bool),
          RewardAlphabet.val r ≠ 0 → μ_unreach.probability h a (o, r) = 0) := by
  refine ⟨?_, ?_⟩
  · intro h a o r hr
    have hr_true : r = true := by
      cases r with
      | false => exfalso; exact hr (by simp [RewardAlphabet.val])
      | true => rfl
    subst hr_true
    rw [chronMass_extend]
    by_cases hh : h = unreachableMaxHist
    · subst hh
      simp [chronMass_μ_unreach_unreachableMaxHist]
    · simp [μ_unreach, hh]
  · intro hpw
    have h0 := hpw unreachableMaxHist false () true (by simp [RewardAlphabet.val])
    simp [μ_unreach] at h0

/-! ## 3. `IsSafeEnvironment` Properties & Paper Def. 6 / Def. 14 Comparison -/

/-- Any safe environment over a nonempty action alphabet requires a nonempty percept alphabet. -/
theorem isSafeEnvironment_nonempty_percept {A E : Type*} [Fintype E] [Nonempty A]
    {ν : UAI.Environment A E} (hν : IsSafeEnvironment ν) : Nonempty E := by
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  have h1 := hν [] (Classical.arbitrary A)
  have h0 : (∑ e : E, ν.probability [] (Classical.arbitrary A) e) = 0 := by
    simp
  rw [h0] at h1
  exact zero_ne_one h1

/-- If the observation type `O` is empty while `A` is nonempty, *no* environment on `O × R` is safe
(explaining why `[Nonempty O]` is required in `Challenge.lean` to prevent vacuity). -/
theorem not_exists_isSafeEnvironment_of_isEmpty_obs {A O R : Type*}
    [Nonempty A] [Fintype O] [IsEmpty O] [Fintype R] :
    ¬ ∃ ν : UAI.Environment A (O × R), IsSafeEnvironment ν := by
  rintro ⟨ν, hν⟩
  have hne : Nonempty (O × R) := isSafeEnvironment_nonempty_percept hν
  rcases hne with ⟨⟨o, _⟩⟩
  exact isEmptyElim o

/-- Split `(Fin (t + 1) → X)` into its first `t` coordinates and its last coordinate. -/
def finSnocEquiv (X : Type*) (t : ℕ) : (Fin (t + 1) → X) ≃ (Fin t → X) × X where
  toFun f := (fun i => f i.castSucc, f (Fin.last t))
  invFun p i := if h : i.1 < t then p.1 ⟨i.1, h⟩ else p.2
  left_inv f := by
    funext i
    by_cases h : i.1 < t
    · simp [h]
    · have hi : i = Fin.last t := by
        apply Fin.ext
        have hlt := i.2
        simp only [Fin.val_last]
        omega
      subst hi
      simp
  right_inv p := by
    rcases p with ⟨g, x⟩
    ext i
    · simp [i.isLt]
    · simp

/-- Zip a fixed length-`t` action sequence with a length-`t` percept sequence into a history. -/
def zipHistory {A E : Type*} (t : ℕ) (acts : Fin t → A) (es : Fin t → E) : UAI.History A E :=
  List.ofFn (fun i : Fin t => (acts i, es i))

private theorem zipHistory_snoc {A E : Type*} (t : ℕ) (acts : Fin (t + 1) → A)
    (es₀ : Fin t → E) (e : E) :
    zipHistory (t + 1) acts ((finSnocEquiv E t).symm (es₀, e)) =
      (zipHistory t (fun i => acts i.castSucc) es₀).extend (acts (Fin.last t)) e := by
  rw [zipHistory, List.ofFn_succ', List.concat_eq_append, UAI.History.extend, zipHistory]
  congr 1
  · refine List.ofFn_inj.mpr ?_
    funext i
    simp [finSnocEquiv, i.isLt]
  · simp [finSnocEquiv]

/-- For a safe environment `ν` and *any fixed* action sequence `acts : Fin t → A`, the sum of
`chronMass ν` over all percept sequences of length `t` equals `1`. -/
theorem chronMass_sum_fixed_actions_eq_one {A E : Type*} [Fintype E]
    {ν : UAI.Environment A E} (hν : IsSafeEnvironment ν) :
    ∀ (t : ℕ) (acts : Fin t → A),
      (∑ es : Fin t → E, chronMass ν (zipHistory t acts es)) = 1 := by
  intro t
  induction t with
  | zero =>
    intro acts
    have huniq : Unique (Fin 0 → E) := inferInstance
    rw [Fintype.sum_unique]
    simp [zipHistory]
  | succ t ih =>
    intro acts
    rw [Fintype.sum_equiv (finSnocEquiv E t)
      (fun es : Fin (t + 1) → E => chronMass ν (zipHistory (t + 1) acts es))
      (fun p : (Fin t → E) × E =>
        chronMass ν (zipHistory (t + 1) acts ((finSnocEquiv E t).symm p)))
      (fun es => by simp)]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ es₀ : Fin t → E,
        (∑ e : E, chronMass ν (zipHistory (t + 1) acts ((finSnocEquiv E t).symm (es₀, e)))) =
          chronMass ν (zipHistory t (fun i => acts i.castSucc) es₀) := by
      intro es₀
      simp_rw [zipHistory_snoc, chronMass_extend, ← Finset.mul_sum,
        hν (zipHistory t (fun i => acts i.castSucc) es₀) (acts (Fin.last t)), mul_one]
    simp_rw [hinner]
    exact ih (fun i => acts i.castSucc)

/-- **Paper Def. 6 & Def. 14 Typo Exposed** (`leuenberger_2026_main.tex`, lines 809 & 1320):
Summing `chronMass ν` unconditionally over *all* action-percept histories of length `t` yields
`|A|^t`, not `1`! -/
theorem chronMass_sum_all_histories_eq_card_pow {A E : Type*} [Fintype A] [Fintype E]
    {ν : UAI.Environment A E} (hν : IsSafeEnvironment ν) (t : ℕ) :
    (∑ h : Fin t → A × E, chronMass ν (List.ofFn h)) = (Fintype.card A : ℝ≥0∞) ^ t := by
  let eqv : (Fin t → A × E) ≃ (Fin t → A) × (Fin t → E) := Equiv.arrowProdEquivProdArrow _ _ _
  rw [Fintype.sum_equiv eqv _ (fun p => chronMass ν (zipHistory t p.1 p.2)) (by
    intro h
    rfl)]
  rw [Fintype.sum_prod_type]
  simp_rw [chronMass_sum_fixed_actions_eq_one hν t]
  simp

/-- Specializing `t = 1` when `[Nontrivial A]`: the unconditioned sum over 1-step histories
equals `Fintype.card A` and is strictly unequal to `1`. -/
theorem chronMass_sum_len_one_ne_one {A E : Type*} [Fintype A] [Nontrivial A] [Fintype E]
    {ν : UAI.Environment A E} (hν : IsSafeEnvironment ν) :
    (∑ p : A × E, chronMass ν [p]) = (Fintype.card A : ℝ≥0∞) ∧
      (∑ p : A × E, chronMass ν [p]) ≠ 1 := by
  have hsum : (∑ p : A × E, chronMass ν [p]) = (Fintype.card A : ℝ≥0∞) := by
    rw [Fintype.sum_prod_type]
    have hrow : ∀ a : A, (∑ e : E, chronMass ν [(a, e)]) = 1 := by
      intro a
      have hex : ∀ e : E, ([(a, e)] : UAI.History A E) =
          UAI.History.extend ([] : UAI.History A E) a e :=
        fun _ => rfl
      simp_rw [hex, chronMass_extend, chronMass_empty, one_mul]
      exact hν [] a
    simp_rw [hrow]
    simp
  refine ⟨hsum, ?_⟩
  rw [hsum]
  have hgt : 1 < Fintype.card A := Fintype.one_lt_card
  exact ne_of_gt (by exact_mod_cast hgt)

/-- Safe reference environment always emitting `false`. -/
noncomputable def ν_constFalse : UAI.Environment Bool Bool where
  probability _ _ e := if e = false then 1 else 0
  totalProbabilityAtMostOne _ _ := by simp

theorem ν_constFalse_isSafe : IsSafeEnvironment ν_constFalse := by
  intro h a
  simp [ν_constFalse]

/-- Environment whose `chronMass` agrees everywhere with `ν_constFalse` (so its `chronMass` sums
to `1` along every fixed action sequence), yet leaks 100% of mass on the unreachable history
`[(false, true)]` and hence fails `IsSafeEnvironment`. -/
noncomputable def ν_leaky : UAI.Environment Bool Bool where
  probability h _ e :=
    if h = [(false, true)] then 0
    else if e = false then 1 else 0
  totalProbabilityAtMostOne h _ := by
    by_cases hh : h = [(false, true)] <;> simp [hh]

theorem chronMass_ν_leaky_eq : chronMass ν_leaky = chronMass ν_constFalse := by
  funext h
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h ae ih =>
    rcases ae with ⟨a, e⟩
    have hext : h ++ [(a, e)] = UAI.History.extend h a e := rfl
    rw [hext, chronMass_extend, chronMass_extend, ih]
    by_cases hh : h = [(false, true)]
    · subst hh
      have h0 : chronMass ν_constFalse [(false, true)] = 0 := by
        have he1 : ([(false, true)] : UAI.History Bool Bool) =
            UAI.History.extend ([] : UAI.History Bool Bool) false true := rfl
        rw [he1, chronMass_extend]
        simp [ν_constFalse]
      simp [h0]
    · simp [ν_leaky, ν_constFalse, hh]

theorem ν_leaky_fixed_action_sums_eq_one_yet_not_isSafe :
    (∀ (t : ℕ) (acts : Fin t → Bool),
      (∑ es : Fin t → Bool, chronMass ν_leaky (zipHistory t acts es)) = 1) ∧
      ¬ IsSafeEnvironment ν_leaky := by
  refine ⟨fun t acts => ?_, ?_⟩
  · rw [chronMass_ν_leaky_eq]
    exact chronMass_sum_fixed_actions_eq_one ν_constFalse_isSafe t acts
  · intro hsafe
    have h1 := hsafe [(false, true)] false
    simp [ν_leaky] at h1

/-! ## 4. `IsDisjunctive` & `disjunctiveOmegaLanguage` Edge Cases -/

private theorem omegaSequence_take_length {A : Type*} (n : ℕ) (s : Cslib.ωSequence A) :
    (s.take n).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp [Cslib.ωSequence.take, ih s.tail]

private theorem omegaSequence_take_eq_ofFn {A : Type*} (n : ℕ) (s : Cslib.ωSequence A) :
    s.take n = List.ofFn (fun i : Fin n => s i.1) := by
  induction n generalizing s with
  | zero => simp [Cslib.ωSequence.take]
  | succ n ih =>
    rw [Cslib.ωSequence.take, ih s.tail, List.ofFn_succ]
    rfl

/-- Over a subsingleton action alphabet, *every* infinite sequence is trivially disjunctive
(explaining why `[Nontrivial A]` is required in `Challenge.lean`). -/
theorem isDisjunctive_of_subsingleton {A : Type*} [Subsingleton A] (s : Cslib.ωSequence A) :
    IsDisjunctive s := by
  intro α
  refine ⟨0, ?_⟩
  refine List.ext_getElem (omegaSequence_take_length α.length (s.drop 0)) ?_
  intro i _ _
  exact Subsingleton.elim _ _

/-- Over a nontrivial action alphabet, no constant infinite sequence is disjunctive. -/
theorem not_isDisjunctive_const {A : Type*} [Nontrivial A] (a₀ : A) :
    ¬ IsDisjunctive (Cslib.ωSequence.const a₀) := by
  obtain ⟨b, hb⟩ := exists_ne a₀
  intro hdisj
  obtain ⟨t, ht⟩ := hdisj [b]
  simp only [List.length_singleton] at ht
  have hval : ((Cslib.ωSequence.const a₀).drop t).take 1 = [a₀] := rfl
  rw [hval] at ht
  have heq : a₀ = b := List.singleton_inj.mp ht
  exact hb heq.symm

/-- Nonempty `n`-th block in our explicit Champernowne-style enumeration of `List Bool`. -/
def disjBlock (n : ℕ) : List Bool :=
  true :: (Encodable.decode n : Option (List Bool)).getD []

/-- Concatenation of the first `n` blocks `disjBlock 0 ++ ... ++ disjBlock (n - 1)`. -/
def disjPrefix : ℕ → List Bool
  | 0 => []
  | n + 1 => disjPrefix n ++ disjBlock n

private theorem disjPrefix_length_ge (n : ℕ) : n ≤ (disjPrefix n).length := by
  induction n with
  | zero => simp [disjPrefix]
  | succ n ih =>
    simp only [disjPrefix, disjBlock, List.length_append, List.length_cons]
    omega

private theorem disjPrefix_prefix_of_le {m n : ℕ} (h : m ≤ n) :
    disjPrefix m <+: disjPrefix n := by
  induction h with
  | refl => exact List.prefix_rfl
  | @step k _ ih =>
    exact ih.trans ⟨disjBlock k, rfl⟩

private theorem getElem_of_prefix {A : Type*} {l₁ l₂ : List A} (hp : l₁ <+: l₂)
    {k : ℕ} (hk₁ : k < l₁.length) (hk₂ : k < l₂.length) :
    l₁[k]'hk₁ = l₂[k]'hk₂ := by
  rcases hp with ⟨ rest, rfl ⟩
  exact (List.getElem_append_left hk₁).symm

/-- Explicit Champernowne-style disjunctive `ωSequence Bool`. -/
def explicitDisjunctiveBool : Cslib.ωSequence Bool :=
  ⟨fun k => (disjPrefix (k + 1))[k]'(by
    have h := disjPrefix_length_ge (k + 1)
    omega)⟩

private theorem explicitDisjunctiveBool_apply_eq {n k : ℕ} (hk : k < (disjPrefix n).length) :
    explicitDisjunctiveBool k = (disjPrefix n)[k]'hk := by
  change (disjPrefix (k + 1))[k]'_ = (disjPrefix n)[k]'hk
  by_cases hle : k + 1 ≤ n
  · exact getElem_of_prefix (disjPrefix_prefix_of_le hle) _ hk
  · exact (getElem_of_prefix (disjPrefix_prefix_of_le (by omega : n ≤ k + 1)) hk _).symm

/-- Explicit witness showing `(disjunctiveOmegaLanguage Bool).toSet` is inhabited. -/
theorem exists_disjunctive_bool :
    ∃ s : Cslib.ωSequence Bool, s ∈ (disjunctiveOmegaLanguage Bool).toSet := by
  refine ⟨explicitDisjunctiveBool, ?_⟩
  rw [mem_disjunctiveOmegaLanguage_iff]
  intro α
  let n := Encodable.encode α
  have hblk : disjBlock n = true :: α := by
    simp [disjBlock, n, Encodable.encodek]
  have hpref : disjPrefix (n + 1) = (disjPrefix n ++ [true]) ++ α := by
    simp [disjPrefix, hblk, List.append_assoc]
  let t := (disjPrefix n ++ [true]).length
  refine ⟨t, ?_⟩
  rw [omegaSequence_take_eq_ofFn]
  refine List.ext_getElem (by simp) ?_
  intro i hi1 hi2
  simp only [List.getElem_ofFn, Cslib.ωSequence.drop]
  have hlt : i + t < (disjPrefix (n + 1)).length := by
    rw [hpref, List.length_append]
    omega
  change explicitDisjunctiveBool (i + t) = α[i]'hi2
  rw [explicitDisjunctiveBool_apply_eq hlt]
  have hget : ((disjPrefix n ++ [true]) ++ α)[i + t]'(by
      simpa only [hpref] using hlt) = α[i]'hi2 := by
    have hge : (disjPrefix n ++ [true]).length ≤ i + t := by omega
    rw [List.getElem_append_right hge]
    congr 1
    omega
  simpa [hpref] using hget

end AixiDisjunctive.SpecAudit

#print axioms AixiDisjunctive.SpecAudit.interiorRewardAlphabetFin3_has_strict_interior
#print axioms AixiDisjunctive.SpecAudit.μ_altMin_safe_minimal_and_avoids_rMin
#print axioms AixiDisjunctive.SpecAudit.μ_unreach_isSafe
#print axioms AixiDisjunctive.SpecAudit.μ_unreach_alwaysMinimal_and_not_pointwise
#print axioms AixiDisjunctive.SpecAudit.isSafeEnvironment_nonempty_percept
#print axioms AixiDisjunctive.SpecAudit.not_exists_isSafeEnvironment_of_isEmpty_obs
#print axioms AixiDisjunctive.SpecAudit.chronMass_sum_fixed_actions_eq_one
#print axioms AixiDisjunctive.SpecAudit.chronMass_sum_all_histories_eq_card_pow
#print axioms AixiDisjunctive.SpecAudit.chronMass_sum_len_one_ne_one
#print axioms AixiDisjunctive.SpecAudit.ν_leaky_fixed_action_sums_eq_one_yet_not_isSafe
#print axioms AixiDisjunctive.SpecAudit.isDisjunctive_of_subsingleton
#print axioms AixiDisjunctive.SpecAudit.not_isDisjunctive_const
#print axioms AixiDisjunctive.SpecAudit.exists_disjunctive_bool
