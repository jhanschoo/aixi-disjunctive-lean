import AixiDisjunctive.Spec
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.PartrecCode

/-!
# Reusable Wiki Module: Computability & Prefix Agreement of Password Environments (`L6`)

This module proves `L6` (`passwordEnv_valid_and_agrees`) in two reusable layers:

* **Part A (`isComputableEnvironment_of_sourceList_sum`)**: Any environment `ν` whose chronological
  history mass `chronMass ν h` decomposes as the sum of `chronMass μ h'` over a computable list
  `sourceFn h : List (UAI.History A E)` inherits `IsComputableEnvironment ν` from
  `IsComputableEnvironment μ`, using a round-to-nearest dyadic estimator at precision
  `s' = s + (L.length + 1)`.
* **Part B (`computable_passwordSourceList`, `not_infix_prefixHistory_of_actionStream_avoid`,
  `passwordEnv_valid_and_agrees`)**: Primitive-recursive encoding-based infix testing and
  source-list enumeration without `[DecidableEq A]` or `[DecidableEq R]`, trajectory prefix
  agreement whenever `actionStream ω` avoids `α`, and the complete standalone `L6` theorem for
  Leuenberger's password-protected environment `passwordEnv μ α`.
-/

namespace AixiDisjunctive.Wiki

open scoped ENNReal BigOperators

/-! ## Part A: Environment-Agnostic Source-List Sum Computability -/

section DyadicHelpers

private theorem dyadicValue_zero (s : ℕ) : Kolmogorov.dyadicValue 0 s = 0 := by
  simp [Kolmogorov.dyadicValue]

private theorem dyadicValue_add (a b s : ℕ) :
    Kolmogorov.dyadicValue (a + b) s =
      Kolmogorov.dyadicValue a s + Kolmogorov.dyadicValue b s := by
  simp only [Kolmogorov.dyadicValue, Nat.cast_add, ENNReal.div_eq_inv_mul, mul_add]

private theorem dyadicValue_mono {a b : ℕ} (h : a ≤ b) (s : ℕ) :
    Kolmogorov.dyadicValue a s ≤ Kolmogorov.dyadicValue b s := by
  unfold Kolmogorov.dyadicValue
  gcongr

private theorem dyadicValue_mul_two_pow (a s k : ℕ) :
    Kolmogorov.dyadicValue (a * 2 ^ k) (s + k) = Kolmogorov.dyadicValue a s := by
  unfold Kolmogorov.dyadicValue
  have h2s0 : (2 : ℝ≥0∞) ^ s ≠ 0 := pow_ne_zero s (by norm_num)
  have h2stop : (2 : ℝ≥0∞) ^ s ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have h2k0 : (2 : ℝ≥0∞) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have h2ktop : (2 : ℝ≥0∞) ^ k ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl h2s0) (Or.inl h2stop)]
  calc (a : ℝ≥0∞) * (2 : ℝ≥0∞) ^ k * (((2 : ℝ≥0∞) ^ s)⁻¹ * ((2 : ℝ≥0∞) ^ k)⁻¹)
      = (a : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ s)⁻¹ * ((2 : ℝ≥0∞) ^ k * ((2 : ℝ≥0∞) ^ k)⁻¹) := by
          ring
    _ = (a : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ s)⁻¹ * 1 := by
          rw [ENNReal.mul_inv_cancel h2k0 h2ktop]
    _ = (a : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ s)⁻¹ := mul_one _

/-- Primitive-recursive `2 ^ m` helper `pow2Rec m = 2 ^ m`. -/
private def pow2Rec (m : ℕ) : ℕ :=
  Nat.rec 1 (fun _ ih => ih + ih) m

private theorem pow2Rec_eq_pow (m : ℕ) : pow2Rec m = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change pow2Rec m + pow2Rec m = 2 ^ (m + 1)
    rw [ih, Nat.pow_succ]
    omega

private theorem pow2Rec_primrec : Primrec pow2Rec := by
  unfold pow2Rec
  exact Primrec.nat_rec' Primrec.id (Primrec.const 1)
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

private theorem self_le_two_pow (m : ℕ) : m ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [Nat.pow_succ]
    omega

private theorem take_succ_of_lt {X : Type*} (L : List X) {k : ℕ} (hk : k < L.length) :
    L.take (k + 1) = L.take k ++ [L[k]'hk] := by
  induction L generalizing k with
  | nil => exact absurd hk (Nat.not_lt_zero k)
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
      exact congr_arg (x :: ·) (ih (Nat.lt_of_succ_lt_succ hk))

/-- Evaluates `(L.map (fun x => f x s')).sum` via `Nat.rec` so `Computable.nat_rec` applies
directly when `f` is `Computable₂` (not necessarily `Primrec₂`). -/
private def listMapSumRec {X : Type*} (f : X → ℕ → ℕ) (L : List X) (s' : ℕ) : ℕ :=
  Nat.rec 0 (fun idx acc => acc + ((L[idx]?).map (fun x => f x s')).getD 0) L.length

private theorem listMapSumRec_step_eq {X : Type*} (f : X → ℕ → ℕ) (L : List X) (s' : ℕ) :
    ∀ {k : ℕ}, k ≤ L.length →
      Nat.rec (motive := fun _ => ℕ) 0
        (fun idx acc => acc + ((L[idx]?).map (fun x => f x s')).getD 0) k =
        ((L.take k).map (fun x => f x s')).sum := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk
    have hlt : k < L.length := Nat.lt_of_succ_le hk
    simp only [ih (Nat.le_of_lt hlt), List.getElem?_eq_getElem hlt, Option.map_some,
      Option.getD_some, take_succ_of_lt L hlt, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

private theorem listMapSumRec_eq_map_sum {X : Type*} (f : X → ℕ → ℕ) (L : List X) (s' : ℕ) :
    listMapSumRec f L s' = (L.map (fun x => f x s')).sum := by
  unfold listMapSumRec
  rw [listMapSumRec_step_eq f L s' le_rfl, List.take_length]

private theorem listMapSumRec_computable {X : Type*} [Primcodable X]
    {f : X → ℕ → ℕ} (hf : Computable₂ f) :
    Computable₂ (listMapSumRec f) := by
  have hlen : Computable (fun p : List X × ℕ => p.1.length) :=
    Computable.list_length.comp Computable.fst
  have hstep : Computable₂ (fun (p : List X × ℕ) (q : ℕ × ℕ) =>
      q.2 + ((p.1[q.1]?).map (fun x => f x p.2)).getD 0) := by
    have hget : Computable (fun r : (List X × ℕ) × (ℕ × ℕ) => r.1.1[r.2.1]?) :=
      Computable.list_getElem?.comp
        (Computable.fst.comp Computable.fst)
        (Computable.fst.comp Computable.snd)
    have hmapFn : Computable₂ (fun (r : (List X × ℕ) × (ℕ × ℕ)) (x : X) => f x r.1.2) :=
      (hf.comp Computable.snd
        ((Computable.snd.comp Computable.fst).comp Computable.fst)).to₂
    have hoptMap : Computable (fun r : (List X × ℕ) × (ℕ × ℕ) =>
        (r.1.1[r.2.1]?).map (fun x => f x r.1.2)) :=
      Computable.option_map hget hmapFn
    have hgetD : Computable (fun r : (List X × ℕ) × (ℕ × ℕ) =>
        ((r.1.1[r.2.1]?).map (fun x => f x r.1.2)).getD 0) :=
      Computable.option_getD hoptMap (Computable.const 0)
    exact (Primrec.nat_add.to_comp.comp
      (Computable.snd.comp Computable.snd) hgetD).to₂
  exact (Computable.nat_rec hlen (Computable.const 0) hstep).to₂

private theorem dyadicValue_list_sum_bounds {X : Type*}
    (mass : X → ℝ≥0∞) (approx : X → ℕ → ℕ)
    (happrox : ∀ (x : X) (s' : ℕ),
      Kolmogorov.dyadicValue (approx x s') s' ≤ mass x + Kolmogorov.dyadicValue 1 s' ∧
        mass x ≤ Kolmogorov.dyadicValue (approx x s') s' + Kolmogorov.dyadicValue 1 s')
    (L : List X) (s' : ℕ) :
    Kolmogorov.dyadicValue ((L.map (fun x => approx x s')).sum) s' ≤
        (L.map mass).sum + Kolmogorov.dyadicValue L.length s' ∧
      (L.map mass).sum ≤
        Kolmogorov.dyadicValue ((L.map (fun x => approx x s')).sum) s' +
          Kolmogorov.dyadicValue L.length s' := by
  induction L with
  | nil =>
    simp [dyadicValue_zero]
  | cons x xs ih =>
    rcases happrox x s' with ⟨hx_le, hx_ge⟩
    rcases ih with ⟨hxs_le, hxs_ge⟩
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    constructor
    · calc Kolmogorov.dyadicValue (approx x s' + (xs.map (fun y => approx y s')).sum) s'
          = Kolmogorov.dyadicValue (approx x s') s' +
              Kolmogorov.dyadicValue ((xs.map (fun y => approx y s')).sum) s' :=
            dyadicValue_add _ _ s'
        _ ≤ (mass x + Kolmogorov.dyadicValue 1 s') +
              ((xs.map mass).sum + Kolmogorov.dyadicValue xs.length s') :=
            add_le_add hx_le hxs_le
        _ = (mass x + (xs.map mass).sum) +
              (Kolmogorov.dyadicValue xs.length s' + Kolmogorov.dyadicValue 1 s') := by
            rw [add_add_add_comm, add_comm (Kolmogorov.dyadicValue 1 s')]
        _ = (mass x + (xs.map mass).sum) + Kolmogorov.dyadicValue (xs.length + 1) s' := by
            rw [← dyadicValue_add]
    · calc mass x + (xs.map mass).sum
          ≤ (Kolmogorov.dyadicValue (approx x s') s' + Kolmogorov.dyadicValue 1 s') +
              (Kolmogorov.dyadicValue ((xs.map (fun y => approx y s')).sum) s' +
                Kolmogorov.dyadicValue xs.length s') :=
            add_le_add hx_ge hxs_ge
        _ = (Kolmogorov.dyadicValue (approx x s') s' +
              Kolmogorov.dyadicValue ((xs.map (fun y => approx y s')).sum) s') +
              (Kolmogorov.dyadicValue xs.length s' + Kolmogorov.dyadicValue 1 s') := by
            rw [add_add_add_comm, add_comm (Kolmogorov.dyadicValue 1 s')]
        _ = Kolmogorov.dyadicValue (approx x s' + (xs.map (fun y => approx y s')).sum) s' +
              Kolmogorov.dyadicValue (xs.length + 1) s' := by
            rw [← dyadicValue_add, ← dyadicValue_add]

end DyadicHelpers

/-- **Part A (Reusable Source-List Sum Computability)**: If `μ` has computable chronological mass
and `chronMass ν h` equals the sum of `chronMass μ` across a computable list `sourceFn h` of
source histories, then `ν` also has computable chronological mass. -/
theorem isComputableEnvironment_of_sourceList_sum
    {A E : Type*} [Fintype E] [Primcodable A] [Primcodable E]
    {μ ν : UAI.Environment A E}
    (hμ_comp : IsComputableEnvironment μ)
    (sourceFn : UAI.History A E → List (UAI.History A E))
    (hsource_comp : Computable sourceFn)
    (hchron : ∀ h : UAI.History A E,
      chronMass ν h = ((sourceFn h).map (chronMass μ)).sum) :
    IsComputableEnvironment ν := by
  rcases hμ_comp with ⟨cμ, hcμ⟩
  -- 1. Extract a total `Computable₂` dyadic approximator `approxμ` for `chronMass μ`.
  have hc_partrec : Partrec (fun p : UAI.History A E × ℕ =>
      (Denumerable.ofNat Nat.Partrec.Code cμ).eval (Encodable.encode p)) := by
    have h_code : Partrec (Denumerable.ofNat Nat.Partrec.Code cμ).eval :=
      Partrec.nat_iff.mpr
        (Nat.Partrec.Code.exists_code.mpr ⟨Denumerable.ofNat Nat.Partrec.Code cμ, rfl⟩)
    exact Partrec.comp h_code Computable.encode
  have htot : ∀ p : UAI.History A E × ℕ,
      ((Denumerable.ofNat Nat.Partrec.Code cμ).eval (Encodable.encode p)).Dom := by
    intro p
    rcases hcμ p.1 p.2 with ⟨q, hq, _⟩
    exact Part.dom_iff_mem.mpr ⟨q, hq⟩
  let approxμPair : UAI.History A E × ℕ → ℕ := fun p =>
    ((Denumerable.ofNat Nat.Partrec.Code cμ).eval (Encodable.encode p)).get (htot p)
  have happroxμPair_comp : Computable approxμPair :=
    Partrec.of_eq_tot hc_partrec (fun p => Part.get_mem (htot p))
  let approxμ : UAI.History A E → ℕ → ℕ := fun h' s' => approxμPair (h', s')
  have happroxμ_comp : Computable₂ approxμ := happroxμPair_comp.to₂
  have happroxμ_bounds : ∀ (h' : UAI.History A E) (s' : ℕ),
      Kolmogorov.dyadicValue (approxμ h' s') s' ≤ chronMass μ h' + Kolmogorov.dyadicValue 1 s' ∧
        chronMass μ h' ≤ Kolmogorov.dyadicValue (approxμ h' s') s' + Kolmogorov.dyadicValue 1 s' := by
    intro h' s'
    rcases hcμ h' s' with ⟨q, hq, hbd⟩
    have heq : approxμ h' s' = q := Part.mem_unique (Part.get_mem (htot (h', s'))) hq
    rwa [heq]
  -- 2. Build round-to-nearest dyadic estimator `approxν h s := (S + H) / (2 * H)`.
  let approxν : UAI.History A E → ℕ → ℕ := fun h s =>
    let L := sourceFn h
    let m := L.length
    let H := pow2Rec m
    let s' := s + (m + 1)
    let S := listMapSumRec approxμ L s'
    (S + H) / (2 * H)
  have happroxν_comp : Computable₂ approxν := by
    have hL : Computable (fun p : UAI.History A E × ℕ => sourceFn p.1) :=
      hsource_comp.comp Computable.fst
    have hm : Computable (fun p : UAI.History A E × ℕ => (sourceFn p.1).length) :=
      Computable.list_length.comp hL
    have hH : Computable (fun p : UAI.History A E × ℕ => pow2Rec (sourceFn p.1).length) :=
      pow2Rec_primrec.to_comp.comp hm
    have hs' : Computable (fun p : UAI.History A E × ℕ => p.2 + ((sourceFn p.1).length + 1)) :=
      Primrec.nat_add.to_comp.comp Computable.snd (Computable.succ.comp hm)
    have hS : Computable (fun p : UAI.History A E × ℕ =>
        listMapSumRec approxμ (sourceFn p.1) (p.2 + ((sourceFn p.1).length + 1))) :=
      (listMapSumRec_computable happroxμ_comp).comp hL hs'
    have hnum : Computable (fun p : UAI.History A E × ℕ =>
        listMapSumRec approxμ (sourceFn p.1) (p.2 + ((sourceFn p.1).length + 1)) +
          pow2Rec (sourceFn p.1).length) :=
      Primrec.nat_add.to_comp.comp hS hH
    have hden : Computable (fun p : UAI.History A E × ℕ =>
        2 * pow2Rec (sourceFn p.1).length) :=
      Primrec.nat_mul.to_comp.comp (Computable.const 2) hH
    exact (Primrec.nat_div.to_comp.comp hnum hden).to₂
  -- 3. Prove two-sided dyadic error `≤ 2^(-s)` for `approxν`.
  have happroxν_bounds : ∀ (h : UAI.History A E) (s : ℕ),
      Kolmogorov.dyadicValue (approxν h s) s ≤ chronMass ν h + Kolmogorov.dyadicValue 1 s ∧
        chronMass ν h ≤ Kolmogorov.dyadicValue (approxν h s) s + Kolmogorov.dyadicValue 1 s := by
    intro h s
    dsimp only [approxν]
    set L := sourceFn h
    set m := L.length
    set H := pow2Rec m
    set s' := s + (m + 1)
    set S := listMapSumRec approxμ L s'
    set q := (S + H) / (2 * H)
    set r := (S + H) % (2 * H)
    have hH_eq : H = 2 ^ m := pow2Rec_eq_pow m
    have h2H : 2 * H = 2 ^ (m + 1) := by
      rw [hH_eq, Nat.pow_succ]
      omega
    have hm_le_H : m ≤ H := by
      rw [hH_eq]
      exact self_le_two_pow m
    have hH_pos : 1 ≤ H := by
      rw [hH_eq]
      exact Nat.one_le_two_pow
    have hdiv_mod : q * (2 * H) + r = S + H := by
      have hdm := Nat.div_add_mod (S + H) (2 * H)
      dsimp only [q, r]
      linarith
    have hr_lt : r < 2 * H := Nat.mod_lt (S + H) (by omega)
    have hS_eq : S = (L.map (fun h' => approxμ h' s')).sum :=
      listMapSumRec_eq_map_sum approxμ L s'
    rcases dyadicValue_list_sum_bounds (chronMass μ) approxμ happroxμ_bounds L s' with
      ⟨hS_le, hS_ge⟩
    rw [← hS_eq, ← hchron h] at hS_le hS_ge
    constructor
    · calc Kolmogorov.dyadicValue q s
          = Kolmogorov.dyadicValue (q * 2 ^ (m + 1)) s' :=
            (dyadicValue_mul_two_pow q s (m + 1)).symm
        _ = Kolmogorov.dyadicValue (q * (2 * H)) s' := by rw [h2H]
        _ ≤ Kolmogorov.dyadicValue (S + H) s' := dyadicValue_mono (by omega) s'
        _ = Kolmogorov.dyadicValue S s' + Kolmogorov.dyadicValue H s' := dyadicValue_add S H s'
        _ ≤ (chronMass ν h + Kolmogorov.dyadicValue m s') + Kolmogorov.dyadicValue H s' :=
            add_le_add hS_le le_rfl
        _ = chronMass ν h + Kolmogorov.dyadicValue (m + H) s' := by
            rw [add_assoc, ← dyadicValue_add]
        _ ≤ chronMass ν h + Kolmogorov.dyadicValue (2 * H) s' :=
            add_le_add le_rfl (dyadicValue_mono (by omega) s')
        _ = chronMass ν h + Kolmogorov.dyadicValue (1 * 2 ^ (m + 1)) s' := by
            rw [h2H, one_mul]
        _ = chronMass ν h + Kolmogorov.dyadicValue 1 s := by
            rw [dyadicValue_mul_two_pow]
    · have hSm_le : S + m ≤ q * (2 * H) + 2 * H := by omega
      calc chronMass ν h
          ≤ Kolmogorov.dyadicValue S s' + Kolmogorov.dyadicValue m s' := hS_ge
        _ = Kolmogorov.dyadicValue (S + m) s' := (dyadicValue_add S m s').symm
        _ ≤ Kolmogorov.dyadicValue (q * (2 * H) + 2 * H) s' := dyadicValue_mono hSm_le s'
        _ = Kolmogorov.dyadicValue (q * (2 * H)) s' + Kolmogorov.dyadicValue (2 * H) s' :=
            dyadicValue_add _ _ s'
        _ = Kolmogorov.dyadicValue (q * 2 ^ (m + 1)) s' +
              Kolmogorov.dyadicValue (1 * 2 ^ (m + 1)) s' := by
            rw [h2H, one_mul]
        _ = Kolmogorov.dyadicValue q s + Kolmogorov.dyadicValue 1 s := by
            rw [dyadicValue_mul_two_pow, dyadicValue_mul_two_pow]
  -- 4. Package `approxν` into a `Nat.Partrec.Code` index `cν`.
  let DecType := UAI.History A E × ℕ
  have hcomp_nat : Computable (fun n : ℕ =>
      approxν ((Encodable.decode n : Option DecType).getD ([], 0)).1
        ((Encodable.decode n : Option DecType).getD ([], 0)).2) := by
    have hd : Computable (fun n : ℕ =>
        (Encodable.decode n : Option DecType).getD ([], 0)) :=
      Computable.option_getD Computable.decode (Computable.const ([], 0))
    exact happroxν_comp.comp (Computable.fst.comp hd) (Computable.snd.comp hd)
  rcases Nat.Partrec.Code.exists_code.mp hcomp_nat.partrec with ⟨e, he⟩
  refine ⟨Encodable.encode e, fun h s => ?_⟩
  refine ⟨approxν h s, ?_, (happroxν_bounds h s).1, (happroxν_bounds h s).2⟩
  rw [Denumerable.ofNat_encode e]
  have he2 := congr_fun he (Encodable.encode (h, s))
  have heval : e.eval (Encodable.encode (h, s)) = Part.some (approxν h s) := by
    have hd2 : (Encodable.decode (Encodable.encode (h, s)) : Option DecType).getD ([], 0) =
        (h, s) := by
      rw [Encodable.encodek]
      rfl
    rw [he2]
    simp
    exact congr_arg₂ approxν (congr_arg Prod.fst hd2) (congr_arg Prod.snd hd2)
  rw [heval]
  exact Part.mem_some _

/-! ## Part B: `Primrec` Password Source-List Enumeration & Trajectory Prefix Agreement -/

section EncodedSourceList

private theorem foldr_or_eq_true_iff (bs : List Bool) :
    bs.foldr or false = true ↔ true ∈ bs := by
  induction bs with
  | nil => simp
  | cons b bs ih => cases b <;> simp [ih]

private theorem drop_append_length {X : Type*} (s rest : List X) :
    (s ++ rest).drop s.length = rest := by
  induction s with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem take_append_length {X : Type*} (α t : List X) :
    (α ++ t).take α.length = α := by
  induction α with
  | nil => rfl
  | cons _ α ih => simp [ih]

private theorem drop_eq_getElem_cons {X : Type*} (L : List X) {i : ℕ} (hi : i < L.length) :
    L.drop i = L[i]'hi :: L.drop (i + 1) := by
  induction L generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero i)
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih (Nat.lt_of_succ_lt_succ hi)

/-- Boolean infix check `α <:+: l` implemented via `Encodable.encode` on `List A` so no
`[DecidableEq A]` instance is required. -/
def isInfixEnc {A : Type*} [Encodable A] (α l : List A) : Bool :=
  ((List.range (l.length + 1)).map (fun i =>
    Encodable.encode ((l.drop i).take α.length) == Encodable.encode α)).foldr or false

theorem isInfixEnc_eq_true_iff {A : Type*} [Encodable A] (α l : List A) :
    isInfixEnc α l = true ↔ α <:+: l := by
  unfold isInfixEnc
  rw [foldr_or_eq_true_iff, List.mem_map]
  constructor
  · rintro ⟨i, _, hi⟩
    rw [beq_iff_eq, Encodable.encode_inj] at hi
    refine ⟨l.take i, (l.drop i).drop α.length, ?_⟩
    have hsplit : α ++ (l.drop i).drop α.length = l.drop i := by
      nth_rw 1 [← hi]
      exact List.take_append_drop α.length (l.drop i)
    calc l.take i ++ α ++ (l.drop i).drop α.length
        = l.take i ++ (α ++ (l.drop i).drop α.length) := List.append_assoc _ _ _
      _ = l.take i ++ l.drop i := by rw [hsplit]
      _ = l := List.take_append_drop i l
  · rintro ⟨s, t, rfl⟩
    refine ⟨s.length, List.mem_range.mpr (Nat.lt_succ_of_le ?_), ?_⟩
    · simp only [List.length_append]
      omega
    · rw [beq_iff_eq, Encodable.encode_inj, List.append_assoc, drop_append_length,
        take_append_length]

theorem primrec₂_isInfixEnc {A : Type*} [Primcodable A] :
    Primrec₂ (@isInfixEnc A _) := by
  have hrange : Primrec (fun p : List A × List A => List.range (p.2.length + 1)) :=
    Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp Primrec.snd))
  have htest : Primrec₂ (fun (p : List A × List A) (i : ℕ) =>
      Encodable.encode ((p.2.drop i).take p.1.length) == Encodable.encode p.1) := by
    have hdrop : Primrec (fun q : (List A × List A) × ℕ => q.1.2.drop q.2) :=
      Primrec.list_drop.comp Primrec.snd (Primrec.snd.comp Primrec.fst)
    have htake : Primrec (fun q : (List A × List A) × ℕ => (q.1.2.drop q.2).take q.1.1.length) :=
      Primrec.list_take.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)) hdrop
    exact (Primrec.beq.comp
      (Primrec.encode.comp htake)
      (Primrec.encode.comp (Primrec.fst.comp Primrec.fst))).to₂
  have hmap : Primrec (fun p : List A × List A =>
      (List.range (p.2.length + 1)).map (fun i =>
        Encodable.encode ((p.2.drop i).take p.1.length) == Encodable.encode p.1)) :=
    Primrec.list_map hrange htest
  exact (Primrec.list_foldr hmap (Primrec.const false)
    (Primrec.or.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).to₂

theorem primrec_isInfixEnc {A : Type*} [Primcodable A] (α : List A) :
    Primrec (isInfixEnc α) :=
  primrec₂_isInfixEnc.comp (Primrec.const α) Primrec.id

/-- Single right-to-left step of password source-list enumeration using only `[Encodable A]` and
`[Encodable R]`. -/
private def passwordSourceStepEnc {A O R : Type*} [Encodable A] [Encodable R] [RewardAlphabet R]
    (α : List A) (allR : List R) (h : UAI.History A (O × R))
    (k : ℕ) (acc : List (UAI.History A (O × R))) : List (UAI.History A (O × R)) :=
  let idx := h.length - (k + 1)
  Option.casesOn (h[idx]?) acc fun elem =>
    let acts' := (h.take idx).map Prod.fst ++ [elem.1]
    bif isInfixEnc α acts' then
      bif Encodable.encode elem.2.2 == Encodable.encode (RewardAlphabet.rMax : R) then
        allR.flatMap fun r' => acc.map fun tl => (elem.1, (elem.2.1, r')) :: tl
      else []
    else
      acc.map fun tl => elem :: tl

/-- Primitive-recursive enumeration of the source `μ`-histories contributing to
`chronMass (passwordEnv μ α) h`, requiring only `[Encodable A]` and `[Encodable R]` (no
`[DecidableEq]` hypotheses). -/
def passwordSourceListEnc {A O R : Type*} [Encodable A] [Encodable R] [RewardAlphabet R]
    (α : List A) (allR : List R) (h : UAI.History A (O × R)) :
    List (UAI.History A (O × R)) :=
  Nat.rec [[]] (passwordSourceStepEnc α allR h) h.length

theorem primrec_passwordSourceListEnc
    {A O R : Type*} [Primcodable A] [Primcodable O] [Primcodable R] [RewardAlphabet R]
    (α : List A) (allR : List R) :
    Primrec (passwordSourceListEnc α allR : UAI.History A (O × R) → List (UAI.History A (O × R))) := by
  let Hist := UAI.History A (O × R)
  let StepIn := Hist × (ℕ × List Hist)
  let SomeIn := StepIn × (A × (O × R))
  have hidx : Primrec (fun p : StepIn => p.1.length - (p.2.1 + 1)) :=
    Primrec.nat_sub.comp
      (Primrec.list_length.comp Primrec.fst)
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
  have hget : Primrec (fun p : StepIn => p.1[p.1.length - (p.2.1 + 1)]?) :=
    Primrec.list_getElem?.comp Primrec.fst hidx
  have hacc_step : Primrec (fun p : StepIn => p.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hsome : Primrec₂ (fun (p : StepIn) (elem : A × (O × R)) =>
      let idx := p.1.length - (p.2.1 + 1)
      let acts' := (p.1.take idx).map Prod.fst ++ [elem.1]
      bif isInfixEnc α acts' then
        bif Encodable.encode elem.2.2 == Encodable.encode (RewardAlphabet.rMax : R) then
          allR.flatMap fun r' => p.2.2.map fun tl => (elem.1, (elem.2.1, r')) :: tl
        else []
      else
        p.2.2.map fun tl => elem :: tl) := by
    have hidx_q : Primrec (fun q : SomeIn => q.1.1.length - (q.1.2.1 + 1)) :=
      hidx.comp Primrec.fst
    have htake : Primrec (fun q : SomeIn => q.1.1.take (q.1.1.length - (q.1.2.1 + 1))) :=
      Primrec.list_take.comp hidx_q (Primrec.fst.comp Primrec.fst)
    have hmapFst : Primrec (fun q : SomeIn =>
        (q.1.1.take (q.1.1.length - (q.1.2.1 + 1))).map Prod.fst) :=
      Primrec.list_map htake (Primrec.fst.comp Primrec.snd).to₂
    have helem : Primrec (fun q : SomeIn => q.2) := Primrec.snd
    have ha : Primrec (fun q : SomeIn => q.2.1) := Primrec.fst.comp helem
    have ho : Primrec (fun q : SomeIn => q.2.2.1) := Primrec.fst.comp (Primrec.snd.comp helem)
    have hr : Primrec (fun q : SomeIn => q.2.2.2) := Primrec.snd.comp (Primrec.snd.comp helem)
    have hacc_q : Primrec (fun q : SomeIn => q.1.2.2) := hacc_step.comp Primrec.fst
    have hacts' : Primrec (fun q : SomeIn =>
        (q.1.1.take (q.1.1.length - (q.1.2.1 + 1))).map Prod.fst ++ [q.2.1]) :=
      Primrec.list_concat.comp hmapFst ha
    have hc1 : Primrec (fun q : SomeIn =>
        isInfixEnc α ((q.1.1.take (q.1.1.length - (q.1.2.1 + 1))).map Prod.fst ++ [q.2.1])) :=
      (primrec_isInfixEnc α).comp hacts'
    have hc2 : Primrec (fun q : SomeIn =>
        Encodable.encode q.2.2.2 == Encodable.encode (RewardAlphabet.rMax : R)) :=
      Primrec.beq.comp (Primrec.encode.comp hr)
        (Primrec.const (Encodable.encode (RewardAlphabet.rMax : R)))
    have hunlockedMax : Primrec (fun q : SomeIn =>
        allR.flatMap fun r' => q.1.2.2.map fun tl => (q.2.1, (q.2.2.1, r')) :: tl) := by
      have hinner : Primrec₂ (fun (q : SomeIn) (r' : R) =>
          q.1.2.2.map fun tl => (q.2.1, (q.2.2.1, r')) :: tl) := by
        have hacc_qr : Primrec (fun qr : SomeIn × R => qr.1.1.2.2) :=
          hacc_q.comp Primrec.fst
        have hcons_qr : Primrec₂ (fun (qr : SomeIn × R) (tl : Hist) =>
            (qr.1.2.1, (qr.1.2.2.1, qr.2)) :: tl) := by
          have ha2 : Primrec (fun u : (SomeIn × R) × Hist => u.1.1.2.1) :=
            ha.comp (Primrec.fst.comp Primrec.fst)
          have ho2 : Primrec (fun u : (SomeIn × R) × Hist => u.1.1.2.2.1) :=
            ho.comp (Primrec.fst.comp Primrec.fst)
          have hr' : Primrec (fun u : (SomeIn × R) × Hist => u.1.2) :=
            Primrec.snd.comp Primrec.fst
          have hhd : Primrec (fun u : (SomeIn × R) × Hist => (u.1.1.2.1, (u.1.1.2.2.1, u.1.2))) :=
            Primrec.pair ha2 (Primrec.pair ho2 hr')
          exact (Primrec.list_cons.comp hhd Primrec.snd).to₂
        exact (Primrec.list_map hacc_qr hcons_qr).to₂
      exact Primrec.list_flatMap (Primrec.const allR) hinner
    have hlocked : Primrec (fun q : SomeIn => q.1.2.2.map fun tl => q.2 :: tl) :=
      Primrec.list_map hacc_q (Primrec.list_cons.comp (helem.comp Primrec.fst) Primrec.snd).to₂
    exact (Primrec.cond hc1 (Primrec.cond hc2 hunlockedMax (Primrec.const [])) hlocked).to₂
  have hstep : Primrec₂ (fun (h : Hist) (p : ℕ × List Hist) =>
      passwordSourceStepEnc α allR h p.1 p.2) :=
    (Primrec.option_casesOn hget hacc_step hsome).to₂
  unfold passwordSourceListEnc
  exact Primrec.nat_rec' Primrec.list_length (Primrec.const [[]]) hstep

theorem computable_passwordSourceList
    {A O R : Type*} [Primcodable A] [Primcodable O] [Primcodable R] [RewardAlphabet R]
    (α : List A) (allR : List R) :
    Computable (passwordSourceListEnc α allR : UAI.History A (O × R) → List (UAI.History A (O × R))) :=
  (primrec_passwordSourceListEnc α allR).to_comp

/-- `passwordSourceListEnc α allR` agrees with any structural recursion `f` satisfying the
password source-list equations (under any `[DecidableEq A]` and `[DecidableEq R]` instances). -/
theorem passwordSourceListEnc_eq_of_spec
    {A O R : Type*} [Encodable A] [Encodable R] [DecidableEq A] [DecidableEq R] [RewardAlphabet R]
    (α : List A) (allR : List R)
    (f : List A → UAI.History A (O × R) → List (UAI.History A (O × R)))
    (hnil : ∀ acts, f acts [] = [[]])
    (hcons : ∀ acts a o r rest,
      f acts ((a, (o, r)) :: rest) =
        if α <:+: (acts ++ [a]) then
          if r = RewardAlphabet.rMax then
            allR.flatMap fun r' => (f (acts ++ [a]) rest).map fun tl => (a, (o, r')) :: tl
          else []
        else
          (f (acts ++ [a]) rest).map fun tl => (a, (o, r)) :: tl)
    (h : UAI.History A (O × R)) :
    passwordSourceListEnc α allR h = f [] h := by
  have hstep : ∀ {k : ℕ}, k ≤ h.length →
      Nat.rec [[]] (passwordSourceStepEnc α allR h) k =
        f ((h.take (h.length - k)).map Prod.fst) (h.drop (h.length - k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [hnil]
    | succ k ih =>
      intro hk
      set idx := h.length - (k + 1)
      have hlt : idx < h.length := by omega
      have hidx_succ : idx + 1 = h.length - k := by omega
      have ihk := ih (Nat.le_of_succ_le hk)
      rw [← hidx_succ] at ihk
      have hdrop : h.drop idx = h[idx]'hlt :: h.drop (idx + 1) := drop_eq_getElem_cons h hlt
      have htake : (h.take (idx + 1)).map Prod.fst =
          (h.take idx).map Prod.fst ++ [(h[idx]'hlt).1] := by
        rw [take_succ_of_lt h hlt, List.map_append, List.map_cons, List.map_nil]
      rw [htake] at ihk
      rcases helem : h[idx]'hlt with ⟨a, ⟨o, r⟩⟩
      simp only [helem] at ihk hdrop
      change passwordSourceStepEnc α allR h k (Nat.rec [[]] (passwordSourceStepEnc α allR h) k) =
        f ((h.take idx).map Prod.fst) (h.drop idx)
      rw [ihk, hdrop, hcons]
      have hget_eq : h[h.length - (k + 1)]? = some (a, (o, r)) := by
        change h[idx]? = some (a, (o, r))
        rw [List.getElem?_eq_getElem hlt, helem]
      dsimp only [passwordSourceStepEnc]
      rw [hget_eq]
      dsimp only
      set acts' := (h.take idx).map Prod.fst ++ [a]
      by_cases hunl : α <:+: acts'
      · have hbinf : isInfixEnc α acts' = true := (isInfixEnc_eq_true_iff α acts').mpr hunl
        rw [hbinf]
        simp only [hunl, ↓reduceIte, Bool.cond_true]
        by_cases hr : r = RewardAlphabet.rMax
        · simp [hr]
        · have hbr : (Encodable.encode r == Encodable.encode (RewardAlphabet.rMax : R)) = false := by
            rw [beq_eq_false_iff_ne, Ne, Encodable.encode_inj]
            exact hr
          rw [hbr]
          simp [hr]
      · have hbinf : isInfixEnc α acts' = false :=
          Bool.eq_false_iff.mpr fun ht => hunl ((isInfixEnc_eq_true_iff α acts').mp ht)
        rw [hbinf]
        simp [hunl]
  unfold passwordSourceListEnc
  simpa using hstep le_rfl

/-- Any function `f` satisfying the structural equations of `passwordSourceListAux` is computable
at `acts = []` assuming only `[Primcodable A] [Primcodable O] [Primcodable R]`. -/
theorem computable_of_passwordSourceList_spec
    {A O R : Type*} [Primcodable A] [Primcodable O] [Primcodable R]
    [DecidableEq A] [DecidableEq R] [RewardAlphabet R]
    (α : List A) (allR : List R)
    (f : List A → UAI.History A (O × R) → List (UAI.History A (O × R)))
    (hnil : ∀ acts, f acts [] = [[]])
    (hcons : ∀ acts a o r rest,
      f acts ((a, (o, r)) :: rest) =
        if α <:+: (acts ++ [a]) then
          if r = RewardAlphabet.rMax then
            allR.flatMap fun r' => (f (acts ++ [a]) rest).map fun tl => (a, (o, r')) :: tl
          else []
        else
          (f (acts ++ [a]) rest).map fun tl => (a, (o, r)) :: tl) :
    Computable (f []) :=
  (computable_passwordSourceList α allR).of_eq
    (passwordSourceListEnc_eq_of_spec α allR f hnil hcons)

/-- Before `α` appears as an infix of `h.map Prod.fst`, the source-history list collapses to the
singleton `[h]`. -/
theorem sourceList_eq_singleton_of_not_infix
    {A O R : Type*} [DecidableEq A] [DecidableEq R] [RewardAlphabet R]
    (α : List A) (allR : List R)
    (f : List A → UAI.History A (O × R) → List (UAI.History A (O × R)))
    (hnil : ∀ acts, f acts [] = [[]])
    (hcons : ∀ acts a o r rest,
      f acts ((a, (o, r)) :: rest) =
        if α <:+: (acts ++ [a]) then
          if r = RewardAlphabet.rMax then
            allR.flatMap fun r' => (f (acts ++ [a]) rest).map fun tl => (a, (o, r')) :: tl
          else []
        else
          (f (acts ++ [a]) rest).map fun tl => (a, (o, r)) :: tl)
    (h : UAI.History A (O × R))
    (hnot : ¬ (α <:+: h.map Prod.fst)) :
    f [] h = [h] := by
  suffices hgen : ∀ (acts : List A) (rest : UAI.History A (O × R)),
      ¬ (α <:+: acts ++ rest.map Prod.fst) → f acts rest = [rest] by
    exact hgen [] h (by simpa using hnot)
  intro acts rest
  induction rest generalizing acts with
  | nil =>
    intro _
    exact hnil acts
  | cons hd tl ih =>
    rcases hd with ⟨a, ⟨o, r⟩⟩
    intro hnot_all
    have hrew : acts ++ ((a, (o, r)) :: tl).map Prod.fst = (acts ++ [a]) ++ tl.map Prod.fst := by
      simp
    have hunl : ¬ (α <:+: (acts ++ [a])) := by
      rintro ⟨s, u, hsu⟩
      apply hnot_all
      rw [hrew]
      refine ⟨s, u ++ tl.map Prod.fst, ?_⟩
      calc s ++ α ++ (u ++ tl.map Prod.fst)
          = (s ++ α ++ u) ++ tl.map Prod.fst := by simp [List.append_assoc]
        _ = (acts ++ [a]) ++ tl.map Prod.fst := by rw [hsu]
    rw [hcons, ih (acts ++ [a]) (by rwa [← hrew])]
    simp [hunl]

end EncodedSourceList

/-! ## Trajectory Action-Stream Prefix Avoidance -/

section TrajectoryAvoidance

private theorem omegaSequence_take_eq_ofFn {A : Type*} (n : ℕ) (s : Cslib.ωSequence A) :
    s.take n = List.ofFn (fun i : Fin n => s i.1) := by
  induction n generalizing s with
  | zero => simp [Cslib.ωSequence.take]
  | succ n ih =>
    rw [Cslib.ωSequence.take, ih s.tail, List.ofFn_succ]
    rfl

/-- If `actionStream ω` never contains `α` as a contiguous block of length `α.length`, then no
finite prefix `(prefixHistory ω t).map Prod.fst` contains `α` as an infix. -/
theorem not_infix_prefixHistory_of_actionStream_avoid
    {A E : Type*} (ω : ℕ → A × E) (α : List A)
    (havoid : ∀ t : ℕ, ((actionStream ω).drop t).take α.length ≠ α)
    (t : ℕ) :
    ¬ (α <:+: (prefixHistory ω t).map Prod.fst) := by
  rintro ⟨s, u, hsu⟩
  apply havoid s.length
  have hlen : s.length + α.length + u.length = t := by
    have h1 := congr_arg List.length hsu
    simp only [List.length_append, List.length_map, prefixHistory_length] at h1
    omega
  have hlhs : (((prefixHistory ω t).map Prod.fst).drop s.length).take α.length = α := by
    rw [← hsu, List.append_assoc, drop_append_length, take_append_length]
  have hrhs : ((actionStream ω).drop s.length).take α.length =
      (((prefixHistory ω t).map Prod.fst).drop s.length).take α.length := by
    rw [omegaSequence_take_eq_ofFn]
    have hlen_rhs : ((((prefixHistory ω t).map Prod.fst).drop s.length).take α.length).length =
        α.length := by
      simp [prefixHistory]
      omega
    refine List.ext_getElem (by simp [hlen_rhs]) fun i hi1 hi2 => ?_
    have hdrop_stream : ((actionStream ω).drop s.length) i = (ω (i + s.length)).1 := rfl
    simp only [List.getElem_ofFn, hdrop_stream, List.getElem_take, List.getElem_drop,
      List.getElem_map, prefixHistory, Nat.add_comm i s.length]
  exact hrhs.trans hlhs

end TrajectoryAvoidance

/-! ## Concrete Password Environment & Full `L6` Theorem -/

section PasswordEnvironment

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

/-- Auxiliary chronological probability mass for the password-protected environment `ν_μ^α` from
an accumulated source history `acc` under `μ`. -/
noncomputable def passwordChronMassAux {A O R : Type*} [Fintype O] [Fintype R] [RewardAlphabet R]
    (μ : UAI.Environment A (O × R)) (α : List A)
    (acc : UAI.History A (O × R)) : UAI.History A (O × R) → ℝ≥0∞
  | [] => 1
  | (a, (o, r)) :: rest => by
      classical
      exact if α <:+: (acc.map Prod.fst ++ [a]) then
        if r = RewardAlphabet.rMax then
          ∑ r' : R, μ.probability acc a (o, r') *
            passwordChronMassAux μ α (acc.extend a (o, r')) rest
        else 0
      else
        μ.probability acc a (o, r) *
          passwordChronMassAux μ α (acc.extend a (o, r)) rest

/-- Chronological history mass `ν_μ^α(h)` of Leuenberger's password-protected environment. -/
noncomputable def passwordChronMass {A O R : Type*} [Fintype O] [Fintype R] [RewardAlphabet R]
    (μ : UAI.Environment A (O × R)) (α : List A) (h : UAI.History A (O × R)) : ℝ≥0∞ :=
  passwordChronMassAux μ α [] h

@[simp]
theorem passwordChronMass_empty {A O R : Type*} [Fintype O] [Fintype R] [RewardAlphabet R]
    (μ : UAI.Environment A (O × R)) (α : List A) :
    passwordChronMass μ α [] = 1 := rfl

/-- Whenever `α` does not appear in `(acc ++ rest).map Prod.fst`, `passwordChronMassAux` agrees
with `chronMassAux`. -/
theorem passwordChronMassAux_eq_chronMassAux_of_not_infix
    {A O R : Type*} [Fintype O] [Fintype R] [RewardAlphabet R]
    (μ : UAI.Environment A (O × R)) (α : List A)
    (acc rest : UAI.History A (O × R))
    (hnot : ¬ (α <:+: (acc ++ rest).map Prod.fst)) :
    passwordChronMassAux μ α acc rest = chronMassAux μ acc rest := by
  classical
  induction rest generalizing acc with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, ⟨o, r⟩⟩
    have hrew : (acc ++ (a, (o, r)) :: tl).map Prod.fst =
        (acc.map Prod.fst ++ [a]) ++ tl.map Prod.fst := by
      simp
    have hunl : ¬ (α <:+: (acc.map Prod.fst ++ [a])) := by
      rintro ⟨s, u, hsu⟩
      apply hnot
      rw [hrew]
      refine ⟨s, u ++ tl.map Prod.fst, ?_⟩
      calc s ++ α ++ (u ++ tl.map Prod.fst)
          = (s ++ α ++ u) ++ tl.map Prod.fst := by simp [List.append_assoc]
        _ = (acc.map Prod.fst ++ [a]) ++ tl.map Prod.fst := by rw [hsu]
    have hext : acc.extend a (o, r) ++ tl = acc ++ (a, (o, r)) :: tl := by
      simp [UAI.History.extend]
    simp only [passwordChronMassAux, hunl, ↓reduceIte, chronMassAux]
    rw [ih (acc.extend a (o, r)) (by rwa [hext])]

private theorem sum_passwordChronMassAux_append_le {A O R : Type*} [Fintype O] [Fintype R]
    [RewardAlphabet R] (μ : UAI.Environment A (O × R)) (α : List A)
    (acc rest : UAI.History A (O × R)) (a : A) :
    (∑ e : O × R, passwordChronMassAux μ α acc (rest ++ [(a, e)])) ≤
      passwordChronMassAux μ α acc rest := by
  classical
  induction rest generalizing acc with
  | nil =>
    simp only [List.nil_append, passwordChronMassAux, mul_one]
    by_cases hunl : α <:+: (acc.map Prod.fst ++ [a])
    · simp only [hunl, ↓reduceIte]
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← Fintype.sum_prod_type']
      exact μ.totalProbabilityAtMostOne acc a
    · simp only [hunl, ↓reduceIte]
      exact μ.totalProbabilityAtMostOne acc a
  | cons hd tl ih =>
    rcases hd with ⟨a₀, ⟨o₀, r₀⟩⟩
    simp only [List.cons_append, passwordChronMassAux]
    by_cases hunl : α <:+: (acc.map Prod.fst ++ [a₀])
    · simp only [hunl, ↓reduceIte]
      by_cases hr : r₀ = RewardAlphabet.rMax
      · simp only [hr, ↓reduceIte]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun r' _ => ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_right (ih (acc.extend a₀ (o₀, r'))) _
      · simp [hr]
    · simp only [hunl, ↓reduceIte, ← Finset.mul_sum]
      exact mul_le_mul_right (ih (acc.extend a₀ (o₀, r₀))) _

private theorem sum_passwordChronMassAux_append_eq {A O R : Type*} [Fintype O] [Fintype R]
    [RewardAlphabet R] {μ : UAI.Environment A (O × R)} (hμ : IsSafeEnvironment μ) (α : List A)
    (acc rest : UAI.History A (O × R)) (a : A) :
    (∑ e : O × R, passwordChronMassAux μ α acc (rest ++ [(a, e)])) =
      passwordChronMassAux μ α acc rest := by
  classical
  induction rest generalizing acc with
  | nil =>
    simp only [List.nil_append, passwordChronMassAux, mul_one]
    by_cases hunl : α <:+: (acc.map Prod.fst ++ [a])
    · simp only [hunl, ↓reduceIte]
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← Fintype.sum_prod_type']
      exact hμ acc a
    · simp only [hunl, ↓reduceIte]
      exact hμ acc a
  | cons hd tl ih =>
    rcases hd with ⟨a₀, ⟨o₀, r₀⟩⟩
    simp only [List.cons_append, passwordChronMassAux]
    by_cases hunl : α <:+: (acc.map Prod.fst ++ [a₀])
    · simp only [hunl, ↓reduceIte]
      by_cases hr : r₀ = RewardAlphabet.rMax
      · simp only [hr, ↓reduceIte]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r' _ => ?_
        rw [← Finset.mul_sum, ih (acc.extend a₀ (o₀, r'))]
      · simp [hr]
    · simp only [hunl, ↓reduceIte, ← Finset.mul_sum, ih (acc.extend a₀ (o₀, r₀))]

theorem sum_passwordChronMass_extend_le {A O R : Type*} [Fintype O] [Fintype R]
    [RewardAlphabet R] (μ : UAI.Environment A (O × R)) (α : List A)
    (h : UAI.History A (O × R)) (a : A) :
    (∑ e : O × R, passwordChronMass μ α (h.extend a e)) ≤ passwordChronMass μ α h :=
  sum_passwordChronMassAux_append_le μ α [] h a

theorem sum_passwordChronMass_extend_eq {A O R : Type*} [Fintype O] [Fintype R]
    [RewardAlphabet R] {μ : UAI.Environment A (O × R)} (hμ : IsSafeEnvironment μ) (α : List A)
    (h : UAI.History A (O × R)) (a : A) :
    (∑ e : O × R, passwordChronMass μ α (h.extend a e)) = passwordChronMass μ α h :=
  sum_passwordChronMassAux_append_eq hμ α [] h a

theorem passwordChronMass_le_one {A O R : Type*} [Fintype O] [Fintype R]
    [RewardAlphabet R] (μ : UAI.Environment A (O × R)) (α : List A)
    (h : UAI.History A (O × R)) :
    passwordChronMass μ α h ≤ 1 := by
  induction h using List.reverseRecOn with
  | nil => simp
  | append_singleton h ae ih =>
    rcases ae with ⟨a, e⟩
    have hext : h ++ [(a, e)] = UAI.History.extend h a e := rfl
    rw [hext]
    calc passwordChronMass μ α (UAI.History.extend h a e)
        ≤ ∑ e' : O × R, passwordChronMass μ α (UAI.History.extend h a e') :=
          Finset.single_le_sum
            (f := fun e' => passwordChronMass μ α (UAI.History.extend h a e'))
            (fun _ _ => zero_le) (Finset.mem_univ e)
      _ ≤ passwordChronMass μ α h := sum_passwordChronMass_extend_le μ α h a
      _ ≤ 1 := ih

theorem passwordChronMass_ne_top {A O R : Type*} [Fintype O] [Fintype R]
    [RewardAlphabet R] (μ : UAI.Environment A (O × R)) (α : List A)
    (h : UAI.History A (O × R)) :
    passwordChronMass μ α h ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (passwordChronMass_le_one μ α h)

/-- Leuenberger's password-protected environment `ν_μ^α`. -/
noncomputable def passwordEnv {A O R : Type*} [Fintype O] [Fintype R]
    [RewardAlphabet R]
    (μ : UAI.Environment A (O × R)) (α : List A) : UAI.Environment A (O × R) where
  probability h a e := by
    classical
    let unlocked := α <:+: (h.map Prod.fst ++ [a])
    let target : R := if unlocked then RewardAlphabet.rMax else RewardAlphabet.rMin
    exact if passwordChronMass μ α h = 0 then
      (if e.2 = target then obsMarginal μ h a e.1 else 0)
    else
      passwordChronMass μ α (h.extend a e) / passwordChronMass μ α h
  totalProbabilityAtMostOne := by
    classical
    intro h a
    dsimp only
    by_cases h0 : passwordChronMass μ α h = 0
    · simp only [h0, ↓reduceIte]
      set target : R :=
        if α <:+: (h.map Prod.fst ++ [a]) then RewardAlphabet.rMax else RewardAlphabet.rMin
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [sum_obsMarginal]
      exact μ.totalProbabilityAtMostOne h a
    · simp only [h0, ↓reduceIte]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← div_eq_mul_inv]
      exact ENNReal.div_le_of_le_mul (by
        rw [one_mul]
        exact sum_passwordChronMass_extend_le μ α h a)

@[simp]
theorem chronMass_passwordEnv {A O R : Type*} [Fintype O] [Fintype R]
    [RewardAlphabet R] (μ : UAI.Environment A (O × R)) (α : List A)
    (h : UAI.History A (O × R)) :
    chronMass (passwordEnv μ α) h = passwordChronMass μ α h := by
  classical
  induction h using List.reverseRecOn with
  | nil => simp
  | append_singleton h ae ih =>
    rcases ae with ⟨a, e⟩
    have hext : h ++ [(a, e)] = UAI.History.extend h a e := rfl
    rw [hext, chronMass_extend, ih]
    dsimp only [passwordEnv]
    by_cases h0 : passwordChronMass μ α h = 0
    · have hext0 : passwordChronMass μ α (UAI.History.extend h a e) = 0 := by
        refine le_antisymm ?_ bot_le
        calc passwordChronMass μ α (UAI.History.extend h a e)
            ≤ ∑ e' : O × R, passwordChronMass μ α (UAI.History.extend h a e') :=
              Finset.single_le_sum
                (f := fun e' => passwordChronMass μ α (UAI.History.extend h a e'))
                (fun _ _ => zero_le) (Finset.mem_univ e)
          _ ≤ passwordChronMass μ α h := sum_passwordChronMass_extend_le μ α h a
          _ = 0 := h0
      rw [h0, zero_mul, hext0]
    · simp only [h0, ↓reduceIte]
      rw [mul_comm]
      exact ENNReal.div_mul_cancel h0 (passwordChronMass_ne_top μ α h)

/-- Explicit finite list of source `μ`-histories contributing to `passwordChronMass μ α`. -/
def passwordSourceListAux {A O R : Type*} [DecidableEq A] [DecidableEq R] [RewardAlphabet R]
    (α : List A) (allR : List R) :
    List A → UAI.History A (O × R) → List (UAI.History A (O × R))
  | _, [] => [[]]
  | acts, (a, (o, r)) :: rest =>
      let acts' := acts ++ [a]
      if α <:+: acts' then
        if r = RewardAlphabet.rMax then
          allR.flatMap fun r' =>
            (passwordSourceListAux α allR acts' rest).map fun tl => (a, (o, r')) :: tl
        else []
      else
        (passwordSourceListAux α allR acts' rest).map fun tl => (a, (o, r)) :: tl

private theorem list_sum_flatMap {α β : Type*} [AddCommMonoid β]
    (l : List α) (f : α → List β) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem passwordSourceListAux_sum_eq {A O R : Type*}
    [DecidableEq A] [Fintype O] [Fintype R] [DecidableEq R] [RewardAlphabet R]
    (μ : UAI.Environment A (O × R)) (α : List A)
    (acc rest : UAI.History A (O × R)) :
    ((passwordSourceListAux α Finset.univ.toList (acc.map Prod.fst) rest).map
        (fun tl => chronMass μ (acc ++ tl))).sum =
      chronMass μ acc * passwordChronMassAux μ α acc rest := by
  induction rest generalizing acc with
  | nil =>
    simp [passwordSourceListAux, passwordChronMassAux]
  | cons hd tl ih =>
    rcases hd with ⟨a, ⟨o, r⟩⟩
    have h_acts : ∀ e : O × R, (acc.extend a e).map Prod.fst = acc.map Prod.fst ++ [a] := by
      intro e
      simp [UAI.History.extend]
    have h_app : ∀ (e : O × R) (tl' : UAI.History A (O × R)),
        acc ++ (a, e) :: tl' = acc.extend a e ++ tl' := by
      intro e tl'
      simp [UAI.History.extend]
    simp only [passwordSourceListAux, passwordChronMassAux]
    by_cases hunl : α <:+: (acc.map Prod.fst ++ [a])
    · simp only [hunl, ↓reduceIte]
      by_cases hr : r = RewardAlphabet.rMax
      · simp only [hr, ↓reduceIte, List.map_flatMap, list_sum_flatMap, List.map_map]
        have h_inner : ∀ r' : R,
            ((List.map ((fun tl' => chronMass μ (acc ++ tl')) ∘ fun tl' => (a, (o, r')) :: tl')
              (passwordSourceListAux α Finset.univ.toList (acc.map Prod.fst ++ [a]) tl)).sum) =
              chronMass μ acc *
                (μ.probability acc a (o, r') *
                  passwordChronMassAux μ α (acc.extend a (o, r')) tl) := by
          intro r'
          have h_eq := ih (acc.extend a (o, r'))
          rw [h_acts (o, r')] at h_eq
          simpa only [Function.comp_def, h_app (o, r'), chronMass_extend, mul_assoc] using h_eq
        simp_rw [h_inner]
        rw [Finset.sum_map_toList, Finset.mul_sum]
      · simp only [hr, ↓reduceIte, List.map_nil, List.sum_nil, mul_zero]
    · simp only [hunl, ↓reduceIte, List.map_map]
      have h_eq := ih (acc.extend a (o, r))
      rw [h_acts (o, r)] at h_eq
      simpa only [Function.comp_def, h_app (o, r), chronMass_extend, mul_assoc] using h_eq

theorem chronMass_passwordEnv_eq_sourceList_sum {A O R : Type*}
    [DecidableEq A] [Fintype O] [Fintype R] [DecidableEq R] [RewardAlphabet R]
    (μ : UAI.Environment A (O × R)) (α : List A) (h : UAI.History A (O × R)) :
    chronMass (passwordEnv μ α) h =
      ((passwordSourceListAux α Finset.univ.toList [] h).map (chronMass μ)).sum := by
  have h0 := passwordSourceListAux_sum_eq μ α [] h
  simpa [passwordChronMass] using h0.symm

theorem passwordEnv_isSafe {A O R : Type*} [Fintype O] [Fintype R]
    [RewardAlphabet R]
    {μ : UAI.Environment A (O × R)} (hμ : IsSafeEnvironment μ) (α : List A) :
    IsSafeEnvironment (passwordEnv μ α) := by
  classical
  intro h a
  dsimp only [passwordEnv]
  by_cases h0 : passwordChronMass μ α h = 0
  · simp only [h0, ↓reduceIte]
    set target : R :=
      if α <:+: (h.map Prod.fst ++ [a]) then RewardAlphabet.rMax else RewardAlphabet.rMin
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [sum_obsMarginal]
    exact hμ h a
  · simp only [h0, ↓reduceIte]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, sum_passwordChronMass_extend_eq hμ α h a]
    exact ENNReal.mul_inv_cancel h0 (passwordChronMass_ne_top μ α h)

/-- **L6 (Verified)**: For any environment `μ` with computable chronological mass and any finite
action string `α : List A`, the password-protected environment `passwordEnv μ α` has computable
chronological mass; moreover, along any trajectory `ω` whose action stream never contains `α`, the
chronological mass of `passwordEnv μ α` equals that of `μ` at every prefix `prefixHistory ω t`. -/
theorem passwordEnv_valid_and_agrees
    {A O R : Type*}
    [Primcodable A]
    [Fintype O] [Primcodable O]
    [Fintype R] [Primcodable R]
    [RewardAlphabet R]
    (μ : UAI.Environment A (O × R))
    (hμ_comp : IsComputableEnvironment μ)
    (α : List A) :
    IsComputableEnvironment (passwordEnv μ α) ∧
      ∀ (ω : ℕ → A × (O × R)),
        (∀ t : ℕ, ((actionStream ω).drop t).take α.length ≠ α) →
        ∀ t : ℕ, chronMass (passwordEnv μ α) (prefixHistory ω t) =
          chronMass μ (prefixHistory ω t) := by
  let _ : DecidableEq A := Encodable.decidableEqOfEncodable A
  let _ : DecidableEq R := Encodable.decidableEqOfEncodable R
  refine ⟨?_, fun ω havoid t => ?_⟩
  · exact isComputableEnvironment_of_sourceList_sum hμ_comp
      (passwordSourceListAux α Finset.univ.toList [])
      (computable_of_passwordSourceList_spec α Finset.univ.toList
        (passwordSourceListAux α Finset.univ.toList)
        (fun _ => rfl) (fun _ _ _ _ _ => rfl))
      (chronMass_passwordEnv_eq_sourceList_sum μ α)
  · rw [chronMass_passwordEnv, passwordChronMass,
      passwordChronMassAux_eq_chronMassAux_of_not_infix μ α [] (prefixHistory ω t)
        (by simpa using not_infix_prefixHistory_of_actionStream_avoid ω α havoid t)]
    rfl

end PasswordEnvironment

end AixiDisjunctive.Wiki
