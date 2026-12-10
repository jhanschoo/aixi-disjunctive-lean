import AixiDisjunctive.Spec.BayesianAIXI
import AixiDisjunctive.Spec.ComputableEnv
import KolmogorovMathlib.Prefix.OptimalExistence

/-!
# Specification Audit — `AixiDisjunctive.Spec.ComputableEnv`

Adversarial audit of `AixiDisjunctive/Spec/ComputableEnv.lean` against
`docs/reference/leuenberger_2026_main.tex`:

1. **Two-Sided `ℝ≥0∞` Dyadic Approximation vs. Real Absolute Error**:
   - `dyadic_approx_ennreal_iff_real`: for `m ≤ 1`,
     `(dyadicValue q s ≤ m + dyadicValue 1 s ∧ m ≤ dyadicValue q s + dyadicValue 1 s) ↔
      |(q : ℝ) / 2^s - m.toReal| ≤ 1 / 2^s`, confirming zero `ℝ≥0∞` truncated-subtraction artifact.
2. **Constructive `IsComputableEnvironment` & `CompSafeEnv` Witness**:
   - Explicit environment `constMinEnv : UAI.Environment Bool (Unit × Bool)` proved safe,
     `AlwaysMinimalReward`, and `IsComputableEnvironment` via `Nat.Partrec.Code.exists_code`,
     yielding an explicit inhabitant `constMinCompSafeEnv : CompSafeEnv Bool (Unit × Bool)`.
3. **Extensional Quotient Necessity (No Double-Counting Unreachable Branches)**:
   - Two distinct safe computable environments `constMinEnv ≠ constMinEnvUnreachDiff` differing on a
     `0`-mass history share identical `chronMass`, identical computable indices `c`, and project to
     the *same* element of `CompSafeEnv` (preventing infinite duplicate weights in Kraft's sum).
4. **Prior Positivity & Kraft Subnormalization under `exists_isOptimalPrefixConditional`**:
   - End-to-end witness `(U, hU)` where every `q : CompSafeEnv Bool (Unit × Bool)` has
     `0 < weight q ≤ 1` and `0 < mixtureChronMass (compSafeMixture U _) []`, plus formal refutation
     of Paper Def. 7 / Def. 14's positive-exponent typo `2^{K(ν)}`.
-/

namespace AixiDisjunctive.SpecAudit

open scoped ENNReal BigOperators

/-! ## 1. Equivalence of `ℝ≥0∞` Two-Sided Dyadic Bound with Real `|q / 2^s - m.toReal| ≤ 2^(-s)` -/

private theorem dyadicValue_ne_top (q s : ℕ) : Kolmogorov.dyadicValue q s ≠ ⊤ := by
  unfold Kolmogorov.dyadicValue
  apply ENNReal.mul_ne_top ENNReal.coe_ne_top
  apply ENNReal.inv_ne_top.mpr
  simp

private theorem toReal_dyadicValue (q s : ℕ) :
    (Kolmogorov.dyadicValue q s).toReal = (q : ℝ) / (2 : ℝ) ^ s := by
  unfold Kolmogorov.dyadicValue
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow]
  simp

/-- For any probability mass `m : ℝ≥0∞` with `m ≤ 1`, the `ℝ≥0∞` two-sided dyadic bound in
`IsComputableEnvironmentIndex` is *equivalent* to the standard real-valued error bound
`|(q : ℝ) / 2^s - m.toReal| ≤ 1 / 2^s`. -/
theorem dyadic_approx_ennreal_iff_real {m : ℝ≥0∞} (hm : m ≤ 1) (q s : ℕ) :
    (Kolmogorov.dyadicValue q s ≤ m + Kolmogorov.dyadicValue 1 s ∧
      m ≤ Kolmogorov.dyadicValue q s + Kolmogorov.dyadicValue 1 s) ↔
      |(q : ℝ) / (2 : ℝ) ^ s - m.toReal| ≤ 1 / (2 : ℝ) ^ s := by
  have hm_top : m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hm
  have hq_top : Kolmogorov.dyadicValue q s ≠ ⊤ := dyadicValue_ne_top q s
  have h1_top : Kolmogorov.dyadicValue 1 s ≠ ⊤ := dyadicValue_ne_top 1 s
  have hm1_top : m + Kolmogorov.dyadicValue 1 s ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hm_top, h1_top⟩
  have hq1_top : Kolmogorov.dyadicValue q s + Kolmogorov.dyadicValue 1 s ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hq_top, h1_top⟩
  rw [← ENNReal.toReal_le_toReal hq_top hm1_top,
    ← ENNReal.toReal_le_toReal hm_top hq1_top,
    ENNReal.toReal_add hm_top h1_top,
    ENNReal.toReal_add hq_top h1_top,
    toReal_dyadicValue q s, toReal_dyadicValue 1 s]
  simp only [Nat.cast_one, abs_le]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-! ## 2. Concrete Constructive `IsComputableEnvironment` & `CompSafeEnv` Witness -/

/-- Local binary `RewardAlphabet` instance for `ComputableEnvAudit`. -/
local instance instComputableAuditRewardAlphabetBool : RewardAlphabet Bool where
  val b := if b then 1 else 0
  rMin := false
  rMax := true
  val_rMin := by simp
  val_rMax := by simp
  val_bounds b := by cases b <;> simp

/-- Canonical deterministic safe minimal-reward environment: always emits `((), false)`. -/
noncomputable def constMinEnv : UAI.Environment Bool (Unit × Bool) where
  probability _ _ p := if p = ((), false) then 1 else 0
  totalProbabilityAtMostOne _ _ := by simp [Finset.sum_ite_eq']

theorem constMinEnv_isSafe : IsSafeEnvironment constMinEnv := by
  intro h a
  simp [constMinEnv, Finset.sum_ite_eq']

theorem constMinEnv_alwaysMinimal : AlwaysMinimalReward constMinEnv := by
  intro h a o r hr
  have hr_true : r = true := by
    cases r with
    | false => exfalso; exact hr (by simp [RewardAlphabet.val])
    | true => rfl
  subst hr_true
  rw [chronMass_extend]
  simp [constMinEnv]

/-- Boolean test checking whether every recorded percept in `h` had minimal reward `false`. -/
def allFalseHistory (h : UAI.History Bool (Unit × Bool)) : Bool :=
  h.foldr (fun p acc => (!p.2.2) && acc) true

private theorem allFalseHistory_append_singleton (h : UAI.History Bool (Unit × Bool))
    (a : Bool) (e : Unit × Bool) :
    allFalseHistory (h ++ [(a, e)]) = (allFalseHistory h && (!e.2)) := by
  induction h with
  | nil => simp [allFalseHistory]
  | cons hd tl ih =>
    simp only [List.cons_append, allFalseHistory, List.foldr_cons] at ih ⊢
    rw [ih, Bool.and_assoc]

private theorem chronMass_constMinEnv_eq (h : UAI.History Bool (Unit × Bool)) :
    chronMass constMinEnv h = if allFalseHistory h then 1 else 0 := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h ae ih =>
    rcases ae with ⟨a, ⟨⟨⟩, r⟩⟩
    have hext : h ++ [(a, ((), r))] = UAI.History.extend h a ((), r) := rfl
    rw [allFalseHistory_append_singleton, hext, chronMass_extend, ih]
    cases h_all : allFalseHistory h <;> cases r <;> simp [constMinEnv]

/-- Primitive-recursive `2^s` helper `pow2Rec s = 2 ^ s`. -/
def pow2Rec (s : ℕ) : ℕ :=
  Nat.rec 1 (fun _ ih => ih + ih) s

private theorem pow2Rec_eq_pow (s : ℕ) : pow2Rec s = 2 ^ s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    change pow2Rec s + pow2Rec s = 2 ^ (s + 1)
    rw [ih, Nat.pow_succ]
    omega

private theorem pow2Rec_primrec : Primrec pow2Rec := by
  unfold pow2Rec
  exact Primrec.nat_rec' Primrec.id (Primrec.const 1)
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

private theorem allFalseHistory_primrec : Primrec allFalseHistory := by
  unfold allFalseHistory
  have hh : Primrec₂ (fun (_ : UAI.History Bool (Unit × Bool))
      (pa : (Bool × (Unit × Bool)) × Bool) => (!pa.1.2.2) && pa.2) :=
    Primrec.and.comp
      (Primrec.not.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.id (Primrec.const true) hh

/-- Exact dyadic numerator for `chronMass constMinEnv h` at precision `s`. -/
def constMinApprox (h : UAI.History Bool (Unit × Bool)) (s : ℕ) : ℕ :=
  if allFalseHistory h then pow2Rec s else 0

private theorem constMinApprox_computable :
    Computable₂ constMinApprox := by
  have hprim : Primrec (fun p : UAI.History Bool (Unit × Bool) × ℕ =>
      constMinApprox p.1 p.2) := by
    unfold constMinApprox
    exact (Primrec.cond (allFalseHistory_primrec.comp Primrec.fst)
      (pow2Rec_primrec.comp Primrec.snd) (Primrec.const 0)).of_eq
      (fun p => cond_eq_ite _ _ _)
  exact hprim.to_comp

private theorem dyadicValue_constMinApprox (h : UAI.History Bool (Unit × Bool)) (s : ℕ) :
    Kolmogorov.dyadicValue (constMinApprox h s) s = chronMass constMinEnv h := by
  rw [chronMass_constMinEnv_eq]
  unfold constMinApprox
  cases allFalseHistory h with
  | false =>
    unfold Kolmogorov.dyadicValue
    simp
  | true =>
    simp only [↓reduceIte, pow2Rec_eq_pow]
    unfold Kolmogorov.dyadicValue
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact ENNReal.mul_inv_cancel (pow_ne_zero s (by norm_num)) (ENNReal.pow_ne_top (by norm_num))

/-- `constMinEnv` has computable chronological mass (`IsComputableEnvironment constMinEnv`). -/
theorem constMinEnv_isComputable : IsComputableEnvironment constMinEnv := by
  let DecType := UAI.History Bool (Unit × Bool) × ℕ
  have hcomp_nat : Computable (fun n : ℕ =>
      constMinApprox ((Encodable.decode n : Option DecType).getD ([], 0)).1
        ((Encodable.decode n : Option DecType).getD ([], 0)).2) := by
    have hd : Computable (fun n : ℕ =>
        (Encodable.decode n : Option DecType).getD ([], 0)) :=
      Computable.option_getD Computable.decode (Computable.const ([], 0))
    exact constMinApprox_computable.comp
      (Computable.fst.comp hd) (Computable.snd.comp hd)
  rcases Nat.Partrec.Code.exists_code.mp hcomp_nat.partrec with ⟨e, he⟩
  refine ⟨Encodable.encode e, fun h s => ?_⟩
  refine ⟨constMinApprox h s, ?_, ?_, ?_⟩
  · rw [Denumerable.ofNat_encode e]
    have he2 := congr_fun he (Encodable.encode (h, s))
    have heval : e.eval (Encodable.encode (h, s)) = Part.some (constMinApprox h s) := by
      have hd2 : (Encodable.decode (Encodable.encode (h, s)) : Option DecType).getD ([], 0) =
          (h, s) := by
        rw [Encodable.encodek]
        rfl
      rw [he2]
      simp
      exact congr_arg₂ constMinApprox (congr_arg Prod.fst hd2) (congr_arg Prod.snd hd2)
    rw [heval]
    exact Part.mem_some _
  · rw [dyadicValue_constMinApprox]
    exact le_self_add
  · rw [dyadicValue_constMinApprox]
    exact le_self_add

/-- Explicit constructive inhabitant of `CompSafeEnv Bool (Unit × Bool)`. -/
noncomputable def constMinCompSafeEnv : CompSafeEnv Bool (Unit × Bool) :=
  CompSafeEnv.mk constMinEnv constMinEnv_isSafe constMinEnv_isComputable

/-! ## 3. Extensional Quotient Necessity (No Double-Counting Unreachable Branches) -/

/-- Variant of `constMinEnv` differing *only* on the unreachable history `[(false, ((), true))]`. -/
noncomputable def constMinEnvUnreachDiff : UAI.Environment Bool (Unit × Bool) where
  probability h _ p :=
    if h = [(false, ((), true))] then
      if p = ((), true) then 1 else 0
    else
      if p = ((), false) then 1 else 0
  totalProbabilityAtMostOne h _ := by
    by_cases hh : h = [(false, ((), true))] <;> simp [hh, Finset.sum_ite_eq']

theorem constMinEnvUnreachDiff_isSafe : IsSafeEnvironment constMinEnvUnreachDiff := by
  intro h a
  by_cases hh : h = [(false, ((), true))] <;>
    simp [constMinEnvUnreachDiff, hh, Finset.sum_ite_eq']

theorem chronMass_constMinEnv_eq_unreachDiff :
    chronMass constMinEnv = chronMass constMinEnvUnreachDiff := by
  funext h
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h ae ih =>
    rcases ae with ⟨a, e⟩
    have hext : h ++ [(a, e)] = UAI.History.extend h a e := rfl
    rw [hext, chronMass_extend, chronMass_extend, ← ih]
    by_cases hh : h = [(false, ((), true))]
    · subst hh
      have h0 : chronMass constMinEnv [(false, ((), true))] = 0 := by
        rw [chronMass_constMinEnv_eq]
        rfl
      simp [h0]
    · simp [constMinEnv, constMinEnvUnreachDiff, hh]

theorem constMinEnvUnreachDiff_isComputable :
    IsComputableEnvironment constMinEnvUnreachDiff := by
  rcases constMinEnv_isComputable with ⟨c, hc⟩
  exact ⟨c, hc.congr chronMass_constMinEnv_eq_unreachDiff⟩

/-- Syntactically distinct safe computable environments differing only on unreachable zero-mass
histories share the exact same computable indices and are identified in `CompSafeEnv`. Without this
quotient, infinitely many `UAI.Environment`s would share a single program index `c`, violating
injectivity in `tsum_complexityWeight_compSafeEnv_le_one`. -/
theorem compSafeEnv_quotient_identifies_unreachable_variants :
    constMinEnv ≠ constMinEnvUnreachDiff ∧
      (∀ c : ℕ, IsComputableEnvironmentIndex constMinEnv c ↔
        IsComputableEnvironmentIndex constMinEnvUnreachDiff c) ∧
      CompSafeEnv.mk constMinEnv constMinEnv_isSafe constMinEnv_isComputable =
        CompSafeEnv.mk constMinEnvUnreachDiff constMinEnvUnreachDiff_isSafe
          constMinEnvUnreachDiff_isComputable := by
  have hne : constMinEnv ≠ constMinEnvUnreachDiff := by
    intro heq
    have hp := congr_arg
      (fun ν : UAI.Environment Bool (Unit × Bool) =>
        ν.probability [(false, ((), true))] false ((), true)) heq
    simp [constMinEnv, constMinEnvUnreachDiff] at hp
  refine ⟨hne, fun c => ⟨fun hc => hc.congr chronMass_constMinEnv_eq_unreachDiff,
    fun hc => hc.congr chronMass_constMinEnv_eq_unreachDiff.symm⟩, ?_⟩
  exact Quotient.sound chronMass_constMinEnv_eq_unreachDiff

/-! ## 4. Prior Positivity & Kraft Subnormalization under `exists_isOptimalPrefixConditional` -/

/-- Using `Kolmogorov.exists_isOptimalPrefixConditional`, there exists an optimal conditional prefix
machine `U` such that every equivalence class `q : CompSafeEnv Bool (Unit × Bool)` receives strictly
positive complexity weight `0 < 2^{-K(q)} ≤ 1`, the total mixture weight satisfies Kraft's bound
`≤ 1`, and the universal mixture `compSafeMixture` has strictly positive empty-history mass. -/
theorem exists_optimal_compSafeMixture_weights_pos_and_kraft :
    ∃ (U : Kolmogorov.Map) (hU : Kolmogorov.IsOptimalPrefixConditional U),
      (∀ q : CompSafeEnv Bool (Unit × Bool),
        0 < (compSafeMixture U hU.isPrefixDecompressor).weight q ∧
          (compSafeMixture U hU.isPrefixDecompressor).weight q ≤ 1) ∧
      (∑' q : CompSafeEnv Bool (Unit × Bool),
        (compSafeMixture U hU.isPrefixDecompressor).weight q ≤ 1) ∧
      0 < mixtureChronMass (compSafeMixture (A := Bool) (E := Unit × Bool)
        U hU.isPrefixDecompressor) [] := by
  obtain ⟨U, hU⟩ := Kolmogorov.exists_isOptimalPrefixConditional
  let M := compSafeMixture (A := Bool) (E := Unit × Bool) U hU.isPrefixDecompressor
  have hkraft : (∑' q : CompSafeEnv Bool (Unit × Bool), M.weight q) ≤ 1 :=
    M.weight_le_one
  have hq_bounds : ∀ q : CompSafeEnv Bool (Unit × Bool),
      0 < M.weight q ∧ M.weight q ≤ 1 := by
    intro q
    have hfin : computableEnvComplexity U q ≠ ⊤ :=
      computableEnvComplexity_ne_top U hU q
    have hpos : 0 < M.weight q :=
      (Kolmogorov.complexityWeight_pos_iff (computableEnvComplexity U q)).mpr hfin
    have hle : M.weight q ≤ 1 :=
      le_trans (ENNReal.le_tsum q) hkraft
    exact ⟨hpos, hle⟩
  have hm_ne : mixtureChronMass M [] ≠ 0 :=
    mixtureChronMass_ne_zero_of_term_pos M constMinCompSafeEnv []
    (ne_of_gt (hq_bounds constMinCompSafeEnv).1)
    (by simp)
  exact ⟨U, hU, hq_bounds, hkraft, pos_iff_ne_zero.mpr hm_ne⟩

/-- **Paper Def. 7 & Def. 14 Sign Typo Witness** (`leuenberger_2026_main.tex`, lines 818 & 1325):
Paper writes `ξ_comp := ∑_{ν ∈ M_comp} ν · 2^{K(ν)}` instead of `2^{-K(ν)}`. For any complexity
`k ≥ 1`, `(2 : ℝ≥0∞) ^ k > 1`, whereas `Kolmogorov.complexityWeight (k : ENat) = (2⁻¹)^k ≤ 1`. -/
theorem paper_positive_exponent_typo_exceeds_one {k : ℕ} (hk : 1 ≤ k) :
    (1 : ℝ≥0∞) < (2 : ℝ≥0∞) ^ k ∧
      Kolmogorov.complexityWeight (k : ENat) ≤ 1 := by
  refine ⟨?_, ?_⟩
  · have h2 : (1 : ℕ) < 2 ^ k := Nat.one_lt_two_pow (by omega)
    exact_mod_cast h2
  · have hle : ((0 : ℕ) : ENat) ≤ (k : ENat) := zero_le
    calc Kolmogorov.complexityWeight (k : ENat)
        ≤ Kolmogorov.complexityWeight ((0 : ℕ) : ENat) := Kolmogorov.complexityWeight_le_of_le hle
      _ ≤ 1 := by
          rw [Kolmogorov.complexityWeight_coe]
          simp

end AixiDisjunctive.SpecAudit

#print axioms AixiDisjunctive.SpecAudit.dyadic_approx_ennreal_iff_real
#print axioms AixiDisjunctive.SpecAudit.constMinEnv_isSafe
#print axioms AixiDisjunctive.SpecAudit.constMinEnv_alwaysMinimal
#print axioms AixiDisjunctive.SpecAudit.constMinEnv_isComputable
#print axioms AixiDisjunctive.SpecAudit.constMinCompSafeEnv
#print axioms AixiDisjunctive.SpecAudit.compSafeEnv_quotient_identifies_unreachable_variants
#print axioms AixiDisjunctive.SpecAudit.exists_optimal_compSafeMixture_weights_pos_and_kraft
#print axioms AixiDisjunctive.SpecAudit.paper_positive_exponent_typo_exceeds_one
