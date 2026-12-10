import AixiDisjunctive.Spec
import KolmogorovMathlib.Prefix.OptimalExistence

/-!
# Specification Audit — `AixiDisjunctive.Spec.TrajectoryMeasure` & Joint `Challenge.lean` Non-Vacuity

Adversarial audit of `AixiDisjunctive/Spec/TrajectoryMeasure.lean` and joint hypothesis
satisfiability of `AixiDisjunctive.aixi_minimal_reward_disjunctive_ae` (`Challenge.lean`):

1. **Exact Ionescu–Tulcea Prefix Cylinder Probability Formula**:
   - Defines `IsPolicyConsistent f h` (every recorded action in `h` equals `f` applied to its
     preceding prefix);
   - Proves `trajectoryMeasure_prefixHistory_eq`:
     `trajectoryMeasure μ hμ f {ω | prefixHistory ω h.length = h} =
       if IsPolicyConsistent f h then chronMass μ h else 0`,
     verifying there is *zero* off-by-one discrepancy between `Finset.Iic n` in `stepKernel` /
     `segmentToHistory` and `Fin t` in `prefixHistory`;
   - Deduces `ae_actionStream_eq_policy_and_chronMass_ne_zero`:
     `∀ᵐ ω ∂(trajectoryMeasure μ hμ f),
       ∀ t : ℕ, actionStream ω t = f (prefixHistory ω t) ∧ chronMass μ (prefixHistory ω t) ≠ 0`.
2. **End-to-End Joint Non-Vacuity of `Challenge.lean`**:
   - Proves the zero-hypothesis theorem `challenge_theorem_hypotheses_nonvacuous`, exhibiting
     concrete types `(A = Bool, O = Unit, R = Bool)` with all required typeclass instances and
     concrete inhabitants `(U, hU, μ, hμ_safe, hμ_comp, hμ_min, γ = 1/2, hγ0, hγ1, π, hπ)` jointly
     satisfying every single premise of `AixiDisjunctive.aixi_minimal_reward_disjunctive_ae` with
     `(trajectoryMeasure μ hμ_safe π) Set.univ = 1`.
-/

namespace AixiDisjunctive.SpecAudit

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

/-! ## 1. Exact Ionescu–Tulcea Prefix Cylinder Probability Formula -/

/-- Auxiliary policy-consistency predicate starting from an accumulated history prefix `acc`. -/
def IsPolicyConsistentAux {A E : Type*} (f : UAI.History A E → A)
    (acc : UAI.History A E) : UAI.History A E → Prop
  | [] => True
  | (a, e) :: rest => a = f acc ∧ IsPolicyConsistentAux f (acc.extend a e) rest

/-- A finite interaction history `h` is consistent with deterministic policy `f` if every action
recorded in `h` equals `f` evaluated at the preceding prefix of `h`. -/
def IsPolicyConsistent {A E : Type*} (f : UAI.History A E → A)
    (h : UAI.History A E) : Prop :=
  IsPolicyConsistentAux f [] h

@[simp]
theorem isPolicyConsistent_empty {A E : Type*} (f : UAI.History A E → A) :
    IsPolicyConsistent f [] :=
  trivial

private theorem isPolicyConsistentAux_append_singleton {A E : Type*}
    (f : UAI.History A E → A) (acc rest : UAI.History A E) (a : A) (e : E) :
    IsPolicyConsistentAux f acc (rest ++ [(a, e)]) ↔
      IsPolicyConsistentAux f acc rest ∧ a = f (acc ++ rest) := by
  induction rest generalizing acc with
  | nil =>
    simp [IsPolicyConsistentAux]
  | cons hd tl ih =>
    rcases hd with ⟨a', e'⟩
    simp only [List.cons_append, IsPolicyConsistentAux]
    rw [ih (acc.extend a' e'), UAI.History.extend, List.append_assoc, and_assoc]
    simp only [List.singleton_append]

@[simp]
theorem isPolicyConsistent_extend {A E : Type*} (f : UAI.History A E → A)
    (h : UAI.History A E) (a : A) (e : E) :
    IsPolicyConsistent f (h.extend a e) ↔ IsPolicyConsistent f h ∧ a = f h := by
  simpa [IsPolicyConsistent, UAI.History.extend] using
    isPolicyConsistentAux_append_singleton f [] h a e

/-- Convert a history `h` of length `n + 1` into an initial segment `Π _i : Finset.Iic n, A × E`. -/
def historyToSegment {A E : Type*} (n : ℕ) (h : UAI.History A E) (hh : h.length = n + 1) :
    Π _i : Finset.Iic n, A × E :=
  fun i => h[i.1]'(by
    have hi := Finset.mem_Iic.mp i.2
    omega)

private theorem segmentToHistory_historyToSegment {A E : Type*} (n : ℕ)
    (h : UAI.History A E) (hh : h.length = n + 1) :
    segmentToHistory n (historyToSegment n h hh) = h := by
  unfold segmentToHistory historyToSegment
  refine List.ext_getElem (by simp [hh]) ?_
  intro i hi1 hi2
  simp only [List.getElem_ofFn]

private theorem prefixHistory_succ_eq_iff_frestrictLe {A E : Type*}
    (ω : ℕ → A × E) (n : ℕ) (h : UAI.History A E) (hh : h.length = n + 1) :
    prefixHistory ω (n + 1) = h ↔ Preorder.frestrictLe n ω = historyToSegment n h hh := by
  constructor
  · intro hpref
    funext i
    have hlt : i.1 < n + 1 := Nat.lt_succ_iff.mpr (Finset.mem_Iic.mp i.2)
    have hget : (prefixHistory ω (n + 1))[i.1]'(by rw [prefixHistory_length]; exact hlt) =
        h[i.1]'(by omega) := by
      simp only [hpref]
    simp only [prefixHistory, List.getElem_ofFn] at hget
    exact hget
  · intro hseg
    have h1 : segmentToHistory n (Preorder.frestrictLe n ω) = prefixHistory ω (n + 1) := rfl
    rw [← h1, hseg, segmentToHistory_historyToSegment]

private theorem map_frestrictLe_zero_trajectoryMeasure {A E : Type*}
    [Fintype A] [Fintype E] [DecidableEq A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (μ : UAI.Environment A E) (hμ : IsSafeEnvironment μ) (f : UAI.History A E → A) :
    (trajectoryMeasure μ hμ f).map (Preorder.frestrictLe 0) =
      (stepPMF μ hμ f []).toMeasure.map
        (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => A × E)).symm := by
  unfold trajectoryMeasure ProbabilityTheory.Kernel.trajMeasure
  rw [Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
    ProbabilityTheory.Kernel.traj_map_frestrictLe,
    ProbabilityTheory.Kernel.partialTraj_self,
    Measure.id_comp]

/-- **Exact Ionescu–Tulcea Prefix Cylinder Formula**: the `trajectoryMeasure μ hμ f`-probability
that the first `|h|` interaction steps equal `h` is `chronMass μ h` when `h` is policy-consistent
with `f`, and `0` otherwise. -/
theorem trajectoryMeasure_prefixHistory_eq {A E : Type*}
    [Fintype A] [Fintype E] [DecidableEq A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (μ : UAI.Environment A E) (hμ : IsSafeEnvironment μ)
    (f : UAI.History A E → A) (h : UAI.History A E) :
    open Classical in
    trajectoryMeasure μ hμ f {ω | prefixHistory ω h.length = h} =
      if IsPolicyConsistent f h then chronMass μ h else 0 := by
  classical
  induction h using List.reverseRecOn with
  | nil =>
    have hset : {ω : ℕ → A × E | prefixHistory ω ([] : UAI.History A E).length = []} =
        Set.univ := by
      ext ω
      simp
    rw [hset, measure_univ]
    simp
  | append_singleton h₀ ae ih =>
    rcases ae with ⟨a, e⟩
    cases h₀ using List.reverseRecOn with
    | nil =>
      -- Base step `|h| = 1`: `h = [(a, e)]`
      have hlen : ([(a, e)] : UAI.History A E).length = 1 := rfl
      let x₀ : Π _i : Finset.Iic 0, A × E := historyToSegment 0 [(a, e)] hlen
      have hset : {ω : ℕ → A × E | prefixHistory ω ([(a, e)] : UAI.History A E).length = [(a, e)]} =
          Preorder.frestrictLe 0 ⁻¹' ({x₀} : Set (Π _i : Finset.Iic 0, A × E)) := by
        ext ω
        simpa [hlen, Set.mem_preimage, Set.mem_singleton_iff, x₀] using
          prefixHistory_succ_eq_iff_frestrictLe ω 0 [(a, e)] hlen
      rw [List.nil_append, hset,
        ← Measure.map_apply (Preorder.measurable_frestrictLe 0) (measurableSet_singleton x₀),
        map_frestrictLe_zero_trajectoryMeasure,
        Measure.map_apply (MeasurableEquiv.measurable _) (measurableSet_singleton x₀)]
      have hpre : (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => A × E)).symm ⁻¹' {x₀} =
          {(a, e)} := by
        ext p
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · intro hp
          have h0 := congr_fun hp ⟨0, Finset.mem_Iic.mpr (le_refl 0)⟩
          simpa [x₀, historyToSegment] using h0
        · rintro rfl
          funext i
          have hi : i = ⟨0, Finset.mem_Iic.mpr (le_refl 0)⟩ := by
            ext
            exact Nat.le_zero.mp (Finset.mem_Iic.mp i.2)
          subst hi
          rfl
      rw [hpre, PMF.toMeasure_apply_singleton _ (a, e) (measurableSet_singleton (a, e))]
      have hext : ([(a, e)] : UAI.History A E) = UAI.History.extend ([] : UAI.History A E) a e :=
        rfl
      rw [hext, isPolicyConsistent_extend, chronMass_extend]
      change (if a = f [] then μ.probability [] (f []) e else 0) = _
      by_cases ha : a = f []
      · subst ha
        simp
      · simp [ha]
    | append_singleton h₁ ae₁ _ =>
      -- Inductive step from `h := h₁ ++ [ae₁]` (of length `n + 1`) to `h.extend a e`
      let h : UAI.History A E := h₁ ++ [ae₁]
      let n : ℕ := h₁.length
      have hh : h.length = n + 1 := by simp [h, n]
      have hext_len : (h ++ [(a, e)]).length = n + 2 := by simp [h, n]
      let x_h : Π _i : Finset.Iic n, A × E := historyToSegment n h hh
      have hset : {ω : ℕ → A × E | prefixHistory ω (h ++ [(a, e)]).length = h ++ [(a, e)]} =
          (fun ω : ℕ → A × E => (Preorder.frestrictLe n ω, ω (n + 1))) ⁻¹'
            (({x_h} : Set (Π _i : Finset.Iic n, A × E)) ×ˢ ({(a, e)} : Set (A × E))) := by
        ext ω
        simp only [Set.mem_ofPred_eq, hext_len, Set.mem_preimage, Set.mem_prod,
          Set.mem_singleton_iff]
        rw [prefixHistory_succ ω (n + 1), UAI.History.extend,
          ← prefixHistory_succ_eq_iff_frestrictLe ω n h hh]
        constructor
        · intro heq
          have hinj := List.append_inj heq (by simp [hh])
          exact ⟨hinj.1, List.singleton_inj.mp hinj.2⟩
        · rintro ⟨hp1, hp2⟩
          rw [hp1, hp2]
      have hmeas_map : Measurable (fun ω : ℕ → A × E => (Preorder.frestrictLe n ω, ω (n + 1))) :=
        (Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))
      have hmeas_prod : MeasurableSet
          (({x_h} : Set (Π _i : Finset.Iic n, A × E)) ×ˢ ({(a, e)} : Set (A × E))) :=
        (measurableSet_singleton x_h).prod (measurableSet_singleton (a, e))
      change trajectoryMeasure μ hμ f
          {ω | prefixHistory ω (h ++ [(a, e)]).length = h ++ [(a, e)]} =
        if IsPolicyConsistent f (h ++ [(a, e)]) then chronMass μ (h ++ [(a, e)]) else 0
      rw [hset, ← Measure.map_apply hmeas_map hmeas_prod]
      unfold trajectoryMeasure
      rw [← ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
        Measure.compProd_apply hmeas_prod]
      let P := trajectoryMeasure μ hμ f
      change (∫⁻ x, stepKernel μ hμ f n x
          (Prod.mk x ⁻¹' ({x_h} ×ˢ {(a, e)})) ∂(P.map (Preorder.frestrictLe n))) = _
      have hind : (fun x : Π _i : Finset.Iic n, A × E =>
            stepKernel μ hμ f n x (Prod.mk x ⁻¹' ({x_h} ×ˢ {(a, e)}))) =
          ({x_h} : Set (Π _i : Finset.Iic n, A × E)).indicator
            (fun _ => stepKernel μ hμ f n x_h {(a, e)}) := by
        funext x
        by_cases hx : x = x_h
        · rw [hx]
          have hp : Prod.mk x_h ⁻¹' (({x_h} : Set _) ×ˢ ({(a, e)} : Set (A × E))) = {(a, e)} := by
            ext y; simp
          rw [hp]
          simp
        · have hp : Prod.mk x ⁻¹' (({x_h} : Set _) ×ˢ ({(a, e)} : Set (A × E))) = ∅ := by
            ext y; simp [hx]
          rw [hp]
          simp [hx]
      rw [hind, lintegral_indicator_const (measurableSet_singleton x_h),
        Measure.map_apply (Preorder.measurable_frestrictLe n) (measurableSet_singleton x_h)]
      have hpre_ih : Preorder.frestrictLe n ⁻¹' ({x_h} : Set _) =
          {ω : ℕ → A × E | prefixHistory ω h.length = h} := by
        ext ω
        simpa [hh, Set.mem_preimage, Set.mem_singleton_iff, x_h] using
          (prefixHistory_succ_eq_iff_frestrictLe ω n h hh).symm
      rw [hpre_ih]
      change stepKernel μ hμ f n x_h {(a, e)} *
          P {ω | prefixHistory ω h.length = h} = _
      have hih : P {ω | prefixHistory ω h.length = h} =
          if IsPolicyConsistent f h then chronMass μ h else 0 := ih
      have hker : stepKernel μ hμ f n x_h {(a, e)} =
          if a = f h then μ.probability h (f h) e else 0 := by
        change (stepPMF μ hμ f (segmentToHistory n x_h)).toMeasure {(a, e)} = _
        rw [segmentToHistory_historyToSegment n h hh,
          PMF.toMeasure_apply_singleton _ (a, e) (measurableSet_singleton (a, e))]
        rfl
      have hext_h : h ++ [(a, e)] = UAI.History.extend h a e := rfl
      rw [hih, hker, hext_h, isPolicyConsistent_extend, chronMass_extend]
      by_cases hpc : IsPolicyConsistent f h <;> by_cases ha : a = f h
      · subst ha
        simp [hpc, mul_comm]
      · simp [hpc, ha]
      · simp [hpc, ha]
      · simp [hpc, ha]

/-- Under `trajectoryMeasure μ hμ f`, almost every trajectory `ω` follows policy `f` at every step
`t` and visits only reachable prefixes (`chronMass μ (prefixHistory ω t) ≠ 0`). -/
theorem ae_actionStream_eq_policy_and_chronMass_ne_zero {A E : Type*}
    [Fintype A] [Fintype E] [DecidableEq A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (μ : UAI.Environment A E) (hμ : IsSafeEnvironment μ)
    (f : UAI.History A E → A) :
    ∀ᵐ ω ∂(trajectoryMeasure μ hμ f),
      ∀ t : ℕ, actionStream ω t = f (prefixHistory ω t) ∧
        chronMass μ (prefixHistory ω t) ≠ 0 := by
  classical
  rw [ae_all_iff]
  intro t
  rw [ae_iff]
  let BadIdx := { p : UAI.History A E × (A × E) //
    p.1.length = t ∧ ¬ (p.2.1 = f p.1 ∧ chronMass μ p.1 ≠ 0) }
  have hsub : {ω : ℕ → A × E |
      ¬ (actionStream ω t = f (prefixHistory ω t) ∧ chronMass μ (prefixHistory ω t) ≠ 0)} ⊆
      ⋃ q : BadIdx,
        {ω : ℕ → A × E |
          prefixHistory ω (q.1.1.extend q.1.2.1 q.1.2.2).length =
            q.1.1.extend q.1.2.1 q.1.2.2} := by
    intro ω hω
    refine Set.mem_iUnion.mpr ⟨⟨(prefixHistory ω t, ω t), ⟨prefixHistory_length ω t, hω⟩⟩, ?_⟩
    simp only [Set.mem_ofPred_eq, UAI.History.extend, List.length_append, prefixHistory_length,
      List.length_singleton]
    exact prefixHistory_succ ω t
  have hnull : trajectoryMeasure μ hμ f
      (⋃ q : BadIdx,
        {ω : ℕ → A × E |
          prefixHistory ω (q.1.1.extend q.1.2.1 q.1.2.2).length =
            q.1.1.extend q.1.2.1 q.1.2.2}) = 0 := by
    apply measure_iUnion_null
    rintro ⟨⟨h₀, ⟨a, e⟩⟩, ⟨_, hbad⟩⟩
    rw [trajectoryMeasure_prefixHistory_eq, isPolicyConsistent_extend, chronMass_extend]
    by_cases ha : a = f h₀
    · have hc0 : chronMass μ h₀ = 0 := by
        by_contra hne
        exact hbad ⟨ha, hne⟩
      simp [hc0]
    · simp [ha]
  exact measure_mono_null hsub hnull

/-! ## 2. End-to-End Joint Non-Vacuity of `AixiDisjunctive.aixi_minimal_reward_disjunctive_ae` -/

/-- Local binary `RewardAlphabet` instance witnessing `[RewardAlphabet Bool]` for `Challenge.lean`. -/
local instance instChallengeAuditRewardAlphabetBool : RewardAlphabet Bool where
  val b := if b then 1 else 0
  rMin := false
  rMax := true
  val_rMin := by simp
  val_rMax := by simp
  val_bounds b := by cases b <;> simp

/-- Self-contained safe computable minimal-reward environment for the joint non-vacuity witness. -/
private noncomputable def witnessMinEnv : UAI.Environment Bool (Unit × Bool) where
  probability _ _ p := if p = ((), false) then 1 else 0
  totalProbabilityAtMostOne _ _ := by simp [Finset.sum_ite_eq']

private def witnessAllFalse (h : UAI.History Bool (Unit × Bool)) : Bool :=
  h.foldr (fun p acc => (!p.2.2) && acc) true

private def witnessPow2 (s : ℕ) : ℕ :=
  Nat.rec 1 (fun _ ih => ih + ih) s

private def witnessApprox (h : UAI.History Bool (Unit × Bool)) (s : ℕ) : ℕ :=
  if witnessAllFalse h then witnessPow2 s else 0

private theorem witnessMinEnv_isSafe : IsSafeEnvironment witnessMinEnv := by
  intro h a
  simp [witnessMinEnv, Finset.sum_ite_eq']

private theorem witnessMinEnv_alwaysMinimal : AlwaysMinimalReward witnessMinEnv := by
  intro h a o r hr
  have hr_true : r = true := by
    cases r with
    | false => exfalso; exact hr (by simp [RewardAlphabet.val])
    | true => rfl
  subst hr_true
  rw [chronMass_extend]
  simp [witnessMinEnv]

private theorem chronMass_witnessMinEnv_eq (h : UAI.History Bool (Unit × Bool)) :
    chronMass witnessMinEnv h = if witnessAllFalse h then 1 else 0 := by
  have happ : ∀ (h₀ : UAI.History Bool (Unit × Bool)) (a : Bool) (e : Unit × Bool),
      witnessAllFalse (h₀ ++ [(a, e)]) = (witnessAllFalse h₀ && (!e.2)) := by
    intro h₀ a e
    induction h₀ with
    | nil => simp [witnessAllFalse]
    | cons hd tl ih =>
      simp only [List.cons_append, witnessAllFalse, List.foldr_cons] at ih ⊢
      rw [ih, Bool.and_assoc]
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h₀ ae ih =>
    rcases ae with ⟨a, ⟨⟨⟩, r⟩⟩
    have hext : h₀ ++ [(a, ((), r))] = UAI.History.extend h₀ a ((), r) := rfl
    rw [happ, hext, chronMass_extend, ih]
    cases witnessAllFalse h₀ <;> cases r <;> simp [witnessMinEnv]

private theorem witnessMinEnv_isComputable : IsComputableEnvironment witnessMinEnv := by
  have hpow_eq : ∀ s : ℕ, witnessPow2 s = 2 ^ s := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih =>
      change witnessPow2 s + witnessPow2 s = 2 ^ (s + 1)
      rw [ih, Nat.pow_succ]; omega
  have hpow_prim : Primrec witnessPow2 :=
    Primrec.nat_rec' Primrec.id (Primrec.const 1)
      (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have hall_prim : Primrec witnessAllFalse := by
    have hh : Primrec₂ (fun (_ : UAI.History Bool (Unit × Bool))
        (pa : (Bool × (Unit × Bool)) × Bool) => (!pa.1.2.2) && pa.2) :=
      Primrec.and.comp
        (Primrec.not.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
        (Primrec.snd.comp Primrec.snd)
    exact Primrec.list_foldr Primrec.id (Primrec.const true) hh
  have happ_comp : Computable₂ witnessApprox :=
    ((Primrec.cond (hall_prim.comp Primrec.fst) (hpow_prim.comp Primrec.snd)
      (Primrec.const 0)).of_eq (fun _ => cond_eq_ite _ _ _)).to_comp
  let DecType := UAI.History Bool (Unit × Bool) × ℕ
  have hcomp_nat : Computable (fun n : ℕ =>
      witnessApprox ((Encodable.decode n : Option DecType).getD ([], 0)).1
        ((Encodable.decode n : Option DecType).getD ([], 0)).2) := by
    have hd : Computable (fun n : ℕ =>
        (Encodable.decode n : Option DecType).getD ([], 0)) :=
      Computable.option_getD Computable.decode (Computable.const ([], 0))
    exact happ_comp.comp (Computable.fst.comp hd) (Computable.snd.comp hd)
  rcases Nat.Partrec.Code.exists_code.mp hcomp_nat.partrec with ⟨e, he⟩
  refine ⟨Encodable.encode e, fun h s => ?_⟩
  have hdyad : Kolmogorov.dyadicValue (witnessApprox h s) s = chronMass witnessMinEnv h := by
    rw [chronMass_witnessMinEnv_eq]
    unfold witnessApprox
    cases witnessAllFalse h with
    | false => unfold Kolmogorov.dyadicValue; simp
    | true =>
      simp only [↓reduceIte, hpow_eq]
      unfold Kolmogorov.dyadicValue
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact ENNReal.mul_inv_cancel (pow_ne_zero s (by norm_num))
        (ENNReal.pow_ne_top (by norm_num))
  refine ⟨witnessApprox h s, ?_, ?_, ?_⟩
  · rw [Denumerable.ofNat_encode e]
    have he2 := congr_fun he (Encodable.encode (h, s))
    have hd2 : (Encodable.decode (Encodable.encode (h, s)) : Option DecType).getD ([], 0) =
        (h, s) := by
      rw [Encodable.encodek]; rfl
    have heval : e.eval (Encodable.encode (h, s)) = Part.some (witnessApprox h s) := by
      rw [he2]; simp
      exact congr_arg₂ witnessApprox (congr_arg Prod.fst hd2) (congr_arg Prod.snd hd2)
    rw [heval]
    exact Part.mem_some _
  · rw [hdyad]; exact le_self_add
  · rw [hdyad]; exact le_self_add

/-- **End-to-End Joint Non-Vacuity Theorem for `AixiDisjunctive.Challenge`**:
Without *any* unproved assumptions, there exist concrete types `(A, O, R)` (`Bool, Unit, Bool`)
carrying all **16** required typeclass instances (`6` on `A`, `5` on `O`, `5` on `R`) explicitly
threaded into every predicate, and concrete values
`(U, hU, μ, hμ_safe, hμ_comp, hμ_min, γ, hγ0, hγ1, π, hπ)` jointly satisfying **all** hypotheses
of `AixiDisjunctive.aixi_minimal_reward_disjunctive_ae`, inducing a genuine probability measure
`(trajectoryMeasure μ hμ_safe π) Set.univ = 1`. -/
theorem challenge_theorem_hypotheses_nonvacuous :
    ∃ (A O R : Type)
      (instFA : Fintype A) (_ : @Nontrivial A) (instDA : DecidableEq A) (instPA : Primcodable A)
      (instMA : MeasurableSpace A) (instDMA : @DiscreteMeasurableSpace A instMA)
      (instFO : Fintype O) (_ : @Nonempty O) (instPO : Primcodable O)
      (instMO : MeasurableSpace O) (instDMO : @DiscreteMeasurableSpace O instMO)
      (instFR : Fintype R) (instPR : Primcodable R)
      (instMR : MeasurableSpace R) (instDMR : @DiscreteMeasurableSpace R instMR)
      (instRA : RewardAlphabet R)
      (U : Kolmogorov.Map) (hU : Kolmogorov.IsOptimalPrefixConditional U),
      letI : Fintype A := instFA
      letI : DecidableEq A := instDA
      letI : Primcodable A := instPA
      letI : MeasurableSpace A := instMA
      letI : DiscreteMeasurableSpace A := instDMA
      letI : Fintype O := instFO
      letI : Primcodable O := instPO
      letI : MeasurableSpace O := instMO
      letI : DiscreteMeasurableSpace O := instDMO
      letI : Fintype R := instFR
      letI : Primcodable R := instPR
      letI : MeasurableSpace R := instMR
      letI : DiscreteMeasurableSpace R := instDMR
      letI : RewardAlphabet R := instRA
      ∃ (μ : UAI.Environment A (O × R))
        (hμ_safe : IsSafeEnvironment μ),
        IsComputableEnvironment μ ∧
        AlwaysMinimalReward μ ∧
        ∃ (γ : ℝ), 0 < γ ∧ γ < 1 ∧
        ∃ (π : UAI.History A (O × R) → A),
          IsOptimalActionPolicy
            (bayesianUniversalEnv (compSafeMixture U hU.isPrefixDecompressor)) γ π ∧
          (trajectoryMeasure μ hμ_safe π) Set.univ = 1 := by
  obtain ⟨U, hU⟩ := Kolmogorov.exists_isOptimalPrefixConditional
  let M := compSafeMixture (A := Bool) (E := Unit × Bool) U hU.isPrefixDecompressor
  let γ : ℝ := 1 / 2
  let π : UAI.History Bool (Unit × Bool) → Bool := bayesianAixiAction M γ
  have hπ : IsOptimalActionPolicy (bayesianUniversalEnv M) γ π :=
    bayesianAixiAction_isOptimalActionPolicy M
      rewardsInUnitInterval_percept (by norm_num) (by norm_num)
  refine ⟨Bool, Unit, Bool,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance,
    inferInstance, inferInstance,
    inferInstance, inferInstance,
    instChallengeAuditRewardAlphabetBool,
    U, hU, witnessMinEnv, witnessMinEnv_isSafe,
    witnessMinEnv_isComputable, witnessMinEnv_alwaysMinimal,
    γ, by norm_num, by norm_num,
    π, hπ, measure_univ⟩

end AixiDisjunctive.SpecAudit

#print axioms AixiDisjunctive.SpecAudit.isPolicyConsistent_empty
#print axioms AixiDisjunctive.SpecAudit.isPolicyConsistent_extend
#print axioms AixiDisjunctive.SpecAudit.trajectoryMeasure_prefixHistory_eq
#print axioms AixiDisjunctive.SpecAudit.ae_actionStream_eq_policy_and_chronMass_ne_zero
#print axioms AixiDisjunctive.SpecAudit.challenge_theorem_hypotheses_nonvacuous
