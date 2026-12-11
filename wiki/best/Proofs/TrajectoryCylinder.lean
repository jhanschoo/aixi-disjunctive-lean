import AixiDisjunctive.Spec.TrajectoryMeasure

/-!
# Ionescu–Tulcea Trajectory Prefix Cylinder Formula

Extracts the exact prefix-cylinder probability bridge for `trajectoryMeasure μ hμ f` on infinite
interaction trajectories `ℕ → A × E`:
- `IsPolicyConsistent f h`: every action recorded in finite history `h` equals `f` evaluated at
  its preceding prefix (`isPolicyConsistent_empty`, `isPolicyConsistent_extend`).
- `trajectoryMeasure_prefixHistory_eq`:
  `trajectoryMeasure μ hμ f {ω | prefixHistory ω h.length = h} =
    if IsPolicyConsistent f h then chronMass μ h else 0`.
- `ae_actionStream_eq_policy_and_chronMass_ne_zero`: almost every trajectory `ω` follows policy `f`
  at every step `t` and visits only reachable prefixes (`chronMass μ (prefixHistory ω t) ≠ 0`).
-/

namespace AixiDisjunctive.Proofs

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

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

/-- Convert a history `h` of length `n + 1` into an initial segment
`Π _i : Finset.Iic n, A × E`. -/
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
      have hlen : ([(a, e)] : UAI.History A E).length = 1 := rfl
      let x₀ : Π _i : Finset.Iic 0, A × E := historyToSegment 0 [(a, e)] hlen
      have hset :
          {ω : ℕ → A × E | prefixHistory ω ([(a, e)] : UAI.History A E).length = [(a, e)]} =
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
      have hmeas_map :
          Measurable (fun ω : ℕ → A × E => (Preorder.frestrictLe n ω, ω (n + 1))) :=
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
          have hp :
              Prod.mk x_h ⁻¹' (({x_h} : Set _) ×ˢ ({(a, e)} : Set (A × E))) = {(a, e)} := by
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

end AixiDisjunctive.Proofs
