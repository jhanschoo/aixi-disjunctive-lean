import AixiDisjunctive.Spec
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.Convergence

/-!
# Reusable Wiki Module: True Environment Posterior Positivity (`L5`)

Proves `true_env_posterior_pos_ae` (`L5_true_env_posterior_pos_ae`): along almost every trajectory
of a safe computable environment `μ` under any deterministic policy `f`, the Bayesian posterior
weight `posteriorWeight (compSafeMixture U hU.isPrefixDecompressor) (CompSafeEnv.mk μ ...) (h_{<t})`
stays bounded away from `0` uniformly over all times `t : ℕ`.

Proof method:
1. Build the discrete prefix-projection filtration `prefixFiltration`
   (`ℱ t = comap (prefixProj t)`).
2. Show the likelihood ratio `Z t ω = (mixtureChronMass M h_t).toReal / (chronMass μ h_t).toReal`
   (zero off the policy-consistent reachable cylinder) is a nonnegative `ℱ`-supermartingale under
   `trajectoryMeasure μ hμ_safe f` with `eLpNorm (-Z t) 1 P ≤ 1`.
3. Apply Doob's convergence theorem (`Submartingale.exists_ae_tendsto_of_bdd`) to deduce almost-sure
   convergence (hence almost-sure boundedness `Z t ω ≤ B`) and invert `Z t ω` via the positive
   prior weight of `CompSafeEnv.mk μ hμ_safe hμ_comp`.
-/

namespace AixiDisjunctive.Wiki

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal BigOperators

section PrivateTrajectoryCylinder

private def IsPolicyConsistentAux {A E : Type*} (f : UAI.History A E → A)
    (acc : UAI.History A E) : UAI.History A E → Prop
  | [] => True
  | (a, e) :: rest => a = f acc ∧ IsPolicyConsistentAux f (acc.extend a e) rest

private def IsPolicyConsistent {A E : Type*} (f : UAI.History A E → A)
    (h : UAI.History A E) : Prop :=
  IsPolicyConsistentAux f [] h

@[simp]
private theorem isPolicyConsistent_empty {A E : Type*} (f : UAI.History A E → A) :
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
private theorem isPolicyConsistent_extend {A E : Type*} (f : UAI.History A E → A)
    (h : UAI.History A E) (a : A) (e : E) :
    IsPolicyConsistent f (h.extend a e) ↔ IsPolicyConsistent f h ∧ a = f h := by
  simpa [IsPolicyConsistent, UAI.History.extend] using
    isPolicyConsistentAux_append_singleton f [] h a e

private theorem isPolicyConsistent_prefixHistory_of_forall {A E : Type*}
    (f : UAI.History A E → A) (ω : ℕ → A × E)
    (hact : ∀ s : ℕ, actionStream ω s = f (prefixHistory ω s)) :
    ∀ t : ℕ, IsPolicyConsistent f (prefixHistory ω t) := by
  intro t
  induction t with
  | zero =>
    rw [prefixHistory_zero]
    exact isPolicyConsistent_empty f
  | succ t ih =>
    rw [prefixHistory_succ, isPolicyConsistent_extend]
    exact ⟨ih, hact t⟩

private def historyToSegment {A E : Type*} (n : ℕ) (h : UAI.History A E) (hh : h.length = n + 1) :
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

private theorem trajectoryMeasure_prefixHistory_eq {A E : Type*}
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
      have hset : {ω : ℕ → A × E | prefixHistory ω ([(a, e)] : UAI.History A E).length =
          [(a, e)]} =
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

private theorem ae_actionStream_eq_policy_and_chronMass_ne_zero {A E : Type*}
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

end PrivateTrajectoryCylinder

section MartingalePositivity

private def prefixProj {A E : Type*} (t : ℕ) (ω : ℕ → A × E) : Fin t → A × E :=
  fun k => ω k.1

private theorem measurable_prefixProj {A E : Type*}
    [MeasurableSpace A] [MeasurableSpace E] (t : ℕ) :
    Measurable (prefixProj (A := A) (E := E) t) :=
  Measurable.of_eval fun k => measurable_pi_apply k.1

private def prefixFiltration (A E : Type*)
    [Fintype A] [Fintype E]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [MeasurableSpace E] [DiscreteMeasurableSpace E] :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → A × E)) where
  seq t := MeasurableSpace.comap (prefixProj (A := A) (E := E) t) inferInstance
  mono' s t hst := by
    have : Countable (Fin t → A × E) := inferInstance
    intro u hu
    rcases hu with ⟨S, _, rfl⟩
    let restr : (Fin t → A × E) → (Fin s → A × E) :=
      fun σ k => σ ⟨k.1, lt_of_lt_of_le k.2 hst⟩
    refine ⟨restr ⁻¹' S, MeasurableSet.of_discrete, rfl⟩
  le' t := (measurable_prefixProj t).comap_le

private theorem measurableSet_prefixProj_eq {A E : Type*}
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (t : ℕ) (σ : Fin t → A × E) :
    MeasurableSet {ω : ℕ → A × E | prefixProj t ω = σ} :=
  (measurableSet_singleton σ).preimage (measurable_prefixProj t)

private theorem prefixProj_eq_iff_prefixHistory {A E : Type*}
    (t : ℕ) (ω : ℕ → A × E) (σ : Fin t → A × E) :
    prefixProj t ω = σ ↔ prefixHistory ω t = List.ofFn σ := by
  constructor
  · intro h
    change List.ofFn (prefixProj t ω) = List.ofFn σ
    rw [h]
  · intro h
    change List.ofFn (prefixProj t ω) = List.ofFn σ at h
    exact List.ofFn_inj.mp h

private theorem measurableSet_prefixHistory_eq {A E : Type*}
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (t : ℕ) (h : UAI.History A E) (hh : h.length = t) :
    MeasurableSet {ω : ℕ → A × E | prefixHistory ω t = h} := by
  let σ : Fin t → A × E := fun k => h[k.1]'(by omega)
  have hσ : List.ofFn σ = h := by
    refine List.ext_getElem (by simp [hh]) ?_
    intro i hi1 hi2
    simp [σ]
  have heq : {ω : ℕ → A × E | prefixHistory ω t = h} =
      {ω : ℕ → A × E | prefixProj t ω = σ} := by
    ext ω
    simp [prefixProj_eq_iff_prefixHistory, hσ]
  rw [heq]
  exact measurableSet_prefixProj_eq t σ

private noncomputable def ratioOnHistory {A E ι : Type*} [Fintype E]
    (M : UAI.WeightedMixture A E ι) (μ : UAI.Environment A E)
    (f : UAI.History A E → A) (h : UAI.History A E) : ℝ := by
  classical
  exact if IsPolicyConsistent f h ∧ chronMass μ h ≠ 0 then
    (mixtureChronMass M h).toReal / (chronMass μ h).toReal
  else 0

private theorem ratioOnHistory_nonneg {A E ι : Type*} [Fintype E]
    (M : UAI.WeightedMixture A E ι) (μ : UAI.Environment A E)
    (f : UAI.History A E → A) (h : UAI.History A E) :
    0 ≤ ratioOnHistory M μ f h := by
  classical
  unfold ratioOnHistory
  split_ifs
  · exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  · exact le_rfl

private theorem ratioOnHistory_eq_of_pos {A E ι : Type*} [Fintype E]
    (M : UAI.WeightedMixture A E ι) (μ : UAI.Environment A E)
    (f : UAI.History A E → A) {h : UAI.History A E}
    (hpc : IsPolicyConsistent f h) (hμ0 : chronMass μ h ≠ 0) :
    ratioOnHistory M μ f h = (mixtureChronMass M h).toReal / (chronMass μ h).toReal := by
  unfold ratioOnHistory
  split_ifs with hcond
  · rfl
  · exact False.elim (hcond ⟨hpc, hμ0⟩)

private noncomputable def likelihoodRatioProcess {A E ι : Type*} [Fintype E]
    (M : UAI.WeightedMixture A E ι) (μ : UAI.Environment A E)
    (f : UAI.History A E → A) (t : ℕ) (ω : ℕ → A × E) : ℝ :=
  ratioOnHistory M μ f (prefixHistory ω t)

private theorem likelihoodRatioProcess_nonneg {A E ι : Type*} [Fintype E]
    (M : UAI.WeightedMixture A E ι) (μ : UAI.Environment A E)
    (f : UAI.History A E → A) (t : ℕ) (ω : ℕ → A × E) :
    0 ≤ likelihoodRatioProcess M μ f t ω :=
  ratioOnHistory_nonneg M μ f (prefixHistory ω t)

private theorem likelihoodRatioProcess_stronglyAdapted {A E ι : Type*}
    [Fintype A] [Fintype E]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (M : UAI.WeightedMixture A E ι) (μ : UAI.Environment A E)
    (f : UAI.History A E → A) :
    StronglyAdapted (prefixFiltration A E) (likelihoodRatioProcess M μ f) := by
  intro t
  have : Countable (Fin t → A × E) := inferInstance
  let g : (Fin t → A × E) → ℝ := fun σ => ratioOnHistory M μ f (List.ofFn σ)
  have hcomp : likelihoodRatioProcess M μ f t = g ∘ prefixProj t := rfl
  rw [hcomp]
  exact (Measurable.of_discrete (f := g)).stronglyMeasurable.comp_measurable
    (comap_measurable (prefixProj (A := A) (E := E) t))

private theorem likelihoodRatioProcess_integrable {A E ι : Type*}
    [Fintype A] [Fintype E] [DecidableEq A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (M : UAI.WeightedMixture A E ι) (μ : UAI.Environment A E)
    (hμ : IsSafeEnvironment μ) (f : UAI.History A E → A) (t : ℕ) :
    Integrable (likelihoodRatioProcess M μ f t) (trajectoryMeasure μ hμ f) := by
  let C : ℝ := ∑ σ : Fin t → A × E, ‖ratioOnHistory M μ f (List.ofFn σ)‖
  have hmeas : AEStronglyMeasurable (likelihoodRatioProcess M μ f t)
      (trajectoryMeasure μ hμ f) :=
    ((likelihoodRatioProcess_stronglyAdapted M μ f t).mono
      ((prefixFiltration A E).le t)).aestronglyMeasurable
  refine Integrable.of_bound hmeas C (ae_of_all _ fun ω => ?_)
  have hmem : prefixProj t ω ∈ (Finset.univ : Finset (Fin t → A × E)) := Finset.mem_univ _
  change ‖ratioOnHistory M μ f (List.ofFn (prefixProj t ω))‖ ≤ C
  exact Finset.single_le_sum (fun σ _ => norm_nonneg (ratioOnHistory M μ f (List.ofFn σ))) hmem

private theorem setIntegral_atom_succ_le {A E ι : Type*}
    [Fintype A] [Fintype E] [DecidableEq A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (M : UAI.WeightedMixture A E ι) (μ : UAI.Environment A E)
    (hμ : IsSafeEnvironment μ) (f : UAI.History A E → A)
    (t : ℕ) (σ : Fin t → A × E) :
    ∫ ω in {ω : ℕ → A × E | prefixProj t ω = σ},
        likelihoodRatioProcess M μ f (t + 1) ω ∂(trajectoryMeasure μ hμ f) ≤
      ∫ ω in {ω : ℕ → A × E | prefixProj t ω = σ},
        likelihoodRatioProcess M μ f t ω ∂(trajectoryMeasure μ hμ f) := by
  classical
  let P := trajectoryMeasure μ hμ f
  let h : UAI.History A E := List.ofFn σ
  have hh : h.length = t := List.length_ofFn
  let atom : Set (ℕ → A × E) := {ω | prefixHistory ω t = h}
  have hatom_eq : {ω : ℕ → A × E | prefixProj t ω = σ} = atom := by
    ext ω
    exact prefixProj_eq_iff_prefixHistory t ω σ
  rw [hatom_eq]
  have hatom_meas : MeasurableSet atom := measurableSet_prefixHistory_eq t h hh
  have hP_atom : P atom = if IsPolicyConsistent f h then chronMass μ h else 0 := by
    simpa [atom, hh] using trajectoryMeasure_prefixHistory_eq μ hμ f h
  by_cases hok : IsPolicyConsistent f h ∧ chronMass μ h ≠ 0
  · rcases hok with ⟨hpc, hμ0⟩
    have hμtop : chronMass μ h ≠ ⊤ := chronMass_ne_top μ h
    have hμpos : 0 < (chronMass μ h).toReal := ENNReal.toReal_pos hμ0 hμtop
    have hrhs_const : Set.EqOn (likelihoodRatioProcess M μ f t)
        (fun _ => ratioOnHistory M μ f h) atom :=
      fun _ hω => congr_arg (ratioOnHistory M μ f) hω
    have hrhs : ∫ ω in atom, likelihoodRatioProcess M μ f t ω ∂P =
        (mixtureChronMass M h).toReal := by
      rw [setIntegral_congr_fun hatom_meas hrhs_const, setIntegral_const, Measure.real_def,
        smul_eq_mul, ratioOnHistory_eq_of_pos M μ f hpc hμ0]
      simp only [hP_atom, hpc, ↓reduceIte]
      exact mul_div_cancel₀ _ hμpos.ne'
    let child : A × E → Set (ℕ → A × E) :=
      fun p => {ω | prefixHistory ω (t + 1) = h.extend p.1 p.2}
    have hchild_eq : atom = ⋃ p : A × E, child p := by
      ext ω
      simp only [atom, child, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hω
        refine ⟨ω t, ?_⟩
        rw [prefixHistory_succ, hω]
      · rintro ⟨⟨a, e⟩, hω⟩
        rw [prefixHistory_succ] at hω
        exact (List.append_inj hω (by simp [hh])).1
    have hchild_meas : ∀ p : A × E, MeasurableSet (child p) := by
      intro p
      exact measurableSet_prefixHistory_eq (t + 1) (h.extend p.1 p.2) (by simp [hh])
    have hchild_disj : Pairwise (fun p q => Disjoint (child p) (child q)) := by
      intro p q hpq
      refine Set.disjoint_left.mpr fun ω hp hq => hpq ?_
      simp only [child, Set.mem_ofPred_eq] at hp hq
      have hheq : h.extend p.1 p.2 = h.extend q.1 q.2 := hp.symm.trans hq
      have hpeq : (p.1, p.2) = (q.1, q.2) := by
        simpa [UAI.History.extend] using hheq
      exact Prod.ext (congr_arg Prod.fst hpeq) (congr_arg Prod.snd hpeq)
    have hchild_int : ∀ p : A × E,
        IntegrableOn (likelihoodRatioProcess M μ f (t + 1)) (child p) P :=
      fun p => (likelihoodRatioProcess_integrable M μ hμ f (t + 1)).integrableOn
    have hlhs : ∫ ω in atom, likelihoodRatioProcess M μ f (t + 1) ω ∂P =
        ∑ p : A × E, ∫ ω in child p, likelihoodRatioProcess M μ f (t + 1) ω ∂P := by
      rw [hchild_eq]
      exact integral_iUnion_fintype hchild_meas hchild_disj hchild_int
    have hchild_term : ∀ a : A, ∀ e : E,
        ∫ ω in child (a, e), likelihoodRatioProcess M μ f (t + 1) ω ∂P =
          if a = f h ∧ chronMass μ (h.extend a e) ≠ 0 then
            (mixtureChronMass M (h.extend a e)).toReal
          else 0 := by
      intro a e
      have hlen_ext : (h.extend a e).length = t + 1 := by simp [hh]
      have hP_child : P (child (a, e)) =
          if IsPolicyConsistent f (h.extend a e) then chronMass μ (h.extend a e) else 0 := by
        simpa [child, hlen_ext] using trajectoryMeasure_prefixHistory_eq μ hμ f (h.extend a e)
      by_cases ha : a = f h
      · by_cases hμe : chronMass μ (h.extend a e) ≠ 0
        · have hpce : IsPolicyConsistent f (h.extend a e) :=
            (isPolicyConsistent_extend f h a e).mpr ⟨hpc, ha⟩
          have hconst : Set.EqOn (likelihoodRatioProcess M μ f (t + 1))
              (fun _ => ratioOnHistory M μ f (h.extend a e)) (child (a, e)) :=
            fun _ hω => congr_arg (ratioOnHistory M μ f) hω
          have hpos_e : 0 < (chronMass μ (h.extend a e)).toReal :=
            ENNReal.toReal_pos hμe (chronMass_ne_top μ (h.extend a e))
          rw [setIntegral_congr_fun (hchild_meas (a, e)) hconst, setIntegral_const,
            Measure.real_def, smul_eq_mul, ratioOnHistory_eq_of_pos M μ f hpce hμe]
          simp only [hP_child, hpce, ↓reduceIte, mul_div_cancel₀ _ hpos_e.ne']
          split_ifs with hcond
          · rfl
          · exact False.elim (hcond ⟨ha, hμe⟩)
        · have hμe0 : chronMass μ (h.extend a e) = 0 := not_not.mp hμe
          have hP0 : P (child (a, e)) = 0 := by simp [hP_child, hμe0]
          rw [Measure.restrict_eq_zero.mpr hP0, integral_zero_measure]
          split_ifs with hcond
          · exact False.elim (hμe hcond.2)
          · rfl
      · have hnotpc : ¬ IsPolicyConsistent f (h.extend a e) := by
          rw [isPolicyConsistent_extend]
          exact fun hpair => ha hpair.2
        have hP0 : P (child (a, e)) = 0 := by simp [hP_child, hnotpc]
        rw [Measure.restrict_eq_zero.mpr hP0, integral_zero_measure]
        split_ifs with hcond
        · exact False.elim (ha hcond.1)
        · rfl
    rw [hlhs, hrhs, Fintype.sum_prod_type]
    have hsum_a : (∑ a : A, ∑ e : E,
          ∫ ω in child (a, e), likelihoodRatioProcess M μ f (t + 1) ω ∂P) =
        ∑ e : E, ∫ ω in child (f h, e), likelihoodRatioProcess M μ f (t + 1) ω ∂P := by
      refine Finset.sum_eq_single (f h) (fun a _ ha => ?_) (fun hmem => ?_)
      · refine Finset.sum_eq_zero fun e _ => ?_
        rw [hchild_term a e]
        split_ifs with hcond
        · exact False.elim (ha hcond.1)
        · rfl
      · exact False.elim (hmem (Finset.mem_univ _))
    rw [hsum_a]
    calc ∑ e : E, ∫ ω in child (f h, e), likelihoodRatioProcess M μ f (t + 1) ω ∂P
        ≤ ∑ e : E, (mixtureChronMass M (h.extend (f h) e)).toReal := by
          refine Finset.sum_le_sum fun e _ => ?_
          rw [hchild_term (f h) e]
          split_ifs
          · exact le_rfl
          · exact ENNReal.toReal_nonneg
      _ = (∑ e : E, mixtureChronMass M (h.extend (f h) e)).toReal :=
          (ENNReal.toReal_sum (fun e _ => mixtureChronMass_ne_top M _)).symm
      _ ≤ (mixtureChronMass M h).toReal :=
          ENNReal.toReal_mono (mixtureChronMass_ne_top M h)
            (sum_mixtureChronMass_extend_le M h (f h))
  · have hP0 : P atom = 0 := by
      by_cases hpc : IsPolicyConsistent f h
      · have hμ0 : chronMass μ h = 0 := by
          by_contra hne
          exact hok ⟨hpc, hne⟩
        simp [hP_atom, hpc, hμ0]
      · simp [hP_atom, hpc]
    rw [Measure.restrict_eq_zero.mpr hP0, integral_zero_measure, integral_zero_measure]

private theorem likelihoodRatioProcess_supermartingale {A E ι : Type*}
    [Fintype A] [Fintype E] [DecidableEq A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (M : UAI.WeightedMixture A E ι) (μ : UAI.Environment A E)
    (hμ : IsSafeEnvironment μ) (f : UAI.History A E → A) :
    Supermartingale (likelihoodRatioProcess M μ f) (prefixFiltration A E)
      (trajectoryMeasure μ hμ f) := by
  classical
  refine supermartingale_of_setIntegral_succ_le
    (likelihoodRatioProcess_stronglyAdapted M μ f)
    (likelihoodRatioProcess_integrable M μ hμ f) ?_
  intro t s hs
  rcases hs with ⟨S, _, hs_eq⟩
  let S_fin : Finset (Fin t → A × E) := Finset.univ.filter (· ∈ S)
  let atom : (Fin t → A × E) → Set (ℕ → A × E) := fun σ => {ω | prefixProj t ω = σ}
  have hs_union : s = ⋃ σ ∈ S_fin, atom σ := by
    ext ω
    simp [S_fin, atom, ← hs_eq]
  have hatom_meas : ∀ σ ∈ S_fin, MeasurableSet (atom σ) :=
    fun σ _ => measurableSet_prefixProj_eq t σ
  have hatom_disj : Set.Pairwise (↑S_fin) (fun σ₁ σ₂ => Disjoint (atom σ₁) (atom σ₂)) := by
    intro σ₁ _ σ₂ _ hne
    exact Set.disjoint_left.mpr fun ω h1 h2 => hne (h1.symm.trans h2)
  rw [hs_union,
    integral_biUnion_finset S_fin hatom_meas hatom_disj
      (fun σ _ => (likelihoodRatioProcess_integrable M μ hμ f (t + 1)).integrableOn),
    integral_biUnion_finset S_fin hatom_meas hatom_disj
      (fun σ _ => (likelihoodRatioProcess_integrable M μ hμ f t).integrableOn)]
  refine Finset.sum_le_sum fun σ _ => setIntegral_atom_succ_le M μ hμ f t σ

private theorem posteriorWeight_pos_ae_of_chronMass_eq
    {A E ι : Type*}
    [Fintype A] [Fintype E] [DecidableEq A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (M : UAI.WeightedMixture A E ι) (i : ι) (hw_ne : M.weight i ≠ 0)
    (μ : UAI.Environment A E) (hμ_safe : IsSafeEnvironment μ)
    (hchron_eq : chronMass (M.env i) = chronMass μ)
    (f : UAI.History A E → A) :
    ∀ᵐ ω ∂(trajectoryMeasure μ hμ_safe f),
      ∃ c : ℝ, 0 < c ∧ ∀ t : ℕ,
        ENNReal.ofReal c ≤ posteriorWeight M i (prefixHistory ω t) := by
  let P := trajectoryMeasure μ hμ_safe f
  let Z := likelihoodRatioProcess M μ f
  have hSuper : Supermartingale Z (prefixFiltration A E) P :=
    likelihoodRatioProcess_supermartingale M μ hμ_safe f
  have hSub : Submartingale (-Z) (prefixFiltration A E) P := hSuper.neg
  have hL1 : ∀ t : ℕ, eLpNorm ((-Z) t) 1 P ≤ (1 : ℝ≥0) := by
    intro t
    have heq_norm : eLpNorm ((-Z) t) 1 P = eLpNorm (Z t) 1 P := eLpNorm_neg (Z t) 1 P
    rw [heq_norm, eLpNorm_one_eq_lintegral_enorm
      ((hSuper.stronglyMeasurable t).mono ((prefixFiltration A E).le t)).aestronglyMeasurable]
    have hl_eq : (∫⁻ ω, ‖Z t ω‖ₑ ∂P) = ENNReal.ofReal (∫ ω, Z t ω ∂P) := by
      have hcongr : (fun ω => ‖Z t ω‖ₑ) = fun ω => ENNReal.ofReal (Z t ω) := by
        funext ω
        exact Real.enorm_of_nonneg (likelihoodRatioProcess_nonneg M μ f t ω)
      rw [hcongr]
      exact (ofReal_integral_eq_lintegral_ofReal (hSuper.integrable t)
        (ae_of_all _ fun ω => likelihoodRatioProcess_nonneg M μ f t ω)).symm
    have hZ0_eq : ∀ ω : ℕ → A × E, Z 0 ω = (mixtureChronMass M []).toReal := by
      intro ω
      simp [Z, likelihoodRatioProcess, ratioOnHistory]
    have hint_le : ∫ ω, Z t ω ∂P ≤ 1 := by
      calc ∫ ω, Z t ω ∂P
          = ∫ ω in Set.univ, Z t ω ∂P := setIntegral_univ.symm
        _ ≤ ∫ ω in Set.univ, Z 0 ω ∂P :=
            hSuper.setIntegral_le (Nat.zero_le t) MeasurableSet.univ
        _ = ∫ ω in Set.univ, (mixtureChronMass M []).toReal ∂P := by
            simp_rw [hZ0_eq]
        _ = (mixtureChronMass M []).toReal := by
            rw [setIntegral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
              one_smul]
        _ ≤ 1 :=
            ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using mixtureChronMass_le_one M [])
    rw [hl_eq]
    simpa using ENNReal.ofReal_le_ofReal hint_le
  have hTendsto_neg := hSub.exists_ae_tendsto_of_bdd hL1
  have hGood := ae_actionStream_eq_policy_and_chronMass_ne_zero μ hμ_safe f
  filter_upwards [hTendsto_neg, hGood] with ω ⟨Lneg, hLneg⟩ hact
  have hL : Tendsto (fun t => Z t ω) atTop (𝓝 (-Lneg)) := by
    have hneg := hLneg.neg
    simpa [Pi.neg_apply, neg_neg] using hneg
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL 1 one_pos
  let B : ℝ := (|-Lneg| + 1) + ∑ k ∈ Finset.range N, Z k ω
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range N, Z k ω :=
    Finset.sum_nonneg fun k _ => likelihoodRatioProcess_nonneg M μ f k ω
  have hB_ge_one : 1 ≤ B := by
    have : 1 ≤ |-Lneg| + 1 := le_add_of_nonneg_left (abs_nonneg _)
    linarith
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos hB_ge_one
  have hZ_le_B : ∀ t : ℕ, Z t ω ≤ B := by
    intro t
    by_cases ht : t < N
    · have hmem : t ∈ Finset.range N := Finset.mem_range.mpr ht
      have hle_sum : Z t ω ≤ ∑ k ∈ Finset.range N, Z k ω :=
        Finset.single_le_sum (fun k _ => likelihoodRatioProcess_nonneg M μ f k ω) hmem
      have hnonneg : 0 ≤ |-Lneg| + 1 := add_nonneg (abs_nonneg _) zero_le_one
      linarith
    · have htge : N ≤ t := Nat.le_of_not_lt ht
      have hdist : |Z t ω - -Lneg| < 1 := by
        simpa [Real.dist_eq] using hN t htge
      have h1 : Z t ω < -Lneg + 1 := by linarith [(abs_lt.mp hdist).2]
      linarith [le_abs_self (-Lneg)]
  have hw_le_one : M.weight i ≤ 1 := (ENNReal.le_tsum i).trans M.weight_le_one
  have hw_top : M.weight i ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hw_le_one
  have hw_real_pos : 0 < (M.weight i).toReal := ENNReal.toReal_pos hw_ne hw_top
  let c : ℝ := (M.weight i).toReal / B
  refine ⟨c, div_pos hw_real_pos hB_pos, fun t => ?_⟩
  let h : UAI.History A E := prefixHistory ω t
  have hpc : IsPolicyConsistent f h :=
    isPolicyConsistent_prefixHistory_of_forall f ω (fun s => (hact s).1) t
  have hμ0 : chronMass μ h ≠ 0 := (hact t).2
  have hμtop : chronMass μ h ≠ ⊤ := chronMass_ne_top μ h
  have hμ_pos : 0 < (chronMass μ h).toReal := ENNReal.toReal_pos hμ0 hμtop
  have hν_eq : chronMass (M.env i) h = chronMass μ h := congr_fun hchron_eq h
  have hν0 : chronMass (M.env i) h ≠ 0 := by rwa [hν_eq]
  have hξ0 : mixtureChronMass M h ≠ 0 :=
    mixtureChronMass_ne_zero_of_term_pos M i h hw_ne hν0
  have hξtop : mixtureChronMass M h ≠ ⊤ := mixtureChronMass_ne_top M h
  have hξ_pos : 0 < (mixtureChronMass M h).toReal := ENNReal.toReal_pos hξ0 hξtop
  have hZt : Z t ω = (mixtureChronMass M h).toReal / (chronMass μ h).toReal :=
    ratioOnHistory_eq_of_pos M μ f hpc hμ0
  have hξ_le : (mixtureChronMass M h).toReal ≤ B * (chronMass μ h).toReal := by
    have hle := hZ_le_B t
    rw [hZt] at hle
    exact (div_le_iff₀ hμ_pos).mp hle
  have hpost_top : posteriorWeight M i h ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.mul_ne_top hw_top (chronMass_ne_top _ _)) hξ0
  have hpost_real : (posteriorWeight M i h).toReal =
      ((M.weight i).toReal * (chronMass μ h).toReal) / (mixtureChronMass M h).toReal := by
    simp only [posteriorWeight, hν_eq, ENNReal.toReal_div, ENNReal.toReal_mul]
  have hc_le : c ≤ (posteriorWeight M i h).toReal := by
    rw [hpost_real]
    calc c = (M.weight i).toReal / B := rfl
      _ = ((M.weight i).toReal * (chronMass μ h).toReal) / (B * (chronMass μ h).toReal) :=
          (mul_div_mul_right _ _ hμ_pos.ne').symm
      _ ≤ ((M.weight i).toReal * (chronMass μ h).toReal) / (mixtureChronMass M h).toReal :=
          div_le_div_of_nonneg_left (mul_nonneg ENNReal.toReal_nonneg hμ_pos.le)
            hξ_pos hξ_le
  calc ENNReal.ofReal c
      ≤ ENNReal.ofReal (posteriorWeight M i h).toReal := ENNReal.ofReal_le_ofReal hc_le
    _ = posteriorWeight M i h := ENNReal.ofReal_toReal hpost_top

end MartingalePositivity

/-- **L5 (Track A)**: Along trajectories of a safe computable environment `μ`, the Bayesian
posterior weight of `μ`'s equivalence class in `compSafeMixture` remains bounded away from `0`
almost surely. -/
theorem true_env_posterior_pos_ae
    {A O R : Type*}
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
            (CompSafeEnv.mk μ hμ_safe hμ_comp) (prefixHistory ω t) := by
  let M := compSafeMixture (A := A) (E := O × R) U hU.isPrefixDecompressor
  let μComp := CompSafeEnv.mk μ hμ_safe hμ_comp
  have hw_pos : 0 < M.weight μComp :=
    (Kolmogorov.complexityWeight_pos_iff _).mpr (computableEnvComplexity_ne_top U hU μComp)
  exact posteriorWeight_pos_ae_of_chronMass_eq M μComp hw_pos.ne' μ hμ_safe
    (chronMass_compSafeEnv_mk μ hμ_safe hμ_comp) f

end AixiDisjunctive.Wiki
