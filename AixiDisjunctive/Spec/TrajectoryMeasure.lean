import AixiDisjunctive.Spec.Basic
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Trajectory Probability Measure via Ionescu–Tulcea

Given a safe environment `μ : UAI.Environment A E` (`IsSafeEnvironment μ`) and a stationary
deterministic policy `f : UAI.History A E → A`, this module constructs the induced probability
measure `trajectoryMeasure μ hμ f` on infinite interaction trajectories `ℕ → A × E` using
Mathlib's `ProbabilityTheory.Kernel.trajMeasure`, together with the prefix history projection
`prefixHistory` and infinite action stream `actionStream`.
-/

namespace AixiDisjunctive

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

section Trajectory

/-- One-step `PMF` over `(A × E)` induced by a safe environment `μ` and deterministic policy `f`
at history `h`: puts all mass on action `a = f h` and samples `e` from `μ.probability h a`. -/
noncomputable def stepPMF {A E : Type*} [Fintype A] [Fintype E] [DecidableEq A]
    (μ : UAI.Environment A E) (hμ : IsSafeEnvironment μ)
    (f : UAI.History A E → A) (h : UAI.History A E) : PMF (A × E) :=
  ⟨fun p => if p.1 = f h then μ.probability h (f h) p.2 else 0, by
    have hsum : (∑ p : A × E, if p.1 = f h then μ.probability h (f h) p.2 else 0) = 1 := by
      classical
      rw [Fintype.sum_prod_type]
      have hrow : ∀ a : A,
          (∑ e : E, if a = f h then μ.probability h (f h) e else 0) =
            if a = f h then 1 else 0 := by
        intro a
        by_cases ha : a = f h
        · simp [ha, hμ h (f h)]
        · simp [ha]
      simp_rw [hrow]
      simp
    classical
    simpa [hsum] using hasSum_fintype
      (fun p : A × E => if p.1 = f h then μ.probability h (f h) p.2 else 0)⟩

/-- Convert a finite initial segment `x : Π _i : Finset.Iic n, A × E` into a `UAI.History A E`. -/
def segmentToHistory {A E : Type*} (n : ℕ) (x : Π _i : Finset.Iic n, A × E) :
    UAI.History A E :=
  List.ofFn (fun i : Fin (n + 1) => x ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩)

/-- One-step Markov kernel for `trajMeasure`, advancing from time `n` to `n + 1`. -/
noncomputable def stepKernel {A E : Type*} [Fintype A] [Fintype E] [DecidableEq A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (μ : UAI.Environment A E) (hμ : IsSafeEnvironment μ)
    (f : UAI.History A E → A) (n : ℕ) :
    Kernel (Π _i : Finset.Iic n, A × E) (A × E) where
  toFun x := (stepPMF μ hμ f (segmentToHistory n x)).toMeasure
  measurable' := by
    have : Countable (Π _i : Finset.Iic n, A × E) := inferInstance
    exact Measurable.of_discrete

instance stepKernel_isMarkovKernel {A E : Type*} [Fintype A] [Fintype E] [DecidableEq A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (μ : UAI.Environment A E) (hμ : IsSafeEnvironment μ)
    (f : UAI.History A E → A) (n : ℕ) :
    IsMarkovKernel (stepKernel μ hμ f n) where
  isProbabilityMeasure _ := PMF.toMeasure.isProbabilityMeasure _

/-- **The trajectory probability measure `μ^f`** on infinite interaction histories `ℕ → A × E`,
constructed via the Ionescu–Tulcea extension theorem. -/
noncomputable def trajectoryMeasure {A E : Type*} [Fintype A] [Fintype E] [DecidableEq A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (μ : UAI.Environment A E) (hμ : IsSafeEnvironment μ)
    (f : UAI.History A E → A) : Measure (ℕ → A × E) :=
  ProbabilityTheory.Kernel.trajMeasure
    (X := fun _ : ℕ => A × E)
    (stepPMF μ hμ f []).toMeasure
    (stepKernel μ hμ f)

instance trajectoryMeasure_isProbabilityMeasure {A E : Type*} [Fintype A] [Fintype E]
    [DecidableEq A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (μ : UAI.Environment A E) (hμ : IsSafeEnvironment μ)
    (f : UAI.History A E → A) :
    IsProbabilityMeasure (trajectoryMeasure μ hμ f) := by
  unfold trajectoryMeasure
  infer_instance

end Trajectory

section Projections

/-- The finite interaction history `h_{<t}` of length `t` extracted from trajectory `ω`. -/
def prefixHistory {A E : Type*} (ω : ℕ → A × E) (t : ℕ) : UAI.History A E :=
  List.ofFn (fun i : Fin t => ω i.val)

@[simp]
theorem prefixHistory_zero {A E : Type*} (ω : ℕ → A × E) : prefixHistory ω 0 = [] := by
  simp [prefixHistory]

@[simp]
theorem prefixHistory_succ {A E : Type*} (ω : ℕ → A × E) (t : ℕ) :
    prefixHistory ω (t + 1) = (prefixHistory ω t).extend (ω t).1 (ω t).2 := by
  rw [prefixHistory, prefixHistory, List.ofFn_succ', List.concat_eq_append, UAI.History.extend]
  simp

@[simp]
theorem prefixHistory_length {A E : Type*} (ω : ℕ → A × E) (t : ℕ) :
    (prefixHistory ω t).length = t := by
  simp [prefixHistory]

/-- The infinite sequence of actions emitted along trajectory `ω`. -/
def actionStream {A E : Type*} (ω : ℕ → A × E) : Cslib.ωSequence A :=
  ⟨fun t => (ω t).1⟩

@[simp]
theorem actionStream_apply {A E : Type*} (ω : ℕ → A × E) (t : ℕ) :
    actionStream ω t = (ω t).1 := rfl

end Projections

end AixiDisjunctive
