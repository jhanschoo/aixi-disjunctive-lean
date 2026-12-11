/-
Copyright (c) 2026 AIXI Disjunctive Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AIXI Disjunctive Formalization Contributors
-/
import AixiDisjunctive.Proofs.BayesianReturnLowerBound
import AixiDisjunctive.Proofs.BayesianValueConvergence
import AixiDisjunctive.Proofs.GreedyAttainment
import AixiDisjunctive.Proofs.PasswordComputability
import AixiDisjunctive.Proofs.PasswordValue
import AixiDisjunctive.Proofs.TruePosteriorPositivity
import AixiDisjunctive.Spec
import UAI.Returns.InfiniteHorizon

/-!
# Modular Proof Decomposition (`L1`–`L7`)

This file constructs Leuenberger's password-protected environment `passwordEnv μ α` (via
chronological prefix marginalization so its chronological mass depends only on `chronMass μ`) and
decomposes `AixiDisjunctive.aixi_minimal_reward_disjunctive_ae` into seven lemmas mirroring
Section 5 of Leuenberger (2026), split across two parallel research tracks:

* **Track A (Measure Theory, Value Convergence & Bayesian Posteriors)**:
  * `L1_minimal_return_eq_zero` (**PROVED**) — minimal-reward environments give value `0` at every
    reachable history;
  * `L2_greedy_attains_bestReturnForever` (**PROVED**) — any `IsOptimalActionPolicy` attains
    `bestReturnForever`;
  * `L2b_bayesian_return_lower_bound` (**PROVED**) — single-term posterior lower bound on
    `expectedReturnForever`;
  * `L3_optimal_return_lower_bound` (**PROVED from L2 & L2b**) — `w(ν|h) · V^*_ν(h) ≤ V^*_ξ(h)`;
  * `L4_aixi_return_tendsto_zero_ae` (**PROVED**) — `V^*_ξ(h_{<t}) → 0` `μ^π`-a.e.
    (Leike Cor. 4.20);
  * `L5_true_env_posterior_pos_ae` (**PROVED**) — `w(μ | h_{<t})` stays bounded above `0` `μ^f`-a.e.
* **Track B (Computability & Password-Protected Environments)**:
  * `L6_password_env_valid_and_agrees` (**PROVED**) — `passwordEnv μ α` has computable
    chronological mass and matches `μ` on prefix mass whenever `α` has not appeared;
  * `L7_password_env_bestReturn_pos` (**PROVED**) — optimal value of `passwordEnv μ α` is at least
    `γ^(α.length - 1) / (1 - γ)` whenever `α ≠ []`.

Note: `L1` is also archived as a standalone verified module in `wiki/lean/MinimalValue.lean`.
-/

namespace AixiDisjunctive

open MeasureTheory Filter Topology
open scoped ENNReal BigOperators

section PasswordEnvironment

/-- Observation marginal of `μ` at `(h, a, o)`, obtained by summing over all reward symbols. Used
as a safe fallback on zero-mass histories in `passwordEnv`. -/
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
an accumulated source history `acc` under `μ`: before `α` appears as a contiguous factor in the
action sequence, rewards and observations follow `μ` directly; once `α` has appeared, all mass
across source reward continuations `r' : R` is concentrated onto `RewardAlphabet.rMax`. -/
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

/-- Leuenberger's password-protected environment `ν_μ^α`, constructed from `passwordChronMass μ α`
so that its chronological history mass depends only on `chronMass μ`: matches `μ` identically
before `α` appears as a contiguous action factor, and yields `RewardAlphabet.rMax` while preserving
`μ`'s observation marginals thereafter. -/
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

/-- The chronological history mass of `passwordEnv μ α` equals `passwordChronMass μ α`. -/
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

/-- Explicit finite list of source `μ`-histories contributing to `passwordChronMass μ α` after
action prefix `acts`, branching over `allR` once `α` has unlocked. -/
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

/-- `chronMass (passwordEnv μ α) h` equals a finite sum of `chronMass μ h'` values over explicitly
enumerated histories `h'`, showing that `passwordEnv μ α`'s chronological mass depends solely on
`chronMass μ` (and never on `μ.probability` at unreachable zero-mass histories). -/
theorem chronMass_passwordEnv_eq_sourceList_sum {A O R : Type*}
    [DecidableEq A] [Fintype O] [Fintype R] [DecidableEq R] [RewardAlphabet R]
    (μ : UAI.Environment A (O × R)) (α : List A) (h : UAI.History A (O × R)) :
    chronMass (passwordEnv μ α) h =
      ((passwordSourceListAux α Finset.univ.toList [] h).map (chronMass μ)).sum := by
  have h0 := passwordSourceListAux_sum_eq μ α [] h
  simpa [passwordChronMass] using h0.symm

/-- If `μ` is safe, then `passwordEnv μ α` is also safe. -/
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

/-- Once `α` appears as a contiguous action infix of `(acc ++ rest).map Prod.fst ++ [a]`,
`passwordChronMassAux` vanishes whenever the final percept reward `r` is not `rMax`. -/
theorem passwordChronMassAux_append_eq_zero_of_ne_rMax
    {A O R : Type*} [Fintype O] [Fintype R] [RewardAlphabet R]
    (μ : UAI.Environment A (O × R)) (α : List A)
    (acc rest : UAI.History A (O × R)) (a : A) (o : O) (r : R)
    (h_inf : α <:+: ((acc ++ rest).map Prod.fst ++ [a]))
    (hr : r ≠ RewardAlphabet.rMax) :
    passwordChronMassAux μ α acc (rest ++ [(a, (o, r))]) = 0 := by
  classical
  induction rest generalizing acc with
  | nil =>
    have h_inf' : α <:+: (acc.map Prod.fst ++ [a]) := by
      simpa using h_inf
    simp [passwordChronMassAux, h_inf', hr]
  | cons hd tl ih =>
    rcases hd with ⟨a₀, ⟨o₀, r₀⟩⟩
    have h_step : ∀ e' : O × R,
        passwordChronMassAux μ α (acc.extend a₀ e') (tl ++ [(a, (o, r))]) = 0 := by
      intro e'
      apply ih (acc.extend a₀ e')
      simpa [UAI.History.extend, List.append_assoc] using h_inf
    simp only [List.cons_append, passwordChronMassAux]
    by_cases hunl : α <:+: (acc.map Prod.fst ++ [a₀])
    · simp only [hunl, ↓reduceIte]
      by_cases hr₀ : r₀ = RewardAlphabet.rMax
      · simp [hr₀, h_step]
      · simp [hr₀]
    · simp [hunl, h_step]

/-- Extending any history by `(a, (o, r))` with `r ≠ rMax` once `α` appears in the action prefix
gives chronological mass `0` under `passwordChronMass μ α`. -/
theorem passwordChronMass_extend_eq_zero_of_ne_rMax
    {A O R : Type*} [Fintype O] [Fintype R] [RewardAlphabet R]
    (μ : UAI.Environment A (O × R)) (α : List A)
    (h' : UAI.History A (O × R)) (a : A) (o : O) (r : R)
    (h_inf : α <:+: (h'.map Prod.fst ++ [a]))
    (hr : r ≠ RewardAlphabet.rMax) :
    passwordChronMass μ α (h'.extend a (o, r)) = 0 :=
  passwordChronMassAux_append_eq_zero_of_ne_rMax μ α [] h' a o r (by simpa using h_inf) hr

/-- Once `α` appears as a contiguous action infix of `h'.map Prod.fst ++ [a]`, `passwordEnv μ α`
assigns conditional probability `0` to every percept `(o, r)` with `r ≠ RewardAlphabet.rMax`. -/
theorem passwordEnv_probability_eq_zero_of_infix_ne_rMax
    {A O R : Type*} [Fintype O] [Fintype R] [RewardAlphabet R]
    (μ : UAI.Environment A (O × R)) (α : List A)
    (h' : UAI.History A (O × R)) (a : A) (o : O) (r : R)
    (h_inf : α <:+: (h'.map Prod.fst ++ [a]))
    (hr : r ≠ RewardAlphabet.rMax) :
    (passwordEnv μ α).probability h' a (o, r) = 0 := by
  classical
  dsimp only [passwordEnv]
  by_cases h0 : passwordChronMass μ α h' = 0
  · simp [h0, h_inf, hr]
  · simp [h0, passwordChronMass_extend_eq_zero_of_ne_rMax μ α h' a o r h_inf hr]

end PasswordEnvironment

section MinimalValue

/-- **L1 (Verified)**: Finite-horizon expected return vanishes at every reachable history under
`AlwaysMinimalReward μ`. -/
theorem L1_expectedReturn_eq_zero
    {A O R : Type*} [Fintype O] [Fintype R] [RewardAlphabet R]
    {μ : UAI.Environment A (O × R)} (hμ_min : AlwaysMinimalReward μ)
    (γ : ℝ) (f : UAI.History A (O × R) → A) :
    ∀ (n : ℕ) {h : UAI.History A (O × R)}, chronMass μ h ≠ 0 →
      UAI.expectedReturn μ γ (UAI.Policy.ofStationary f) n h = 0 := by
  intro n
  induction n with
  | zero =>
    intro h _
    simp
  | succ n ih =>
    intro h hh
    rw [UAI.expectedReturn_succ]
    refine Finset.sum_eq_zero fun e _ => ?_
    rcases e with ⟨o, r⟩
    by_cases hp : μ.probability h (f h) (o, r) = 0
    · simp [UAI.Environment.probabilityReal, hp]
    · have hh' : chronMass μ (h.extend (f h) (o, r)) ≠ 0 := by
        rw [chronMass_extend]
        exact mul_ne_zero hh hp
      have hval : RewardAlphabet.val r = 0 := by
        by_contra hr
        exact hh' (hμ_min h (f h) o r hr)
      simp [reward_prod_eq_val, hval, ih hh']

/-- **L1 (Verified)**: Infinite-horizon expected return vanishes at every reachable history under
`AlwaysMinimalReward μ`. -/
theorem L1_minimal_return_eq_zero
    {A O R : Type*} [Fintype O] [Fintype R] [RewardAlphabet R]
    {μ : UAI.Environment A (O × R)} (hμ_min : AlwaysMinimalReward μ)
    (γ : ℝ) (f : UAI.History A (O × R) → A)
    {h : UAI.History A (O × R)} (hh : chronMass μ h ≠ 0) :
    UAI.expectedReturnForever μ γ f h = 0 := by
  unfold UAI.expectedReturnForever UAI.expectedReturnSeq
  have hzero : (fun n => UAI.expectedReturn μ γ (UAI.Policy.ofStationary f) n h) =
      fun _ => (0 : ℝ) := by
    funext n
    exact L1_expectedReturn_eq_zero hμ_min γ f n hh
  rw [hzero]
  exact ciSup_const

end MinimalValue

section TrackA

/-- **L2 (Track A)**: Any deterministic policy `f` satisfying `IsOptimalActionPolicy ν γ f`
attains `UAI.bestReturnForever ν γ h`. -/
theorem L2_greedy_attains_bestReturnForever
    {A E : Type*} [Fintype A] [Nonempty A] [Fintype E] [UAI.HasReward E]
    (ν : UAI.Environment A E) {γ : ℝ}
    (hb : UAI.RewardsInUnitInterval E) (hγ : 0 ≤ γ) (hγ1 : γ < 1)
    {f : UAI.History A E → A} (hf : IsOptimalActionPolicy ν γ f)
    (h : UAI.History A E) :
    UAI.expectedReturnForever ν γ f h = UAI.bestReturnForever ν γ h :=
  Proofs.expectedReturnForever_eq_bestReturnForever_of_isOptimalActionPolicy ν hb hγ hγ1 hf h

/-- **L2b (Track A)**: Single-environment Bayesian return lower bound: weighting `M.env i`'s
infinite-horizon return under stationary policy `f` by its posterior weight `w(i | h)` is at
most the infinite-horizon return under `bayesianUniversalEnv M`. -/
theorem L2b_bayesian_return_lower_bound
    {A E ι : Type*} [Fintype E] [UAI.HasReward E]
    (M : UAI.WeightedMixture A E ι) (i : ι) {γ : ℝ}
    (hb : UAI.RewardsInUnitInterval E) (hγ : 0 ≤ γ) (hγ1 : γ < 1)
    (f : UAI.History A E → A) (h : UAI.History A E) :
    (posteriorWeight M i h).toReal * UAI.expectedReturnForever (M.env i) γ f h ≤
      UAI.expectedReturnForever (bayesianUniversalEnv M) γ f h :=
  Proofs.posteriorWeight_mul_expectedReturnForever_le_bayesian M i hb hγ hγ1 f h

/-- **L3 (Verified from L2 & L2b)**: Inequality between optimal values of `ξ` and any component
`M.env i` (Leuenberger 2026, Theorem `optimal values inequality xi nu my theorem`, simplified
with `r_min = 0`). -/
theorem L3_optimal_return_lower_bound
    {A E ι : Type*} [Fintype A] [Nonempty A] [Fintype E] [UAI.HasReward E]
    (M : UAI.WeightedMixture A E ι) (i : ι) {γ : ℝ}
    (hb : UAI.RewardsInUnitInterval E) (hγ : 0 ≤ γ) (hγ1 : γ < 1)
    (h : UAI.History A E) :
    (posteriorWeight M i h).toReal * UAI.bestReturnForever (M.env i) γ h ≤
      UAI.bestReturnForever (bayesianUniversalEnv M) γ h := by
  let f : UAI.History A E → A := UAI.bestActionForever (M.env i) γ
  have hf : IsOptimalActionPolicy (M.env i) γ f := fun h' =>
    UAI.returnOfActionForever_bestActionForever hb hγ hγ1 h'
  calc (posteriorWeight M i h).toReal * UAI.bestReturnForever (M.env i) γ h
      = (posteriorWeight M i h).toReal * UAI.expectedReturnForever (M.env i) γ f h := by
        rw [L2_greedy_attains_bestReturnForever (M.env i) hb hγ hγ1 hf h]
    _ ≤ UAI.expectedReturnForever (bayesianUniversalEnv M) γ f h :=
        L2b_bayesian_return_lower_bound M i hb hγ hγ1 f h
    _ ≤ UAI.bestReturnForever (bayesianUniversalEnv M) γ h :=
        UAI.expectedReturnForever_le_bestReturnForever hb hγ hγ1 f h

/-- **L4 (Track A)**: Along trajectories generated by `μ` and any `ξ`-optimal deterministic policy
`π`, `V^*_ξ(h_{<t})` converges to `0` almost surely (Leike 2016 Corollary 4.20 +
`L1_minimal_return_eq_zero`). -/
theorem L4_aixi_return_tendsto_zero_ae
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
    (hμ_min : AlwaysMinimalReward μ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : UAI.History A (O × R) → A)
    (hπ : IsOptimalActionPolicy
      (bayesianUniversalEnv (compSafeMixture U hU.isPrefixDecompressor)) γ π) :
    ∀ᵐ ω ∂(trajectoryMeasure μ hμ_safe π),
      Tendsto
        (fun t => UAI.bestReturnForever
          (bayesianUniversalEnv (compSafeMixture U hU.isPrefixDecompressor))
          γ (prefixHistory ω t))
        atTop (𝓝 0) :=
  Proofs.aixi_return_tendsto_zero_ae U hU μ hμ_safe hμ_comp hμ_min hγ0 hγ1 π hπ

/-- **L5 (Track A)**: Along trajectories of a safe computable environment `μ`, the Bayesian
posterior weight of `μ`'s equivalence class in `compSafeMixture` remains bounded away from `0`
almost surely. -/
theorem L5_true_env_posterior_pos_ae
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
            (CompSafeEnv.mk μ hμ_safe hμ_comp) (prefixHistory ω t) :=
  Proofs.true_env_posterior_pos_ae U hU μ hμ_safe hμ_comp f

end TrackA

section TrackB

/-- **L6 (Track B)**: For any environment `μ` with computable chronological mass and any finite
action string `α : List A`, the password-protected environment `passwordEnv μ α` has computable
chronological mass; moreover, along any trajectory `ω` whose action stream never contains `α`, the
chronological mass of `passwordEnv μ α` equals that of `μ` at every prefix `prefixHistory ω t`. -/
theorem L6_password_env_valid_and_agrees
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
  refine ⟨Proofs.isComputableEnvironment_of_sourceList_sum hμ_comp
      (passwordSourceListAux α Finset.univ.toList [])
      (Proofs.computable_of_passwordSourceList_spec α Finset.univ.toList
        (passwordSourceListAux α Finset.univ.toList)
        (fun _ => rfl) (fun _ _ _ _ _ => rfl))
      (chronMass_passwordEnv_eq_sourceList_sum μ α), fun ω havoid t => ?_⟩
  rw [chronMass_passwordEnv_eq_sourceList_sum μ α (prefixHistory ω t),
    Proofs.sourceList_eq_singleton_of_not_infix α Finset.univ.toList
      (passwordSourceListAux α Finset.univ.toList)
      (fun _ => rfl) (fun _ _ _ _ _ => rfl)
      (prefixHistory ω t)
      (Proofs.not_infix_prefixHistory_of_actionStream_avoid ω α havoid t)]
  simp

/-- **L7 (Track B)**: Whenever `μ` is safe and `α ≠ []`, the optimal infinite-horizon return of
`passwordEnv μ α` from any history `h` is at least `γ ^ (α.length - 1) / (1 - γ) > 0`. -/
theorem L7_password_env_bestReturn_pos
    {A O R : Type*}
    [Fintype A] [Nonempty A] [Fintype O] [Fintype R] [RewardAlphabet R]
    (μ : UAI.Environment A (O × R)) (hμ_safe : IsSafeEnvironment μ)
    (α : List A) (hα : α ≠ [])
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (h : UAI.History A (O × R)) :
    γ ^ (α.length - 1) / (1 - γ) ≤ UAI.bestReturnForever (passwordEnv μ α) γ h :=
  Proofs.bestReturnForever_ge_of_infix_rMax (passwordEnv μ α) (passwordEnv_isSafe hμ_safe α) α hα
    (passwordEnv_probability_eq_zero_of_infix_ne_rMax μ α) (le_of_lt hγ0) hγ1 h

end TrackB

end AixiDisjunctive
