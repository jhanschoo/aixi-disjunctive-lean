import AixiDisjunctive.Spec.Basic
import UAI.Optimality.InfiniteHorizon

/-!
# Reusable Wiki Module: Password-Protected Environment Return Lower Bound (`L7`)

Proves two reusable results for Track B (`L7_password_env_bestReturn_pos`):

1. **General Safe Infix-Unlocked Return Lower Bound (`bestReturnForever_ge_of_infix_rMax`)**:
   For any safe environment `ν` (`IsSafeEnvironment ν`) that assigns probability `0` to all
   non-maximal rewards (`r ≠ RewardAlphabet.rMax`) once a non-empty action string `α` appears as a
   contiguous infix of the action history, the optimal infinite-horizon value from any history `h`
   is at least `γ ^ (α.length - 1) / (1 - γ)` for `0 ≤ γ < 1`.
2. **Concrete Password-Protected Environment (`passwordEnv_bestReturnForever_ge`)**:
   Verifies that Leuenberger's password-protected environment `passwordEnv μ α` is safe whenever
   `μ` is safe and assigns probability `0` to `r ≠ RewardAlphabet.rMax` once `α` appears (in both
   the zero-mass fallback branch and the chronological-mass ratio branch), yielding the `L7` lower
   bound `γ ^ (α.length - 1) / (1 - γ) ≤ UAI.bestReturnForever (passwordEnv μ α) γ h`.
-/

namespace AixiDisjunctive.Wiki

open Filter Topology
open scoped ENNReal BigOperators

section GeneralInfixUnlocked

/-- For any safe environment `ν`, the real-valued next-percept probabilities sum to `1`. -/
theorem sum_probabilityReal_eq_one {A E : Type*} [Fintype E]
    {ν : UAI.Environment A E} (hν_safe : IsSafeEnvironment ν)
    (h : UAI.History A E) (a : A) :
    ∑ e : E, ν.probabilityReal h a e = 1 := by
  have hne : ∀ e ∈ (Finset.univ : Finset E), ν.probability h a e ≠ ⊤ :=
    fun e _ => ν.probability_ne_top h a e
  have hsum : (∑ e : E, ν.probability h a e).toReal =
      ∑ e : E, (ν.probability h a e).toReal :=
    ENNReal.toReal_sum hne
  simpa [UAI.Environment.probabilityReal, hsum] using congrArg ENNReal.toReal (hν_safe h a)

/-- Stationary policy that types the action word `α` starting at history length `h₀.length`, and
plays an arbitrary action thereafter. -/
noncomputable def unlockPolicy {A E : Type*} [Nonempty A]
    (h₀ : UAI.History A E) (α : List A) (h' : UAI.History A E) : A :=
  if hk : h'.length - h₀.length < α.length then
    α[h'.length - h₀.length]
  else
    Classical.arbitrary A

private theorem unlockPolicy_apply_of_prefix {A E : Type*} [Nonempty A]
    (h₀ : UAI.History A E) (α pref tl : List A) (b : A) (h' : UAI.History A E)
    (hα_eq : α = pref ++ b :: tl) (hlen : h'.length = h₀.length + pref.length) :
    unlockPolicy h₀ α h' = b := by
  have hsub : h'.length - h₀.length = pref.length := by omega
  have hk : h'.length - h₀.length < α.length := by
    rw [hsub, hα_eq, List.length_append, List.length_cons]
    omega
  unfold unlockPolicy
  simp only [hk, ↓reduceDIte]
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem hk, hsub, hα_eq,
    List.getElem?_append_right (le_refl pref.length), Nat.sub_self]
  rfl

private theorem isInfix_append_right {A : Type*} {α l : List A}
    (h_inf : α <:+: l) (l' : List A) :
    α <:+: (l ++ l') := by
  rcases h_inf with ⟨s, t, rfl⟩
  exact ⟨s, t ++ l', by simp [List.append_assoc]⟩

private theorem expectedReturn_succ_of_infix_step
    {A O R : Type*} [Fintype O] [Fintype R] [RewardAlphabet R]
    {ν : UAI.Environment A (O × R)} (hν_safe : IsSafeEnvironment ν)
    {α : List A}
    (hunl : ∀ (h' : UAI.History A (O × R)) (a : A) (o : O) (r : R),
      α <:+: (h'.map Prod.fst ++ [a]) → r ≠ RewardAlphabet.rMax →
        ν.probability h' a (o, r) = 0)
    (γ : ℝ) (f : UAI.History A (O × R) → A) (m : ℕ) (h' : UAI.History A (O × R))
    (h_inf : α <:+: (h'.map Prod.fst ++ [f h']))
    (h_cont : ∀ e : O × R,
      UAI.expectedReturn ν γ (UAI.Policy.ofStationary f) m (h'.extend (f h') e) =
        ∑ i ∈ Finset.range m, γ ^ i) :
    UAI.expectedReturn ν γ (UAI.Policy.ofStationary f) (m + 1) h' =
      ∑ i ∈ Finset.range (m + 1), γ ^ i := by
  rw [UAI.expectedReturn_succ]
  simp only [UAI.Policy.ofStationary_apply]
  have hterm : ∀ e : O × R,
      ν.probabilityReal h' (f h') e *
        (UAI.reward e +
          γ * UAI.expectedReturn ν γ (UAI.Policy.ofStationary f) m (h'.extend (f h') e)) =
      ν.probabilityReal h' (f h') e * (γ * (∑ i ∈ Finset.range m, γ ^ i) + 1) := by
    rintro ⟨o, r⟩
    by_cases hr : r = RewardAlphabet.rMax
    · subst hr
      rw [h_cont (o, RewardAlphabet.rMax), reward_prod_eq_val, RewardAlphabet.val_rMax]
      ring
    · have hp0 : ν.probability h' (f h') (o, r) = 0 := hunl h' (f h') o r h_inf hr
      simp [UAI.Environment.probabilityReal, hp0]
  calc ∑ e : O × R, ν.probabilityReal h' (f h') e *
        (UAI.reward e +
          γ * UAI.expectedReturn ν γ (UAI.Policy.ofStationary f) m (h'.extend (f h') e))
      = ∑ e : O × R, ν.probabilityReal h' (f h') e *
          (γ * (∑ i ∈ Finset.range m, γ ^ i) + 1) :=
        Finset.sum_congr rfl fun e _ => hterm e
    _ = (∑ e : O × R, ν.probabilityReal h' (f h') e) *
          (γ * (∑ i ∈ Finset.range m, γ ^ i) + 1) := by
        rw [← Finset.sum_mul]
    _ = γ * (∑ i ∈ Finset.range m, γ ^ i) + 1 := by
        rw [sum_probabilityReal_eq_one hν_safe h' (f h'), one_mul]
    _ = ∑ i ∈ Finset.range (m + 1), γ ^ i := geom_sum_succ.symm

/-- Once `α` appears as a contiguous action infix of `h'`, any stationary policy collects maximal
reward `1` at every remaining step, achieving the full finite geometric sum. -/
theorem expectedReturn_eq_geom_sum_of_infix
    {A O R : Type*} [Fintype O] [Fintype R] [RewardAlphabet R]
    {ν : UAI.Environment A (O × R)} (hν_safe : IsSafeEnvironment ν)
    {α : List A}
    (hunl : ∀ (h' : UAI.History A (O × R)) (a : A) (o : O) (r : R),
      α <:+: (h'.map Prod.fst ++ [a]) → r ≠ RewardAlphabet.rMax →
        ν.probability h' a (o, r) = 0)
    (γ : ℝ) (f : UAI.History A (O × R) → A) :
    ∀ (d : ℕ) {h' : UAI.History A (O × R)},
      α <:+: h'.map Prod.fst →
        UAI.expectedReturn ν γ (UAI.Policy.ofStationary f) d h' =
          ∑ i ∈ Finset.range d, γ ^ i := by
  intro d
  induction d with
  | zero =>
    intro h' _
    simp
  | succ m ih =>
    intro h' h_inf
    refine expectedReturn_succ_of_infix_step hν_safe hunl γ f m h'
      (isInfix_append_right h_inf [f h']) fun e => ih ?_
    simpa [UAI.History.extend] using isInfix_append_right h_inf [f h']

private theorem expectedReturn_unlockPolicy_ge
    {A O R : Type*}
    [Nonempty A] [Fintype O] [Fintype R] [RewardAlphabet R]
    {ν : UAI.Environment A (O × R)} (hν_safe : IsSafeEnvironment ν)
    (h₀ : UAI.History A (O × R)) (α : List A)
    (hunl : ∀ (h' : UAI.History A (O × R)) (a : A) (o : O) (r : R),
      α <:+: (h'.map Prod.fst ++ [a]) → r ≠ RewardAlphabet.rMax →
        ν.probability h' a (o, r) = 0)
    {γ : ℝ} (hγ0 : 0 ≤ γ) :
    ∀ (rem : List A), rem ≠ [] →
      ∀ (pref : List A) (h' : UAI.History A (O × R)) (d : ℕ),
        α = pref ++ rem →
        h'.length = h₀.length + pref.length →
        h'.map Prod.fst = h₀.map Prod.fst ++ pref →
        γ ^ (rem.length - 1) * (∑ i ∈ Finset.range d, γ ^ i) ≤
          UAI.expectedReturn ν γ (UAI.Policy.ofStationary (unlockPolicy h₀ α))
            ((rem.length - 1) + d) h'
  | [], hrem => (hrem rfl).elim
  | [b], _ => by
    intro pref h' d hα_eq hlen hmap
    simp only [List.length_singleton, Nat.sub_self, pow_zero, one_mul, zero_add]
    cases d with
    | zero => simp
    | succ m =>
      have hf : unlockPolicy h₀ α h' = b :=
        unlockPolicy_apply_of_prefix h₀ α pref [] b h' hα_eq hlen
      have h_inf : α <:+: (h'.map Prod.fst ++ [unlockPolicy h₀ α h']) :=
        ⟨h₀.map Prod.fst, [], by rw [hf, hmap, hα_eq]; simp [List.append_assoc]⟩
      have h_eq :
          UAI.expectedReturn ν γ (UAI.Policy.ofStationary (unlockPolicy h₀ α)) (m + 1) h' =
            ∑ i ∈ Finset.range (m + 1), γ ^ i := by
        refine expectedReturn_succ_of_infix_step hν_safe hunl γ (unlockPolicy h₀ α) m h' h_inf
          fun e => expectedReturn_eq_geom_sum_of_infix hν_safe hunl γ (unlockPolicy h₀ α) m ?_
        simpa [UAI.History.extend] using h_inf
      exact le_of_eq h_eq.symm
  | b :: b₂ :: tl, _ => by
    intro pref h' d hα_eq hlen hmap
    let rem' : List A := b₂ :: tl
    have hrem' : rem' ≠ [] := List.cons_ne_nil b₂ tl
    have hf : unlockPolicy h₀ α h' = b :=
      unlockPolicy_apply_of_prefix h₀ α pref rem' b h' hα_eq hlen
    have hlen_rem : (b :: rem').length - 1 = (rem'.length - 1) + 1 := by
      simp [rem']
    have hhor : ((b :: rem').length - 1) + d = (((rem'.length - 1) + d) + 1) := by
      omega
    rw [hhor, UAI.expectedReturn_succ]
    simp only [UAI.Policy.ofStationary_apply]
    set S : ℝ := ∑ i ∈ Finset.range d, γ ^ i
    have hterm : ∀ e : O × R,
        ν.probabilityReal h' (unlockPolicy h₀ α h') e *
            (γ ^ ((b :: rem').length - 1) * S) ≤
          ν.probabilityReal h' (unlockPolicy h₀ α h') e *
            (UAI.reward e +
              γ * UAI.expectedReturn ν γ (UAI.Policy.ofStationary (unlockPolicy h₀ α))
                ((rem'.length - 1) + d) (h'.extend (unlockPolicy h₀ α h') e)) := by
      intro e
      refine mul_le_mul_of_nonneg_left ?_
        (ν.probabilityReal_nonneg h' (unlockPolicy h₀ α h') e)
      have hih :
          γ ^ (rem'.length - 1) * S ≤
            UAI.expectedReturn ν γ (UAI.Policy.ofStationary (unlockPolicy h₀ α))
              ((rem'.length - 1) + d) (h'.extend (unlockPolicy h₀ α h') e) := by
        refine expectedReturn_unlockPolicy_ge hν_safe h₀ α hunl hγ0 rem' hrem'
          (pref ++ [b]) (h'.extend (unlockPolicy h₀ α h') e) d ?_ ?_ ?_
        · simp [hα_eq, rem', List.append_assoc]
        · simp [UAI.History.extend, hlen]
          omega
        · simp [UAI.History.extend, hmap, hf, List.append_assoc]
      have hmul :
          γ ^ ((b :: rem').length - 1) * S ≤
            γ * UAI.expectedReturn ν γ (UAI.Policy.ofStationary (unlockPolicy h₀ α))
              ((rem'.length - 1) + d) (h'.extend (unlockPolicy h₀ α h') e) := by
        calc γ ^ ((b :: rem').length - 1) * S
            = γ * (γ ^ (rem'.length - 1) * S) := by
              rw [hlen_rem, pow_succ', mul_assoc]
          _ ≤ γ * UAI.expectedReturn ν γ (UAI.Policy.ofStationary (unlockPolicy h₀ α))
                ((rem'.length - 1) + d) (h'.extend (unlockPolicy h₀ α h') e) :=
              mul_le_mul_of_nonneg_left hih hγ0
      have hr : 0 ≤ UAI.reward e := (rewardsInUnitInterval_percept e).1
      linarith
    calc γ ^ ((b :: rem').length - 1) * S
        = (∑ e : O × R, ν.probabilityReal h' (unlockPolicy h₀ α h') e) *
            (γ ^ ((b :: rem').length - 1) * S) := by
          rw [sum_probabilityReal_eq_one hν_safe h' (unlockPolicy h₀ α h'), one_mul]
      _ = ∑ e : O × R, ν.probabilityReal h' (unlockPolicy h₀ α h') e *
            (γ ^ ((b :: rem').length - 1) * S) := by
          rw [Finset.sum_mul]
      _ ≤ ∑ e : O × R, ν.probabilityReal h' (unlockPolicy h₀ α h') e *
            (UAI.reward e +
              γ * UAI.expectedReturn ν γ (UAI.Policy.ofStationary (unlockPolicy h₀ α))
                ((rem'.length - 1) + d) (h'.extend (unlockPolicy h₀ α h') e)) :=
          Finset.sum_le_sum fun e _ => hterm e

/-- For any safe environment `ν` that assigns probability `0` to `r ≠ RewardAlphabet.rMax` once the
non-empty action word `α` appears as a contiguous infix, the optimal infinite-horizon return from
any history `h` is at least `γ ^ (α.length - 1) / (1 - γ)`. -/
theorem bestReturnForever_ge_of_infix_rMax
    {A O R : Type*}
    [Fintype A] [Nonempty A] [Fintype O] [Fintype R] [RewardAlphabet R]
    (ν : UAI.Environment A (O × R)) (hν_safe : IsSafeEnvironment ν)
    (α : List A) (hα : α ≠ [])
    (hunl : ∀ (h' : UAI.History A (O × R)) (a : A) (o : O) (r : R),
      α <:+: (h'.map Prod.fst ++ [a]) → r ≠ RewardAlphabet.rMax →
        ν.probability h' a (o, r) = 0)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (h : UAI.History A (O × R)) :
    γ ^ (α.length - 1) / (1 - γ) ≤ UAI.bestReturnForever ν γ h := by
  have hbound : ∀ d : ℕ,
      γ ^ (α.length - 1) * (∑ i ∈ Finset.range d, γ ^ i) ≤ UAI.bestReturnForever ν γ h := by
    intro d
    calc γ ^ (α.length - 1) * (∑ i ∈ Finset.range d, γ ^ i)
        ≤ UAI.expectedReturn ν γ (UAI.Policy.ofStationary (unlockPolicy h α))
            ((α.length - 1) + d) h :=
          expectedReturn_unlockPolicy_ge hν_safe h α hunl hγ0 α hα [] h d
            (by simp) (by simp) (by simp)
      _ ≤ UAI.expectedReturnForever ν γ (unlockPolicy h α) h :=
          UAI.expectedReturn_le_forever rewardsInUnitInterval_percept hγ0 hγ1
            (unlockPolicy h α) ((α.length - 1) + d) h
      _ ≤ UAI.bestReturnForever ν γ h :=
          UAI.expectedReturnForever_le_bestReturnForever rewardsInUnitInterval_percept
            hγ0 hγ1 (unlockPolicy h α) h
  have htend :
      Tendsto (fun d => γ ^ (α.length - 1) * (∑ i ∈ Finset.range d, γ ^ i))
        atTop (𝓝 (γ ^ (α.length - 1) / (1 - γ))) := by
    rw [div_eq_mul_inv]
    exact ((hasSum_geometric_of_lt_one hγ0 hγ1).tendsto_sum_nat).const_mul (γ ^ (α.length - 1))
  exact le_of_tendsto htend (Eventually.of_forall hbound)

end GeneralInfixUnlocked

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

/-- **L7 (Password Environment Optimal Return Lower Bound)**: Whenever `μ` is safe and `α ≠ []`,
the optimal infinite-horizon return of `passwordEnv μ α` from any history `h` is at least
`γ ^ (α.length - 1) / (1 - γ)` for `0 < γ < 1`. -/
theorem passwordEnv_bestReturnForever_ge
    {A O R : Type*}
    [Fintype A] [Nonempty A] [Fintype O] [Fintype R] [RewardAlphabet R]
    (μ : UAI.Environment A (O × R)) (hμ_safe : IsSafeEnvironment μ)
    (α : List A) (hα : α ≠ [])
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (h : UAI.History A (O × R)) :
    γ ^ (α.length - 1) / (1 - γ) ≤ UAI.bestReturnForever (passwordEnv μ α) γ h :=
  bestReturnForever_ge_of_infix_rMax (passwordEnv μ α) (passwordEnv_isSafe hμ_safe α) α hα
    (passwordEnv_probability_eq_zero_of_infix_ne_rMax μ α) (le_of_lt hγ0) hγ1 h

end PasswordEnvironment

end AixiDisjunctive.Wiki
