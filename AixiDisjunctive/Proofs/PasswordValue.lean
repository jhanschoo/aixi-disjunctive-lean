import AixiDisjunctive.Spec.Basic
import UAI.Optimality.InfiniteHorizon

/-!
# General Infix-Unlocked Environment Return Lower Bound (`L7` Helper)

Proves `bestReturnForever_ge_of_infix_rMax`: for any safe environment `ν` (`IsSafeEnvironment ν`)
that assigns probability `0` to all non-maximal rewards (`r ≠ RewardAlphabet.rMax`) once a
non-empty action string `α` appears as a contiguous infix of the action history, the optimal
infinite-horizon value from any history `h` is at least `γ ^ (α.length - 1) / (1 - γ)` for
`0 ≤ γ < 1`.
-/

namespace AixiDisjunctive.Proofs

open Filter Topology
open scoped ENNReal BigOperators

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

end AixiDisjunctive.Proofs
