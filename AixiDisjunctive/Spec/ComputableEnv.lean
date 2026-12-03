import AixiDisjunctive.Spec.Basic
import UAI.UniversalPrior.Mixtures
import KolmogorovMathlib.Solomonoff.MeasureIndex
import KolmogorovMathlib.AlgorithmicStatistics.DeficiencyTest
import Mathlib.Computability.PartrecCode

/-!
# Computable Safe Environments and the Complexity-Weighted Mixture

This module defines computable indices for `UAI.Environment A E` (paralleling
`KolmogorovMathlib.Solomonoff.MeasureIndex`), the type `CompSafeEnv A E` of safe computable
environments, their prefix Kolmogorov complexity `computableEnvComplexity U ν`, the Kraft
subnormalization theorem `tsum_complexityWeight_compSafeEnv_le_one`, and the complexity-weighted
universal mixture `compSafeMixture U hU`.
-/

namespace AixiDisjunctive

open scoped ENNReal

section ComputableIndex

variable {A E : Type*} [Fintype E] [Primcodable A] [Primcodable E]

/-- `c : ℕ` is a computable index for environment `ν` if the partial recursive code
`Denumerable.ofNat Nat.Partrec.Code c` halts on every encoded query `((h, a), (e, s))` with a
numerator `q : ℕ` whose dyadic rational `q / 2^s` lies within `2^(-s)` of `ν.probability h a e`
on both sides. -/
def IsComputableEnvironmentIndex (ν : UAI.Environment A E) (c : ℕ) : Prop :=
  ∀ (h : UAI.History A E) (a : A) (e : E) (s : ℕ),
    ∃ q ∈ (Denumerable.ofNat Nat.Partrec.Code c).eval (Encodable.encode ((h, a), (e, s))),
      Kolmogorov.dyadicValue q s ≤ ν.probability h a e + Kolmogorov.dyadicValue 1 s ∧
        ν.probability h a e ≤ Kolmogorov.dyadicValue q s + Kolmogorov.dyadicValue 1 s

/-- An environment `ν` is computable if it admits a computable index `c : ℕ`. -/
def IsComputableEnvironment (ν : UAI.Environment A E) : Prop :=
  ∃ c : ℕ, IsComputableEnvironmentIndex ν c

private theorem dyadicValue_one_ne_top (s : ℕ) : Kolmogorov.dyadicValue 1 s ≠ ⊤ := by
  unfold Kolmogorov.dyadicValue
  apply ENNReal.mul_ne_top ENNReal.coe_ne_top
  apply ENNReal.inv_ne_top.mpr
  simp

private theorem iInf_dyadicValue_two_eq_zero :
    (⨅ s : ℕ, Kolmogorov.dyadicValue 1 s * 2) = 0 := by
  have h_inv_tendsto : Filter.Tendsto (fun s : ℕ => ((2 : ℝ≥0∞)⁻¹) ^ s)
      Filter.atTop (nhds 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp)
  have h_anti : Antitone (fun s : ℕ => ((2 : ℝ≥0∞)⁻¹) ^ s) := fun i j hij =>
    pow_le_pow_of_le_one zero_le (by simp) hij
  have h_inv_inf : (⨅ s : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ s) = 0 :=
    tendsto_nhds_unique (tendsto_atTop_iInf h_anti) h_inv_tendsto
  have h_val : ∀ s : ℕ, Kolmogorov.dyadicValue 1 s = ((2 : ℝ≥0∞)⁻¹) ^ s := by
    intro s
    unfold Kolmogorov.dyadicValue
    simp [ENNReal.inv_pow]
  calc (⨅ s : ℕ, Kolmogorov.dyadicValue 1 s * 2)
      = (⨅ s : ℕ, Kolmogorov.dyadicValue 1 s) * 2 := (ENNReal.iInf_mul (by simp)).symm
    _ = (⨅ s : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ s) * 2 := by
        congr 1
        exact iInf_congr h_val
    _ = 0 := by rw [h_inv_inf, zero_mul]

/-- An index uniquely determines the environment's transition probabilities. -/
theorem IsComputableEnvironmentIndex.env_eq {ν₁ ν₂ : UAI.Environment A E} {c : ℕ}
    (h₁ : IsComputableEnvironmentIndex ν₁ c) (h₂ : IsComputableEnvironmentIndex ν₂ c) :
    ν₁ = ν₂ := by
  cases ν₁ with | mk p₁ hp₁ =>
  cases ν₂ with | mk p₂ hp₂ =>
  congr 1
  funext h a e
  have hle : ∀ (q₁ q₂ : UAI.History A E → A → E → ℝ≥0∞),
      (∀ s, ∃ q ∈ (Denumerable.ofNat Nat.Partrec.Code c).eval
          (Encodable.encode ((h, a), (e, s))),
        Kolmogorov.dyadicValue q s ≤ q₁ h a e + Kolmogorov.dyadicValue 1 s ∧
          q₁ h a e ≤ Kolmogorov.dyadicValue q s + Kolmogorov.dyadicValue 1 s) →
      (∀ s, ∃ q ∈ (Denumerable.ofNat Nat.Partrec.Code c).eval
          (Encodable.encode ((h, a), (e, s))),
        Kolmogorov.dyadicValue q s ≤ q₂ h a e + Kolmogorov.dyadicValue 1 s ∧
          q₂ h a e ≤ Kolmogorov.dyadicValue q s + Kolmogorov.dyadicValue 1 s) →
      q₁ h a e ≤ q₂ h a e := by
    intro q₁ q₂ hq₁ hq₂
    have hstep : ∀ s : ℕ, q₁ h a e ≤ q₂ h a e + Kolmogorov.dyadicValue 1 s * 2 := by
      intro s
      rcases hq₁ s with ⟨n₁, hn₁, h₁_le, h₁_ge⟩
      rcases hq₂ s with ⟨n₂, hn₂, h₂_le, _⟩
      have heq : n₁ = n₂ := Part.mem_unique hn₁ hn₂
      rw [heq] at h₁_ge
      have hcomb : q₁ h a e + Kolmogorov.dyadicValue 1 s ≤
          (q₂ h a e + Kolmogorov.dyadicValue 1 s + Kolmogorov.dyadicValue 1 s) +
            Kolmogorov.dyadicValue 1 s := by
        calc q₁ h a e + Kolmogorov.dyadicValue 1 s
            ≤ Kolmogorov.dyadicValue n₂ s + Kolmogorov.dyadicValue 1 s +
                Kolmogorov.dyadicValue 1 s := add_le_add h₁_ge le_rfl
          _ ≤ (q₂ h a e + Kolmogorov.dyadicValue 1 s) + Kolmogorov.dyadicValue 1 s +
                Kolmogorov.dyadicValue 1 s :=
              add_le_add (add_le_add h₂_le le_rfl) le_rfl
      have hcancel := (ENNReal.add_le_add_iff_right (dyadicValue_one_ne_top s)).mp hcomb
      have hrearr : q₂ h a e + Kolmogorov.dyadicValue 1 s + Kolmogorov.dyadicValue 1 s =
          q₂ h a e + Kolmogorov.dyadicValue 1 s * 2 := by
        rw [mul_two, add_assoc]
      rwa [hrearr] at hcancel
    have hinf : ⨅ s : ℕ, (q₂ h a e + Kolmogorov.dyadicValue 1 s * 2) = q₂ h a e := by
      rw [← ENNReal.add_iInf, iInf_dyadicValue_two_eq_zero, add_zero]
    rw [← hinf]
    exact le_iInf hstep
  exact le_antisymm (hle p₁ p₂ (h₁ h a e) (h₂ h a e)) (hle p₂ p₁ (h₂ h a e) (h₁ h a e))

end ComputableIndex

section CompSafeMixture

variable {A E : Type*} [Fintype E] [Primcodable A] [Primcodable E]

/-- The subtype of safe, computable environments `M_comp`. -/
def CompSafeEnv (A E : Type*) [Fintype E] [Primcodable A] [Primcodable E] : Type _ :=
  { ν : UAI.Environment A E // IsSafeEnvironment ν ∧ IsComputableEnvironment ν }

/-- The prefix Kolmogorov complexity `K(ν)` of a computable safe environment `ν`, defined as the
minimal `KPNat U c` over indices `c` of `ν`. -/
noncomputable def computableEnvComplexity (U : Kolmogorov.Map) (ν : CompSafeEnv A E) : ENat :=
  ⨅ (c : ℕ) (_ : IsComputableEnvironmentIndex ν.val c), Kolmogorov.KPNat U c

/-- For every `ν : CompSafeEnv A E`, its minimal complexity is attained by some index `c`. -/
theorem exists_index_KPNat_eq_computableEnvComplexity (U : Kolmogorov.Map)
    (ν : CompSafeEnv A E) :
    ∃ c : ℕ, IsComputableEnvironmentIndex ν.val c ∧
      Kolmogorov.KPNat U c = computableEnvComplexity U ν := by
  obtain ⟨c₀, hc₀⟩ := ν.2.2
  let S := { c : ℕ // IsComputableEnvironmentIndex ν.val c }
  have hne : Nonempty S := ⟨⟨c₀, hc₀⟩⟩
  have heq : computableEnvComplexity U ν = ⨅ c : S, Kolmogorov.KPNat U c.1 := by
    unfold computableEnvComplexity
    exact (iInf_subtype (p := fun c => IsComputableEnvironmentIndex ν.val c)
      (f := fun c : S => Kolmogorov.KPNat U c.1)).symm
  obtain ⟨⟨c, hc⟩, hmem⟩ := ciInf_mem (fun c : S => Kolmogorov.KPNat U c.1)
  exact ⟨c, hc, by rw [heq, ← hmem]⟩

/-- Complexity upper bound: any computable index `c` for `ν` bounds `computableEnvComplexity U ν`
above by `KPNat U c`. -/
theorem computableEnvComplexity_le (U : Kolmogorov.Map) (ν : CompSafeEnv A E) {c : ℕ}
    (hc : IsComputableEnvironmentIndex ν.val c) :
    computableEnvComplexity U ν ≤ Kolmogorov.KPNat U c :=
  iInf_le_of_le c (iInf_le_of_le hc le_rfl)

/-- For an optimal prefix decompressor `U`, every `ν : CompSafeEnv A E` has finite complexity
and hence strictly positive complexity weight. -/
theorem computableEnvComplexity_ne_top (U : Kolmogorov.Map)
    (hU : Kolmogorov.IsOptimalPrefixConditional U) (ν : CompSafeEnv A E) :
    computableEnvComplexity U ν ≠ ⊤ := by
  obtain ⟨c, hc, _⟩ := exists_index_KPNat_eq_computableEnvComplexity U ν
  obtain ⟨c₀, hbound⟩ := Kolmogorov.KPPlain_le_length_add_log U hU
  have hfin : Kolmogorov.KPNat U c ≠ ⊤ := by
    unfold Kolmogorov.KPNat
    have hle := hbound (Kolmogorov.natToBitString c)
    have hne : (((Kolmogorov.natToBitString c).length +
        2 * (Nat.bits (Kolmogorov.natToBitString c).length).length + c₀ : ℕ) : ENat) ≠ ⊤ :=
      ENat.natCast_ne_top _
    exact ne_top_of_le_ne_top hne (by simpa using hle)
  exact ne_top_of_le_ne_top hfin (computableEnvComplexity_le U ν hc)

/-- **Kraft bound for computable safe environments**: `∑' ν : CompSafeEnv A E, 2^(-K(ν)) ≤ 1`. -/
theorem tsum_complexityWeight_compSafeEnv_le_one (U : Kolmogorov.Map)
    (hU : Kolmogorov.IsPrefixDecompressor U) :
    ∑' ν : CompSafeEnv A E, Kolmogorov.complexityWeight (computableEnvComplexity U ν) ≤ 1 := by
  have hex := fun ν => exists_index_KPNat_eq_computableEnvComplexity (A := A) (E := E) U ν
  choose idx hidx hK using hex
  have hinj : Function.Injective idx := by
    intro ν₁ ν₂ h_eq
    apply Subtype.ext
    have h₁ := hidx ν₁
    rw [h_eq] at h₁
    exact IsComputableEnvironmentIndex.env_eq h₁ (hidx ν₂)
  calc ∑' ν : CompSafeEnv A E, Kolmogorov.complexityWeight (computableEnvComplexity U ν)
      = ∑' ν : CompSafeEnv A E, Kolmogorov.complexityWeight (Kolmogorov.KPNat U (idx ν)) := by
        refine tsum_congr fun ν => ?_
        rw [hK ν]
    _ ≤ ∑' c : ℕ, Kolmogorov.complexityWeight (Kolmogorov.KPNat U c) :=
        ENNReal.tsum_comp_le_tsum_of_injective hinj
          (fun c => Kolmogorov.complexityWeight (Kolmogorov.KPNat U c))
    _ = ∑' c : ℕ,
          Kolmogorov.complexityWeight (Kolmogorov.KP U (Kolmogorov.natToBitString c) []) := by
        refine tsum_congr fun c => ?_
        rw [Kolmogorov.KPNat_def, Kolmogorov.KPPlain_eq_KP]
    _ = ∑' x : Kolmogorov.BitString, Kolmogorov.complexityWeight (Kolmogorov.KP U x []) :=
        Kolmogorov.tsum_comp_natToBitString
          (fun x => Kolmogorov.complexityWeight (Kolmogorov.KP U x []))
    _ ≤ 1 := Kolmogorov.KP_kraft_sum_le_one U hU []

/-- The universal mixture over all safe computable environments `CompSafeEnv A E`, weighted by
`2^(-K(ν))` relative to prefix decompressor `U`. -/
noncomputable def compSafeMixture (U : Kolmogorov.Map)
    (hU : Kolmogorov.IsPrefixDecompressor U) :
    UAI.WeightedMixture A E (CompSafeEnv A E) where
  weight ν := Kolmogorov.complexityWeight (computableEnvComplexity U ν)
  env ν := ν.val
  weight_le_one := tsum_complexityWeight_compSafeEnv_le_one U hU

end CompSafeMixture

end AixiDisjunctive
