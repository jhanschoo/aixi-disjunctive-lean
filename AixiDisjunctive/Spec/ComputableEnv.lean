import AixiDisjunctive.Spec.Basic
import UAI.UniversalPrior.Mixtures
import KolmogorovMathlib.Solomonoff.MeasureIndex
import KolmogorovMathlib.AlgorithmicStatistics.DeficiencyTest
import Mathlib.Computability.PartrecCode

/-!
# Computable Safe Chronological Environments and the Complexity-Weighted Mixture

This module defines computable chronological indices for `UAI.Environment A E` (paralleling
`KolmogorovMathlib.Solomonoff.MeasureIndex`), the extensional quotient type `CompSafeEnv A E` of
safe computable chronological measures `M_comp` (identifying environments whose `chronMass` agrees
on all histories so unreachable zero-mass branches are not double-counted), their prefix Kolmogorov
complexity `computableEnvComplexity U ν`, the Kraft subnormalization theorem
`tsum_complexityWeight_compSafeEnv_le_one`, and the complexity-weighted universal mixture
`compSafeMixture U hU`.
-/

namespace AixiDisjunctive

open scoped ENNReal

section ComputableIndex

variable {A E : Type*} [Fintype E] [Primcodable A] [Primcodable E]

/-- `c : ℕ` is a computable chronological index for environment `ν` if the partial recursive code
`Denumerable.ofNat Nat.Partrec.Code c` halts on every encoded query `(h, s)` with a numerator
`q : ℕ` whose dyadic rational `q / 2^s` lies within `2^(-s)` of the chronological history mass
`chronMass ν h` on both sides. -/
def IsComputableEnvironmentIndex (ν : UAI.Environment A E) (c : ℕ) : Prop :=
  ∀ (h : UAI.History A E) (s : ℕ),
    ∃ q ∈ (Denumerable.ofNat Nat.Partrec.Code c).eval (Encodable.encode (h, s)),
      Kolmogorov.dyadicValue q s ≤ chronMass ν h + Kolmogorov.dyadicValue 1 s ∧
        chronMass ν h ≤ Kolmogorov.dyadicValue q s + Kolmogorov.dyadicValue 1 s

/-- An environment `ν` is computable (as a chronological measure) if `chronMass ν` admits a
computable index `c : ℕ`. -/
def IsComputableEnvironment (ν : UAI.Environment A E) : Prop :=
  ∃ c : ℕ, IsComputableEnvironmentIndex ν c

/-- `IsComputableEnvironmentIndex` depends only on `chronMass ν`. -/
theorem IsComputableEnvironmentIndex.congr {ν₁ ν₂ : UAI.Environment A E} {c : ℕ}
    (heq : chronMass ν₁ = chronMass ν₂) (h₁ : IsComputableEnvironmentIndex ν₁ c) :
    IsComputableEnvironmentIndex ν₂ c := by
  simpa only [IsComputableEnvironmentIndex, heq] using h₁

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

/-- A computable index uniquely determines the environment's chronological prefix mass. -/
theorem IsComputableEnvironmentIndex.chronMass_eq {ν₁ ν₂ : UAI.Environment A E} {c : ℕ}
    (h₁ : IsComputableEnvironmentIndex ν₁ c) (h₂ : IsComputableEnvironmentIndex ν₂ c) :
    chronMass ν₁ = chronMass ν₂ := by
  funext h
  have hle : ∀ (m₁ m₂ : UAI.History A E → ℝ≥0∞),
      (∀ s, ∃ q ∈ (Denumerable.ofNat Nat.Partrec.Code c).eval (Encodable.encode (h, s)),
        Kolmogorov.dyadicValue q s ≤ m₁ h + Kolmogorov.dyadicValue 1 s ∧
          m₁ h ≤ Kolmogorov.dyadicValue q s + Kolmogorov.dyadicValue 1 s) →
      (∀ s, ∃ q ∈ (Denumerable.ofNat Nat.Partrec.Code c).eval (Encodable.encode (h, s)),
        Kolmogorov.dyadicValue q s ≤ m₂ h + Kolmogorov.dyadicValue 1 s ∧
          m₂ h ≤ Kolmogorov.dyadicValue q s + Kolmogorov.dyadicValue 1 s) →
      m₁ h ≤ m₂ h := by
    intro m₁ m₂ hm₁ hm₂
    have hstep : ∀ s : ℕ, m₁ h ≤ m₂ h + Kolmogorov.dyadicValue 1 s * 2 := by
      intro s
      rcases hm₁ s with ⟨n₁, hn₁, _h₁_le, h₁_ge⟩
      rcases hm₂ s with ⟨n₂, hn₂, h₂_le, _⟩
      have heq : n₁ = n₂ := Part.mem_unique hn₁ hn₂
      rw [heq] at h₁_ge
      have hcomb : m₁ h + Kolmogorov.dyadicValue 1 s ≤
          (m₂ h + Kolmogorov.dyadicValue 1 s + Kolmogorov.dyadicValue 1 s) +
            Kolmogorov.dyadicValue 1 s := by
        calc m₁ h + Kolmogorov.dyadicValue 1 s
            ≤ Kolmogorov.dyadicValue n₂ s + Kolmogorov.dyadicValue 1 s +
                Kolmogorov.dyadicValue 1 s := add_le_add h₁_ge le_rfl
          _ ≤ (m₂ h + Kolmogorov.dyadicValue 1 s) + Kolmogorov.dyadicValue 1 s +
                Kolmogorov.dyadicValue 1 s :=
              add_le_add (add_le_add h₂_le le_rfl) le_rfl
      have hcancel := (ENNReal.add_le_add_iff_right (dyadicValue_one_ne_top s)).mp hcomb
      have hrearr : m₂ h + Kolmogorov.dyadicValue 1 s + Kolmogorov.dyadicValue 1 s =
          m₂ h + Kolmogorov.dyadicValue 1 s * 2 := by
        rw [mul_two, add_assoc]
      rwa [hrearr] at hcancel
    have hinf : ⨅ s : ℕ, (m₂ h + Kolmogorov.dyadicValue 1 s * 2) = m₂ h := by
      rw [← ENNReal.add_iInf, iInf_dyadicValue_two_eq_zero, add_zero]
    rw [← hinf]
    exact le_iInf hstep
  exact le_antisymm (hle (chronMass ν₁) (chronMass ν₂) (h₁ h) (h₂ h))
    (hle (chronMass ν₂) (chronMass ν₁) (h₂ h) (h₁ h))

end ComputableIndex

section CompSafeMixture

variable {A E : Type*} [Fintype E] [Primcodable A] [Primcodable E]

/-- Raw subtype of safe `UAI.Environment`s with computable chronological mass, prior to
quotienting by chronological equivalence. -/
def CompSafeEnvRaw (A E : Type*) [Fintype E] [Primcodable A] [Primcodable E] : Type _ :=
  { ν : UAI.Environment A E // IsSafeEnvironment ν ∧ IsComputableEnvironment ν }

/-- Equivalence relation identifying safe computable environments that assign the same
chronological mass to every finite history (differing at most on unreachable zero-mass branches). -/
instance compSafeEnvSetoid (A E : Type*) [Fintype E] [Primcodable A] [Primcodable E] :
    Setoid (CompSafeEnvRaw A E) where
  r ν₁ ν₂ := chronMass ν₁.val = chronMass ν₂.val
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- The extensional model class `M_comp` of safe computable chronological environments: the
quotient of `CompSafeEnvRaw A E` by `chronMass` equality. -/
def CompSafeEnv (A E : Type*) [Fintype E] [Primcodable A] [Primcodable E] : Type _ :=
  Quotient (compSafeEnvSetoid A E)

/-- Construct an element of `CompSafeEnv A E` from a safe computable `UAI.Environment`. -/
def CompSafeEnv.mk (ν : UAI.Environment A E) (h_safe : IsSafeEnvironment ν)
    (h_comp : IsComputableEnvironment ν) : CompSafeEnv A E :=
  Quotient.mk (compSafeEnvSetoid A E) ⟨ν, h_safe, h_comp⟩

/-- Canonical representative `UAI.Environment A E` of an equivalence class in `CompSafeEnv A E`. -/
noncomputable def CompSafeEnv.env (q : CompSafeEnv A E) : UAI.Environment A E :=
  (Quotient.out q).val

/-- The chosen representative of `CompSafeEnv.mk ν h_safe h_comp` has the exact same `chronMass`
as `ν`. -/
@[simp]
theorem chronMass_compSafeEnv_mk (ν : UAI.Environment A E) (h_safe : IsSafeEnvironment ν)
    (h_comp : IsComputableEnvironment ν) :
    chronMass (CompSafeEnv.mk ν h_safe h_comp).env = chronMass ν :=
  @Quotient.mk_out (CompSafeEnvRaw A E) (compSafeEnvSetoid A E) ⟨ν, h_safe, h_comp⟩

/-- Every representative `q.env` is a safe environment. -/
theorem CompSafeEnv.env_isSafe (q : CompSafeEnv A E) : IsSafeEnvironment q.env :=
  (Quotient.out q).2.1

/-- Every representative `q.env` has computable chronological mass. -/
theorem CompSafeEnv.env_isComputable (q : CompSafeEnv A E) : IsComputableEnvironment q.env :=
  (Quotient.out q).2.2

/-- Two classes in `CompSafeEnv A E` are equal whenever their representatives have equal
`chronMass`. -/
theorem CompSafeEnv.ext_chronMass {q₁ q₂ : CompSafeEnv A E}
    (h : chronMass q₁.env = chronMass q₂.env) : q₁ = q₂ := by
  rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
  exact Quotient.sound h

/-- The prefix Kolmogorov complexity `K(ν)` of a safe computable chronological environment `ν`,
defined as the minimal `KPNat U c` over indices `c` approximating `chronMass ν.env`. -/
noncomputable def computableEnvComplexity (U : Kolmogorov.Map) (ν : CompSafeEnv A E) : ENat :=
  ⨅ (c : ℕ) (_ : IsComputableEnvironmentIndex ν.env c), Kolmogorov.KPNat U c

/-- For every `ν : CompSafeEnv A E`, its minimal complexity is attained by some index `c`. -/
theorem exists_index_KPNat_eq_computableEnvComplexity (U : Kolmogorov.Map)
    (ν : CompSafeEnv A E) :
    ∃ c : ℕ, IsComputableEnvironmentIndex ν.env c ∧
      Kolmogorov.KPNat U c = computableEnvComplexity U ν := by
  obtain ⟨c₀, hc₀⟩ := ν.env_isComputable
  let S := { c : ℕ // IsComputableEnvironmentIndex ν.env c }
  have hne : Nonempty S := ⟨⟨c₀, hc₀⟩⟩
  have heq : computableEnvComplexity U ν = ⨅ c : S, Kolmogorov.KPNat U c.1 := by
    unfold computableEnvComplexity
    exact (iInf_subtype (p := fun c => IsComputableEnvironmentIndex ν.env c)
      (f := fun c : S => Kolmogorov.KPNat U c.1)).symm
  obtain ⟨⟨c, hc⟩, hmem⟩ := ciInf_mem (fun c : S => Kolmogorov.KPNat U c.1)
  exact ⟨c, hc, by rw [heq, ← hmem]⟩

/-- Complexity upper bound: any computable index `c` for `ν.env` bounds
`computableEnvComplexity U ν` above by `KPNat U c`. -/
theorem computableEnvComplexity_le (U : Kolmogorov.Map) (ν : CompSafeEnv A E) {c : ℕ}
    (hc : IsComputableEnvironmentIndex ν.env c) :
    computableEnvComplexity U ν ≤ Kolmogorov.KPNat U c :=
  iInf_le_of_le c (iInf_le_of_le hc le_rfl)

/-- Complexity upper bound directly from any representative `ν`: any index `c` for `ν` bounds
`computableEnvComplexity U (CompSafeEnv.mk ν h_safe h_comp)` above by `KPNat U c`. -/
theorem computableEnvComplexity_mk_le (U : Kolmogorov.Map)
    (ν : UAI.Environment A E) (h_safe : IsSafeEnvironment ν)
    (h_comp : IsComputableEnvironment ν) {c : ℕ}
    (hc : IsComputableEnvironmentIndex ν c) :
    computableEnvComplexity U (CompSafeEnv.mk ν h_safe h_comp) ≤ Kolmogorov.KPNat U c :=
  computableEnvComplexity_le U _ (hc.congr (chronMass_compSafeEnv_mk ν h_safe h_comp).symm)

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

/-- **Kraft bound for computable safe chronological environments**:
`∑' ν : CompSafeEnv A E, 2^(-K(ν)) ≤ 1`. -/
theorem tsum_complexityWeight_compSafeEnv_le_one (U : Kolmogorov.Map)
    (hU : Kolmogorov.IsPrefixDecompressor U) :
    ∑' ν : CompSafeEnv A E, Kolmogorov.complexityWeight (computableEnvComplexity U ν) ≤ 1 := by
  have hex := fun ν => exists_index_KPNat_eq_computableEnvComplexity (A := A) (E := E) U ν
  choose idx hidx hK using hex
  have hinj : Function.Injective idx := by
    intro ν₁ ν₂ h_eq
    apply CompSafeEnv.ext_chronMass
    have h₁ := hidx ν₁
    rw [h_eq] at h₁
    exact IsComputableEnvironmentIndex.chronMass_eq h₁ (hidx ν₂)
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

/-- The universal mixture over all safe computable chronological environments `CompSafeEnv A E`,
weighted by `2^(-K(ν))` relative to prefix decompressor `U`. -/
noncomputable def compSafeMixture (U : Kolmogorov.Map)
    (hU : Kolmogorov.IsPrefixDecompressor U) :
    UAI.WeightedMixture A E (CompSafeEnv A E) where
  weight ν := Kolmogorov.complexityWeight (computableEnvComplexity U ν)
  env ν := ν.env
  weight_le_one := tsum_complexityWeight_compSafeEnv_le_one U hU

end CompSafeMixture

end AixiDisjunctive
