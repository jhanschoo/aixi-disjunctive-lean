# Promising Strategy: Track B (`L6` & `L7`)

- **Category:** `promising`
- **Target Lemmas:** `L6_password_env_valid_and_agrees`, `L7_password_env_bestReturn_pos`

## Strategy for `L6` (`IsComputableEnvironment (passwordEnv μ α)`)

1. Unpack `[cμ, hcμ] := hμ_comp`. Recall `cμ` computes `q ≈ μ.probability h a e` to within `2^(-s)`.
2. Since `[Primcodable A]`, `[Primcodable O]`, `[Primcodable R]` hold and `Fintype R` is finite, write a computable `Bool`-valued infix checker `hasInfixBool [DecidableEq A] (α xs : List A) : Bool` (using `Encodable.encode_injective` so `Primcodable` gives decidable equality computably!) and prove `hasInfixBool α xs = true ↔ α <:+: xs`.
3. To approximate `obsMarginal μ h a o = ∑ r : R, μ.probability h a (o, r)` within `2^(-s)`, query `cμ` at precision `s' := s + ⌈log₂(|R| + 1)⌉` for each `r ∈ Finset.univ` (fixing a canonical list `Finset.univ.toList` of `R`), sum the numerators, and rescale back to precision `s` (`Nat.div` / dyadic arithmetic).
4. Wrap in `Nat.Partrec.Code.exists_code` (mirroring `KolmogorovMathlib/Solomonoff/MeasureIndex.lean:58-96`) to produce `cν : ℕ` proving `IsComputableEnvironment (passwordEnv μ α)`.
5. For `chronMass` agreement: prove a 1-step lemma showing that if `¬ (α <:+: (h.map Prod.fst ++ [a]))`, then `(passwordEnv μ α).probability h a (o, r) = μ.probability h a (o, r)` (using `hμ_min`), and induct on `t` via `prefixHistory_succ` and `chronMass_extend`.

## Strategy for `L7` (`γ^(α.length - 1) / (1 - γ) ≤ UAI.bestReturnForever (passwordEnv μ α) γ h`)

1. Construct an explicit stationary policy `f_unlock (h₀ : History) (α : List A) : History → A` that compares `h'`'s length against `h₀.length`: at step `k = h'.length - h₀.length < α.length`, return `α[k]`, else return `default : A`.
2. Prove `UAI.expectedReturnForever (passwordEnv μ α) γ (f_unlock h₀ α) h₀ ≥ γ^(α.length - 1) / (1 - γ)` by:
   - Showing for any `n ≥ α.length`, the first `α.length - 1` steps yield `≥ 0` and every step `k ≥ α.length - 1` has `α <:+: ...` unlocked, hence `(passwordEnv μ α)` puts total mass `1` (`hμ_safe`) on `(o, rMax)` with `reward = 1`, yielding `∑_{k = α.length - 1}^{n - 1} γ^k`!
   - Taking `n → ∞` and applying `UAI.expectedReturnForever_le_bestReturnForever`.
