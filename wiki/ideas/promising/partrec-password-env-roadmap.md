# Promising Strategy: Track B (`L6` & `L7`)

- **Category:** `promising`
- **Target Lemmas:** `L6_password_env_valid_and_agrees`, `L7_password_env_bestReturn_pos`

## Strategy for `L6` (`IsComputableEnvironment (passwordEnv μ α)`)

1. Unpack `⟨cμ, hcμ⟩ := hμ_comp`. Recall `cμ` computes `q ≈ chronMass μ h` to within `2^(-s)`.
2. Use the proved identity `chronMass_passwordEnv_eq_sourceList_sum` in `AixiDisjunctive/Decomposition.lean`:
   `chronMass (passwordEnv μ α) h = ((passwordSourceListAux α Finset.univ.toList [] h).map (chronMass μ)).sum`,
   choosing decidable equality instances from `Encodable.encode_injective` (`[Primcodable A]`, `[Primcodable R]`) so `passwordSourceListAux` is computable (`Primrec` / `Computable`).
3. To approximate the finite list sum of length `L.length` within `2^(-s)`, query `cμ` on each `h' ∈ L` at precision `s' := s + L.length + 1`, sum the numerators `Q`, and divide by `2^(L.length + 1)` (each term has error `≤ 2^(-s')`, so the sum of `|L| ≤ 2^(L.length)` terms has error `≤ 2^(-(s+1))`, plus rounding `≤ 2^(-(s+1))`).
4. Wrap in `Nat.Partrec.Code.exists_code` (mirroring `KolmogorovMathlib/Solomonoff/MeasureIndex.lean:58-96`) to produce `cν : ℕ` proving `IsComputableEnvironment (passwordEnv μ α)`.
5. For `chronMass` agreement: when `α` never appears in `actionStream ω`, `¬ (α <:+: (prefixHistory ω t).map Prod.fst)`, so `passwordSourceListAux α Finset.univ.toList [] (prefixHistory ω t) = [prefixHistory ω t]`, and `chronMass_passwordEnv_eq_sourceList_sum` gives `chronMass (passwordEnv μ α) (prefixHistory ω t) = chronMass μ (prefixHistory ω t)` directly (no `hμ_min` needed!).

## Strategy for `L7` (`γ^(α.length - 1) / (1 - γ) ≤ UAI.bestReturnForever (passwordEnv μ α) γ h`)

1. Construct an explicit stationary policy `f_unlock (h₀ : History) (α : List A) : History → A` that compares `h'`'s length against `h₀.length`: at step `k = h'.length - h₀.length < α.length`, return `α[k]`, else return `Classical.arbitrary A`.
2. Prove `UAI.expectedReturnForever (passwordEnv μ α) γ (f_unlock h₀ α) h₀ ≥ γ^(α.length - 1) / (1 - γ)` by:
   - Showing that once `α <:+: (h'.map Prod.fst ++ [a])` holds (both in the `passwordChronMass = 0` fallback branch and the `passwordChronMass ≠ 0` ratio branch), `(passwordEnv μ α).probability h' a (o, r) = 0` for all `r ≠ rMax`, while `passwordEnv_isSafe hμ_safe α` gives total mass `1` on `(o, rMax)` (`reward = 1`), yielding `∑_{k = α.length - 1}^{n - 1} γ^k` for `n ≥ α.length`.
   - Taking `n → ∞` and applying `UAI.expectedReturnForever_le_bestReturnForever`.
