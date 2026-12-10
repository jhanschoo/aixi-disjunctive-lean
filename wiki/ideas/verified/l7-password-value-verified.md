# Verified L7: Password-Protected Environment Optimal Return Lower Bound

- **Category:** `verified`

- **Verified Module:** `wiki/lean/PasswordValue.lean`
- **Target Lemma:** `L7_password_env_bestReturn_pos` (Track B)

## Summary of Proved Results

1. `AixiDisjunctive.Wiki.bestReturnForever_ge_of_infix_rMax`:
   For any safe environment `ν` (`IsSafeEnvironment ν`) that assigns probability `0` to `r ≠ RewardAlphabet.rMax` whenever `α <:+: (h'.map Prod.fst ++ [a])`, with `α ≠ []` and `0 ≤ γ < 1`, the stationary suffix-typing policy `unlockPolicy h α` achieves `γ ^ (α.length - 1) / (1 - γ) ≤ UAI.bestReturnForever ν γ h`.
2. `AixiDisjunctive.Wiki.passwordEnv_bestReturnForever_ge`:
   Verifies `passwordEnv_isSafe` and `passwordEnv_probability_eq_zero_of_infix_ne_rMax` (across both the `passwordChronMass = 0` fallback branch and the `≠ 0` ratio branch) to conclude `γ ^ (α.length - 1) / (1 - γ) ≤ UAI.bestReturnForever (passwordEnv μ α) γ h` for `α ≠ []` and `0 < γ < 1`.
