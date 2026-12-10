# Verified L2: Greedy Optimal Policy Attains Infinite-Horizon Value

- **Category:** `verified`

- **Verified Module:** `wiki/lean/GreedyAttainment.lean`
- **Target Lemma:** `L2_greedy_attains_bestReturnForever` (Track A)

## Summary of Proved Results

1. `AixiDisjunctive.Wiki.bestReturnForever_le_expectedReturn_add_error`:
   For any `ν : UAI.Environment A E` (including deficient semimeasures without `IsSafeEnvironment`, such as `bayesianUniversalEnv M`), `0 ≤ γ < 1`, `RewardsInUnitInterval E`, and stationary `f` satisfying `IsOptimalActionPolicy ν γ f`,
   `UAI.bestReturnForever ν γ h ≤ UAI.expectedReturn ν γ (UAI.Policy.ofStationary f) n h + γ ^ n * UAI.maxPossibleReturn γ`.
2. `AixiDisjunctive.Wiki.expectedReturnForever_eq_bestReturnForever_of_isOptimalActionPolicy`:
   `UAI.expectedReturnForever ν γ f h = UAI.bestReturnForever ν γ h` (matching `L2_greedy_attains_bestReturnForever` in `AixiDisjunctive/Decomposition.lean` identically).
