# Dead End: Using `UAI.WeightedMixture.combine` Directly as `ξ`

- **Category:** `dead-end`
- **Discovery:** Spec design audit of `vendor/uai-lean/UAI/UniversalPrior/Mixtures.lean`

## Obstruction

`UAI.WeightedMixture.combine` defines:

```lean
probability h a e := ∑' i, M.weight i * (M.env i).probability h a e
```

This keeps prior weights `M.weight i` **static** across all histories `h`, never performing Bayesian posterior updating `w(i | h) = w_i · ν_i(h) / ξ(h)`. Under static mixing, an environment `μ` cannot accumulate posterior weight over non-agreeing alternatives, so Leike's value convergence (`L4`) and `L3` fail.

## Resolution

Use `AixiDisjunctive.bayesianUniversalEnv M` (`AixiDisjunctive/Spec/BayesianAIXI.lean`), which defines `ξ(e | h, a) = ξ(h · ae) / ξ(h)` via `mixtureChronMass`, and plug that into `UAI.bestActionForever` / `UAI.bestReturnForever`.
