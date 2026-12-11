# Upstream `uai-lean` PR Contribution Package (Issues #1–#8)

- **Target Upstream Repository:** `https://github.com/Izzy-Elizzy/uai-lean`
- **Base Commit:** `b0a0174b991c9ec0e2284d6d8f365841e32ce0ae`
- **Tested Toolchain:** `leanprover/lean4:v4.35.0` (`lake build --wfail` — `0` `sorry`s, `0` warnings, standard Lean axioms only)
- **Diagnostic Reference:** [docs/upstream-uai-lean-issues.md](../docs/upstream-uai-lean-issues.md) and [docs/AFFINE_REWARDS_DISCOVERY.md](../docs/AFFINE_REWARDS_DISCOVERY.md)

This directory contains a self-contained, verified **3-commit patch series** (`patches/0001-*.patch` through `patches/0003-*.patch`) and a comprehensive end-to-end **regression suite** ([RegressionTests.lean](RegressionTests.lean)) resolving all eight mathematical bugs, missing optimality theorems, API traps, and Lean `v4.35.0` compatibility issues discovered in `Izzy-Elizzy/uai-lean` while formalizing Leuenberger (2026).

> [!NOTE]
> `vendor/uai-lean/` in this repository is intentionally frozen (enforced by `scripts/guard_frozen_spec.py` and `aixi-verifier-mcp`) to preserve benchmark specification integrity for `AixiDisjunctive/Challenge.lean`. These patches target the standalone upstream `Izzy-Elizzy/uai-lean` repository directly.

---

## Directory Contents

| File | Description |
| :--- | :--- |
| [patches/0001-fix-setup-mixtures-support-Lean-v4.35.0-and-finite-p.patch](patches/0001-fix-setup-mixtures-support-Lean-v4.35.0-and-finite-p.patch) | **PR 1:** Lean `v4.35.0` compatibility, clean `--wfail` build, and usable finite-alphabet `HasReward (O × R)` product rewards (**Issues #3, #7**). |
| [patches/0002-fix-prior-agent-replace-static-step-mixing-with-chro.patch](patches/0002-fix-prior-agent-replace-static-step-mixing-with-chro.patch) | **PR 2:** Chronological history mass `chronMass`, Bayesian posterior weights `posteriorWeight`, `bayesianCombine` for `universalEnvironment` / `aixi` / `aixiFinite`, stepwise Bayes' rule, finite-horizon Bayesian return domination, and chronological extensionality (**Issues #1, #4**). |
| [patches/0003-feat-returns-optimality-agent-prove-infinite-horizon.patch](patches/0003-feat-returns-optimality-agent-prove-infinite-horizon.patch) | **PR 3:** `Filter.limUnder Filter.atTop` infinite-horizon returns supporting arbitrary signed rewards on `[Fintype E]`, `IsOptimalActionPolicy`, full multi-step rollout attainment `expectedReturnForever_bestActionForever` / `expectedReturnForever_aixi`, infinite-horizon Bayesian dominance `aixi_bestReturnForever_dominates`, and horizon-independence clarifications (**Issues #2, #5, #6, #8**). |
| [RegressionTests.lean](RegressionTests.lean) | Standalone 808-line regression test suite verifying all 8 fixes end-to-end (`#print axioms` checked; `0` `sorry`s, `0` warnings under `--wfail`). |

---

## Issue-to-Patch Crosswalk

| Issue | Summary | Patch | Key Upstream Declarations Added / Updated | Regression Theorem in `RegressionTests.lean` |
| :---: | :--- | :---: | :--- | :--- |
| **#1** | `WeightedMixture.combine` & `UAI.aixi` performed static 1-step mixing with no Bayesian posterior updating | `0002` | `WeightedMixture.staticStepCombine`, `WeightedMixture.mixtureChronMass`, `WeightedMixture.posteriorWeight`, `WeightedMixture.bayesianCombine` (`combine`), `posteriorWeight_extend_mul`, `aixiFinite_return_dominates` | `twoBandit_falsification_bayesianCombine_learns_vs_staticStepCombine` |
| **#2** | `bestPolicyForever` and `UAI.aixi` lacked multi-step infinite-horizon rollout attainment | `0003` | `expectedReturnForever_eq_bestReturnForever_of_isOptimal`, `expectedReturnForever_bestActionForever`, `expectedReturnForever_aixi`, `aixi_bestReturnForever_dominates` | `aixi_rollout_and_dominance_check` |
| **#3** | `instHasRewardProd` (`HasReward (O × ℝ)`) unusable with `Environment A E` (`[Fintype E]`) | `0001` | `instHasRewardProdOfHasReward`, `reward_prod_of_hasReward`, `rewardsInUnitInterval_prod` | `unit_bool_prod_reward_check` |
| **#4** | `Environment` lacked chronological prefix mass & unreachable-branch extensionality | `0002`, `0003` | `Environment.chronMass`, `Environment.probability_eq_of_chronMass_eq`, `Environment.chronSetoid`, `expectedReturn_eq_of_chronMass_eq`, `bestReturn_eq_of_chronMass_eq`, `bestReturnForever_eq_of_chronMass_eq` | `chronExtensionality_unreachable_branch_test` |
| **#5** | Opaque `Classical.choose` tie-breaking in `bestActionForever` prevented quantifying over all optimal policies | `0003` | `IsOptimalActionPolicy`, `isOptimalActionPolicy_bestActionForever`, `isOptimalActionPolicy_iff_expectedReturnForever_eq` | `two_distinct_optimal_policies_attain_bestReturnForever` |
| **#6** | "Stationary policy" terminology conflated horizon-independence with Markovian `S → A` policies | `0003` | `Policy.ofHorizonIndependent`, `Policy.ofHorizonIndependent_apply`, updated docstrings in `Setup/Policies.lean`, `Returns/InfiniteHorizon.lean`, `Agent/InfiniteHorizon.lean` | `two_distinct_optimal_policies_attain_bestReturnForever` |
| **#7** | Lean `v4.35.0` `ENNReal.le_tsum` elaboration failure & deprecated Mathlib imports / linter warnings | `0001` | Explicit `(f := ...)` in `weight_mul_le_combine`, `Mathlib.Basic.ENNReal.*` imports, `omit` annotations | Clean `lake build --wfail` across all modules |
| **#8** | `⨆ n : ℕ` in `expectedReturnForever` / `bestReturnForever` clamped negative rewards (e.g. `[-1, 0]`) to `n = 0` (`0`), breaking Bellman fixed-point & multi-step lookahead | `0003` | `Filter.limUnder Filter.atTop` definitions, `tendsto_expectedReturnForever_of_lt_one`, `bestReturnForever_bellman_of_lt_one`, `expectedReturnForever_bestActionForever_of_lt_one`, `expectedReturnForever_eq_ciSup`, `bestReturnForever_eq_ciSup` | `negative_reward_constNegOne_bellman_and_attainment`, `negative_reward_twoStepPassword_prefers_true` |

---

## Reproducing & Applying Upstream

To apply and verify the patch series on a clean clone of `Izzy-Elizzy/uai-lean` (tested with Lean `v4.35.0`; update `lean-toolchain` and `lake-manifest.json` to `v4.35.0` if starting from upstream's `v4.32.2` manifest):

```bash
git clone https://github.com/Izzy-Elizzy/uai-lean.git
cd uai-lean
git checkout -b fix/bayesian-aixi-and-optimality b0a0174b991c9ec0e2284d6d8f365841e32ce0ae

# Apply the 3 sequential commits cleanly (strict whitespace check)
git am --whitespace=error /path/to/aixi-disjunctive-lean/UpstreamUAI/patches/*.patch

# (Optional) If upgrading lean-toolchain from v4.32.2 to v4.35.0, point lake at v4.35.0
# Mathlib + KolmogorovMathlib (e.g. AlexeyMilovanov/kolmogorov-complexity-lean @ e1595c26)
lake build --wfail

# (Optional) Run the standalone 7-theorem regression suite covering Issues #1–#8
lake env lean /path/to/aixi-disjunctive-lean/UpstreamUAI/RegressionTests.lean
```

Each intermediate commit (`PR 1`, `PR 1 + PR 2`, and `PR 1 + PR 2 + PR 3`) builds cleanly on its own under `lake build --wfail` with zero warnings and zero `sorry`s, so the three patches can either be submitted as **three stacked PRs** or squashed/submitted as **one multi-commit PR**.

---

## Ready-to-Submit GitHub PR Descriptions

### PR 1: `fix(setup,mixtures): support Lean v4.35.0 and finite product rewards`

**Summary**
- **Lean `v4.35.0` compatibility & zero-warning `--wfail` build (Issue #7):** Passes `(f := ...)` explicitly to `ENNReal.le_tsum` in `WeightedMixture.weight_mul_le_combine`, updates deprecated `Mathlib.Data.ENNReal.*` imports to `Mathlib.Basic.ENNReal.*`, and adds `omit` annotations for unused section typeclasses.
- **Usable finite-alphabet product rewards (Issue #3):** `Environment A E` requires `[Fintype E]`, so `instHasRewardProd : HasReward (O × ℝ)` cannot be instantiated with `Environment` for nonempty `O`. Adds `instHasRewardProdOfHasReward : [HasReward R] → HasReward (O × R)` (without instance overlap), `reward_prod_of_hasReward`, and `rewardsInUnitInterval_prod` so finite `(observation, reward)` product percept spaces `[Fintype O] [Fintype R]` work directly with `Environment A (O × R)`.

---

### PR 2: `fix(prior,agent): replace static step mixing with chronological Bayesian updating`

**Summary**
- **Fixes non-Bayesian static step mixing in `WeightedMixture.combine`, `universalEnvironment`, `aixiFinite`, and `aixi` (Issue #1):** Previously, `WeightedMixture.combine` mixed one-step transition probabilities with static prior weights `∑' i, M.weight i * (M.env i).probability h a e`, so weights never updated on past observations (an agent whose top-prior deterministic bandit hypothesis was falsified at step 1 continued playing the falsified arm forever).
  - Adds chronological prefix semimeasure mass `Environment.chronMass` (`∏_{k < |h|} ν(e_k | h_{<k}, a_k)`) to `UAI/Setup/Environments.lean`.
  - Preserves the static one-step combinator as `WeightedMixture.staticStepCombine` for pedagogical comparison.
  - Defines `WeightedMixture.mixtureChronMass` (`ξ(h) = ∑' i, w_i * ν_i(h)`), Bayesian posterior weights `WeightedMixture.posteriorWeight` (`w(i | h) = w_i * ν_i(h) / ξ(h)`), and `WeightedMixture.bayesianCombine` (aliased as `WeightedMixture.combine`, with `0`-fallback on `ξ(h) = 0`), proving `bayesianCombine_chronMass_eq` (`(M.bayesianCombine).chronMass h = M.mixtureChronMass h`), stepwise Bayes' rule (`posteriorWeight_extend_mul`), one-step posterior domination, chronological prefix domination, and **finite-horizon Bayesian return domination** (`posteriorWeight_mul_expectedReturn_le` / `aixiFinite_return_dominates` — resolving the return-domination block noted in `Agent/InfiniteHorizon.lean`).
- **Chronological extensionality (Issue #4):** Proves `Environment.probability_eq_of_chronMass_eq`, `Environment.chronSetoid`, `expectedReturn_eq_of_chronMass_eq`, and `bestReturn_eq_of_chronMass_eq` so environments differing only on unreachable zero-mass branches have provably identical returns at every reachable history.

---

### PR 3: `feat(returns,optimality,agent): prove infinite-horizon attainment and support signed rewards`

**Summary**
- **Signed-reward support via `Filter.limUnder Filter.atTop` (Issue #8):** Previously, `expectedReturnForever` and `bestReturnForever` were defined via `⨆ n : ℕ`, which silently clamped any negative reward range (such as `[-1, 0]`) to the `n = 0` empty-horizon value `0` and broke `bestReturnForever_bellman`. Redefines both via `Filter.limUnder Filter.atTop`, proving unconditional geometric-contraction Cauchy convergence on `[Fintype E] [HasReward E]` for `0 ≤ γ < 1` (bounded by `∑ e : E, |reward e|`) and retaining `expectedReturnForever_eq_ciSup` / `bestReturnForever_eq_ciSup` and all existing `[0, 1]` theorem signatures for full backward compatibility.
- **First-class `IsOptimalActionPolicy` & full infinite-horizon rollout attainment (Issues #2, #5):**
  - Introduces `IsOptimalActionPolicy ν γ f` (`∀ h, returnOfActionForever ν γ h (f h) = bestReturnForever ν γ h`) so downstream theorems can quantify over all optimal tie-breaking rules rather than only `Classical.choose` (`bestActionForever`).
  - Proves multi-step infinite-horizon rollout attainment `expectedReturnForever_eq_bestReturnForever_of_isOptimal`, `expectedReturnForever_bestActionForever_of_lt_one`, `expectedReturnForever_bestActionForever`, `expectedReturnForever_aixi_of_lt_one`, `expectedReturnForever_aixi`, and `isOptimalActionPolicy_iff_expectedReturnForever_eq`.
  - Proves infinite-horizon Bayesian value domination `posteriorWeight_mul_expectedReturnForever_le`, `posteriorWeight_mul_bestReturnForever_le`, and `aixi_bestReturnForever_dominates`.
- **Terminology clarification (Issue #6):** Adds `Policy.ofHorizonIndependent` and clarifies docstrings distinguishing history-dependent horizon-independent policies (`History A E → A`) from Markov stationary policies (`S → A`).
