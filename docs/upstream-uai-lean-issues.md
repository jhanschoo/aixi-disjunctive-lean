# Upstream Issues & PR Plan for `Izzy-Elizzy/uai-lean`

- **Upstream Repository:** `https://github.com/Izzy-Elizzy/uai-lean`
- **Vendored Commit:** `b0a0174b991c9ec0e2284d6d8f365841e32ce0ae` (see [vendor/uai-lean/UPSTREAM.md](../vendor/uai-lean/UPSTREAM.md))
- **Upstream Toolchain:** `leanprover/lean4:v4.32.2` (tested here on `v4.35.0`)

This document catalogs mathematical bugs, missing optimality theorems, API traps, and toolchain compatibility issues discovered in `uai-lean` while formalizing Leuenberger (2026), structured so each item (or logical group) can be submitted directly as an upstream GitHub issue / pull request.

---

## 1. [Critical Mathematical Bug] `WeightedMixture.combine` and `UAI.aixi` Perform Static One-Step Mixing (No Bayesian Posterior Updating)

### Affected Upstream Locations
- `UAI/UniversalPrior/Mixtures.lean` (`WeightedMixture.combine`, lines 86–105)
- `UAI/UniversalPrior/SimpleWeights.lean` (`simpleUniversalEnvironment`, lines 72–80)
- `UAI/UniversalPrior/ComplexityWeights.lean` (`universalEnvironment`, lines 74–87)
- `UAI/Agent/FiniteHorizon.lean` (`aixiFinite`, lines 66–72)
- `UAI/Agent/InfiniteHorizon.lean` (`aixi`, lines 4, 68–76 — module header states: *"This is the object the prose definition of AIXI describes."*)

### Problem Description
`WeightedMixture.combine` defines the mixture environment's transition probabilities at history `h` as a **static** convex combination of one-step conditional probabilities with constant prior weights:

```lean
noncomputable def combine (M : WeightedMixture A E ι) : Environment A E where
  probability h a e := ∑' i, M.weight i * (M.env i).probability h a e
```

In Solomonoff induction and Hutter's AIXI (Hutter 2005, Eq. 2.11, Eq. 3.7, Def. 5.30), a mixture over environments mixes **chronological history probabilities** $\xi(h) = \sum_i w_i \, \nu_i(h)$, where $\nu_i(h) = \prod_{k < |h|} \nu_i(e_k \mid h_{<k}, a_k)$. Its one-step conditional probability is the ratio

$$\xi(e \mid h, a) \;=\; \frac{\xi(h \cdot ae)}{\xi(h)} \;=\; \sum_i w(i \mid h)\,\nu_i(e \mid h, a), \qquad w(i \mid h) \;:=\; \frac{w_i\,\nu_i(h)}{\xi(h)}.$$

Because `WeightedMixture.combine` never multiplies by $\nu_i(h)$ or divides by $\xi(h)$, the weights `M.weight i` never update on past observations: **the resulting `UAI.aixi` agent never learns from experience.**

### Minimal Counterexample
Let $A = \{0, 1\}$ and $E = \{0, 1\}$ with $\mathrm{reward}(e) = e$. Consider two deterministic bandit environments:
- $\nu_0$: action `0` yields percept `1` (reward $1$) deterministically; action `1` yields `0` (reward $0$).
- $\nu_1$: action `0` yields percept `0` (reward $0$) deterministically; action `1` yields `1` (reward $1$).

Set prior weights $w_0 = 0.6$, $w_1 = 0.4$, and suppose the true environment is $\nu_1$:
1. At $h = []$, action `0` has higher prior expected immediate reward ($0.6 > 0.4$), so the agent plays `0` and observes `0`, reaching $h_1 = [(0, 0)]$.
2. **True Bayesian AIXI:** $\nu_0(h_1) = 0$ and $\nu_1(h_1) = 1$, so the posterior becomes $w(0 \mid h_1) = 0$, $w(1 \mid h_1) = 1$. From step 2 onward, Bayesian AIXI plays action `1` and collects reward $1$ forever.
3. **`uai-lean`'s `aixi` / `aixiFinite`:** At $h_1 = [(0, 0)]$, `M.combine.probability h₁ 0 1 = 0.6 * 1 + 0.4 * 0 = 0.6` and `M.combine.probability h₁ 1 1 = 0.6 * 0 + 0.4 * 1 = 0.4`. Even though $\nu_0$ was conclusively falsified at step 1, `UAI.aixi` plays action `0` forever and collects reward **$0$ forever**.

This also explains the block noted in `UAI/Agent/InfiniteHorizon.lean:124–127` (*"Turning [one-step domination] into a bound on returns ... does not follow"*): value linearity $V^\pi_\xi(h) = \sum_i w(i \mid h)\,V^\pi_{\nu_i}(h)$ (Hutter 2005, Thm. 5.31) and Blackwell–Dubins / Solomonoff posterior merging both fail for `WeightedMixture.combine`, whereas both hold for the chronological Bayesian mixture.

### Proposed PR Fix
Upstream our verified `sorry`-free definitions and lemmas from [AixiDisjunctive/Spec/Basic.lean](../AixiDisjunctive/Spec/Basic.lean) (`chronMassAux`, `chronMass`, `chronMass_extend`, `chronMass_le_one`) and [AixiDisjunctive/Spec/BayesianAIXI.lean](../AixiDisjunctive/Spec/BayesianAIXI.lean) (`mixtureChronMass`, `posteriorWeight`, `bayesianUniversalEnv`, `tsum_posteriorWeight_eq_one`) into `UAI/UniversalPrior/Mixtures.lean`, and point `universalEnvironment`, `simpleUniversalEnvironment`, `aixiFinite`, and `aixi` at `bayesianUniversalEnv` (retaining `combine` under an accurate name such as `staticStepCombine` if still desired for one-step illustrations).

---

## 2. [Missing Core Theorem] `bestPolicyForever` (and `UAI.aixi`) Is Never Proved Optimal in `expectedReturnForever`

### Affected Upstream Locations
- `UAI/Optimality/InfiniteHorizon.lean` (`bestPolicyForever`, `ForeverAttainment`, lines 381–414)
- `UAI/Agent/InfiniteHorizon.lean` (`returnOfActionForever_aixi`, `expectedReturnForever_le_aixi`, lines 84–110)

### Problem Description
In `UAI/Optimality/FiniteHorizon.lean:205–238`, upstream proves both halves of Bellman optimality for `bestPolicy`:
1. **Soundness:** `expectedReturn ν γ π n h ≤ bestReturn ν γ n h`
2. **Attainment:** `expectedReturn ν γ (bestPolicy ν γ) n h = bestReturn ν γ n h`

In `UAI/Optimality/InfiniteHorizon.lean`, upstream calls `bestPolicyForever` *"The unbounded-horizon optimal policy"*, proves soundness (`expectedReturnForever_le_bestReturnForever`), and has a section `ForeverAttainment` — **but `ForeverAttainment` only proves one-step action attainment**:

```lean
theorem returnOfActionForever_bestActionForever ... :
    returnOfActionForever ν γ h (bestActionForever ν γ h)
      = bestReturnForever ν γ h
```

This states that taking `bestActionForever` for **one step** and then receiving the abstract supremum `bestReturnForever` equals `bestReturnForever`. Upstream **never proves multi-step rollout attainment**:

```lean
theorem expectedReturnForever_bestActionForever
    (hb : RewardsInUnitInterval E) (hγ : 0 ≤ γ) (hγ1 : γ < 1) (h : History A E) :
    expectedReturnForever ν γ (bestActionForever ν γ) h = bestReturnForever ν γ h
```

Without this theorem, `uai-lean` does not actually establish that `bestPolicyForever` (or `aixi`) achieves `bestReturnForever` when executed over an infinite horizon.

### Proposed PR Fix
Prove `expectedReturnForever_bestActionForever` (and more generally `L2_greedy_attains_bestReturnForever` for any policy `f` satisfying `IsOptimalActionPolicy ν γ f`; see [AixiDisjunctive/Decomposition.lean](../AixiDisjunctive/Decomposition.lean)) by bounding the finite-horizon gap
`bestReturnForever ν γ h - expectedReturn ν γ (Policy.ofStationary f) n h ≤ γ ^ n / (1 - γ)` by induction on `n` using `RewardsInUnitInterval E` and `0 ≤ γ < 1`, then passing to `n → ∞` via `tendsto_expectedReturnForever`.

---

## 3. [API Bug / Dead Instance] `instHasRewardProd` (`HasReward (O × ℝ)`) Cannot Be Instantiated with `UAI.Environment`

### Affected Upstream Location
- `UAI/Setup/Rewards.lean` (`instHasRewardProd`, lines 51–61)

### Problem Description
`UAI/Setup/Rewards.lean` defines:

```lean
/-- The textbook percept type: a pair of (what you saw, how good it was).
Provided so a reader expecting the usual `e = (o, r)` presentation can have it. -/
instance instHasRewardProd {O : Type*} : HasReward (O × ℝ) where
  reward := Prod.snd
```

However, `UAI.Environment A E` (`UAI/Setup/Environments.lean:71`) and every downstream file in `Returns/`, `Optimality/`, `UniversalPrior/`, and `Agent/` require **`[Fintype E]`**. Because `ℝ` is infinite (not a `Fintype`), `O × ℝ` never has a `Fintype` instance (outside the vacuous `IsEmpty O` case), making `instHasRewardProd` completely unusable anywhere in `uai-lean`.

### Proposed PR Fix
Replace (or supplement) `HasReward (O × ℝ)` with a finite-alphabet product instance `HasReward (O × R)` parameterized by `[HasReward R]` (or a valuation class `RewardAlphabet R`), so finite observation-reward product spaces `[Fintype O] [Fintype R]` work seamlessly with `Environment A (O × R)` (cf. `instHasRewardProdOfRewardAlphabet` in [AixiDisjunctive/Spec/Basic.lean](../AixiDisjunctive/Spec/Basic.lean)).

---

## 4. [Definitional / Extensionality Gap] `Environment` Distinguishes Unreachable Zero-Probability Branches

### Affected Upstream Locations
- `UAI/Setup/Environments.lean` (`Environment`, lines 71–80)
- `UAI/UniversalPrior/ComplexityWeights.lean` (`complexityMixture`, lines 63–70)

### Problem Description
`UAI.Environment A E` models an environment as a total conditional probability function `History A E → A → E → ℝ≥0∞` rather than a chronological prefix semimeasure `m : History A E → ℝ≥0∞` ($m([]) \le 1$, $\sum_e m(h \cdot ae) \le m(h)$). This causes two subtleties when formalizing AIXI theorems:

1. **Lack of chronological extensionality lemmas:** Two `Environment` values with identical chronological prefix mass (`chronMass ν₁ = chronMass ν₂`) that differ after a zero-probability percept are unequal (`ν₁ ≠ ν₂`), even though their `expectedReturn`, `bestReturn`, and `bestReturnForever` coincide at every reachable history (`chronMass ν₁ h ≠ 0`).
2. **Computability & complexity-prior distortion:** In algorithmic information theory (Hutter 2005 §2.4; Leike 2016), computable environments $\mathcal{M}_{\text{comp}}$ are defined via computability of chronological prefix probabilities $\nu(e_{1:t} \| a_{1:t})$. Requiring computable conditionals everywhere strictly excludes valid computable chronological measures (provable via recursively inseparable c.e. sets), while indexing a mixture over unquotiented `Environment` values double-counts environments that differ only on unreachable branches.

### Proposed PR Fix
1. Add chronological extensionality theorems (`probability_eq_of_chronMass_eq`, `expectedReturn_eq_of_chronMass_eq`, `bestReturn_eq_of_chronMass_eq`, `bestReturnForever_eq_of_chronMass_eq` from [AixiDisjunctive/Spec/BayesianAIXI.lean](../AixiDisjunctive/Spec/BayesianAIXI.lean)).
2. Optionally add a chronological-equivalence `Setoid` on `Environment A E` (`chronMass ν₁ = chronMass ν₂`) and/or a `ChronSemimeasure A E` bridge.

---

## 5. [API Generalization] Opaque `Classical.choose` Tie-Breaking vs. First-Class `IsOptimalActionPolicy`

### Affected Upstream Locations
- `UAI/Optimality/FiniteHorizon.lean` (`bestAction`, lines 160–163)
- `UAI/Optimality/InfiniteHorizon.lean` (`bestActionForever`, lines 371–374)
- `UAI/Agent/InfiniteHorizon.lean` (`aixi`, lines 68–76)

### Problem Description
`bestAction` and `bestActionForever` select one arbitrary maximizer via `(Finset.exists_max_image ...).choose`. While sufficient to witness existence of an optimal policy, behavioral theorems about AIXI (e.g., Leike & Hutter 2015; Martin et al. 2016; Leuenberger 2026) need to quantify over **all** $\xi$-optimal policies (every tie-breaking rule, such as lexicographic tie-breaking), which cannot be recovered from a theorem proved only for `bestActionForever`.

### Proposed PR Fix
Expose a first-class predicate `IsOptimalActionPolicy ν γ f` (`∀ h, returnOfActionForever ν γ h (f h) = bestReturnForever ν γ h`), prove `bestActionForever` satisfies it, and prove equivalence with `∀ h, expectedReturnForever ν γ f h = bestReturnForever ν γ h` (see `isOptimalActionPolicy_of_expectedReturnForever_eq` in [AixiDisjunctive/Spec/BayesianAIXI.lean](../AixiDisjunctive/Spec/BayesianAIXI.lean)).

---

## 6. [Documentation / Terminology] "Stationary Policy" vs. Horizon-Independent Policy

### Affected Upstream Locations
- `UAI/Setup/Policies.lean` (`Policy.ofStationary`, lines 71–84)
- `UAI/Returns/InfiniteHorizon.lean` (lines 22–38)
- `UAI/Agent/InfiniteHorizon.lean` (lines 25–39, 77–83)

### Problem Description
`uai-lean` refers to `f : History A E → A` (embedded as `Policy.ofStationary f : ℕ → History A E → A` by ignoring the remaining-horizon countdown `n : ℕ`) as a **"stationary policy"**, and states in `UAI/Agent/InfiniteHorizon.lean:27–33`:
> *"`aixi` returns the same action whenever the same history recurs... It recovers the standard fact that discounted infinite-horizon problems admit stationary optimal policies."*

In standard MDP / RL literature (e.g., Puterman 1994), a *stationary* policy is Markovian and time-homogeneous ($\pi : S \to A$), whereas a function of the full history $h \in (A \times E)^*$ is a general **history-dependent** deterministic policy (and a finite history $h$ never recurs along a trajectory because `h.length` equals elapsed time $t$). What `Policy.ofStationary` actually captures is **horizon-independence** (independence from a finite remaining-budget counter).

### Proposed PR Fix
Clarify the docstrings in `Policies.lean` and `Agent/InfiniteHorizon.lean` (and optionally alias `Policy.ofHorizonIndependent`) so readers from MDP theory do not conflate history-dependent AIXI policies with Markov stationary policies.

---

## 7. [Toolchain Compatibility] Lean `v4.35.0` Elaboration Failure in `weight_mul_le_combine`

### Affected Upstream Location
- `UAI/UniversalPrior/Mixtures.lean` (`weight_mul_le_combine`, lines 121–125)

### Problem Description
On Lean / Mathlib `v4.35.0` (upgraded from upstream's `v4.32.2`), `ENNReal.le_tsum i` fails typeclass/motive inference unless the summand function `f` is passed explicitly.

### Patch (Already Applied in `vendor/uai-lean/`)
```diff
 theorem weight_mul_le_combine (M : WeightedMixture A E ι) (i : ι)
     (h : History A E) (a : A) (e : E) :
     M.weight i * (M.env i).probability h a e ≤ (M.combine).probability h a e :=
-  ENNReal.le_tsum i
+  ENNReal.le_tsum (f := fun j => M.weight j * (M.env j).probability h a e) i
```

---

## 8. [Critical Mathematical Bug for Negative Rewards] `expectedReturnForever` and `bestReturnForever` Use `⨆ n : ℕ` Instead of `lim_{n → ∞}`, Clamping Negative Returns to `0`

### Affected Upstream Locations
- `UAI/Returns/InfiniteHorizon.lean` (`expectedReturnForever`, lines 131–133)
- `UAI/Optimality/InfiniteHorizon.lean` (`bestReturnForever`, lines 210–212; `returnOfActionForever`, lines 249–252)

### Problem Description
Upstream defines `expectedReturnForever` and `bestReturnForever` as the supremum `⨆ n : ℕ` over all finite horizons `n`—including `n = 0`, where `expectedReturn ν γ π 0 h = 0` and `bestReturn ν γ 0 h = 0`—relying on `RewardsInUnitInterval E` (`0 ≤ reward e ≤ 1`) to make finite-horizon returns monotone non-decreasing in `n`.

If a user instantiates `HasReward E` with **any reward range dipping below `0`** (for instance `[-1, 0]`, the standard negative-reward convention in Martin, Everitt & Hutter 2016 and Leuenberger 2026), `expectedReturnForever` and `bestReturnForever` silently **clamp every non-positive trajectory to the `n = 0` empty-horizon value `0`**! As formally proved in [SpecAudit/AffineRewardsPositive.lean](../SpecAudit/AffineRewardsPositive.lean) (`uai_ciSup_neg_shift_clamps_and_breaks_bellman` and `uai_ciSup_neg_shift_blind_to_two_step_password`):
1. On an environment always emitting reward `-1`, `bestReturn` converges to `-(1 - γ)⁻¹ < 0`, yet `bestReturnForever = 0`;
2. `returnOfActionForever` evaluates to `-1` for every action, **breaking the Bellman fixed-point equation** (`bestReturnForever = 0 ≠ -1 = max_a returnOfActionForever`);
3. No policy satisfies `returnOfActionForever ν γ h (f h) = bestReturnForever ν γ h`; and
4. On a 2-step password environment with rewards in `[-1, 0]`, `returnOfActionForever` evaluates to `-1` for *every* initial action for all `0 < γ < 1`, blinding one-step lookahead to multi-step planning.

### Proposed PR Fix
Define infinite-horizon values for general bounded rewards `[r_min, r_max]` via the horizon limit `Filter.limUnder Filter.atTop` (which converges via Cauchy contraction for any bounded `[Fintype E]` reward function and `0 ≤ γ < 1`), and retain `expectedReturnForever_eq_ciSup` / `bestReturnForever_eq_ciSup` as characterization lemmas under `0 ≤ reward`. See `bestReturnLimAffine` and `bestReturnLimAffine_bellman` in [SpecAudit/AffineRewardsPositive.lean](../SpecAudit/AffineRewardsPositive.lean).

---

## Suggested Upstream PR Sequence

> **Ready-to-Submit Patch Package Available:** All eight fixes below have been implemented, compiled (`lake build --wfail`, `0` `sorry`s, `0` warnings), and regression-tested against exact upstream commit `b0a0174b991c9ec0e2284d6d8f365841e32ce0ae` in [`UpstreamUAI/`](../UpstreamUAI/README.md) (`UpstreamUAI/patches/0001-*.patch`–`0003-*.patch` + [`UpstreamUAI/RegressionTests.lean`](../UpstreamUAI/RegressionTests.lean)).

1. **PR 1 (Bugfix + Compatibility):** Lean `v4.35.0` `ENNReal.le_tsum` fix (#7) + usable finite-alphabet `HasReward (O × R)` instance (#3) — [`0001-fix-setup-mixtures-support-Lean-v4.35.0-and-finite-p.patch`](../UpstreamUAI/patches/0001-fix-setup-mixtures-support-Lean-v4.35.0-and-finite-p.patch).
2. **PR 2 (Core Mathematical Fix):** Chronological mass `chronMass`, Bayesian posterior weights `posteriorWeight`, and `bayesianCombine` fixing non-Bayesian mixing in `WeightedMixture.combine` and `UAI.aixi` (#1), plus chronological extensionality lemmas (#4) — [`0002-fix-prior-agent-replace-static-step-mixing-with-chro.patch`](../UpstreamUAI/patches/0002-fix-prior-agent-replace-static-step-mixing-with-chro.patch).
3. **PR 3 (Infinite-Horizon Optimality & Signed Rewards):** `IsOptimalActionPolicy` (#5), proof of `expectedReturnForever_bestActionForever` & `expectedReturnForever_aixi` (#2), `limUnder atTop` infinite-horizon definition supporting negative rewards (#8), and docstring clarification on horizon-independent vs. Markov stationary policies (#6) — [`0003-feat-returns-optimality-agent-prove-infinite-horizon.patch`](../UpstreamUAI/patches/0003-feat-returns-optimality-agent-prove-infinite-horizon.patch).
