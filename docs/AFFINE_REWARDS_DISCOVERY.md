# Affinely Transformed Reward Ranges in AIXI (`r'(e) = a · r(e) + b`)

**Verified Lean 4 Discovery Modules (`0` `sorry`s, `0` warnings, standard Lean axioms only):**
- `SpecAudit/AffineRewardsPositive.lean` (`1,681` lines, `24` `#print axioms` declarations verified)
- `SpecAudit/AffineRewardsReversal.lean` (`1,663` lines, `19` `#print axioms` declarations verified)

---

## 1. Complete 2D Phase Diagram Over `(a, b) ∈ ℝ²`

Starting from any finite percept alphabet $E$ with base rewards $r(e) \in [0, 1]$ (`RewardAlphabet R` with $r_{\min} = 0, r_{\max} = 1$), consider an arbitrary affine reward transformation

$$
r'(e) \;=\; a \cdot r(e) + b \qquad (a, b \in \mathbb{R}),
$$

which maps $[0, 1]$ onto $[b, a + b]$ when $a > 0$, onto $\{b\}$ when $a = 0$, and onto $[a + b, b]$ (reversing minimal and maximal rewards) when $a < 0$.

Machine-checking all regimes in Lean 4 reveals **four sharp phenomena**—including a critical representation bug in `vendor/uai-lean` when $b < 0$ and a formal resolution of **Leuenberger (2026) Open Problem 3** when $a < 0$:

| Scale `a` | Shift `b` | Deficient Semimeasures ($\sum_e \nu < 1$) | Safe Mixture `AIξ_comp` under `UAI` `ciSup` (`⨆ n : ℕ`) | Safe Mixture `AIξ_comp` under True Limit (`lim_{n → ∞}`) | Verified Headline Theorem(s) |
| :---: | :---: | :--- | :--- | :--- | :--- |
| **`a > 0`** | **`b = 0`** *(e.g. `[0, a]`)* | Positive scaling invariant; survival favored | **Invariant & Disjunctive a.s.** (`⨆ n` = `lim`) | **Invariant & Disjunctive a.s.** | `uai_ciSup_nonneg_shift_disjunctive_ae`, `aixi_minimal_reward_disjunctive_ae_of_positive_affine` |
| **`a > 0`** | **`b > 0`** *(e.g. `[1, 2]`)* | **Not shift-invariant** (biases toward survival mass) | **Invariant & Disjunctive a.s.** (`⨆ n` = `lim`, shifted by `b / (1 - γ)`) | **Invariant & Disjunctive a.s.** (requires shifted `L3` subtracting `b / (1 - γ)`) | `uai_ciSup_nonneg_shift_optimalPolicy_iff`, `shifted_L3_optimal_return_lower_bound` |
| **`a > 0`** | **`b < 0`** *(e.g. `[-1, 0]`)* | **Not shift-invariant — induces suicide** (halting `0` beats negative survival!) | **BROKEN by `n = 0` clamping:** `⨆ n` clamps to `0`, breaks Bellman, makes `IsOptimalActionPolicy` empty, and blinds 1-step lookahead to 2-step passwords! | **Invariant & Disjunctive a.s.!** True limit restores Bellman, password lookahead, shifted `L3`, and a.s. disjunctiveness | `semimeasure_negative_shift_induces_suicide`, `uai_ciSup_neg_shift_clamps_and_breaks_bellman`, `uai_ciSup_neg_shift_blind_to_two_step_password`, `aixi_minimal_reward_disjunctive_ae_of_positive_affine`, `lim_neg_shift_distinguishes_two_step_password`, `unshifted_L3_fails_for_neg_shift` |
| **`a = 0`** | **`b ∈ ℝ`** *(constant `b`)* | Action-dependent if `b ≠ 0` and survival varies | Every policy optimal (`b ≥ 0`); constant policy **not disjunctive a.s.** | Every policy limit-optimal (`∀ b ∈ ℝ`); constant policy **not disjunctive a.s.** | `zero_scale_allows_optimal_non_disjunctive_ae`, `zero_scale_arbitrary_b_limit_optimal_non_disjunctive_ae` |
| **`a < 0`** | **`b ∈ ℝ`** *(flips min ↔ max)* | Reverses reward ordering | **Disjunctiveness FAILS:** base $r = 0$ becomes eternal *maximal* reward; under an optimal `U_bias` at $\gamma = 1/4$, *every* optimal policy emits `false^ω` (**not disjunctive a.s.**) | **Disjunctiveness FAILS** for *all* $a < 0, b \in \mathbb{R}$ (since $a r + b = |a|(1 - r) + (a + b)$ composes reflection with positive affine invariance) | `negative_scale_eternal_maximal_reward_not_disjunctive_ae` *(solves Leuenberger 2026 Open Problem 3)* |

---

## 2. Discovery 1: Why Safe Environments Are Necessary for Additive Shift Invariance (`b ≠ 0`)

For *any* environment $\nu$ (whether a proper probability measure or a deficient semimeasure with $\sum_e \nu(e \mid h, \text{act}) < 1$), finite-horizon expected returns decompose exactly (`SpecAudit/AffineRewardsPositive.lean:170–209`, `expectedReturn_affine_eq`):

$$
V_n^{(a r + b)}(\nu, \gamma, \pi, h) \;=\; a \cdot V_n^{(r)}(\nu, \gamma, \pi, h) \;+\; b \cdot M_n(\nu, \gamma, \pi, h),
$$

where $M_n(\nu, \gamma, \pi, h)$ (`survivalMass`, lines `148–155`) is the discounted survival probability mass over $n$ steps.

- **Deficient Semimeasures Break Shift Invariance (Suicidal AIXI):** When $\nu$ can lose probability mass ("death/halting"), $M_n(\nu, \gamma, \pi, h)$ depends on the policy $\pi$. In `semimeasure_negative_shift_induces_suicide` (`AffineRewardsPositive.lean:421–457`), the 2-action semimeasure `ν_mortality` gives expected step reward $1/2$ with survival probability $1$ on `false` ("survive") and halts with probability mass $0$ on `true` ("suicide"):
  - Under base $[0, 1]$ rewards ($a = 1, b = 0$), surviving achieves $\frac{1}{2}\sum_{i < n} \gamma^i > 0$ and strictly dominates halting ($0$).
  - Under the positive-scale negative shift $r' = r - 1 \in [-1, 0]$ ($a = 1 > 0, b = -1 < 0$), surviving achieves $-\frac{1}{2}\sum_{i < n} \gamma^i < 0$, so **halting (`0`) strictly dominates surviving** at every horizon $n \ge 1$! This formally captures the *suicidal AIXI* phenomenon of Martin, Everitt & Hutter (2016) that motivated Leuenberger's restriction to safe environments.
- **Safe Mixtures Restore Policy-Independent Survival Mass:** Whenever every component `M.env i` in `M` satisfies `IsSafeEnvironment` (as in `compSafeMixture`), `survivalMass_bayesianUniversalEnv_eq_geom_sum` (`AffineRewardsPositive.lean:279–308`) proves that at every reachable history (`mixtureChronMass M h ≠ 0`),
  $$
  M_n(\text{bayesianUniversalEnv } M, \gamma, \pi, h) \;=\; \sum_{i=0}^{n-1} \gamma^i \;\xrightarrow{n \to \infty}\; \frac{1}{1 - \gamma},
  $$
  independent of policy $\pi$ and action, while at unreachable zero-mass histories (`mixtureChronMass M h = 0`) all returns vanish identically (`0 = 0`).

---

## 3. Discovery 2: The `vendor/uai-lean` `ciSup` (`⨆ n : ℕ`) Clamping Breakdown When `b < 0`

In `vendor/uai-lean` (`UAI/Returns/InfiniteHorizon.lean:131–133` and `UAI/Optimality/InfiniteHorizon.lean:210–212`), infinite-horizon values are defined via a supremum over all horizons $n \in \mathbb{N}$—**including $n = 0$** where `bestReturn ν γ 0 h = 0`:

```lean
noncomputable def bestReturnForever (ν : Environment A E) (γ : ℝ) (h : History A E) : ℝ :=
  ⨆ n : ℕ, bestReturnSeq ν γ h n
```

- **Non-negative shifts (`a > 0, b ≥ 0`) work unmodified:** Because $r'(e) \ge b \ge 0$, finite-horizon returns remain monotone non-decreasing in $n$, so `⨆ n : ℕ` coincides with $\lim_{n \to \infty}$. `uai_ciSup_nonneg_shift_optimalPolicy_iff` (`AffineRewardsPositive.lean:754–791`) and `uai_ciSup_nonneg_shift_disjunctive_ae` (`795–823`) prove that unmodified `UAI` preserves optimal policies (`↔`) and a.s. disjunctiveness for all $0 \le r_{\min} < r_{\max}$.
- **Negative shifts (`b < 0`, e.g. `[-1, 0]` with `a = 1, b = -1`) break `UAI.bestReturnForever`:**
  1. **Zero-horizon clamping & Bellman failure (`uai_ciSup_neg_shift_clamps_and_breaks_bellman`, `AffineRewardsPositive.lean:868–945`):** On `constMinEnv` (emitting $r' = -1$ forever), `bestReturn` at horizon $n \ge 1$ is $-\sum_{i < n} \gamma^i < 0$ (converging to $-(1 - \gamma)^{-1} < 0$), **yet `bestReturnForever` clamps at $n = 0$ to `0`**! Consequently, `returnOfActionForever` evaluates to $-1 + \gamma \cdot 0 = -1 \ne 0 = \text{bestReturnForever}$ (refuting the Bellman fixed-point equation), and **no policy satisfies `IsOptimalActionPolicy`** (`¬ ∃ π, IsOptimalActionPolicyAffine 1 (-1) constMinEnv γ π`)!
  2. **Multi-step password blindness (`uai_ciSup_neg_shift_blind_to_two_step_password`, `1007–1031`):** On the 2-step password environment `passwordEnv constMinEnv [true, true]` over $[-1, 0]$, every finite-horizon optimal return from any history is $\le 0$, so `bestReturnForever` clamps *every* continuation history (`[(true, ...)]` and `[(false, ...)]` alike!) to `0`. Thus `returnOfActionForever` at `[]` assigns `-1` to **both** `true` (typing step 1 of the password) and `false` (doing nothing) for all $\gamma \in (0, 1)$!

---

## 4. Discovery 3: True Limit Value Theory (`limUnder atTop`) & Shifted `L3` Restore Universal Positive-Affine Disjunctiveness (`a > 0, b ∈ ℝ`)

Replacing `⨆ n : ℕ` with the true horizon limit `bestReturnLimAffine a b ν γ h := limUnder atTop (fun n => bestReturnAffine a b ν γ n h)` (`AffineRewardsPositive.lean:1043–1060`) resolves every `b < 0` pathology:

1. **Universal convergence & Bellman fixed-point (`1090–1209`):** For **all** $a > 0$ and **all** $b \in \mathbb{R}$ (positive, zero, or negative), `bestReturnAffine` on `bayesianUniversalEnv M` converges to $a \cdot V^{*,(r)}(\xi, \gamma, h) + \frac{b}{1 - \gamma}$ on reachable histories (`tendsto_bestReturnAffine_bayesianUniversalEnv`) and `0` on zero-mass histories, satisfying `bestReturnLimAffine_bellman` (`1179–1208`).
2. **Exact policy invariance & universal disjunctiveness (`1214–1278`):** `isOptimalActionPolicyLimAffine_iff` proves `IsOptimalActionPolicyLimAffine a b ξ γ π ↔ IsOptimalActionPolicy ξ γ π` for all $a > 0, b \in \mathbb{R}$, yielding **`aixi_minimal_reward_disjunctive_ae_of_positive_affine`** (`1250–1278`): Bayesian `AIξ_comp` emits a disjunctive action sequence $\mu^\pi$-almost surely over **every** non-degenerate real interval $[r_{\min}, r_{\max}] = [b, a + b] \subset \mathbb{R}$! Moreover, `lim_neg_shift_distinguishes_two_step_password` (`1284–1473`) confirms that limit lookahead on $[-1, 0]$ strictly prefers typing step 1 of `[true, true]` ($-1 > -1 - \gamma$).
3. **Why subtracting `b / (1 - γ)` in `L3` is mandatory (`1485–1651`):**
   - `shifted_L3_optimal_return_lower_bound` (`1485–1499`) proves Leuenberger's baseline-subtracted Theorem 27 across all $a > 0, b \in \mathbb{R}$ at reachable histories:
     $$
     w(i \mid h) \left(V^{*,(a r + b)}_{\lim}(\nu_i, \gamma, h) - \frac{b}{1 - \gamma}\right) \;\le\; V^{*,(a r + b)}_{\lim}(\xi, \gamma, h) - \frac{b}{1 - \gamma}.
     $$
   - `unshifted_L3_fails_for_neg_shift` (`1551–1651`) proves that omitting $-\frac{b}{1-\gamma}$ **strictly fails** when $b < 0$: on a 50/50 mixture of `constMinEnv` ($r' = -1$) and `constMaxEnv` ($r' = 0$), `w(true | []) * V^*_{lim}(constMaxEnv, []) = (1/2) * 0 = 0`, whereas `V^*_{lim}(ξ, []) ≤ -1/2 < 0`!

---

## 5. Discovery 4: Zero Scale (`a = 0`) & Negative Scale (`a < 0`, Leuenberger Open Problem 3)

1. **Zero Scale (`a = 0, b ∈ ℝ` — `SpecAudit/AffineRewardsReversal.lean:127–602`):**
   When $a = 0$, $r'(e) = b$ is constant across all percepts. On any safe mixture, every action at every reachable history achieves identical limit return $\frac{b}{1 - \gamma}$ (and $0$ at zero-mass histories), so every constant policy `fun _ => a₀` is optimal (`zero_scale_allows_optimal_non_disjunctive_ae` at $b = 0$, `const_isOptimalActionPolicy_of_nonneg_constReward` for $b \ge 0$, and `zero_scale_arbitrary_b_limit_optimal_non_disjunctive_ae` for arbitrary $b \in \mathbb{R}$) and emits a constant non-disjunctive stream almost surely whenever `[Nontrivial A]`.

2. **Negative Scale (`a < 0, b ∈ ℝ` — Order Reversal & Solution to Leuenberger Open Problem 3, `SpecAudit/AffineRewardsReversal.lean:604–1642`):**
   When $a < 0$, the affine map $r'(e) = a \cdot r(e) + b = |a| \cdot (1 - r(e)) + (a + b)$ reverses reward order, turning a base minimal-reward environment ($r = 0$) into an **eternal maximal-reward environment** ($r' = b = r'_{\max}$). In Open Problem 3 (`leuenberger_2026_main.tex`, lines 1847–1850), Leuenberger conjectured (*"you could write this as a modest theorem"*) that there exist true computable safe environments with eternal maximal reward where $\mathrm{AI}\xi_{\mathrm{comp}}$'s action sequence is **not** disjunctive.

   `negative_scale_eternal_maximal_reward_not_disjunctive_ae` (`AffineRewardsReversal.lean:1588–1640`) proves an even stronger statement under `flippedRewardAlphabetBool` ($r' = -r + 1$):
   - **True environment (`constMinEnv`):** Safe, computable (`constMinEnv_isComputable`, `857–859`), and emits maximal flipped reward $1$ for *every* action at *every* history (`constMinEnv_always_flipped_rMax`).
   - **Competitor trap environment (`trapOnTrueEnv`, `702–863`):** Safe and computable; emits maximal flipped reward $1$ while only `false` actions are played, and switches permanently to minimal flipped reward $0$ if `true` is ever played.
   - **Optimal prefix decompressor (`U_bias`, `946–1007`):** Built via `Kolmogorov.taggedUnion` with `c_trap` at 1-bit tag `0` (prior weight $\ge 1/2$), `c_const` at 2-bit tag `1` (prior weight $\ge 1/4$), and `Kolmogorov.universalPrefixMachine` at 3-bit tag `2`, proved `Kolmogorov.IsOptimalPrefixConditional U_bias` (`988–1007`).
   - **Strict preference for `false` across all tie-breakers (`1442–1580`):** At discount $\gamma = 1/4$ (ceiling $\frac{4}{3}$), along any `(false, ((), false))^t` history $h_t$, both `trapOnTrueEnv` and `constMinEnv` have chronological mass $1$, giving combined posterior weight $\ge \frac{3}{4}$ and $w([\text{trap}] \mid h_t) \ge \frac{1}{2}$. By the two-component Bayesian return bound `posteriorWeight_pair_expectedReturnForever_le` (`1168–1184`),
     $$
     Q^*_\xi(h_t, \mathtt{false}) \;\ge\; \frac{3}{4} \cdot \frac{4}{3} \;=\; 1 \;>\; \frac{5}{6} \;=\; \frac{4}{3} - \frac{1}{2} \;\ge\; Q^*_\xi(h_t, \mathtt{true}).
     $$
     Consequently, **every** optimal policy $\pi$ (`IsOptimalActionPolicy`, regardless of tie-breaking!) is forced to play `false` at every step $t \in \mathbb{N}$, emitting `false^ω ∉ disjunctiveOmegaLanguage Bool` with $\mu^\pi$-probability $1$! And by positive-affine limit invariance (`isOptimalActionPolicyLimAffine_iff` with scale $|a| > 0$ and shift $a + b$), this non-disjunctiveness extends immediately to **every** negative-scale affine transformation $r' = a r + b$ ($a < 0, b \in \mathbb{R}$).

---

## 6. Reproducing Verification

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake env lean SpecAudit/AffineRewardsPositive.lean
lake env lean SpecAudit/AffineRewardsReversal.lean
```
