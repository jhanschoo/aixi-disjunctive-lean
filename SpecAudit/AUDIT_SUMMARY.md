# Adversarial Specification Audit Report (`AixiDisjunctive.Spec` & `AixiDisjunctive.Challenge`)

## 1. Executive Verdict

**VERDICT: SPECIFICATION SOUND, MATHEMATICALLY FAITHFUL, AND JOINTLY NON-VACUOUS.**

We conducted an adversarial formal specification audit of:
- `AixiDisjunctive/Spec.lean`
- `AixiDisjunctive/Spec/Basic.lean`
- `AixiDisjunctive/Spec/BayesianAIXI.lean`
- `AixiDisjunctive/Spec/ComputableEnv.lean`
- `AixiDisjunctive/Spec/TrajectoryMeasure.lean`
- `AixiDisjunctive/Challenge.lean`

against `docs/reference/leuenberger_2026_main.tex` (Sections 3–5, lines 574–1728; note that under `\conffalse` on lines 26 & 125–128, all `theorem`, `lemma`, and `definition` environments share a single global theorem counter) and vendored `vendor/uai-lean`. All audit theorems, witnesses, and counterexamples are formally verified with **zero `sorry`s**, **zero errors/warnings**, and **only standard Lean axioms (`{propext, Classical.choice, Quot.sound}`)** across four standalone modules in `SpecAudit/`:

| Audit Module | Target Spec Module | Verified Declarations (`#print axioms`) | `sorry` Count | Axiom Footprint |
| :--- | :--- | :---: | :---: | :--- |
| `SpecAudit/BasicAudit.lean` | `AixiDisjunctive/Spec/Basic.lean` | 13 | 0 | `⊆ {propext, Classical.choice, Quot.sound}` |
| `SpecAudit/BayesianAIXIAudit.lean` | `AixiDisjunctive/Spec/BayesianAIXI.lean` | 13 | 0 | `⊆ {propext, Classical.choice, Quot.sound}` |
| `SpecAudit/ComputableEnvAudit.lean` | `AixiDisjunctive/Spec/ComputableEnv.lean` | 8 | 0 | `⊆ {propext, Classical.choice, Quot.sound}` |
| `SpecAudit/TrajectoryMeasureAudit.lean` | `AixiDisjunctive/Spec/TrajectoryMeasure.lean` & `Challenge.lean` | 5 | 0 | `⊆ {propext, Classical.choice, Quot.sound}` |

In particular, `SpecAudit/TrajectoryMeasureAudit.lean:challenge_theorem_hypotheses_nonvacuous` proves—with **zero unproved hypotheses**—that concrete types `(A = Bool, O = Unit, R = Bool)` with all **16** typeclass constraints (`6` on `A`, `5` on `O`, `5` on `R`) explicitly threaded into every predicate and concrete inhabitants `(U, hU, μ, hμ_safe, hμ_comp, hμ_min, γ = 1/2, hγ0, hγ1, π, hπ)` simultaneously satisfy every premise of `AixiDisjunctive.aixi_minimal_reward_disjunctive_ae` (`AixiDisjunctive/Challenge.lean:28–47`, formalizing Theorem 32 `\label{disjunctive sequence}`, `leuenberger_2026_main.tex` Sec. 5 lines 1645–1654), yielding a proper probability measure `(trajectoryMeasure μ hμ_safe π) Set.univ = 1`.

Furthermore, where `AixiDisjunctive/Spec/` departs from literal formulas in `leuenberger_2026_main.tex`, every single departure **repairs a genuine mathematical bug, sign/sum typo, or degenerate edge case** in the manuscript (Section 3 below), or bypasses a static-mixture bug in `vendor/uai-lean` (`UAI.WeightedMixture.combine`).

---

## 2. Module-by-Module Audit Matrix

### 2.1 `AixiDisjunctive/Spec/Basic.lean` (`SpecAudit/BasicAudit.lean`)

| Spec Declaration | Paper Reference (`leuenberger_2026_main.tex`) | Audit Verification Declaration (`SpecAudit/BasicAudit.lean`) | Audit Finding |
| :--- | :--- | :--- | :--- |
| `RewardAlphabet R` | Sec. 5 Lemma 21 `\label{minimal value}` (lines 1221–1229), Lemma 31 `\label{pasword environments}` (lines 1599–1611) | `instRewardAlphabetBool`, `instRewardAlphabetFin3`, `interiorRewardAlphabetFin3_has_strict_interior` | Positive-affinely normalizes `[r_min, r_max]` to `[0, 1]` with `val rMin = 0 < 1 = val rMax`, strictly ruling out the degenerate `r_min = r_max` collapse omitted in Paper lines 1223–1225 & 1600. Supports binary and strict interior rewards (`1/2 ∈ (0, 1)`). |
| `AlwaysMinimalReward μ` (numerical `val r ≠ 0`) | Sec. 5 Thm. 32 `\label{disjunctive sequence}` (lines 1646–1647: `∀ t: r_t = r_min`) | `MultiMinR`, `μ_altMin`, `μ_altMin_safe_minimal_and_avoids_rMin` | `RewardAlphabet` permits multiple distinct zero-valued symbols (`altZero ≠ rMin`, `val altZero = 0`). `AlwaysMinimalReward` tests numerical `val r ≠ 0` rather than syntactic `r ≠ rMin`, ensuring value `0` while allowing `μ` to avoid `rMin`. |
| `AlwaysMinimalReward μ` (reachability) | Sec. 5 Thm. 32 `\label{disjunctive sequence}` (lines 1646–1660) | `μ_unreach`, `μ_unreach_isSafe`, `μ_unreach_alwaysMinimal_and_not_pointwise` | Invariant under `0`-mass unreachable histories (`chronMass = 0`), unlike naive pointwise `μ.probability h a (o, r) = 0`, making `AlwaysMinimalReward` well-defined on `CompSafeEnv` equivalence classes. |
| `IsSafeEnvironment ν` (empty alphabets) | Sec. 4.1 Def. 4 (lines 807–811), Sec. 5 Def. 24 (lines 1318–1321) | `isSafeEnvironment_nonempty_percept`, `not_exists_isSafeEnvironment_of_isEmpty_obs` | When `Nonempty A` and `IsEmpty O`, *no* environment on `O × R` satisfies `IsSafeEnvironment`, directly justifying `[Nonempty O]` in `Challenge.lean:32` against vacuous quantification. |
| `IsSafeEnvironment ν` & `chronMass ν` | Sec. 4.1 Def. 4 (line 809), Sec. 5 Def. 24 (line 1320) | `chronMass_sum_fixed_actions_eq_one`, `chronMass_sum_all_histories_eq_card_pow`, `chronMass_sum_len_one_ne_one`, `ν_leaky_fixed_action_sums_eq_one_yet_not_isSafe` | Proper chronological safety sums to `1` over percept sequences *conditioned on fixed actions*, whereas Paper lines 809 & 1320's unconditioned sum equals `|A|^t ≠ 1`. Global step-wise `IsSafeEnvironment` is strictly stronger than fixed-action `chronMass` sums (`ν_leaky`) and guarantees `TrajectoryMeasure.stepPMF` is a `PMF` at every history. |
| `IsDisjunctive` & `disjunctiveOmegaLanguage` | Sec. 5 Thm. 32 `\label{disjunctive sequence}` (lines 1649–1653) | `isDisjunctive_of_subsingleton`, `not_isDisjunctive_const`, `exists_disjunctive_bool` | Justifies `[Nontrivial A]` (`Challenge.lean:30`, omitted in Paper lines 1645–1654): for `[Subsingleton A]`, every sequence is trivially disjunctive without learning. For `[Nontrivial A]`, no constant sequence is disjunctive, while `explicitDisjunctiveBool` constructively inhabits `disjunctiveOmegaLanguage Bool`. |

### 2.2 `AixiDisjunctive/Spec/BayesianAIXI.lean` (`SpecAudit/BayesianAIXIAudit.lean`)

| Spec Declaration | Paper Reference (`leuenberger_2026_main.tex`) | Audit Verification Declaration (`SpecAudit/BayesianAIXIAudit.lean`) | Audit Finding |
| :--- | :--- | :--- | :--- |
| `bayesianUniversalEnv M` vs. `UAI.WeightedMixture.combine` | Sec. 5 Def. 22 `\label{w weight posterior update}` (lines 1284–1296), Lemma 23 `\label{linearity}` (lines 1301–1306) | `twoBandit_bayesian_learns_while_combine_fails` | `UAI.WeightedMixture.combine` freezes prior weights across all histories (`2/5 ≠ 1` after falsification), whereas `bayesianUniversalEnv` updates posteriors to `(0, 1)` and predicts `1`. |
| `posteriorWeight M i h` | Sec. 5 Def. 22 `\label{w weight posterior update}` (lines 1288–1295, Hutter Eq. 3.7) | `posteriorWeight_mul_bayesianProbability`, `bayesianUniversalEnv_probability_eq_tsum_posteriorWeight` | Exact multiplicative Bayes' rule `w(i | h·ae) · ξ(e | h, a) = w(i | h) · ν_i(e | h, a)` and mixture decomposition `ξ(e | h, a) = ∑' i, w(i | h) · ν_i(e | h, a)` hold for *all* `(a, e)` (even zero-mass extensions) whenever `mixtureChronMass M h ≠ 0`. |
| `mixtureChronMass` vs. `chronMass (bayesianUniversalEnv M)` | Sec. 3 (line 588), Sec. 5 Def. 22 (lines 1288–1295), Def. 24 (line 1325), Lemma 25 `\label{xi nu value inequality}` (line 1346) | `chronMass_bayesianUniversalEnv_mul_empty`, `subnormalized_prior_chronMass_and_posterior_mismatch` | `chronMass (bayesianUniversalEnv M) h * mixtureChronMass M [] = mixtureChronMass M h` holds unconditionally for all `h`. Normalizing `posteriorWeight` by `mixtureChronMass M []` resolves the inconsistency between subnormalized Kraft priors and `∑_ν w^ν_k = 1` (Paper line 1346). |
| `bayesianUniversalEnv M` safety | Sec. 5 Def. 24 (lines 1318–1328) | `bayesianUniversalEnv_sum_probability_eq_one_of_safe`, `not_isSafeEnvironment_bayesianUniversalEnv_zeroMass` | Conditional probabilities of `bayesianUniversalEnv M` sum to `1` at every reachable history (`mixtureChronMass M h ≠ 0`), but default to `0` at zero-mass histories (failing global `IsSafeEnvironment` whenever a zero-mass history exists). |
| `IsOptimalActionPolicy` & `0 < γ < 1` | Sec. 5 Def. 20 `\label{original value}` (lines 1204–1216), Def. 26 `\label{aixi argmax}` (lines 1371–1379), Thm. 32 `\label{disjunctive sequence}` (lines 1645–1718) | `twoStepPasswordEnv_bestReturnForever_gamma_zero`, `twoStepPasswordEnv_bestReturnForever_gamma_zero_empty`, `expectedReturnForever_bellman`, `isOptimalActionPolicy_iff_expectedReturnForever_eq`, `exists_two_distinct_optimalActionPolicies`, `returnOfActionForever_eq_bestReturnForever_of_mixtureChronMass_eq_zero` | Proves full `Iff` between one-step greedy Bellman optimality and global value optimality (`V^f = V^*`) for `0 ≤ γ < 1`, covers all deterministic tie-breakers (`π₁ ≠ π₂`), and refutes Paper Theorem 32's counterfactual value-limit step on line 1711 (`lim V^{*ν_μ^α} = r_max`, i.e., `L7`) at `γ = 0`. |

### 2.3 `AixiDisjunctive/Spec/ComputableEnv.lean` (`SpecAudit/ComputableEnvAudit.lean`)

| Spec Declaration | Paper Reference (`leuenberger_2026_main.tex`) | Audit Verification Declaration (`SpecAudit/ComputableEnvAudit.lean`) | Audit Finding |
| :--- | :--- | :--- | :--- |
| `IsComputableEnvironmentIndex` | Sec. 4.1 Def. 5 (line 820), Sec. 5 Def. 24 (line 1327: `\mathcal{M}_\text{comp}`) | `dyadic_approx_ennreal_iff_real` | For `m ≤ 1`, `ℝ≥0∞` two-sided dyadic bounds are equivalent to `|(q : ℝ)/2^s - m.toReal| ≤ 1/2^s`, with zero `ℝ≥0∞` truncated-subtraction distortion. |
| `IsComputableEnvironment` & `CompSafeEnv` | Sec. 5 Def. 24 (lines 1318–1328), Thm. 32 (line 1646) | `constMinEnv_isSafe`, `constMinEnv_alwaysMinimal`, `constMinEnv_isComputable`, `constMinCompSafeEnv` | Constructively proves computability of a concrete safe minimal-reward environment via primitive recursion and `Nat.Partrec.Code.exists_code`, inhabiting `CompSafeEnv Bool (Unit × Bool)`. |
| `CompSafeEnv` quotient (`compSafeEnvSetoid`) | Sec. 5 Def. 24 (lines 1320–1328) | `compSafeEnv_quotient_identifies_unreachable_variants` | Two distinct safe computable environments (`constMinEnv ≠ constMinEnvUnreachDiff`) differing on an unreachable `0`-mass history share identical `chronMass` and identical program indices `c`, proving the chronological quotient is *mandatory* for Kraft injectivity. |
| `compSafeMixture` & `tsum_complexityWeight_compSafeEnv_le_one` | Sec. 3.1 (line 632), Sec. 4.1 Def. 5 (line 818), Sec. 5 Def. 24 (line 1325) | `exists_optimal_compSafeMixture_weights_pos_and_kraft`, `paper_positive_exponent_typo_exceeds_one` | Under `Kolmogorov.exists_isOptimalPrefixConditional`, every `q : CompSafeEnv` has `0 < 2^{-K(q)} ≤ 1`, `∑' q, weight q ≤ 1`, and `0 < mixtureChronMass []`, fixing Paper lines 818 & 1325's positive-exponent typo `2^{K(ν)}`. |

### 2.4 `AixiDisjunctive/Spec/TrajectoryMeasure.lean` & `Challenge.lean` (`SpecAudit/TrajectoryMeasureAudit.lean`)

| Spec Declaration | Paper Reference (`leuenberger_2026_main.tex`) | Audit Verification Declaration (`SpecAudit/TrajectoryMeasureAudit.lean`) | Audit Finding |
| :--- | :--- | :--- | :--- |
| `stepPMF`, `segmentToHistory`, `stepKernel`, `trajectoryMeasure`, `prefixHistory`, `actionStream` | Sec. 5 Lemma 28 `\label{xi convergence to minimal value}` / Thm. 32 (lines 1464, 1475, 1653: `\mu^{\pi_\xi^*}`-almost surely) | `isPolicyConsistent_empty`, `isPolicyConsistent_extend`, `trajectoryMeasure_prefixHistory_eq`, `ae_actionStream_eq_policy_and_chronMass_ne_zero` | Exact cylinder identity `trajectoryMeasure μ hμ f {ω | prefixHistory ω h.length = h} = if IsPolicyConsistent f h then chronMass μ h else 0` holds for all `h` (lengths `0`, `1`, and `n + 2`), proving zero off-by-one discrepancy between `Finset.Iic n` (`stepKernel`) and `Fin t` (`prefixHistory`). |
| `AixiDisjunctive.aixi_minimal_reward_disjunctive_ae` (`Challenge.lean:28–47`) | Sec. 5 Thm. 32 `\label{disjunctive sequence}` (lines 1645–1654) | `challenge_theorem_hypotheses_nonvacuous` | Zero-hypothesis joint satisfiability proof explicitly threading all **16** typeclass constraints (`6` on `A`, `5` on `O`, `5` on `R`) and all term premises `(U, hU, μ, hμ_safe, hμ_comp, hμ_min, γ = 1/2, hγ0, hγ1, π, hπ)` simultaneously with `(trajectoryMeasure μ hμ_safe π) Set.univ = 1`. |

---

## 3. Paper Bugs & Typos Discovered in `docs/reference/leuenberger_2026_main.tex`

1. **Missing `0 < γ` Hypothesis & False Counterfactual Value Limit in Theorem 32 (`\label{disjunctive sequence}`, `leuenberger_2026_main.tex`, Sec. 5, lines 1204–1216 & 1645–1718):**
   - *Manuscript claim:* Theorem 32 (lines 1645–1654) places no positivity requirement `γ > 0` on geometric discounting, and its proof (line 1711) asserts that along a counterfactual trajectory where password `α` never occurs, `\lim_{k \to \infty} V^{*\nu_\mu^\alpha}_{k\gamma} = r_\text{max}`.
   - *Formal refutation:* For any password `α` of length `|α| ≥ 2` (such as `α = [true, true]`), typing `α` from a `false^k` history takes `|α|` steps and yields `|α| - 1` steps of `r_min = 0` before `r_max = 1` unlocks on step `|α|`. Hence normalized `V^{*\nu_\mu^\alpha}` along `(false, ((), false))^k` is `γ^{|α|-1} r_max` (unnormalized `γ^{|α|-1} / (1 - γ)`), **not** `r_max`. At `γ = 0`, `V^{*\nu_\mu^\alpha} = 0 = r_min` everywhere along `(false, ((), false))^k`, collapsing the lower bound `L7` and the contradiction step on lines 1711–1712 (`lim V^{*\nu_\mu^\alpha} = r_max ≠ r_min`).
   - *Verified Lean proof:* `SpecAudit/BayesianAIXIAudit.lean:twoStepPasswordEnv_bestReturnForever_gamma_zero` and `SpecAudit/BayesianAIXIAudit.lean:twoStepPasswordEnv_bestReturnForever_gamma_zero_empty`.
   - *Spec fix:* `AixiDisjunctive/Challenge.lean:42` explicitly requires `(hγ0 : 0 < γ) (hγ1 : γ < 1)`.

2. **Complexity Weight Exponent Sign Typo `2^{K(ν)}` (`leuenberger_2026_main.tex`, Sec. 4.1 Def. 5 line 818 & Sec. 5 Def. 24 line 1325):**
   - *Manuscript formula:* `\xi_\text{safe} := \xi_\text{comp} := \sum_{\nu \in \mathcal{M}_\text{comp}} \nu \cdot 2^{K(\nu)}` (contrast with `2^{-K(\mu)}` in Sec. 3.1 line 632).
   - *Formal refutation:* For `K(ν) = k ≥ 1`, `2^k > 1`, causing the mixture sum to diverge rather than form a semimeasure.
   - *Verified Lean proof:* `SpecAudit/ComputableEnvAudit.lean:paper_positive_exponent_typo_exceeds_one` and `SpecAudit/ComputableEnvAudit.lean:exists_optimal_compSafeMixture_weights_pos_and_kraft`.
   - *Spec fix:* `AixiDisjunctive/Spec/ComputableEnv.lean:253–258` weights by `Kolmogorov.complexityWeight (computableEnvComplexity U ν)` (`2^{-K(ν)}`), satisfying Kraft's bound `≤ 1`.

3. **Unconditioned History Sum Typo in Safe Environment Definition (`leuenberger_2026_main.tex`, Sec. 4.1 Def. 4 line 809 & Sec. 5 Def. 24 line 1320):**
   - *Manuscript formula:* Defines safe environments by `\forall t \sum_{h_{1:t}} \nu(h_{1:t}) = 1`.
   - *Formal refutation:* An environment `ν` specifies percept probabilities *conditioned* on actions (`ν(e_{1:t} | a_{1:t})`). Summing `chronMass ν` over all action-percept histories `h_{1:t} ∈ (A × E)^t` yields `|A|^t` (and `|A| ≠ 1` at `t = 1` whenever `Nontrivial A`), whereas summing over `e_{1:t} ∈ E^t` for *fixed* `a_{1:t}` yields `1`.
   - *Verified Lean proof:* `SpecAudit/BasicAudit.lean:chronMass_sum_all_histories_eq_card_pow`, `SpecAudit/BasicAudit.lean:chronMass_sum_len_one_ne_one`, and `SpecAudit/BasicAudit.lean:chronMass_sum_fixed_actions_eq_one`.
   - *Spec fix:* `AixiDisjunctive/Spec/Basic.lean:68–69` defines `IsSafeEnvironment ν` step-wise (`∀ h a, ∑ e, ν.probability h a e = 1`).

4. **Subnormalized Kraft Prior vs. Posterior Sum-to-One Inconsistency (`leuenberger_2026_main.tex`, Sec. 3 line 588, Sec. 5 Def. 22 lines 1288–1295, Def. 24 line 1325, & Lemma 25 `\label{xi nu value inequality}` proof line 1346):**
   - *Manuscript tension:* Setting initial weights `w_ν(ε) = 2^{-K(ν)}` without dividing by total prior weight `ξ(ε) = ∑_ν 2^{-K(ν)} < 1` violates Lemma 25's proof step on line 1346 (*"take advantage of the weights `w` adding up to 1"*), which fails at `k = 1` (`h_{<1} = ε`) unless `w(ν | ε)` is normalized by `ξ(ε)`.
   - *Verified Lean proof:* `SpecAudit/BayesianAIXIAudit.lean:subnormalized_prior_chronMass_and_posterior_mismatch` and `SpecAudit/BayesianAIXIAudit.lean:posteriorWeight_mul_bayesianProbability` (together with `AixiDisjunctive/Spec/BayesianAIXI.lean:tsum_posteriorWeight_eq_one`).

5. **Omitted Non-Degeneracy Conditions (`r_min < r_max`, `|\mathcal{A}| ≥ 2`, `\mathcal{O} ≠ ∅`) & Intermediate Proof Flaws (`leuenberger_2026_main.tex`, Sec. 5 lines 1222–1225, 1503–1548, 1600–1618, 1645–1715):**
   - *Omitted `|\mathcal{A}| ≥ 2` & `\mathcal{O} ≠ ∅`:* Justified formally by `SpecAudit/BasicAudit.lean:isDisjunctive_of_subsingleton` and `SpecAudit/BasicAudit.lean:not_exists_isSafeEnvironment_of_isEmpty_obs` (`Challenge.lean:30,32` adds `[Nontrivial A]` and `[Nonempty O]`). Also note minor notation typos `\alpha \in \mathcal{A}` (instead of `\mathcal{A}^*`) on Paper lines 1695 & 1715 and `t > \alpha` (instead of `t \ge |\alpha|`) on line 1614.
   - *Omitted `r_min < r_max`:* Enforced by `RewardAlphabet.rMin_ne_rMax` (`Basic.lean:44`, witnessed by `SpecAudit/BasicAudit.lean:instRewardAlphabetBool`).
   - *Unjustified `\lim_{t \to \infty} w^\nu_t` & free variable `k` outside `\lim_{k \to \infty}` in Lemma 29 `\label{nu convergence to minimal value}` / Lemma 30 `\label{nonzero weights}` (lines 1503, 1530–1545, 1579), plus post-unlock conditioning on `0`-mass `r_max` histories in Lemma 31 `\label{pasword environments}` (line 1617):* `Challenge.lean` states Theorem 32 directly without baking in these flawed intermediate lemma formulations.

---

## 4. Subtle Semantic Quirks & Prover Traps

1. **`chronMass (bayesianUniversalEnv M) h` vs. `mixtureChronMass M h` Scaling Trap:**
   - Because `chronMass ν [] = 1` for *every* `UAI.Environment` (`Basic.lean:86`), whereas `mixtureChronMass M [] = ∑' i, M.weight i` is strictly `< 1` for subnormalized prefix-complexity mixtures, `chronMass (bayesianUniversalEnv M) h ≠ mixtureChronMass M h`!
   - Instead, provers must use the exact scaling identity proved in `SpecAudit/BayesianAIXIAudit.lean:chronMass_bayesianUniversalEnv_mul_empty`:
     `chronMass (bayesianUniversalEnv M) h * mixtureChronMass M [] = mixtureChronMass M h` (for all `M` and `h`), and witness mismatch via `SpecAudit/BayesianAIXIAudit.lean:subnormalized_prior_chronMass_and_posterior_mismatch`.

2. **Never Use `UAI.WeightedMixture.combine` for Bayesian Learning:**
   - `UAI.WeightedMixture.combine` (`vendor/uai-lean/UAI/UniversalPrior/Mixtures.lean:86`) computes `∑' i, M.weight i * (M.env i).probability h a e` with static prior weights. `SpecAudit/BayesianAIXIAudit.lean:twoBandit_bayesian_learns_while_combine_fails` proves it fails even deterministic 1-step falsification (`2/5 ≠ 1`), whereas `bayesianUniversalEnv M` satisfies `SpecAudit/BayesianAIXIAudit.lean:bayesianUniversalEnv_probability_eq_tsum_posteriorWeight`.

3. **Multiple Zero-Reward Symbols in `RewardAlphabet R`:**
   - `RewardAlphabet.val` need not be injective on `{r | val r = 0}`. `SpecAudit/BasicAudit.lean:μ_altMin_safe_minimal_and_avoids_rMin` exhibits a safe `AlwaysMinimalReward` environment whose probability of emitting `RewardAlphabet.rMin` is identically `0`. Provers working on `passwordEnv μ α` (`L6`) must preserve `μ`'s `(o, r)` transitions prior to password unlock rather than substituting `rMin`.

4. **`bayesianUniversalEnv M` Is Only Safe on Reachable Histories (`mixtureChronMass M h ≠ 0`):**
   - `SpecAudit/BayesianAIXIAudit.lean:not_isSafeEnvironment_bayesianUniversalEnv_zeroMass` proves `¬ IsSafeEnvironment (bayesianUniversalEnv M)` whenever a zero-mass history exists, while `SpecAudit/BayesianAIXIAudit.lean:bayesianUniversalEnv_sum_probability_eq_one_of_safe` proves `∑ e, (bayesianUniversalEnv M).probability h a e = 1` whenever `∀ i, IsSafeEnvironment (M.env i)` and `mixtureChronMass M h ≠ 0`. At zero-mass histories, `SpecAudit/BayesianAIXIAudit.lean:returnOfActionForever_eq_bestReturnForever_of_mixtureChronMass_eq_zero` shows `returnOfActionForever = 0 = bestReturnForever`.

5. **Why `CompSafeEnv` Must Quotient by `chronMass` Equality:**
   - `SpecAudit/ComputableEnvAudit.lean:compSafeEnv_quotient_identifies_unreachable_variants` proves that syntactically distinct safe environments differing on an unreachable `0`-mass history admit the *exact same* computable indices `c : ℕ`. Without `compSafeEnvSetoid` (`ComputableEnv.lean:128–136`), infinitely many environments would share one index `c`, breaking `Function.Injective idx` in `tsum_complexityWeight_compSafeEnv_le_one` (`ComputableEnv.lean:229`).

6. **Unnormalized vs. Normalized Returns (`UAI` vs. Paper Def. 20) & Full Bellman Optimality:**
   - `UAI.expectedReturnForever` and `UAI.bestReturnForever` omit Paper Def. 20's `(1 - γ)` prefactor (line 1208 `1 / \Gamma_k`), taking values in `[0, (1 - γ)⁻¹]`. Since `r_min = 0` and `0 < 1 - γ` for `γ < 1`, `(1 - γ)⁻¹` scaling preserves `0`, inequalities, limits to `0`, and `IsOptimalActionPolicy`.
   - `SpecAudit/BayesianAIXIAudit.lean:isOptimalActionPolicy_iff_expectedReturnForever_eq` proves `IsOptimalActionPolicy ν γ f ↔ ∀ h, expectedReturnForever ν γ f h = bestReturnForever ν γ h`, and `SpecAudit/BayesianAIXIAudit.lean:exists_two_distinct_optimalActionPolicies` confirms `Challenge.lean` covers all tie-breaking policies.

7. **Exact Cylinder Alignment Between `Finset.Iic n` and `Fin t` in `TrajectoryMeasure`:**
   - `SpecAudit/TrajectoryMeasureAudit.lean:trajectoryMeasure_prefixHistory_eq` and `SpecAudit/TrajectoryMeasureAudit.lean:ae_actionStream_eq_policy_and_chronMass_ne_zero` verify that `trajMeasure` with initial distribution `(stepPMF μ hμ f []).toMeasure` at `t = 0` and `stepKernel μ hμ f n` on `Finset.Iic n` aligns with `prefixHistory ω t` (`Fin t`) at every horizon `t ≥ 0` with zero off-by-one shift.

---

## 5. Axiom & Compilation Verification Summary

Each module was compiled standalone with `/home/jhanschoo/.elan/bin/lake env lean SpecAudit/<File>.lean` (exit code `0`, `0` errors, `0` warnings, `0` `sorry`s, `0` forbidden constructs) and independently audited by `critic_verifier`, with `#print axioms` verified across all 39 audit theorems and witnesses below:

### `SpecAudit/BasicAudit.lean` (`lake env lean` exit `0`)
- `AixiDisjunctive.SpecAudit.interiorRewardAlphabetFin3_has_strict_interior` : `[propext, Classical.choice, Quot.sound]`
- `AixiDisjunctive.SpecAudit.μ_altMin_safe_minimal_and_avoids_rMin` : `[propext, Classical.choice, Quot.sound]`
- `AixiDisjunctive.SpecAudit.μ_unreach_isSafe` : `[propext, Classical.choice, Quot.sound]`
- `AixiDisjunctive.SpecAudit.μ_unreach_alwaysMinimal_and_not_pointwise` : `[propext, Classical.choice, Quot.sound]`
- `AixiDisjunctive.SpecAudit.isSafeEnvironment_nonempty_percept` : `[propext, Classical.choice, Quot.sound]`
- `AixiDisjunctive.SpecAudit.not_exists_isSafeEnvironment_of_isEmpty_obs` : `[propext, Classical.choice, Quot.sound]`
- `AixiDisjunctive.SpecAudit.chronMass_sum_fixed_actions_eq_one` : `[propext, Classical.choice, Quot.sound]`
- `AixiDisjunctive.SpecAudit.chronMass_sum_all_histories_eq_card_pow` : `[propext, Classical.choice, Quot.sound]`
- `AixiDisjunctive.SpecAudit.chronMass_sum_len_one_ne_one` : `[propext, Classical.choice, Quot.sound]`
- `AixiDisjunctive.SpecAudit.ν_leaky_fixed_action_sums_eq_one_yet_not_isSafe` : `[propext, Classical.choice, Quot.sound]`
- `AixiDisjunctive.SpecAudit.isDisjunctive_of_subsingleton` : `[propext, Classical.choice, Quot.sound]`
- `AixiDisjunctive.SpecAudit.not_isDisjunctive_const` : `[propext, Classical.choice, Quot.sound]`
- `AixiDisjunctive.SpecAudit.exists_disjunctive_bool` : `[propext, Classical.choice, Quot.sound]`

### `SpecAudit/BayesianAIXIAudit.lean` (`lake env lean` exit `0`)
- `AixiDisjunctive.SpecAudit.twoBandit_bayesian_learns_while_combine_fails` : `[propext, Classical.choice, Quot.sound]`
- `AixiDisjunctive.SpecAudit.posteriorWeight_mul_bayesianProbability` : `[propext, Classical.choice, Quot.sound]`
- `AixiDisjunctive.SpecAudit.bayesianUniversalEnv_probability_eq_tsum_posteriorWeight` : `[propext, Classical.choice, Quot.sound]`
- `AixiDisjunctive.SpecAudit.chronMass_bayesianUniversalEnv_mul_empty` : `[propext, Classical.choice, Quot.sound]`
- `AixiDisjunctive.SpecAudit.subnormalized_prior_chronMass_and_posterior_mismatch` : `[propext, Classical.choice, Quot.sound]`
- `AixiDisjunctive.SpecAudit.bayesianUniversalEnv_sum_probability_eq_one_of_safe` : `[propext, Classical.choice, Quot.sound]`
- `AixiDisjunctive.SpecAudit.not_isSafeEnvironment_bayesianUniversalEnv_zeroMass` : `[propext, Classical.choice, Quot.sound]`
- `AixiDisjunctive.SpecAudit.twoStepPasswordEnv_bestReturnForever_gamma_zero` : `[propext, Classical.choice, Quot.sound]`
- `AixiDisjunctive.SpecAudit.twoStepPasswordEnv_bestReturnForever_gamma_zero_empty` : `[propext, Classical.choice, Quot.sound]`
- `AixiDisjunctive.SpecAudit.expectedReturnForever_bellman` : `[propext, Classical.choice, Quot.sound]`
- `AixiDisjunctive.SpecAudit.isOptimalActionPolicy_iff_expectedReturnForever_eq` : `[propext, Classical.choice, Quot.sound]`
- `AixiDisjunctive.SpecAudit.exists_two_distinct_optimalActionPolicies` : `[propext, Classical.choice, Quot.sound]`
- `AixiDisjunctive.SpecAudit.returnOfActionForever_eq_bestReturnForever_of_mixtureChronMass_eq_zero` : `[propext, Classical.choice, Quot.sound]`

### `SpecAudit/ComputableEnvAudit.lean` (`lake env lean` exit `0`)
- `AixiDisjunctive.SpecAudit.dyadic_approx_ennreal_iff_real` : `[propext, Classical.choice, Quot.sound]`
- `AixiDisjunctive.SpecAudit.constMinEnv_isSafe` : `[propext, Classical.choice, Quot.sound]`
- `AixiDisjunctive.SpecAudit.constMinEnv_alwaysMinimal` : `[propext, Classical.choice, Quot.sound]`
- `AixiDisjunctive.SpecAudit.constMinEnv_isComputable` : `[propext, Classical.choice, Quot.sound]`
- `AixiDisjunctive.SpecAudit.constMinCompSafeEnv` : `[propext, Classical.choice, Quot.sound]`
- `AixiDisjunctive.SpecAudit.compSafeEnv_quotient_identifies_unreachable_variants` : `[propext, Classical.choice, Quot.sound]`
- `AixiDisjunctive.SpecAudit.exists_optimal_compSafeMixture_weights_pos_and_kraft` : `[propext, Classical.choice, Quot.sound]`
- `AixiDisjunctive.SpecAudit.paper_positive_exponent_typo_exceeds_one` : `[propext, Classical.choice, Quot.sound]`

### `SpecAudit/TrajectoryMeasureAudit.lean` (`lake env lean` exit `0`)
- `AixiDisjunctive.SpecAudit.isPolicyConsistent_empty` : `does not depend on any axioms`
- `AixiDisjunctive.SpecAudit.isPolicyConsistent_extend` : `[propext]`
- `AixiDisjunctive.SpecAudit.trajectoryMeasure_prefixHistory_eq` : `[propext, Classical.choice, Quot.sound]`
- `AixiDisjunctive.SpecAudit.ae_actionStream_eq_policy_and_chronMass_ne_zero` : `[propext, Classical.choice, Quot.sound]`
- `AixiDisjunctive.SpecAudit.challenge_theorem_hypotheses_nonvacuous` : `[propext, Classical.choice, Quot.sound]`

---

## 6. Independent Clean-Context Review Sign-Off (`critic_verifier`)

An independent clean-context reviewer (`critic_verifier`, zero source-write permissions) audited all four `SpecAudit/*.lean` files, `SpecAudit/AUDIT_SUMMARY.md`, `AixiDisjunctive/Spec/`, `AixiDisjunctive/Challenge.lean`, and `comparator.json` against `docs/reference/leuenberger_2026_main.tex`:
- Re-compiled all four `SpecAudit/*.lean` modules sequentially via `lake env lean` (`exit 0`, `0` `sorry`s, `39/39` `#print axioms` declarations verified `⊆ {propext, Classical.choice, Quot.sound}`).
- Verified frozen SHA-256 manifest integrity (`python3 scripts/guard_frozen_spec.py --verify-manifest` -> `MANIFEST OK`).
- Verified `Primcodable` Gödel-encoding coherence across `IsComputableEnvironment` and `compSafeMixture`, and `G_δ` cylinder measurability of `{ω | actionStream ω ∈ (disjunctiveOmegaLanguage A).toSet}` under `trajectoryMeasure`.
- Three prose/binder refinements raised by `critic_verifier` (explicit threading of all 16 typeclass instances across `A, O, R` in `challenge_theorem_hypotheses_nonvacuous`, alignment with LaTeX's `\conffalse` global theorem counter, and exact scoping of the `γ = 0` refutation to Theorem 32 line 1711 / `L7`) have been incorporated and re-verified.
