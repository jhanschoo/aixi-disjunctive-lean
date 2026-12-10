# Formalization Walkthrough & Paper Companion Guide

**Target Paper:** Gabriel Leuenberger (2026), *Behavioral Entropy, Tempered Self-AIXI, Valence* (`docs/reference/leuenberger_2026_main.tex`, primarily Section 4.1 and Section 5, lines 807–1728).  
**Formal Target:** `AixiDisjunctive.aixi_minimal_reward_disjunctive_ae` (`AixiDisjunctive/Challenge.lean:28–48`, proved in `AixiDisjunctive/Solution.lean:20–159`).  
**Toolchain & Verification:** Lean 4 (`v4.35.0`), Mathlib (`v4.35.0`), `kolmogorov-complexity-lean`, `cslib`, and vendored `uai-lean`, verified with **0 `sorry`s**, **standard Lean axioms only** (`propext`, `Classical.choice`, `Quot.sound`), and accepted by `lake comparator --config comparator.json`.

---

## 1. Executive Overview & Proof Architecture

Section 5 of Leuenberger (2026) establishes a foundational qualitative property of universal Bayesian reinforcement learning under perpetual negative/minimal reward: when death/missing probability mass is excluded by restricting the agent's model class $\mathcal{M}_{\mathrm{comp}}$ to *safe* computable chronological environments (proper probability measures), any optimal policy $\pi^*_\xi$ for $\mathrm{AI}\xi_{\mathrm{comp}}$ with geometric discount $0 < \gamma < 1$ interacting with a safe computable environment $\mu$ that only ever emits minimal reward generates a **disjunctive** infinite action sequence $\mu^{\pi^*_\xi}$-almost surely—every finite action word $\alpha \in \mathcal{A}^*$ eventually occurs as a contiguous block.

### 1.1 Architectural Dependency Graph

```mermaid
flowchart TD
  subgraph Spec["Frozen Specification (AixiDisjunctive/Spec/ & Challenge.lean)"]
    Basic["Spec/Basic.lean<br/>RewardAlphabet, IsSafeEnvironment,<br/>chronMass, AlwaysMinimalReward,<br/>IsDisjunctive, disjunctiveOmegaLanguage"]
    Bayes["Spec/BayesianAIXI.lean<br/>mixtureChronMass, posteriorWeight,<br/>bayesianUniversalEnv, IsOptimalActionPolicy"]
    Comp["Spec/ComputableEnv.lean<br/>IsComputableEnvironmentIndex,<br/>CompSafeEnv quotient, compSafeMixture"]
    Traj["Spec/TrajectoryMeasure.lean<br/>stepPMF, stepKernel,<br/>trajectoryMeasure, prefixHistory, actionStream"]
    Chal["Challenge.lean<br/>aixi_minimal_reward_disjunctive_ae"]
    Basic --> Bayes
    Basic --> Comp
    Basic --> Traj
    Bayes --> Chal
    Comp --> Chal
    Traj --> Chal
  end

  subgraph Proofs["Verified Proof Library (AixiDisjunctive/Proofs/)"]
    TC["TrajectoryCylinder.lean<br/>IsPolicyConsistent,<br/>trajectoryMeasure_prefixHistory_eq"]
    GA["GreedyAttainment.lean<br/>L2: greedy Bellman attainment &<br/>finite-horizon truncation bound"]
    BRLB["BayesianReturnLowerBound.lean<br/>L2b: stepwise Bayes rule &<br/>single-component return bound"]
    BVC["BayesianValueConvergence.lean<br/>L4: sub-prob Pinsker, KL telescoping,<br/>L2 Bellman induction, V*_ξ → 0 a.s."]
    TPP["TruePosteriorPositivity.lean<br/>L5: prefixFiltration, likelihood-ratio<br/>supermartingale, Doob convergence"]
    PC["PasswordComputability.lean<br/>L6: dyadic Partrec closure &<br/>encoded source-list computability"]
    PV["PasswordValue.lean<br/>L7: unlockPolicy & geometric<br/>return lower bound"]
    Traj --> TC
    Bayes --> GA
    Bayes --> BRLB
    TC --> BVC
    GA --> BVC
    TC --> TPP
    Comp --> PC
    Basic --> PV
  end

  subgraph Assembly["Decomposition & Final Solution"]
    Decomp["Decomposition.lean<br/>passwordChronMass, passwordEnv,<br/>L1 (proved inline) + L2–L7"]
    Sol["Solution.lean<br/>aixi_minimal_reward_disjunctive_ae<br/>(0 sorrys, accepted by lake comparator)"]
    GA --> Decomp
    BRLB --> Decomp
    BVC --> Decomp
    TPP --> Decomp
    PC --> Decomp
    PV --> Decomp
    Decomp --> Sol
  end

  subgraph Audit["Independent Verification"]
    SA["SpecAudit/*.lean<br/>39 sanity theorems, counterexamples &<br/>joint non-vacuity witness"]
    LC["lake comparator<br/>(comparator.json)"]
    Spec --> SA
    Chal --> LC
    Sol --> LC
  end
```

### 1.2 Codebase Metrics & Verification Status

| Layer | Files | Lines of Lean | `sorry`s | Axiom Footprint | Role |
| :--- | :--- | :---: | :---: | :--- | :--- |
| **Frozen Spec** | `AixiDisjunctive/Spec/*.lean`, `Challenge.lean` | 873 | 1 *(in `Challenge.lean`)* | `{propext, Classical.choice, Quot.sound}` | Target definitions & challenge statement |
| **Proof Modules** | `AixiDisjunctive/Proofs/*.lean` | 3,091 | **0** | `{propext, Classical.choice, Quot.sound}` | Reusable proofs of cylinder bridge, `L2`, `L2b`, `L4`–`L7` |
| **Decomposition & Solution** | `AixiDisjunctive/{Decomposition,Solution}.lean` | 762 | **0** | `{propext, Classical.choice, Quot.sound}` | `passwordEnv`, `L1`, `L3`, and top-level contradiction assembly |
| **Standalone Wiki Modules** | `wiki/lean/*.lean` | 4,416 | **0** | `{propext, Classical.choice, Quot.sound}` | Self-contained banked milestones verified via `aixi-verifier-mcp` |
| **Adversarial Spec Audit** | `SpecAudit/*.lean` | 1,913 | **0** | `{propext, Classical.choice, Quot.sound}` | Non-vacuity proofs, edge cases, and manuscript bug counterexamples |
| **Total** | **26 Lean modules** | **11,055** | **0** *(outside `Challenge.lean`)* | **Standard Lean axioms only** | Verified by `verify_local.py` & `lake comparator` |

---

## 2. Paper-to-Lean Crosswalk (`leuenberger_2026_main.tex`)

> [!NOTE]
> Under the manuscript's active `\conffalse` switch (`leuenberger_2026_main.tex`, lines 26 and 125–128), `theorem`, `corollary`, `lemma`, and `definition` share a single global counter. Section 4.1 contains items **4–5** and Section 5 (`\section{Rigorous Theorem: AIXI under Minimal Reward will generate a Disjunctive Sequence}`, line 1188) contains items **20–32** (followed by Subsection 5.1 items **33–34**).

| Paper Item & `\label{...}` | Manuscript Lines | Mathematical Content in Manuscript | Corresponding Lean 4 Declarations (`file:lines`) | Formalization Fidelity & Adaptations |
| :--- | :---: | :--- | :--- | :--- |
| **Def. 4** *(safe environments)* | `807–811`, `1319–1321` | Proper environment measure (no missing mass / agent immortality). Manuscript writes $\forall t \sum_{h_{1:t}} \nu(h_{1:t}) = 1$. | `IsSafeEnvironment` (`Spec/Basic.lean:68–69`); `chronMass` (`Spec/Basic.lean:82–83`); `chronMass_sum_fixed_actions_eq_one` (`SpecAudit/BasicAudit.lean`) | Fixes unconditioned history-sum typo ($\sum_{h_{1:t}} \nu(h_{1:t}) = |\mathcal{A}|^t \ne 1$) by requiring $\sum_{e \in E} \nu(e \mid h, a) = 1$ at every `(h, a)`. |
| **Def. 5 & Def. 24** *(universal mixture of safe environments)* | `813–821`, `1318–1328` | $\xi_{\mathrm{safe}} = \xi_{\mathrm{comp}} = \sum_{\nu \in \mathcal{M}_{\mathrm{comp}}} 2^{-K(\nu)} \nu$ over computable proper measures $\mathcal{M}_{\mathrm{comp}}$. | `IsComputableEnvironmentIndex` (`Spec/ComputableEnv.lean:31–35`); `IsComputableEnvironment` (`39–40`); `CompSafeEnv` (`135–136`); `computableEnvComplexity` (`172–173`); `tsum_complexityWeight_compSafeEnv_le_one` (`224–250`); `compSafeMixture` (`253–259`) | Fixes positive-exponent typo $2^{K(\nu)}$ in manuscript lines 818 & 1325 to $2^{-K(\nu)}$, and quotients $\mathcal{M}_{\mathrm{comp}}$ by `chronMass` equality so Kraft's inequality holds (`∑' ν, 2^{-K(ν)} ≤ 1`). |
| **Def. 20** `\label{original value}` | `1204–1216` | Discounted value $V^{\pi\rho}_{k\gamma}(yx_{<k}) = \frac{1}{\Gamma_k} \lim_{m \to \infty} \mathbb{E}^\pi_\rho[\sum_{i=k}^m \gamma_i r_i \mid yx_{<k}]$, $\Gamma_k = \frac{1}{1-\gamma}$. | `UAI.expectedReturn` (`vendor/uai-lean/UAI/Returns/FiniteHorizon.lean`); `UAI.expectedReturnForever` (`vendor/uai-lean/UAI/Returns/InfiniteHorizon.lean`) | `UAI` uses unnormalized geometric discounting ($\sum_{i=0}^\infty \gamma^i r_{k+i} \in [0, (1-\gamma)^{-1}]$), omitting the constant factor $(1-\gamma)$. Since $r_{\min} = 0$ and $1 - \gamma > 0$, scaling preserves $0$, order, argmax, and convergence to $0$. |
| **Lemma 21** `\label{minimal value}` | `1221–1280` | $V^{\pi\rho}_{k\gamma} \ge r_{\min}$, with equality when $\forall t: r_t = r_{\min}$. | `RewardAlphabet` (`Spec/Basic.lean:29–42`); `AlwaysMinimalReward` (`Spec/Basic.lean:130–133`); `L1_expectedReturn_eq_zero` (`Decomposition.lean:406–430`); `L1_minimal_return_eq_zero` (`Decomposition.lean:434–446`) | Positive-affinely normalizes $[r_{\min}, r_{\max}]$ to $[0, 1]$ with `val rMin = 0 < 1 = val rMax` (`rMin_ne_rMax`, `Basic.lean:44–51`). Proves $V^f_\mu(h) = 0$ at every reachable history (`chronMass μ h ≠ 0`). |
| **Def. 22** `\label{w weight posterior update}` | `1284–1296` | Posterior update $w(\nu \mid h_{1:t}) = w(\nu \mid h_{<t}) \frac{\nu(h_t \mid h_{<t})}{\xi(h_t \mid h_{<t})}$ (Hutter 2005, Eq. 3.7). | `mixtureChronMass` (`Spec/BayesianAIXI.lean:118–120`); `posteriorWeight` (`161–163`); `bayesianUniversalEnv` (`167–181`); `tsum_posteriorWeight_eq_one` (`191–197`); `Proofs.posteriorWeight_mul_bayesianProbability` (`Proofs/BayesianReturnLowerBound.lean:25–63`) | Defines $w(i \mid h) = \frac{w_i \nu_i(h)}{\xi(h)}$ and $\xi(e \mid h, a) = \frac{\xi(h \cdot ae)}{\xi(h)}$, guaranteeing both stepwise Bayes' rule and $\sum_i w(i \mid h) = 1$ (including at $h = []$ for subnormalized Kraft priors). |
| **Lemma 23** `\label{linearity}` | `1301–1310` | Linearity $V^{\pi\xi}_{k\gamma} = \sum_{\nu \in \mathcal{M}} w^\nu_k V^{\pi\nu}_{k\gamma}$ (Hutter Thm. 5.31). | `SpecAudit.bayesianUniversalEnv_probability_eq_tsum_posteriorWeight` (`SpecAudit/BayesianAIXIAudit.lean`); single-term domination directly in `L2b` (`Proofs/BayesianReturnLowerBound.lean:109–213`) | Rather than requiring dominated convergence on an infinite `tsum` of infinite-horizon returns, `L2b` proves single-component domination directly at each finite horizon $n$ and passes to $n \to \infty$. |
| **Lemma 25** `\label{xi nu value inequality}` | `1336–1364` | $V^{\pi\xi}_{k\gamma} - r_{\min} \ge w^\nu_k (V^{\pi\nu}_{k\gamma} - r_{\min})$ for any policy $\pi$ and $\nu \in \mathcal{M}_{\mathrm{comp}}$. | `L2b_bayesian_return_lower_bound` (`Decomposition.lean:466–473`), backed by `Proofs.posteriorWeight_mul_expectedReturnForever_le_bayesian` (`Proofs/BayesianReturnLowerBound.lean:194–213`) | With $r_{\min} = 0$, takes the exact form $w(i \mid h) \cdot V^f_{\nu_i}(h) \le V^f_\xi(h)$ for all stationary deterministic policies $f$ and $0 \le \gamma < 1$. |
| **Def. 26** `\label{aixi argmax}` | `1371–1379` | Optimal policy $\pi^*_\rho := \arg\max_\pi V^{\pi\rho}_{k\gamma}$ and optimal value $V^{*\rho}_{k\gamma}$. | `UAI.bestReturnForever`, `UAI.bestActionForever` (`vendor/uai-lean`); `IsOptimalActionPolicy` (`Spec/BayesianAIXI.lean:222–225`); `bayesianAixiAction` (`259–261`); `L2_greedy_attains_bestReturnForever` (`Decomposition.lean:454–461`) | `IsOptimalActionPolicy ν γ f` covers *every* deterministic Bellman-optimal tie-breaking rule (`Q^*_ν(h, f h) = V^*_ν(h)`), and `L2` (`Proofs/GreedyAttainment.lean:97–119`) proves every such policy attains $V^f_\nu = V^*_\nu$. |
| **Thm. 27** `\label{optimal values inequality xi nu my theorem}` | `1386–1458` | Optimal value domination $V^{*\xi}_{k\gamma} - r_{\min} \ge w^\nu_k (V^{*\nu}_{k\gamma} - r_{\min})$. | `L3_optimal_return_lower_bound` (`Decomposition.lean:478–494`) | Proved cleanly in 10 lines by instantiating `f := UAI.bestActionForever (M.env i) γ`, applying `L2` to `M.env i`, `L2b` to `(M, i, f)`, and `UAI.expectedReturnForever_le_bestReturnForever` to `ξ`. |
| **Lemma 28** `\label{xi convergence to minimal value}` | `1462–1487` | If $V^{(\pi^*_\xi)\mu}_{k\gamma} = r_{\min}$, then $\lim_{k\to\infty} V^{*\xi}_{k\gamma} = r_{\min}$ $\mu^{\pi^*_\xi}$-a.s. (via Leike 2016 Cor. 4.20). | `L4_aixi_return_tendsto_zero_ae` (`Decomposition.lean:499–523`), backed by `Proofs.aixi_return_tendsto_zero_ae` (`Proofs/BayesianValueConvergence.lean:967–1043`); `trajectoryMeasure` (`Spec/TrajectoryMeasure.lean:71–80`) | Proved completely from first principles (sub-probability Pinsker + Solomonoff KL telescoping + $L^2$ Bellman horizon induction + `L1` + `L2` truncation), without external citations or axioms. |
| **Lemma 29** `\label{nu convergence to minimal value}` | `1492–1550` | If $V^{*\xi}_{k\gamma} \to r_{\min}$ and $\lim_{t\to\infty} w^\nu_t > 0$, then $V^{*\nu}_{k\gamma} \to r_{\min}$. | Inlined directly as finite-time lower bound `h_lower : ∀ t, δ ≤ bestReturnForever ξ γ (prefixHistory ω t)` + `ge_of_tendsto` (`Solution.lean:76–159`) | Bypassed as a separate lemma because $\lim_{t\to\infty} w^\nu_t$ need not exist in general (only $\inf_t w^\nu_t \ge c > 0$ is needed and proved), and the manuscript proof had a free variable $k$ outside $\lim_{k\to\infty}$ (lines 1533–1545). |
| **Lemma 30** `\label{nonzero weights}` | `1556–1594` | If $\nu$ agrees with $\mu$ along a trajectory, $w(\nu \mid h_{<t}) \ge c > 0$ for all $t$ (since $w(\mu \mid h_{<t})$ stays bounded away from $0$ a.s. and $w(\nu \mid h_{<t})/w(\mu \mid h_{<t})$ is constant). | `L5_true_env_posterior_pos_ae` (`Decomposition.lean:528–547`), backed by `Proofs.true_env_posterior_pos_ae` (`Proofs/TruePosteriorPositivity.lean:451–475`); ratio transfer `h_post_nu_lower` (`Solution.lean:80–101`) | `L5` proves $\forall^{\mathrm{m}} \omega, \exists c_\mu > 0, \forall t, c_\mu \le w(\mu \mid h_{<t})$ via Doob's convergence theorem on the likelihood-ratio supermartingale $\xi(h_{<t})/\mu(h_{<t})$. `Solution.lean:91–101` transfers this to $w(\nu_\mu^\alpha \mid h_{<t}) \ge w(\nu_\mu^\alpha) \cdot c_\mu > 0$. |
| **Lemma 31** `\label{pasword environments}` | `1599–1633` | Password-protected environment $\nu_\mu^\alpha$ matching $\mu$ on observations, returning $r_{\min}$ before action string $\alpha$ occurs and $r_{\max}$ from $\tau$ onward, with $\nu_\mu^\alpha \in \mathcal{M}_{\mathrm{comp}}$. | `passwordChronMassAux`, `passwordChronMass` (`Decomposition.lean:61–80`); `passwordEnv` (`188–217`); `passwordSourceListAux` (`249–261`); `chronMass_passwordEnv_eq_sourceList_sum` (`315–321`); `passwordEnv_isSafe` (`324–342`); `L6_password_env_valid_and_agrees` (`557–585`, via `Proofs/PasswordComputability.lean`); `L7_password_env_bestReturn_pos` (`589–598`, via `Proofs/PasswordValue.lean`) | Constructed via chronological prefix marginalization so `chronMass (passwordEnv μ α)` depends *only* on `chronMass μ` (avoiding uncomputable conditioning on $\mu$-null post-unlock histories). `L7` gives the exact unnormalized value floor $\gamma^{|\alpha|-1}/(1-\gamma) > 0$ for $\gamma \in (0, 1)$. |
| **Thm. 32** `\label{disjunctive sequence}` | `1645–1718` | **Main Theorem:** Under safe computable $\mu$ with $\forall t: r_t = r_{\min}$, $\mathrm{AI}\xi_{\mathrm{comp}}$'s action sequence $a_{1:\infty}$ is disjunctive $\mu^{\pi^*_\xi}$-almost surely. | `IsDisjunctive`, `disjunctiveOmegaLanguage` (`Spec/Basic.lean:149–158`); `aixi_minimal_reward_disjunctive_ae` (`Challenge.lean:28–48` & `Solution.lean:20–159`) | Adds the omitted necessary hypotheses `0 < γ`, `[Nontrivial A]`, and `[Nonempty O]`, and proves the full measure-theoretic almost-sure statement for every deterministic Bellman-optimal policy $\pi$. |

*(Note: Subsection 5.1's policy-switching remarks, Lemmas 33–34 on lines 1733–1818, are outside the benchmark target `Challenge.lean`, which specifically formalizes Theorem 32.)*

---

## 3. Five Pivotal Formalization Design Choices

Translating informal AIXI proofs into Lean 4 exposes subtle interactions between computability theory (`Nat.Partrec.Code`), measure theory (`ProbabilityTheory.Kernel.trajMeasure`), and zero-probability conditioning. Five architectural choices in `AixiDisjunctive` were critical to making both the specification sound and the proof tractable.

### 3.1 Chronological Marginalization in `passwordEnv` (Solving Zero-Mass & Post-Unlock Uncomputability)

In Lemma 31 (`leuenberger_2026_main.tex`, lines 1607–1617), the manuscript defines the password-protected environment $\nu_\mu^\alpha$ by setting $r_t = r_{\min}$ for $t < \tau$, $r_t = r_{\max}$ for $t \ge \tau$ (where $\tau$ is the first step completing contiguous action block $\alpha$), and writing:

$$
\forall t:\quad \nu_\mu^\alpha(o_t \mid h_{<t}) := \mu(o_t \mid h_{<t}).
$$

Taken literally as a pointwise one-step conditional kernel formula, this definition suffers from **two mathematical obstructions**:

1. **Post-unlock conditioning on $\mu$-zero-mass histories:** At step $t = \tau$, $\nu_\mu^\alpha$ emits percept $(o_\tau, r_{\max})$ with positive probability. At the very next step $t = \tau + 1$, the interaction history $h_{<\tau+1}$ now contains $r_{\max}$! Because $\mu$ satisfies `AlwaysMinimalReward μ`, `chronMass μ h_{<τ+1} = 0`. Thus:
   - $\mu$'s conditional probability $\mu(o_{\tau+1} \mid h_{<\tau+1})$ is evaluated on an *unreachable* $\mu$-null history where `chronMass μ` carries zero information;
   - `IsComputableEnvironment μ` only provides dyadic rational approximations to `chronMass μ` (`Spec/ComputableEnv.lean:31–40`), so an adversarial representative `μ` can encode an uncomputable (e.g., halting-problem) transition distribution on `chronMass = 0` histories without affecting `chronMass μ`!
2. **Pre-unlock division by arbitrarily small or zero prefix mass:** Even before unlock, computing conditional probabilities $\mu(e \mid h, a) = \mu(h \cdot ae)/\mu(h)$ from dyadic approximations to $\mu(h)$ fails whenever $\mu(h) = 0$ (which is undecidable from $\pm 2^{-s}$ dyadic approximations).

**The Lean Solution (`Decomposition.lean:61–322`):**  
Instead of conditioning $\mu$ on the *modified* reward history $h$, `passwordChronMassAux μ α acc rest` (`Decomposition.lean:61–75`) tracks the accumulated *source* history `acc` under $\mu$ itself:
- **Before $\alpha$ appears** in `acc.map Prod.fst ++ [a]`: it steps `acc` by `(a, (o, r))` with weight `μ.probability acc a (o, r)`.
- **Once $\alpha$ appears** in `acc.map Prod.fst ++ [a]`: it assigns $0$ if $r \ne r_{\max}$, and if $r = r_{\max}$ it **sums over all source reward symbols $r' \in R$**, stepping the source history `acc` along `acc.extend a (o, r')` with weight `μ.probability acc a (o, r')`:

```lean
noncomputable def passwordChronMassAux {A O R : Type*} [Fintype O] [Fintype R] [RewardAlphabet R]
    (μ : UAI.Environment A (O × R)) (α : List A)
    (acc : UAI.History A (O × R)) : UAI.History A (O × R) → ℝ≥0∞
  | [] => 1
  | (a, (o, r)) :: rest => by
      classical
      exact if α <:+: (acc.map Prod.fst ++ [a]) then
        if r = RewardAlphabet.rMax then
          ∑ r' : R, μ.probability acc a (o, r') *
            passwordChronMassAux μ α (acc.extend a (o, r')) rest
        else 0
      else
        μ.probability acc a (o, r) *
          passwordChronMassAux μ α (acc.extend a (o, r)) rest
```

Expanding this recursion via `passwordSourceListAux` (`Decomposition.lean:249–261`) yields the key structural identity `chronMass_passwordEnv_eq_sourceList_sum` (`Decomposition.lean:315–321`):

$$
\nu_\mu^\alpha(h) = \sum_{h' \in \mathrm{passwordSourceList}(\alpha, h)} \mu(h').
$$

This single equation delivers three decisive payoffs:
1. **Pure `chronMass` extensionality & computability (`L6`):** $\nu_\mu^\alpha(h)$ is a finite sum of at most $|R|^{|h|}$ values of `chronMass μ h'` over a primitive-recursively enumerated list of source histories—no division and zero dependence on $\mu$'s behavior on $\mu$-null branches!
2. **Exact safety preservation:** Summing over all $(o, r) \in O \times R$ preserves total mass `1` at every step (`passwordEnv_isSafe`, `Decomposition.lean:324–342`), while concentrating $100\%$ of post-unlock mass on $r = r_{\max}$ (`passwordEnv_probability_eq_zero_of_infix_ne_rMax`, `Decomposition.lean:387–399`).
3. **Exact pre-unlock agreement:** Whenever $\alpha$ is not an infix of `h`'s action sequence, `passwordSourceListAux` collapses to the singleton `[h]` (`Proofs.sourceList_eq_singleton_of_not_infix`, `Proofs/PasswordComputability.lean:609–648`), giving $\nu_\mu^\alpha(h) = \mu(h)$ immediately!

### 3.2 Extensional Chronological Quotient `CompSafeEnv` for Kraft Injectivity

In `vendor/uai-lean`, an environment `ν : UAI.Environment A E` is a total function `History A E → A → E → ℝ≥0∞`. If two safe computable environments $\nu_1 \ne \nu_2$ differ only in their conditional probabilities after an unreachable history $h_0$ (`chronMass ν₁ h₀ = 0`), then `chronMass ν₁ = chronMass ν₂` everywhere (`SpecAudit/ComputableEnvAudit.lean:compSafeEnv_quotient_identifies_unreachable_variants`). Consequently, *every* Turing machine index `c : ℕ` approximating `chronMass ν₁` is simultaneously a valid index for `ν₂` (`IsComputableEnvironmentIndex.congr`, `Spec/ComputableEnv.lean:43–46`).

If the universal mixture summed over the raw subtype `CompSafeEnvRaw A E`, infinitely many distinct `UAI.Environment` records would share the same minimal program index `c`, causing the prior weight sum $\sum_\nu 2^{-K(\nu)}$ to diverge to $+\infty$!

`Spec/ComputableEnv.lean:128–169` resolves this by defining `CompSafeEnv A E` as the quotient of `CompSafeEnvRaw A E` by `chronMass` equality (`compSafeEnvSetoid`). By `IsComputableEnvironmentIndex.chronMass_eq` (`Spec/ComputableEnv.lean:75–114`), a computable index `c` uniquely determines `chronMass`, so choosing a complexity-minimizing index `idx : CompSafeEnv A E → ℕ` yields an **injective** map (`hinj : Function.Injective idx`, `Spec/ComputableEnv.lean:229–235`), reducing Kraft's inequality directly to `Kolmogorov.KP_kraft_sum_le_one`:

$$
\sum_{[\nu] \in \mathrm{CompSafeEnv}\ A\ E} 2^{-K([\nu])} \;\le\; \sum_{c \in \mathbb{N}} 2^{-K_P(c)} \;\le\; 1.
$$

Meanwhile, the chronological extensionality suite in `Spec/BayesianAIXI.lean:38–110` (`probability_eq_of_chronMass_eq`, `expectedReturn_eq_of_chronMass_eq`, `bestReturnForever_eq_of_chronMass_eq`) proves that choosing a canonical representative `q.env` (`Quotient.out`) never alters expected or optimal returns at any reachable history.

### 3.3 Chronological Bayesian Updating (`bayesianUniversalEnv`) vs. Static One-Step Mixing

In `vendor/uai-lean/UAI/UniversalPrior/Mixtures.lean`, `UAI.WeightedMixture.combine` defines a mixture environment by $\sum_i w_i \, \nu_i(e \mid h, a)$ with *static* weights $w_i$ independent of history $h$—a convex combination of one-step kernels that never updates beliefs (`SpecAudit/BayesianAIXIAudit.lean:twoBandit_bayesian_learns_while_combine_fails`).

`Spec/BayesianAIXI.lean:118–189` instead constructs `bayesianUniversalEnv M` from chronological mixture mass:

$$
\xi(h) := \texttt{mixtureChronMass } M\ h = \sum_{i} w_i \, \nu_i(h), \qquad
\xi(e \mid h, a) := \begin{cases} 0 & \text{if } \xi(h) = 0, \\ \dfrac{\xi(h \cdot ae)}{\xi(h)} & \text{if } \xi(h) \ne 0. \end{cases}
$$

Defining `posteriorWeight M i h := (M.weight i * chronMass (M.env i) h) / mixtureChronMass M h` (`Spec/BayesianAIXI.lean:161–163`) gives:
- **Normalized posteriors at every reachable history (including $h = []$):** $\sum_i w(i \mid h) = 1$ whenever $\xi(h) \ne 0$ (`tsum_posteriorWeight_eq_one`, `Spec/BayesianAIXI.lean:191–197`), resolving the manuscript's tension between subnormalized Solomonoff priors $\sum_\nu 2^{-K(\nu)} < 1$ and $\sum_\nu w^\nu_k = 1$ (`Lemma 25`, line 1346).
- **Exact multiplicative Bayes' rule:** $w(i \mid h \cdot ae) \, \xi(e \mid h, a) = w(i \mid h) \, \nu_i(e \mid h, a)$ even when $\xi(h \cdot ae) = 0$ (`Proofs.posteriorWeight_mul_bayesianProbability`, `Proofs/BayesianReturnLowerBound.lean:25–63`).

### 3.4 Prefix-Projection Filtration & Ionescu–Tulcea Cylinder Alignment

Mathlib's `ProbabilityTheory.Kernel.trajMeasure` constructs the infinite trajectory measure on $\prod_{n : \mathbb{N}} X_n$ from an initial distribution $\mu_0$ on $X_0$ and a family of Markov kernels $\kappa_n : (\prod_{i \in \mathrm{Iic}\, n} X_i) \leadsto X_{n+1}$. Notice the index shift:
- `Preorder.frestrictLe n ω` restricts $\omega : \mathbb{N} \to A \times E$ to `Finset.Iic n = {0, …, n}`, which has **$n + 1$ steps** (so at $n = 0$ it already records the first interaction pair $(a_0, e_0)$!).
- By contrast, AIXI's history at step $t$, `prefixHistory ω t := List.ofFn (fun i : Fin t => ω i.val)` (`Spec/TrajectoryMeasure.lean:95–96`), has **$t$ steps** (empty list `[]` at $t = 0$).

Two clean abstractions isolate all downstream proofs from `Finset.Iic` index arithmetic:
1. **`trajectoryMeasure_prefixHistory_eq` (`Proofs/TrajectoryCylinder.lean:108–244`):** Proves by `List.reverseRecOn` (handling lengths $0$, $1$, and $n + 2$ via `map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure`) that for *every* finite history $h$ of any length $t \ge 0$:
   $$
   \mu^f\big(\{\omega \mid \texttt{prefixHistory } \omega\ |h| = h\}\big) = \begin{cases} \texttt{chronMass } \mu\ h & \text{if } \texttt{IsPolicyConsistent } f\ h, \\ 0 & \text{otherwise.} \end{cases}
   $$
2. **`prefixFiltration` (`Proofs/TruePosteriorPositivity.lean:35–57`):** Defines the discrete filtration $\mathcal{F}_t := \mathrm{comap}(\texttt{prefixProj } t)$ via `prefixProj t ω : Fin t → A × E := fun k => ω k.1`. Because `Fin t → A × E` is finite, every $\mathcal{F}_t$-measurable event decomposes as a finite disjoint union of cylinder atoms $\{\omega \mid \texttt{prefixProj } t\ \omega = \sigma\} = \{\omega \mid \texttt{prefixHistory } \omega\ t = \mathrm{List.ofFn}\ \sigma\}$, turning martingale set-integral verification into finite-sum algebra!

### 3.5 Tie-Breaker-Agnostic Optimality & Non-Injective `RewardAlphabet`

- **All optimal tie-breakers covered:** When multiple actions tie for $\max_{a \in A} Q^*_\xi(h, a)$, `UAI.bestActionForever` picks one arbitrarily via `Classical.choose`. Rather than proving the theorem only for that non-constructive choice, `Challenge.lean:43–45` quantifies over *every* deterministic policy $\pi : \mathrm{History}\ A\ (O \times R) \to A$ satisfying `IsOptimalActionPolicy ξ γ π` (`∀ h, Q^*_ξ(h, π h) = V^*_ξ(h)`).
- **Numerical minimal reward (`AlwaysMinimalReward`):** `RewardAlphabet R` (`Spec/Basic.lean:29–42`) allows richer finite reward alphabets than `{0, 1}`—including multiple distinct symbols of value $0$ or interior values in $(0, 1)$. Formulating `AlwaysMinimalReward μ` via `RewardAlphabet.val r ≠ 0 → chronMass μ (h.extend a (o, r)) = 0` (`Spec/Basic.lean:130–133`) ensures invariance on `CompSafeEnv` equivalence classes and compatibility with multi-symbol zero rewards (`SpecAudit/BasicAudit.lean:μ_altMin_safe_minimal_and_avoids_rMin`).

---

## 4. Step-by-Step Proof Walkthrough (`L1`–`L7` & Final Assembly)

`AixiDisjunctive/Decomposition.lean` decomposes the main theorem into seven modular lemmas across **Track A** (measure theory, Bellman optimality, martingales, and Bayesian value convergence: `L1`–`L5`) and **Track B** (Partrec computability and password-environment value bounds: `L6`–`L7`), assembled in `AixiDisjunctive/Solution.lean`.

### 4.1 `L1`: Zero Value of Minimal-Reward Environments (`Decomposition.lean:406–447`)

- **Declarations:** `L1_expectedReturn_eq_zero` (`406–430`) and `L1_minimal_return_eq_zero` (`434–446`).
- **Statement:** Under `AlwaysMinimalReward μ`, for every stationary policy $f$, discount $\gamma$, horizon $n \in \mathbb{N}$, and reachable history $h$ (`chronMass μ h ≠ 0`), `UAI.expectedReturn μ γ (Policy.ofStationary f) n h = 0`, and hence `UAI.expectedReturnForever μ γ f h = 0`.
- **Proof Idea:** Induction on horizon $n$. At step $n + 1$, in the Bellman sum over $(o, r) \in O \times R$, any transition with $\mu(o, r \mid h, f(h)) = 0$ vanishes immediately; any transition with $\mu(o, r \mid h, f(h)) \ne 0$ extends $h$ to a reachable history $h' = h \cdot (f(h), (o, r))$ with `chronMass μ h' ≠ 0`, forcing `RewardAlphabet.val r = 0` by `AlwaysMinimalReward` and `expectedReturn ... n h' = 0` by the inductive hypothesis. Taking `ciSup_const` gives `expectedReturnForever = 0`.

### 4.2 `L2`: Greedy Policy Attainment & Truncation Error (`Proofs/GreedyAttainment.lean:20–119`)

- **Declarations:** `Proofs.bestReturnForever_le_expectedReturn_add_error` (`20–93`), `Proofs.expectedReturnForever_eq_bestReturnForever_of_isOptimalActionPolicy` (`97–119`), wired as `L2_greedy_attains_bestReturnForever` (`Decomposition.lean:454–461`).
- **Role:** `vendor/uai-lean` defines $V^*_\nu(h) = \sup_n V^*_{\nu,n}(h)$ (`bestReturnForever`) and proves the one-step Bellman equation $V^*_\nu(h) = \max_a Q^*_\nu(h, a)$, **but never proves** that playing a stationary greedy policy $f$ (`Q^*_ν(h, f h) = V^*_ν(h)`) actually achieves infinite-horizon return $V^f_\nu(h) = V^*_\nu(h)$!
- **Proof Idea:** First establish the quantitative $n$-step horizon truncation bound (`bestReturnForever_le_expectedReturn_add_error`):
  $$
  V^*_\nu(h) \;\le\; V^f_{\nu, n}(h) + \gamma^n \cdot \frac{1}{1 - \gamma}.
  $$
  For $n = 0$, $V^*_\nu(h) \le (1 - \gamma)^{-1}$ (`UAI.bestReturnForever_le_maxPossible`). For $n + 1$, unfold $V^*_\nu(h) = Q^*_\nu(h, f(h)) = \sum_e \nu(e \mid h, f(h)) [r(e) + \gamma V^*_\nu(h \cdot f(h)e)]$, insert the inductive bound on $V^*_\nu(h \cdot f(h)e)$, and use $\sum_e \nu(e \mid h, f(h)) \le 1$ (valid even for semimeasures like `bayesianUniversalEnv`!). Since $\gamma^n (1-\gamma)^{-1} \to 0$ and $V^f_{\nu, n}(h) \to V^f_\nu(h)$ as $n \to \infty$ for $0 \le \gamma < 1$, passing to the limit yields $V^*_\nu(h) \le V^f_\nu(h) \le V^*_\nu(h)$.
- **Dual Use:** Besides proving `L2`, `bestReturnForever_le_expectedReturn_add_error` is reused directly in `L4` (`Proofs/BayesianValueConvergence.lean:1037–1038`) to bridge finite-horizon value convergence to `bestReturnForever`!

### 4.3 `L2b` & `L3`: Single-Component Bayesian Value Lower Bound (`Proofs/BayesianReturnLowerBound.lean:25–214` & `Decomposition.lean:466–495`)

- **Declarations:** `Proofs.posteriorWeight_mul_expectedReturn_le_bayesian` (`109–190`), `Proofs.posteriorWeight_mul_expectedReturnForever_le_bayesian` (`194–213`), wired as `L2b_bayesian_return_lower_bound` (`Decomposition.lean:466–473`) and `L3_optimal_return_lower_bound` (`Decomposition.lean:478–494`).
- **Proof Idea (`L2b`):** Fix any mixture component $i \in \iota$ and stationary policy $f$. By induction on finite horizon $n$, we show $w(i \mid h) V^f_{\nu_i, n}(h) \le V^f_{\xi, n}(h)$:
  - If $\xi(h) = 0$, then $w(i \mid h) = 0$ and $0 \le V^f_{\xi, n}(h)$ since rewards lie in $[0, 1]$.
  - If $\xi(h) \ne 0$, multiply the $(n+1)$-step Bellman expansion of $V^f_{\nu_i, n+1}(h)$ by $w(i \mid h)$:
    - On the immediate-reward term $r(e) \ge 0$, use $w(i \mid h)\nu_i(e \mid h, a) = w(i \mid h \cdot ae)\xi(e \mid h, a) \le 1 \cdot \xi(e \mid h, a)$ (`posteriorWeight_toReal_mul_probabilityReal_le`, `86–106`).
    - On the continuation term, rewrite $w(i \mid h)\nu_i(e \mid h, f(h)) = \xi(e \mid h, f(h)) \cdot w(i \mid h \cdot f(h)e)$ via stepwise Bayes' rule and apply the inductive hypothesis at $h \cdot f(h)e$!
  Taking $n \to \infty$ via `UAI.tendsto_expectedReturnForever` gives $w(i \mid h) V^f_{\nu_i}(h) \le V^f_\xi(h)$.
- **Proof Idea (`L3`):** Let $f := \texttt{UAI.bestActionForever } (M.\text{env } i)\ \gamma$. Then:
  $$
  w(i \mid h) V^*_{\nu_i}(h) \;\stackrel{\text{L2}}{=}\; w(i \mid h) V^f_{\nu_i}(h) \;\stackrel{\text{L2b}}{\le}\; V^f_\xi(h) \;\le\; V^*_\xi(h).
  $$

### 4.4 `L4`: Almost-Sure Convergence $V^*_\xi(h_{<t}) \to 0$ (`Proofs/BayesianValueConvergence.lean:56–1043`)

`L4` formalizes Leike (2016) Corollary 4.20 specialized to minimal-reward environments (`Lemma 28` of Leuenberger 2026) completely from scratch in four self-contained stages:

1. **Sub-Probability Scalar & Finite-Alphabet Pinsker (`56–175`):**
   Because $\xi(e \mid h, a)$ need only be a sub-probability distribution ($\sum_e q(e) \le 1$, since components or zero-mass branches could in general be subnormalized) while the safe true environment $\mu$ satisfies $\sum_e p(e) = 1$, `sq_sub_div_two_le_kl_term` (`56–133`) proves the exact scalar inequality for $p, q \in [0, 1]$ with $p > 0 \implies q > 0$:
   $$
   \frac{(p - q)^2}{2} \;\le\; p \ln\!\frac{p}{q} + q - p,
   $$
   by differentiating $g(x) = p \ln(p/x) + x - p - \frac{1}{2}(x - p)^2$ on $[q, p]$ or $[p, q]$ (`g'(x) = (x - p)(1 - x)/x`, using `antitoneOn_of_deriv_nonpos` / `monotoneOn_of_deriv_nonneg`). Summing over $e \in E$ (where $\sum_e (q(e) - p(e)) \le 0$) and applying Cauchy–Schwarz yields `sq_l1_sub_le_two_mul_card_mul_kl` (`134–174`):
   $$
   \left(\sum_{e \in E} |q(e) - p(e)|\right)^2 \;\le\; 2 |E| \sum_{e \in E} p(e) \ln\!\frac{p(e)}{q(e)}.
   $$

2. **Level Expectations & Solomonoff KL Telescoping (`200–558`):**
   Define the finite-horizon expectation `levelExp μ π t F` (`200–207`) over policy-consistent histories of length $t$. Using the chain-rule recursion `levelExp_succ` (`224–263`), the cumulative step-KL sum telescopes over $t = 0, \dots, N-1$ to $\mathbb{E}^\pi_\mu[\ln(\mu(h_{<N}) / (\xi(h_{<N}) / \xi(\epsilon)))]$. Since $\mu \in \mathcal{M}_{\mathrm{comp}}$ has strictly positive prior weight $w_0 = 2^{-K([\mu])} > 0$ in `compSafeMixture`, prior domination $w_0 \, \mu(h_{<N}) \le \xi(h_{<N})$ bounds the entire $N$-step sum uniformly for all $N \in \mathbb{N}$ (`sum_levelExp_predDiff_sq_le`, `359–558`):
   $$
   \sum_{t=0}^{N-1} \mathbb{E}^\pi_\mu\!\left[\Big(\sum_{e \in E} |\xi(e \mid h_{<t}, \pi(h_{<t})) - \mu(e \mid h_{<t}, \pi(h_{<t}))|\Big)^2\right] \;\le\; 2 |E| \ln\!\frac{1}{w_0}.
   $$

3. **Root-Free $L^2$ Bellman Horizon Induction (`561–800`):**
   Let $\Delta_m(h) := |V^\pi_{\xi, m}(h) - V^\pi_{\mu, m}(h)|$ (`horizonDiff`, `590–594`). Expanding one Bellman step and separating the transition-kernel discrepancy from the continuation discrepancy gives `horizonDiff_succ_le` (`596–689`):
   $$
   \Delta_{m+1}(h) \;\le\; \left(1 + \frac{\gamma}{1 - \gamma}\right) \sum_{e \in E} |\xi(e \mid h, \pi(h)) - \mu(e \mid h, \pi(h))| \;+\; \gamma \sum_{e \in E} \mu(e \mid h, \pi(h)) \, \Delta_m(h \cdot \pi(h)e).
   $$
   Using $(u + v)^2 \le 2u^2 + 2v^2$ and a root-free algebraic proof of discrete Jensen's inequality $(\sum_i p_i d_i)^2 \le \sum_i p_i d_i^2$ (`sq_sum_mul_le_sum_mul_sq`, `561–588`, proved via $0 \le \sum_{i,j} p_i p_j (d_i - d_j)^2$), induction on $m \in \mathbb{N}$ establishes a finite uniform bound $B_m$ independent of $N$ (`sum_levelExp_horizonDiff_sq_le`, `691–800`):
   $$
   \forall m \in \mathbb{N},\ \exists B_m \in \mathbb{R},\ \forall N \in \mathbb{N}:\quad \sum_{t=0}^{N-1} \mathbb{E}^\pi_\mu\big[\Delta_m(h_{<t})^2\big] \;\le\; B_m.
   $$

4. **Monotone Convergence Bridge & $\varepsilon/2$ Truncation (`804–1043`):**
   By `lintegral_tsum` (Tonelli/monotone convergence on `ℝ≥0∞`) and `trajectoryMeasure_prefixHistory_eq`, $\int^- \sum_{t=0}^\infty \Delta_m(h_{<t}(\omega))^2 \, d\mu^\pi \le B_m < \infty$, so $\sum_{t=0}^\infty \Delta_m(h_{<t}(\omega))^2 < \infty$ and hence $\Delta_m(h_{<t}(\omega)) \to 0$ as $t \to \infty$ $\mu^\pi$-almost surely for *all* $m \in \mathbb{N}$ simultaneously (`ae_all_iff` over countable $m \in \mathbb{N}$, `999–1001`).  
   Finally, along any trajectory $\omega$ in the intersection of this event with `ae_actionStream_eq_policy_and_chronMass_ne_zero`, every prefix $h_{<t}$ is $\mu$-reachable, so $V^\pi_{\mu, m}(h_{<t}) = 0$ by `L1`, meaning $V^\pi_{\xi, m}(h_{<t}) = \Delta_m(h_{<t})$. Given $\varepsilon > 0$, choose $m$ with $\gamma^m (1 - \gamma)^{-1} < \varepsilon/2$ and then $T$ such that $\Delta_m(h_{<t}) < \varepsilon/2$ for all $t \ge T$; by `L2`'s truncation bound (`bestReturnForever_le_expectedReturn_add_error`),
   $$
   0 \;\le\; V^*_\xi(h_{<t}) \;\le\; V^\pi_{\xi, m}(h_{<t}) + \frac{\gamma^m}{1 - \gamma} \;<\; \frac{\varepsilon}{2} + \frac{\varepsilon}{2} \;=\; \varepsilon.
   $$

### 4.5 `L5`: Almost-Sure Positivity of the True Environment's Posterior (`Proofs/TruePosteriorPositivity.lean:93–476`)

- **Declarations:** `likelihoodRatioProcess` (`121–125`), `likelihoodRatioProcess_supermartingale` (`302–332`), `posteriorWeight_pos_ae_of_chronMass_eq` (`333–445`), `true_env_posterior_pos_ae` (`451–475`), wired as `L5_true_env_posterior_pos_ae` (`Decomposition.lean:528–547`).
- **Proof Idea:** To lower-bound $w([\mu] \mid h_{<t}) = \frac{w([\mu]) \, \mu(h_{<t})}{\xi(h_{<t})}$, it suffices to *upper-bound* the inverse likelihood-ratio process:
  $$
  Z_t(\omega) := \begin{cases} \dfrac{\xi(h_{<t}(\omega))}{\mu(h_{<t}(\omega))} & \text{if } h_{<t}(\omega) \text{ is } f\text{-consistent and } \mu(h_{<t}(\omega)) \ne 0, \\[6pt] 0 & \text{otherwise.} \end{cases}
  $$
  1. **Supermartingale verification on cylinder atoms (`setIntegral_atom_succ_le`, `164–301`):** On each $\mathcal{F}_t$-atom $A_\sigma = \{\omega \mid \texttt{prefixProj } t\ \omega = \sigma\}$ (with $h = \mathrm{List.ofFn}\ \sigma$), if $h$ is inconsistent with $f$ or $\mu(h) = 0$, then $\mu^f(A_\sigma) = 0$ and both set integrals vanish. Otherwise $\mu^f(A_\sigma) = \mu(h) > 0$, so $\int_{A_\sigma} Z_t \, d\mu^f = \mu(h) \cdot \frac{\xi(h)}{\mu(h)} = \xi(h)$, while splitting $A_\sigma$ into one-step extensions $h \cdot (f(h), e)$ over $e \in E$ gives:
     $$
     \int_{A_\sigma} Z_{t+1} \, d\mu^f \;=\; \sum_{\substack{e \in E \\ \mu(h \cdot f(h)e) \ne 0}} \mu(h \cdot f(h)e) \cdot \frac{\xi(h \cdot f(h)e)}{\mu(h \cdot f(h)e)} \;\le\; \sum_{e \in E} \xi(h \cdot f(h)e) \;\le\; \xi(h) \;=\; \int_{A_\sigma} Z_t \, d\mu^f,
     $$
     where the last inequality is `sum_mixtureChronMass_extend_le` (`Spec/BayesianAIXI.lean:138–158`). Notice the zero-mass cancellation: dropping terms with $\mu(h \cdot f(h)e) = 0$ only *decreases* the left-hand sum of non-negative quantities!
  2. **Doob Martingale Convergence via Negation (`348–385`):** Since $Z_t \ge 0$ is a supermartingale, $-Z_t$ is a `Submartingale` with uniform $L^1$ bound $\|{-Z_t}\|_1 = \mathbb{E}[Z_t] \le \mathbb{E}[Z_0] = \xi(\epsilon) \le 1$. Mathlib's `Submartingale.exists_ae_tendsto_of_bdd` yields $\mu^f$-almost-sure convergence $Z_t(\omega) \to L(\omega) \in \mathbb{R}$.
  3. **Pathwise Lower Bound (`386–445`):** Every convergent real sequence is bounded above: $Z_t(\omega) \le B(\omega) := (|L(\omega)| + 1) + \sum_{k < N} Z_k(\omega) \ge 1$. On the full-measure event where $\mu(h_{<t}(\omega)) \ne 0$ for all $t$, we obtain for every $t \in \mathbb{N}$:
     $$
     w([\mu] \mid h_{<t}(\omega)) \;=\; \frac{w([\mu])}{\xi(h_{<t}(\omega))/\mu(h_{<t}(\omega))} \;=\; \frac{w([\mu])}{Z_t(\omega)} \;\ge\; \frac{w([\mu])}{B(\omega)} \;=:\; c_\mu(\omega) > 0.
     $$

### 4.6 `L6`: Computability & Pre-Unlock Agreement of `passwordEnv` (`Proofs/PasswordComputability.lean` & `Decomposition.lean:557–585`)

- **Declarations:** `Proofs.isComputableEnvironment_of_sourceList_sum` (`186–331`), `Proofs.computable_of_passwordSourceList_spec` (`589–605`), `Proofs.sourceList_eq_singleton_of_not_infix` (`609–648`), `Proofs.not_infix_prefixHistory_of_actionStream_avoid` (`663–688`), wired as `L6_password_env_valid_and_agrees` (`Decomposition.lean:557–585`).
- **Proof Idea:**
  1. **Encoded Primitive Recursion without Extra Typeclasses (`364–605`):** Notice that `L6` in `Decomposition.lean:558–562` assumes `[Primcodable A] [Primcodable R]` *without* `[DecidableEq A]` or `[DecidableEq R]`. Inside `L6`, decidable equality is synthesized canonically from `Encodable.decidableEqOfEncodable`, and `PasswordComputability.lean` implements infix testing (`isInfixEnc`, `364–412`) and source-list generation (`passwordSourceListEnc`, `429–519`) via structural `Nat.rec` bounded by encoded list length, proving `Primrec` and `Computable` cleanly.
  2. **Dyadic Precision Shifting (`186–331`):** Given a computable code $c_\mu$ approximating $\mu(h')$ within $\pm 2^{-s'}$, summing $L = |\mathrm{sourceFn}(h)|$ approximations accumulates error at most $L \cdot 2^{-s'}$ (`dyadicValue_list_sum_bounds`, `137–180`). Choosing the primitive-recursive precision shift $s' := s + L$ (using $L \le 2^L$, `self_le_two_pow`, `69–75`) and rescaling the summed numerator via integer division `(sum + 2^{L-1}) / 2^L` yields a total partial-recursive function (`Nat.Partrec.Code.exists_code`) approximating $\nu_\mu^\alpha(h)$ within $\pm 2^{-s}$ on both sides!
  3. **Trajectory Avoidance Agreement (`609–688`):** If `actionStream ω` never contains $\alpha$ (`∀ t, ((actionStream ω).drop t).take α.length ≠ α`), then $\alpha$ is never an infix of `(prefixHistory ω t).map Prod.fst`, so `passwordSourceListAux` evaluates to `[prefixHistory ω t]` and $\nu_\mu^\alpha(h_{<t}) = \mu(h_{<t})$ for all $t \in \mathbb{N}$.

### 4.7 `L7`: Strictly Positive Optimal Value of `passwordEnv` (`Proofs/PasswordValue.lean` & `Decomposition.lean:589–599`)

- **Declarations:** `Proofs.unlockPolicy` (`33–39`), `Proofs.expectedReturn_eq_geom_sum_of_infix` (`104–126`), `Proofs.bestReturnForever_ge_of_infix_rMax` (`223–254`), wired as `L7_password_env_bestReturn_pos` (`Decomposition.lean:589–598`).
- **Statement:** For any safe environment $\mu$, non-empty password $\alpha \ne []$, discount $0 < \gamma < 1$, and starting history $h$,
  $$
  \frac{\gamma^{|\alpha| - 1}}{1 - \gamma} \;\le\; V^*_{\nu_\mu^\alpha}(h).
  $$
- **Proof Idea:** From any history $h_0$, define the stationary deterministic policy `unlockPolicy h₀ α` (`33–39`) that types $\alpha[0], \alpha[1], \dots, \alpha[|\alpha|-1]$ at history lengths $|h_0|, \dots, |h_0| + |\alpha| - 1$, regardless of observations, and plays an arbitrary action thereafter.
  - Because $\nu_\mu^\alpha$ is safe (`passwordEnv_isSafe`), probability mass is never lost during the first $|\alpha| - 1$ steps (rewards $\ge 0$).
  - On step $|\alpha|$ (at relative index $|\alpha| - 1$, discounted by $\gamma^{|\alpha| - 1}$), the action prefix `h'.map Prod.fst ++ [unlockPolicy h₀ α h']` ends with $\alpha$, unlocking `passwordEnv_probability_eq_zero_of_infix_ne_rMax`: from that step onward, every reachable percept has $r = r_{\max}$ (`val rMax = 1`) with probability $1$!
  - Thus for every post-unlock horizon $d \in \mathbb{N}$, the $(|\alpha| - 1 + d)$-step expected return under `unlockPolicy h₀ α` is at least $\gamma^{|\alpha| - 1} \sum_{i=0}^{d-1} \gamma^i$ (`expectedReturn_unlockPolicy_ge`, `127–218`). Passing to $d \to \infty$ gives $\gamma^{|\alpha| - 1}/(1 - \gamma) \le V^{\mathrm{unlock}}_{\nu_\mu^\alpha}(h_0) \le V^*_{\nu_\mu^\alpha}(h_0)$, which is strictly positive because $\gamma > 0$, $\gamma < 1$, and $|\alpha| \ge 1$.

### 4.8 Final Contradiction Assembly (`Solution.lean:20–159`)

`AixiDisjunctive.aixi_minimal_reward_disjunctive_ae` (`Solution.lean:20–159`) combines `L3`–`L7` into a direct measure-theoretic proof by contradiction:

1. **Intersect Full-Measure Events (`44–47`):** By `L4` and `L5`, $\mu^\pi$-almost every trajectory $\omega$ simultaneously satisfies:
   - $V^*_\xi(h_{<t}(\omega)) \to 0$ as $t \to \infty$ (`hω_ret`), and
   - there exists $c_\mu > 0$ such that $\forall t \in \mathbb{N},\ c_\mu \le w([\mu] \mid h_{<t}(\omega))$ (`hcμ_bound`).
2. **Assume Non-Disjunctiveness (`48–56`):** Fix such an $\omega$ and suppose for contradiction that `actionStream ω` omits some finite word $\alpha : \mathrm{List}\ A$. Note $\alpha \ne []$ since `((actionStream ω).drop 0).take 0 = []` trivially.
3. **Construct the Counterfactual Password Class (`57–75`):** Let $\nu_{\mathrm{Comp}} := \texttt{CompSafeEnv.mk } (\texttt{passwordEnv } \mu\ \alpha)\ h_{\nu,\mathrm{safe}}\ h_{\nu,\mathrm{comp}}$ using `L6` and `passwordEnv_isSafe`. Since $U$ is an optimal prefix conditional decompressor (`computableEnvComplexity_ne_top`), its prior weight $w(\nu_{\mathrm{Comp}}) = 2^{-K(\nu_{\mathrm{Comp}})}$ satisfies $0 < w(\nu_{\mathrm{Comp}}) \le 1$. Define the time-independent constant:
   $$
   \delta \;:=\; w(\nu_{\mathrm{Comp}}) \cdot c_\mu \cdot \frac{\gamma^{|\alpha| - 1}}{1 - \gamma} \;>\; 0.
   $$
4. **Uniform Posterior & Value Floor for All $t \in \mathbb{N}$ (`76–158`):** At every time $t$, let $h = h_{<t}(\omega)$. Because $\alpha$ never occurs in `actionStream ω`, `L6` gives $\nu_\mu^\alpha(h) = \mu(h)$. Using $w([\mu]) \le 1$, we transfer `L5`'s lower bound from $[\mu]$ to $\nu_{\mathrm{Comp}}$ (`83–101`):
   $$
   w(\nu_{\mathrm{Comp}} \mid h) \;=\; \frac{w(\nu_{\mathrm{Comp}}) \, \nu_\mu^\alpha(h)}{\xi(h)} \;=\; w(\nu_{\mathrm{Comp}}) \cdot \frac{\mu(h)}{\xi(h)} \;\ge\; w(\nu_{\mathrm{Comp}}) \cdot \frac{w([\mu]) \, \mu(h)}{\xi(h)} \;=\; w(\nu_{\mathrm{Comp}}) \cdot w([\mu] \mid h) \;\ge\; w(\nu_{\mathrm{Comp}}) \cdot c_\mu.
   $$
   Applying chronological extensionality `bestReturnForever_eq_of_chronMass_eq` (`141–144`), `L7` (`145`), and `L3` (`146–157`) yields:
   $$
   \forall t \in \mathbb{N}:\quad \delta \;=\; w(\nu_{\mathrm{Comp}}) \cdot c_\mu \cdot \frac{\gamma^{|\alpha| - 1}}{1 - \gamma} \;\le\; w(\nu_{\mathrm{Comp}} \mid h_{<t}(\omega)) \cdot V^*_{\nu_\mu^\alpha}(h_{<t}(\omega)) \;\le\; V^*_\xi(h_{<t}(\omega)).
   $$
5. **Contradiction (`158–159`):** Since $V^*_\xi(h_{<t}(\omega)) \to 0$ and $V^*_\xi(h_{<t}(\omega)) \ge \delta$ for all $t$, `ge_of_tendsto` gives $\delta \le 0$, contradicting $\delta > 0$ (`linarith`). $\blacksquare$

---

## 5. Manuscript Bugs, Typos & Edge Cases Repaired by the Formalization

During the adversarial specification audit (`SpecAudit/`), every divergence between `AixiDisjunctive/Spec/` and literal formulas in `docs/reference/leuenberger_2026_main.tex` was formally tested and linked to a compiled Lean theorem or counterexample (see `SpecAudit/AUDIT_SUMMARY.md` for full details):

1. **Missing $\gamma > 0$ Hypothesis & False Counterfactual Limit in Theorem 32 (`leuenberger_2026_main.tex`, lines 1645–1654 & 1711):**
   - *Manuscript bug:* Theorem 32 omits $\gamma > 0$, and line 1711 asserts $\lim_{k\to\infty} V^{*\nu_\mu^\alpha}_{k\gamma} = r_{\max}$ along a trajectory avoiding $\alpha$. In fact, for $|\alpha| \ge 2$ (e.g., $\alpha = [\mathtt{true}, \mathtt{true}]$), typing $\alpha$ from a $\mathtt{false}^k$ prefix incurs $|\alpha| - 1 \ge 1$ steps of $r_{\min} = 0$ before $r_{\max} = 1$ unlocks, so normalized $V^{*\nu_\mu^\alpha}_{k\gamma} = \gamma^{|\alpha|-1} r_{\max}$ (unnormalized $\gamma^{|\alpha|-1}/(1 - \gamma)$). When $\gamma = 0$, a myopic agent cannot see past step $1$ of a 2-step password, giving $V^{*\nu_\mu^\alpha}_{k,0} = 0 = r_{\min}$ everywhere and collapsing the contradiction!
   - *Lean Counterexample & Fix:* Refuted at $\gamma = 0$ by `SpecAudit.twoStepPasswordEnv_bestReturnForever_gamma_zero` (`SpecAudit/BayesianAIXIAudit.lean`); fixed by `(hγ0 : 0 < γ)` in `Challenge.lean:42` and the exact $\gamma^{|\alpha|-1}/(1 - \gamma)$ bound in `L7`.
2. **Positive Complexity-Weight Exponent Typo $2^{K(\nu)}$ (`leuenberger_2026_main.tex`, Def. 5 line 818 & Def. 24 line 1325):**
   - *Manuscript typo:* Writes $\sum_{\nu \in \mathcal{M}_{\mathrm{comp}}} \nu \cdot 2^{K(\nu)}$ instead of $2^{-K(\nu)}$.
   - *Lean Refutation & Fix:* `SpecAudit.paper_positive_exponent_typo_exceeds_one` (`SpecAudit/ComputableEnvAudit.lean`); fixed via `Kolmogorov.complexityWeight` ($2^{-K(\nu)}$) in `Spec/ComputableEnv.lean:256`.
3. **Unconditioned History Sum in Safe Environments (`leuenberger_2026_main.tex`, Def. 4 line 809 & Def. 24 line 1320):**
   - *Manuscript typo:* Writes $\forall t \sum_{h_{1:t}} \nu(h_{1:t}) = 1$. Because environments condition on actions, summing over all action-percept pairs $h_{1:t} \in (\mathcal{A} \times \mathcal{E})^t$ yields $|\mathcal{A}|^t \ne 1$ for $|\mathcal{A}| \ge 2$.
   - *Lean Proof & Fix:* `SpecAudit.chronMass_sum_all_histories_eq_card_pow` and `chronMass_sum_fixed_actions_eq_one` (`SpecAudit/BasicAudit.lean`); fixed step-wise by `IsSafeEnvironment` (`Spec/Basic.lean:68–69`).
4. **Subnormalized Solomonoff Prior vs. $\sum_\nu w^\nu_k = 1$ (`leuenberger_2026_main.tex`, Def. 22 lines 1288–1295 & Lemma 25 line 1346):**
   - *Manuscript inconsistency:* Using $w_\nu(\epsilon) = 2^{-K(\nu)}$ without dividing by $\xi(\epsilon) = \sum_\nu 2^{-K(\nu)} < 1$ causes $\sum_\nu w^\nu_1 < 1$ at $k = 1$, breaking Lemma 25 line 1346.
   - *Lean Proof & Fix:* `SpecAudit.subnormalized_prior_chronMass_and_posterior_mismatch` (`SpecAudit/BayesianAIXIAudit.lean`); fixed by normalizing `posteriorWeight` by `mixtureChronMass M h` at all $h$ (including $h = []$).
5. **Omitted Non-Degeneracy Premises ($|\mathcal{A}| \ge 2$, $\mathcal{O} \ne \emptyset$, $r_{\min} < r_{\max}$):**
   - For $|\mathcal{A}| \le 1$ (`[Subsingleton A]`), *every* action stream is trivially disjunctive without any learning (`SpecAudit.isDisjunctive_of_subsingleton`, `SpecAudit/BasicAudit.lean`).
   - For $\mathcal{O} = \emptyset$ (`[IsEmpty O]`), *no* safe environment exists (`SpecAudit.not_exists_isSafeEnvironment_of_isEmpty_obs`, `SpecAudit/BasicAudit.lean`), making the theorem vacuously true.
   - For $r_{\min} = r_{\max}$, no minimal-vs.-maximal reward signal exists.
   - *Spec Fix:* `Challenge.lean:30–36` explicitly requires `[Nontrivial A]`, `[Nonempty O]`, and `[RewardAlphabet R]` (`rMin ≠ rMax`).
6. **Non-Existent Posterior Limits, Free Variable $k$ in Lemma 29, & Post-Unlock Conditioning in Lemma 31:**
   - Replaced $\lim_{t\to\infty} w^\nu_t > 0$ (which need not exist if two observationally equivalent environments oscillate, or if $k$ is left unbound as in Lemma 29 lines 1533–1545) with the uniform lower bound $\exists c > 0, \forall t, c \le w(\nu \mid h_{<t})$, and replaced pointwise zero-mass conditioning in Lemma 31 line 1617 with `passwordChronMass` marginalization (Section 3.1).

---

## 6. Joint Non-Vacuity & Independent Kernel Verification

To ensure that the 16 typeclass assumptions and 5 domain hypotheses of `AixiDisjunctive.aixi_minimal_reward_disjunctive_ae` cannot covertly contradict one another, `SpecAudit/TrajectoryMeasureAudit.lean:challenge_theorem_hypotheses_nonvacuous` constructs—with **zero unproved assumptions**—concrete witnesses:
- Alphabets `A = Bool` (`[Nontrivial Bool]`), `O = Unit` (`[Nonempty Unit]`), `R = Bool` (`[RewardAlphabet Bool]`),
- Optimal prefix conditional decompressor `(U, hU)` via `Kolmogorov.exists_isOptimalPrefixConditional`,
- Constant minimal-reward environment `μ = constMinEnv` with constructive primitive-recursive dyadic index `hμ_comp`, `hμ_safe`, and `hμ_min`,
- Discount `γ = 1 / 2 ∈ (0, 1)`, and canonical greedy policy `π = bayesianAixiAction M γ` satisfying `IsOptimalActionPolicy`,
- Together with `(trajectoryMeasure μ hμ_safe π) Set.univ = 1` (confirming the conclusion's `∀ᵐ ω` quantifier ranges over a genuine probability measure of total mass `1`).

### Reproducing Full Verification Locally

```bash
export PATH="$HOME/.elan/bin:$PATH"

# 1. Verify SHA-256 integrity of all 33 frozen specification & vendored UAI files
python3 scripts/guard_frozen_spec.py --verify-manifest

# 2. Build all 3,903 Lean targets (Spec + Proofs + Decomposition + Solution)
lake build

# 3. Verify 0 sorryAx and standard axioms {propext, Classical.choice, Quot.sound} across Spec & Solution
python3 scripts/verify_local.py --check-spec
python3 scripts/verify_local.py --status

# 4. Run the authoritative Lean kernel comparator against frozen AixiDisjunctive.Challenge
lake comparator --config comparator.json
```
