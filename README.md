# `aixi-disjunctive-lean`

> [!TIP]
> **Verified Complete (`0` `sorry`s):** `AixiDisjunctive.aixi_minimal_reward_disjunctive_ae` (`AixiDisjunctive/Challenge.lean`, `L1`–`L7`) is completely proved in `AixiDisjunctive/Solution.lean` using only standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`) and accepted by `lake comparator --config comparator.json`. See [docs/FORMALIZATION_WALKTHROUGH.md](docs/FORMALIZATION_WALKTHROUGH.md) for the full paper-to-Lean walkthrough and [SpecAudit/AUDIT_SUMMARY.md](SpecAudit/AUDIT_SUMMARY.md) for the adversarial specification audit.

Lean 4 (`v4.35.0`) formalization repository and multi-harness research workspace (**Google Antigravity**, **Claude Code**, and **OpenAI Codex CLI**) for proving Theorem `disjunctive sequence` of Gabriel Leuenberger's *Behavioral Entropy, Tempered Self-AIXI, Valence*, combining native multi-agent orchestration (`/teamwork`, Claude Agent Teams, Codex Multi-Agent `spawn_agent`) with an isolated `lake comparator` verification vault (`aixi-verifier-mcp`).

## Target Theorem

### Simple Statement

When the universal Bayesian agent $\mathrm{AI}\xi_{\mathrm{comp}}$ (with discount factor $0 < \gamma < 1$) interacts with any computable, crash-free ("safe") environment that always gives the lowest possible reward no matter what the agent does, the agent's infinite stream of actions will—with probability $1$—eventually contain every possible finite sequence of actions as a contiguous block.

*Intuition:* Because the agent keeps receiving minimal reward, it can never rule out a computable "password" environment that unlocks maximal reward once some specific finite sequence of actions is tried, so it keeps exploring every finite sequence.

### Formal Target

`AixiDisjunctive.aixi_minimal_reward_disjunctive_ae` (`AixiDisjunctive/Challenge.lean`):

> Under any safe (`IsSafeEnvironment μ`), computable chronological (`IsComputableEnvironment μ`) environment `μ` whose reachable histories always yield minimal numerical reward (`AlwaysMinimalReward μ`), every deterministic optimal policy `π` (`IsOptimalActionPolicy`) for Bayesian `AIξ_comp` (acting against the complexity-weighted chronological mixture over the extensional quotient of safe computable chronological environments) with discount `0 < γ < 1` emits a disjunctive infinite action sequence `μ^π`-almost surely.

### Key Terms

- **$\mathrm{AI}\xi_{\mathrm{comp}}$**: A theoretical optimal Bayesian reinforcement-learning agent that maintains a belief mixture ($\xi$) over all computable environments weighted by simplicity (via prefix Kolmogorov complexity, assigning higher prior weight to shorter programs), updates those beliefs via Bayes' rule after each interaction, and always takes an action maximizing expected discounted future reward.
- **Disjunctive sequence (`IsDisjunctive`)**: An infinite sequence of actions that contains every finite action sequence as a contiguous block somewhere along the stream.
- **Safe environment (`IsSafeEnvironment`)**: An environment whose next-percept probabilities always sum to $1$ (a proper probability measure rather than a deficient semimeasure), meaning interaction never halts or loses probability mass.
- **Computable environment (`IsComputableEnvironment`)**: An environment whose chronological prefix probabilities (`chronMass`) can be approximated to arbitrary dyadic precision by a Turing machine / partial recursive program.
- **Always minimal reward (`AlwaysMinimalReward`)**: An environment whose reachable histories only ever emit minimal numerical reward (`RewardAlphabet.val r = 0`), regardless of the agent's actions.
- **Discount factor ($0 < \gamma < 1$)**: A constant weighting future rewards by $\gamma^t$ at step $t$, ensuring infinite-horizon total returns remain finite while still caring about future rewards.
- **Chronological Bayesian mixture**: A universal mixture that weights candidate environments by their probability of generating the full history so far (updating posterior weights via Bayes' rule as observations arrive), rather than taking a static weighted average of one-step distributions.
- **Almost surely ($\mu^{\pi^*_\xi}$-a.e.)**: Holding with probability $1$ under the probability distribution over infinite trajectories induced by the agent's policy $\pi^*_\xi$ interacting with environment $\mu$.

## Dependencies

- **Lean Toolchain**: `leanprover/lean4:v4.35.0`
- **Mathlib** (`leanprover-community/mathlib4`, `v4.35.0`): `IonescuTulcea.trajMeasure`, `Nat.Partrec.Code`, `Primcodable`, `MeasureTheory`, `ENNReal`.
- **`kolmogorov-complexity-lean`** (`AlexeyMilovanov/kolmogorov-complexity-lean`, pinned to `v4.35.0` commit `e1595c26797cd6691db909e222d65215f08f0067`): `KPNat`, `KP`, `complexityWeight`, `KP_kraft_sum_le_one`, `dyadicValue`, `MeasureIndex` patterns.
- **`cslib`** (`leanprover/cslib`, `v4.35.0`): `Cslib.ωSequence`, `Cslib.ωLanguage`.
- **`uai-lean`** (`Izzy-Elizzy/uai-lean`, vendored cleanly in `vendor/uai-lean/` with `UPSTREAM.md` and `allowNonModules = true`; upstream bugs documented in [docs/upstream-uai-lean-issues.md](docs/upstream-uai-lean-issues.md) with a verified 3-PR fix package in [UpstreamUAI/README.md](UpstreamUAI/README.md)): `Environment`, `History`, `Policy`, `HasReward`, `RewardsInUnitInterval`, `WeightedMixture`, `expectedReturn`, `expectedReturnForever`, `bestReturnForever`, `bestActionForever`, `bestReturnForever_bellman`.

## Repository Layout

- `AixiDisjunctive/Spec/` (`sorry`-free):
  - `Basic.lean`: `RewardAlphabet`, `IsSafeEnvironment`, `chronMass`, `AlwaysMinimalReward`, `IsDisjunctive`, `disjunctiveOmegaLanguage`.
  - `BayesianAIXI.lean`: `mixtureChronMass`, `posteriorWeight`, `bayesianUniversalEnv` (proper chronological Bayesian updating fixing `UAI.WeightedMixture.combine`'s static mixing), chronological extensionality of returns (`bestReturnForever_eq_of_chronMass_eq`), `IsOptimalActionPolicy`, `bayesianAixiAction`.
  - `ComputableEnv.lean`: `IsComputableEnvironmentIndex` (on `chronMass`), extensional quotient `CompSafeEnv`, Kraft bound `tsum_complexityWeight_compSafeEnv_le_one`, `compSafeMixture`.
  - `TrajectoryMeasure.lean`: `trajectoryMeasure` via `ProbabilityTheory.Kernel.trajMeasure`, `prefixHistory`, `actionStream`.
- `AixiDisjunctive/Challenge.lean` + `comparator.json`: Target theorem statement judged by `lake comparator`.
- `AixiDisjunctive/Proofs/`, `Decomposition.lean` & `Solution.lean` (`sorry`-free): Chronological `passwordEnv` construction (`chronMass_passwordEnv_eq_sourceList_sum`), reusable proof modules (`TrajectoryCylinder`, `GreedyAttainment`, `BayesianReturnLowerBound`, `BayesianValueConvergence`, `TruePosteriorPositivity`, `PasswordComputability`, `PasswordValue`), proved `L1`–`L7`, and top-level `Solution.lean` proof accepted by `lake comparator`.
- `SpecAudit/` (`sorry`-free): Adversarial specification audit suite (`BasicAudit`, `BayesianAIXIAudit`, `ComputableEnvAudit`, `TrajectoryMeasureAudit`), affine reward transformation discovery modules (`AffineRewardsPositive`, `AffineRewardsReversal`), and [SpecAudit/AUDIT_SUMMARY.md](SpecAudit/AUDIT_SUMMARY.md).
- `UpstreamUAI/` (`sorry`-free): Self-contained 3-commit `git format-patch` PR contribution package (`patches/0001-*.patch`–`0003-*.patch`), 7-theorem end-to-end [UpstreamUAI/RegressionTests.lean](UpstreamUAI/RegressionTests.lean), and [UpstreamUAI/README.md](UpstreamUAI/README.md) fixing Issues #1–#8 in upstream `Izzy-Elizzy/uai-lean`.
- `docs/`: [docs/FORMALIZATION_WALKTHROUGH.md](docs/FORMALIZATION_WALKTHROUGH.md) (paper-to-Lean companion guide), [docs/AFFINE_REWARDS_DISCOVERY.md](docs/AFFINE_REWARDS_DISCOVERY.md) (complete phase diagram of affinely transformed reward ranges & Open Problem 3 solution), [docs/collaborator-setup.md](docs/collaborator-setup.md), [docs/upstream-uai-lean-issues.md](docs/upstream-uai-lean-issues.md), and `docs/reference/leuenberger_2026_main.tex`.
- `wiki/`: Shared version-controlled wiki (`README.md`, `history.md`, `best/`, `lean/`, `ideas/{verified,promising,dead-end}/`, `conferences/`).
- `scripts/`: `setup_collaborator.py` (vault builder, RAM/quota limits, MCP config generator & interactive autoformalization planner), `verify_local.py`, `share_lake_cache.sh`, `guard_frozen_spec.py` (Antigravity hook), `guard_claude_codex.py` (Claude Code & Codex Exit-2 hook).
- Multi-Harness Configurations (see [docs/collaborator-setup.md](docs/collaborator-setup.md)):
  - **Shared:** `AGENTS.md`, `.agents/skills/{autoformalize,lean-aixi-proving}/SKILL.md`.
  - **Claude Code:** `CLAUDE.md`, `.claude/settings.json` (`CLAUDE_CODE_EXPERIMENTAL_AGENT_TEAMS=1` + Exit-2 hooks), `.claude/agents/{prover-measure,prover-computability,critic-verifier}.md`, `.claude/skills/`.
  - **OpenAI Codex CLI:** `.codex/hooks.json`, `.codex/agents/{prover-measure,prover-computability,critic-verifier}.toml`, generated `.codex/config.toml` (`multi_agent = true`).
  - **Google Antigravity:** `.agents/hooks.json`, `/teamwork` (*Long Proof* blueprint).
- External Verifier Vault (`~/.local/share/aixi-disjunctive-verifier/`, created via `python3 scripts/setup_collaborator.py`): Isolated `frozen-judge/` + `mcp_verifier.py` (`aixi-verifier-mcp`).

## Collaborator Quickstart

See [docs/collaborator-setup.md](docs/collaborator-setup.md) for full instructions across Claude Code, Codex CLI, and Antigravity:

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake build
python3 scripts/setup_collaborator.py          # creates vault, sets RAM limits, configures MCPs & prompts for work options
python3 scripts/setup_collaborator.py --plan-only  # re-prompt for autoformalization options anytime
python3 scripts/verify_local.py --check-spec
python3 scripts/verify_local.py --check-module wiki/lean/MinimalValue.lean
python3 scripts/verify_local.py --status
```
