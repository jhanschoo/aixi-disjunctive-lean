# `aixi-disjunctive-lean`

> [!NOTE]
> **Work in progress:** The formal problem specification (`AixiDisjunctive/Spec/`, `AixiDisjunctive/Challenge.lean`) and modular proof decomposition are in place, and lemmas `L1` and `L3` (modulo `L2` and `L2b`) are proved. The remaining proof obligations (`L2`, `L2b`, `L4`–`L7`) are currently open (`sorry`).

Lean 4 (`v4.35.0`) formalization repository and Antigravity multi-agent research workspace for proving Theorem `disjunctive sequence` of Gabriel Leuenberger's *Behavioral Entropy, Tempered Self-AIXI, Valence*, adapted from the formally verified multi-agent discovery architecture of Shirobokov et al. (*Discovering formally verified quantum programs with AI*, 2026) for a 31 GiB RAM personal API/Antigravity quotas.

## Target Theorem

### Simple Statement

When the universal Bayesian agent $\mathrm{AI}\xi_{\mathrm{comp}}$ (with discount factor $0 < \gamma < 1$) interacts with any computable, crash-free ("safe") environment that always gives the lowest possible reward no matter what the agent does, the agent's infinite stream of actions will—with probability $1$—eventually contain every possible finite sequence of actions as a contiguous block.

*Intuition:* Because the agent keeps receiving minimal reward, it can never rule out a computable "password" environment that unlocks maximal reward once some specific finite sequence of actions is tried, so it keeps exploring every finite sequence.

### Formal Target

`AixiDisjunctive.aixi_minimal_reward_disjunctive_ae` (`AixiDisjunctive/Challenge.lean`):

> Under any safe (`IsSafeEnvironment μ`), computable (`IsComputableEnvironment μ`) environment `μ` that always yields minimal reward (`AlwaysMinimalReward μ`), Bayesian `AIξ_comp` (acting greedily against the complexity-weighted chronological mixture over all safe computable environments) with discount `0 < γ < 1` emits a disjunctive infinite action sequence `μ^{π^*_ξ}`-almost surely.

### Key Terms

- **$\mathrm{AI}\xi_{\mathrm{comp}}$**: A theoretical optimal Bayesian reinforcement-learning agent that maintains a belief mixture ($\xi$) over all computable environments weighted by simplicity (via prefix Kolmogorov complexity, assigning higher prior weight to shorter programs), updates those beliefs via Bayes' rule after each interaction, and always takes an action maximizing expected discounted future reward.
- **Disjunctive sequence (`IsDisjunctive`)**: An infinite sequence of actions that contains every finite action sequence as a contiguous block somewhere along the stream.
- **Safe environment (`IsSafeEnvironment`)**: An environment whose next-percept probabilities always sum to $1$ (a proper probability measure rather than a deficient semimeasure), meaning interaction never halts or loses probability mass.
- **Computable environment (`IsComputableEnvironment`)**: An environment whose transition probabilities can be computed (approximated to arbitrary precision) by a Turing machine / computer program.
- **Always minimal reward (`AlwaysMinimalReward`)**: An environment that always emits the lowest possible reward (`rMin`, value $0$), regardless of the agent's actions.
- **Discount factor ($0 < \gamma < 1$)**: A constant weighting future rewards by $\gamma^t$ at step $t$, ensuring infinite-horizon total returns remain finite while still caring about future rewards.
- **Chronological Bayesian mixture**: A universal mixture that weights candidate environments by their probability of generating the full history so far (updating posterior weights via Bayes' rule as observations arrive), rather than taking a static weighted average of one-step distributions.
- **Almost surely ($\mu^{\pi^*_\xi}$-a.e.)**: Holding with probability $1$ under the probability distribution over infinite trajectories induced by the agent's policy $\pi^*_\xi$ interacting with environment $\mu$.

## Dependencies

- **Lean Toolchain**: `leanprover/lean4:v4.35.0`
- **Mathlib** (`leanprover-community/mathlib4`, `v4.35.0`): `IonescuTulcea.trajMeasure`, `Nat.Partrec.Code`, `Primcodable`, `MeasureTheory`, `ENNReal`.
- **`kolmogorov-complexity-lean`** (`AlexeyMilovanov/kolmogorov-complexity-lean`, pinned to `v4.35.0` commit `e1595c26797cd6691db909e222d65215f08f0067`): `KPNat`, `KP`, `complexityWeight`, `KP_kraft_sum_le_one`, `dyadicValue`, `MeasureIndex` patterns.
- **`cslib`** (`leanprover/cslib`, `v4.35.0`): `Cslib.ωSequence`, `Cslib.ωLanguage`.
- **`uai-lean`** (`Izzy-Elizzy/uai-lean`, vendored cleanly in `vendor/uai-lean/` with `UPSTREAM.md` and `allowNonModules = true`): `Environment`, `History`, `Policy`, `HasReward`, `RewardsInUnitInterval`, `WeightedMixture`, `expectedReturn`, `expectedReturnForever`, `bestReturnForever`, `bestActionForever`, `bestReturnForever_bellman`.

## Repository Layout

- `AixiDisjunctive/Spec/` (**FROZEN**, `sorry`-free):
  - `Basic.lean`: `RewardAlphabet`, `IsSafeEnvironment`, `AlwaysMinimalReward`, `IsDisjunctive`, `disjunctiveOmegaLanguage`, `passwordEnv`.
  - `BayesianAIXI.lean`: `chronMass`, `mixtureChronMass`, `posteriorWeight`, `bayesianUniversalEnv` (proper chronological Bayesian updating fixing `UAI.WeightedMixture.combine`'s static mixing), `bayesianAixiAction`.
  - `ComputableEnv.lean`: `IsComputableEnvironmentIndex`, `CompSafeEnv`, Kraft bound `tsum_complexityWeight_compSafeEnv_le_one`, `compSafeMixture`.
  - `TrajectoryMeasure.lean`: `trajectoryMeasure` via `ProbabilityTheory.Kernel.trajMeasure`, `prefixHistory`, `actionStream`.
- `AixiDisjunctive/Challenge.lean` (**FROZEN**) + `comparator.json`: Target theorem statement judged by `lake comparator`.
- `AixiDisjunctive/Decomposition.lean` & `Solution.lean`: `L1` and `L3` are proved; `Solution.lean` proves the full challenge theorem modulo open lemmas `L2`, `L2b`, `L4`, `L5` (Track A) and `L6`, `L7` (Track B).
- `wiki/`: Shared version-controlled wiki (`README.md`, `history.md`, `best/`, `lean/`, `ideas/{verified,promising,dead-end}/`, `conferences/`).
- `scripts/`: `verify_local.py`, `share_lake_cache.sh`, `guard_frozen_spec.py`.
- `.agents/`: Workspace rules (`AGENTS.md`, `GEMINI.md`), `hooks.json`, and skills (`run-formalization-epoch`, `aixi-swarm-protocol`, `lean-aixi-proving`).
- `workflows/`: Quota-aware `run_workflow` scripts (`formalize_epoch.py`, `tactical_fanout.py`).
- External Verifier Vault (`~/.local/share/aixi-disjunctive-verifier/`): Isolated `frozen-judge/` + `mcp_verifier.py` exposed via the `aixi-formalizer` Antigravity plugin (`~/.gemini/config/plugins/aixi-formalizer/`).

## Quick Commands

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake build
python3 scripts/verify_local.py --check-spec
python3 scripts/verify_local.py --check-module wiki/lean/MinimalValue.lean
python3 scripts/verify_local.py --status
```
