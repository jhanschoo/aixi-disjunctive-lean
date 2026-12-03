# `aixi-disjunctive-lean`

Lean 4 (`v4.35.0`) formalization repository and Antigravity multi-agent research workspace for proving Theorem `disjunctive sequence` of Gabriel Leuenberger's *Behavioral Entropy, Tempered Self-AIXI, Valence* (`docs/reference/leuenberger_2026_main.tex`), adapted from the formally verified multi-agent discovery architecture of Shirobokov et al. (*Discovering formally verified quantum programs with AI*, 2026) for a 31 GiB RAM / 20-core workstation and personal API/Antigravity quotas.

## Target Theorem

`AixiDisjunctive.aixi_minimal_reward_disjunctive_ae` (`AixiDisjunctive/Challenge.lean`):

> Under any safe (`IsSafeEnvironment μ`), computable (`IsComputableEnvironment μ`) environment `μ` that always yields minimal reward (`AlwaysMinimalReward μ`), Bayesian `AIξ_comp` (acting greedily against the complexity-weighted chronological mixture over all safe computable environments) with discount `0 < γ < 1` emits a disjunctive infinite action sequence `μ^{π^*_ξ}`-almost surely.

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
