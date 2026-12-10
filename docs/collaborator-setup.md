# Collaborator Setup & Autoformalization Guide (Claude Code, Codex CLI, Antigravity)

This repository supports multi-agent Lean 4 autoformalization across **Claude Code**, **OpenAI Codex CLI**, and **Google Antigravity**, relying on each platform's **native multi-agent orchestration** (rather than bespoke Python loop runners) paired with a shared, isolated **External Verifier Vault** (`aixi-verifier-mcp`).

---

## 1. Prerequisites (All Collaborators)

1. **Elan & Lean 4 (`v4.35.0`)**:
   ```bash
   curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
   export PATH="$HOME/.elan/bin:$PATH"
   ```
2. **`uv` (for `lean-lsp-mcp`) & Python 3.10+**:
   ```bash
   curl -LsSf https://astral.sh/uv/install.sh | sh
   ```
3. **`bubblewrap` (`bwrap` — Linux / WSL2, required by `lake comparator`)**:
   - Ubuntu/Debian: `sudo apt-get install bubblewrap`
   - Fedora/RHEL: `sudo dnf install bubblewrap`
4. **Initial Lean build in the cloned repository** (fetches/builds `Mathlib`, `Cslib`, `KolmogorovMathlib`, and vendored `UAI` once so the vault and all worktrees can hardlink `.lake/build`):
   ```bash
   git clone <REPO_URL> aixi-disjunctive-lean
   cd aixi-disjunctive-lean
   export PATH="$HOME/.elan/bin:$PATH"
   lake exe cache get   # fetches precompiled Mathlib .oleans
   lake build
   ```

---

## 2. One-Command Bootstrap: Vault, Resource Limits, MCPs & Work Options

Run the interactive collaborator setup script from the repository root:

```bash
python3 scripts/setup_collaborator.py
```

### What this script does

1. **Detects & Configures Resource Limits (`AGENTS.local.md`, gitignored):**
   Each concurrent Lean + `Mathlib` + `KolmogorovMathlib` process (`lake env lean` or `lean-lsp`) uses **~4–8 GiB RAM**. The script detects your physical RAM and recommends a safe `max_lean_workers` cap:
   | Machine RAM | Recommended `max_lean_workers` | Recommended Mode |
   | :--- | :---: | :--- |
   | **16 GiB** | `1` | Adversarial Prover + Critic Loop (sequential) or Solo Sprint |
   | **24–32 GiB** | `2` | 2-Track Parallel Multi-Agent Team (Track A + Track B + Critic) |
   | **48–64 GiB** | `3` | 2–3 Parallel Prover Worktrees + Clean-Context Critic/Auditor |
   | **96–128+ GiB** | `4–6` | Full Parallel Multi-Milestone Team |

   It also asks for your **API/subscription token quota tier** (`conservative`, `balanced`, `unrestricted`) and records both in `AGENTS.local.md`.

2. **Builds the Isolated External Verifier Vault (`~/.local/share/aixi-disjunctive-verifier/`):**
   - Creates `frozen-judge/` outside the repository workspace, copying the project, hardlinking `.lake/packages` and `.lake/build` (falling back to copy/symlink on macOS APFS so nothing rebuilds twice), and locking all frozen specification files (`AixiDisjunctive/Spec/`, `Spec.lean`, `Challenge.lean`, `comparator.json`, `vendor/uai-lean/`) read-only (`0444`).
   - Installs `mcp_verifier.py` (`aixi-verifier-mcp`), exposing `get_formalization_status`, `verify_lemma_module`, `submit_challenge_solution` (running `lake comparator` inside an isolated temporary copy of `frozen-judge/`), `post_wiki_idea`, and `post_conference_entry`.

3. **Wires Harness-Specific Configs & MCP Servers (gitignored where paths are machine-local):**
   - **Claude Code:** Generates `.mcp.json` (`lean-lsp` + `aixi-verifier-mcp`), complementing the tracked `CLAUDE.md`, `.claude/settings.json`, `.claude/agents/`, and `.claude/skills/`.
   - **OpenAI Codex CLI:** Generates `.codex/config.toml` enabling `[features] multi_agent = true`, setting `[agents] max_threads` from your RAM limit, registering `.codex/agents/*.toml`, and wiring `[mcp_servers.lean-lsp]` & `[mcp_servers.aixi-verifier-mcp]`.
   - **Google Antigravity:** Generates `GEMINI.md` (if absent) importing `@[Local Rules](AGENTS.local.md)`.

4. **Prompts for Autoformalization Work Options:**
   Displays currently open lemmas from `wiki/best/STATUS.json`, prompts you for:
   - **Harness** (`Claude Code`, `Codex CLI`, `Antigravity`),
   - **Orchestration Mode** (`Native Multi-Agent Team`, `Adversarial Prover + Critic Loop`, or `Solo Focused Sprint`),
   - **Target Scope** (`Auto-balanced L2 + L7`, `Track A`, `Track B`, or a `Single Lemma`), and
   - **Verification Gate** (`Bank standalone wiki/lean/ module`, `Integrate into Decomposition.lean`, or `Final lake comparator gate`),
   and prints a ready-to-paste launch command + kickoff prompt.
   *(Re-run just this interactive planner anytime via `python3 scripts/setup_collaborator.py --plan-only`.)*

5. **Verify Your Setup End-to-End:**
   ```bash
   python3 scripts/verify_local.py --check-spec
   python3 scripts/test_verifier_setup.py
   ```

---

## 3. Harness-Specific Native Multi-Agent Usage

### A. Claude Code (`CLAUDE.md` + Agent Teams + Worktree Subagents)

- **Native `/teamwork` equivalent:** **Claude Code Agent Teams** (`CLAUDE_CODE_EXPERIMENTAL_AGENT_TEAMS=1`, pre-enabled in `.claude/settings.json`) + worktree-isolated subagents in `.claude/agents/` (`prover-measure`, `prover-computability`, `critic-verifier`).
- **Safeguards active automatically:** `.claude/settings.json` enforces `permissions.deny` on frozen paths plus `PreToolUse` (`Edit|MultiEdit|Write|NotebookEdit|Bash`) and `Stop` SHA-256 manifest checks via `scripts/guard_claude_codex.py` (Exit Code 2 blocking).
- **Interactive launch:**
  ```bash
  claude
  ```
  - Approve project MCP servers (`.mcp.json`: `lean-lsp` and `aixi-verifier-mcp`) when prompted on first launch.
  - Run `/autoformalize` to be prompted interactively for target lemmas, team mode, and verification gate — or ask Claude directly to spawn an **Agent Team** capped at your `AGENTS.local.md` worker limit.

### B. OpenAI Codex CLI (`AGENTS.md` + Native Multi-Agent `spawn_agent`)

- **Native `/teamwork` equivalent:** **Codex Multi-Agent (`[features] multi_agent = true`)** using `spawn_agent` with the role profiles in `.codex/agents/` (`prover_measure`, `prover_computability`, `critic_verifier`) and thread caps in `.codex/config.toml`.
- **First-run trust activation (required by Codex security model):**
  1. Start Codex in the repository root and trust the project directory so `.codex/config.toml` loads:
     ```bash
     codex
     ```
  2. Inside the Codex TUI, run `/hooks` once to review and trust `.codex/hooks.json` (which runs `scripts/guard_claude_codex.py` on `Bash|apply_patch` and `Stop`).
- **Interactive launch:**
  - Invoke the `autoformalize` skill (`$autoformalize` / *"use the autoformalize skill"*) so Codex prompts you for target scope, multi-agent vs. single-worker mode, and verification gate before calling `spawn_agent`.

### C. Google Antigravity (`AGENTS.md` + `/teamwork`)

- **Native multi-agent framework:** **`/teamwork`** (*Long Proof* blueprint in *benchmark* integrity mode), or `/autoformalize` for interactive option selection.
- **Safeguards active automatically:** `.agents/hooks.json` runs `scripts/guard_frozen_spec.py` on `PreToolUse` and `Stop` alongside `0444` read-only file locks.
- **During `/teamwork`'s Scoping Interview, specify:**
  1. Maximum concurrent Lean workers from `AGENTS.local.md` (e.g., `2` on 32 GiB RAM),
  2. Every worker worktree must run `bash scripts/share_lake_cache.sh` before `lake` or `lean-lsp`, and
  3. Wire the **Auditor** gate to `python3 scripts/verify_local.py` and `aixi-verifier-mcp` (`verify_lemma_module` / `submit_challenge_solution`).
