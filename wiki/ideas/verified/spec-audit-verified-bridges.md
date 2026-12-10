# Verified Specification Audit & Reusable Prover Bridges for L2b, L4, L5, L6

- **Category:** `verified`

- **Verified Modules:** `SpecAudit/BasicAudit.lean`, `SpecAudit/BayesianAIXIAudit.lean`, `SpecAudit/ComputableEnvAudit.lean`, `SpecAudit/TrajectoryMeasureAudit.lean`
- **Full Audit Report:** `SpecAudit/AUDIT_SUMMARY.md`

## Reusable Proved Bridges for Open Lemmas (`L2b`, `L4`, `L5`, `L6`)

1. **Stepwise Bayes' Rule & Mixture Decomposition (for `L2b`, `L4`, `L5` — `SpecAudit/BayesianAIXIAudit.lean`):**
   - `posteriorWeight_mul_bayesianProbability`: for `mixtureChronMass M h ≠ 0` and *all* `(a, e)` (even `0`-mass extensions),
     `posteriorWeight M i (h.extend a e) * (bayesianUniversalEnv M).probability h a e = posteriorWeight M i h * (M.env i).probability h a e`.
   - `bayesianUniversalEnv_probability_eq_tsum_posteriorWeight`:
     `(bayesianUniversalEnv M).probability h a e = ∑' i, posteriorWeight M i h * (M.env i).probability h a e`.
   - `chronMass_bayesianUniversalEnv_mul_empty`:
     `chronMass (bayesianUniversalEnv M) h * mixtureChronMass M [] = mixtureChronMass M h` (unconditionally for all `M` and `h`).

2. **Exact Ionescu–Tulcea Cylinder Formula & Almost-Sure Reachability (for `L4` & `L5` — `SpecAudit/TrajectoryMeasureAudit.lean`):**
   - `trajectoryMeasure_prefixHistory_eq`:
     `trajectoryMeasure μ hμ f {ω | prefixHistory ω h.length = h} = if IsPolicyConsistent f h then chronMass μ h else 0`.
   - `ae_actionStream_eq_policy_and_chronMass_ne_zero`:
     `∀ᵐ ω ∂(trajectoryMeasure μ hμ f), ∀ t : ℕ, actionStream ω t = f (prefixHistory ω t) ∧ chronMass μ (prefixHistory ω t) ≠ 0`.

3. **`Primrec` + `Nat.Partrec.Code.exists_code` Pattern (for `L6` — `SpecAudit/ComputableEnvAudit.lean`):**
   - `constMinEnv_isComputable` demonstrates the clean `Encodable.decode` + `Nat.Partrec.Code.exists_code` + `Denumerable.ofNat_encode` pattern producing an `IsComputableEnvironment` witness without extra axioms.

4. **End-to-End Joint Non-Vacuity of `AixiDisjunctive.Challenge` (`SpecAudit/TrajectoryMeasureAudit.lean`):**
   - `challenge_theorem_hypotheses_nonvacuous` proves simultaneous satisfiability of all 12 typeclass constraints and all premises of `AixiDisjunctive.aixi_minimal_reward_disjunctive_ae` on `(A = Bool, O = Unit, R = Bool)` with `(trajectoryMeasure μ hμ_safe π) Set.univ = 1`.
