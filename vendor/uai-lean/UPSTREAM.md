# Vendored Upstream: Izzy-Elizzy/uai-lean

- Upstream URL: https://github.com/Izzy-Elizzy/uai-lean
- Commit SHA: b0a0174b991c9ec0e2284d6d8f365841e32ce0ae
- License: See LICENSE.md
- Adaptation notes: Vendored under `vendor/uai-lean/` inside `aixi_disjunctive` with `allowNonModules = true` on Lean `v4.35.0` (upgraded from upstream `v4.32.2`) so that `lake comparator`'s `bwrap` sandbox sees all dependencies within the project root.
- Compatibility patch (`v4.35.0`): In `UAI/UniversalPrior/Mixtures.lean` (`weight_mul_le_combine`), explicitly instantiate `ENNReal.le_tsum (f := fun j => M.weight j * (M.env j).probability h a e) i` for Lean `v4.35.0` elaborator.
