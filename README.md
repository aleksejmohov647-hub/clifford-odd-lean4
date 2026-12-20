# clifford-odd-lean4

Standalone Lean 4 formalization (`Init` only, no Mathlib, compiled with `lake build --wfail`) of compressed twisted Clifford commutators: parity split (`+1/-1` vs `+2/-2`), cubic defect support, gauge invariance and interior 3-coboundary recovery, `2^k` commutator scaling, and the `n = 4` prototype.

[Actions](./.github/workflows) | [CliffordOdd.lean](./CliffordOdd.lean) | [OddMat.lean](./CliffordOdd/OddMat.lean) | [GeneralParity.lean](./CliffordOdd/GeneralParity.lean) | [GaugeRecovery.lean](./CliffordOdd/GaugeRecovery.lean) | [ParityLatticeBridge.lean](./CliffordOdd/ParityLatticeBridge.lean) | [lakefile.toml](./lakefile.toml)

## Overview

When left and right twisted Clifford multiplication operators are restricted from the full `2 ^ n`-element basis to the proper non-trivial subspace `WorkIdx n = Fin (2 ^ n - 2)` (dropping the two boundary channels `0` and `2 ^ n - 1`), their commutators `[L_a, R_b]` fail to vanish identically. Instead, the matrix entries separate cleanly by parity into two disjoint regimes:

1. **Boundary-induced odd entries (`+1` / `-1`).** Occur if and only if exactly one of the two intermediate multiplication paths leaves `WorkIdx n` by hitting `{0, 2 ^ n - 1}` (`matComm_LR_odd_iff_single_boundary`).
2. **Interior cohomological entries (`+2` / `-2`).** Occur if and only if both intermediate paths stay inside `WorkIdx n` and the 3-coboundary `coboundary3` evaluates to `-1` (`matComm_LR_pm_two_iff_interior_defect`), factoring the interior matrix entry through `1 - coboundary3`.

## Novelty & Key Contributions

- **Exact separation of truncation effects from cohomological obstruction.** Rather than treating compressed non-associativity as an unstructured perturbation, the formalization proves an exact entrywise dichotomy on `WorkIdx n = Fin (2 ^ n - 2)` for general `n`: odd entries (`±1`) isolate boundary truncation at `{0, 2 ^ n - 1}`, while even non-zero entries (`±2`) detect non-trivial 3-coboundary defects (`coboundary3 = -1`) strictly inside the workspace.
- **Explicit cubic defect characterization.** For cubic generators, the support of `±2` commutator entries matches the combinatorial `defectSupport` predicate identically (`CubicSupport.coboundaryBit_gen_eq_defectSupport`, `cubic_comm_pm_two_iff_defectSupport`).
- **Gauge-invariant defect locus and interior recovery.** The positions carrying `±2` entries remain invariant under the twisted gauge action, allowing `coboundary3` to be recovered from interior commutator data (`CliffordOdd/GaugeRecovery.lean`).
- **Division-free `2^k` commutator scaling bridge.** Bridges `List.foldl` sums and recursive matrix sums to establish exact `2^k` scaling under iterated commutators `matCommRec` over `Z`, avoiding rational division (`CliffordOdd/ParityLatticeBridge.lean`).
- **Self-contained kernel verification.** Built exclusively on Lean 4 core `Init` with zero Mathlib dependencies, zero `sorry`, zero custom axioms, and strict warning rejection (`lake build --wfail`).

## Files

- [CliffordOdd.lean](./CliffordOdd.lean) — root library module
- [CliffordOdd/OddMat.lean](./CliffordOdd/OddMat.lean) — frozen `n = 4` prototype (`Fin 16` basis, `Fin 14` working subspace, ranks `14`, `17`, `18`)
- [CliffordOdd/GeneralParity.lean](./CliffordOdd/GeneralParity.lean) — general-`n` parity split (`+1/-1` vs `+2/-2`) and cubic defect support
- [CliffordOdd/GaugeRecovery.lean](./CliffordOdd/GaugeRecovery.lean) — gauge group invariance of `+2/-2` positions and interior recovery of `coboundary3`
- [CliffordOdd/ParityLatticeBridge.lean](./CliffordOdd/ParityLatticeBridge.lean) — equivalence of `foldl` and recursive sums, plus `2^k` scaling under `matCommRec`
- [lakefile.toml](./lakefile.toml) — Lake build config (`defaultTargets = ["CliffordOdd"]`)
- [lean-toolchain](./lean-toolchain) — pinned Lean 4 toolchain

## Verified Theorems

### `CliffordGeneralParity` ([GeneralParity.lean](./CliffordOdd/GeneralParity.lean))

- `matComm_LR_entry`, `matComm_LR_interior_entry` — entry formula on `WorkIdx n = Fin (2 ^ n - 2)` and factorization via `1 - coboundary3`
- `matComm_LR_odd_iff_single_boundary` — odd entries occur iff one intermediate step hits `{0, 2 ^ n - 1}`
- `matComm_LR_pm_two_iff_interior_defect` — entries `2` or `-2` occur iff both steps stay in `WorkIdx n` and `coboundary3 = -1`
- `CubicSupport.coboundaryBit_gen_eq_defectSupport`, `cubic_comm_pm_two_iff_defectSupport` — exact identification of cubic `±2` support with `defectSupport`
