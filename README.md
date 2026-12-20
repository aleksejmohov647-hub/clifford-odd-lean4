# clifford-odd-lean4

Standalone Lean 4 formalization (`Init` only, no Mathlib, compiled with `lake build --wfail`) of compressed twisted Clifford commutators: parity split (`+1/-1` vs `+2/-2`), cubic defect support, gauge invariance and interior 3-coboundary recovery, `2^k` commutator scaling, and the `n = 4` prototype.

[Actions](./.github/workflows) | [CliffordOdd.lean](./CliffordOdd.lean) | [OddMat.lean](./CliffordOdd/OddMat.lean) | [GeneralParity.lean](./CliffordOdd/GeneralParity.lean) | [GaugeRecovery.lean](./CliffordOdd/GaugeRecovery.lean) | [ParityLatticeBridge.lean](./CliffordOdd/ParityLatticeBridge.lean) | [lakefile.toml](./lakefile.toml)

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
- `CubicSupport.coboundaryBit_gen_eq_defectSupport`, `cubic_comm_pm_two_iff_defectSupport`
