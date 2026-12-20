# clifford-odd-lean4

Standalone Lean 4 formalization (`Init` only, no Mathlib, compiled with `lake build --wfail`).

[Actions](https://github.com) | [CliffordOdd.lean](./CliffordOdd.lean) | [GeneralParity.lean](./CliffordOdd/GeneralParity.lean) | [GaugeRecovery.lean](./CliffordOdd/GaugeRecovery.lean) | [OddMat.lean](./CliffordOdd/OddMat.lean) | [ParityLatticeBridge.lean](./CliffordOdd/ParityLatticeBridge.lean) | [lakefile.toml](./lakefile.toml)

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
- `CubicSupport.coboundaryBit_gen_eq_defectSupport`, `cubic_comm_pm_two_iff_defectSupport`, `cubic_comm_no_pm_two_of_support_false` — defect support of `cubicCochain a b c`
- `matComm_two_two_eq_four` — `[2 A, 2 B] = 4 [A, B]` entrywise

### `CliffordGaugeRecovery` ([GaugeRecovery.lean](./CliffordOdd/GaugeRecovery.lean))

- `applyGauge_id`, `applyGauge_mul` — unit and composition laws for diagonal sign gauges `SignGauge n`
- `coboundary3_applyGauge` — pointwise gauge invariance of `coboundary3` for arbitrary `n`
- `pm_two_iff_applyGauge` — gauge invariance of the `{2, -2}` entry support in `[L_a, R_b]`
- `recoverDefect_eq_coboundary3` — explicit recovery of `coboundary3 F (genIdx a) (embedWork j) (genIdx b)` from interior entries via `recoverDefect`

### `ParityLatticeBridge` ([ParityLatticeBridge.lean](./CliffordOdd/ParityLatticeBridge.lean))

- `sumFold_eq_sumRec` — `foldl` over `List.finRange m` equals recursive `sumRec`
- `matCommRec_scale_both`, `matCommRec_pow_two` — scaling by `s * t` and `2 ^ a * 2 ^ b = 2 ^ (a + b)` without division by `2`
- `matCommRec_two_two_eq_four`, `matCommRec_pow_two_left`, `matCommRec_four_left` — `2 * 2 = 4` and left propagation of `2 ^ a` and `4`

## Build

```bash
lake build --wfail
```
