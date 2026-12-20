# cl40-so14-integral-lie-lean4

Standalone Lean 4 formalization (`Init` only, no Mathlib, zero `sorry`, zero custom `axiom`).

[Actions](./.github/workflows/lean.yml) | [EvenClifford_01a_SumBase.lean](./EvenClifford_01a_SumBase.lean) | [EvenClifford_05_ExactQuotient.lean](./EvenClifford_05_ExactQuotient.lean) | [EvenClifford_06_Bridge.lean](./EvenClifford_06_Bridge.lean) | [EvenClifford_07_ExactIndex.lean](./EvenClifford_07_ExactIndex.lean) | [EvenClifford_08_GroupLawAndHigher.lean](./EvenClifford_08_GroupLawAndHigher.lean) | [Cl40_PairedBridge.lean](./Cl40_PairedBridge.lean) | [Cl40_08_ExactIndex.lean](./Cl40_08_ExactIndex.lean)

## Files

- [Kritov_01_KernelAndNoGo.lean](./Kritov_01_KernelAndNoGo.lean) — compression defect (`16 -> 14`, defect `2`) and non-linearizability barrier
- [Kritov_11_IntegralLatticeCl40.lean](./Kritov_11_IntegralLatticeCl40.lean) — 5-generator reduction (`A0..A3, B0`) and upper bound `4 * F013` in `InLieSpan5`
- [Kritov_12d_TwoF013NotInL5.lean](./Kritov_12d_TwoF013NotInL5.lean) — `Invariant9` preservation and lower bound `2 * F013` not in `InL5`
- [Cl40_Exact_F013.lean](./Cl40_Exact_F013.lean) — exact threshold `m * F(0, 13)` in `InLieSpan5` iff `4` divides `m`
- [Cl40_Tree256.lean](./Cl40_Tree256.lean) — spanning-tree generation at uniform scale `256` across all 91 pairs of `so(14)`
- [Cl40_PairedBridge.lean](./Cl40_PairedBridge.lean) — equivalence `InLieSpan5 X <-> InGeneratedLattice 7 X` and sharp multipliers `2` and `4`
- [Cl40_08_ExactIndex.lean](./Cl40_08_ExactIndex.lean) — reduction of `InLieSpan8` to `InLieSpan5` and exact index `2 ^ 50` in `so(14)`
- [EvenIntegralLattice.lean](./EvenIntegralLattice.lean) — general `4 * A` skew-symmetric matrix sandwich in `InLieSpan`
- [EvenClifford_01a_SumBase.lean](./EvenClifford_01a_SumBase.lean) — parametric base for `N = 2m`, paired rotations, `InLatticeInv`, and star spanning tree
- [EvenClifford_05_ExactQuotient.lean](./EvenClifford_05_ExactQuotient.lean) — `InGeneratedLattice m <-> InLatticeInv m`, bit syndromes `BitSyndrome m`, and `repMatrix m`
- [EvenClifford_06_Bridge.lean](./EvenClifford_06_Bridge.lean) — three-way lattice equivalence and `quotientIndexLog2` (`17`, `50`, `65` for `m = 4, 7, 8`)
- [EvenClifford_07_ExactIndex.lean](./EvenClifford_07_ExactIndex.lean) — explicit bijection `PairedQuotient m <-> Fin (2 ^ (m * m + 1))`
- [EvenClifford_08_GroupLawAndHigher.lean](./EvenClifford_08_GroupLawAndHigher.lean) — carry-coupled group law `syndromeAdd`, order-4 element, higher even `n >= 4`, and `phiZ4`
- [CliffordOdd_Blocks-v7.lean](./CliffordOdd_Blocks-v7.lean) — odd-`n` block centralizer classification (`n = 3 mod 4` and `n = 1 mod 4`) and explicit basis indexing
- [.github/workflows/lean.yml](./.github/workflows/lean.yml) — CI build and zero-`sorry` / zero-custom-`axiom` check

## Verified Theorems

### Compressed `Cl(4, 0)` in `so(14)` (`m = 7`)

- `Kritov01.compression_defect_equals_two`, `Kritov01.no_global_linearization_at_compression_defect` — defect `2` on the 14-dimensional subspace and tangent recovery at `0`
- `IntegralLatticeCl40.four_F013_in_L5`, `Cl40GenCheck.two_F013_not_inv9`, `IntegralLatticeCl40.multiple_F013_iff` — sharp `4 * Z` threshold on `F(0, 13)`
- `Bridge14.compressed_iff_paired`, `Bridge14.compressed_threshold`, `Bridge14.common_multiplier_iff` — exact multipliers `2` (non-complementary) and `4` (complementary) across all 91 pairs
- `Cl40ExactIndex.eight_iff_five`, `Cl40ExactIndex.cl40_exact_index` — bijection with `Fin (2 ^ 50)` (`1125899906842624`)

### General Even `N = 2m` and Odd `n >= 3`

- `EvenClifford01a.inGeneratedLattice_iff_starSpanning`, `EvenClifford05ExactQuotient.inGeneratedLattice_iff_inLatticeInv` — equivalence of star spanning tree, generated lattice, and `InLatticeInv m` for `m >= 2`
- `EvenClifford07ExactIndex.paired_exact_index` — exact quotient size `2 ^ (m * m + 1)`
- `EvenClifford08GroupLawAndHigher.decodeBitSyndrome_matAdd`, `unitAnti0_order_four`, `phiZ4_add_of_tail_even` — carry addition law, order-4 element, and additive projection onto `Z / 4Z`
- `CliffordOdd.CliffordOddStep18.odd_complete_certificate`, `CliffordOddStep20b2.inDyadicLie_iff_isAdmissibleBlock`, `CliffordOddStep23d.listingEpsNegOne` — block decomposition and basis enumeration for odd `n >= 3`
