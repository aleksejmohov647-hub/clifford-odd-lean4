# cl40-so14-integral-lie-lean4

Standalone Lean 4 formalization (`Init` only, no Mathlib, zero `sorry`, zero custom `axiom`) of compressed representations of Clifford algebras `Cl(n, 0)` and their integral Lie lattices over `Z`.

[Actions](./.github/workflows/lean.yml) | [EvenClifford_01a_SumBase.lean](./EvenClifford_01a_SumBase.lean) | [EvenClifford_05_ExactQuotient.lean](./EvenClifford_05_ExactQuotient.lean) | [EvenClifford_06_Bridge.lean](./EvenClifford_06_Bridge.lean) | [EvenClifford_07_ExactIndex.lean](./EvenClifford_07_ExactIndex.lean) | [EvenClifford_08_GroupLawAndHigher.lean](./EvenClifford_08_GroupLawAndHigher.lean) | [Cl40_PairedBridge.lean](./Cl40_PairedBridge.lean) | [Cl40_08_ExactIndex.lean](./Cl40_08_ExactIndex.lean)

## Mathematical Scope

This repository formally verifies three connected parts of the integral Lie theory of compressed Clifford representations:

1. **Compressed `Cl(4, 0)` inside `so(14)` (`N = 14`, `m = 7`).**
   Restricting the `2n` left and right Clifford multiplication operators (`A0..A3`, `B0..B3`) to the `(2 ^ n - 2)`-dimensional subspace `W` spanned by non-empty proper basis words drops the scalar `1` and pseudoscalar `omega`, producing a compression defect of `2` (`Kritov01.compression_defect_equals_two`). Without dividing by `2`, the even subalgebra connects to matrix commutators via `2 * (Gamma_a * Gamma_b) = [Gamma_a, Gamma_b]`. All 8 generators reduce to the 5-generator set `A0..A3, B0` via nested Lie brackets (`InLieSpan8 X <-> InLieSpan5 X`). On the complementary direction `F(0, 13)`, `m * F(0, 13)` lies in the integral Lie span if and only if `4` divides `m` (`IntegralLatticeCl40.multiple_F013_iff`), while non-complementary pairs have sharp threshold `2` (`Bridge14.compressed_threshold`). The additive quotient of all `14 x 14` skew-symmetric integer matrices modulo the generated lattice has exact cardinality `2 ^ 50 = 1125899906842624` (`Cl40ExactIndex.cl40_exact_index`).

2. **General even dimension `N = 2m` (`m >= 2`), quotient group law, and higher `n >= 4`.**
   Paired elementary rotations `H_s(x, y) = F(x, y) + s * F(comp x, comp y)` (`s in {+1, -1}`, `y != comp x`) reduce to a single star around vertex `0` (`EvenClifford01a.inGeneratedLattice_iff_starSpanning`) and match the reflection-parity and mod-4 antidiagonal trace invariant `InLatticeInv m` (`EvenClifford05ExactQuotient.inGeneratedLattice_iff_inLatticeInv`). Every skew-symmetric integer matrix satisfies `4 * X in InGeneratedLattice m` (`four_skew_in_generated`), and the additive quotient is in explicit bijection with `Fin (2 ^ (m * m + 1))` (`EvenClifford07ExactIndex.paired_exact_index`, giving `log2 = 17, 50, 65` at `m = 4, 7, 8`). Matrix addition induces the carry-coupled binary syndrome law `syndromeAdd`, which has an element of order `4` (`unitAnti0_order_four`) and an additive projection `phiZ4` onto `Z / 4Z` on matrices with even tail `k >= 1` (`phiZ4_add_of_tail_even`).

3. **Odd-`n` block centralizer classification (`n >= 3`).**
   Block matrices `X(H, D) = [[H, eps * D], [D, H]]` on `Fin (m + m)` commuting with `J = [[0, eps * I_m], [I_m, 0]]` (`J^2 = eps * I_{2m}`) split according to `volumeEps n`: for `n = 3 (mod 4)` (`eps = 1`) the map `X(H, D) |-> (H + D, H - D)` lands in `so(m) + so(m)` of dimension `m * (m - 1)`, and for `n = 1 (mod 4)` (`eps = -1`) the map `X(H, D) |-> H + i * D` lands in traceless skew-Hermitian matrices `su(m)` of dimension `m * m - 1` (`n = 3 -> 6`, `n = 5 -> 224`, `n = 7 -> 3906`).

## Files

- [Kritov_01_KernelAndNoGo.lean](./Kritov_01_KernelAndNoGo.lean) — compression defect (`16 -> 14`, defect `2`), non-linearizability barrier at `epsilon = 2`, and associativity at `epsilon = 0`
- [Kritov_11_IntegralLatticeCl40.lean](./Kritov_11_IntegralLatticeCl40.lean) — `Grid14` cache, reduction of `B1..B3` to `A0..A3, B0`, and upper bound `4 * F013` in `InLieSpan5`
- [Kritov_12d_TwoF013NotInL5.lean](./Kritov_12d_TwoF013NotInL5.lean) — generator squares, invariance of `Invariant9` under brackets, and lower bound `2 * F013` not in `InL5`
- [Cl40_Exact_F013.lean](./Cl40_Exact_F013.lean) — exact threshold `m * F(0, 13)` in `InLieSpan5` iff `4` divides `m` for all integers `m`
- [Cl40_Tree256.lean](./Cl40_Tree256.lean) — constructive spanning-tree generation at uniform scale `256` across all 91 pairs of `so(14)`
- [Cl40_PairedBridge.lean](./Cl40_PairedBridge.lean) — equivalence `InLieSpan5 X <-> InGeneratedLattice 7 X`, sharp coordinate thresholds `2` and `4`, and common multiplier ideal `4 Z`
- [Cl40_08_ExactIndex.lean](./Cl40_08_ExactIndex.lean) — equivalence `InLieSpan8 X <-> InLieSpan5 X` and bijection `CompressedQuotient <-> Fin (2 ^ 50)`
- [EvenIntegralLattice.lean](./EvenIntegralLattice.lean) — general `4 * A` skew-symmetric matrix sandwich theorem `sandwich_four_skew` in `InLieSpan`
- [EvenClifford_01a_SumBase.lean](./EvenClifford_01a_SumBase.lean) — parametric base for `N = 2m`, paired rotations, `InLatticeInv`, 16D `Cl(4, 0)` realization (`m = 8`), and star spanning tree
- [EvenClifford_05_ExactQuotient.lean](./EvenClifford_05_ExactQuotient.lean) — `InGeneratedLattice m <-> InLatticeInv m`, `BitSyndrome m`, `packBitSyndrome m`, and canonical representatives `repMatrix m`
- [EvenClifford_06_Bridge.lean](./EvenClifford_06_Bridge.lean) — three-way lattice equivalence, coset classification, dimension separation (`17, 50, 65`), and inclusion of `cl40LieGens` on `Z^16` into `StarSpanningLattice 8`
- [EvenClifford_07_ExactIndex.lean](./EvenClifford_07_ExactIndex.lean) — explicit ranking `rank` / `unrank` and bijection `PairedQuotient m <-> Fin (2 ^ (m * m + 1))`
- [EvenClifford_08_GroupLawAndHigher.lean](./EvenClifford_08_GroupLawAndHigher.lean) — carry-coupled group law `syndromeAdd`, order-4 element `unitAnti0`, higher even `n >= 4` thresholds, and `phiZ4`
- [CliffordOdd_Blocks-v7.lean](./CliffordOdd_Blocks-v7.lean) — odd-`n` block centralizer classification (`n = 3 mod 4` and `n = 1 mod 4`), dyadic Lie closure, and basis indexing `listingEpsNegOne`
- [.github/workflows/lean.yml](./.github/workflows/lean.yml) — automated dependency-ordered Lean 4 compilation and zero-`sorry` / zero-custom-`axiom` check

## Verified Theorems

### Compressed `Cl(4, 0)` in `so(14)` (`m = 7`)

- `Kritov01.compression_defect_equals_two`, `Kritov01.no_global_linearization_at_compression_defect`, `Kritov01.classical_limit_recovers_associativity` — kernel defect `2` on the 14-dimensional subspace and tangent limit at `0`
- `IntegralLatticeCl40.four_F013_in_L5`, `Cl40GenCheck.two_F013_not_inv9`, `IntegralLatticeCl40.multiple_F013_iff`, `IntegralLatticeCl40.exact_F_zero_thirteen` — sharp `4 Z` threshold on `F(0, 13)`
- `IntegralLatticeCl40.all_91_256_in_L5` — uniform spanning-tree generation across all 91 basis pairs
- `Bridge14.compressed_iff_paired`, `Bridge14.compressed_threshold`, `Bridge14.common_multiplier_iff`, `Bridge14.all_91_four` — exact multipliers `2` (non-complementary) and `4` (complementary)
- `Cl40ExactIndex.eight_iff_five`, `Cl40ExactIndex.eight_iff_paired`, `Cl40ExactIndex.cl40_exact_index` — explicit bijection with `Fin (2 ^ 50)` (`1125899906842624`)

### General Even `N = 2m` and Odd `n >= 3`

- `EvenIntegralLattice.sandwich_four_skew` — general `4 * A` bound for skew-symmetric integer matrices
- `EvenClifford01a.inGeneratedLattice_iff_starSpanning`, `EvenClifford05ExactQuotient.inGeneratedLattice_iff_inLatticeInv`, `EvenClifford06Bridge.exact_quotient_bridge_certificate` — equivalence of star spanning tree, generated lattice, and `InLatticeInv m` for `m >= 2`
- `EvenClifford07ExactIndex.pairedBitsBijection`, `EvenClifford07ExactIndex.paired_exact_index` — exact quotient cardinality `2 ^ (m * m + 1)`
- `EvenClifford08GroupLawAndHigher.decodeBitSyndrome_matAdd`, `EvenClifford08GroupLawAndHigher.unitAnti0_order_four`, `EvenClifford08GroupLawAndHigher.higher_even_pair_threshold`, `EvenClifford08GroupLawAndHigher.phiZ4_add_of_tail_even` — carry addition law, order-4 element, higher even thresholds, and `Z / 4Z` projection
- `CliffordOdd.CliffordOddStep18.odd_complete_certificate`, `CliffordOddStep20b2.inDyadicLie_iff_isAdmissibleBlock`, `CliffordOddStep23d.listingEpsNegOne` — odd-`n` block decomposition and basis enumeration

## Local Verification

Compile any module into `build/` with `LEAN_PATH=build`:

```text
mkdir -p build
lean -o build/EvenClifford_01a_SumBase.olean EvenClifford_01a_SumBase.lean
LEAN_PATH=build lean -o build/EvenClifford_05_ExactQuotient.olean EvenClifford_05_ExactQuotient.lean
LEAN_PATH=build lean -o build/EvenClifford_06_Bridge.olean EvenClifford_06_Bridge.lean
LEAN_PATH=build lean -o build/EvenClifford_07_ExactIndex.olean EvenClifford_07_ExactIndex.lean
LEAN_PATH=build lean -o build/EvenClifford_08_GroupLawAndHigher.lean EvenClifford_08_GroupLawAndHigher.lean
```
