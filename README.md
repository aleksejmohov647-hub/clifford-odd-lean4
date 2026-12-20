clifford-odd-lean4

Standalone Lean 4 formalization (Init only, no Mathlib, compiled with lake build --wfail).
Actions | CliffordOdd.lean | GeneralParity.lean | OddMat.lean | ParityLatticeBridge.lean | lakefile.toml

Repository Layout


File	Role
CliffordOdd.lean
	Root library module built by default
CliffordOdd/OddMat.lean
	Frozen prototype and finite check for n = 4 (14 x 14 compressed matrices, ranks 14, 17, 18)
CliffordOdd/GeneralParity.lean
	General-n parity split (+1/-1 vs +2/-2) and cubic defect support
CliffordOdd/ParityLatticeBridge.lean
	Equivalence of foldl and recursive sums, plus preservation of 2^k factors under matrix commutators
lakefile.toml
	Lake configuration (defaultTargets = ["CliffordOdd"])
lean-toolchain
	Pinned Lean 4 toolchain version

Repository LayoutЭкспортировать в Таблицы

Verified Results


1. General Parity Split (CliffordOdd/GeneralParity.lean)

Namespace: CliffordGeneralParity
For any n : Nat and any sign 2-cochain F : BasisIdx n -> BasisIdx n -> Int with values in {1, -1}, compressed left and right generator actions are defined on the working subspace WorkIdx n = Fin (2 ^ n - 2) (dropping 0 and 2 ^ n - 1):
• matComm_LR_entry and matComm_LR_interior_entry: exact entry formula for matComm (compressedL F a) (compressedR F b) i j and its factorization via 1 - coboundary3 F (genIdx a) (embedWork j) (genIdx b).
• matComm_LR_odd_iff_single_boundary: odd entries (natAbs % 2 = 1) occur if and only if exactly one intermediate step hits the boundary {0, 2 ^ n - 1}.
• matComm_LR_pm_two_iff_interior_defect: entries equal to 2 or -2 occur if and only if both intermediate steps stay inside WorkIdx n and coboundary3 F (genIdx a) (embedWork j) (genIdx b) = -1.
• CubicSupport.coboundaryBit_gen_eq_defectSupport, cubic_comm_pm_two_iff_defectSupport, and cubic_comm_no_pm_two_of_support_false: for cubicCochain a b c, entries equal to 2 or -2 vanish whenever p.val != a.val or (q.val != b.val /\ q.val != c.val).
• matComm_two_two_eq_four: commuting two matrices scaled by 2 yields 4 * matComm A B i j.

2. Sum Equivalence and 2^k Scaling (CliffordOdd/ParityLatticeBridge.lean)

Namespace: ParityLatticeBridge
• sumFold_eq_sumRec: proves equality between foldl over List.finRange m and natural-number recursion sumRec.
• matCommRec_scale_both and matCommRec_pow_two: proves preservation of scalar products and powers of two 2 ^ a * 2 ^ b = 2 ^ (a + b) under matCommRec without division by 2.
• matCommRec_two_two_eq_four, matCommRec_pow_two_left, and matCommRec_four_left: specializes to 2 * 2 = 4 and propagation of 2 ^ a and 4 on the left argument of matCommRec.

3. Base Case Prototype (CliffordOdd/OddMat.lean)

Frozen computational prototype for n = 4 (Fin 16 basis, Fin 14 working subspace).

Build

bash
lake build --wfail
Используйте код с осторожностью.
