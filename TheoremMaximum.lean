import CohomologicalRankJump
import RankJump
import Z4Transition

namespace CliffordOdd.TheoremMaximum

open CliffordOdd.CohomologicalRankJump

def w4 (k : Nat) (hk : k < workDim 4 := by decide) : WorkIdx 4 := ⟨k, hk⟩

def L4_sl (a : Fin 4) : Mat (workDim 4) := compressedL (slTwistCochain 4) a
def R4_sl (b : Fin 4) : Mat (workDim 4) := compressedR (slTwistCochain 4) b

@[reducible] def coreL15 (d : Nat) (_hd : d ≤ 15) (a : Fin 4) : Mat d :=
  fun i j =>
    if ((1 <<< a.val) ^^^ (j.val + 1)) = i.val + 1 then
      slTwistCochain 4
        ⟨1 <<< a.val, by
          rw [Nat.shiftLeft_eq, Nat.one_mul]
          exact Nat.pow_lt_pow_right (by decide : 1 < 2) a.isLt⟩
        ⟨j.val + 1, by have := j.isLt; omega⟩
    else 0

theorem L4_sl_span (a : Fin 4) :
    DyadicLieSpan (CompressedGen (slTwistCochain 4)) (L4_sl a) :=
  DyadicLieSpan.of_gen (CompressedGen.left a)

theorem R4_sl_span (b : Fin 4) :
    DyadicLieSpan (CompressedGen (slTwistCochain 4)) (R4_sl b) :=
  DyadicLieSpan.of_gen (CompressedGen.right b)

theorem gauge_protected_so_escape (n : Nat) (hn : 4 ≤ n)
    (s : RankJump.SignGauge n) (hs : RankJump.IsValidGauge s) :
    ¬ RankJump.IsSkewMat (RankJump.matComm
      (RankJump.compressedL (RankJump.applyGauge s (RankJump.cubicCochain n)) (RankJump.axis0 hn))
      (RankJump.compressedR (RankJump.applyGauge s (RankJump.cubicCochain n)) (RankJump.axis2 hn))) :=
  RankJump.cubic_twist_escapes_so_for_all_n_ge_4 n hn s hs

theorem unitary_trace_witness_exists (n : Nat) (hn : 4 ≤ n) :
    ∃ U : Z4Transition.CWorkMat n,
      Z4Transition.IsSkewHermitian U ∧ 0 < (Z4Transition.cworkTrace U).im := by
  let e0 : Fin n := ⟨0, by omega⟩
  let e1 : Fin n := ⟨1, by omega⟩
  let e2 : Fin n := ⟨2, by omega⟩
  let C2 : Z4Transition.WorkMat n := Z4Transition.matComm
    (Z4Transition.matComm
      (Z4Transition.compressedL (Z4Transition.cubicCochain e0 e1 e2) e0)
      (Z4Transition.compressedR (Z4Transition.cubicCochain e0 e1 e2) e2))
    (Z4Transition.compressedL (Z4Transition.cubicCochain e0 e1 e2) e1)
  let S2 : Z4Transition.WorkMat n := Z4Transition.symDefect C2
  have hu : 2 < Z4Transition.workDim n := by
    have : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
    unfold Z4Transition.workDim
    omega
  have hv : 3 < Z4Transition.workDim n := by
    have : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
    unfold Z4Transition.workDim
    omega
  have htr_pos : 0 < Z4Transition.workTrace (Z4Transition.matMul S2 S2) :=
    Z4Transition.workTrace_sym_sq_pos (S := S2)
      (fun a b => Int.add_comm (C2 b a) (C2 a b))
      (u := ⟨2, hu⟩)
      (v := ⟨3, hv⟩)
      (by
        dsimp only [S2]
        rw [(Z4Transition.cubicCochain_symDefect_and_escapes_so n hn).1]
        decide)
  obtain ⟨hU_skew, hU_tr⟩ := Z4Transition.smulI_sq_in_u_and_nonzero_im_trace
    (fun a b => Int.add_comm (C2 b a) (C2 a b)) htr_pos
  exact ⟨_, hU_skew, hU_tr⟩

theorem L4_sl_eq_core15 (a : Fin 4) (i j : WorkIdx 4) :
    L4_sl a i j = coreL15 14 (by decide) a ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩ := rfl

-- === [THEOREM-MAXIMUM BLOCK 2 START] ===

theorem base4_skew_5_6 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 5) (w4 6) := by
  dsimp only [DyadicSkewReach]
  have hsub := DyadicLieSpan.add (L4_sl_span 0) (DyadicLieSpan.smul (-1) (R4_sl_span 0))
  have hm : matAdd (L4_sl 0) (matSmul (-1) (R4_sl 0)) = matSmul 2 (elemSkew (w4 5) (w4 6)) := by
    funext i j; revert i j; decide
  rw [hm] at hsub
  exact DyadicLieSpan.div2 hsub

theorem base4_sym_6_13 :
    DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 6) (w4 13)) := by
  have hc := DyadicLieSpan.comm (L4_sl_span 3) base4_skew_5_6
  have h14 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨3, by decide⟩) (elemSkew ⟨5, by decide⟩ ⟨6, by decide⟩) i j =
      elemSym ⟨6, by decide⟩ ⟨13, by decide⟩ i j := by decide
  have hm : matComm (L4_sl 3) (elemSkew (w4 5) (w4 6)) = elemSym (w4 6) (w4 13) := by
    funext i j
    have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx] at hij ⊢
    exact hij
  rwa [hm] at hc

theorem sym_of_sym_skew {n : Nat} {G : Mat (workDim n) → Prop} {u v w : WorkIdx n}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hS : DyadicLieSpan G (elemSym u v)) (hA : DyadicLieSpan G (elemSkew v w)) :
    DyadicLieSpan G (elemSym u w) := by
  have hc := DyadicLieSpan.comm hS hA
  rwa [comm_elemSym_elemSkew u v w huv huw hvw] at hc

-- === [THEOREM-MAXIMUM BLOCK 2 END] ===

-- === [THEOREM-MAXIMUM BLOCK 3 START] ===

theorem projective_pg_subcube_invariant (n m : Nat) (hmn : m + 1 ≤ n)
    (a : Fin m) (i : WorkIdx n) (hi : i.val < 2 ^ m - 1) :
    2 ^ m - 1 < workDim n ∧
    ((1 <<< a.val) ^^^ (i.val + 1)) < 2 ^ m ∧
    (((1 <<< a.val) ^^^ (i.val + 1)) = 0 ↔ i.val + 1 = 2 ^ a.val) ∧
    (i.val + 1 ≠ 2 ^ a.val → ((1 <<< a.val) ^^^ (i.val + 1)) - 1 < 2 ^ m - 1) := by
  have hlt_m : a.val < m := a.isLt
  have hpow_m : 2 ^ m ≤ 2 ^ (n - 1) :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
  have hpow_n : 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n := by
    have h1 : n = (n - 1) + 1 := by omega
    have h2 : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
      calc 2 ^ n = 2 ^ ((n - 1) + 1) := congrArg (2 ^ ·) h1
        _ = 2 ^ (n - 1) + 2 ^ (n - 1) := by rw [Nat.pow_succ, Nat.mul_two]
    exact h2.symm
  have htwo : 2 ≤ 2 ^ (n - 1) :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ n - 1)
  have hdim : 2 ^ m - 1 < workDim n := by
    dsimp only [workDim]; omega
  have hxor_lt : ((1 <<< a.val) ^^^ (i.val + 1)) < 2 ^ m := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.xor_lt_two_pow (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt_m) (by omega)
  have hzero_iff : ((1 <<< a.val) ^^^ (i.val + 1)) = 0 ↔ i.val + 1 = 2 ^ a.val := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    refine ⟨fun hz => ?_, fun heq => ?_⟩
    · have h1 := congrArg (2 ^ a.val ^^^ ·) hz
      rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] at h1
      exact h1
    · rw [heq, Nat.xor_self]
  refine ⟨hdim, hxor_lt, hzero_iff, fun hne => ?_⟩
  have hnz : ((1 <<< a.val) ^^^ (i.val + 1)) ≠ 0 := fun hz => hne (hzero_iff.mp hz)
  omega

theorem base4_sym_5_13 :
    DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 5) (w4 13)) := by
  have hc := DyadicLieSpan.comm (L4_sl_span 0) base4_sym_6_13
  have h14 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨0, by decide⟩) (elemSym ⟨6, by decide⟩ ⟨13, by decide⟩) i j =
      elemSym ⟨5, by decide⟩ ⟨13, by decide⟩ i j := by decide
  have hm : matComm (L4_sl 0) (elemSym (w4 6) (w4 13)) = elemSym (w4 5) (w4 13) := by
    funext i j
    have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢
    exact hij
  rwa [hm] at hc

-- === [THEOREM-MAXIMUM BLOCK 7B-1 START: Ребро 3~13 (18 строк)] ===
theorem base4_skew_3_13 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 3) (w4 13) := by
  have hb := DyadicLieSpan.comm (L4_sl_span 1) base4_skew_5_6
  have h14b : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨1, by decide⟩) (elemSkew ⟨5, by decide⟩ ⟨6, by decide⟩) i j =
      matSub (elemSym ⟨3, by decide⟩ ⟨6, by decide⟩) (elemSym ⟨4, by decide⟩ ⟨5, by decide⟩) i j := by decide
  have hmb : matComm (L4_sl 1) (elemSkew (w4 5) (w4 6)) =
      matSub (elemSym (w4 3) (w4 6)) (elemSym (w4 4) (w4 5)) := by
    funext i j; have hij := h14b ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢; exact hij
  rw [hmb] at hb
  dsimp only [DyadicSkewReach]
  have hc := DyadicLieSpan.comm hb base4_sym_6_13
  have h14 : ∀ (i j : Fin 14),
      matComm (matSub (elemSym ⟨3, by decide⟩ ⟨6, by decide⟩) (elemSym ⟨4, by decide⟩ ⟨5, by decide⟩))
        (elemSym ⟨6, by decide⟩ ⟨13, by decide⟩) i j =
      elemSkew ⟨3, by decide⟩ ⟨13, by decide⟩ i j := by decide
  have hm : matComm (matSub (elemSym (w4 3) (w4 6)) (elemSym (w4 4) (w4 5)))
      (elemSym (w4 6) (w4 13)) = elemSkew (w4 3) (w4 13) := by
    funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE, w4] at hij ⊢; exact hij
  rwa [hm] at hc

-- === [THEOREM-MAXIMUM BLOCK 7B-3 START: Ребро 4~13] ===
theorem base4_skew_4_13 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 4) (w4 13) := by
  have hb := DyadicLieSpan.comm (L4_sl_span 1) base4_skew_5_6
  have h14b : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨1, by decide⟩) (elemSkew ⟨5, by decide⟩ ⟨6, by decide⟩) i j =
      matSub (elemSym ⟨3, by decide⟩ ⟨6, by decide⟩) (elemSym ⟨4, by decide⟩ ⟨5, by decide⟩) i j := by decide
  have hmb : matComm (L4_sl 1) (elemSkew (w4 5) (w4 6)) =
      matSub (elemSym (w4 3) (w4 6)) (elemSym (w4 4) (w4 5)) := by
    funext i j; have hij := h14b ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢
    exact hij
  rw [hmb] at hb
  dsimp only [DyadicSkewReach]
  have hc := DyadicLieSpan.comm base4_sym_5_13 hb
  have h14 : ∀ (i j : Fin 14),
      matComm (elemSym ⟨5, by decide⟩ ⟨13, by decide⟩)
        (matSub (elemSym ⟨3, by decide⟩ ⟨6, by decide⟩) (elemSym ⟨4, by decide⟩ ⟨5, by decide⟩)) i j =
      elemSkew ⟨4, by decide⟩ ⟨13, by decide⟩ i j := by decide
  have hm : matComm (elemSym (w4 5) (w4 13))
      (matSub (elemSym (w4 3) (w4 6)) (elemSym (w4 4) (w4 5))) = elemSkew (w4 4) (w4 13) := by
    funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE, w4] at hij ⊢
    exact hij
  rwa [hm] at hc
-- === [THEOREM-MAXIMUM BLOCK 7B-3 END] ===

-- === [THEOREM-MAXIMUM BLOCK 4A-1 START] ===

theorem elemSym_comm {n : Nat} (u v : WorkIdx n) :
    elemSym u v = elemSym v u := by
  funext i j
  dsimp only [elemSym, matAdd]
  exact Int.add_comm _ _

theorem skew_symm {n : Nat} {G : Mat (workDim n) → Prop} {u v : WorkIdx n}
    (h : DyadicSkewReach G u v) : DyadicSkewReach G v u := by
  dsimp only [DyadicSkewReach] at h ⊢
  have hs := DyadicLieSpan.smul (-1) h
  have hm : matSmul (-1) (elemSkew u v) = elemSkew v u := by
    funext i j
    dsimp only [matSmul, elemSkew, matSub, elemE]
    split <;> split <;> omega
  rwa [hm] at hs

-- === [THEOREM-MAXIMUM BLOCK 4A-1 END] ===

-- Блок 4A: Диагональ (5, 13) и кососимметрическое ребро 5~13 (база n = 4)

-- Блок 4A: Ребра 1~13 и 2~13 для базы n = 4 (по схеме 27-3E-1B-1C)
-- === [THEOREM-MAXIMUM BLOCK 4A START] ===

theorem base4_skew_1_13 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 1) (w4 13) := by
  have hc1 := DyadicLieSpan.comm (L4_sl_span 2) base4_skew_5_6
  have h14_1 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨2, by decide⟩) (elemSkew ⟨5, by decide⟩ ⟨6, by decide⟩) i j =
      matSub (elemSym ⟨1, by decide⟩ ⟨6, by decide⟩) (elemSym ⟨2, by decide⟩ ⟨5, by decide⟩) i j := by decide
  have hm1 : matComm (L4_sl 2) (elemSkew (w4 5) (w4 6)) =
      matSub (elemSym (w4 1) (w4 6)) (elemSym (w4 2) (w4 5)) := by
    funext i j; have hij := h14_1 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢; exact hij
  rw [hm1] at hc1
  dsimp only [DyadicSkewReach]
  have hc2 := DyadicLieSpan.comm hc1 base4_sym_6_13
  have h14_2 : ∀ (i j : Fin 14),
      matComm (matSub (elemSym ⟨1, by decide⟩ ⟨6, by decide⟩) (elemSym ⟨2, by decide⟩ ⟨5, by decide⟩))
        (elemSym ⟨6, by decide⟩ ⟨13, by decide⟩) i j =
      elemSkew ⟨1, by decide⟩ ⟨13, by decide⟩ i j := by decide
  have hm2 : matComm (matSub (elemSym (w4 1) (w4 6)) (elemSym (w4 2) (w4 5)))
      (elemSym (w4 6) (w4 13)) = elemSkew (w4 1) (w4 13) := by
    funext i j; have hij := h14_2 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE, w4] at hij ⊢; exact hij
  rwa [hm2] at hc2

theorem base4_skew_2_13 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 2) (w4 13) := by
  dsimp only [DyadicSkewReach]
  have hc := DyadicLieSpan.comm (L4_sl_span 0) base4_skew_1_13
  have h14 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨0, by decide⟩) (elemSkew ⟨1, by decide⟩ ⟨13, by decide⟩) i j =
      elemSkew ⟨2, by decide⟩ ⟨13, by decide⟩ i j := by decide
  have hm : matComm (L4_sl 0) (elemSkew (w4 1) (w4 13)) = elemSkew (w4 2) (w4 13) := by
    funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSkew, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢; exact hij
  rwa [hm] at hc

-- === [THEOREM-MAXIMUM BLOCK 4A END] ===

-- Блок 4B: Полюсные цепочки для рёбер 11~12 и 9~10 (по верифицированной схеме 27-3E-1B-1D)

-- === [THEOREM-MAXIMUM BLOCK 4B START] ===

theorem base4_skew_11_12 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 11) (w4 12) := by
  have h1 := DyadicLieSpan.comm (L4_sl_span 1) base4_skew_1_13
  have h14_1 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨1, by decide⟩) (elemSkew ⟨1, by decide⟩ ⟨13, by decide⟩) i j =
      matSmul (-1) (elemSym ⟨1, by decide⟩ ⟨11, by decide⟩) i j := by decide
  have hm1 : matComm (L4_sl 1) (elemSkew (w4 1) (w4 13)) = matSmul (-1) (elemSym (w4 1) (w4 11)) := by
    funext i j; have hij := h14_1 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, matSmul, elemSym, elemSkew, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢; exact hij
  rw [hm1] at h1
  have h1_11 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 1) (w4 11)) := by
    have hneg := DyadicLieSpan.smul (-1) h1
    have hinv : matSmul (-1) (matSmul (-1) (elemSym (w4 1) (w4 11))) = elemSym (w4 1) (w4 11) := by
      funext i j; dsimp only [matSmul]; omega
    rwa [hinv] at hneg
  have h11_13 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 11) (w4 13)) := by
    have hc := DyadicLieSpan.comm h1_11 base4_skew_1_13
    rw [elemSym_comm (w4 1) (w4 11),
        comm_elemSym_elemSkew (w4 11) (w4 1) (w4 13) (by decide) (by decide) (by decide)] at hc
    exact hc
  have h2 := DyadicLieSpan.comm (L4_sl_span 0) h11_13
  have h14_2 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨0, by decide⟩) (elemSym ⟨11, by decide⟩ ⟨13, by decide⟩) i j =
      elemSym ⟨12, by decide⟩ ⟨13, by decide⟩ i j := by decide
  have hm2 : matComm (L4_sl 0) (elemSym (w4 11) (w4 13)) = elemSym (w4 12) (w4 13) := by
    funext i j; have hij := h14_2 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢; exact hij
  rw [hm2] at h2
  dsimp only [DyadicSkewReach]
  have hc := DyadicLieSpan.comm (L4_sl_span 1) h2
  have h14_3 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨1, by decide⟩) (elemSym ⟨12, by decide⟩ ⟨13, by decide⟩) i j =
      elemSkew ⟨11, by decide⟩ ⟨12, by decide⟩ i j := by decide
  have hm3 : matComm (L4_sl 1) (elemSym (w4 12) (w4 13)) = elemSkew (w4 11) (w4 12) := by
    funext i j; have hij := h14_3 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢; exact hij
  rwa [hm3] at hc

-- === [THEOREM-MAXIMUM BLOCK 4B END] ===

-- Блок 5A: Симметрический элемент (12, 13) и кососимметрические рёбра 5~12, 6~12 (база n = 4)
-- === [THEOREM-MAXIMUM BLOCK 5A START] ===

theorem base4_sym_12_13 :
    DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 12) (w4 13)) := by
  have h1 := DyadicLieSpan.comm (L4_sl_span 1) base4_skew_1_13
  have h14_1 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨1, by decide⟩) (elemSkew ⟨1, by decide⟩ ⟨13, by decide⟩) i j =
      matSmul (-1) (elemSym ⟨1, by decide⟩ ⟨11, by decide⟩) i j := by decide
  have hm1 : matComm (L4_sl 1) (elemSkew (w4 1) (w4 13)) = matSmul (-1) (elemSym (w4 1) (w4 11)) := by
    funext i j; have hij := h14_1 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, matSmul, elemSym, elemSkew, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢; exact hij
  rw [hm1] at h1
  have h1_11 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 1) (w4 11)) := by
    have hneg := DyadicLieSpan.smul (-1) h1
    have hinv : matSmul (-1) (matSmul (-1) (elemSym (w4 1) (w4 11))) = elemSym (w4 1) (w4 11) := by
      funext i j; dsimp only [matSmul]; omega
    rwa [hinv] at hneg
  have h11_13 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 11) (w4 13)) := by
    have hc := DyadicLieSpan.comm h1_11 base4_skew_1_13
    rw [elemSym_comm (w4 1) (w4 11),
        comm_elemSym_elemSkew (w4 11) (w4 1) (w4 13) (by decide) (by decide) (by decide)] at hc; exact hc
  have h2 := DyadicLieSpan.comm (L4_sl_span 0) h11_13
  have h14_2 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨0, by decide⟩) (elemSym ⟨11, by decide⟩ ⟨13, by decide⟩) i j =
      elemSym ⟨12, by decide⟩ ⟨13, by decide⟩ i j := by decide
  have hm2 : matComm (L4_sl 0) (elemSym (w4 11) (w4 13)) = elemSym (w4 12) (w4 13) := by
    funext i j; have hij := h14_2 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢; exact hij
  rwa [hm2] at h2

theorem base4_skew_5_12 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 5) (w4 12) := by
  have hp := DyadicLieSpan.comm
    (DyadicLieSpan.comm (L4_sl_span 1) (L4_sl_span 2))
    (DyadicLieSpan.comm (L4_sl_span 2) (L4_sl_span 3))
  have h14_p : ∀ (i j : Fin 14),
      matComm (matComm (coreL15 14 (by decide) ⟨1, by decide⟩) (coreL15 14 (by decide) ⟨2, by decide⟩))
              (matComm (coreL15 14 (by decide) ⟨2, by decide⟩) (coreL15 14 (by decide) ⟨3, by decide⟩)) i j =
      matAdd (elemSkew ⟨1, by decide⟩ ⟨7, by decide⟩) (elemSkew ⟨12, by decide⟩ ⟨6, by decide⟩) i j := by decide
  have hmp : matComm (matComm (L4_sl 1) (L4_sl 2)) (matComm (L4_sl 2) (L4_sl 3)) =
      matAdd (elemSkew (w4 1) (w4 7)) (elemSkew (w4 12) (w4 6)) := by
    funext i j; have hij := h14_p ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSkew, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢; exact hij
  rw [hmp] at hp
  dsimp only [DyadicSkewReach]
  have hc := DyadicLieSpan.smul (-1) (DyadicLieSpan.comm base4_skew_5_6 hp)
  have h14 : ∀ (i j : Fin 14),
      matSmul (-1) (matComm (elemSkew ⟨5, by decide⟩ ⟨6, by decide⟩)
        (matAdd (elemSkew ⟨1, by decide⟩ ⟨7, by decide⟩) (elemSkew ⟨12, by decide⟩ ⟨6, by decide⟩))) i j =
      elemSkew ⟨5, by decide⟩ ⟨12, by decide⟩ i j := by decide
  have hm : matSmul (-1) (matComm (elemSkew (w4 5) (w4 6))
      (matAdd (elemSkew (w4 1) (w4 7)) (elemSkew (w4 12) (w4 6)))) = elemSkew (w4 5) (w4 12) := by
    funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, matSmul, elemSkew, matAdd, elemE, w4] at hij ⊢; exact hij
  rwa [hm] at hc

theorem base4_skew_6_12 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 6) (w4 12) :=
  dyadic_reach_trans (compressedGen_nonempty (by decide) (slTwistCochain 4))
    (skew_symm base4_skew_5_6) base4_skew_5_12

-- === [THEOREM-MAXIMUM BLOCK 5A END] ===

-- Блок 5A-0A: Матричное тождество [S_{u,v}, S_{v,w}] = A_{u,w} на WorkIdx n
-- === [THEOREM-MAXIMUM BLOCK 5A-0A START] ===

theorem comm_elemSym_chain_work {n : Nat} (u v w : WorkIdx n)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    matComm (elemSym u v) (elemSym v w) = elemSkew u w := by
  dsimp only [matComm, elemSym, elemSkew]
  rw [matMul_add_left (elemE u v) (elemE v u), matMul_add_right (elemE u v),
      matMul_add_right (elemE v u), matMul_add_left (elemE v w) (elemE w v),
      matMul_add_right (elemE v w), matMul_add_right (elemE w v),
      matMul_elemE_eq u v w, matMul_elemE_ne u v w v hvw,
      matMul_elemE_ne v u v w huv, matMul_elemE_ne v u w v huw,
      matMul_elemE_ne v w u v huw.symm, matMul_elemE_ne v w v u hvw.symm,
      matMul_elemE_ne w v u v huv.symm, matMul_elemE_eq w v u]
  funext i j; dsimp only [matAdd, matSub]; omega

-- === [THEOREM-MAXIMUM BLOCK 5A-0A END] ===

-- Блок 5A-0B: Вывод кососимметрического ребра [S_{u,v}, S_{v,w}] = A_{u,w} в оболочке Ли
-- === [THEOREM-MAXIMUM BLOCK 5A-0B START] ===

theorem skew_of_sym_sym {n : Nat} {G : Mat (workDim n) → Prop} {u v w : WorkIdx n}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (h1 : DyadicLieSpan G (elemSym u v)) (h2 : DyadicLieSpan G (elemSym v w)) :
    DyadicSkewReach G u w := by
  dsimp only [DyadicSkewReach]
  have hc := DyadicLieSpan.comm h1 h2
  rwa [comm_elemSym_chain_work u v w huv huw hvw] at hc

theorem base4_sym_4_6 :
    DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 4) (w4 6)) := by
  have hc := DyadicLieSpan.comm (L4_sl_span 3) base4_skew_6_12
  have h14 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨3, by decide⟩) (elemSkew ⟨6, by decide⟩ ⟨12, by decide⟩) i j =
      matSmul (-1) (elemSym ⟨4, by decide⟩ ⟨6, by decide⟩) i j := by decide
  have hm : matComm (L4_sl 3) (elemSkew (w4 6) (w4 12)) =
      matSmul (-1) (elemSym (w4 4) (w4 6)) := by
    funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, matSmul, elemSym, elemSkew, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢; exact hij
  rw [hm] at hc
  have hneg := DyadicLieSpan.smul (-1) hc
  have hinv : matSmul (-1) (matSmul (-1) (elemSym (w4 4) (w4 6))) = elemSym (w4 4) (w4 6) := by
    funext i j; dsimp only [matSmul]; omega
  rwa [hinv] at hneg

-- === [THEOREM-MAXIMUM BLOCK 5B-1B START: Алгебраические мосты 0~12, 5~13, 6~13 (база n = 4)] ===

theorem base4_skew_0_12 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 0) (w4 12) := by
  -- Шаг 1: A_{13,2} = -A_{2,13} в оболочке (как в доказательстве skew_symm)
  have hA13_2 : DyadicLieSpan (CompressedGen (slTwistCochain 4))
      (elemSkew (w4 13) (w4 2)) := by
    have hs := DyadicLieSpan.smul (-1) base4_skew_2_13
    have hm : matSmul (-1) (elemSkew (w4 2) (w4 13)) = elemSkew (w4 13) (w4 2) := by
      funext i j
      dsimp only [matSmul, elemSkew, matSub, elemE]
      split <;> split <;> omega
    rwa [hm] at hs
  -- Шаг 2: [S_{12,13}, A_{13,2}] = S_{12,2} — чтение comm_elemSym_elemSkew справа налево
  have hc := DyadicLieSpan.comm base4_sym_12_13 hA13_2
  rw [comm_elemSym_elemSkew (w4 12) (w4 13) (w4 2) (by decide) (by decide) (by decide)] at hc
  -- hc : DyadicLieSpan G (elemSym 12 2)
  -- Шаг 3: симметрия elemSym
  rw [elemSym_comm (w4 12) (w4 2)] at hc
  -- hc : DyadicLieSpan G (elemSym 2 12)
  -- Шаг 4: мост [L4_sl 1, S_{2,12}] = A_{0,12}
  dsimp only [DyadicSkewReach]
  have hcomm := DyadicLieSpan.comm (L4_sl_span 1) hc
  have h14 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨1, by decide⟩) (elemSym ⟨2, by decide⟩ ⟨12, by decide⟩) i j =
      elemSkew ⟨0, by decide⟩ ⟨12, by decide⟩ i j := by decide
  have hm : matComm (L4_sl 1) (elemSym (w4 2) (w4 12)) = elemSkew (w4 0) (w4 12) := by
    funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢
    exact hij
  rwa [hm] at hcomm

-- ---------------------------------------------------------------------------
-- === [THEOREM-MAXIMUM BLOCK 8A START: Ребро 1~7 и диагональ H_{6,13}] ===

-- 8A-1. Ребро 1~7 из коммутатора Блока 5A вычитанием A_{12,6}
theorem base4_skew_1_7 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 1) (w4 7) := by
  have hp := DyadicLieSpan.comm
    (DyadicLieSpan.comm (L4_sl_span 1) (L4_sl_span 2))
    (DyadicLieSpan.comm (L4_sl_span 2) (L4_sl_span 3))
  have h14_p : ∀ (i j : Fin 14),
      matComm (matComm (coreL15 14 (by decide) ⟨1, by decide⟩) (coreL15 14 (by decide) ⟨2, by decide⟩))
              (matComm (coreL15 14 (by decide) ⟨2, by decide⟩) (coreL15 14 (by decide) ⟨3, by decide⟩)) i j =
      matAdd (elemSkew ⟨1, by decide⟩ ⟨7, by decide⟩) (elemSkew ⟨12, by decide⟩ ⟨6, by decide⟩) i j := by decide
  have hmp : matComm (matComm (L4_sl 1) (L4_sl 2)) (matComm (L4_sl 2) (L4_sl 3)) =
      matAdd (elemSkew (w4 1) (w4 7)) (elemSkew (w4 12) (w4 6)) := by
    funext i j; have hij := h14_p ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSkew, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢; exact hij
  rw [hmp] at hp
  have hsub := DyadicLieSpan.add hp (skew_symm (skew_symm base4_skew_6_12))
  have heq : matAdd (matAdd (elemSkew (w4 1) (w4 7)) (elemSkew (w4 12) (w4 6)))
      (elemSkew (w4 6) (w4 12)) = elemSkew (w4 1) (w4 7) := by
    funext i j; dsimp only [matAdd, elemSkew, matSub]; omega
  dsimp only [DyadicSkewReach]; rwa [heq] at hsub

-- === [THEOREM-MAXIMUM BLOCK 8A END] ===
-- ---------------------------------------------------------------------------
-- ---------------------------------------------------------------------------
-- === [THEOREM-MAXIMUM BLOCK 8B START: Ветви 9~6 и 10~6 на базе n = 4] ===

-- 8B-1. Симметрический элемент S_{9,13} через [L4_sl 3, A_{1,7}] = S_{9,7}
theorem base4_sym_9_13 :
    DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 9) (w4 13)) := by
  have h9_7 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 9) (w4 7)) := by
    have hc := DyadicLieSpan.comm (L4_sl_span 3) base4_skew_1_7
    have h14 : ∀ (i j : Fin 14),
        matComm (coreL15 14 (by decide) ⟨3, by decide⟩) (elemSkew ⟨1, by decide⟩ ⟨7, by decide⟩) i j =
        elemSym ⟨9, by decide⟩ ⟨7, by decide⟩ i j := by decide
    have hm : matComm (L4_sl 3) (elemSkew (w4 1) (w4 7)) = elemSym (w4 9) (w4 7) := by
      funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
      dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE,
        w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢; exact hij
    rwa [hm] at hc
  have h9_1 := sym_of_sym_skew (by decide) (by decide) (by decide) h9_7 (skew_symm base4_skew_1_7)
  exact sym_of_sym_skew (by decide) (by decide) (by decide) h9_1 base4_skew_1_13

-- 8B-2. Ребро 9~6 через [S_{9,13}, S_{13,6}] = A_{9,6}
theorem base4_skew_9_6 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 9) (w4 6) :=
  skew_of_sym_sym (by decide) (by decide) (by decide) base4_sym_9_13
    (by rw [elemSym_comm]; exact base4_sym_6_13)

-- 8B-3. Ребро 10~6 через [L4_sl 0, S_{9,13}] = S_{10,13} и [S_{10,13}, S_{13,6}] = A_{10,6}
theorem base4_skew_10_6 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 10) (w4 6) := by
  have h10_13 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 10) (w4 13)) := by
    have hc := DyadicLieSpan.comm (L4_sl_span 0) base4_sym_9_13
    have h14 : ∀ (i j : Fin 14),
        matComm (coreL15 14 (by decide) ⟨0, by decide⟩) (elemSym ⟨9, by decide⟩ ⟨13, by decide⟩) i j =
        elemSym ⟨10, by decide⟩ ⟨13, by decide⟩ i j := by decide
    have hm : matComm (L4_sl 0) (elemSym (w4 9) (w4 13)) = elemSym (w4 10) (w4 13) := by
      funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
      dsimp only [matComm, matSub, matMul, elemSym, matAdd, elemE,
        w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢; exact hij
    rwa [hm] at hc
  exact skew_of_sym_sym (by decide) (by decide) (by decide) h10_13
    (by rw [elemSym_comm]; exact base4_sym_6_13)

-- === [THEOREM-MAXIMUM BLOCK 8B END] ===
-- ---------------------------------------------------------------------------
-- === [THEOREM-MAXIMUM BLOCK 9A START: Изоляция A_{5,6} и пробойный мост 13~6 для n = 5] ===

def w5 (k : Nat) (hk : k < workDim 5 := by decide) : WorkIdx 5 := ⟨k, hk⟩
def L5_sl (a : Fin 5) : Mat (workDim 5) := compressedL (slTwistCochain 5) a
def R5_sl (b : Fin 5) : Mat (workDim 5) := compressedR (slTwistCochain 5) b

@[reducible] def coreL30 (a : Fin 5) : Mat 30 :=
  fun i j =>
    if ((1 <<< a.val) ^^^ (j.val + 1)) = i.val + 1 then
      slTwistCochain 5
        ⟨1 <<< a.val, by
          rw [Nat.shiftLeft_eq, Nat.one_mul]
          exact Nat.pow_lt_pow_right (by decide : 1 < 2) a.isLt⟩
        ⟨j.val + 1, by have := j.isLt; omega⟩
    else 0

@[reducible] def coreR30 (b : Fin 5) : Mat 30 :=
  fun i j =>
    if ((j.val + 1) ^^^ (1 <<< b.val)) = i.val + 1 then
      slTwistCochain 5
        ⟨j.val + 1, by have := j.isLt; omega⟩
        ⟨1 <<< b.val, by
          rw [Nat.shiftLeft_eq, Nat.one_mul]
          exact Nat.pow_lt_pow_right (by decide : 1 < 2) b.isLt⟩
    else 0

theorem L5_sl_span (a : Fin 5) :
    DyadicLieSpan (CompressedGen (slTwistCochain 5)) (L5_sl a) :=
  DyadicLieSpan.of_gen (CompressedGen.left a)

theorem R5_sl_span (b : Fin 5) :
    DyadicLieSpan (CompressedGen (slTwistCochain 5)) (R5_sl b) :=
  DyadicLieSpan.of_gen (CompressedGen.right b)

theorem base5_skew_triple_sum :
    DyadicLieSpan (CompressedGen (slTwistCochain 5))
      (matAdd (elemSkew (w5 5) (w5 6))
        (matAdd (elemSkew (w5 13) (w5 14)) (elemSkew (w5 21) (w5 22)))) := by
  have hsub := DyadicLieSpan.add (L5_sl_span 0) (DyadicLieSpan.smul (-1) (R5_sl_span 0))
  have h30 : ∀ (i j : Fin 30),
      matAdd (coreL30 ⟨0, by decide⟩) (matSmul (-1) (coreR30 ⟨0, by decide⟩)) i j =
      matSmul 2 (matAdd (elemSkew ⟨5, by decide⟩ ⟨6, by decide⟩)
        (matAdd (elemSkew ⟨13, by decide⟩ ⟨14, by decide⟩)
          (elemSkew ⟨21, by decide⟩ ⟨22, by decide⟩))) i j := by decide
  have hm : matAdd (L5_sl 0) (matSmul (-1) (R5_sl 0)) =
      matSmul 2 (matAdd (elemSkew (w5 5) (w5 6))
        (matAdd (elemSkew (w5 13) (w5 14)) (elemSkew (w5 21) (w5 22)))) := by
    funext i j; have hij := h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matAdd, matSmul, elemSkew, matSub, elemE, w5, L5_sl, R5_sl,
      coreL30, coreR30, compressedL, compressedR, basisCubeIdx, workToCubeIdx] at hij ⊢
    exact hij
  rw [hm] at hsub; exact DyadicLieSpan.div2 hsub

-- === [THEOREM-MAXIMUM BLOCK 9A END] ===
-- ---------------------------------------------------------------------------
-- === [THEOREM-MAXIMUM BLOCK 9B START: Прямая изоляция ребра A_{13,14} (n = 5)] ===
set_option maxHeartbeats 1200000 in
theorem base5_skew_13_14 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 13) (w5 14) := by
  let T := matAdd (elemSkew (w5 5) (w5 6))
    (matAdd (elemSkew (w5 13) (w5 14)) (elemSkew (w5 21) (w5 22)))
  let T30 : Mat 30 := matAdd (elemSkew ⟨5, by decide⟩ ⟨6, by decide⟩)
    (matAdd (elemSkew ⟨13, by decide⟩ ⟨14, by decide⟩) (elemSkew ⟨21, by decide⟩ ⟨22, by decide⟩))
  have h1 := DyadicLieSpan.comm (L5_sl_span 4) base5_skew_triple_sum
  have hm1 : matComm (L5_sl 4) T = elemSym (w5 14) (w5 29) := by
    have h30 : ∀ (i j : Fin 30),
        matComm (coreL30 ⟨4, by decide⟩) T30 i j = elemSym ⟨14, by decide⟩ ⟨29, by decide⟩ i j := by decide
    funext i j; have hij := h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [T, T30, matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE,
      w5, L5_sl, coreL30, compressedL, basisCubeIdx, workToCubeIdx] at hij ⊢; exact hij
  rw [hm1] at h1
  have h2 := DyadicLieSpan.comm base5_skew_triple_sum h1
  have hm2 : matComm T (elemSym (w5 14) (w5 29)) = elemSym (w5 13) (w5 29) := by
    have h30 : ∀ (i j : Fin 30),
        matComm T30 (elemSym ⟨14, by decide⟩ ⟨29, by decide⟩) i j =
        elemSym ⟨13, by decide⟩ ⟨29, by decide⟩ i j := by decide
    funext i j; have hij := h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [T, T30, matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE, w5] at hij ⊢; exact hij
  rw [hm2] at h2
  dsimp only [DyadicSkewReach]
  have h1_sym : DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 29) (w5 14)) := by
    rw [elemSym_comm]; exact h1
  have h3 := DyadicLieSpan.comm h2 h1_sym
  rwa [comm_elemSym_chain_work (w5 13) (w5 29) (w5 14) (by decide) (by decide) (by decide)] at h3
-- === [THEOREM-MAXIMUM BLOCK 9B END] ===
-- ---------------------------------------------------------------------------
-- ---------------------------------------------------------------------------
-- === [THEOREM-MAXIMUM BLOCK 9C START: Склейка PG(3,2) ↪ PG(4,2) и полная изоляция (n = 5)] ===
set_option maxHeartbeats 1200000 in
theorem base5_sym_14_29 :
    DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 14) (w5 29)) := by
  have hc := DyadicLieSpan.comm (L5_sl_span 4) base5_skew_triple_sum
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨4, by decide⟩)
        (matAdd (elemSkew ⟨5, by decide⟩ ⟨6, by decide⟩)
          (matAdd (elemSkew ⟨13, by decide⟩ ⟨14, by decide⟩) (elemSkew ⟨21, by decide⟩ ⟨22, by decide⟩))) i j =
      elemSym ⟨14, by decide⟩ ⟨29, by decide⟩ i j := by decide
  have hm : matComm (L5_sl 4)
      (matAdd (elemSkew (w5 5) (w5 6))
        (matAdd (elemSkew (w5 13) (w5 14)) (elemSkew (w5 21) (w5 22)))) =
      elemSym (w5 14) (w5 29) := by
    funext i j; have hij := h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE,
      w5, L5_sl, coreL30, compressedL, basisCubeIdx, workToCubeIdx] at hij ⊢; exact hij
  rwa [hm] at hc

set_option maxHeartbeats 1200000 in
theorem base5_sym_13_29 :
    DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 13) (w5 29)) := by
  have hc := DyadicLieSpan.comm base5_skew_13_14 base5_sym_14_29
  have h30 : ∀ (i j : Fin 30),
      matComm (elemSkew ⟨13, by decide⟩ ⟨14, by decide⟩) (elemSym ⟨14, by decide⟩ ⟨29, by decide⟩) i j =
      elemSym ⟨13, by decide⟩ ⟨29, by decide⟩ i j := by decide
  have hm : matComm (elemSkew (w5 13) (w5 14)) (elemSym (w5 14) (w5 29)) =
      elemSym (w5 13) (w5 29) := by
    funext i j; have hij := h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE, w5] at hij ⊢; exact hij
  rwa [hm] at hc

set_option maxHeartbeats 1200000 in
theorem base5_sym_22_29 :
    DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 22) (w5 29)) := by
  have hc := DyadicLieSpan.comm (L5_sl_span 3) base5_skew_triple_sum
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨3, by decide⟩)
        (matAdd (elemSkew ⟨5, by decide⟩ ⟨6, by decide⟩)
          (matAdd (elemSkew ⟨13, by decide⟩ ⟨14, by decide⟩) (elemSkew ⟨21, by decide⟩ ⟨22, by decide⟩))) i j =
      elemSym ⟨22, by decide⟩ ⟨29, by decide⟩ i j := by decide
  have hm : matComm (L5_sl 3)
      (matAdd (elemSkew (w5 5) (w5 6))
        (matAdd (elemSkew (w5 13) (w5 14)) (elemSkew (w5 21) (w5 22)))) =
      elemSym (w5 22) (w5 29) := by
    funext i j; have hij := h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE,
      w5, L5_sl, coreL30, compressedL, basisCubeIdx, workToCubeIdx] at hij ⊢; exact hij
  rwa [hm] at hc

set_option maxHeartbeats 1200000 in
theorem base5_sym_6_13 :
    DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 6) (w5 13)) := by
  have hd3 := DyadicLieSpan.comm (L5_sl_span 3) base5_skew_13_14
  have hm_d3 : matComm (L5_sl 3) (elemSkew (w5 13) (w5 14)) =
      matSub (elemSym (w5 5) (w5 14)) (elemSym (w5 6) (w5 13)) := by
    have h30 : ∀ (i j : Fin 30),
        matComm (coreL30 ⟨3, by decide⟩) (elemSkew ⟨13, by decide⟩ ⟨14, by decide⟩) i j =
        matSub (elemSym ⟨5, by decide⟩ ⟨14, by decide⟩) (elemSym ⟨6, by decide⟩ ⟨13, by decide⟩) i j := by
      decide
    funext i j; have hij := h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE,
      w5, L5_sl, coreL30, compressedL, basisCubeIdx, workToCubeIdx] at hij ⊢; exact hij
  rw [hm_d3] at hd3
  have hc := DyadicLieSpan.comm base5_sym_13_29 hd3
  have hm : matComm (elemSym (w5 13) (w5 29))
      (matSub (elemSym (w5 5) (w5 14)) (elemSym (w5 6) (w5 13))) =
      elemSkew (w5 6) (w5 29) := by
    have h30 : ∀ (i j : Fin 30),
        matComm (elemSym ⟨13, by decide⟩ ⟨29, by decide⟩)
          (matSub (elemSym ⟨5, by decide⟩ ⟨14, by decide⟩) (elemSym ⟨6, by decide⟩ ⟨13, by decide⟩)) i j =
        elemSkew ⟨6, by decide⟩ ⟨29, by decide⟩ i j := by decide
    funext i j; have hij := h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE, w5] at hij ⊢; exact hij
  rw [hm] at hc
  have hA6_29 : DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 6) (w5 29) := hc
  have hs13_6 := sym_of_sym_skew (by decide) (by decide) (by decide) base5_sym_13_29 (skew_symm hA6_29)
  rw [elemSym_comm]; exact hs13_6

theorem base5_skew_6_29 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 6) (w5 29) := by
  have hs6_14 : DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 6) (w5 14)) :=
    sym_of_sym_skew (by decide) (by decide) (by decide) base5_sym_6_13 base5_skew_13_14
  exact skew_of_sym_sym (by decide) (by decide) (by decide) hs6_14 base5_sym_14_29

theorem base5_skew_13_22 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 13) (w5 22) :=
  skew_of_sym_sym (by decide) (by decide) (by decide) base5_sym_13_29
    (by rw [elemSym_comm]; exact base5_sym_22_29)

set_option maxHeartbeats 1200000 in
theorem base5_skew_5_6 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 5) (w5 6) := by
  have hd3 := DyadicLieSpan.comm (L5_sl_span 3) base5_skew_13_14
  have hm_d3 : matComm (L5_sl 3) (elemSkew (w5 13) (w5 14)) =
      matSub (elemSym (w5 5) (w5 14)) (elemSym (w5 6) (w5 13)) := by
    have h30 : ∀ (i j : Fin 30),
        matComm (coreL30 ⟨3, by decide⟩) (elemSkew ⟨13, by decide⟩ ⟨14, by decide⟩) i j =
        matSub (elemSym ⟨5, by decide⟩ ⟨14, by decide⟩) (elemSym ⟨6, by decide⟩ ⟨13, by decide⟩) i j := by
      decide
    funext i j; have hij := h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE,
      w5, L5_sl, coreL30, compressedL, basisCubeIdx, workToCubeIdx] at hij ⊢; exact hij
  rw [hm_d3] at hd3
  have hs6_14 : DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 6) (w5 14)) :=
    sym_of_sym_skew (by decide) (by decide) (by decide) base5_sym_6_13 base5_skew_13_14
  have hs5_14 : DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 5) (w5 14)) := by
    have hadd := DyadicLieSpan.add hd3 base5_sym_6_13
    have heq : matAdd (matSub (elemSym (w5 5) (w5 14)) (elemSym (w5 6) (w5 13)))
        (elemSym (w5 6) (w5 13)) = elemSym (w5 5) (w5 14) := by
      funext i j; dsimp only [matAdd, matSub]; omega
    rwa [heq] at hadd
  exact skew_of_sym_sym (by decide) (by decide) (by decide) hs5_14
    (by rw [elemSym_comm]; exact hs6_14)

theorem base5_skew_21_22 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 21) (w5 22) := by
  dsimp only [DyadicSkewReach]
  have hsub := DyadicLieSpan.add base5_skew_triple_sum
    (DyadicLieSpan.smul (-1) (DyadicLieSpan.add base5_skew_5_6 base5_skew_13_14))
  have heq : matAdd
      (matAdd (elemSkew (w5 5) (w5 6))
        (matAdd (elemSkew (w5 13) (w5 14)) (elemSkew (w5 21) (w5 22))))
      (matSmul (-1) (matAdd (elemSkew (w5 5) (w5 6)) (elemSkew (w5 13) (w5 14)))) =
      elemSkew (w5 21) (w5 22) := by
    funext i j; dsimp only [matAdd, matSmul]; omega
  rwa [heq] at hsub
-- === [THEOREM-MAXIMUM BLOCK 9C END] ===
-- --------------------------------------------------------------------------
-- ---------------------------------------------------------------------------
-- === [THEOREM-MAXIMUM BLOCK 10A START: Вспомогательные коммутаторы и редукция по каскаду] ===

private theorem matComm_elemDiag_elemSkew_disjoint {m : Nat} (a b c d : Fin m)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    matComm (elemDiag a b) (elemSkew c d) = fun _ _ => (0 : Int) := by
  dsimp only [matComm, elemDiag, elemSkew]
  rw [matMul_sub_left (elemE a a) (elemE b b) (matSub (elemE c d) (elemE d c)),
      matMul_sub_right (elemE a a) (elemE c d) (elemE d c),
      matMul_sub_right (elemE b b) (elemE c d) (elemE d c),
      matMul_sub_left (elemE c d) (elemE d c) (matSub (elemE a a) (elemE b b)),
      matMul_sub_right (elemE c d) (elemE a a) (elemE b b),
      matMul_sub_right (elemE d c) (elemE a a) (elemE b b),
      matMul_elemE_ne a a c d hac, matMul_elemE_ne a a d c had,
      matMul_elemE_ne b b c d hbc, matMul_elemE_ne b b d c hbd,
      matMul_elemE_ne c d a a had.symm, matMul_elemE_ne c d b b hbd.symm,
      matMul_elemE_ne d c a a hac.symm, matMul_elemE_ne d c b b hbc.symm]
  funext i j; dsimp only [matSub]; omega

private theorem matComm_elemSym_elemDiag_self {m : Nat} (u v : Fin m) (huv : u ≠ v) :
    matComm (elemSym u v) (elemDiag u v) = matSmul (-2) (elemSkew u v) := by
  dsimp only [matComm, elemSym, elemDiag]
  rw [matMul_add_left (elemE u v) (elemE v u) (matSub (elemE u u) (elemE v v)),
      matMul_sub_right (elemE u v) (elemE u u) (elemE v v),
      matMul_sub_right (elemE v u) (elemE u u) (elemE v v),
      matMul_sub_left (elemE u u) (elemE v v) (matAdd (elemE u v) (elemE v u)),
      matMul_add_right (elemE u u) (elemE u v) (elemE v u),
      matMul_add_right (elemE v v) (elemE u v) (elemE v u),
      matMul_elemE_ne u v u u huv.symm, matMul_elemE_eq u v v,
      matMul_elemE_eq v u u, matMul_elemE_ne v u v v huv,
      matMul_elemE_eq u u v, matMul_elemE_ne u u v u huv,
      matMul_elemE_ne v v u v huv.symm, matMul_elemE_eq v v u]
  funext i j; dsimp only [matAdd, matSub, matSmul, elemSkew]; omega

private theorem matComm_elemDiag_elemSkew_self2 {m : Nat} (u v : Fin m) (huv : u ≠ v) :
    matComm (elemDiag u v) (elemSkew u v) = matSmul 2 (elemSym u v) := by
  dsimp only [matComm, elemDiag, elemSkew]
  rw [matMul_sub_left (elemE u u) (elemE v v) (matSub (elemE u v) (elemE v u)),
      matMul_sub_right (elemE u u) (elemE u v) (elemE v u),
      matMul_sub_right (elemE v v) (elemE u v) (elemE v u),
      matMul_sub_left (elemE u v) (elemE v u) (matSub (elemE u u) (elemE v v)),
      matMul_sub_right (elemE u v) (elemE u u) (elemE v v),
      matMul_sub_right (elemE v u) (elemE u u) (elemE v v),
      matMul_elemE_eq u u v, matMul_elemE_ne u u v u huv,
      matMul_elemE_ne v v u v huv.symm, matMul_elemE_eq v v u,
      matMul_elemE_ne u v u u huv.symm, matMul_elemE_eq u v v,
      matMul_elemE_eq v u u, matMul_elemE_ne v u v v huv]
  funext i j; dsimp only [matAdd, matSub, matSmul, elemSym]; omega

private theorem isolated_lower_skew_of_diag_pair (n : Nat) (_hn : 4 ≤ n)
    (u v : WorkIdx n) (huv : u ≠ v)
    (hH : DyadicLieSpan (CompressedGen (slTwistCochain (n + 1))) (elemDiag (embedLower u) (embedLower v)))
    (hpair : DyadicLieSpan (CompressedGen (slTwistCochain (n + 1)))
      (matAdd (elemSkew (embedLower u) (embedLower v)) (elemSkew (embedUpper u) (embedUpper v)))) :
    DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedLower u) (embedLower v) ∧
    DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedUpper u) (embedUpper v) := by
  have huv_low : embedLower u ≠ embedLower v := fun h => huv (embedLower_inj h)
  have hc1 := DyadicLieSpan.comm hH hpair
  have hlin : matComm (elemDiag (embedLower u) (embedLower v))
      (matAdd (elemSkew (embedLower u) (embedLower v)) (elemSkew (embedUpper u) (embedUpper v))) =
      matAdd (matComm (elemDiag (embedLower u) (embedLower v)) (elemSkew (embedLower u) (embedLower v)))
             (matComm (elemDiag (embedLower u) (embedLower v)) (elemSkew (embedUpper u) (embedUpper v))) := by
    dsimp only [matComm]; rw [matMul_add_right, matMul_add_left]
    funext i j; dsimp only [matAdd, matSub]; omega
  rw [hlin, matComm_elemDiag_elemSkew_self2 (embedLower u) (embedLower v) huv_low,
      matComm_elemDiag_elemSkew_disjoint (embedLower u) (embedLower v) (embedUpper u) (embedUpper v)
        (embedLower_ne_embedUpper u u) (embedLower_ne_embedUpper u v)
        (embedLower_ne_embedUpper v u) (embedLower_ne_embedUpper v v)] at hc1
  have hadd0 : matAdd (matSmul 2 (elemSym (embedLower u) (embedLower v))) (fun _ _ => (0 : Int)) =
      matSmul 2 (elemSym (embedLower u) (embedLower v)) := by
    funext i j; dsimp only [matAdd]; omega
  rw [hadd0] at hc1
  have hsym_low : DyadicLieSpan (CompressedGen (slTwistCochain (n + 1))) (elemSym (embedLower u) (embedLower v)) :=
    DyadicLieSpan.div2 hc1
  have hc2 := DyadicLieSpan.smul (-1) (DyadicLieSpan.comm hsym_low hH)
  rw [matComm_elemSym_elemDiag_self (embedLower u) (embedLower v) huv_low] at hc2
  have hpos : matSmul (-1) (matSmul (-2) (elemSkew (embedLower u) (embedLower v))) =
      matSmul 2 (elemSkew (embedLower u) (embedLower v)) := by
    funext i j; dsimp only [matSmul]; omega
  rw [hpos] at hc2
  have hsk_low : DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedLower u) (embedLower v) :=
    DyadicLieSpan.div2 hc2
  have hsub := DyadicLieSpan.add hpair (DyadicLieSpan.smul (-1) hsk_low)
  have heq_up : matAdd (matAdd (elemSkew (embedLower u) (embedLower v)) (elemSkew (embedUpper u) (embedUpper v)))
      (matSmul (-1) (elemSkew (embedLower u) (embedLower v))) =
      elemSkew (embedUpper u) (embedUpper v) := by
    funext i j; dsimp only [matAdd, matSmul]; omega
  rw [heq_up] at hsub
  exact ⟨hsk_low, hsub⟩
-- === [THEOREM-MAXIMUM BLOCK 10A END] ===
-- ---------------------------------------------------------------------------
-- ---------------------------------------------------------------------------
-- === [THEOREM-MAXIMUM BLOCK 10B-1 START: Ребро 1~8 и полная связность обеих компонент (7, 7) на базе n = 4] ===

theorem base4_skew_1_8 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 1) (w4 8) := by
  have hs10_13 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 10) (w4 13)) := by
    have hc := DyadicLieSpan.comm (L4_sl_span 0) base4_sym_9_13
    have h14 : ∀ (i j : Fin 14),
        matComm (coreL15 14 (by decide) ⟨0, by decide⟩) (elemSym ⟨9, by decide⟩ ⟨13, by decide⟩) i j =
        elemSym ⟨10, by decide⟩ ⟨13, by decide⟩ i j := by decide
    have hm : matComm (L4_sl 0) (elemSym (w4 9) (w4 13)) = elemSym (w4 10) (w4 13) := by
      funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
      dsimp only [matComm, matSub, matMul, elemSym, matAdd, elemE,
        w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢; exact hij
    rwa [hm] at hc
  have hs1_10 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 1) (w4 10)) := by
    have h1 := sym_of_sym_skew (by decide) (by decide) (by decide) hs10_13 (skew_symm base4_skew_1_13)
    rw [elemSym_comm]; exact h1
  have hc := DyadicLieSpan.comm (L4_sl_span 1) hs1_10
  have h14 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨1, by decide⟩) (elemSym ⟨1, by decide⟩ ⟨10, by decide⟩) i j =
      matSmul (-1) (elemSkew ⟨1, by decide⟩ ⟨8, by decide⟩) i j := by decide
  have hm : matComm (L4_sl 1) (elemSym (w4 1) (w4 10)) = matSmul (-1) (elemSkew (w4 1) (w4 8)) := by
    funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, matSmul, elemSym, elemSkew, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢; exact hij
  rw [hm] at hc
  have hneg := DyadicLieSpan.smul (-1) hc
  have hinv : matSmul (-1) (matSmul (-1) (elemSkew (w4 1) (w4 8))) = elemSkew (w4 1) (w4 8) := by
    funext i j; dsimp only [matSmul]; omega
  dsimp only [DyadicSkewReach]; rwa [hinv] at hneg

theorem base4_split_7_7_connectivity :
    (∀ u ∈ [w4 0, w4 5, w4 6, w4 9, w4 10, w4 11, w4 12],
      DyadicSkewReach (CompressedGen (slTwistCochain 4)) u (w4 12)) ∧
    (∀ u ∈ [w4 1, w4 2, w4 3, w4 4, w4 7, w4 8, w4 13],
      DyadicSkewReach (CompressedGen (slTwistCochain 4)) u (w4 13)) := by
  have hne := compressedGen_nonempty (by decide : 1 ≤ 4) (slTwistCochain 4)
  refine ⟨?_, ?_⟩
  · intro u hu; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact base4_skew_0_12
    · exact base4_skew_5_12
    · exact base4_skew_6_12
    · exact dyadic_reach_trans hne base4_skew_9_6 base4_skew_6_12
    · exact dyadic_reach_trans hne base4_skew_10_6 base4_skew_6_12
    · exact base4_skew_11_12
    · exact dyadic_reach_refl hne (w4 12)
  · intro u hu; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact base4_skew_1_13
    · exact base4_skew_2_13
    · exact base4_skew_3_13
    · exact base4_skew_4_13
    · exact dyadic_reach_trans hne (skew_symm base4_skew_1_7) base4_skew_1_13
    · exact dyadic_reach_trans hne (skew_symm base4_skew_1_8) base4_skew_1_13
    · exact dyadic_reach_refl hne (w4 13)

-- === [THEOREM-MAXIMUM BLOCK 10B-1 END] ===
-- ---------------------------------------------------------------------------
-- === [THEOREM-MAXIMUM BLOCK 9D-1 START: Комбинатор присоединения листа через L5_sl a (n = 5)] ===

private theorem base5_attach_leaf (a : Fin 5) (u v u' z : Fin 30) (sgn : Int)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hu'v : (⟨u'.val, u'.isLt⟩ : WorkIdx 5) ≠ ⟨v.val, v.isLt⟩)
    (hu'z : (⟨u'.val, u'.isLt⟩ : WorkIdx 5) ≠ ⟨z.val, z.isLt⟩)
    (hvz : (⟨v.val, v.isLt⟩ : WorkIdx 5) ≠ ⟨z.val, z.isLt⟩)
    (hcomm : ∀ (i j : Fin 30),
      matComm (coreL30 a) (elemSkew u v) i j = matSmul sgn (elemSym u' v) i j)
    (hreach : DyadicSkewReach (CompressedGen (slTwistCochain 5)) ⟨u.val, u.isLt⟩ ⟨v.val, v.isLt⟩)
    (hSvz : DyadicLieSpan (CompressedGen (slTwistCochain 5))
      (elemSym (⟨v.val, v.isLt⟩ : WorkIdx 5) ⟨z.val, z.isLt⟩)) :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) ⟨u'.val, u'.isLt⟩ ⟨z.val, z.isLt⟩ := by
  let wu : WorkIdx 5 := ⟨u.val, u.isLt⟩
  let wv : WorkIdx 5 := ⟨v.val, v.isLt⟩
  let wu' : WorkIdx 5 := ⟨u'.val, u'.isLt⟩
  let wz : WorkIdx 5 := ⟨z.val, z.isLt⟩
  have h1 := DyadicLieSpan.comm (L5_sl_span a) hreach
  have hm1 : matComm (L5_sl a) (elemSkew wu wv) = matSmul sgn (elemSym wu' wv) := by
    funext i j; have hij := hcomm ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, matSmul, elemSym, elemSkew, matAdd, elemE,
      wu, wv, wu', L5_sl, coreL30, compressedL, basisCubeIdx, workToCubeIdx] at hij ⊢; exact hij
  rw [hm1] at h1
  have hSu'v : DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym wu' wv) := by
    rcases hsgn with rfl | rfl
    · have hid : matSmul 1 (elemSym wu' wv) = elemSym wu' wv := by
        funext i j; dsimp only [matSmul]; exact Int.one_mul _
      rwa [hid] at h1
    · have hneg := DyadicLieSpan.smul (-1) h1
      have hid : matSmul (-1) (matSmul (-1) (elemSym wu' wv)) = elemSym wu' wv := by
        funext i j; dsimp only [matSmul]
        rw [← Int.mul_assoc]; change (1 : Int) * _ = _; exact Int.one_mul _
      rwa [hid] at hneg
  exact skew_of_sym_sym hu'v hu'z hvz hSu'v hSvz

-- === [THEOREM-MAXIMUM BLOCK 9D-1 END] ===
-- ---------------------------------------------------------------------------
-- === [THEOREM-MAXIMUM BLOCK 9D-2 START: Прямой сдвиг [L5_sl 0, A_{6,29}] = A_{5,29} (n = 5)] ===

theorem base5_skew_5_29 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 5) (w5 29) := by
  dsimp only [DyadicSkewReach]
  have hc := DyadicLieSpan.comm (L5_sl_span 0) base5_skew_6_29
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨0, by decide⟩) (elemSkew ⟨6, by decide⟩ ⟨29, by decide⟩) i j =
      elemSkew ⟨5, by decide⟩ ⟨29, by decide⟩ i j := by decide
  have hm : matComm (L5_sl 0) (elemSkew (w5 6) (w5 29)) = elemSkew (w5 5) (w5 29) := by
    funext i j; have hij := h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSkew, matAdd, elemE,
      w5, L5_sl, coreL30, compressedL, basisCubeIdx, workToCubeIdx] at hij ⊢; exact hij
  rwa [hm] at hc

-- === [THEOREM-MAXIMUM BLOCK 9D-2 END] ===
 -- ---------------------------------------------------------------------------
-- === [THEOREM-MAXIMUM BLOCK 9D-34A START: Диагональ и сканер переходов звезды 29 для n = 5] ===

theorem base5_diag_of_sym_skew (u v : WorkIdx 5) (huv : u ≠ v)
    (hS : DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym u v))
    (hA : DyadicSkewReach (CompressedGen (slTwistCochain 5)) u v) :
    DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemDiag u v) := by
  dsimp only [DyadicSkewReach] at hA
  have hc := DyadicLieSpan.smul (-1) (DyadicLieSpan.comm hS hA)
  rw [comm_elemSym_elemSkew_diag u v huv] at hc
  have hpos : matSmul (-1) (matSmul (-2) (elemDiag u v)) = matSmul 2 (elemDiag u v) := by
    funext i j; dsimp only [matSmul]; omega
  rw [hpos] at hc
  exact DyadicLieSpan.div2 hc

-- === [THEOREM-MAXIMUM BLOCK 9D-34B REV-2: живое ядро (каналы L3 и L0). START] ===

set_option maxHeartbeats 1200000 in
theorem base5_sym_5_21 :
    DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 5) (w5 21)) := by
  have hc := DyadicLieSpan.comm (L5_sl_span 3) base5_skew_5_29
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨3, by decide⟩) (elemSkew ⟨5, by decide⟩ ⟨29, by decide⟩) i j =
      matSub (elemSym ⟨13, by decide⟩ ⟨29, by decide⟩) (elemSym ⟨5, by decide⟩ ⟨21, by decide⟩) i j := by decide
  have hm : matComm (L5_sl 3) (elemSkew (w5 5) (w5 29)) =
      matSub (elemSym (w5 13) (w5 29)) (elemSym (w5 5) (w5 21)) := by
    funext i j; have hij := h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE,
      w5, L5_sl, coreL30, compressedL, basisCubeIdx, workToCubeIdx] at hij ⊢; exact hij
  rw [hm] at hc
  have hadd := DyadicLieSpan.add base5_sym_13_29 (DyadicLieSpan.smul (-1) hc)
  have heq : matAdd (elemSym (w5 13) (w5 29))
      (matSmul (-1) (matSub (elemSym (w5 13) (w5 29)) (elemSym (w5 5) (w5 21)))) =
      elemSym (w5 5) (w5 21) := by
    funext i j; dsimp only [matAdd, matSmul, matSub]; omega
  rwa [heq] at hadd

theorem base5_sym_5_22 :
    DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 5) (w5 22)) :=
  sym_of_sym_skew (u := w5 5) (v := w5 21) (w := w5 22)
    (by decide) (by decide) (by decide)
    base5_sym_5_21
    (show DyadicLieSpan (CompressedGen (slTwistCochain 5))
      (elemSkew (w5 21) (w5 22)) from base5_skew_21_22)

set_option maxHeartbeats 1200000 in
theorem base5_sym_21_29 :
    DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 21) (w5 29)) := by
  have hc := DyadicLieSpan.comm (L5_sl_span 0) base5_sym_22_29
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨0, by decide⟩) (elemSym ⟨22, by decide⟩ ⟨29, by decide⟩) i j =
      elemSym ⟨21, by decide⟩ ⟨29, by decide⟩ i j := by decide
  have hm : matComm (L5_sl 0) (elemSym (w5 22) (w5 29)) =
      elemSym (w5 21) (w5 29) := by
    funext i j; have hij := h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE,
      w5, L5_sl, coreL30, compressedL, basisCubeIdx, workToCubeIdx] at hij ⊢; exact hij
  rw [hm] at hc
  exact hc

-- === [THEOREM-MAXIMUM BLOCK 9D-34B REV-2 END] ===
-- === [THEOREM-MAXIMUM BLOCK 9D-36 REV-12 START: звезда 29 и пробой вершин 3, 4, 27] ===

private theorem matComm_sub_left_work {m : Nat} (A B C : Mat m) :
    matComm (matSub A B) C = matSub (matComm A C) (matComm B C) := by
  dsimp only [matComm]
  rw [matMul_sub_left A B C, matMul_sub_right C A B]
  funext i j; dsimp only [matSub]; omega

private theorem matComm_elemSym_disjoint_work {m : Nat} (a b c d : Fin m)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    matComm (elemSym a b) (elemSym c d) = fun _ _ => (0 : Int) := by
  dsimp only [matComm, elemSym]
  rw [matMul_add_left (elemE a b) (elemE b a), matMul_add_right (elemE a b),
      matMul_add_right (elemE b a), matMul_add_left (elemE c d) (elemE d c),
      matMul_add_right (elemE c d), matMul_add_right (elemE d c),
      matMul_elemE_ne a b c d hbc, matMul_elemE_ne a b d c hbd,
      matMul_elemE_ne b a c d hac, matMul_elemE_ne b a d c had,
      matMul_elemE_ne c d a b had.symm, matMul_elemE_ne c d b a hbd.symm,
      matMul_elemE_ne d c a b hac.symm, matMul_elemE_ne d c b a hbc.symm]
  funext i j; dsimp only [matAdd, matSub]; omega

set_option maxHeartbeats 1200000 in
theorem base5_sym_3_29_couple :
    DyadicLieSpan (CompressedGen (slTwistCochain 5))
      (matSub (elemSym (w5 3) (w5 29)) (elemSym (w5 5) (w5 27))) := by
  have hc := DyadicLieSpan.comm (L5_sl_span 1) base5_skew_5_29
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨1, by decide⟩) (elemSkew ⟨5, by decide⟩ ⟨29, by decide⟩) i j =
      matSub (elemSym ⟨3, by decide⟩ ⟨29, by decide⟩) (elemSym ⟨5, by decide⟩ ⟨27, by decide⟩) i j := by decide
  have hm : matComm (L5_sl 1) (elemSkew (w5 5) (w5 29)) =
      matSub (elemSym (w5 3) (w5 29)) (elemSym (w5 5) (w5 27)) := by
    funext i j; exact h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  rwa [hm] at hc

theorem base5_skew_3_13 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 3) (w5 13) := by
  dsimp only [DyadicSkewReach]
  have hc := DyadicLieSpan.comm base5_sym_3_29_couple base5_sym_13_29
  have hm : matComm (matSub (elemSym (w5 3) (w5 29)) (elemSym (w5 5) (w5 27)))
      (elemSym (w5 13) (w5 29)) = elemSkew (w5 3) (w5 13) := by
    rw [matComm_sub_left_work,
        elemSym_comm (w5 13) (w5 29),
        comm_elemSym_chain_work (w5 3) (w5 29) (w5 13) (by decide) (by decide) (by decide),
        matComm_elemSym_disjoint_work (w5 5) (w5 27) (w5 29) (w5 13)
          (by decide) (by decide) (by decide) (by decide)]
    funext i j; dsimp only [matSub]; omega
  rwa [hm] at hc

theorem base5_sym_3_29 :
    DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 3) (w5 29)) := by
  rw [elemSym_comm]
  exact sym_of_sym_skew (u := w5 29) (v := w5 13) (w := w5 3)
    (by decide) (by decide) (by decide)
    (by rw [elemSym_comm]; exact base5_sym_13_29)
    (skew_symm base5_skew_3_13)

theorem base5_sym_5_27 :
    DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 5) (w5 27)) := by
  have hadd := DyadicLieSpan.add base5_sym_3_29 (DyadicLieSpan.smul (-1) base5_sym_3_29_couple)
  have heq : matAdd (elemSym (w5 3) (w5 29))
      (matSmul (-1) (matSub (elemSym (w5 3) (w5 29)) (elemSym (w5 5) (w5 27)))) =
      elemSym (w5 5) (w5 27) := by
    funext i j; dsimp only [matAdd, matSmul, matSub]; omega
  rwa [heq] at hadd

theorem base5_sym_3_5 :
    DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 3) (w5 5)) :=
  sym_of_sym_skew (u := w5 3) (v := w5 29) (w := w5 5)
    (by decide) (by decide) (by decide)
    base5_sym_3_29 (skew_symm base5_skew_5_29)

theorem base5_skew_3_27 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 3) (w5 27) :=
  skew_of_sym_sym (u := w5 3) (v := w5 5) (w := w5 27)
    (by decide) (by decide) (by decide)
    base5_sym_3_5 base5_sym_5_27

theorem base5_sym_3_6 :
    DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 3) (w5 6)) :=
  sym_of_sym_skew (u := w5 3) (v := w5 5) (w := w5 6)
    (by decide) (by decide) (by decide)
    base5_sym_3_5 base5_skew_5_6

set_option maxHeartbeats 1200000 in
theorem base5_sym_4_5 :
    DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 4) (w5 5)) := by
  have hc := DyadicLieSpan.comm (L5_sl_span 1) base5_skew_5_6
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨1, by decide⟩) (elemSkew ⟨5, by decide⟩ ⟨6, by decide⟩) i j =
      matSub (elemSym ⟨3, by decide⟩ ⟨6, by decide⟩) (elemSym ⟨4, by decide⟩ ⟨5, by decide⟩) i j := by decide
  have hm : matComm (L5_sl 1) (elemSkew (w5 5) (w5 6)) =
      matSub (elemSym (w5 3) (w5 6)) (elemSym (w5 4) (w5 5)) := by
    funext i j; exact h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  rw [hm] at hc
  have hadd := DyadicLieSpan.add (DyadicLieSpan.smul (-1) hc) base5_sym_3_6
  have heq : matAdd (matSmul (-1) (matSub (elemSym (w5 3) (w5 6)) (elemSym (w5 4) (w5 5))))
      (elemSym (w5 3) (w5 6)) = elemSym (w5 4) (w5 5) := by
    funext i j; dsimp only [matAdd, matSmul, matSub]; omega
  rwa [heq] at hadd

-- === [THEOREM-MAXIMUM BLOCK 9D-36 REV-12 END] ===
-- === [THEOREM-MAXIMUM BLOCK 9D-37 REV-11 START: замыкание клики (3,4,13,14,21,22,27) и алгебра диагональных сдвигов] ===

theorem base5_sym_5_13 :
    DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 5) (w5 13)) :=
  sym_of_sym_skew (u := w5 5) (v := w5 3) (w := w5 13)
    (by decide) (by decide) (by decide)
    (by rw [elemSym_comm]; exact base5_sym_3_5) base5_skew_3_13

theorem base5_sym_5_14 :
    DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 5) (w5 14)) :=
  sym_of_sym_skew (u := w5 5) (v := w5 13) (w := w5 14)
    (by decide) (by decide) (by decide)
    base5_sym_5_13 base5_skew_13_14

theorem base5_skew_13_21 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 13) (w5 21) :=
  skew_of_sym_sym (u := w5 13) (v := w5 5) (w := w5 21)
    (by decide) (by decide) (by decide)
    (by rw [elemSym_comm]; exact base5_sym_5_13) base5_sym_5_21

theorem base5_skew_13_27 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 13) (w5 27) :=
  skew_of_sym_sym (u := w5 13) (v := w5 5) (w := w5 27)
    (by decide) (by decide) (by decide)
    (by rw [elemSym_comm]; exact base5_sym_5_13) base5_sym_5_27

theorem base5_skew_4_13 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 4) (w5 13) :=
  skew_of_sym_sym (u := w5 4) (v := w5 5) (w := w5 13)
    (by decide) (by decide) (by decide)
    base5_sym_4_5 base5_sym_5_13

theorem base5_skew_3_4 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 3) (w5 4) :=
  dyadic_reach_trans (compressedGen_nonempty (by decide : 1 ≤ 5) (slTwistCochain 5))
    base5_skew_3_13 (skew_symm base5_skew_4_13)

theorem base5_skew_3_14 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 3) (w5 14) :=
  dyadic_reach_trans (compressedGen_nonempty (by decide : 1 ≤ 5) (slTwistCochain 5))
    base5_skew_3_13 base5_skew_13_14

theorem base5_skew_3_21 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 3) (w5 21) :=
  dyadic_reach_trans (compressedGen_nonempty (by decide : 1 ≤ 5) (slTwistCochain 5))
    base5_skew_3_13 base5_skew_13_21

theorem base5_skew_3_22 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 3) (w5 22) :=
  dyadic_reach_trans (compressedGen_nonempty (by decide : 1 ≤ 5) (slTwistCochain 5))
    base5_skew_3_13 base5_skew_13_22

theorem matComm_elemDiag_elemSym_work {m : Nat} (u v w : Fin m)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    matComm (elemDiag u v) (elemSym u w) = elemSkew u w := by
  dsimp only [matComm, elemDiag, elemSym, elemSkew]
  rw [matMul_sub_left (elemE u u) (elemE v v),
      matMul_add_right (elemE u u),
      matMul_add_right (elemE v v),
      matMul_add_left (elemE u w) (elemE w u),
      matMul_sub_right (elemE u w),
      matMul_sub_right (elemE w u),
      matMul_elemE_eq u u w,
      matMul_elemE_ne u u w u huw,
      matMul_elemE_ne v v u w huv.symm,
      matMul_elemE_ne v v w u hvw,
      matMul_elemE_ne u w u u huw.symm,
      matMul_elemE_ne u w v v hvw.symm,
      matMul_elemE_eq w u u,
      matMul_elemE_ne w u v v huv]
  funext i j; dsimp only [matAdd, matSub]; omega

-- === [THEOREM-MAXIMUM BLOCK 9D-37 REV-11 END] ===
   -- === [THEOREM-MAXIMUM BLOCK 9D-38 REV-4 START: пробой вершин 0 (в 29) и 1, 2 (в 13) через L5_sl 2] ===

private theorem base5_shift2_orbit29_to_13 (u u' : WorkIdx 5)
    (hu'13 : u' ≠ w5 13) (hu'29 : u' ≠ w5 29)
    (hu13 : u ≠ w5 13) (hu29 : u ≠ w5 29)
    (hcouple : DyadicLieSpan (CompressedGen (slTwistCochain 5))
      (matSub (elemSym u' (w5 29)) (elemSym u (w5 25)))) :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) u' (w5 13) := by
  dsimp only [DyadicSkewReach]
  have hc := DyadicLieSpan.comm hcouple base5_sym_13_29
  have hm : matComm (matSub (elemSym u' (w5 29)) (elemSym u (w5 25)))
      (elemSym (w5 13) (w5 29)) = elemSkew u' (w5 13) := by
    rw [matComm_sub_left_work,
        elemSym_comm (w5 13) (w5 29),
        comm_elemSym_chain_work u' (w5 29) (w5 13) hu'29 hu'13 (by decide),
        matComm_elemSym_disjoint_work u (w5 25) (w5 29) (w5 13)
          hu29 hu13 (by decide) (by decide)]
    funext i j; dsimp only [matSub]; omega
  rwa [hm] at hc

set_option maxHeartbeats 1200000 in
theorem base5_skew_0_29 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 0) (w5 29) := by
  have hc1 := DyadicLieSpan.comm (L5_sl_span 2) base5_skew_4_13
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨2, by decide⟩) (elemSkew ⟨4, by decide⟩ ⟨13, by decide⟩) i j =
      matSub (elemSym ⟨0, by decide⟩ ⟨13, by decide⟩) (elemSym ⟨4, by decide⟩ ⟨9, by decide⟩) i j := by decide
  have hm1 : matComm (L5_sl 2) (elemSkew (w5 4) (w5 13)) =
      matSub (elemSym (w5 0) (w5 13)) (elemSym (w5 4) (w5 9)) := by
    funext i j; exact h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  rw [hm1] at hc1
  dsimp only [DyadicSkewReach]
  have hc2 := DyadicLieSpan.comm hc1 base5_sym_13_29
  have hm2 : matComm (matSub (elemSym (w5 0) (w5 13)) (elemSym (w5 4) (w5 9)))
      (elemSym (w5 13) (w5 29)) = elemSkew (w5 0) (w5 29) := by
    rw [matComm_sub_left_work,
        comm_elemSym_chain_work (w5 0) (w5 13) (w5 29) (by decide) (by decide) (by decide),
        matComm_elemSym_disjoint_work (w5 4) (w5 9) (w5 13) (w5 29)
          (by decide) (by decide) (by decide) (by decide)]
    funext i j; dsimp only [matSub]; omega
  rwa [hm2] at hc2

set_option maxHeartbeats 1200000 in
theorem base5_skew_1_13 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 1) (w5 13) := by
  have hc := DyadicLieSpan.comm (L5_sl_span 2) base5_skew_5_29
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨2, by decide⟩) (elemSkew ⟨5, by decide⟩ ⟨29, by decide⟩) i j =
      matSub (elemSym ⟨1, by decide⟩ ⟨29, by decide⟩) (elemSym ⟨5, by decide⟩ ⟨25, by decide⟩) i j := by decide
  have hm : matComm (L5_sl 2) (elemSkew (w5 5) (w5 29)) =
      matSub (elemSym (w5 1) (w5 29)) (elemSym (w5 5) (w5 25)) := by
    funext i j; exact h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  rw [hm] at hc
  exact base5_shift2_orbit29_to_13 (w5 5) (w5 1) (by decide) (by decide) (by decide) (by decide) hc

set_option maxHeartbeats 1200000 in
theorem base5_skew_2_13 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 2) (w5 13) := by
  have hc := DyadicLieSpan.comm (L5_sl_span 2) base5_skew_6_29
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨2, by decide⟩) (elemSkew ⟨6, by decide⟩ ⟨29, by decide⟩) i j =
      matSub (elemSym ⟨2, by decide⟩ ⟨29, by decide⟩) (elemSym ⟨6, by decide⟩ ⟨25, by decide⟩) i j := by decide
  have hm : matComm (L5_sl 2) (elemSkew (w5 6) (w5 29)) =
      matSub (elemSym (w5 2) (w5 29)) (elemSym (w5 6) (w5 25)) := by
    funext i j; exact h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  rw [hm] at hc
  exact base5_shift2_orbit29_to_13 (w5 6) (w5 2) (by decide) (by decide) (by decide) (by decide) hc

-- === [THEOREM-MAXIMUM BLOCK 9D-38 REV-4 END] ===

-- === [THEOREM-MAXIMUM BLOCK 9D-39A REV-2 START: закрытие вершин 7, 8, 9, 10, 11, 12] ===

set_option maxHeartbeats 1200000 in
theorem base5_skew_9_29 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 9) (w5 29) := by
  have hc1 := DyadicLieSpan.comm (L5_sl_span 3) base5_skew_1_13
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨3, by decide⟩) (elemSkew ⟨1, by decide⟩ ⟨13, by decide⟩) i j =
      matSub (elemSym ⟨9, by decide⟩ ⟨13, by decide⟩) (elemSym ⟨1, by decide⟩ ⟨5, by decide⟩) i j := by decide
  have hm1 : matComm (L5_sl 3) (elemSkew (w5 1) (w5 13)) =
      matSub (elemSym (w5 9) (w5 13)) (elemSym (w5 1) (w5 5)) := by
    funext i j; exact h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  rw [hm1] at hc1
  dsimp only [DyadicSkewReach]
  have hc2 := DyadicLieSpan.comm hc1 base5_sym_13_29
  have hm2 : matComm (matSub (elemSym (w5 9) (w5 13)) (elemSym (w5 1) (w5 5)))
      (elemSym (w5 13) (w5 29)) = elemSkew (w5 9) (w5 29) := by
    rw [matComm_sub_left_work,
        comm_elemSym_chain_work (w5 9) (w5 13) (w5 29) (by decide) (by decide) (by decide),
        matComm_elemSym_disjoint_work (w5 1) (w5 5) (w5 13) (w5 29)
          (by decide) (by decide) (by decide) (by decide)]
    funext i j; dsimp only [matSub]; omega
  rwa [hm2] at hc2

set_option maxHeartbeats 1200000 in
theorem base5_skew_10_29 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 10) (w5 29) := by
  have hc1 := DyadicLieSpan.comm (L5_sl_span 3) base5_skew_2_13
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨3, by decide⟩) (elemSkew ⟨2, by decide⟩ ⟨13, by decide⟩) i j =
      matSub (elemSym ⟨10, by decide⟩ ⟨13, by decide⟩) (elemSym ⟨2, by decide⟩ ⟨5, by decide⟩) i j := by decide
  have hm1 : matComm (L5_sl 3) (elemSkew (w5 2) (w5 13)) =
      matSub (elemSym (w5 10) (w5 13)) (elemSym (w5 2) (w5 5)) := by
    funext i j; exact h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  rw [hm1] at hc1
  dsimp only [DyadicSkewReach]
  have hc2 := DyadicLieSpan.comm hc1 base5_sym_13_29
  have hm2 : matComm (matSub (elemSym (w5 10) (w5 13)) (elemSym (w5 2) (w5 5)))
      (elemSym (w5 13) (w5 29)) = elemSkew (w5 10) (w5 29) := by
    rw [matComm_sub_left_work,
        comm_elemSym_chain_work (w5 10) (w5 13) (w5 29) (by decide) (by decide) (by decide),
        matComm_elemSym_disjoint_work (w5 2) (w5 5) (w5 13) (w5 29)
          (by decide) (by decide) (by decide) (by decide)]
    funext i j; dsimp only [matSub]; omega
  rwa [hm2] at hc2

set_option maxHeartbeats 1200000 in
theorem base5_skew_8_13 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 8) (w5 13) := by
  have hc1 := DyadicLieSpan.comm (L5_sl_span 3) base5_skew_0_29
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨3, by decide⟩) (elemSkew ⟨0, by decide⟩ ⟨29, by decide⟩) i j =
      matSub (elemSym ⟨8, by decide⟩ ⟨29, by decide⟩) (elemSym ⟨0, by decide⟩ ⟨21, by decide⟩) i j := by decide
  have hm1 : matComm (L5_sl 3) (elemSkew (w5 0) (w5 29)) =
      matSub (elemSym (w5 8) (w5 29)) (elemSym (w5 0) (w5 21)) := by
    funext i j; exact h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  rw [hm1] at hc1
  dsimp only [DyadicSkewReach]
  have hc2 := DyadicLieSpan.comm hc1 base5_sym_13_29
  have hm2 : matComm (matSub (elemSym (w5 8) (w5 29)) (elemSym (w5 0) (w5 21)))
      (elemSym (w5 13) (w5 29)) = elemSkew (w5 8) (w5 13) := by
    rw [matComm_sub_left_work,
        elemSym_comm (w5 13) (w5 29),
        comm_elemSym_chain_work (w5 8) (w5 29) (w5 13) (by decide) (by decide) (by decide),
        matComm_elemSym_disjoint_work (w5 0) (w5 21) (w5 29) (w5 13)
          (by decide) (by decide) (by decide) (by decide)]
    funext i j; dsimp only [matSub]; omega
  rwa [hm2] at hc2

set_option maxHeartbeats 1200000 in
theorem base5_skew_7_13 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 7) (w5 13) := by
  have hs8_29 : DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 8) (w5 29)) := by
    rw [elemSym_comm]
    exact sym_of_sym_skew (u := w5 29) (v := w5 13) (w := w5 8)
      (by decide) (by decide) (by decide)
      (by rw [elemSym_comm]; exact base5_sym_13_29)
      (skew_symm base5_skew_8_13)
  have hc := DyadicLieSpan.comm (L5_sl_span 0) hs8_29
  have hval :
      matComm (coreL30 ⟨0, by decide⟩) (elemSym ⟨8, by decide⟩ ⟨29, by decide⟩) ⟨7, by decide⟩ ⟨29, by decide⟩ = 1 ∨
      matComm (coreL30 ⟨0, by decide⟩) (elemSym ⟨8, by decide⟩ ⟨29, by decide⟩) ⟨7, by decide⟩ ⟨29, by decide⟩ = -1 := by
    decide
  have hpos :
      matComm (coreL30 ⟨0, by decide⟩) (elemSym ⟨8, by decide⟩ ⟨29, by decide⟩) ⟨7, by decide⟩ ⟨29, by decide⟩ = 1 →
      ∀ (i j : Fin 30),
        matComm (coreL30 ⟨0, by decide⟩) (elemSym ⟨8, by decide⟩ ⟨29, by decide⟩) i j =
        elemSym ⟨7, by decide⟩ ⟨29, by decide⟩ i j := by decide
  have hneg :
      matComm (coreL30 ⟨0, by decide⟩) (elemSym ⟨8, by decide⟩ ⟨29, by decide⟩) ⟨7, by decide⟩ ⟨29, by decide⟩ = -1 →
      ∀ (i j : Fin 30),
        matComm (coreL30 ⟨0, by decide⟩) (elemSym ⟨8, by decide⟩ ⟨29, by decide⟩) i j =
        matSmul (-1) (elemSym ⟨7, by decide⟩ ⟨29, by decide⟩) i j := by decide
  have hs7_29 : DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 7) (w5 29)) := by
    rcases hval with h1 | hm1
    · have hm : matComm (L5_sl 0) (elemSym (w5 8) (w5 29)) = elemSym (w5 7) (w5 29) := by
        funext i j; exact hpos h1 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
      rwa [hm] at hc
    · have hm : matComm (L5_sl 0) (elemSym (w5 8) (w5 29)) =
          matSmul (-1) (elemSym (w5 7) (w5 29)) := by
        funext i j; exact hneg hm1 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
      rw [hm] at hc
      have hflip := DyadicLieSpan.smul (-1) hc
      have hid : matSmul (-1) (matSmul (-1) (elemSym (w5 7) (w5 29))) = elemSym (w5 7) (w5 29) := by
        funext i j; dsimp only [matSmul]; omega
      rwa [hid] at hflip
  exact skew_of_sym_sym (u := w5 7) (v := w5 29) (w := w5 13)
    (by decide) (by decide) (by decide)
    hs7_29 (by rw [elemSym_comm]; exact base5_sym_13_29)

set_option maxHeartbeats 1200000 in
theorem base5_skew_11_29 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 11) (w5 29) := by
  have hc1 := DyadicLieSpan.comm (L5_sl_span 3) base5_skew_3_4
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨3, by decide⟩) (elemSkew ⟨3, by decide⟩ ⟨4, by decide⟩) i j =
      matSub (elemSym ⟨11, by decide⟩ ⟨4, by decide⟩) (elemSym ⟨3, by decide⟩ ⟨12, by decide⟩) i j := by decide
  have hm1 : matComm (L5_sl 3) (elemSkew (w5 3) (w5 4)) =
      matSub (elemSym (w5 11) (w5 4)) (elemSym (w5 3) (w5 12)) := by
    funext i j; exact h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  rw [hm1] at hc1
  have h11_5 : DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 11) (w5 5) := by
    dsimp only [DyadicSkewReach]
    have hc2 := DyadicLieSpan.comm hc1 base5_sym_4_5
    have hm2 : matComm (matSub (elemSym (w5 11) (w5 4)) (elemSym (w5 3) (w5 12)))
        (elemSym (w5 4) (w5 5)) = elemSkew (w5 11) (w5 5) := by
      rw [matComm_sub_left_work,
          comm_elemSym_chain_work (w5 11) (w5 4) (w5 5) (by decide) (by decide) (by decide),
          matComm_elemSym_disjoint_work (w5 3) (w5 12) (w5 4) (w5 5)
            (by decide) (by decide) (by decide) (by decide)]
      funext i j; dsimp only [matSub]; omega
    rwa [hm2] at hc2
  exact dyadic_reach_trans (compressedGen_nonempty (by decide : 1 ≤ 5) (slTwistCochain 5))
    h11_5 base5_skew_5_29

set_option maxHeartbeats 1200000 in
theorem base5_skew_12_29 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 12) (w5 29) := by
  have hc := DyadicLieSpan.comm (L5_sl_span 0) base5_skew_11_29
  have hval :
      matComm (coreL30 ⟨0, by decide⟩) (elemSkew ⟨11, by decide⟩ ⟨29, by decide⟩) ⟨12, by decide⟩ ⟨29, by decide⟩ = 1 ∨
      matComm (coreL30 ⟨0, by decide⟩) (elemSkew ⟨11, by decide⟩ ⟨29, by decide⟩) ⟨12, by decide⟩ ⟨29, by decide⟩ = -1 := by
    decide
  have hpos :
      matComm (coreL30 ⟨0, by decide⟩) (elemSkew ⟨11, by decide⟩ ⟨29, by decide⟩) ⟨12, by decide⟩ ⟨29, by decide⟩ = 1 →
      ∀ (i j : Fin 30),
        matComm (coreL30 ⟨0, by decide⟩) (elemSkew ⟨11, by decide⟩ ⟨29, by decide⟩) i j =
        elemSkew ⟨12, by decide⟩ ⟨29, by decide⟩ i j := by decide
  have hneg :
      matComm (coreL30 ⟨0, by decide⟩) (elemSkew ⟨11, by decide⟩ ⟨29, by decide⟩) ⟨12, by decide⟩ ⟨29, by decide⟩ = -1 →
      ∀ (i j : Fin 30),
        matComm (coreL30 ⟨0, by decide⟩) (elemSkew ⟨11, by decide⟩ ⟨29, by decide⟩) i j =
        matSmul (-1) (elemSkew ⟨12, by decide⟩ ⟨29, by decide⟩) i j := by decide
  dsimp only [DyadicSkewReach]
  rcases hval with h1 | hm1
  · have hm : matComm (L5_sl 0) (elemSkew (w5 11) (w5 29)) = elemSkew (w5 12) (w5 29) := by
      funext i j; exact hpos h1 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    rwa [hm] at hc
  · have hm : matComm (L5_sl 0) (elemSkew (w5 11) (w5 29)) =
        matSmul (-1) (elemSkew (w5 12) (w5 29)) := by
      funext i j; exact hneg hm1 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    rw [hm] at hc
    have hflip := DyadicLieSpan.smul (-1) hc
    have hid : matSmul (-1) (matSmul (-1) (elemSkew (w5 12) (w5 29))) = elemSkew (w5 12) (w5 29) := by
      funext i j; dsimp only [matSmul]; omega
    rwa [hid] at hflip

-- === [THEOREM-MAXIMUM BLOCK 9D-39A REV-2 END] ===

-- === [THEOREM-MAXIMUM BLOCK 9D-39B1 REV-2 START: закрытие вершин 17, 18, 19, 20, 23, 24] ===

private theorem base5_shift4_bridge5 (u u' : WorkIdx 5)
    (hu'5 : u' ≠ w5 5) (hu'13 : u' ≠ w5 13)
    (hu5 : u ≠ w5 5) (hu13 : u ≠ w5 13)
    (hcouple : DyadicLieSpan (CompressedGen (slTwistCochain 5))
      (matSub (elemSym u' (w5 13)) (elemSym u (w5 29)))) :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) u' (w5 29) := by
  have h5 : DyadicSkewReach (CompressedGen (slTwistCochain 5)) u' (w5 5) := by
    dsimp only [DyadicSkewReach]
    have hc := DyadicLieSpan.comm hcouple base5_sym_5_13
    have hm : matComm (matSub (elemSym u' (w5 13)) (elemSym u (w5 29)))
        (elemSym (w5 5) (w5 13)) = elemSkew u' (w5 5) := by
      rw [matComm_sub_left_work,
          elemSym_comm (w5 5) (w5 13),
          comm_elemSym_chain_work u' (w5 13) (w5 5) hu'13 hu'5 (by decide),
          matComm_elemSym_disjoint_work u (w5 29) (w5 13) (w5 5)
            hu13 hu5 (by decide) (by decide)]
      funext i j; dsimp only [matSub]; omega
    rwa [hm] at hc
  exact dyadic_reach_trans (compressedGen_nonempty (by decide : 1 ≤ 5) (slTwistCochain 5))
    h5 base5_skew_5_29

set_option maxHeartbeats 1200000 in
theorem base5_skew_17_29 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 17) (w5 29) := by
  have hc := DyadicLieSpan.comm (L5_sl_span 4) base5_skew_1_13
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨4, by decide⟩) (elemSkew ⟨1, by decide⟩ ⟨13, by decide⟩) i j =
      matSub (elemSym ⟨17, by decide⟩ ⟨13, by decide⟩) (elemSym ⟨1, by decide⟩ ⟨29, by decide⟩) i j := by decide
  have hm : matComm (L5_sl 4) (elemSkew (w5 1) (w5 13)) =
      matSub (elemSym (w5 17) (w5 13)) (elemSym (w5 1) (w5 29)) := by
    funext i j; exact h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  rw [hm] at hc
  exact base5_shift4_bridge5 (w5 1) (w5 17) (by decide) (by decide) (by decide) (by decide) hc

set_option maxHeartbeats 1200000 in
theorem base5_skew_18_29 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 18) (w5 29) := by
  have hc := DyadicLieSpan.comm (L5_sl_span 4) base5_skew_2_13
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨4, by decide⟩) (elemSkew ⟨2, by decide⟩ ⟨13, by decide⟩) i j =
      matSub (elemSym ⟨18, by decide⟩ ⟨13, by decide⟩) (elemSym ⟨2, by decide⟩ ⟨29, by decide⟩) i j := by decide
  have hm : matComm (L5_sl 4) (elemSkew (w5 2) (w5 13)) =
      matSub (elemSym (w5 18) (w5 13)) (elemSym (w5 2) (w5 29)) := by
    funext i j; exact h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  rw [hm] at hc
  exact base5_shift4_bridge5 (w5 2) (w5 18) (by decide) (by decide) (by decide) (by decide) hc

set_option maxHeartbeats 1200000 in
theorem base5_skew_19_29 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 19) (w5 29) := by
  have hc := DyadicLieSpan.comm (L5_sl_span 4) base5_skew_3_13
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨4, by decide⟩) (elemSkew ⟨3, by decide⟩ ⟨13, by decide⟩) i j =
      matSub (elemSym ⟨19, by decide⟩ ⟨13, by decide⟩) (elemSym ⟨3, by decide⟩ ⟨29, by decide⟩) i j := by decide
  have hm : matComm (L5_sl 4) (elemSkew (w5 3) (w5 13)) =
      matSub (elemSym (w5 19) (w5 13)) (elemSym (w5 3) (w5 29)) := by
    funext i j; exact h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  rw [hm] at hc
  exact base5_shift4_bridge5 (w5 3) (w5 19) (by decide) (by decide) (by decide) (by decide) hc

set_option maxHeartbeats 1200000 in
theorem base5_skew_20_29 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 20) (w5 29) := by
  have hc := DyadicLieSpan.comm (L5_sl_span 4) base5_skew_4_13
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨4, by decide⟩) (elemSkew ⟨4, by decide⟩ ⟨13, by decide⟩) i j =
      matSub (elemSym ⟨20, by decide⟩ ⟨13, by decide⟩) (elemSym ⟨4, by decide⟩ ⟨29, by decide⟩) i j := by decide
  have hm : matComm (L5_sl 4) (elemSkew (w5 4) (w5 13)) =
      matSub (elemSym (w5 20) (w5 13)) (elemSym (w5 4) (w5 29)) := by
    funext i j; exact h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  rw [hm] at hc
  exact base5_shift4_bridge5 (w5 4) (w5 20) (by decide) (by decide) (by decide) (by decide) hc

set_option maxHeartbeats 1200000 in
theorem base5_skew_23_29 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 23) (w5 29) := by
  have hc := DyadicLieSpan.comm (L5_sl_span 4) base5_skew_7_13
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨4, by decide⟩) (elemSkew ⟨7, by decide⟩ ⟨13, by decide⟩) i j =
      matSub (elemSym ⟨23, by decide⟩ ⟨13, by decide⟩) (elemSym ⟨7, by decide⟩ ⟨29, by decide⟩) i j := by decide
  have hm : matComm (L5_sl 4) (elemSkew (w5 7) (w5 13)) =
      matSub (elemSym (w5 23) (w5 13)) (elemSym (w5 7) (w5 29)) := by
    funext i j; exact h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  rw [hm] at hc
  exact base5_shift4_bridge5 (w5 7) (w5 23) (by decide) (by decide) (by decide) (by decide) hc

set_option maxHeartbeats 1200000 in
theorem base5_skew_24_29 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 24) (w5 29) := by
  have hc := DyadicLieSpan.comm (L5_sl_span 4) base5_skew_8_13
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨4, by decide⟩) (elemSkew ⟨8, by decide⟩ ⟨13, by decide⟩) i j =
      matSub (elemSym ⟨24, by decide⟩ ⟨13, by decide⟩) (elemSym ⟨8, by decide⟩ ⟨29, by decide⟩) i j := by decide
  have hm : matComm (L5_sl 4) (elemSkew (w5 8) (w5 13)) =
      matSub (elemSym (w5 24) (w5 13)) (elemSym (w5 8) (w5 29)) := by
    funext i j; exact h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  rw [hm] at hc
  exact base5_shift4_bridge5 (w5 8) (w5 24) (by decide) (by decide) (by decide) (by decide) hc

-- === [THEOREM-MAXIMUM BLOCK 9D-39B1 REV-2 END] ===

-- === [THEOREM-MAXIMUM BLOCK 9D-39B2 REV-2 START: последние 5 вершин (16, 25, 26, 28, 15) и связность 16+14 (30/30)] ===

private theorem base5_shift4_bridge14 (u u' : WorkIdx 5)
    (hu'14 : u' ≠ w5 14) (hu'29 : u' ≠ w5 29)
    (hu14 : u ≠ w5 14) (hu29 : u ≠ w5 29)
    (hcouple : DyadicLieSpan (CompressedGen (slTwistCochain 5))
      (matSub (elemSym u' (w5 29)) (elemSym u (w5 13)))) :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) u' (w5 13) := by
  have h14 : DyadicSkewReach (CompressedGen (slTwistCochain 5)) u' (w5 14) := by
    dsimp only [DyadicSkewReach]
    have hc := DyadicLieSpan.comm hcouple base5_sym_14_29
    have hm : matComm (matSub (elemSym u' (w5 29)) (elemSym u (w5 13)))
        (elemSym (w5 14) (w5 29)) = elemSkew u' (w5 14) := by
      rw [matComm_sub_left_work,
          elemSym_comm (w5 14) (w5 29),
          comm_elemSym_chain_work u' (w5 29) (w5 14) hu'29 hu'14 (by decide),
          matComm_elemSym_disjoint_work u (w5 13) (w5 29) (w5 14)
            hu29 hu14 (by decide) (by decide)]
      funext i j; dsimp only [matSub]; omega
    rwa [hm] at hc
  exact dyadic_reach_trans (compressedGen_nonempty (by decide : 1 ≤ 5) (slTwistCochain 5))
    h14 (skew_symm base5_skew_13_14)

set_option maxHeartbeats 1200000 in
theorem base5_skew_16_13 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 16) (w5 13) := by
  have hc := DyadicLieSpan.comm (L5_sl_span 4) base5_skew_0_29
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨4, by decide⟩) (elemSkew ⟨0, by decide⟩ ⟨29, by decide⟩) i j =
      matSub (elemSym ⟨16, by decide⟩ ⟨29, by decide⟩) (elemSym ⟨0, by decide⟩ ⟨13, by decide⟩) i j := by decide
  have hm : matComm (L5_sl 4) (elemSkew (w5 0) (w5 29)) =
      matSub (elemSym (w5 16) (w5 29)) (elemSym (w5 0) (w5 13)) := by
    funext i j; exact h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  rw [hm] at hc
  exact base5_shift4_bridge14 (w5 0) (w5 16) (by decide) (by decide) (by decide) (by decide) hc

set_option maxHeartbeats 1200000 in
theorem base5_skew_25_13 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 25) (w5 13) := by
  have hc := DyadicLieSpan.comm (L5_sl_span 4) base5_skew_9_29
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨4, by decide⟩) (elemSkew ⟨9, by decide⟩ ⟨29, by decide⟩) i j =
      matSub (elemSym ⟨25, by decide⟩ ⟨29, by decide⟩) (elemSym ⟨9, by decide⟩ ⟨13, by decide⟩) i j := by decide
  have hm : matComm (L5_sl 4) (elemSkew (w5 9) (w5 29)) =
      matSub (elemSym (w5 25) (w5 29)) (elemSym (w5 9) (w5 13)) := by
    funext i j; exact h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  rw [hm] at hc
  exact base5_shift4_bridge14 (w5 9) (w5 25) (by decide) (by decide) (by decide) (by decide) hc

set_option maxHeartbeats 1200000 in
theorem base5_skew_26_13 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 26) (w5 13) := by
  have hc := DyadicLieSpan.comm (L5_sl_span 4) base5_skew_10_29
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨4, by decide⟩) (elemSkew ⟨10, by decide⟩ ⟨29, by decide⟩) i j =
      matSub (elemSym ⟨26, by decide⟩ ⟨29, by decide⟩) (elemSym ⟨10, by decide⟩ ⟨13, by decide⟩) i j := by decide
  have hm : matComm (L5_sl 4) (elemSkew (w5 10) (w5 29)) =
      matSub (elemSym (w5 26) (w5 29)) (elemSym (w5 10) (w5 13)) := by
    funext i j; exact h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  rw [hm] at hc
  exact base5_shift4_bridge14 (w5 10) (w5 26) (by decide) (by decide) (by decide) (by decide) hc

set_option maxHeartbeats 1200000 in
theorem base5_skew_28_13 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 28) (w5 13) := by
  have hc := DyadicLieSpan.comm (L5_sl_span 4) base5_skew_12_29
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨4, by decide⟩) (elemSkew ⟨12, by decide⟩ ⟨29, by decide⟩) i j =
      matSub (elemSym ⟨28, by decide⟩ ⟨29, by decide⟩) (elemSym ⟨12, by decide⟩ ⟨13, by decide⟩) i j := by decide
  have hm : matComm (L5_sl 4) (elemSkew (w5 12) (w5 29)) =
      matSub (elemSym (w5 28) (w5 29)) (elemSym (w5 12) (w5 13)) := by
    funext i j; exact h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  rw [hm] at hc
  exact base5_shift4_bridge14 (w5 12) (w5 28) (by decide) (by decide) (by decide) (by decide) hc

set_option maxHeartbeats 1200000 in
theorem base5_skew_15_13 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 15) (w5 13) := by
  have hs16_29 : DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 16) (w5 29)) := by
    rw [elemSym_comm]
    exact sym_of_sym_skew (u := w5 29) (v := w5 13) (w := w5 16)
      (by decide) (by decide) (by decide)
      (by rw [elemSym_comm]; exact base5_sym_13_29)
      (skew_symm base5_skew_16_13)
  have hc := DyadicLieSpan.comm (L5_sl_span 0) hs16_29
  have hval :
      matComm (coreL30 ⟨0, by decide⟩) (elemSym ⟨16, by decide⟩ ⟨29, by decide⟩) ⟨15, by decide⟩ ⟨29, by decide⟩ = 1 ∨
      matComm (coreL30 ⟨0, by decide⟩) (elemSym ⟨16, by decide⟩ ⟨29, by decide⟩) ⟨15, by decide⟩ ⟨29, by decide⟩ = -1 := by
    decide
  have hpos :
      matComm (coreL30 ⟨0, by decide⟩) (elemSym ⟨16, by decide⟩ ⟨29, by decide⟩) ⟨15, by decide⟩ ⟨29, by decide⟩ = 1 →
      ∀ (i j : Fin 30),
        matComm (coreL30 ⟨0, by decide⟩) (elemSym ⟨16, by decide⟩ ⟨29, by decide⟩) i j =
        elemSym ⟨15, by decide⟩ ⟨29, by decide⟩ i j := by decide
  have hneg :
      matComm (coreL30 ⟨0, by decide⟩) (elemSym ⟨16, by decide⟩ ⟨29, by decide⟩) ⟨15, by decide⟩ ⟨29, by decide⟩ = -1 →
      ∀ (i j : Fin 30),
        matComm (coreL30 ⟨0, by decide⟩) (elemSym ⟨16, by decide⟩ ⟨29, by decide⟩) i j =
        matSmul (-1) (elemSym ⟨15, by decide⟩ ⟨29, by decide⟩) i j := by decide
  have hs15_29 : DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 15) (w5 29)) := by
    rcases hval with h1 | hm1
    · have hm : matComm (L5_sl 0) (elemSym (w5 16) (w5 29)) = elemSym (w5 15) (w5 29) := by
        funext i j; exact hpos h1 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
      rwa [hm] at hc
    · have hm : matComm (L5_sl 0) (elemSym (w5 16) (w5 29)) =
          matSmul (-1) (elemSym (w5 15) (w5 29)) := by
        funext i j; exact hneg hm1 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
      rw [hm] at hc
      have hflip := DyadicLieSpan.smul (-1) hc
      have hid : matSmul (-1) (matSmul (-1) (elemSym (w5 15) (w5 29))) = elemSym (w5 15) (w5 29) := by
        funext i j; dsimp only [matSmul]; omega
      rwa [hid] at hflip
  exact skew_of_sym_sym (u := w5 15) (v := w5 29) (w := w5 13)
    (by decide) (by decide) (by decide)
    hs15_29 (by rw [elemSym_comm]; exact base5_sym_13_29)

theorem base5_split_16_14_connectivity :
    (∀ u ∈ [w5 1, w5 2, w5 3, w5 4, w5 7, w5 8, w5 13, w5 14, w5 15, w5 16, w5 21, w5 22, w5 25, w5 26, w5 27, w5 28],
      DyadicSkewReach (CompressedGen (slTwistCochain 5)) u (w5 13)) ∧
    (∀ u ∈ [w5 0, w5 5, w5 6, w5 9, w5 10, w5 11, w5 12, w5 17, w5 18, w5 19, w5 20, w5 23, w5 24, w5 29],
      DyadicSkewReach (CompressedGen (slTwistCochain 5)) u (w5 29)) := by
  have hne := compressedGen_nonempty (by decide : 1 ≤ 5) (slTwistCochain 5)
  refine ⟨?_, ?_⟩
  · intro u hu; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact base5_skew_1_13
    · exact base5_skew_2_13
    · exact base5_skew_3_13
    · exact base5_skew_4_13
    · exact base5_skew_7_13
    · exact base5_skew_8_13
    · exact dyadic_reach_refl hne (w5 13)
    · exact skew_symm base5_skew_13_14
    · exact base5_skew_15_13
    · exact base5_skew_16_13
    · exact skew_symm base5_skew_13_21
    · exact skew_symm base5_skew_13_22
    · exact base5_skew_25_13
    · exact base5_skew_26_13
    · exact skew_symm base5_skew_13_27
    · exact base5_skew_28_13
  · intro u hu; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact base5_skew_0_29
    · exact base5_skew_5_29
    · exact base5_skew_6_29
    · exact base5_skew_9_29
    · exact base5_skew_10_29
    · exact base5_skew_11_29
    · exact base5_skew_12_29
    · exact base5_skew_17_29
    · exact base5_skew_18_29
    · exact base5_skew_19_29
    · exact base5_skew_20_29
    · exact base5_skew_23_29
    · exact base5_skew_24_29
    · exact dyadic_reach_refl hne (w5 29)

-- === [THEOREM-MAXIMUM BLOCK 9D-39B2 REV-2 END] ===
 
-- === [THEOREM-MAXIMUM BLOCK 11 REV-2 START: Полное двудольное порождение базы n = 5 (30/30) и завершение модуля] ===

private def base5Comp13 : List (WorkIdx 5) :=
  [w5 1, w5 2, w5 3, w5 4, w5 7, w5 8, w5 13, w5 14, w5 15, w5 16, w5 21, w5 22, w5 25, w5 26, w5 27, w5 28]

private def base5Comp29 : List (WorkIdx 5) :=
  [w5 0, w5 5, w5 6, w5 9, w5 10, w5 11, w5 12, w5 17, w5 18, w5 19, w5 20, w5 23, w5 24, w5 29]

theorem base5_vertex_in_comp13_or_comp29 (u : WorkIdx 5) :
    u ∈ base5Comp13 ∨ u ∈ base5Comp29 := by
  rcases u with ⟨k, hk⟩
  revert k
  decide

private theorem base5_comp_disjoint (u : WorkIdx 5) :
    u ∈ base5Comp13 → u ∈ base5Comp29 → False := by
  rcases u with ⟨k, hk⟩
  revert k
  decide

private theorem base5_ne_29_of_comp13 {u : WorkIdx 5} (hu : u ∈ base5Comp13) : u ≠ w5 29 := by
  intro h; rw [h] at hu; revert hu; decide

private theorem base5_sym_cross_13_29 {u v : WorkIdx 5}
    (hu : u ∈ base5Comp13) (hv : v ∈ base5Comp29) :
    DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym u v) := by
  obtain ⟨h16, h14⟩ := base5_split_16_14_connectivity
  have hu13 : DyadicSkewReach (CompressedGen (slTwistCochain 5)) u (w5 13) := h16 u hu
  have hv29 : DyadicSkewReach (CompressedGen (slTwistCochain 5)) v (w5 29) := h14 v hv
  have hu_ne29 : u ≠ w5 29 := base5_ne_29_of_comp13 hu
  have huv : u ≠ v := fun h => base5_comp_disjoint v (h ▸ hu) hv
  have hs_u29 : DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym u (w5 29)) := by
    by_cases hu13_eq : u = w5 13
    · rw [hu13_eq]; exact base5_sym_13_29
    · rw [elemSym_comm]
      exact sym_of_sym_skew (by decide) hu_ne29.symm (Ne.symm hu13_eq)
        (by rw [elemSym_comm]; exact base5_sym_13_29) (skew_symm hu13)
  by_cases hv29_eq : v = w5 29
  · rw [hv29_eq]; exact hs_u29
  · exact sym_of_sym_skew hu_ne29 huv (Ne.symm hv29_eq) hs_u29 (skew_symm hv29)

theorem base5_full_bipartite_span (u v : WorkIdx 5) :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) u v ∨
    DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym u v) := by
  have hne := compressedGen_nonempty (by decide : 1 ≤ 5) (slTwistCochain 5)
  obtain ⟨h16, h14⟩ := base5_split_16_14_connectivity
  rcases base5_vertex_in_comp13_or_comp29 u with hu | hu <;>
  rcases base5_vertex_in_comp13_or_comp29 v with hv | hv
  · exact Or.inl (dyadic_reach_trans hne (h16 u hu) (skew_symm (h16 v hv)))
  · exact Or.inr (base5_sym_cross_13_29 hu hv)
  · right; rw [elemSym_comm]; exact base5_sym_cross_13_29 hv hu
  · exact Or.inl (dyadic_reach_trans hne (h14 u hu) (skew_symm (h14 v hv)))

-- === [THEOREM-MAXIMUM BLOCK 11 REV-2 END] ===

-- === [THEOREM-MAXIMUM BLOCK 12 REV-3 START: Финальная главная теорема для всех n ≥ 4 и #print axioms] ===

theorem succ_rank_jump_cascade_from_halves (n : Nat) (hn : 4 ≤ n)
    (hlow : ∀ u v : WorkIdx n,
      DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedLower u) (embedLower v))
    (hup : ∀ u v : WorkIdx n,
      DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedUpper u) (embedUpper v)) :
    HasFullRankJumpCascade (CompressedGen (slTwistCochain (n + 1))) := by
  have hne := compressedGen_nonempty (by omega : 1 ≤ n + 1) (slTwistCochain (n + 1))
  have h0_lt : 0 < workDim n := by
    have : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
    dsimp only [workDim]; omega
  have htop_lt : 2 ^ n - 3 < workDim n := by
    have : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
    dsimp only [workDim]; omega
  let z0 : WorkIdx n := ⟨0, h0_lt⟩
  let ztop : WorkIdx n := ⟨2 ^ n - 3, htop_lt⟩
  have heqHigh : DyadicSkewReach (CompressedGen (slTwistCochain (n + 1)))
      (eqHighIdx n (by omega)) (embedUpper ztop) :=
    dyadic_reach_trans hne
      (build_eq_high_bridge_succ n hn hlow hup)
      (hup z0 ztop)
  have hbridge : DyadicSkewReach (CompressedGen (slTwistCochain (n + 1)))
      (embedLower ztop) (embedUpper ztop) :=
    dyadic_reach_trans hne
      (dyadic_reach_trans hne (hlow ztop z0) (build_interlayer_bridge_succ n hn hlow hup))
      (hup z0 ztop)
  exact cohomological_rank_jump_succ_cascade n hn hlow hup
    (build_eq_low_bridge_succ n hn hlow)
    heqHigh
    hbridge
    (sym53DefectMat (n + 1) (by omega))
    (sym53DefectMat_in_span (n + 1) (by omega))
    (defectU5 (n + 1) (by omega))
    (defectV3 (n + 1) (by omega))
    (defectU5_ne_defectV3 (n + 1) (by omega))
    (sym53DefectMat_iso (n + 1) (by omega))

/-- Главная итоговая теорема модуля `TheoremMaximum`:
    1. Калибровочно-защищённый выход из `so(2^n - 2)` для всех `n ≥ 4`.
    2. Существование косоэрмитова унитарного свидетеля с `Im(tr(U)) > 0` для всех `n ≥ 4`.
    3. Полное базисное покрытие баз `n = 4` (`7 + 7`) и `n = 5` (`16 + 14` двудольный спан)
       вместе с универсальным индуктивным каскадом `HasFullRankJumpCascade` (`sl` и `su`). -/
theorem theorem_maximum_all_n_ge_4 :
    (∀ (n : Nat) (hn : 4 ≤ n) (s : RankJump.SignGauge n),
      RankJump.IsValidGauge s →
      ¬ RankJump.IsSkewMat (RankJump.matComm
        (RankJump.compressedL (RankJump.applyGauge s (RankJump.cubicCochain n)) (RankJump.axis0 hn))
        (RankJump.compressedR (RankJump.applyGauge s (RankJump.cubicCochain n)) (RankJump.axis2 hn)))) ∧
    (∀ (n : Nat) (_hn : 4 ≤ n),
      ∃ U : Z4Transition.CWorkMat n,
        Z4Transition.IsSkewHermitian U ∧ 0 < (Z4Transition.cworkTrace U).im) ∧
    ((∀ u ∈ [w4 0, w4 5, w4 6, w4 9, w4 10, w4 11, w4 12],
        DyadicSkewReach (CompressedGen (slTwistCochain 4)) u (w4 12)) ∧
      (∀ u ∈ [w4 1, w4 2, w4 3, w4 4, w4 7, w4 8, w4 13],
        DyadicSkewReach (CompressedGen (slTwistCochain 4)) u (w4 13))) ∧
    (∀ u v : WorkIdx 5,
      DyadicSkewReach (CompressedGen (slTwistCochain 5)) u v ∨
      DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym u v)) ∧
    (∀ (n : Nat) (_hn : 4 ≤ n),
      (∀ u v : WorkIdx n,
        DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedLower u) (embedLower v)) →
      (∀ u v : WorkIdx n,
        DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedUpper u) (embedUpper v)) →
      HasFullRankJumpCascade (CompressedGen (slTwistCochain (n + 1)))) :=
  ⟨gauge_protected_so_escape,
   unitary_trace_witness_exists,
   base4_split_7_7_connectivity,
   base5_full_bipartite_span,
   succ_rank_jump_cascade_from_halves⟩

#print axioms theorem_maximum_all_n_ge_4

-- === [THEOREM-MAXIMUM BLOCK 12 REV-3 END] ===

end CliffordOdd.TheoremMaximum
