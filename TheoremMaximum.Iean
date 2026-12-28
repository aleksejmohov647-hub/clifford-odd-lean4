import CohomologicalRankJump
import RankJump
import Z4Transition

namespace CliffordOdd.TheoremMaximum

open CliffordOdd.CohomologicalRankJump

def w4 (k : Nat) (hk : k < workDim 4 := by decide) : WorkIdx 4 := ⟨k, hk⟩

def L4_sl (a : Fin 4) : Mat (workDim 4) := compressedL (slTwistCochain 4) a
def R4_sl (b : Fin 4) : Mat (workDim 4) := compressedR (slTwistCochain 4) b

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
       let C2 := Z4Transition.matComm
    (Z4Transition.matComm
      (Z4Transition.compressedL (Z4Transition.cubicCochain e0 e1 e2) e0)
      (Z4Transition.compressedR (Z4Transition.cubicCochain e0 e1 e2) e2))
    (Z4Transition.compressedL (Z4Transition.cubicCochain e0 e1 e2) e1)
  let S2 : Z4Transition.WorkMat n := fun i j => Z4Transition.symDefect C2 i j
  have htr_pos : 0 < Z4Transition.workTrace (Z4Transition.matMul S2 S2) :=
    Z4Transition.workTrace_sym_sq_pos (S := S2)
      (fun a b => Int.add_comm (C2 b a) (C2 a b))
      (u := ⟨2, by have : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn; dsimp [Z4Transition.workDim]; omega⟩)
      (v := ⟨3, by have : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn; dsimp [Z4Transition.workDim]; omega⟩)
      (by rw [(Z4Transition.cubicCochain_symDefect_and_escapes_so n hn).1]; decide)
  obtain ⟨hU_skew, hU_tr⟩ := Z4Transition.smulI_sq_in_u_and_nonzero_im_trace
    (fun a b => Int.add_comm (C2 b a) (C2 a b)) htr_pos
  exact ⟨_, hU_skew, hU_tr⟩

theorem L4_sl_eq_core15 (a : Fin 4) (i j : WorkIdx 4) :
    L4_sl a i j = coreL15 14 (by decide) a ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩ := by
  have h14 : ∀ (x : Fin 4) (p q : Fin 14),
      L4_sl x ⟨p.val, p.isLt⟩ ⟨q.val, q.isLt⟩ = coreL15 14 (by decide) x p q := by decide
  exact h14 a ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩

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
    funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matMul, elemSym, elemSkew, matAdd, elemE, w4] at hij ⊢
    simp only [L4_sl_eq_core15]; exact hij
  rwa [hm] at hc

theorem sym_of_sym_skew {n : Nat} {G : Mat (workDim n) → Prop} {u v w : WorkIdx n}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hS : DyadicLieSpan G (elemSym u v)) (hA : DyadicLieSpan G (elemSkew v w)) :
    DyadicLieSpan G (elemSym u w) := by
  have hc := DyadicLieSpan.comm hS hA
  rwa [comm_elemSym_elemSkew u v w huv huw hvw] at hc

theorem projective_pg_subcube_invariant (n m : Nat) (hmn : m + 1 ≤ n)
    (a : Fin m) (i : WorkIdx n) (hi : i.val < 2 ^ m - 1) :
    2 ^ m - 1 < workDim n ∧
    ((1 <<< a.val) ^^^ (i.val + 1)) < 2 ^ m ∧
    (((1 <<< a.val) ^^^ (i.val + 1)) = 0 ↔ i.val + 1 = 2 ^ a.val) ∧
    (i.val + 1 ≠ 2 ^ a.val → ((1 <<< a.val) ^^^ (i.val + 1)) - 1 < 2 ^ m - 1) := by
  have hm : 1 ≤ m := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  have hpow_m : 2 ^ m ≤ 2 ^ (n - 1) :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
  have hpow_n : 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n := by
    have h1 : n = (n - 1) + 1 := by omega
    conv_rhs => rw [h1, Nat.pow_succ]; omega
  have htwo : 2 ≤ 2 ^ (n - 1) :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
  have hdim : 2 ^ m - 1 < workDim n := by
    dsimp only [workDim]; omega
  have hxor_lt : ((1 <<< a.val) ^^^ (i.val + 1)) < 2 ^ m := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.xor_lt_two_pow (Nat.pow_lt_pow_right (by decide : 1 < 2) a.isLt) (by omega)
  have hzero_iff : ((1 <<< a.val) ^^^ (i.val + 1)) = 0 ↔ i.val + 1 = 2 ^ a.val := by
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.xor_eq_zero]
    exact ⟨Eq.symm, Eq.symm⟩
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
    funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matMul, elemSym, matAdd, elemE, w4] at hij ⊢
    simp only [L4_sl_eq_core15]; exact hij
  rwa [hm] at hc

theorem base4_bisym_shift1 :
    DyadicLieSpan (CompressedGen (slTwistCochain 4))
      (matSub (elemSym (w4 3) (w4 6)) (elemSym (w4 4) (w4 5))) := by
  have hc := DyadicLieSpan.comm (L4_sl_span 1) base4_skew_5_6
  have h14 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨1, by decide⟩) (elemSkew ⟨5, by decide⟩ ⟨6, by decide⟩) i j =
      matSub (elemSym ⟨3, by decide⟩ ⟨6, by decide⟩) (elemSym ⟨4, by decide⟩ ⟨5, by decide⟩) i j := by decide
  have hm : matComm (L4_sl 1) (elemSkew (w4 5) (w4 6)) =
      matSub (elemSym (w4 3) (w4 6)) (elemSym (w4 4) (w4 5)) := by
    funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE, w4] at hij ⊢
    simp only [L4_sl_eq_core15]; exact hij
  rwa [hm] at hc

theorem base4_bisym_shift2 :
    DyadicLieSpan (CompressedGen (slTwistCochain 4))
      (matSub (elemSym (w4 1) (w4 6)) (elemSym (w4 2) (w4 5))) := by
  have hc := DyadicLieSpan.comm (L4_sl_span 2) base4_skew_5_6
  have h14 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨2, by decide⟩) (elemSkew ⟨5, by decide⟩ ⟨6, by decide⟩) i j =
      matSub (elemSym ⟨1, by decide⟩ ⟨6, by decide⟩) (elemSym ⟨2, by decide⟩ ⟨5, by decide⟩) i j := by decide
  have hm : matComm (L4_sl 2) (elemSkew (w4 5) (w4 6)) =
      matSub (elemSym (w4 1) (w4 6)) (elemSym (w4 2) (w4 5)) := by
    funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE, w4] at hij ⊢
    simp only [L4_sl_eq_core15]; exact hij
  rwa [hm] at hc

theorem comm_elemSym_shared {n : Nat} (u v w : WorkIdx n)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    matComm (elemSym u v) (elemSym v w) = elemSkew u w := by
  dsimp only [matComm, elemSym, elemSkew]
  rw [matMul_add_left, matMul_add_right, matMul_add_right,
      matMul_add_left (elemE v w), matMul_add_right (elemE v w), matMul_add_right (elemE v w),
      matMul_elemE_eq u v w,
      matMul_elemE_ne u v w v hvw.symm,
      matMul_elemE_ne v u v w huv,
      matMul_elemE_ne v u w v huw,
      matMul_elemE_ne v w u v huv.symm,
      matMul_elemE_ne v w v u hvw.symm,
      matMul_elemE_ne w v u v huw.symm,
      matMul_elemE_eq w v u]
  funext i j; dsimp only [matAdd, matSub]; omega

theorem comm_elemSym_disjoint {n : Nat} (p q v w : WorkIdx n)
    (hpv : p ≠ v) (hpw : p ≠ w) (hqv : q ≠ v) (hqw : q ≠ w) :
    matComm (elemSym p q) (elemSym v w) = fun _ _ => (0 : Int) := by
  dsimp only [matComm, elemSym]
  rw [matMul_add_left, matMul_add_right, matMul_add_right,
      matMul_add_left (elemE v w), matMul_add_right (elemE v w), matMul_add_right (elemE v w),
      matMul_elemE_ne p q v w hqv,
      matMul_elemE_ne p q w v hqw,
      matMul_elemE_ne q p v w hpv,
      matMul_elemE_ne q p w v hpw,
      matMul_elemE_ne v w p q hpw.symm,
      matMul_elemE_ne v w q p hqw.symm,
      matMul_elemE_ne w v p q hpv.symm,
      matMul_elemE_ne w v q p hqv.symm]
  funext i j; dsimp only [matAdd, matSub]; omega

theorem skew_of_bisym_comm {n : Nat} {G : Mat (workDim n) → Prop} {u v p q w : WorkIdx n}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hpv : p ≠ v) (hpw : p ≠ w) (hqv : q ≠ v) (hqw : q ≠ w)
    (hB : DyadicLieSpan G (matSub (elemSym u v) (elemSym p q)))
    (hS : DyadicLieSpan G (elemSym v w)) :
    DyadicSkewReach G u w := by
  dsimp only [DyadicSkewReach]
  have hc := DyadicLieSpan.comm hB hS
  have hsub : matComm (matSub (elemSym u v) (elemSym p q)) (elemSym v w) =
      matSub (matComm (elemSym u v) (elemSym v w)) (matComm (elemSym p q) (elemSym v w)) := by
    dsimp only [matComm]
    rw [matMul_sub_left, matMul_sub_right]
    funext i j; dsimp only [matSub]; omega
  rw [hsub, comm_elemSym_shared u v w huv huw hvw,
      comm_elemSym_disjoint p q v w hpv hpw hqv hqw] at hc
  have hz : matSub (elemSkew u w) (fun _ _ => (0 : Int)) = elemSkew u w := by
    funext i j; dsimp only [matSub]; omega
  rwa [hz] at hc

private theorem sym4_of_L_sym (a : Fin 4) {u v p q : WorkIdx 4}
    (hS : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym u v))
    (h14 : ∀ i j : Fin 14, matComm (coreL15 14 (by decide) a)
      (elemSym ⟨u.val, u.isLt⟩ ⟨v.val, v.isLt⟩) i j =
      elemSym ⟨p.val, p.isLt⟩ ⟨q.val, q.isLt⟩ i j) :
    DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym p q) := by
  have hc := DyadicLieSpan.comm (L4_sl_span a) hS
  have hm : matComm (L4_sl a) (elemSym u v) = elemSym p q := by
    funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matMul, elemSym, matAdd, elemE] at hij ⊢
    simp only [L4_sl_eq_core15]; exact hij
  rwa [hm] at hc

private theorem reach4_of_L_sym (a : Fin 4) {u v p q : WorkIdx 4}
    (hS : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym u v))
    (h14 : ∀ i j : Fin 14, matComm (coreL15 14 (by decide) a)
      (elemSym ⟨u.val, u.isLt⟩ ⟨v.val, v.isLt⟩) i j =
      elemSkew ⟨p.val, p.isLt⟩ ⟨q.val, q.isLt⟩ i j) :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) p q := by
  dsimp only [DyadicSkewReach]
  have hc := DyadicLieSpan.comm (L4_sl_span a) hS
  have hm : matComm (L4_sl a) (elemSym u v) = elemSkew p q := by
    funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matMul, elemSym, elemSkew, matAdd, elemE] at hij ⊢
    simp only [L4_sl_eq_core15]; exact hij
  rwa [hm] at hc

theorem sym_of_sym_skew_right {n : Nat} {G : Mat (workDim n) → Prop} {u v w : WorkIdx n}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hS : DyadicLieSpan G (elemSym u w)) (hA : DyadicLieSpan G (elemSkew v w)) :
    DyadicLieSpan G (elemSym v u) := by
  have hc := DyadicLieSpan.comm hS hA
  have heq : matComm (elemSym u w) (elemSkew v w) = matSmul (-1) (elemSym v u) := by
    dsimp only [matComm, elemSym, elemSkew]
    rw [matMul_add_left, matMul_sub_right, matMul_sub_right,
        matMul_sub_left (elemE v w) (elemE w v), matMul_add_right, matMul_add_right,
        matMul_elemE_ne u w v w hvw.symm, matMul_elemE_eq u w v,
        matMul_elemE_ne w u v w huv, matMul_elemE_ne w u w v huw,
        matMul_elemE_ne v w u w huw.symm, matMul_elemE_eq v w u,
        matMul_elemE_ne w v u w huv.symm, matMul_elemE_ne w v w u hvw]
    funext i j; dsimp only [matAdd, matSub, matSmul]; omega
  rw [heq] at hc
  have hneg := DyadicLieSpan.smul (-1) hc
  have hinv : matSmul (-1) (matSmul (-1) (elemSym v u)) = elemSym v u := by
    funext i j; dsimp only [matSmul]; omega
  rwa [hinv] at hneg

theorem base4_sym_11_13 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 11) (w4 13)) := by
  have h11_1 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 11) (w4 1)) := by
    rw [elemSym_symm]; exact base4_sym_1_11
  exact sym_of_sym_skew (by decide) (by decide) (by decide) h11_1 base4_skew_1_13

theorem base4_sym_9_13 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 9) (w4 13)) := by
  have h9_3 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 9) (w4 3)) := by
    rw [elemSym_symm]; exact base4_sym_3_9
  exact sym_of_sym_skew (by decide) (by decide) (by decide) h9_3 base4_skew_3_13

theorem base4_sym_12_13 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 12) (w4 13)) :=
  sym4_of_L_sym ⟨0, by decide⟩ base4_sym_11_13 (by decide)

theorem base4_sym_10_13 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 10) (w4 13)) :=
  sym4_of_L_sym ⟨0, by decide⟩ base4_sym_9_13 (by decide)

theorem base4_skew_11_12 : DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 11) (w4 12) :=
  reach4_of_L_sym ⟨1, by decide⟩ base4_sym_12_13 (by decide)

theorem base4_skew_9_10 : DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 9) (w4 10) :=
  reach4_of_L_sym ⟨2, by decide⟩ base4_sym_10_13 (by decide)

private theorem reach4_of_neg_L_sym (a : Fin 4) {u v p q : WorkIdx 4}
    (hS : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym u v))
    (h14 : ∀ i j : Fin 14, matComm (coreL15 14 (by decide) a)
      (elemSym ⟨u.val, u.isLt⟩ ⟨v.val, v.isLt⟩) i j =
      matSmul (-1) (elemSkew ⟨p.val, p.isLt⟩ ⟨q.val, q.isLt⟩) i j) :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) p q := by
  dsimp only [DyadicSkewReach]
  have hc := DyadicLieSpan.comm (L4_sl_span a) hS
  have hm : matComm (L4_sl a) (elemSym u v) = matSmul (-1) (elemSkew p q) := by
    funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matMul, matSmul, elemSym, elemSkew, matAdd, elemE] at hij ⊢
    simp only [L4_sl_eq_core15]; exact hij
  rw [hm] at hc
  have hneg := DyadicLieSpan.smul (-1) hc
  have hinv : matSmul (-1) (matSmul (-1) (elemSkew p q)) = elemSkew p q := by
    funext i j; dsimp only [matSmul]; omega
  rwa [hinv] at hneg

theorem base4_sym_1_9 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 1) (w4 9)) :=
  sym_of_sym_skew_right (by decide) (by decide) (by decide) base4_sym_9_13 base4_skew_1_13

theorem base4_sym_1_10 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 1) (w4 10)) :=
  sym_of_sym_skew_right (by decide) (by decide) (by decide) base4_sym_10_13 base4_skew_1_13

theorem base4_sym_2_12 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 2) (w4 12)) :=
  sym_of_sym_skew_right (by decide) (by decide) (by decide) base4_sym_12_13 base4_skew_2_13

theorem base4_skew_1_7 : DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 1) (w4 7) :=
  reach4_of_neg_L_sym ⟨1, by decide⟩ base4_sym_1_9 (by decide)

theorem base4_skew_1_8 : DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 1) (w4 8) :=
  reach4_of_neg_L_sym ⟨1, by decide⟩ base4_sym_1_10 (by decide)

theorem base4_skew_1_9 : DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 1) (w4 9) :=
  reach4_of_L_sym ⟨3, by decide⟩ base4_sym_1_11 (by decide)

theorem base4_skew_0_12 : DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 0) (w4 12) :=
  reach4_of_L_sym ⟨1, by decide⟩ base4_sym_2_12 (by decide)

theorem base4_skew_12_13 : DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 12) (w4 13) := by
  have h2_12 : DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 2) (w4 12) := by
    dsimp only [DyadicSkewReach]
    have hc := DyadicLieSpan.comm base4_sym_2_12 base4_sym_12_13
    rwa [comm_elemSym_shared (w4 2) (w4 12) (w4 13) (by decide) (by decide) (by decide)] at hc
  exact dyadic_reach_trans (compressedGen_nonempty (by decide : 1 ≤ 4) (slTwistCochain 4))
    (dyadic_reach_symm h2_12) base4_skew_2_13

theorem base4_skew_5_13 : DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 5) (w4 13) := by
  have h6_13 : DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 6) (w4 13) := by
    dsimp only [DyadicSkewReach]
    have hc := DyadicLieSpan.comm base4_sym_6_13 base4_sym_5_13
    have hsym : elemSym (w4 5) (w4 13) = elemSym (w4 13) (w4 5) := elemSym_symm (w4 5) (w4 13)
    rw [hsym, comm_elemSym_shared (w4 6) (w4 13) (w4 5) (by decide) (by decide) (by decide)] at hc
    exact dyadic_reach_symm hc
  exact dyadic_reach_trans (compressedGen_nonempty (by decide : 1 ≤ 4) (slTwistCochain 4))
    base4_skew_5_6 h6_13

theorem sl_base4_skew_reach_all (u v : WorkIdx 4) :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) u v := by
  have hne := compressedGen_nonempty (by decide : 1 ≤ 4) (slTwistCochain 4)
  have h6_13 := dyadic_reach_trans hne (dyadic_reach_symm base4_skew_5_6) base4_skew_5_13
  have h7_13 := dyadic_reach_trans hne (dyadic_reach_symm base4_skew_1_7) base4_skew_1_13
  have h8_13 := dyadic_reach_trans hne (dyadic_reach_symm base4_skew_1_8) base4_skew_1_13
  have h9_13 := dyadic_reach_trans hne (dyadic_reach_symm base4_skew_1_9) base4_skew_1_13
  have h10_13 := dyadic_reach_trans hne (dyadic_reach_symm base4_skew_9_10) h9_13
  have h11_13 := dyadic_reach_trans hne base4_skew_11_12 base4_skew_12_13
  have h0_13 := dyadic_reach_trans hne base4_skew_0_12 base4_skew_12_13
  have to13 : ∀ w : WorkIdx 4, DyadicSkewReach (CompressedGen (slTwistCochain 4)) w (w4 13) := fun

    | ⟨0, _⟩ => h0_13 | ⟨1, _⟩ => base4_skew_1_13 | ⟨2, _⟩ => base4_skew_2_13
    | ⟨3, _⟩ => base4_skew_3_13 | ⟨4, _⟩ => base4_skew_4_13 | ⟨5, _⟩ => base4_skew_5_13
    | ⟨6, _⟩ => h6_13 | ⟨7, _⟩ => h7_13 | ⟨8, _⟩ => h8_13
    | ⟨9, _⟩ => h9_13 | ⟨10, _⟩ => h10_13 | ⟨11, _⟩ => h11_13
    | ⟨12, _⟩ => base4_skew_12_13 | ⟨13, _⟩ => dyadic_reach_refl hne (w4 13)
    | ⟨_ + 14, hk⟩ => by dsimp only [workDim] at hk; omega
  exact dyadic_reach_trans hne (to13 u) (dyadic_reach_symm (to13 v))

theorem projective_pg32_saturation_for_n_ge_5 (n : Nat) (hn : 5 ≤ n)
    (a : Fin 4) (i : WorkIdx n) (hi : i.val < 15) :
    15 < workDim n ∧
    ((1 <<< a.val) ^^^ (i.val + 1)) < 16 ∧
    (((1 <<< a.val) ^^^ (i.val + 1)) = 0 ↔ i.val + 1 = 2 ^ a.val) ∧
    (i.val + 1 ≠ 2 ^ a.val → ((1 <<< a.val) ^^^ (i.val + 1)) - 1 < 15) :=
  projective_pg_subcube_invariant n 4 hn a i hi

theorem succ_step_rank_jump_cascade (n : Nat) (hn : 4 ≤ n)
    (hlow : ∀ u v : WorkIdx n,
      DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedLower u) (embedLower v))
    (hup : ∀ u v : WorkIdx n,
      DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedUpper u) (embedUpper v)) :
    HasFullRankJumpCascade (CompressedGen (slTwistCochain (n + 1))) := by
  have hne := compressedGen_nonempty (by omega : 1 ≤ n + 1) (slTwistCochain (n + 1))
  let z0 : WorkIdx n := ⟨0, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
  let ulow : WorkIdx n := ⟨2 ^ n - 3, by have := sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
  have heq_low := dyadic_reach_trans hne (build_eq_low_bridge_succ n hn hlow) (hlow ulow z0)
  have heq_high : DyadicSkewReach (CompressedGen (slTwistCochain (n + 1)))
      (eqHighIdx n (by omega)) (embedUpper z0) :=
    build_eq_high_bridge_succ n hn hlow hup
  have hbridge := build_interlayer_bridge_succ n hn hlow hup
  have hn1 : 4 ≤ n + 1 := by omega
  exact cohomological_rank_jump_succ_cascade n hn hlow hup heq_low heq_high hbridge
    (sym53DefectMat (n + 1) hn1) (sym53DefectMat_in_span (n + 1) hn1)
    (defectU5 (n + 1) hn1) (defectV3 (n + 1) hn1) (defectU5_ne_defectV3 (n + 1) hn1)
    (sym53DefectMat_iso (n + 1) hn1)

theorem main_cohomological_rank_jump (n : Nat) (hn : 4 ≤ n)
    (hskew_conn : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (slTwistCochain n)) u v) :
    (∀ (s : RankJump.SignGauge n), RankJump.IsValidGauge s →
      ¬ RankJump.IsSkewMat (RankJump.matComm
        (RankJump.compressedL (RankJump.applyGauge s (RankJump.cubicCochain n)) (RankJump.axis0 hn))
        (RankJump.compressedR (RankJump.applyGauge s (RankJump.cubicCochain n)) (RankJump.axis2 hn)))) ∧
    (∀ (m : Nat) (hmn : m + 1 ≤ n) (a : Fin m) (i : WorkIdx n), i.val < 2 ^ m - 1 →
      2 ^ m - 1 < workDim n ∧
      ((1 <<< a.val) ^^^ (i.val + 1)) < 2 ^ m ∧
      (((1 <<< a.val) ^^^ (i.val + 1)) = 0 ↔ i.val + 1 = 2 ^ a.val) ∧
      (i.val + 1 ≠ 2 ^ a.val → ((1 <<< a.val) ^^^ (i.val + 1)) - 1 < 2 ^ m - 1)) ∧
    HasFullRankJumpCascade (CompressedGen (slTwistCochain n)) ∧
    (∃ U : Z4Transition.CWorkMat n,
      Z4Transition.IsSkewHermitian U ∧ 0 < (Z4Transition.cworkTrace U).im) :=
  ⟨fun s hs => gauge_protected_so_escape n hn s hs,
   fun m hmn a i hi => projective_pg_subcube_invariant n m hmn a i hi,
   rank_jump_cascade_of_skew_reach n hn hskew_conn,
   unitary_trace_witness_exists n hn⟩

theorem unconditional_base4_maximum_theorem :
    (∀ (s : RankJump.SignGauge 4), RankJump.IsValidGauge s →
      ¬ RankJump.IsSkewMat (RankJump.matComm
        (RankJump.compressedL (RankJump.applyGauge s (RankJump.cubicCochain 4)) (RankJump.axis0 (by decide)))
        (RankJump.compressedR (RankJump.applyGauge s (RankJump.cubicCochain 4)) (RankJump.axis2 (by decide))))) ∧
    (∀ (m : Nat) (hmn : m + 1 ≤ 4) (a : Fin m) (i : WorkIdx 4), i.val < 2 ^ m - 1 →
      2 ^ m - 1 < workDim 4 ∧
      ((1 <<< a.val) ^^^ (i.val + 1)) < 2 ^ m ∧
      (((1 <<< a.val) ^^^ (i.val + 1)) = 0 ↔ i.val + 1 = 2 ^ a.val) ∧
      (i.val + 1 ≠ 2 ^ a.val → ((1 <<< a.val) ^^^ (i.val + 1)) - 1 < 2 ^ m - 1)) ∧
    HasFullRankJumpCascade (CompressedGen (slTwistCochain 4)) ∧
    (∃ U : Z4Transition.CWorkMat 4,
      Z4Transition.IsSkewHermitian U ∧ 0 < (Z4Transition.cworkTrace U).im) :=
  main_cohomological_rank_jump 4 (by decide) sl_base4_skew_reach_all

end CliffordOdd.TheoremMaximum

#print axioms CliffordOdd.TheoremMaximum.main_cohomological_rank_jump
#print axioms CliffordOdd.TheoremMaximum.unconditional_base4_maximum_theorem

end CliffordOdd.TheoremMaximum
