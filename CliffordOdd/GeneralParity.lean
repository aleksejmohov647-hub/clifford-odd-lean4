namespace CliffordGeneralParity

abbrev BasisIdx (n : Nat) := Fin (2 ^ n)
abbrev WorkIdx (n : Nat) := Fin (2 ^ n - 2)
abbrev WorkMat (n : Nat) := WorkIdx n → WorkIdx n → Int

def embedWork {n : Nat} (i : WorkIdx n) : BasisIdx n :=
  ⟨i.val + 1, by have hi := i.isLt; omega⟩

theorem embedWork_inj {n : Nat} {i j : WorkIdx n}
    (h : embedWork i = embedWork j) : i = j := by
  have hv : i.val + 1 = j.val + 1 := congrArg Fin.val h
  exact Fin.ext (by omega)

def inWorkMask {n : Nat} (x : BasisIdx n) : Bool :=
  decide (1 ≤ x.val) && decide (x.val + 1 < 2 ^ n)

theorem inWorkMask_eq_true_iff {n : Nat} (x : BasisIdx n) :
    inWorkMask x = true ↔ ∃ t : WorkIdx n, embedWork t = x := by
  unfold inWorkMask
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro hx
    exact ⟨⟨x.val - 1, by omega⟩, Fin.ext (by dsimp [embedWork]; omega)⟩
  · rintro ⟨t, rfl⟩
    have ht := t.isLt
    dsimp [embedWork]
    omega

theorem inWorkMask_false_iff {n : Nat} (x : BasisIdx n) :
    inWorkMask x = false ↔ x.val = 0 ∨ x.val = 2 ^ n - 1 := by
  have hlt : x.val < 2 ^ n := x.isLt
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  let m := 2 ^ n
  change x.val < m at hlt
  change 1 ≤ m at hpow
  change inWorkMask x = false ↔ x.val = 0 ∨ x.val = m - 1
  unfold inWorkMask
  change (decide (1 ≤ x.val) && decide (x.val + 1 < m)) = false ↔ x.val = 0 ∨ x.val = m - 1
  cases h1 : decide (1 ≤ x.val) <;> cases h2 : decide (x.val + 1 < m)
  · simp only [decide_eq_false_iff_not] at h1 h2
    have hor : x.val = 0 ∨ x.val = m - 1 := by omega
    exact ⟨fun _ => hor, fun _ => rfl⟩
  · simp only [decide_eq_false_iff_not] at h1
    simp only [decide_eq_true_eq] at h2
    have hor : x.val = 0 ∨ x.val = m - 1 := by omega
    exact ⟨fun _ => hor, fun _ => rfl⟩
  · simp only [decide_eq_true_eq] at h1
    simp only [decide_eq_false_iff_not] at h2
    have hor : x.val = 0 ∨ x.val = m - 1 := by omega
    exact ⟨fun _ => hor, fun _ => rfl⟩
  · simp only [decide_eq_true_eq] at h1 h2
    have hno : ¬ (x.val = 0 ∨ x.val = m - 1) := by omega
    exact ⟨fun h => Bool.noConfusion h, fun hor => False.elim (hno hor)⟩

theorem ne_embedWork_of_inWorkMask_false {n : Nat} {x : BasisIdx n}
    (hx : inWorkMask x = false) (t : WorkIdx n) : x ≠ embedWork t := by
  intro heq
  have ht : inWorkMask x = true := (inWorkMask_eq_true_iff x).mpr ⟨t, heq.symm⟩
  rw [ht] at hx
  cases hx

def xorIdx {n : Nat} (x y : BasisIdx n) : BasisIdx n :=
  ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow x.isLt y.isLt⟩

theorem xorIdx_assoc {n : Nat} (x y z : BasisIdx n) :
    xorIdx (xorIdx x y) z = xorIdx x (xorIdx y z) :=
  Fin.ext (Nat.xor_assoc x.val y.val z.val)

def genIdx {n : Nat} (k : Fin n) : BasisIdx n :=
  ⟨1 <<< k.val, by rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by decide) k.isLt⟩

structure SignCochain (n : Nat) where
  val : BasisIdx n → BasisIdx n → Int
  pm_one : ∀ x y, val x y = 1 ∨ val x y = -1

def coboundary3 {n : Nat} (F : SignCochain n) (x y z : BasisIdx n) : Int :=
  F.val x y * F.val (xorIdx x y) z * F.val y z * F.val x (xorIdx y z)

theorem pm_mul {a b : Int} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem pm_sq_one {a : Int} (ha : a = 1 ∨ a = -1) : a * a = 1 := by
  rcases ha with rfl | rfl <;> rfl

theorem coboundary3_pm_one {n : Nat} (F : SignCochain n) (x y z : BasisIdx n) :
    coboundary3 F x y z = 1 ∨ coboundary3 F x y z = -1 :=
  pm_mul (pm_mul (pm_mul (F.pm_one x y) (F.pm_one (xorIdx x y) z)) (F.pm_one y z))
    (F.pm_one x (xorIdx y z))

def sumFin (m : Nat) (f : Fin m → Int) : Int :=
  (List.finRange m).foldl (fun acc t => acc + f t) 0

private theorem foldl_add_zero {α : Type _} (l : List α) (f : α → Int) (acc : Int)
    (h : ∀ t ∈ l, f t = 0) : l.foldl (fun s t => s + f t) acc = acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, h x List.mem_cons_self, Int.add_zero]
    exact ih acc (fun t ht => h t (List.mem_cons_of_mem x ht))

private theorem foldl_add_single {α : Type _} (l : List α) (f : α → Int)
    (t₀ : α) (acc : Int) (hnodup : l.Nodup) (hmem : t₀ ∈ l)
    (hzero : ∀ t, t ≠ t₀ → f t = 0) :
    l.foldl (fun s t => s + f t) acc = acc + f t₀ := by
  induction l generalizing acc with
  | nil => cases hmem
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnodup with ⟨hx_not, hxs⟩
    rcases List.mem_cons.mp hmem with rfl | ht₀_xs
    · simp only [List.foldl_cons]
      exact foldl_add_zero xs f (acc + f t₀) (fun t ht => hzero t (fun heq => hx_not (heq ▸ ht)))
    · simp only [List.foldl_cons, hzero x (fun heq => hx_not (heq ▸ ht₀_xs)), Int.add_zero]
      exact ih acc hxs ht₀_xs

theorem sumFin_single (m : Nat) (f : Fin m → Int) (t₀ : Fin m)
    (hzero : ∀ t : Fin m, t ≠ t₀ → f t = 0) : sumFin m f = f t₀ := by
  unfold sumFin
  rw [foldl_add_single (List.finRange m) f t₀ 0
    (List.nodup_finRange m) (List.mem_finRange t₀) hzero, Int.zero_add]

theorem sumFin_zero (m : Nat) (f : Fin m → Int) (hzero : ∀ t : Fin m, f t = 0) :
    sumFin m f = 0 :=
  foldl_add_zero (List.finRange m) f 0 (fun t _ => hzero t)

-- === PART 3: matMul, matComm, compressedL, compressedR и matMul_LR_entry ===
def matMul {n : Nat} (A B : WorkMat n) : WorkMat n :=
  fun i j => sumFin (2 ^ n - 2) (fun t => A i t * B t j)

def matComm {n : Nat} (A B : WorkMat n) : WorkMat n :=
  fun i j => matMul A B i j - matMul B A i j

def compressedL {n : Nat} (F : SignCochain n) (k : Fin n) : WorkMat n :=
  fun i j =>
    if xorIdx (genIdx k) (embedWork j) = embedWork i then
      F.val (genIdx k) (embedWork j)
    else 0

def compressedR {n : Nat} (F : SignCochain n) (k : Fin n) : WorkMat n :=
  fun i j =>
    if xorIdx (embedWork j) (genIdx k) = embedWork i then
      F.val (embedWork j) (genIdx k)
    else 0

theorem matMul_LR_entry {n : Nat} (F : SignCochain n) (a b : Fin n) (i j : WorkIdx n) :
    matMul (compressedL F a) (compressedR F b) i j =
      if inWorkMask (xorIdx (embedWork j) (genIdx b)) &&
         (xorIdx (genIdx a) (xorIdx (embedWork j) (genIdx b)) == embedWork i) then
        F.val (embedWork j) (genIdx b) * F.val (genIdx a) (xorIdx (embedWork j) (genIdx b))
      else 0 := by
  unfold matMul
  cases hR : inWorkMask (xorIdx (embedWork j) (genIdx b)) with
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine sumFin_zero _ _ fun t => ?_
    dsimp only [compressedR]
    rw [ite_eq_right (ne_embedWork_of_inWorkMask_false hR t), Int.mul_zero]
  | true =>
    rcases (inWorkMask_eq_true_iff _).mp hR with ⟨tR, htR⟩
    rw [sumFin_single _ _ tR]
    · dsimp only [compressedL, compressedR]
      rw [ite_eq_left htR.symm, htR]
      simp only [Bool.true_and, beq_iff_eq]
      by_cases hi : xorIdx (genIdx a) (xorIdx (embedWork j) (genIdx b)) = embedWork i
      · rw [ite_eq_left hi, ite_eq_left hi]
        exact Int.mul_comm _ _
      · rw [ite_eq_right hi, ite_eq_right hi, Int.zero_mul]
    · intro t hne
      have hneq : xorIdx (embedWork j) (genIdx b) ≠ embedWork t :=
        fun heq => hne (embedWork_inj (htR.trans heq)).symm
      dsimp only [compressedR]
      rw [ite_eq_right hneq, Int.mul_zero]
-- === КОНЕЦ PART 3 ===

-- === PART 4: matMul_RL_entry и matComm_LR_entry ===
theorem matMul_RL_entry {n : Nat} (F : SignCochain n) (a b : Fin n) (i j : WorkIdx n) :
    matMul (compressedR F b) (compressedL F a) i j =
      if inWorkMask (xorIdx (genIdx a) (embedWork j)) &&
         (xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) == embedWork i) then
        F.val (genIdx a) (embedWork j) * F.val (xorIdx (genIdx a) (embedWork j)) (genIdx b)
      else 0 := by
  unfold matMul
  cases hL : inWorkMask (xorIdx (genIdx a) (embedWork j)) with
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine sumFin_zero _ _ fun t => ?_
    dsimp only [compressedL]
    rw [ite_eq_right (ne_embedWork_of_inWorkMask_false hL t), Int.mul_zero]
  | true =>
    rcases (inWorkMask_eq_true_iff _).mp hL with ⟨tL, htL⟩
    rw [sumFin_single _ _ tL]
    · dsimp only [compressedR, compressedL]
      rw [ite_eq_left htL.symm, htL]
      simp only [Bool.true_and, beq_iff_eq]
      by_cases hi : xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i
      · rw [ite_eq_left hi, ite_eq_left hi]
        exact Int.mul_comm _ _
      · rw [ite_eq_right hi, ite_eq_right hi, Int.zero_mul]
    · intro t hne
      have hneq : xorIdx (genIdx a) (embedWork j) ≠ embedWork t :=
        fun heq => hne (embedWork_inj (htL.trans heq)).symm
      dsimp only [compressedL]
      rw [ite_eq_right hneq, Int.mul_zero]

theorem matComm_LR_entry {n : Nat} (F : SignCochain n) (a b : Fin n) (i j : WorkIdx n) :
    matComm (compressedL F a) (compressedR F b) i j =
      if xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i then
        (if inWorkMask (xorIdx (embedWork j) (genIdx b)) then (1 : Int) else 0) *
          (F.val (embedWork j) (genIdx b) *
            F.val (genIdx a) (xorIdx (embedWork j) (genIdx b))) -
        (if inWorkMask (xorIdx (genIdx a) (embedWork j)) then (1 : Int) else 0) *
          (F.val (genIdx a) (embedWork j) *
            F.val (xorIdx (genIdx a) (embedWork j)) (genIdx b))
      else 0 := by
  unfold matComm
  rw [matMul_LR_entry F a b i j, matMul_RL_entry F a b i j,
      ← xorIdx_assoc (genIdx a) (embedWork j) (genIdx b)]
  by_cases hi : xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i
  · rw [ite_eq_left hi]
    simp only [beq_iff_eq.mpr hi, Bool.and_true]
    cases inWorkMask (xorIdx (embedWork j) (genIdx b)) <;>
    cases inWorkMask (xorIdx (genIdx a) (embedWork j))
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_mul, Int.sub_self]
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_mul, Int.one_mul, Int.zero_sub]
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.one_mul, Int.zero_mul, Int.sub_zero]
    · simp only [↓reduceIte, Int.one_mul]
  · rw [ite_eq_right hi]
    simp only [beq_false_of_ne hi, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Int.sub_self]
-- === КОНЕЦ PART 4 ===

-- === PART 5: matComm_LR_interior_entry ===
private theorem pm_cancel_left {u p : Int} (hu : u = 1 ∨ u = -1) :
    u * (p * u) = p := by
  calc
    u * (p * u) = p * (u * u) := by ac_rfl
    _ = p * 1 := by rw [pm_sq_one hu]
    _ = p := Int.mul_one p

theorem matComm_LR_interior_entry {n : Nat} (F : SignCochain n) (a b : Fin n) (i j : WorkIdx n)
    (hL : inWorkMask (xorIdx (genIdx a) (embedWork j)) = true)
    (hR : inWorkMask (xorIdx (embedWork j) (genIdx b)) = true) :
    matComm (compressedL F a) (compressedR F b) i j =
      if xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i then
        (F.val (embedWork j) (genIdx b) *
          F.val (genIdx a) (xorIdx (embedWork j) (genIdx b))) *
          (1 - coboundary3 F (genIdx a) (embedWork j) (genIdx b))
      else 0 := by
  rw [matComm_LR_entry F a b i j, hL, hR]
  by_cases hi : xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i
  · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left rfl, Int.one_mul, Int.one_mul]
    let u := F.val (embedWork j) (genIdx b) *
      F.val (genIdx a) (xorIdx (embedWork j) (genIdx b))
    let p := F.val (genIdx a) (embedWork j) *
      F.val (xorIdx (genIdx a) (embedWork j)) (genIdx b)
    have hcob : coboundary3 F (genIdx a) (embedWork j) (genIdx b) = p * u := by
      unfold coboundary3
      exact Int.mul_assoc _ _ _
    have hu : u = 1 ∨ u = -1 := pm_mul (F.pm_one _ _) (F.pm_one _ _)
    change u - p = u * (1 - coboundary3 F (genIdx a) (embedWork j) (genIdx b))
    rw [hcob, Int.mul_sub, Int.mul_one, pm_cancel_left hu]
  · rw [ite_eq_right hi, ite_eq_right hi]
-- === КОНЕЦ PART 5 ===

-- === PART 6: критерии границы (±1) и внутреннего дефекта (±2) ===
theorem matComm_LR_odd_iff_single_boundary {n : Nat} (F : SignCochain n)
    (a b : Fin n) (i j : WorkIdx n) :
    (matComm (compressedL F a) (compressedR F b) i j).natAbs % 2 = 1 ↔
      xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i ∧
      inWorkMask (xorIdx (genIdx a) (embedWork j)) ≠
        inWorkMask (xorIdx (embedWork j) (genIdx b)) := by
  by_cases hi : xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i
  · cases hL : inWorkMask (xorIdx (genIdx a) (embedWork j)) <;>
    cases hR : inWorkMask (xorIdx (embedWork j) (genIdx b))
    · rw [matComm_LR_entry F a b i j, ite_eq_left hi, hL, hR]; simp
    · rw [matComm_LR_entry F a b i j, ite_eq_left hi, hL, hR]
      simp only [Bool.false_eq_true, ↓reduceIte, Int.one_mul, Int.zero_mul, Int.sub_zero,
        hi, true_and, ne_eq, not_false_eq_true, iff_true]
      rcases pm_mul (F.pm_one (embedWork j) (genIdx b))
        (F.pm_one (genIdx a) (xorIdx (embedWork j) (genIdx b))) with h | h <;> rw [h] <;> decide
    · rw [matComm_LR_entry F a b i j, ite_eq_left hi, hL, hR]
      simp only [Bool.false_eq_true, ↓reduceIte, Int.one_mul, Int.zero_mul, Int.zero_sub,
        hi, true_and, ne_eq, Bool.true_eq_false, not_false_eq_true, iff_true]
      rcases pm_mul (F.pm_one (genIdx a) (embedWork j))
        (F.pm_one (xorIdx (genIdx a) (embedWork j)) (genIdx b)) with h | h <;> rw [h] <;> decide
    · rw [matComm_LR_interior_entry F a b i j hL hR, ite_eq_left hi]
      simp only [hi, true_and, ne_eq, not_true_eq_false, iff_false]
      rcases coboundary3_pm_one F (genIdx a) (embedWork j) (genIdx b) with hd | hd
      · rw [hd, Int.sub_self, Int.mul_zero]; decide
      · rw [hd]
        rcases pm_mul (F.pm_one (embedWork j) (genIdx b))
          (F.pm_one (genIdx a) (xorIdx (embedWork j) (genIdx b))) with h | h <;>
          rw [h] <;> decide
  · rw [matComm_LR_entry F a b i j, ite_eq_right hi]; simp [hi]

theorem matComm_LR_pm_two_iff_interior_defect {n : Nat} (F : SignCochain n)
    (a b : Fin n) (i j : WorkIdx n) :
    (matComm (compressedL F a) (compressedR F b) i j = 2 ∨
      matComm (compressedL F a) (compressedR F b) i j = -2) ↔
      xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i ∧
      inWorkMask (xorIdx (genIdx a) (embedWork j)) = true ∧
      inWorkMask (xorIdx (embedWork j) (genIdx b)) = true ∧
      coboundary3 F (genIdx a) (embedWork j) (genIdx b) = -1 := by
  by_cases hi : xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i
  · cases hL : inWorkMask (xorIdx (genIdx a) (embedWork j)) <;>
    cases hR : inWorkMask (xorIdx (embedWork j) (genIdx b))
    · rw [matComm_LR_entry F a b i j, ite_eq_left hi, hL, hR]; simp
    · rw [matComm_LR_entry F a b i j, ite_eq_left hi, hL, hR]
      simp only [Bool.false_eq_true, ↓reduceIte, Int.one_mul, Int.zero_mul, Int.sub_zero,
        hi, false_and]
      rcases pm_mul (F.pm_one (embedWork j) (genIdx b))
        (F.pm_one (genIdx a) (xorIdx (embedWork j) (genIdx b))) with h | h <;>
        rw [h] <;> decide
    · rw [matComm_LR_entry F a b i j, ite_eq_left hi, hL, hR]
      simp only [Bool.false_eq_true, ↓reduceIte, Int.one_mul, Int.zero_mul, Int.zero_sub,
        hi, false_and]
      rcases pm_mul (F.pm_one (genIdx a) (embedWork j))
        (F.pm_one (xorIdx (genIdx a) (embedWork j)) (genIdx b)) with h | h <;>
        rw [h] <;> decide
    · rw [matComm_LR_interior_entry F a b i j hL hR, ite_eq_left hi]
      simp only [hi, true_and]
      rcases coboundary3_pm_one F (genIdx a) (embedWork j) (genIdx b) with hd | hd
      · rw [hd, Int.sub_self, Int.mul_zero]; simp
      · rw [hd]
        rcases pm_mul (F.pm_one (embedWork j) (genIdx b))
          (F.pm_one (genIdx a) (xorIdx (embedWork j) (genIdx b))) with h | h <;>
          rw [h] <;> decide
  · rw [matComm_LR_entry F a b i j, ite_eq_right hi]; simp [hi]
-- === КОНЕЦ PART 6 ===

-- === PART 7: CubicSupport и носитель дефекта D_{a,b,c} ===
namespace CubicSupport

def bitOf (x k : Nat) : Bool :=
  ((x >>> k) &&& 1) == 1

def eMask (p : Nat) : Nat :=
  1 <<< p

def cubicBit (a b c x y : Nat) : Bool :=
  decide (b < c) && bitOf x a && bitOf y b && bitOf y c

def coboundaryBit (a b c x y z : Nat) : Bool :=
  xor (xor (cubicBit a b c x y) (cubicBit a b c (x ^^^ y) z))
      (xor (cubicBit a b c y z) (cubicBit a b c x (y ^^^ z)))

def defectSupport (a b c p q v : Nat) : Bool :=
  decide (b < c) && (p == a) &&
    (((q == b) && bitOf v c) || ((q == c) && bitOf v b))

theorem bitOf_eq_testBit (x k : Nat) : bitOf x k = x.testBit k := by
  unfold bitOf Nat.testBit
  have hle : ((x >>> k) &&& 1) ≤ 1 := Nat.and_le_right
  have hcomm : (1 &&& (x >>> k)) = ((x >>> k) &&& 1) := Nat.and_comm 1 (x >>> k)
  by_cases h1 : ((x >>> k) &&& 1) = 1
  · simp [h1, hcomm]
  · have h0 : ((x >>> k) &&& 1) = 0 := by omega
    simp [h0, hcomm]

theorem bitOf_xor (x y k : Nat) :
    bitOf (x ^^^ y) k = xor (bitOf x k) (bitOf y k) := by
  rw [bitOf_eq_testBit, bitOf_eq_testBit, bitOf_eq_testBit, Nat.testBit_xor]

theorem bitOf_eMask (p k : Nat) :
    bitOf (eMask p) k = (p == k) := by
  rw [bitOf_eq_testBit]
  dsimp only [eMask]
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
  by_cases hpk : p = k <;> simp [hpk]

private theorem cubicBit_eMask_right_false (a b c x q : Nat) :
    cubicBit a b c x (eMask q) = false := by
  unfold cubicBit
  rw [bitOf_eMask, bitOf_eMask]
  by_cases hbc : b < c
  · by_cases hqb : q = b
    · have hqc : q ≠ c := by omega
      simp only [hbc, decide_true, beq_iff_eq.mpr hqb, beq_false_of_ne hqc,
        Bool.true_and, Bool.and_true, Bool.and_false]
    · simp only [hbc, decide_true, beq_false_of_ne hqb,
        Bool.true_and, Bool.and_false, Bool.false_and]
  · simp only [hbc, decide_false, Bool.false_and]

theorem coboundaryBit_gen_eq_defectSupport (a b c p q v : Nat) :
    coboundaryBit a b c (eMask p) v (eMask q) = defectSupport a b c p q v := by
  unfold coboundaryBit
  rw [cubicBit_eMask_right_false, cubicBit_eMask_right_false]
  simp only [Bool.xor_false, Bool.false_xor]
  unfold cubicBit defectSupport
  simp only [bitOf_xor, bitOf_eMask]
  by_cases hbc : b < c
  · by_cases hqb : q = b
    · have hqc : q ≠ c := by omega
      simp only [hbc, decide_true, beq_iff_eq.mpr hqb, beq_false_of_ne hqc,
        Bool.true_and, Bool.false_and, Bool.or_false]
      cases (p == a) <;> cases bitOf v b <;> cases bitOf v c <;> rfl
    · by_cases hqc : q = c
      · simp only [hbc, decide_true, beq_false_of_ne hqb, beq_iff_eq.mpr hqc,
          Bool.true_and, Bool.false_and, Bool.false_or]
        cases (p == a) <;> cases bitOf v b <;> cases bitOf v c <;> rfl
      · simp only [hbc, decide_true, beq_false_of_ne hqb, beq_false_of_ne hqc,
          Bool.true_and, Bool.false_and, Bool.or_self, Bool.and_false]
        cases (p == a) <;> cases bitOf v b <;> cases bitOf v c <;> rfl
  · simp only [hbc, decide_false, Bool.false_and, Bool.xor_self]

end CubicSupport
-- === КОНЕЦ PART 7 ===

-- === PART 8: мост от cubicCochain к ±2 в [L_p, R_q] ===
def cubicCochain {n : Nat} (a b c : Fin n) : SignCochain n where
  val x y := if CubicSupport.cubicBit a.val b.val c.val x.val y.val then -1 else 1
  pm_one x y := by
    cases CubicSupport.cubicBit a.val b.val c.val x.val y.val
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem negOneBool_mul (u v : Bool) :
    (if u then (-1 : Int) else 1) * (if v then (-1 : Int) else 1) =
      if xor u v then -1 else 1 := by
  cases u <;> cases v <;> rfl

theorem coboundary3_cubicCochain_eq_neg_one_iff {n : Nat}
    (a b c : Fin n) (x y z : BasisIdx n) :
    coboundary3 (cubicCochain a b c) x y z = -1 ↔
      CubicSupport.coboundaryBit a.val b.val c.val x.val y.val z.val = true := by
  unfold coboundary3 cubicCochain CubicSupport.coboundaryBit xorIdx
  dsimp only
  rw [negOneBool_mul, negOneBool_mul, negOneBool_mul]
  cases CubicSupport.cubicBit a.val b.val c.val x.val y.val <;>
  cases CubicSupport.cubicBit a.val b.val c.val (x.val ^^^ y.val) z.val <;>
  cases CubicSupport.cubicBit a.val b.val c.val y.val z.val <;>
  cases CubicSupport.cubicBit a.val b.val c.val x.val (y.val ^^^ z.val) <;>
  decide

theorem cubic_comm_pm_two_iff_defectSupport {n : Nat}
    (a b c p q : Fin n) (i j : WorkIdx n) :
    (matComm (compressedL (cubicCochain a b c) p)
             (compressedR (cubicCochain a b c) q) i j = 2 ∨
     matComm (compressedL (cubicCochain a b c) p)
             (compressedR (cubicCochain a b c) q) i j = -2) ↔
      xorIdx (xorIdx (genIdx p) (embedWork j)) (genIdx q) = embedWork i ∧
      inWorkMask (xorIdx (genIdx p) (embedWork j)) = true ∧
      inWorkMask (xorIdx (embedWork j) (genIdx q)) = true ∧
      CubicSupport.defectSupport a.val b.val c.val p.val q.val (embedWork j).val = true := by
  rw [matComm_LR_pm_two_iff_interior_defect, coboundary3_cubicCochain_eq_neg_one_iff]
  have hgenP : (genIdx p).val = CubicSupport.eMask p.val := rfl
  have hgenQ : (genIdx q).val = CubicSupport.eMask q.val := rfl
  rw [hgenP, hgenQ, CubicSupport.coboundaryBit_gen_eq_defectSupport]
-- === КОНЕЦ PART 8 ===

-- === PART 9: зануление ±2 вне носителя и закон кратности 4 ===
theorem cubic_comm_no_pm_two_of_support_false {n : Nat}
    (a b c p q : Fin n) (i j : WorkIdx n)
    (hsupp : p.val ≠ a.val ∨ (q.val ≠ b.val ∧ q.val ≠ c.val)) :
    ¬ (matComm (compressedL (cubicCochain a b c) p)
               (compressedR (cubicCochain a b c) q) i j = 2 ∨
       matComm (compressedL (cubicCochain a b c) p)
               (compressedR (cubicCochain a b c) q) i j = -2) := by
  intro htwo
  rcases (cubic_comm_pm_two_iff_defectSupport a b c p q i j).mp htwo with ⟨_, _, _, hd⟩
  unfold CubicSupport.defectSupport at hd
  rcases hsupp with hpa | ⟨hqb, hqc⟩
  · have hpf : (p.val == a.val) = false := beq_false_of_ne hpa
    simp [hpf] at hd
  · have hqbf : (q.val == b.val) = false := beq_false_of_ne hqb
    have hqcf : (q.val == c.val) = false := beq_false_of_ne hqc
    simp [hqbf, hqcf] at hd

private theorem sumFin_four_mul (m : Nat) (f : Fin m → Int) :
    sumFin m (fun t => (4 : Int) * f t) = 4 * sumFin m f := by
  have hfold : ∀ (l : List (Fin m)) (acc : Int),
      l.foldl (fun s t => s + (4 : Int) * f t) (4 * acc) =
        4 * l.foldl (fun s t => s + f t) acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, ← Int.mul_add]
      exact ih (acc + f x)
  unfold sumFin
  have h0 := hfold (List.finRange m) 0
  rw [Int.mul_zero] at h0
  exact h0

theorem matComm_two_two_eq_four {n : Nat} (A B : WorkMat n) (i j : WorkIdx n) :
    matComm (fun r c => 2 * A r c) (fun r c => 2 * B r c) i j =
      4 * matComm A B i j := by
  unfold matComm matMul
  have hterm : ∀ (X Y : WorkMat n) (t : WorkIdx n),
      (2 * X i t) * (2 * Y t j) = 4 * (X i t * Y t j) := by
    intro X Y t
    calc (2 * X i t) * (2 * Y t j)
        = (2 * 2) * (X i t * Y t j) := by ac_rfl
      _ = 4 * (X i t * Y t j) := rfl
  simp only [hterm, sumFin_four_mul, ← Int.mul_sub]
-- === КОНЕЦ PART 9 ===

end CliffordGeneralParity
