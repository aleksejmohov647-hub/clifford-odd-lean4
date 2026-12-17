namespace CliffordOdd

/-- Number of complement pairs `m = 2^(n - 1) - 1` for odd `n ≥ 3`. -/
def pairCount (n : Nat) : Nat :=
  2 ^ (n - 1) - 1

/-- Number of retained words `2^n - 2 = 2 * pairCount n`. -/
def retainedCount (n : Nat) : Nat :=
  2 ^ n - 2

/-- Sign `ε = -(-1)^(n * (n - 1) / 2)` from Eq. (7):
    `1` when `n ≡ 3 (mod 4)` and `-1` when `n ≡ 1 (mod 4)`. -/
def volumeEps (n : Nat) : Int :=
  if (n * (n - 1) / 2) % 2 = 0 then -1 else 1

theorem volumeEps_mod4_three (n : Nat) (h : n % 4 = 3) :
    volumeEps n = 1 := by
  unfold volumeEps
  let q := n / 4
  have hsub : n - 1 = 2 * (2 * q + 1) := by omega
  have hdiv : n * (n - 1) / 2 = n * (2 * q + 1) := by
    rw [hsub, ← Nat.mul_assoc, Nat.mul_comm n 2, Nat.mul_assoc,
        Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have hmod : (n * (2 * q + 1)) % 2 = 1 := by
    rw [Nat.mul_mod]
    have h1 : n % 2 = 1 := by omega
    have h2 : (2 * q + 1) % 2 = 1 := by omega
    rw [h1, h2]
    
  rw [hdiv, hmod]
  simp

theorem volumeEps_mod4_one (n : Nat) (h : n % 4 = 1) :
    volumeEps n = -1 := by
  unfold volumeEps
  let q := n / 4
  have hsub : n - 1 = 2 * (2 * q) := by omega
  have hdiv : n * (n - 1) / 2 = n * (2 * q) := by
    rw [hsub, ← Nat.mul_assoc, Nat.mul_comm n 2, Nat.mul_assoc,
        Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have hmod : (n * (2 * q)) % 2 = 0 := by
    rw [Nat.mul_mod]
    have h2 : (2 * q) % 2 = 0 := by omega
    rw [h2, Nat.mul_zero, Nat.zero_mod]
  rw [hdiv, hmod]
  simp

/-- Popcount of the lowest `n` bits of a word mask `mask`. -/
def popcountN : (n : Nat) → (mask : Nat) → Nat
  | 0, _ => 0
  | n + 1, mask => (mask &&& 1) + popcountN n (mask >>> 1)

/-- Sign of left multiplication `e_j * e_mask` in the ordered word basis. -/
def leftMulSign (j mask : Nat) : Int :=
  let below := popcountN j mask
  if below % 2 = 0 then 1 else -1

/-- Sign of right multiplication `e_mask * e_j` in the ordered word basis. -/
def rightMulSign (n j mask : Nat) : Int :=
  let above := popcountN (n - (j + 1)) (mask >>> (j + 1))
  if above % 2 = 0 then 1 else -1

/-- Phase factor `(-1)^(|I| + 1)` from `U (i P M_j P) U^*`. -/
def gradePhase (n mask : Nat) : Int :=
  if (popcountN n mask + 1) % 2 = 0 then 1 else -1

/-- Complement mask `I^c = [n] \ I` on `1 .. 2^n - 2`. -/
def compMask (n mask : Nat) : Nat :=
  (2 ^ n - 1) - mask

/-- Sign of left multiplication `ω * e_mask` in the ordered word basis. -/
def volumeMulSign : (k : Nat) → (mask : Nat) → Int
  | 0, _ => 1
  | k + 1, mask =>
    let s : Int := if (popcountN k mask) % 2 = 0 then 1 else -1
    s * volumeMulSign k mask

/-- Real dimension formula for odd `n ≥ 3` (Eq. (3) and OEIS A403465). -/
def oddLieDim (n : Nat) : Nat :=
  let m := pairCount n
  if n % 4 = 3 then m * (m - 1) else m * m - 1

theorem odd_benchmark_dimensions :
    (pairCount 3 = 3 ∧ oddLieDim 3 = 6) ∧
    (pairCount 5 = 15 ∧ oddLieDim 5 = 224) ∧
    (pairCount 7 = 63 ∧ oddLieDim 7 = 3906) := by
  decide

def sumFin : (k : Nat) → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumFin k f + f k

def matMulN {d : Nat} (A B : Fin d → Fin d → Int) (i j : Fin d) : Int :=
  sumFin d (fun k => if hk : k < d then A i ⟨k, hk⟩ * B ⟨k, hk⟩ j else 0)

def matCommN {d : Nat} (A B : Fin d → Fin d → Int) (i j : Fin d) : Int :=
  matMulN A B i j - matMulN B A i j

def genA (n : Nat) (j : Fin n) (row col : Fin (retainedCount n)) : Int :=
  let mc := col.val + 1
  let mr := row.val + 1
  let bit := 1 <<< j.val
  if (bit ^^^ mc) = mr then gradePhase n mc * leftMulSign j.val mc else 0

def genB (n : Nat) (j : Fin n) (row col : Fin (retainedCount n)) : Int :=
  let mc := col.val + 1
  let mr := row.val + 1
  let bit := 1 <<< j.val
  if (mc ^^^ bit) = mr then gradePhase n mc * rightMulSign n j.val mc else 0

def volJ (n : Nat) (row col : Fin (retainedCount n)) : Int :=
  let mc := col.val + 1
  let mr := row.val + 1
  if compMask n mc = mr then
    let p : Int := if (popcountN n mc) % 2 = 0 then -1 else 1
    p * volumeMulSign n mc
  else 0

theorem volJ_sq_n3 :
    ∀ i j : Fin (retainedCount 3),
      matMulN (volJ 3) (volJ 3) i j =
        if i = j then volumeEps 3 else 0 := by
  decide

theorem genA_comm_volJ_n3 :
    ∀ (j : Fin 3) (i k : Fin (retainedCount 3)),
      matCommN (genA 3 j) (volJ 3) i k = 0 := by
  decide

theorem genB_comm_volJ_n3 :
    ∀ (j : Fin 3) (i k : Fin (retainedCount 3)),
      matCommN (genB 3 j) (volJ 3) i k = 0 := by
  decide

def blockH (n : Nat) (X : Fin (retainedCount n) → Fin (retainedCount n) → Int)
    (r c : Fin (pairCount n)) : Int :=
  if hr : r.val < retainedCount n then
    if hc : c.val < retainedCount n then
      X ⟨r.val, hr⟩ ⟨c.val, hc⟩
    else 0
  else 0

def blockD (n : Nat) (X : Fin (retainedCount n) → Fin (retainedCount n) → Int)
    (r c : Fin (pairCount n)) : Int :=
  let jr := compMask n (r.val + 1) - 1
  if hjr : jr < retainedCount n then
    if hr : r.val < retainedCount n then
      if hc : c.val < retainedCount n then
        let s := volJ n ⟨jr, hjr⟩ ⟨r.val, hr⟩
        volumeEps n * s * X ⟨jr, hjr⟩ ⟨c.val, hc⟩
      else 0
    else 0
  else 0


theorem genA_skew_n3 :
    ∀ (j : Fin 3) (r c : Fin (retainedCount 3)),
      genA 3 j c r = -genA 3 j r c := by
  decide

theorem genB_skew_n3 :
    ∀ (j : Fin 3) (r c : Fin (retainedCount 3)),
      genB 3 j c r = -genB 3 j r c := by
  decide

theorem genA_block_valid_n3 :
    ∀ (j : Fin 3) (r c : Fin (pairCount 3)),
      blockH 3 (genA 3 j) c r = -blockH 3 (genA 3 j) r c ∧
      blockD 3 (genA 3 j) c r = -volumeEps 3 * blockD 3 (genA 3 j) r c := by
  decide

theorem genB_block_valid_n3 :
    ∀ (j : Fin 3) (r c : Fin (pairCount 3)),
      blockH 3 (genB 3 j) c r = -blockH 3 (genB 3 j) r c ∧
      blockD 3 (genB 3 j) c r = -volumeEps 3 * blockD 3 (genB 3 j) r c := by
  decide

def splitPlus (n : Nat) (X : Fin (retainedCount n) → Fin (retainedCount n) → Int)
    (r c : Fin (pairCount n)) : Int :=
  blockH n X r c + blockD n X r c

def splitMinus (n : Nat) (X : Fin (retainedCount n) → Fin (retainedCount n) → Int)
    (r c : Fin (pairCount n)) : Int :=
  blockH n X r c - blockD n X r c

def skewBasis3 (a b r c : Fin (pairCount 3)) : Int :=
  (if r = a ∧ c = b then 1 else 0) -
  (if r = b ∧ c = a then 1 else 0)

def matAddN {d : Nat} (A B : Fin d → Fin d → Int) (r c : Fin d) : Int :=
  A r c + B r c

def matSubN {d : Nat} (A B : Fin d → Fin d → Int) (r c : Fin d) : Int :=
  A r c - B r c

def matZeroN {d : Nat} (_r _c : Fin d) : Int := 0

abbrev EqMat {d : Nat} (A B : Fin d → Fin d → Int) : Prop :=
  ∀ r c : Fin d, A r c = B r c

abbrev IsSignedBasis3 (M : Fin (pairCount 3) → Fin (pairCount 3) → Int)
    (a b : Fin (pairCount 3)) : Prop :=
  (∀ r c : Fin (pairCount 3), M r c = 2 * skewBasis3 a b r c) ∨
  (∀ r c : Fin (pairCount 3), M r c = -(2 * skewBasis3 a b r c))

theorem splitPlus_skew_n3 :
    ∀ (j : Fin 3) (r c : Fin (pairCount 3)),
      splitPlus 3 (genA 3 j) c r = -splitPlus 3 (genA 3 j) r c ∧
      splitPlus 3 (genB 3 j) c r = -splitPlus 3 (genB 3 j) r c := by
  decide

theorem splitMinus_skew_n3 :
    ∀ (j : Fin 3) (r c : Fin (pairCount 3)),
      splitMinus 3 (genA 3 j) c r = -splitMinus 3 (genA 3 j) r c ∧
      splitMinus 3 (genB 3 j) c r = -splitMinus 3 (genB 3 j) r c := by
  decide

/-- Surjectivity onto both independent `so(3)` summands at `n = 3` (dimension `6`). -/
theorem span_so3_sum_n3 :
    ∀ a b : Fin (pairCount 3), a.val < b.val →
      (∃ j : Fin 3,
        let X := matAddN (genA 3 j) (genB 3 j)
        let Y := matSubN (genA 3 j) (genB 3 j)
        (IsSignedBasis3 (splitPlus 3 X) a b ∧ EqMat (splitMinus 3 X) matZeroN) ∨
        (IsSignedBasis3 (splitPlus 3 Y) a b ∧ EqMat (splitMinus 3 Y) matZeroN)) ∧
      (∃ j : Fin 3,
        let X := matAddN (genA 3 j) (genB 3 j)
        let Y := matSubN (genA 3 j) (genB 3 j)
        (EqMat (splitPlus 3 X) matZeroN ∧ IsSignedBasis3 (splitMinus 3 X) a b) ∨
        (EqMat (splitPlus 3 Y) matZeroN ∧ IsSignedBasis3 (splitMinus 3 Y) a b)) := by
  decide

end CliffordOdd
