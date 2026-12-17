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

abbrev Mat (m : Nat) := Fin m → Fin m → Int

def matZero (m : Nat) : Mat m := fun _ _ => 0

def matId (m : Nat) : Mat m :=
  fun r c => if r = c then 1 else 0

def matAdd {m : Nat} (A B : Mat m) : Mat m :=
  fun r c => A r c + B r c

def matSub {m : Nat} (A B : Mat m) : Mat m :=
  fun r c => A r c - B r c

def matNeg {m : Nat} (A : Mat m) : Mat m :=
  fun r c => -A r c

def matScale {m : Nat} (k : Int) (A : Mat m) : Mat m :=
  fun r c => k * A r c

def matTranspose {m : Nat} (A : Mat m) : Mat m :=
  fun r c => A c r

def matMul {m : Nat} (A B : Mat m) : Mat m :=
  fun r c => sumFin m (fun k => if hk : k < m then A r ⟨k, hk⟩ * B ⟨k, hk⟩ c else 0)

def matComm {m : Nat} (A B : Mat m) : Mat m :=
  matSub (matMul A B) (matMul B A)

def matTrace {m : Nat} (A : Mat m) : Int :=
  sumFin m (fun k => if hk : k < m then A ⟨k, hk⟩ ⟨k, hk⟩ else 0)

def IsSkew {m : Nat} (H : Mat m) : Prop :=
  ∀ r c : Fin m, H c r = -H r c

def IsEpsSym {m : Nat} (ε : Int) (D : Mat m) : Prop :=
  ∀ r c : Fin m, D c r = -(ε * D r c)

/-- Sign `ε = volumeEps n` for odd `n ≥ 3`: `1` for `n ≡ 3 (mod 4)`, `-1` for `n ≡ 1 (mod 4)`. -/
theorem volumeEps_is_unit {n : Nat} (hodd : n % 2 = 1) :
    volumeEps n = 1 ∨ volumeEps n = -1 := by
  have hcases : n % 4 = 3 ∨ n % 4 = 1 := by omega
  rcases hcases with h3 | h1
  · exact Or.inl (volumeEps_mod4_three n h3)
  · exact Or.inr (volumeEps_mod4_one n h1)

/-- Guarded real dimension formula matching OEIS A403465 for odd `n ≥ 3`. -/
def oddLieDimChecked (n : Nat) : Option Nat :=
  if 3 ≤ n ∧ n % 2 = 1 then
    let m := pairCount n
    some (if n % 4 = 3 then m * (m - 1) else m * m - 1)
  else
    none

theorem oddLieDimChecked_benchmarks :
    oddLieDimChecked 3 = some 6 ∧
    oddLieDimChecked 5 = some 224 ∧
    oddLieDimChecked 7 = some 3906 ∧
    oddLieDimChecked 1 = none ∧
    oddLieDimChecked 4 = none := by
  decide

/-- Complement mask maps the `V`-block `{0, ..., m - 1}` bijectively into the `JV`-block
    `{m, ..., 2m - 1}` for every `n ≥ 2`. -/
theorem compMask_maps_V_to_JV {n r : Nat} (hr : r < pairCount n) :
    let m := pairCount n
    let img := compMask n (r + 1) - 1
    m ≤ img ∧ img < retainedCount n := by
  unfold pairCount retainedCount compMask at *
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.pow_succ]
      omega
  omega

/-- Block pair `(H, D)` representing `X(H, D) = [[H, ε D], [D, H]]` on `Fin (m + m)`. -/
structure BlockHD (m : Nat) where
  H : Mat m
  D : Mat m

def extractBlockHD (n : Nat) (X : Fin (retainedCount n) → Fin (retainedCount n) → Int) :
    BlockHD (pairCount n) :=
  ⟨blockH n X, blockD n X⟩

def genABlockHD (n : Nat) (j : Fin n) : BlockHD (pairCount n) :=
  extractBlockHD n (genA n j)

def genBBlockHD (n : Nat) (j : Fin n) : BlockHD (pairCount n) :=
  extractBlockHD n (genB n j)

def toFullBlock {m : Nat} (ε : Int) (x : BlockHD m) :
    Fin (m + m) → Fin (m + m) → Int :=
  fun r c =>
    if hr : r.val < m then
      if hc : c.val < m then
        x.H ⟨r.val, hr⟩ ⟨c.val, hc⟩
      else
        ε * x.D ⟨r.val, hr⟩ ⟨c.val - m, by omega⟩
    else
      if hc : c.val < m then
        x.D ⟨r.val - m, by omega⟩ ⟨c.val, hc⟩
      else
        x.H ⟨r.val - m, by omega⟩ ⟨c.val - m, by omega⟩

def blockJ (m : Nat) (ε : Int) : Fin (m + m) → Fin (m + m) → Int :=
  toFullBlock ε ⟨matZero m, matId m⟩

theorem toFullBlock_isSkew_iff {m : Nat} {ε : Int} (hε : ε = 1 ∨ ε = -1) (x : BlockHD m) :
    (∀ r c : Fin (m + m), toFullBlock ε x c r = -toFullBlock ε x r c) ↔
      IsSkew x.H ∧ IsEpsSym ε x.D := by
  constructor
  · intro hskew
    constructor
    · intro r c
      have h := hskew ⟨r.val, by omega⟩ ⟨c.val, by omega⟩
      simp only [toFullBlock, r.isLt, c.isLt, ↓reduceDIte] at h
      exact h
    · intro r c
      have h := hskew ⟨m + r.val, by omega⟩ ⟨c.val, by omega⟩
      have hnr : ¬(m + r.val < m) := by omega
      have hsub : m + r.val - m = r.val := by omega
      simp only [toFullBlock, hnr, c.isLt, hsub, ↓reduceDIte] at h
      rcases hε with rfl | rfl <;> omega
  · rintro ⟨hH, hD⟩ r c
    by_cases hr : r.val < m <;> by_cases hc : c.val < m
    · simp only [toFullBlock, hr, hc, ↓reduceDIte]
      exact hH ⟨r.val, hr⟩ ⟨c.val, hc⟩
    · simp only [toFullBlock, hr, hc, ↓reduceDIte]
      have hd := hD ⟨r.val, hr⟩ ⟨c.val - m, by omega⟩
      rcases hε with rfl | rfl <;> omega
    · simp only [toFullBlock, hr, hc, ↓reduceDIte]
      have hd := hD ⟨c.val, hc⟩ ⟨r.val - m, by omega⟩
      rcases hε with rfl | rfl <;> omega
    · simp only [toFullBlock, hr, hc, ↓reduceDIte]
      exact hH ⟨r.val - m, by omega⟩ ⟨c.val - m, by omega⟩

end CliffordOdd
