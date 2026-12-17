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
    rfl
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

end CliffordOdd
