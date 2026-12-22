-- === PART 1: совпадение foldl-суммы и рекурсивной суммы ===
namespace ParityLatticeBridge

def sumFold (m : Nat) (f : Fin m → Int) : Int :=
  (List.finRange m).foldl (fun acc t => acc + f t) 0

def sumRec : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumRec k f + f k

theorem sumRec_congr : ∀ (k : Nat) (g₁ g₂ : Nat → Int),
    (∀ i, i < k → g₁ i = g₂ i) → sumRec k g₁ = sumRec k g₂
  | 0, _, _, _ => rfl
  | k + 1, g₁, g₂, hg => by
    dsimp only [sumRec]
    rw [sumRec_congr k g₁ g₂ (fun i hi => hg i (by omega)), hg k (by omega)]

theorem sumFold_eq_sumRec : ∀ (m : Nat) (f : Fin m → Int),
    sumFold m f = sumRec m (fun k => if hk : k < m then f ⟨k, hk⟩ else 0)
  | 0, _ => rfl
  | m + 1, f => by
    unfold sumFold sumRec
    rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_map]
    have ih := sumFold_eq_sumRec m (fun t => f t.castSucc)
    unfold sumFold at ih
    rw [ih]
    dsimp only
    rw [dite_eq_left (Nat.lt_succ_self m)]
    congr 1
    exact sumRec_congr m _ _ fun i hi => by
      rw [dite_eq_left hi, dite_eq_left (Nat.lt_succ_of_lt hi)]
      rfl

-- === КОНЕЦ PART 1 ===
-- === PART 2: фильтрация по степеням двойки без деления на 2 ===
abbrev IntMat (N : Nat) := Fin N → Fin N → Int

def matScaleN {N : Nat} (s : Int) (A : IntMat N) : IntMat N :=
  fun r c => s * A r c

def matMulRec {N : Nat} (A B : IntMat N) : IntMat N :=
  fun r c => sumRec N (fun k => if hk : k < N then A r ⟨k, hk⟩ * B ⟨k, hk⟩ c else 0)

def matCommRec {N : Nat} (A B : IntMat N) : IntMat N :=
  fun r c => matMulRec A B r c - matMulRec B A r c

theorem sumRec_mul_left (s : Int) : ∀ (k : Nat) (f : Nat → Int),
    sumRec k (fun i => s * f i) = s * sumRec k f
  | 0, _ => by dsimp only [sumRec]; omega
  | k + 1, f => by
    dsimp only [sumRec]
    rw [sumRec_mul_left s k f, ← Int.mul_add]

theorem matMulRec_scale_both {N : Nat} (s t : Int) (A B : IntMat N) (r c : Fin N) :
    matMulRec (matScaleN s A) (matScaleN t B) r c = (s * t) * matMulRec A B r c := by
  unfold matMulRec matScaleN
  rw [← sumRec_mul_left (s * t) N]
  apply sumRec_congr
  intro k hk
  rw [dite_eq_left hk, dite_eq_left hk]
  calc (s * A r ⟨k, hk⟩) * (t * B ⟨k, hk⟩ c)
      = (s * t) * (A r ⟨k, hk⟩ * B ⟨k, hk⟩ c) := by ac_rfl

theorem matCommRec_scale_both {N : Nat} (s t : Int) (A B : IntMat N) :
    matCommRec (matScaleN s A) (matScaleN t B) = matScaleN (s * t) (matCommRec A B) := by
  funext r c
  dsimp only [matCommRec, matScaleN]
  rw [matMulRec_scale_both, matMulRec_scale_both, Int.mul_comm t s, ← Int.mul_sub]

private theorem two_pow_mul : ∀ (a b : Nat),
    ((2 : Int) ^ a) * ((2 : Int) ^ b) = (2 : Int) ^ (a + b)
  | _, 0 => by simp only [Int.pow_zero, Int.mul_one, Nat.add_zero]
  | a, b + 1 => by
    rw [Int.pow_succ, ← Int.mul_assoc, two_pow_mul a b, ← Int.pow_succ]
    rfl

theorem matCommRec_pow_two {N : Nat} (a b : Nat) (A B : IntMat N) :
    matCommRec (matScaleN ((2 : Int) ^ a) A) (matScaleN ((2 : Int) ^ b) B) =
      matScaleN ((2 : Int) ^ (a + b)) (matCommRec A B) := by
  rw [matCommRec_scale_both, two_pow_mul]
-- === КОНЕЦ PART 2 ===
-- === PART 3: случай 2 × 2 = 4 и перенос кратности 2^k вдоль цепочки ===
theorem matCommRec_two_two_eq_four {N : Nat} (A B : IntMat N) :
    matCommRec (matScaleN 2 A) (matScaleN 2 B) = matScaleN 4 (matCommRec A B) := by
  rw [matCommRec_scale_both]
  rfl

theorem matCommRec_pow_two_left {N : Nat} (a : Nat) (A B : IntMat N) :
    matCommRec (matScaleN ((2 : Int) ^ a) A) B =
      matScaleN ((2 : Int) ^ a) (matCommRec A B) := by
  have h := matCommRec_pow_two a 0 A B
  have hone : matScaleN ((2 : Int) ^ 0) B = B := by
    funext r c
    dsimp only [matScaleN]
    rw [Int.pow_zero, Int.one_mul]
  rw [hone, Nat.add_zero] at h
  exact h

theorem matCommRec_four_left {N : Nat} (A B : IntMat N) :
    matCommRec (matScaleN 4 A) B = matScaleN 4 (matCommRec A B) := by
  have h := matCommRec_scale_both 4 1 A B
  have hone : matScaleN 1 B = B := by
    funext r c
    dsimp only [matScaleN]
    exact Int.one_mul (B r c)
  rw [hone, Int.mul_one] at h
  exact h
-- === КОНЕЦ PART 3 ===
end ParityLatticeBridge
