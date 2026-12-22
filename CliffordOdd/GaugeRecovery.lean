import CliffordOdd.GeneralParity
-- === PART 1: группа калибровок и инвариантность coboundary3 ===
namespace CliffordGaugeRecovery

open CliffordGeneralParity

structure SignGauge (n : Nat) where
  val : BasisIdx n → Int
  pm_one : ∀ x, val x = 1 ∨ val x = -1

def idGauge (n : Nat) : SignGauge n where
  val _ := 1
  pm_one _ := Or.inl rfl

def mulGauge {n : Nat} (s t : SignGauge n) : SignGauge n where
  val x := s.val x * t.val x
  pm_one x := pm_mul (s.pm_one x) (t.pm_one x)

def applyGauge {n : Nat} (s : SignGauge n) (F : SignCochain n) : SignCochain n where
  val x y := F.val x y * s.val x * s.val y * s.val (xorIdx x y)
  pm_one x y :=
    pm_mul (pm_mul (pm_mul (F.pm_one x y) (s.pm_one x)) (s.pm_one y))
      (s.pm_one (xorIdx x y))

theorem applyGauge_id {n : Nat} (F : SignCochain n) (x y : BasisIdx n) :
    (applyGauge (idGauge n) F).val x y = F.val x y := by
  dsimp only [applyGauge, idGauge]
  simp only [Int.mul_one]

theorem applyGauge_mul {n : Nat} (s t : SignGauge n) (F : SignCochain n)
    (x y : BasisIdx n) :
    (applyGauge s (applyGauge t F)).val x y = (applyGauge (mulGauge s t) F).val x y := by
  dsimp only [applyGauge, mulGauge]
  ac_rfl

theorem coboundary3_applyGauge {n : Nat} (s : SignGauge n) (F : SignCochain n)
    (x y z : BasisIdx n) :
    coboundary3 (applyGauge s F) x y z = coboundary3 F x y z := by
  unfold coboundary3 applyGauge
  dsimp only
  rw [xorIdx_assoc x y z]
  have hrearr :
      (F.val x y * s.val x * s.val y * s.val (xorIdx x y)) *
      (F.val (xorIdx x y) z * s.val (xorIdx x y) * s.val z *
        s.val (xorIdx x (xorIdx y z))) *
      (F.val y z * s.val y * s.val z * s.val (xorIdx y z)) *
      (F.val x (xorIdx y z) * s.val x * s.val (xorIdx y z) *
        s.val (xorIdx x (xorIdx y z))) =
      (F.val x y * F.val (xorIdx x y) z * F.val y z * F.val x (xorIdx y z)) *
        ((s.val x * s.val x) * (s.val y * s.val y) * (s.val z * s.val z) *
         (s.val (xorIdx x y) * s.val (xorIdx x y)) *
         (s.val (xorIdx y z) * s.val (xorIdx y z)) *
         (s.val (xorIdx x (xorIdx y z)) * s.val (xorIdx x (xorIdx y z)))) := by
    ac_rfl
  rw [hrearr, pm_sq_one (s.pm_one x), pm_sq_one (s.pm_one y), pm_sq_one (s.pm_one z),
      pm_sq_one (s.pm_one (xorIdx x y)), pm_sq_one (s.pm_one (xorIdx y z)),
      pm_sq_one (s.pm_one (xorIdx x (xorIdx y z)))]
  simp only [Int.mul_one]

-- === PART 2: инвариантность позиций ±2 и восстановление coboundary3 ===
theorem pm_two_iff_applyGauge {n : Nat} (s : SignGauge n) (F : SignCochain n)
    (a b : Fin n) (i j : WorkIdx n) :
    (matComm (compressedL (applyGauge s F) a)
             (compressedR (applyGauge s F) b) i j = 2 ∨
     matComm (compressedL (applyGauge s F) a)
             (compressedR (applyGauge s F) b) i j = -2) ↔
    (matComm (compressedL F a) (compressedR F b) i j = 2 ∨
     matComm (compressedL F a) (compressedR F b) i j = -2) := by
  rw [matComm_LR_pm_two_iff_interior_defect,
      matComm_LR_pm_two_iff_interior_defect,
      coboundary3_applyGauge]

def recoverDefect (v : Int) : Int :=
  if v = 0 then 1 else -1

theorem recoverDefect_eq_coboundary3 {n : Nat} (F : SignCochain n)
    (a b : Fin n) (i j : WorkIdx n)
    (hi : xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i)
    (hL : inWorkMask (xorIdx (genIdx a) (embedWork j)) = true)
    (hR : inWorkMask (xorIdx (embedWork j) (genIdx b)) = true) :
    recoverDefect (matComm (compressedL F a) (compressedR F b) i j) =
      coboundary3 F (genIdx a) (embedWork j) (genIdx b) := by
  rw [matComm_LR_interior_entry F a b i j hL hR, ite_eq_left hi]
  unfold recoverDefect
  rcases coboundary3_pm_one F (genIdx a) (embedWork j) (genIdx b) with hd | hd
  · rw [hd, Int.sub_self, Int.mul_zero, ite_eq_left rfl]
  · rw [hd]
    rcases pm_mul (F.pm_one (embedWork j) (genIdx b))
      (F.pm_one (genIdx a) (xorIdx (embedWork j) (genIdx b))) with hu | hu <;>
      rw [hu] <;> decide

end CliffordGaugeRecovery
-- === КОНЕЦ PART 2 ===
