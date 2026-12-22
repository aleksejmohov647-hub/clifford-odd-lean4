import CliffordOdd.GeneralParity
import CliffordOdd.GaugeRecovery

namespace CliffordOdd.Z4Transition

open CliffordGeneralParity
open CliffordGaugeRecovery

/-- Элемент целочисленной матрицы имеет точную 2-адическую оценку `v₂ = 1` (`±2`). -/
def HasExactTwoScale {n : Nat} (M : WorkMat n) : Prop :=
  ∃ i j : WorkIdx n, M i j = 2 ∨ M i j = -2

/-- Точный 2-адический барьер ассоциативного режима: всякий чётный (внутренний)
    элемент матрицы обязан делиться на `4` (исключает масштаб `±2`). -/
def EvenEntriesDivByFour {n : Nat} (M : WorkMat n) : Prop :=
  ∀ i j : WorkIdx n, (M i j).natAbs % 2 = 0 → ∃ k : Int, M i j = 4 * k

/-- Несовместимость масштабов: матрица с барьером кратности `4` не имеет элементов `±2`. -/
theorem not_hasExactTwoScale_of_evenEntriesDivByFour {n : Nat} {M : WorkMat n}
    (h4 : EvenEntriesDivByFour M) : ¬ HasExactTwoScale M := by
  rintro ⟨i, j, h2 | hm2⟩
  · rcases h4 i j (by rw [h2]; rfl) with ⟨k, hk⟩; omega
  · rcases h4 i j (by rw [hm2]; rfl) with ⟨k, hk⟩; omega

/-- В ассоциативном режиме `∂F ≡ 1` коммутатор `[L_a^(F), R_b^(F)]`
    всегда удовлетворяет барьеру `EvenEntriesDivByFour`. -/
theorem assoc_twist_satisfies_evenEntriesDivByFour {n : Nat} {F : SignCochain n}
    (hassoc : ∀ x y z : BasisIdx n, coboundary3 F x y z = 1) (a b : Fin n) :
    EvenEntriesDivByFour (matComm (compressedL F a) (compressedR F b)) := by
  intro i j hev
  by_cases hi : xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i
  · cases hL : inWorkMask (xorIdx (genIdx a) (embedWork j)) <;>
    cases hR : inWorkMask (xorIdx (embedWork j) (genIdx b))
    · refine ⟨0, ?_⟩
      rw [matComm_LR_entry F a b i j, if_pos hi, hL, hR]; simp
    · exfalso
      have hodd : (matComm (compressedL F a) (compressedR F b) i j).natAbs % 2 = 1 :=
        (matComm_LR_odd_iff_single_boundary F a b i j).mpr ⟨hi, by rw [hL, hR]; decide⟩
      omega
    · exfalso
      have hodd : (matComm (compressedL F a) (compressedR F b) i j).natAbs % 2 = 1 :=
        (matComm_LR_odd_iff_single_boundary F a b i j).mpr ⟨hi, by rw [hL, hR]; decide⟩
      omega
    · refine ⟨0, ?_⟩
      rw [matComm_LR_interior_entry F a b i j hL hR, if_pos hi,
          hassoc (genIdx a) (embedWork j) (genIdx b)]
      simp
  · refine ⟨0, ?_⟩
    rw [matComm_LR_entry F a b i j, if_neg hi]; rfl

end CliffordOdd.Z4Transition
