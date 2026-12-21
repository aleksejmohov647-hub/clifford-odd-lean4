import CliffordOdd.GeneralParity

namespace CliffordOdd.RankJump

/-- Кососимметричность целочисленной матрицы на произвольном типе индексов `ι`. -/
def IsSkewMat {ι : Type} (M : ι → ι → Int) : Prop :=
  ∀ i j, M j i = -M i j

theorem isSkewMat_zero {ι : Type} : IsSkewMat (fun _ _ : ι => (0 : Int)) := by
  intro i j; rfl

theorem isSkewMat_add {ι : Type} {A B : ι → ι → Int}
    (hA : IsSkewMat A) (hB : IsSkewMat B) :
    IsSkewMat (fun i j => A i j + B i j) := by
  intro i j
  rw [hA i j, hB i j]
  omega

theorem isSkewMat_sub {ι : Type} {A B : ι → ι → Int}
    (hA : IsSkewMat A) (hB : IsSkewMat B) :
    IsSkewMat (fun i j => A i j - B i j) := by
  intro i j
  rw [hA i j, hB i j]
  omega

/-- Если сумма симметричных элементов `M i j + M j i ≠ 0`, матрица не лежит в `so`. -/
theorem not_isSkewMat_of_sym_nonzero {ι : Type} {M : ι → ι → Int}
    (i j : ι) (hne : M i j + M j i ≠ 0) :
    ¬ IsSkewMat M := by
  intro hSkew
  have h := hSkew i j
  omega

/-- Критерий выхода из `so(W_n)`: если `[L_a^(F), R_b^(F)]` даёт объёмный дефект `±2`
    в позиции `(i, j)` и `0` в транспонированной позиции `(j, i)`, матрица не кососимметрична. -/
theorem commutator_escapes_so_of_asymmetric_defect {ι : Type} {M : ι → ι → Int}
    (i j : ι) (hDefect : M i j = 2 ∨ M i j = -2) (hZero : M j i = 0) :
    ¬ IsSkewMat M := by
  apply not_isSkewMat_of_sym_nonzero i j
  rcases hDefect with h2 | hm2 <;> omega

/-- То же в терминах 3-кограницы `coboundary3` на внутренних индексах `W_n`:
    когда `(∂F)(a, i, b) = -1`, а на транспонированной тройке `(∂F)(a, j, b) = 1`,
    сжатый коммутатор `[L_a^(F), R_b^(F)]` строго выходит за пределы `so(W_n)`. -/
theorem coboundary_defect_escapes_so
    {n : Nat} (F : SignCochain n) (a b i j : InteriorIdx n)
    (h1 : matCommLR F a b i j = 2 ∨ matCommLR F a b i j = -2)
    (h2 : matCommLR F a b j i = 0) :
    ¬ IsSkewMat (matCommLR F a b) :=
  commutator_escapes_so_of_asymmetric_defect i j h1 h2

end CliffordOdd.RankJump
