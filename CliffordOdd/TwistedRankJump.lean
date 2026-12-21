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

/-- Вспомогательная лемма: если симметрическая часть `M u j + M j u ≠ 0`,
    матрица не является кососимметрической. -/
theorem not_isSkewMat_of_sym_nonzero {ι : Type} (M : ι → ι → Int) (u j : ι)
    (hne : M u j + M j u ≠ 0) : ¬ (∀ x y, M x y + M y x = 0) := by
  intro hskew
  exact hne (hskew u j)

/-- Матричное умножение на произвольном типе индексов `ι` через список `univ`. -/
def matMulList {ι : Type} (univ : List ι) (A B : ι → ι → Int) (i j : ι) : Int :=
  univ.foldl (fun acc k => acc + A i k * B k j) 0

/-- Матричный коммутатор `[A, B] = A * B - B * A`. -/
def matCommList {ι : Type} (univ : List ι) (A B : ι → ι → Int) (i j : ι) : Int :=
  matMulList univ A B i j - matMulList univ B A i j

private theorem foldl_sum_eq_zero {ι : Type} (f : ι → Int) :
    ∀ (xs : List ι) (acc : Int), (∀ k ∈ xs, f k = 0) →
      xs.foldl (fun a k => a + f k) acc = acc
  | [], acc, _ => rfl
  | x :: xs, acc, h => by
      dsimp only [List.foldl]
      have hx : f x = 0 := h x (List.Mem.head _)
      rw [hx, Int.add_zero]
      exact foldl_sum_eq_zero f xs acc (fun k hk => h k (List.Mem.tail _ hk))

private theorem foldl_sum_single {ι : Type} [DecidableEq ι] (f : ι → Int) (k0 : ι) :
    ∀ (xs : List ι) (acc : Int), xs.Nodup → k0 ∈ xs →
      (∀ k ∈ xs, k ≠ k0 → f k = 0) →
      xs.foldl (fun a k => a + f k) acc = acc + f k0
  | [], _, _, hmem, _ => nomatch hmem
  | x :: xs, acc, hnd, hmem, hzero => by
      dsimp only [List.foldl]
      cases hnd with
      | cons hnotin hnd_xs =>
        by_cases hxk : x = k0
        · subst hxk
          have hrest : ∀ k ∈ xs, f k = 0 := fun k hk =>
            hzero k (List.Mem.tail _ hk) (fun heq => hnotin (heq ▸ hk))
          exact foldl_sum_eq_zero f xs (acc + f x) hrest
        · have hk_xs : k0 ∈ xs := by
            cases hmem with
            | head => exact absurd rfl hxk
            | tail _ h2 => exact h2
          have hfx : f x = 0 := hzero x (List.Mem.head _) hxk
          rw [hfx, Int.add_zero]
          exact foldl_sum_single f k0 xs acc hnd_xs hk_xs
            (fun k hk hne => hzero k (List.Mem.tail _ hk) hne)

/-- Исправленная теорема сдвига носителя дефекта:
    заменено `C₁ j j' = 0` на истинное условие `C₁ j i' = 0` в `(C₁ * X) j u`. -/
theorem monomial_shift_escapes_so {ι : Type} [DecidableEq ι]
    (univ : List ι) (hnd : univ.Nodup)
    (X C₁ : ι → ι → Int) (u i i' j j' : ι)
    (hi : i ∈ univ) (hi' : i' ∈ univ) (hj' : j' ∈ univ)
    (hXui : X u i = 1 ∨ X u i = -1)
    (hCij : C₁ i j = 2 ∨ C₁ i j = -2)
    (hX_row_u : ∀ k ∈ univ, k ≠ i → X u k = 0)
    (hX_col_u : ∀ k ∈ univ, k ≠ i' → X k u = 0)
    (hX_row_j : ∀ k ∈ univ, k ≠ j' → X j k = 0)
    (hC_ui' : C₁ u i' = 0)
    (hC_j'u : C₁ j' u = 0)
    (hC_ji' : C₁ j i' = 0) :
    ¬ (∀ x y, matCommList univ X C₁ x y + matCommList univ X C₁ y x = 0) := by
  have hXC_uj : matMulList univ X C₁ u j = X u i * C₁ i j := by
    unfold matMulList
    rw [foldl_sum_single (fun k => X u k * C₁ k j) i univ 0 hnd hi
      (fun k hk hne => by rw [hX_row_u k hk hne]; simp), Int.zero_add]
  have hCX_uj : matMulList univ C₁ X u j = C₁ u i' * X i' j := by
    unfold matMulList
    rw [foldl_sum_single (fun k => C₁ u k * X k j) i' univ 0 hnd hi'
      (fun k hk hne => by rw [hX_col_u k hk hne]; simp), Int.zero_add]
  have hXC_ju : matMulList univ X C₁ j u = X j j' * C₁ j' u := by
    unfold matMulList
    rw [foldl_sum_single (fun k => X j k * C₁ k u) j' univ 0 hnd hj'
      (fun k hk hne => by rw [hX_row_j k hk hne]; simp), Int.zero_add]
  have hCX_ju : matMulList univ C₁ X j u = C₁ j i' * X i' u := by
    unfold matMulList
    rw [foldl_sum_single (fun k => C₁ j k * X k u) i' univ 0 hnd hi'
      (fun k hk hne => by rw [hX_col_u k hk hne]; simp), Int.zero_add]
  apply not_isSkewMat_of_sym_nonzero (matCommList univ X C₁) u j
  dsimp only [matCommList]
  rw [hXC_uj, hCX_uj, hXC_ju, hCX_ju, hC_ui', hC_j'u, hC_ji']
  rcases hXui with h1 | hm1 <;> rcases hCij with h2 | hm2 <;> simp [h1, hm1, h2, hm2]
/-- Конструктивный пробой `so(2^n - 2)` для произвольного `n ≥ 4`:
    для кубического твиста `F = cubicCochain ⟨0, _⟩ ⟨1, _⟩ ⟨2, _⟩`
    уже коммутатор длины 2 `C₁ = [L_0^(F), R_2^(F)]` имеет нулевой элемент в `(6, 3)`
    и дефект `±2` в транспонированной позиции `(3, 6)`, следовательно `¬ IsSkewMat C₁`. -/
theorem cubic_twist_escapes_so_for_all_n_ge_4 (n : Nat) (hn : 4 ≤ n) :
    let e0 : Fin n := ⟨0, by omega⟩
    let e1 : Fin n := ⟨1, by omega⟩
    let e2 : Fin n := ⟨2, by omega⟩
    let F := CliffordGeneralParity.cubicCochain e0 e1 e2
    ¬ IsSkewMat (CliffordGeneralParity.matComm
      (CliffordGeneralParity.compressedL F e0)
      (CliffordGeneralParity.compressedR F e2)) := by
  intro e0 e1 e2 F
  have hpow : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  let i : CliffordGeneralParity.WorkIdx n := ⟨2, by omega⟩
  let j : CliffordGeneralParity.WorkIdx n := ⟨5, by omega⟩
  have hx_e0_j : (CliffordGeneralParity.xorIdx (CliffordGeneralParity.genIdx e0) (CliffordGeneralParity.embedWork j)).val = 7 := by
    dsimp [CliffordGeneralParity.xorIdx, CliffordGeneralParity.genIdx, CliffordGeneralParity.embedWork, e0, j]
    decide
  have hx_j_e2 : (CliffordGeneralParity.xorIdx (CliffordGeneralParity.embedWork j) (CliffordGeneralParity.genIdx e2)).val = 2 := by
    dsimp [CliffordGeneralParity.xorIdx, CliffordGeneralParity.genIdx, CliffordGeneralParity.embedWork, e2, j]
    decide
  have hx_e0_i : (CliffordGeneralParity.xorIdx (CliffordGeneralParity.genIdx e0) (CliffordGeneralParity.embedWork i)).val = 2 := by
    dsimp [CliffordGeneralParity.xorIdx, CliffordGeneralParity.genIdx, CliffordGeneralParity.embedWork, e0, i]
    decide
  have hx_i_e2 : (CliffordGeneralParity.xorIdx (CliffordGeneralParity.embedWork i) (CliffordGeneralParity.genIdx e2)).val = 7 := by
    dsimp [CliffordGeneralParity.xorIdx, CliffordGeneralParity.genIdx, CliffordGeneralParity.embedWork, e2, i]
    decide
  apply commutator_escapes_so_of_asymmetric_defect i j
  · rw [CliffordGeneralParity.cubic_comm_pm_two_iff_defectSupport]
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply Fin.ext
      dsimp [CliffordGeneralParity.xorIdx, CliffordGeneralParity.genIdx, CliffordGeneralParity.embedWork, e0, e2, i, j]
      decide
    · dsimp [CliffordGeneralParity.inWorkMask]
      rw [hx_e0_j]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
    · dsimp [CliffordGeneralParity.inWorkMask]
      rw [hx_j_e2]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
    · dsimp [CliffordGeneralParity.CubicSupport.defectSupport, CliffordGeneralParity.embedWork, e0, e1, e2, j]
      decide
  · have hL : CliffordGeneralParity.inWorkMask (CliffordGeneralParity.xorIdx (CliffordGeneralParity.genIdx e0) (CliffordGeneralParity.embedWork i)) = true := by
      dsimp [CliffordGeneralParity.inWorkMask]
      rw [hx_e0_i]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
    have hR : CliffordGeneralParity.inWorkMask (CliffordGeneralParity.xorIdx (CliffordGeneralParity.embedWork i) (CliffordGeneralParity.genIdx e2)) = true := by
      dsimp [CliffordGeneralParity.inWorkMask]
      rw [hx_i_e2]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
    rw [CliffordGeneralParity.matComm_LR_interior_entry F e0 e2 j i hL hR]
    split
    · have hcob : CliffordGeneralParity.coboundary3 F (CliffordGeneralParity.genIdx e0) (CliffordGeneralParity.embedWork i) (CliffordGeneralParity.genIdx e2) = 1 := by
        have hne : CliffordGeneralParity.coboundary3 F (CliffordGeneralParity.genIdx e0) (CliffordGeneralParity.embedWork i) (CliffordGeneralParity.genIdx e2) ≠ -1 := by
          rw [CliffordGeneralParity.coboundary3_cubicCochain_eq_neg_one_iff,
              CliffordGeneralParity.CubicSupport.coboundaryBit_gen_eq_defectSupport]
          dsimp [CliffordGeneralParity.CubicSupport.defectSupport, CliffordGeneralParity.embedWork, e0, e1, e2, i]
          decide
        rcases CliffordGeneralParity.coboundary3_pm_one F (CliffordGeneralParity.genIdx e0) (CliffordGeneralParity.embedWork i) (CliffordGeneralParity.genIdx e2) with h1 | hm1
        · exact h1
        · exact absurd hm1 hne
      rw [hcob]
      simp
    · rfl

import CliffordOdd.GeneralParity
import CliffordOdd.GaugeRecovery

namespace CliffordOdd.Z4Transition

open CliffordGeneralParity
open CliffordGaugeRecovery

/-- Элемент целочисленной матрицы имеет точную 2-адическую оценку `v₂ = 1` (`±2`). -/
def HasExactTwoScale {n : Nat} (M : WorkMat n) : Prop :=
  ∃ i j : WorkIdx n, M i j = 2 ∨ M i j = -2

/-- Точный 2-адический барьер ассоциативного режима: всякий чётный (внутренний)
    элемент матрицы обязан делиться на `4` (исключает масштаб `±2` при сохранении
    граничных `±1`). -/
def EvenEntriesDivByFour {n : Nat} (M : WorkMat n) : Prop :=
  ∀ i j : WorkIdx n, (M i j).natAbs % 2 = 0 → ∃ k : Int, M i j = 4 * k

/-- Теорема несовместимости масштабов: ни одна матрица, удовлетворяющая
    внутреннему барьеру кратности `4`, не может иметь элемент с оценкой `v₂ = 1`. -/
theorem not_hasExactTwoScale_of_evenEntriesDivByFour {n : Nat} {M : WorkMat n}
    (h4 : EvenEntriesDivByFour M) : ¬ HasExactTwoScale M := by
  rintro ⟨i, j, h2 | hm2⟩
  · have hev : (M i j).natAbs % 2 = 0 := by rw [h2]; rfl
    rcases h4 i j hev with ⟨k, hk⟩
    omega
  · have hev : (M i j).natAbs % 2 = 0 := by rw [hm2]; rfl
    rcases h4 i j hev with ⟨k, hk⟩
    omega

/-- В классическом (ассоциативном) режиме `∂F ≡ 1` коммутатор `[L_a^(F), R_b^(F)]`
    всегда удовлетворяет барьеру `EvenEntriesDivByFour` (на границе `±1`, внутри `0`). -/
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
          hassoc (genIdx a) (embedWork j) (genIdx b), Int.sub_self, Int.mul_zero, Int.mul_zero]
  · refine ⟨0, ?_⟩
    rw [matComm_LR_entry F a b i j, if_neg hi]; rfl

/-- Теорема о взломе 2-адического барьера 3-кограницей `∂F = -1`:
    сжатый коммутатор рождает элемент `±2`, нарушая `EvenEntriesDivByFour`. -/
theorem coboundary_defect_breaks_four_barrier {n : Nat} (F : SignCochain n)
    (a b : Fin n) (i j : WorkIdx n)
    (hi : xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i)
    (hL : inWorkMask (xorIdx (genIdx a) (embedWork j)) = true)
    (hR : inWorkMask (xorIdx (embedWork j) (genIdx b)) = true)
    (hdef : coboundary3 F (genIdx a) (embedWork j) (genIdx b) = -1) :
    HasExactTwoScale (matComm (compressedL F a) (compressedR F b)) ∧
    ¬ EvenEntriesDivByFour (matComm (compressedL F a) (compressedR F b)) := by
  have htwo : HasExactTwoScale (matComm (compressedL F a) (compressedR F b)) :=
    ⟨i, j, (matComm_LR_pm_two_iff_interior_defect F a b i j).mpr ⟨hi, hL, hR, hdef⟩⟩
  exact ⟨htwo, fun h4 => not_hasExactTwoScale_of_evenEntriesDivByFour h4 htwo⟩

/-- Калибровочная неустранимость взлома 2-адического барьера относительно `SignGauge`. -/
theorem applyGauge_preserves_four_barrier_break {n : Nat}
    (s : SignGauge n) (F : SignCochain n) (a b : Fin n) (i j : WorkIdx n)
    (hi : xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i)
    (hL : inWorkMask (xorIdx (genIdx a) (embedWork j)) = true)
    (hR : inWorkMask (xorIdx (embedWork j) (genIdx b)) = true)
    (hdef : coboundary3 F (genIdx a) (embedWork j) (genIdx b) = -1) :
    HasExactTwoScale (matComm (compressedL (applyGauge s F) a)
                              (compressedR (applyGauge s F) b)) := by
  rcases (coboundary_defect_breaks_four_barrier F a b i j hi hL hR hdef).1 with ⟨r, c, hrc⟩
  exact ⟨r, c, (pm_two_iff_applyGauge s F a b r c).mpr hrc⟩

/-- Конструктивный пробой 2-адического барьера для кубического твиста при любом `n ≥ 4`. -/
theorem cubic_twist_breaks_four_barrier_for_all_n_ge_4 (n : Nat) (hn : 4 ≤ n) :
    let e0 : Fin n := ⟨0, by omega⟩
    let e1 : Fin n := ⟨1, by omega⟩
    let e2 : Fin n := ⟨2, by omega⟩
    let F := cubicCochain e0 e1 e2
    HasExactTwoScale (matComm (compressedL F e0) (compressedR F e2)) ∧
    ¬ EvenEntriesDivByFour (matComm (compressedL F e0) (compressedR F e2)) := by
  intro e0 e1 e2 F
  have hpow : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  let i : WorkIdx n := ⟨2, by omega⟩
  let j : WorkIdx n := ⟨5, by omega⟩
  have hx_e0_j : (xorIdx (genIdx e0) (embedWork j)).val = 7 := by
    dsimp only [xorIdx, genIdx, embedWork, e0, j]; decide
  have hx_j_e2 : (xorIdx (embedWork j) (genIdx e2)).val = 2 := by
    dsimp only [xorIdx, genIdx, embedWork, e2, j]; decide
  have htwo : matComm (compressedL F e0) (compressedR F e2) i j = 2 ∨
              matComm (compressedL F e0) (compressedR F e2) i j = -2 := by
    rw [cubic_comm_pm_two_iff_defectSupport]
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply Fin.ext; dsimp only [xorIdx, genIdx, embedWork, e0, e2, i, j]; decide
    · dsimp only [inWorkMask]; rw [hx_e0_j]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    · dsimp only [inWorkMask]; rw [hx_j_e2]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    · dsimp only [CubicSupport.defectSupport, embedWork, e0, e1, e2, j]; decide
  have hex : HasExactTwoScale (matComm (compressedL F e0) (compressedR F e2)) := ⟨i, j, htwo⟩
  exact ⟨hex, fun h4 => not_hasExactTwoScale_of_evenEntriesDivByFour h4 hex⟩

end CliffordOdd.Z4Transition


