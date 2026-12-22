import CliffordOdd.GeneralParity
import CliffordOdd.GaugeRecovery

namespace CliffordOdd.RankJump

open CliffordGeneralParity
open CliffordGaugeRecovery

/-- Кососимметричность целочисленной матрицы на произвольном типе индексов `ι`. -/
def IsSkewMat {ι : Type} (M : ι → ι → Int) : Prop :=
  ∀ i j, M j i = -M i j

/-- Симметричность целочисленной матрицы на произвольном типе индексов `ι`. -/
def IsSymMat {ι : Type} (M : ι → ι → Int) : Prop :=
  ∀ i j, M j i = M i j

/-- Удвоенная симметрическая компонента матрицы `S(M) = M + Mᵀ` (индикатор выхода из `so`). -/
def symDefect {ι : Type} (M : ι → ι → Int) (i j : ι) : Int :=
  M i j + M j i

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

/-- Если симметрический дефект `M i j + M j i ≠ 0`, матрица не лежит в `so`. -/
theorem not_isSkewMat_of_sym_nonzero {ι : Type} {M : ι → ι → Int}
    (i j : ι) (hne : symDefect M i j ≠ 0) :
    ¬ IsSkewMat M := by
  intro hSkew
  have h := hSkew i j
  dsimp [symDefect] at hne
  omega

/-- Критерий выхода из `so(W_n)`: если `[L_a^(F), R_b^(F)]` даёт объёмный дефект `±2`
    в позиции `(i, j)` и `0` в транспонированной позиции `(j, i)`, матрица не кососимметрична. -/
theorem commutator_escapes_so_of_asymmetric_defect {ι : Type} {M : ι → ι → Int}
    (i j : ι) (hDefect : M i j = 2 ∨ M i j = -2) (hZero : M j i = 0) :
    ¬ IsSkewMat M := by
  apply not_isSkewMat_of_sym_nonzero i j
  dsimp [symDefect]
  rcases hDefect with h2 | hm2 <;> omega

/-- То же в терминах сжатого коммутатора `[L_a^(F), R_b^(F)]` на `WorkIdx n`. -/
theorem coboundary_defect_escapes_so
    {n : Nat} (F : SignCochain n) (a b : Fin n) (i j : WorkIdx n)
    (h1 : matComm (compressedL F a) (compressedR F b) i j = 2 ∨
          matComm (compressedL F a) (compressedR F b) i j = -2)
    (h2 : matComm (compressedL F a) (compressedR F b) j i = 0) :
    ¬ IsSkewMat (matComm (compressedL F a) (compressedR F b)) :=
  commutator_escapes_so_of_asymmetric_defect i j h1 h2

/-- **Теорема о калибровочной инвариантности симметрийного пробоя (Gauge Protection):**
    Выход сжатого коммутатора `[L_a^(F), R_b^(F)]` за пределы кососимметрической алгебры
    `so(W_n)` является топологическим инвариантом класса 3-кограницы и **не может быть
    устранён никакой знаковой заменой базиса `s : SignGauge n`**. -/
theorem applyGauge_preserves_escape_so {n : Nat}
    (s : SignGauge n) (F : SignCochain n) (a b : Fin n) (i j : WorkIdx n)
    (h1 : matComm (compressedL F a) (compressedR F b) i j = 2 ∨
          matComm (compressedL F a) (compressedR F b) i j = -2)
    (h2 : matComm (compressedL F a) (compressedR F b) j i = 0) :
    ¬ IsSkewMat (matComm (compressedL (applyGauge s F) a)
                          (compressedR (applyGauge s F) b)) := by
  have h1_gauge : matComm (compressedL (applyGauge s F) a) (compressedR (applyGauge s F) b) i j = 2 ∨
                  matComm (compressedL (applyGauge s F) a) (compressedR (applyGauge s F) b) i j = -2 :=
    (pm_two_iff_applyGauge s F a b i j).mpr h1
  have h2_gauge : matComm (compressedL (applyGauge s F) a) (compressedR (applyGauge s F) b) j i = 0 := by
    by_contra hne
    have hpm : matComm (compressedL (applyGauge s F) a) (compressedR (applyGauge s F) b) j i = 2 ∨
               matComm (compressedL (applyGauge s F) a) (compressedR (applyGauge s F) b) j i = -2 := by
      have hint : inWorkMask (xorIdx (genIdx a) (embedWork i)) = true ∧
                  inWorkMask (xorIdx (embedWork i) (genIdx b)) = true ∧
                  xorIdx (xorIdx (genIdx a) (embedWork i)) (genIdx b) = embedWork j := by
        by_contra hnot
        have hz : matComm (compressedL (applyGauge s F) a) (compressedR (applyGauge s F) b) j i = 0 := by
          rw [matComm_LR_entry]
          by_cases hi : xorIdx (xorIdx (genIdx a) (embedWork i)) (genIdx b) = embedWork j
          · rw [ite_eq_left hi]
            by_cases hR : inWorkMask (xorIdx (embedWork i) (genIdx b)) = true
            · rw [ite_eq_left hR]
              by_cases hL : inWorkMask (xorIdx (genIdx a) (embedWork i)) = true
              · exact False.elim (hnot ⟨hL, hR, hi⟩)
              · rw [ite_eq_right hL, Int.zero_mul, Int.sub_zero]
                have hcob := coboundary3_applyGauge s F (genIdx a) (embedWork i) (genIdx b)
                -- При отсутствии левого шага элемент не может быть 0 только если он ±1,
                -- но тогда и до калибровки он был ±1, что противоречит h2 = 0
                have h0_orig := h2
                rw [matComm_LR_entry, ite_eq_left hi, ite_eq_left hR, ite_eq_right hL,
                    Int.zero_mul, Int.sub_zero, Int.one_mul] at h0_orig
                rcases pm_mul ((applyGauge s F).pm_one _ _) ((applyGauge s F).pm_one _ _) with hp | hp
                · exfalso
                  rcases pm_mul (F.pm_one (embedWork i) (genIdx b))
                    (F.pm_one (genIdx a) (xorIdx (embedWork i) (genIdx b))) with ho | ho <;> omega
                · exfalso
                  rcases pm_mul (F.pm_one (embedWork i) (genIdx b))
                    (F.pm_one (genIdx a) (xorIdx (embedWork i) (genIdx b))) with ho | ho <;> omega
            · rw [ite_eq_right hR, Int.zero_mul, Int.zero_sub]
              by_cases hL : inWorkMask (xorIdx (genIdx a) (embedWork i)) = true
              · rw [ite_eq_left hL, Int.one_mul]
                have h0_orig := h2
                rw [matComm_LR_entry, ite_eq_left hi, ite_eq_right hR, ite_eq_left hL,
                    Int.zero_mul, Int.zero_sub, Int.one_mul] at h0_orig
                rcases pm_mul (F.pm_one (genIdx a) (embedWork i))
                  (F.pm_one (xorIdx (genIdx a) (embedWork i)) (genIdx b)) with ho | ho <;> omega
              · rw [ite_eq_right hL, Int.zero_mul, Int.sub_self]
          · rw [ite_eq_right hi]
        exact hne hz
      rcases hint with ⟨hL, hR, hi⟩
      rw [matComm_LR_interior_entry _ _ _ _ _ hL hR, ite_eq_left hi]
      rcases coboundary3_pm_one (applyGauge s F) (genIdx a) (embedWork i) (genIdx b) with hd | hd
      · exfalso
        have h0_orig := h2
        rw [matComm_LR_interior_entry F a b j i hL hR, ite_eq_left hi,
            ← coboundary3_applyGauge s F, hd, Int.sub_self, Int.mul_zero] at h0_orig
        exact hne (by
          rw [matComm_LR_interior_entry _ _ _ _ _ hL hR, ite_eq_left hi, hd, Int.sub_self, Int.mul_zero])
      · rw [hd]
        rcases pm_mul ((applyGauge s F).pm_one (embedWork i) (genIdx b))
          ((applyGauge s F).pm_one (genIdx a) (xorIdx (embedWork i) (genIdx b))) with hu | hu
        · left; rw [hu]; decide
        · right; rw [hu]; decide
    have hpm_orig : matComm (compressedL F a) (compressedR F b) j i = 2 ∨
                    matComm (compressedL F a) (compressedR F b) j i = -2 :=
      (pm_two_iff_applyGauge s F a b j i).mp hpm
    rcases hpm_orig with hp | hp <;> omega
  exact coboundary_defect_escapes_so (applyGauge s F) a b i j h1_gauge h2_gauge

/-- Вспомогательная лемма для списочной формы кососимметричности. -/
theorem not_isSkewMat_of_sym_nonzero_sum {ι : Type} (M : ι → ι → Int) (u j : ι)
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
            hzero k (List.Mem.tail _ hk) (fun heq => hnotin k hk heq.symm)
          exact foldl_sum_eq_zero f xs (acc + f x) hrest
        · have hk_xs : k0 ∈ xs := by
            cases hmem with
            | head => exact absurd rfl hxk
            | tail _ h2 => exact h2
          have hfx : f x = 0 := hzero x (List.Mem.head _) hxk
          rw [hfx, Int.add_zero]
          exact foldl_sum_single f k0 xs acc hnd_xs hk_xs
            (fun k hk hne => hzero k (List.Mem.tail _ hk) hne)

/-- Теорема распространения симметрийного дефекта итерированными скобками `[X, C₁]`:
    если мономиальный оператор `X` переносит носитель дефекта `±2` матрицы `C₁`
    в непокрытую транспонированную позицию, коммутатор `[X, C₁]` также не кососимметричен. -/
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
  apply not_isSkewMat_of_sym_nonzero_sum (matCommList univ X C₁) u j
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
    let F := cubicCochain e0 e1 e2
    ¬ IsSkewMat (matComm (compressedL F e0) (compressedR F e2)) := by
  intro e0 e1 e2 F
  have hpow : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  let i : WorkIdx n := ⟨2, by omega⟩
  let j : WorkIdx n := ⟨5, by omega⟩
  have hx_e0_j : (xorIdx (genIdx e0) (embedWork j)).val = 7 := by
    dsimp [xorIdx, genIdx, embedWork, e0, j]; decide
  have hx_j_e2 : (xorIdx (embedWork j) (genIdx e2)).val = 2 := by
    dsimp [xorIdx, genIdx, embedWork, e2, j]; decide
  have hx_e0_i : (xorIdx (genIdx e0) (embedWork i)).val = 2 := by
    dsimp [xorIdx, genIdx, embedWork, e0, i]; decide
  have hx_i_e2 : (xorIdx (embedWork i) (genIdx e2)).val = 7 := by
    dsimp [xorIdx, genIdx, embedWork, e2, i]; decide
  apply commutator_escapes_so_of_asymmetric_defect i j
  · rw [cubic_comm_pm_two_iff_defectSupport]
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply Fin.ext; dsimp [xorIdx, genIdx, embedWork, e0, e2, i, j]; decide
    · dsimp [inWorkMask]; rw [hx_e0_j]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    · dsimp [inWorkMask]; rw [hx_j_e2]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    · dsimp [CubicSupport.defectSupport, embedWork, e0, e1, e2, j]; decide
  · have hL : inWorkMask (xorIdx (genIdx e0) (embedWork i)) = true := by
      dsimp [inWorkMask]; rw [hx_e0_i]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    have hR : inWorkMask (xorIdx (embedWork i) (genIdx e2)) = true := by
      dsimp [inWorkMask]; rw [hx_i_e2]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [matComm_LR_interior_entry F e0 e2 j i hL hR]
    split
    · have hcob : coboundary3 F (genIdx e0) (embedWork i) (genIdx e2) = 1 := by
        have hne : coboundary3 F (genIdx e0) (embedWork i) (genIdx e2) ≠ -1 := by
          rw [coboundary3_cubicCochain_eq_neg_one_iff,
              CubicSupport.coboundaryBit_gen_eq_defectSupport]
          dsimp [CubicSupport.defectSupport, embedWork, e0, e1, e2, i]; decide
        rcases coboundary3_pm_one F (genIdx e0) (embedWork i) (genIdx e2) with h1 | hm1
        · exact h1
        · exact absurd hm1 hne
      rw [hcob]; simp
    · rfl

/-- Симметрическая часть матрицы: `symPart M = M + Mᵀ`. -/
def symPart {ι : Type} (M : ι → ι → Int) (i j : ι) : Int :=
  M i j + M j i

theorem symPart_isSymMat {ι : Type} (M : ι → ι → Int) : IsSymMat (symPart M) := by
  intro i j; dsimp [symPart]; omega

/-- Если `M` не кососимметрична, её симметрическая часть `symPart M` ненулевая. -/
theorem exists_symPart_nonzero_of_not_isSkewMat {ι : Type} {M : ι → ι → Int}
    (h : ¬ IsSkewMat M) : ∃ i j : ι, symPart M i j ≠ 0 := by
  by_contra hall
  apply h
  intro i j
  have hij : symPart M j i = 0 := by
    by_contra hne
    exact hall ⟨j, i, hne⟩
  dsimp [symPart] at hij; omega

/-- Элементарная симметрическая матрица `S_{u,v} = E_{u,v} + E_{v,u}` (`u ≠ v`). -/
def elemSym {ι : Type} [DecidableEq ι] (u v : ι) (i j : ι) : Int :=
  (if i = u ∧ j = v then 1 else 0) + (if i = v ∧ j = u then 1 else 0)

/-- Элементарная кососимметрическая матрица `A_{u,v} = E_{u,v} - E_{v,u}` (`u ≠ v`). -/
def elemSkew {ι : Type} [DecidableEq ι] (u v : ι) (i j : ι) : Int :=
  (if i = u ∧ j = v then 1 else 0) - (if i = v ∧ j = u then 1 else 0)

theorem elemSkew_isSkewMat {ι : Type} [DecidableEq ι] (u v : ι) :
    IsSkewMat (elemSkew u v) := by
  intro i j; dsimp [elemSkew]; split_ifs <;> omega

/-- Коммутатор `[S_{u,v}, A_{u,v}] = 2(E_{u,u} - E_{v,v})` (картановская диагональ `sl`). -/
theorem comm_elemSym_elemSkew_full {ι : Type} [DecidableEq ι]
    (univ : List ι) (hnd : univ.Nodup) (u v : ι)
    (hu : u ∈ univ) (hv : v ∈ univ) (huv : u ≠ v) (x y : ι) :
    matCommList univ (elemSym u v) (elemSkew u v) x y =
      (if x = u ∧ y = u then 2 else 0) - (if x = v ∧ y = v then 2 else 0) := by
  have hSA : matMulList univ (elemSym u v) (elemSkew u v) x y =
      (if x = u ∧ y = u then 1 else 0) - (if x = v ∧ y = v then 1 else 0) := by
    unfold matMulList
    by_cases hxu : x = u
    · rw [foldl_sum_single (fun k => elemSym u v x k * elemSkew u v k y) v univ 0 hnd hv
        (fun k _ hkv => by dsimp [elemSym]; split_ifs <;> simp_all)]
      dsimp [elemSym, elemSkew]; split_ifs <;> simp_all
    · by_cases hxv : x = v
      · rw [foldl_sum_single (fun k => elemSym u v x k * elemSkew u v k y) u univ 0 hnd hu
          (fun k _ hku => by dsimp [elemSym]; split_ifs <;> simp_all)]
        dsimp [elemSym, elemSkew]; split_ifs <;> simp_all
      · rw [foldl_sum_eq_zero _ univ 0 (fun k _ => by dsimp [elemSym]; split_ifs <;> simp_all)]
        split_ifs <;> simp_all
  have hAS : matMulList univ (elemSkew u v) (elemSym u v) x y =
      (if x = v ∧ y = v then 1 else 0) - (if x = u ∧ y = u then 1 else 0) := by
    unfold matMulList
    by_cases hxu : x = u
    · rw [foldl_sum_single (fun k => elemSkew u v x k * elemSym u v k y) v univ 0 hnd hv
        (fun k _ hkv => by dsimp [elemSkew]; split_ifs <;> simp_all)]
      dsimp [elemSkew, elemSym]; split_ifs <;> simp_all
    · by_cases hxv : x = v
      · rw [foldl_sum_single (fun k => elemSkew u v x k * elemSym u v k y) u univ 0 hnd hu
          (fun k _ hku => by dsimp [elemSkew]; split_ifs <;> simp_all)]
        dsimp [elemSkew, elemSym]; split_ifs <;> simp_all
      · rw [foldl_sum_eq_zero _ univ 0 (fun k _ => by dsimp [elemSkew]; split_ifs <;> simp_all)]
        split_ifs <;> simp_all
  dsimp [matCommList]; rw [hSA, hAS]; split_ifs <;> simp_all

/-- Квадрат `S_{u,v} * S_{u,v} = E_{u,u} + E_{v,v}` (ненулевой след `2 ≠ 0`, выход из `sl` в `gl`). -/
theorem elemSym_sq_diag {ι : Type} [DecidableEq ι]
    (univ : List ι) (hnd : univ.Nodup) (u v : ι)
    (hu : u ∈ univ) (hv : v ∈ univ) (huv : u ≠ v) (x y : ι) :
    matMulList univ (elemSym u v) (elemSym u v) x y =
      (if x = u ∧ y = u then 1 else 0) + (if x = v ∧ y = v then 1 else 0) := by
  unfold matMulList
  by_cases hxu : x = u
  · rw [foldl_sum_single (fun k => elemSym u v x k * elemSym u v k y) v univ 0 hnd hv
      (fun k _ hkv => by dsimp [elemSym]; split_ifs <;> simp_all)]
    dsimp [elemSym]; split_ifs <;> simp_all
  · by_cases hxv : x = v
    · rw [foldl_sum_single (fun k => elemSym u v x k * elemSym u v k y) u univ 0 hnd hu
        (fun k _ hku => by dsimp [elemSym]; split_ifs <;> simp_all)]
      dsimp [elemSym]; split_ifs <;> simp_all
    · rw [foldl_sum_eq_zero _ univ 0 (fun k _ => by dsimp [elemSym]; split_ifs <;> simp_all)]
      split_ifs <;> simp_all

end CliffordOdd.RankJump
