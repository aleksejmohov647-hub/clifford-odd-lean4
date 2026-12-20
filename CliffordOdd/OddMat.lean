namespace TwistedCliffordN4

/-- Индекс базисного элемента в `Z_2^4` (`0` — скаляр, `15` — объёмный элемент). -/
abbrev BasisIdx := Fin 16

/-- Индекс рабочего подпространства `W` размерности `14 = 2^4 - 2` (`1..14`). -/
abbrev WorkIdx := Fin 14

/-- Целочисленная матрица `14 × 14` без Mathlib. -/
abbrev Mat14 := WorkIdx → WorkIdx → Int

/-- Вложение рабочего индекса `0..13` в `1..14` (отбрасываем `0` и `15`). -/
def embedWork (i : WorkIdx) : BasisIdx :=
  ⟨i.val + 1, by omega⟩

/-- Побитовое сложение (XOR) в `Z_2^4`. -/
def xorIdx (x y : BasisIdx) : BasisIdx :=
  ⟨(x.val ^^^ y.val) % 16, Nat.mod_lt _ (by decide)⟩

/-- Стандартный генератор `e_k` (`k ∈ {0, 1, 2, 3}`) как маска `2^k`. -/
def genIdx (k : Fin 4) : BasisIdx :=
  match k.val with
  | 0 => ⟨1, by decide⟩
  | 1 => ⟨2, by decide⟩
  | 2 => ⟨4, by decide⟩
  | _ => ⟨8, by decide⟩

/-- Знаковая 2-коцепь Альбукерке–Маджита `F : Z_2^4 × Z_2^4 → Int` со значениями в `{±1}`. -/
structure SignCochain where
  val : BasisIdx → BasisIdx → Int
  pm_one : ∀ x y, val x y = 1 ∨ val x y = -1

/-- 3-кограница `∂F(x, y, z) = F(x, y) F(x⊕y, z) F(y, z) F(x, y⊕z)`. -/
def coboundary3 (F : SignCochain) (x y z : BasisIdx) : Int :=
  F.val x y * F.val (xorIdx x y) z * F.val y z * F.val x (xorIdx y z)

/-- Условие ассоциативности твиста (2-коцикл): `∂F ≡ 1`. -/
def IsAssociativeTwist (F : SignCochain) : Prop :=
  ∀ x y z : BasisIdx, coboundary3 F x y z = 1

/-- Число перестановок для стандартного знака умножения в `Cl(4, 0)`. -/
def cliffordParity (x y : Nat) : Nat :=
  let b1 := (x >>> 1) &&& 1
  let b2 := (x >>> 2) &&& 1
  let b3 := (x >>> 3) &&& 1
  let a0 := y &&& 1
  let a1 := (y >>> 1) &&& 1
  let a2 := (y >>> 2) &&& 1
  (b1 + b2 + b3) * a0 + (b2 + b3) * a1 + b3 * a2

/-- Стандартный знак `Cl(4, 0)` как эталонный 2-коцикл. -/
def cliffordSign4 : SignCochain where
  val x y := if cliffordParity x.val y.val % 2 = 0 then 1 else -1
  pm_one x y := by
    by_cases h : cliffordParity x.val y.val % 2 = 0
    · left; simp [h]
    · right; simp [h]

/-- Твист с произвольной деформацией `δ : Z_2^4 × Z_2^4 → {±1}` поверх `Cl(4, 0)`. -/
def deformClifford (δ : SignCochain) : SignCochain where
  val x y := cliffordSign4.val x y * δ.val x y
  pm_one x y := by
    rcases cliffordSign4.pm_one x y with h1 | h1 <;>
    rcases δ.pm_one x y with h2 | h2 <;>
    simp [h1, h2]

/-- Некоциклическая деформация `δ`: `-1` при `(x &&& 1) = 1` и `(y &&& 6) = 6`, иначе `1`. -/
def cubicTwist : SignCochain where
  val x y := if (x.val &&& 1) = 1 && (y.val &&& 6) = 6 then -1 else 1
  pm_one x y := by
    revert x y
    decide

/-- Сжатый оператор левого умножения `P_W L_{e_k}^{(F)} P_W`. -/
def compressedL (F : SignCochain) (k : Fin 4) : Mat14 :=
  fun i j =>
    if xorIdx (genIdx k) (embedWork j) = embedWork i then
      F.val (genIdx k) (embedWork j)
    else
      0

/-- Сжатый оператор правого умножения `P_W R_{e_k}^{(F)} P_W`. -/
def compressedR (F : SignCochain) (k : Fin 4) : Mat14 :=
  fun i j =>
    if xorIdx (embedWork j) (genIdx k) = embedWork i then
      F.val (embedWork j) (genIdx k)
    else
      0

/-- Сумма по `Fin 14` для умножения матриц без Mathlib. -/
def sum14 (f : WorkIdx → Int) : Int :=
  (List.finRange 14).foldl (fun acc t => acc + f t) 0

/-- Умножение матриц `14 × 14`. -/
def matMul (A B : Mat14) : Mat14 :=
  fun i j => sum14 (fun t => A i t * B t j)

/-- Коммутатор `[A, B] = A * B - B * A`. -/
def matComm (A B : Mat14) : Mat14 :=
  fun i j => matMul A B i j - matMul B A i j

/-- Симметричность и кососимметричность матрицы `14 × 14`. -/
def IsSym14 (A : Mat14) : Prop :=
  ∀ i j : WorkIdx, A j i = A i j

def IsSkew14 (A : Mat14) : Prop :=
  ∀ i j : WorkIdx, A j i = -A i j

def checkSymBool (A : Mat14) : Bool :=
  (List.finRange 14).all fun i =>
    (List.finRange 14).all fun j =>
      A j i == A i j

def checkSkewBool (A : Mat14) : Bool :=
  (List.finRange 14).all fun i =>
    (List.finRange 14).all fun j =>
      A j i == -A i j

/-- Проверка ассоциативности `F` булевой функцией на всех `16^3 = 4096` тройках. -/
def checkAssocBool (F : SignCochain) : Bool :=
  (List.finRange 16).all fun x =>
    (List.finRange 16).all fun y =>
      (List.finRange 16).all fun z =>
        coboundary3 F x y z == 1

theorem cliffordSign4_assoc_bool : checkAssocBool cliffordSign4 = true := by
  decide

/-- Явный свидетель нарушения ассоциативности для `cubicTwist`: `(x, y, z) = (1, 2, 4)`. -/
theorem coboundary3_deformed_witness :
    coboundary3 (deformClifford cubicTwist) ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨4, by decide⟩ = -1 := by
  decide

theorem deformed_not_assoc_bool : checkAssocBool (deformClifford cubicTwist) = false := by
  decide

/-- Все сжатые генераторы `L_{e_k}` и `R_{e_k}` симметричны (поэтому `i L_{e_k}`, `i R_{e_k}` косоэрмитовы). -/
theorem deformed_L_sym_all :
    (List.finRange 4).all (fun k => checkSymBool (compressedL (deformClifford cubicTwist) k)) = true := by
  decide

theorem deformed_R_sym_all :
    (List.finRange 4).all (fun k => checkSymBool (compressedR (deformClifford cubicTwist) k)) = true := by
  decide

/-- Коммутатор `[L_{e_0}, R_{e_1}]` после некоциклического твиста строго кососимметричен. -/
theorem deformed_comm_skew_01 :
    checkSkewBool
      (matComm
        (compressedL (deformClifford cubicTwist) ⟨0, by decide⟩)
        (compressedR (deformClifford cubicTwist) ⟨1, by decide⟩)) = true := by
  decide

/-- Тривиальная деформация `δ ≡ 1`. -/
def trivialTwist : SignCochain where
  val _ _ := 1
  pm_one _ _ := Or.inl rfl

theorem deformClifford_trivial (x y : BasisIdx) :
    (deformClifford trivialTwist).val x y = cliffordSign4.val x y := by
  simp [deformClifford, trivialTwist]

/-- Точный мост: `checkSymBool A = true` влечёт `IsSym14 A`. -/
theorem isSym14_of_checkSymBool {A : Mat14} (h : checkSymBool A = true) : IsSym14 A := by
  intro i j
  unfold checkSymBool at h
  rw [List.all_eq_true] at h
  have hi := h i (by simp)
  rw [List.all_eq_true] at hi
  have hij := hi j (by simp)
  exact beq_iff_eq.mp hij

/-- Точный мост: `checkSkewBool A = true` влечёт `IsSkew14 A`. -/
theorem isSkew14_of_checkSkewBool {A : Mat14} (h : checkSkewBool A = true) : IsSkew14 A := by
  intro i j
  unfold checkSkewBool at h
  rw [List.all_eq_true] at h
  have hi := h i (by simp)
  rw [List.all_eq_true] at hi
  have hij := hi j (by simp)
  exact beq_iff_eq.mp hij

/-- Точный мост: `checkAssocBool F = true` влечёт `IsAssociativeTwist F`. -/
theorem isAssociativeTwist_of_checkAssocBool {F : SignCochain}
    (h : checkAssocBool F = true) : IsAssociativeTwist F := by
  intro x y z
  unfold checkAssocBool at h
  rw [List.all_eq_true] at h
  have hx := h x (by simp)
  rw [List.all_eq_true] at hx
  have hy := hx y (by simp)
  rw [List.all_eq_true] at hy
  have hz := hy z (by simp)
  exact beq_iff_eq.mp hz

/-- Настоящая `Prop`-теорема ассоциативности эталона `Cl(4, 0)`. -/
theorem cliffordSign4_isAssociative : IsAssociativeTwist cliffordSign4 :=
  isAssociativeTwist_of_checkAssocBool cliffordSign4_assoc_bool

/-- Настоящая `Prop`-теорема: `deformClifford cubicTwist` не ассоциативен. -/
theorem deformed_not_isAssociative : ¬ IsAssociativeTwist (deformClifford cubicTwist) := by
  intro h
  have hw := h ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨4, by decide⟩
  rw [coboundary3_deformed_witness] at hw
  cases hw

/-- Настоящая `Prop`-теорема кососимметричности `[L_{e_0}, R_{e_1}]` после твиста. -/
theorem deformed_comm_isSkew_01 :
    IsSkew14
      (matComm
        (compressedL (deformClifford cubicTwist) ⟨0, by decide⟩)
        (compressedR (deformClifford cubicTwist) ⟨1, by decide⟩)) :=
  isSkew14_of_checkSkewBool deformed_comm_skew_01

/-- Знаковая замена базиса `s : Z_2^4 → {±1}` (`e_x ↦ s(x) e_x`). -/
structure BasisGauge where
  sign : BasisIdx → Int
  pm_one : ∀ x, sign x = 1 ∨ sign x = -1

/-- 2-кограница `∂s(x, y) = s(x) s(y) s(x ⊕ y)`. -/
def gaugeCoboundary (s : BasisGauge) : SignCochain where
  val x y := s.sign x * s.sign y * s.sign (xorIdx x y)
  pm_one x y := by
    rcases s.pm_one x with hx | hx <;>
    rcases s.pm_one y with hy | hy <;>
    rcases s.pm_one (xorIdx x y) with hxy | hxy <;>
    simp [hx, hy, hxy]

/-- Применение диагональной замены знаков базиса к 2-коцепи `F`. -/
def applyGauge (s : BasisGauge) (F : SignCochain) : SignCochain where
  val x y := F.val x y * (gaugeCoboundary s).val x y
  pm_one x y := by
    rcases F.pm_one x y with h1 | h1 <;>
    rcases (gaugeCoboundary s).pm_one x y with h2 | h2 <;>
    simp [h1, h2]

-- === PART 3 ===
/-- Квадрат знака `s(x) ∈ {±1}` равен `1`. -/
private theorem gauge_sq_one (s : BasisGauge) (x : BasisIdx) :
    s.sign x * s.sign x = 1 := by
  rcases s.pm_one x with h | h <;> simp [h]

/-- Ассоциативность `xorIdx` на `Fin 16`. -/
private theorem xorIdx_assoc (x y z : BasisIdx) :
    xorIdx (xorIdx x y) z = xorIdx x (xorIdx y z) := by
  revert x y z
  decide

/-- Алгебраическое сокращение восьми знаков в 3-когранице `∂(∂s) = 1`. -/
private theorem gaugeCoboundary_cocycle (s : BasisGauge) (x y z : BasisIdx) :
    coboundary3 (gaugeCoboundary s) x y z = 1 := by
  unfold coboundary3 gaugeCoboundary
  dsimp only
  rw [xorIdx_assoc x y z]
  have h1 := gauge_sq_one s x
  have h2 := gauge_sq_one s y
  have h3 := gauge_sq_one s z
  have h4 := gauge_sq_one s (xorIdx x y)
  have h5 := gauge_sq_one s (xorIdx y z)
  have h6 := gauge_sq_one s (xorIdx x (xorIdx y z))
  calc
    (s.sign x * s.sign y * s.sign (xorIdx x y)) *
      (s.sign (xorIdx x y) * s.sign z * s.sign (xorIdx x (xorIdx y z))) *
      (s.sign y * s.sign z * s.sign (xorIdx y z)) *
      (s.sign x * s.sign (xorIdx y z) * s.sign (xorIdx x (xorIdx y z)))
        = (s.sign x * s.sign x) *
          (s.sign y * s.sign y) *
          (s.sign z * s.sign z) *
          (s.sign (xorIdx x y) * s.sign (xorIdx x y)) *
          (s.sign (xorIdx y z) * s.sign (xorIdx y z)) *
          (s.sign (xorIdx x (xorIdx y z)) * s.sign (xorIdx x (xorIdx y z))) := by
          ac_rfl
    _ = 1 * 1 * 1 * 1 * 1 * 1 := by
          rw [h1, h2, h3, h4, h5, h6]
    _ = 1 := rfl

/-- Калибровочная инвариантность 3-кограницы ассоциатора `coboundary3`. -/
theorem coboundary3_applyGauge (s : BasisGauge) (F : SignCochain) (x y z : BasisIdx) :
    coboundary3 (applyGauge s F) x y z = coboundary3 F x y z := by
  unfold coboundary3 applyGauge
  dsimp only
  have hg := gaugeCoboundary_cocycle s x y z
  unfold coboundary3 at hg
  calc
    (F.val x y * (gaugeCoboundary s).val x y) *
      (F.val (xorIdx x y) z * (gaugeCoboundary s).val (xorIdx x y) z) *
      (F.val y z * (gaugeCoboundary s).val y z) *
      (F.val x (xorIdx y z) * (gaugeCoboundary s).val x (xorIdx y z))
        = (F.val x y * F.val (xorIdx x y) z * F.val y z * F.val x (xorIdx y z)) *
          ((gaugeCoboundary s).val x y * (gaugeCoboundary s).val (xorIdx x y) z *
           (gaugeCoboundary s).val y z * (gaugeCoboundary s).val x (xorIdx y z)) := by
          ac_rfl
    _ = (F.val x y * F.val (xorIdx x y) z * F.val y z * F.val x (xorIdx y z)) * 1 := by
          rw [hg]
    _ = F.val x y * F.val (xorIdx x y) z * F.val y z * F.val x (xorIdx y z) := by
          rw [Int.mul_one]

/-- Инвариантность ассоциативности твиста относительно `BasisGauge`. -/
theorem isAssociativeTwist_applyGauge_iff (s : BasisGauge) (F : SignCochain) :
    IsAssociativeTwist (applyGauge s F) ↔ IsAssociativeTwist F := by
  constructor <;> intro h x y z
  · rw [← coboundary3_applyGauge s F x y z]
    exact h x y z
  · rw [coboundary3_applyGauge s F x y z]
    exact h x y z

/-- Невырожденное семейство кубических деформаций `δ_{a,b,c}(x, y) = (-1)^{x_a y_b y_c}` (`b < c`). -/
def cubicBasis (a b c : Fin 4) : SignCochain where
  val x y :=
    if b.val < c.val &&
       ((x.val >>> a.val) &&& 1) = 1 &&
       ((y.val >>> b.val) &&& 1) = 1 &&
       ((y.val >>> c.val) &&& 1) = 1 then -1 else 1
  pm_one _ _ := by
    split <;> simp

/-- Развёртка матрицы `14 × 14` в целочисленный вектор длины `196`. -/
def flatten14 (A : Mat14) : List Int :=
  (List.finRange 14).flatMap fun i =>
    (List.finRange 14).map fun j => A i j

/-- Примитивизация целочисленного вектора делением на общий НОД. -/
def primitiveVec (v : List Int) : List Int :=
  let g : Nat := v.foldl (fun acc x => Nat.gcd acc x.natAbs) 0
  if g ≤ 1 then v else v.map (fun x => x / Int.ofNat g)

/-- Первый ненулевой индекс и значение в векторе. -/
def firstPivot : List Int → Option (Nat × Int)
  | [] => none
  | x :: xs =>
    if x != 0 then some (0, x)
    else (firstPivot xs).map fun (idx, val) => (idx + 1, val)

/-- Исключение ведущего столбца `pivot` из строки `v` с помощью базисной строки `b`. -/
def eliminateRow (pivot : Nat) (b v : List Int) : List Int :=
  match b[pivot]?, v[pivot]? with
  | some bp, some vp =>
    if bp == 0 || vp == 0 then v
    else primitiveVec (List.zipWith (fun bi vi => bp * vi - vp * bi) b v)
  | _, _ => v

/-- Добавление строки в ступенчатый базис (строка отбрасывается только при полном занулении). -/
def insertEchelon (basis : List (Nat × List Int)) (v : List Int) : List (Nat × List Int) :=
  let reduced := basis.foldl (fun cur (p, b) => eliminateRow p b cur) (primitiveVec v)
  match firstPivot reduced with
  | none => basis
  | some (p, _) => basis ++ [(p, reduced)]

/-- Построение ступенчатого базиса для списка матриц `14 × 14`. -/
def buildEchelon14 (mats : List Mat14) : List (Nat × List Int) :=
  mats.foldl (fun basis M => insertEchelon basis (flatten14 M)) []

/-- Точный ранг списка матриц `14 × 14` над `Q`. -/
def exactRank14 (mats : List Mat14) : Nat :=
  (buildEchelon14 mats).length

/-- Строгая проверка ступенчатой формы: длина `196`, ненулевой ведущий элемент,
    уникальные ведущие столбцы и нули под каждым ведущим элементом. -/
def isRowEchelonBasis : List (Nat × List Int) → Bool
  | [] => true
  | (p, b) :: rest =>
    let pivotOk := match b[p]? with
      | some bp => bp != 0
      | none => false
    let belowZero := rest.all fun (q, r) =>
      q != p && (match r[p]? with | some rp => rp == 0 | none => false)
    (b.length == 196) && pivotOk && belowZero && isRowEchelonBasis rest

/-- Слой из 8 сжатых генераторов `L_k, R_k` и 16 перекрёстных коммутаторов `[L_a, R_b]`. -/
def crossSeed24 (F : SignCochain) : List Mat14 :=
  let ls := (List.finRange 4).map (compressedL F)
  let rs := (List.finRange 4).map (compressedR F)
  let comms := (List.finRange 4).flatMap fun a =>
    (List.finRange 4).map fun b =>
      matComm (compressedL F a) (compressedR F b)
  ls ++ rs ++ comms

private def echelonClifford4 : List (Nat × List Int) :=
  buildEchelon14 (crossSeed24 cliffordSign4)

private def echelonDeformed4 : List (Nat × List Int) :=
  buildEchelon14 (crossSeed24 (deformClifford cubicTwist))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem echelon_pivots_valid :
    (isRowEchelonBasis echelonClifford4 &&
     isRowEchelonBasis echelonDeformed4) = true := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem rank_crossSeed24_differs :
    (echelonClifford4.length != echelonDeformed4.length) = true := by
  decide

-- === PART 4 ===
/-- Знаковая диагональ на 14-мерном рабочем пространстве `W`. -/
def workSign (s : BasisGauge) (i : WorkIdx) : Int :=
  s.sign (embedWork i)

/-- При замене знаков базиса `s` каждый матричный элемент `compressedL F k`
    умножается на `s(e_k) · s(embedWork j) · s(embedWork i)`. -/
theorem compressedL_applyGauge_entry (s : BasisGauge) (F : SignCochain)
    (k : Fin 4) (i j : WorkIdx) :
    compressedL (applyGauge s F) k i j =
      compressedL F k i j * (s.sign (genIdx k) * workSign s j * workSign s i) := by
  unfold compressedL applyGauge gaugeCoboundary workSign
  dsimp only
  split
  · rename_i h
    simp only [h]
  · simp

/-- Аналогичный закон диагонального сопряжения для `compressedR F k`. -/
theorem compressedR_applyGauge_entry (s : BasisGauge) (F : SignCochain)
    (k : Fin 4) (i j : WorkIdx) :
    compressedR (applyGauge s F) k i j =
      compressedR F k i j * (workSign s j * s.sign (genIdx k) * workSign s i) := by
  unfold compressedR applyGauge gaugeCoboundary workSign
  dsimp only
  split
  · rename_i h
    simp only [h]
  · simp


set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem cliffordSign4_cocycle_bool :
    ((List.finRange 16).all fun x =>
      (List.finRange 16).all fun y =>
        (List.finRange 16).all fun z =>
          coboundary3 cliffordSign4 x y z == 1) = true := by
  decide

private theorem cliffordSign4_cocycle (x y z : BasisIdx) :
    coboundary3 cliffordSign4 x y z = 1 := by
  have hx := List.all_eq_true.mp cliffordSign4_cocycle_bool x (List.mem_finRange x)
  have hy := List.all_eq_true.mp hx y (List.mem_finRange y)
  have hz := List.all_eq_true.mp hy z (List.mem_finRange z)
  exact beq_iff_eq.mp hz

/-- Недеформированный знак `cliffordSign4` — 2-коцикл, поэтому 3-кограница
    деформации `deformClifford D` совпадает с `coboundary3 D`. -/
theorem coboundary3_deformClifford (D : SignCochain) (x y z : BasisIdx) :
    coboundary3 (deformClifford D) x y z = coboundary3 D x y z := by
  have hc := cliffordSign4_cocycle x y z
  unfold coboundary3 deformClifford
  dsimp only
  unfold coboundary3 at hc
  calc
    (cliffordSign4.val x y * D.val x y) *
      (cliffordSign4.val (xorIdx x y) z * D.val (xorIdx x y) z) *
      (cliffordSign4.val y z * D.val y z) *
      (cliffordSign4.val x (xorIdx y z) * D.val x (xorIdx y z))
        = (cliffordSign4.val x y * cliffordSign4.val (xorIdx x y) z *
           cliffordSign4.val y z * cliffordSign4.val x (xorIdx y z)) *
          (D.val x y * D.val (xorIdx x y) z * D.val y z * D.val x (xorIdx y z)) := by
          ac_rfl
    _ = 1 * (D.val x y * D.val (xorIdx x y) z * D.val y z * D.val x (xorIdx y z)) := by
          rw [hc]
    _ = D.val x y * D.val (xorIdx x y) z * D.val y z * D.val x (xorIdx y z) := by
          rw [Int.one_mul]

/-- Все 24 тройки `(a, b, c)` с `b < c`. -/
def nonDegenerateCubicTriples : List (Fin 4 × Fin 4 × Fin 4) :=
  (List.finRange 4).flatMap fun a =>
    (List.finRange 4).flatMap fun b =>
      (List.finRange 4).filterMap fun c =>
        if b.val < c.val then some (a, b, c) else none

/-- Предикат попарной различности всех трёх индексов `(a, b, c)`. -/
def isDistinctTriple (t : Fin 4 × Fin 4 × Fin 4) : Bool :=
  t.1 != t.2.1 && t.1 != t.2.2 && t.2.1 != t.2.2

/-- Базисный вектор `2^i` в `Fin 16`. -/
def unitVec16 : Fin 4 → BasisIdx
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨4, by decide⟩
  | ⟨3, _⟩ => ⟨8, by decide⟩

/-- Канонический базисный пробник `(e_i, e_j, e_k)` с `j < k` (ровно 24 без дубликатов). -/
def tripleWitness (t : Fin 4 × Fin 4 × Fin 4) : BasisIdx × BasisIdx × BasisIdx :=
  (unitVec16 t.1, unitVec16 t.2.1, unitVec16 t.2.2)

/-- Пробный набор из 24 независимых базисных 3-тензоров `(e_i, e_j, e_k)` (`j < k`). -/
def probeTriples24 : List (BasisIdx × BasisIdx × BasisIdx) :=
  nonDegenerateCubicTriples.map tripleWitness

/-- Детектор неассоциативности по каноническому свидетелю `(e_a, e_b, e_c)`. -/
def isNonAssocOnWitness (t : Fin 4 × Fin 4 × Fin 4) : Bool :=
  let w := tripleWitness t
  coboundary3 (cubicBasis t.1 t.2.1 t.2.2) w.1 w.2.1 w.2.2 != 1

/-- След 3-кограницы деформации на 24 независимых пробниках в `F_2` (`true` при `-1`). -/
def defectSignatureF2 (t : Fin 4 × Fin 4 × Fin 4) : List Bool :=
  let D := cubicBasis t.1 t.2.1 t.2.2
  probeTriples24.map fun w =>
    coboundary3 D w.1 w.2.1 w.2.2 == -1

/-- Побитовый XOR двух векторов дефекта над `F_2`. -/
def xorVecF2 (u v : List Bool) : List Bool :=
  List.zipWith xor u v

/-- Упорядоченная вставка строки `(p, r)` по строгому возрастанию ведущего столбца `p`. -/
private def insertSortedPivot (p : Nat) (r : List Bool) :
    List (Nat × List Bool) → List (Nat × List Bool)
  | [] => [(p, r)]
  | (q, b) :: rest =>
    if p < q then
      (p, r) :: (q, b) :: rest
    else if p == q then
      (q, b) :: rest
    else
      (q, b) :: insertSortedPivot p r rest

/-- Добавление вектора в ступенчатый базис над `F_2` с сохранением порядка `p < q`. -/
def insertEchelonF2 (basis : List (Nat × List Bool)) (v : List Bool) :
    List (Nat × List Bool) :=
  let reduced := basis.foldl (fun cur (p, b) =>
    match cur[p]? with
    | some true => xorVecF2 cur b
    | _ => cur) v
  match reduced.findIdx? id with
  | none => basis
  | some p =>
    if p < reduced.length then insertSortedPivot p reduced basis else basis

/-- Построение ступенчатого `F_2`-базиса следов 3-кограницы семейства `cubicBasis`. -/
private def cubicDefectEchelonF2 : List (Nat × List Bool) :=
  nonDegenerateCubicTriples.foldl
    (fun basis t => insertEchelonF2 basis (defectSignatureF2 t)) []

/-- Строгая проверка `F_2`-ступенчатой формы: длина `24`, нули строго слева от `p`,
    ведущий `true` в позиции `p`, строго возрастающие `p < q` и нули под `p`. -/
def isRowEchelonF2 : List (Nat × List Bool) → Bool
  | [] => true
  | (p, b) :: rest =>
    let leftZero := (b.take p).all (fun x => !x)
    let pivotOk := match b[p]? with
      | some true => true
      | _ => false
    let belowZero := rest.all fun (q, r) =>
      (p < q) && (match r[p]? with | some false => true | _ => false)
    (b.length == 24) && leftZero && pivotOk && belowZero && isRowEchelonF2 rest

theorem nonDegenerateCubicTriples_card :
    nonDegenerateCubicTriples.length = 24 := by
  decide

theorem distinctCubicTriples_card :
    (nonDegenerateCubicTriples.filter isDistinctTriple).length = 12 := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem all_24_cubic_nonAssoc_on_witness :
    (nonDegenerateCubicTriples.all isNonAssocOnWitness) = true := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem cubicDefectEchelonF2_valid :
    isRowEchelonF2 cubicDefectEchelonF2 = true := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem cubicDefectRankF2_eq_24 :
    cubicDefectEchelonF2.length = 24 := by
  decide

-- === PART 5 ===
/-- Первичные термы без скалярного нуля:
    левое и правое стирание разделены, а перестановка скобок оставляет косой след. -/
inductive SkewTerm where
  | atom : SkewTerm
  | zeroL : SkewTerm
  | zeroR : SkewTerm
  | join : SkewTerm → SkewTerm → SkewTerm
  | skewRem : SkewTerm → SkewTerm → SkewTerm → SkewTerm
  deriving DecidableEq, Repr

/-- Направленный шаг переассоциации: `(a · b) · c` не стирается бесследно,
    а порождает косой остаток `skewRem a b c` рядом с `a · (b · c)`. -/
inductive ReassocStep : SkewTerm → SkewTerm → Prop where
  | shift (a b c : SkewTerm) :
      ReassocStep (.join (.join a b) c) (.join (.skewRem a b c) (.join a (.join b c)))

/-- Счётчик накопленных косых остатков в терме. -/
def skewCount : SkewTerm → Nat
  | .atom => 0
  | .zeroL => 0
  | .zeroR => 0
  | .join x y => skewCount x + skewCount y
  | .skewRem a b c => skewCount a + skewCount b + skewCount c + 1

/-- Левое и правое стирание не отождествляются. -/
theorem zeroL_ne_zeroR : SkewTerm.zeroL ≠ SkewTerm.zeroR := by
  intro h
  cases h

/-- Каждый шаг перестановки скобок строго увеличивает число косых остатков
    и потому необратим без нового следа. -/
theorem reassocStep_increases_skew {u v : SkewTerm} (h : ReassocStep u v) :
    skewCount u < skewCount v := by
  cases h with
  | shift a b c =>
    simp [skewCount]
    omega

-- === PART 6 ===
universe u

/-- Точная двухэлементная группа знаков `{+1, -1}` без лишних элементов из `Int`. -/
inductive UnitSign where
  | pos : UnitSign
  | neg : UnitSign
  deriving DecidableEq, Repr

/-- Перевод `UnitSign` в `Int` (`pos ↦ 1`, `neg ↦ -1`). -/
def UnitSign.toInt : UnitSign → Int
  | .pos => 1
  | .neg => -1

/-- Перевод значения `Int` в `UnitSign` (`1 ↦ pos`, иначе `neg`). -/
def UnitSign.ofInt (z : Int) : UnitSign :=
  if z = 1 then .pos else .neg

/-- Конечная 32-элементная оболочка знаковых базисных элементов `{±1} × Z_2^4`. -/
abbrev SignedBasis := UnitSign × BasisIdx

/-- Деформированное произведение на `{±1} × Z_2^4`, индуцированное 2-коцепью `F`. -/
def twistedBasisMul (F : SignCochain) (u v : SignedBasis) : SignedBasis :=
  (UnitSign.ofInt (u.1.toInt * v.1.toInt * F.val u.2 v.2), xorIdx u.2 v.2)

private theorem unitSign_ofInt_toInt {z : Int} (hz : z = 1 ∨ z = -1) :
    (UnitSign.ofInt z).toInt = z := by
  rcases hz with rfl | rfl <;> rfl

/-- Общий No-Go: если 2-коцепь `F` не удовлетворяет условию 2-коцикла (`¬ IsAssociativeTwist F`),
    не существует инъективного мультипликативного гомоморфизма из конечной 32-элементной
    магмы `(SignedBasis, twistedBasisMul F)` ни в какую ассоциативную структуру `(α, mul)`. -/
theorem no_injective_hom_into_associative_of_not_assoc
    {F : SignCochain} (hnot : ¬ IsAssociativeTwist F)
    {α : Type u} (mul : α → α → α)
    (hassoc : ∀ x y z : α, mul (mul x y) z = mul x (mul y z))
    (φ : SignedBasis → α)
    (hhom : ∀ u v : SignedBasis, φ (twistedBasisMul F u v) = mul (φ u) (φ v))
    (hinj : ∀ u v : SignedBasis, φ u = φ v → u = v) : False := by
  apply hnot
  intro x y z
  let ux : SignedBasis := (.pos, x)
  let uy : SignedBasis := (.pos, y)
  let uz : SignedBasis := (.pos, z)
  have hmul :
      mul (mul (φ ux) (φ uy)) (φ uz) = mul (φ ux) (mul (φ uy) (φ uz)) :=
    hassoc (φ ux) (φ uy) (φ uz)
  rw [← hhom ux uy, ← hhom (twistedBasisMul F ux uy) uz,
      ← hhom uy uz, ← hhom ux (twistedBasisMul F uy uz)] at hmul
  have heq :
      twistedBasisMul F (twistedBasisMul F ux uy) uz =
      twistedBasisMul F ux (twistedBasisMul F uy uz) :=
    hinj _ _ hmul
  have hsgn :
      (twistedBasisMul F (twistedBasisMul F ux uy) uz).1.toInt =
      (twistedBasisMul F ux (twistedBasisMul F uy uz)).1.toInt :=
    congrArg (fun p => p.1.toInt) heq
  have hL :
      (twistedBasisMul F (twistedBasisMul F ux uy) uz).1.toInt =
        F.val x y * F.val (xorIdx x y) z := by
    unfold twistedBasisMul
    dsimp only [ux, uy, uz]
    change (UnitSign.ofInt ((UnitSign.ofInt (1 * 1 * F.val x y)).toInt * 1 * F.val (xorIdx x y) z)).toInt =
      F.val x y * F.val (xorIdx x y) z
    have hxy : (UnitSign.ofInt (1 * 1 * F.val x y)).toInt = F.val x y := by
      rw [Int.one_mul, Int.one_mul]
      exact unitSign_ofInt_toInt (F.pm_one x y)
    rw [hxy, Int.mul_one]
    have hprod : F.val x y * F.val (xorIdx x y) z = 1 ∨
        F.val x y * F.val (xorIdx x y) z = -1 := by
      rcases F.pm_one x y with h1 | h1 <;>
      rcases F.pm_one (xorIdx x y) z with h2 | h2 <;>
      simp [h1, h2]
    exact unitSign_ofInt_toInt hprod
  have hR :
      (twistedBasisMul F ux (twistedBasisMul F uy uz)).1.toInt =
        F.val y z * F.val x (xorIdx y z) := by
    unfold twistedBasisMul
    dsimp only [ux, uy, uz]
    change (UnitSign.ofInt (1 * (UnitSign.ofInt (1 * 1 * F.val y z)).toInt * F.val x (xorIdx y z))).toInt =
      F.val y z * F.val x (xorIdx y z)
    have hyz : (UnitSign.ofInt (1 * 1 * F.val y z)).toInt = F.val y z := by
      rw [Int.one_mul, Int.one_mul]
      exact unitSign_ofInt_toInt (F.pm_one y z)
    rw [hyz, Int.one_mul]
    have hprod : F.val y z * F.val x (xorIdx y z) = 1 ∨
        F.val y z * F.val x (xorIdx y z) = -1 := by
      rcases F.pm_one y z with h1 | h1 <;>
      rcases F.pm_one x (xorIdx y z) with h2 | h2 <;>
      simp [h1, h2]
    exact unitSign_ofInt_toInt hprod
  rw [hL, hR] at hsgn
  unfold coboundary3
  have hsq :
      (F.val y z * F.val x (xorIdx y z)) * (F.val y z * F.val x (xorIdx y z)) = 1 := by
    rcases F.pm_one y z with h1 | h1 <;>
    rcases F.pm_one x (xorIdx y z) with h2 | h2 <;>
    simp [h1, h2]
  calc
    F.val x y * F.val (xorIdx x y) z * F.val y z * F.val x (xorIdx y z)
        = (F.val x y * F.val (xorIdx x y) z) * (F.val y z * F.val x (xorIdx y z)) :=
          Int.mul_assoc _ _ _
    _ = (F.val y z * F.val x (xorIdx y z)) * (F.val y z * F.val x (xorIdx y z)) := by
          rw [hsgn]
    _ = 1 := hsq

/-- Калибровочная устойчивость No-Go: барьер не устраняется никакой знаковой заменой
    базиса `applyGauge s`. -/
theorem no_injective_hom_gauge_invariant
    (s : BasisGauge) {F : SignCochain} (hnot : ¬ IsAssociativeTwist F)
    {α : Type u} (mul : α → α → α)
    (hassoc : ∀ x y z : α, mul (mul x y) z = mul x (mul y z))
    (φ : SignedBasis → α)
    (hhom : ∀ u v : SignedBasis,
      φ (twistedBasisMul (applyGauge s F) u v) = mul (φ u) (φ v))
    (hinj : ∀ u v : SignedBasis, φ u = φ v → u = v) : False := by
  have hnot' : ¬ IsAssociativeTwist (applyGauge s F) := by
    intro h
    exact hnot ((isAssociativeTwist_applyGauge_iff s F).mp h)
  exact no_injective_hom_into_associative_of_not_assoc hnot' mul hassoc φ hhom hinj

/-- Следствие для `deformClifford cubicTwist` (включая все его калибровочные образы). -/
theorem no_injective_hom_deformed_gauge
    (s : BasisGauge)
    {α : Type u} (mul : α → α → α)
    (hassoc : ∀ x y z : α, mul (mul x y) z = mul x (mul y z))
    (φ : SignedBasis → α)
    (hhom : ∀ u v : SignedBasis,
      φ (twistedBasisMul (applyGauge s (deformClifford cubicTwist)) u v) = mul (φ u) (φ v))
    (hinj : ∀ u v : SignedBasis, φ u = φ v → u = v) : False :=
  no_injective_hom_gauge_invariant s deformed_not_isAssociative mul hassoc φ hhom hinj

-- === PART 7 ===
/-- Если для тройки `(x, y, z)` значение 3-кограницы равно `-1`,
    то `F` не является ассоциативным твистом. -/
theorem not_isAssociativeTwist_of_coboundary3_neg
    {F : SignCochain} {x y z : BasisIdx}
    (hneg : coboundary3 F x y z = -1) : ¬ IsAssociativeTwist F := by
  intro hassoc
  have hone : coboundary3 F x y z = 1 := hassoc x y z
  rw [hneg] at hone
  cases hone

/-- Если `F` неассоциативна на тройке `(x, y, z)`, то ни один калибровочный образ
    `applyGauge s F` не вкладывается инъективно в ассоциативную операцию `(α, mul)`. -/
theorem no_injective_hom_of_coboundary3_neg
    (s : BasisGauge) {F : SignCochain} {x y z : BasisIdx}
    (hneg : coboundary3 F x y z = -1)
    {α : Type u} (mul : α → α → α)
    (hassoc : ∀ a b c : α, mul (mul a b) c = mul a (mul b c))
    (φ : SignedBasis → α)
    (hhom : ∀ u v : SignedBasis,
      φ (twistedBasisMul (applyGauge s F) u v) = mul (φ u) (φ v))
    (hinj : ∀ u v : SignedBasis, φ u = φ v → u = v) : False :=
  no_injective_hom_gauge_invariant s
    (not_isAssociativeTwist_of_coboundary3_neg hneg) mul hassoc φ hhom hinj

/-- Все 24 невырожденные кубические деформации `cubicBasis` вместе со всеми
    своими калибровочными образами не допускают инъективного гомоморфизма
    ни в какую ассоциативную структуру `(α, mul)`. -/
theorem no_injective_hom_all_24_cubic
    (t : Fin 4 × Fin 4 × Fin 4)
    (ht : t ∈ nonDegenerateCubicTriples)
    (s : BasisGauge)
    {α : Type u} (mul : α → α → α)
    (hassoc : ∀ a b c : α, mul (mul a b) c = mul a (mul b c))
    (φ : SignedBasis → α)
    (hhom : ∀ u v : SignedBasis,
      φ (twistedBasisMul (applyGauge s (deformClifford (cubicBasis t.1 t.2.1 t.2.2))) u v) =
        mul (φ u) (φ v))
    (hinj : ∀ u v : SignedBasis, φ u = φ v → u = v) : False := by
  let w : BasisIdx × BasisIdx × BasisIdx := tripleWitness t
  let F : SignCochain := cubicBasis t.1 t.2.1 t.2.2
  have hw_bool : isNonAssocOnWitness t = true :=
    List.all_eq_true.mp all_24_cubic_nonAssoc_on_witness t ht
  have hne : coboundary3 F w.1 w.2.1 w.2.2 ≠ 1 := by
    dsimp only [isNonAssocOnWitness] at hw_bool
    simpa [F, w, bne_iff_ne] using hw_bool
  have hpm : coboundary3 F w.1 w.2.1 w.2.2 = 1 ∨
      coboundary3 F w.1 w.2.1 w.2.2 = -1 := by
    unfold coboundary3
    rcases F.pm_one w.1 w.2.1 with h1 | h1 <;>
    rcases F.pm_one (xorIdx w.1 w.2.1) w.2.2 with h2 | h2 <;>
    rcases F.pm_one w.2.1 w.2.2 with h3 | h3 <;>
    rcases F.pm_one w.1 (xorIdx w.2.1 w.2.2) with h4 | h4 <;>
    simp [h1, h2, h3, h4]
  have hneg_cubic : coboundary3 F w.1 w.2.1 w.2.2 = -1 := by
    rcases hpm with h1 | h1
    · exact False.elim (hne h1)
    · exact h1
  have hneg : coboundary3 (deformClifford F) w.1 w.2.1 w.2.2 = -1 := by
    rw [coboundary3_deformClifford]
    exact hneg_cubic
  exact no_injective_hom_of_coboundary3_neg s hneg mul hassoc φ hhom hinj

-- === PART 8 ===
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem rank_crossSeed24_clifford4_eq_14 :
    echelonClifford4.length = 14 := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem rank_crossSeed24_deformed4_eq_17 :
    echelonDeformed4.length = 17 := by
  decide

-- === PART 9 ===
/-- Координата `col` целочисленного вектора (`0` за пределами длины). -/
def vecAt (v : List Int) (col : Nat) : Int :=
  match v[col]? with
  | some x => x
  | none => 0

/-- Целочисленная линейная комбинация строк базиса в координате `col`. -/
def linCombAt (coeffs : List Int) (basis : List (Nat × List Int)) (col : Nat) : Int :=
  match coeffs, basis with
  | c :: cs, (_, b) :: rest => c * vecAt b col + linCombAt cs rest col
  | _, _ => 0

private theorem linCombAt_zero_of_all_zero
    (coeffs : List Int) (basis : List (Nat × List Int)) (col : Nat)
    (hzero : ∀ entry ∈ basis, vecAt entry.2 col = 0) :
    linCombAt coeffs basis col = 0 := by
  induction coeffs generalizing basis with
  | nil =>
    simp [linCombAt]
  | cons c cs ih =>
    cases basis with
    | nil =>
      simp [linCombAt]
    | cons entry rest =>
      have hhead : vecAt entry.2 col = 0 := hzero entry (List.mem_cons_self ..)
      have htail : ∀ e ∈ rest, vecAt e.2 col = 0 :=
        fun e he => hzero e (List.mem_cons_of_mem entry he)
      simp [linCombAt, hhead, ih rest htail]

/-- Если `isRowEchelonBasis basis = true`, то единственная целочисленная линейная
    комбинация строк `basis`, равная нулю во всех координатах, имеет все коэффициенты `0`. -/
theorem isRowEchelonBasis_linearIndependent
    (basis : List (Nat × List Int)) (coeffs : List Int)
    (hlen : coeffs.length = basis.length)
    (hech : isRowEchelonBasis basis = true)
    (hcomb : ∀ col : Nat, linCombAt coeffs basis col = 0) :
    ∀ c ∈ coeffs, c = 0 := by
  induction basis generalizing coeffs with
  | nil =>
    cases coeffs with
    | nil =>
      intro c hc
      cases hc
    | cons _ _ =>
      cases hlen
  | cons entry rest ih =>
    rcases entry with ⟨p, b⟩
    cases coeffs with
    | nil =>
      cases hlen
    | cons c cs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [isRowEchelonBasis, Bool.and_eq_true] at hech
      rcases hech with ⟨⟨⟨_, hpivot⟩, hbelow⟩, hrest⟩
      have hbp_ne : vecAt b p ≠ 0 := by
        unfold vecAt
        cases hget : b[p]? with
        | none =>
          simp [hget] at hpivot
        | some bp =>
          simp only [hget, bne_iff_ne] at hpivot
          exact hpivot
      have hrest_zero : ∀ e ∈ rest, vecAt e.2 p = 0 := by
        intro e he
        have hall := List.all_eq_true.mp hbelow e he
        simp only [Bool.and_eq_true] at hall
        have hrp := hall.2
        unfold vecAt
        cases hget : e.2[p]? with
        | none =>
          simp [hget] at hrp
        | some rp =>
          simp only [hget, beq_iff_eq] at hrp
          exact hrp
      have hcol_p := hcomb p
      simp only [linCombAt, linCombAt_zero_of_all_zero cs rest p hrest_zero, Int.add_zero] at hcol_p
      have hc0 : c = 0 := by
        rcases Int.mul_eq_zero.mp hcol_p with h1 | h2
        · exact h1
        · exact False.elim (hbp_ne h2)
      have hcomb_rest : ∀ col : Nat, linCombAt cs rest col = 0 := by
        intro col
        have hc := hcomb col
        simp only [linCombAt, hc0, Int.zero_mul, Int.zero_add] at hc
        exact hc
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hc0
      · exact ih cs hlen hrest hcomb_rest x hxs

/-- Ступенчатый базис перекрёстного слоя для кубической деформации `cubicBasis a b c`. -/
def cubicCrossEchelon (t : Fin 4 × Fin 4 × Fin 4) : List (Nat × List Int) :=
  buildEchelon14 (crossSeed24 (deformClifford (cubicBasis t.1 t.2.1 t.2.2)))

/-- Ожидаемая длина ступенчатого базиса `crossSeed24` на тройке `(a, b, c)` с `b < c`:
    `17` при попарно различных индексах и `18` при `a = b ∨ a = c`. -/
def expectedCubicCrossRank (t : Fin 4 × Fin 4 × Fin 4) : Nat :=
  if isDistinctTriple t then 17 else 18

/-- Совместная проверка ступенчатой формы `isRowEchelonBasis` и длины `17` / `18`. -/
def checkCubicCrossCertified (t : Fin 4 × Fin 4 × Fin 4) : Bool :=
  let B := cubicCrossEchelon t
  isRowEchelonBasis B && (B.length == expectedCubicCrossRank t)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem dist_012 : checkCubicCrossCertified (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩) = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem dist_013 : checkCubicCrossCertified (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩) = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem dist_023 : checkCubicCrossCertified (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩) = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem dist_102 : checkCubicCrossCertified (⟨1, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩) = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem dist_103 : checkCubicCrossCertified (⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩) = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem dist_123 : checkCubicCrossCertified (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩) = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem dist_201 : checkCubicCrossCertified (⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩) = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem dist_203 : checkCubicCrossCertified (⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩) = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem dist_213 : checkCubicCrossCertified (⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩) = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem dist_301 : checkCubicCrossCertified (⟨3, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩) = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem dist_302 : checkCubicCrossCertified (⟨3, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩) = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem dist_312 : checkCubicCrossCertified (⟨3, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩) = true := by decide

theorem distinct_12_cubic_crossRank_certified_bool :
    ((nonDegenerateCubicTriples.filter isDistinctTriple).all
      checkCubicCrossCertified) = true := by
  have hlist :
      nonDegenerateCubicTriples.filter isDistinctTriple =
        [(⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩),
         (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩),
         (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩),
         (⟨1, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩),
         (⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩),
         (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩),
         (⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩),
         (⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩),
         (⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩),
         (⟨3, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩),
         (⟨3, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩),
         (⟨3, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩)] := by
    decide
  rw [hlist]
  simp only [List.all_cons, List.all_nil, Bool.and_true,
    dist_012, dist_013, dist_023, dist_102, dist_103, dist_123,
    dist_201, dist_203, dist_213, dist_301, dist_302, dist_312]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem rep_001 : checkCubicCrossCertified (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩) = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem rep_002 : checkCubicCrossCertified (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩) = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem rep_003 : checkCubicCrossCertified (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩) = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem rep_101 : checkCubicCrossCertified (⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩) = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem rep_112 : checkCubicCrossCertified (⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩) = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem rep_113 : checkCubicCrossCertified (⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩) = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem rep_202 : checkCubicCrossCertified (⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩) = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem rep_212 : checkCubicCrossCertified (⟨2, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩) = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem rep_223 : checkCubicCrossCertified (⟨2, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩) = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem rep_303 : checkCubicCrossCertified (⟨3, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩) = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem rep_313 : checkCubicCrossCertified (⟨3, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩) = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem rep_323 : checkCubicCrossCertified (⟨3, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩) = true := by decide

theorem repeated_12_cubic_crossRank_certified_bool :
    ((nonDegenerateCubicTriples.filter (fun t => !isDistinctTriple t)).all
      checkCubicCrossCertified) = true := by
  have hlist :
      nonDegenerateCubicTriples.filter (fun t => !isDistinctTriple t) =
        [(⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩),
         (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩),
         (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩),
         (⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩),
         (⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩),
         (⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩),
         (⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩),
         (⟨2, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩),
         (⟨2, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩),
         (⟨3, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩),
         (⟨3, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩),
         (⟨3, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩)] := by
    decide
  rw [hlist]
  simp only [List.all_cons, List.all_nil, Bool.and_true,
    rep_001, rep_002, rep_003, rep_101, rep_112, rep_113,
    rep_202, rep_212, rep_223, rep_303, rep_313, rep_323]


/-- Сертифицированная дихотомия для всех 24 троек `(a, b, c)` (`b < c`):
    построенный список `cubicCrossEchelon t` удовлетворяет `isRowEchelonBasis`
    (его строки линейно независимы по `isRowEchelonBasis_linearIndependent`),
    а значение `exactRank14` равно `17` при попарно различных индексах и `18` иначе. -/
theorem cubicCrossEchelon_certified (t : Fin 4 × Fin 4 × Fin 4)
    (ht : t ∈ nonDegenerateCubicTriples) :
    isRowEchelonBasis (cubicCrossEchelon t) = true ∧
    exactRank14 (crossSeed24 (deformClifford (cubicBasis t.1 t.2.1 t.2.2))) =
      if isDistinctTriple t then 17 else 18 := by
  have hcert : checkCubicCrossCertified t = true := by
    by_cases hd : isDistinctTriple t = true
    · have hmem : t ∈ nonDegenerateCubicTriples.filter isDistinctTriple :=
        List.mem_filter.mpr ⟨ht, hd⟩
      exact List.all_eq_true.mp distinct_12_cubic_crossRank_certified_bool t hmem
    · have hnd : (!isDistinctTriple t) = true := by
        cases h : isDistinctTriple t with
        | false => rfl
        | true => exact False.elim (hd h)
      have hmem : t ∈ nonDegenerateCubicTriples.filter (fun u => !isDistinctTriple u) :=
        List.mem_filter.mpr ⟨ht, hnd⟩
      exact List.all_eq_true.mp repeated_12_cubic_crossRank_certified_bool t hmem
  unfold checkCubicCrossCertified expectedCubicCrossRank at hcert
  simp only [Bool.and_eq_true, beq_iff_eq] at hcert
  exact hcert

inductive ParenIdx where
  | leaf : BasisIdx → ParenIdx
  | node : ParenIdx → ParenIdx → ParenIdx
  deriving DecidableEq, Repr

def ParenIdx.evalIdx : ParenIdx → BasisIdx
  | .leaf x => x
  | .node l r => xorIdx l.evalIdx r.evalIdx

def ParenIdx.evalSign (F : SignCochain) : ParenIdx → Int
  | .leaf _ => 1
  | .node l r =>
      l.evalSign F * r.evalSign F * F.val l.evalIdx r.evalIdx

theorem paren_reassoc_ratio_eq_coboundary3 (F : SignCochain) (x y z : BasisIdx) :
    (ParenIdx.node (.node (.leaf x) (.leaf y)) (.leaf z)).evalSign F *
      (ParenIdx.node (.leaf x) (.node (.leaf y) (.leaf z))).evalSign F =
      coboundary3 F x y z := by
  simp only [ParenIdx.evalSign, ParenIdx.evalIdx, coboundary3, Int.one_mul, Int.mul_one]
  ac_rfl

private theorem evalSign_pm_one (F : SignCochain) (t : ParenIdx) :
    t.evalSign F = 1 ∨ t.evalSign F = -1 := by
  induction t with
  | leaf _ =>
    exact Or.inl rfl
  | node l r ihl ihr =>
    simp only [ParenIdx.evalSign]
    rcases ihl with hl | hl <;>
    rcases ihr with hr | hr <;>
    rcases F.pm_one l.evalIdx r.evalIdx with hf | hf <;>
    simp [hl, hr, hf]

private theorem evalSign_sq_one (F : SignCochain) (t : ParenIdx) :
    t.evalSign F * t.evalSign F = 1 := by
  rcases evalSign_pm_one F t with h | h <;> simp [h]

def reassocDefectTree (F : SignCochain) (A B C : ParenIdx) : Int :=
  (ParenIdx.node (.node A B) C).evalSign F *
    (ParenIdx.node A (.node B C)).evalSign F

theorem reassocDefectTree_eq_coboundary3 (F : SignCochain) (A B C : ParenIdx) :
    reassocDefectTree F A B C = coboundary3 F A.evalIdx B.evalIdx C.evalIdx := by
  unfold reassocDefectTree
  simp only [ParenIdx.evalSign, ParenIdx.evalIdx, coboundary3]
  have hgroup :
      (A.evalSign F * B.evalSign F * F.val A.evalIdx B.evalIdx *
          C.evalSign F * F.val (xorIdx A.evalIdx B.evalIdx) C.evalIdx) *
        (A.evalSign F * (B.evalSign F * C.evalSign F * F.val B.evalIdx C.evalIdx) *
          F.val A.evalIdx (xorIdx B.evalIdx C.evalIdx)) =
      (A.evalSign F * A.evalSign F) *
        (B.evalSign F * B.evalSign F) *
        (C.evalSign F * C.evalSign F) *
        (F.val A.evalIdx B.evalIdx *
          F.val (xorIdx A.evalIdx B.evalIdx) C.evalIdx *
          F.val B.evalIdx C.evalIdx *
          F.val A.evalIdx (xorIdx B.evalIdx C.evalIdx)) := by
    ac_rfl
  rw [hgroup, evalSign_sq_one F A, evalSign_sq_one F B, evalSign_sq_one F C]
  simp only [Int.one_mul]

def reassocDefect (F : SignCochain) (x y z : BasisIdx) : Int :=
  (ParenIdx.node (.node (.leaf x) (.leaf y)) (.leaf z)).evalSign F *
    (ParenIdx.node (.leaf x) (.node (.leaf y) (.leaf z))).evalSign F

theorem reassocDefect_eq_coboundary3 (F : SignCochain) (x y z : BasisIdx) :
    reassocDefect F x y z = coboundary3 F x y z :=
  paren_reassoc_ratio_eq_coboundary3 F x y z

theorem exists_neg_reassocDefect_of_not_assoc
    {F : SignCochain} (hnot : ¬ IsAssociativeTwist F) :
    ∃ x y z : BasisIdx, reassocDefect F x y z = -1 := by
  by_cases h : ∃ x y z : BasisIdx, reassocDefect F x y z = -1
  · exact h
  · exfalso
    apply hnot
    intro x y z
    have hne : coboundary3 F x y z ≠ -1 := by
      intro hneg
      apply h
      refine ⟨x, y, z, ?_⟩
      rw [reassocDefect_eq_coboundary3]
      exact hneg
    unfold coboundary3 at hne ⊢
    rcases F.pm_one x y with h1 | h1 <;>
    rcases F.pm_one (xorIdx x y) z with h2 | h2 <;>
    rcases F.pm_one y z with h3 | h3 <;>
    rcases F.pm_one x (xorIdx y z) with h4 | h4 <;>
    simp_all

/-- Конструктивный No-Go для произвольных поддеревьев `A, B, C : ParenIdx`:
    если перестановка скобок `((A · B) · C) ↦ (A · (B · C))` даёт дефект `-1`,
    ни один калибровочный образ `applyGauge s F` не вкладывается инъективно
    в ассоциативную операцию `(α, mul)`. -/
theorem no_injective_hom_of_reassocDefectTree_neg
    (s : BasisGauge) {F : SignCochain} {A B C : ParenIdx}
    (hdef : reassocDefectTree F A B C = -1)
    {α : Type u} (mul : α → α → α)
    (hassoc : ∀ a b c : α, mul (mul a b) c = mul a (mul b c))
    (φ : SignedBasis → α)
    (hhom : ∀ u v : SignedBasis,
      φ (twistedBasisMul (applyGauge s F) u v) = mul (φ u) (φ v))
    (hinj : ∀ u v : SignedBasis, φ u = φ v → u = v) : False := by
  have hneg : coboundary3 F A.evalIdx B.evalIdx C.evalIdx = -1 := by
    rw [← reassocDefectTree_eq_coboundary3]
    exact hdef
  exact no_injective_hom_of_coboundary3_neg s hneg mul hassoc φ hhom hinj

def InRatSpan (basis : List (Nat × List Int)) (v : List Int) : Prop :=
  ∃ (s : Int) (coeffs : List Int),
    s ≠ 0 ∧
    coeffs.length = basis.length ∧
    ∀ col : Nat, s * vecAt v col = linCombAt coeffs basis col

private theorem linCombAt_zero_coeffs :
    ∀ (basis : List (Nat × List Int)) (col : Nat),
      linCombAt (List.replicate basis.length (0 : Int)) basis col = 0
  | [], _ => rfl
  | _ :: rest, col => by
    simp only [List.length_cons, List.replicate_succ, linCombAt, Int.zero_mul, Int.zero_add]
    exact linCombAt_zero_coeffs rest col

theorem zero_inRatSpan (basis : List (Nat × List Int)) (v : List Int)
    (hv : ∀ col : Nat, vecAt v col = 0) :
    InRatSpan basis v := by
  refine ⟨1, List.replicate basis.length 0, by decide, by simp, ?_⟩
  intro col
  rw [hv col, Int.mul_zero, linCombAt_zero_coeffs]

private theorem linCombAt_append_zeros :
    ∀ (coeffs : List Int) (basis extra : List (Nat × List Int)) (col : Nat),
      coeffs.length = basis.length →
      linCombAt (coeffs ++ List.replicate extra.length (0 : Int)) (basis ++ extra) col =
        linCombAt coeffs basis col
  | [], [], extra, col, _ => by
    simp only [List.nil_append]
    exact linCombAt_zero_coeffs extra col
  | [], _ :: _, _, _, hlen => by
    cases hlen
  | _ :: _, [], _, _, hlen => by
    cases hlen
  | _ :: cs, (_, _) :: rest, extra, col, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.cons_append, linCombAt]
    rw [linCombAt_append_zeros cs rest extra col hlen]

/-- Монотонность `InRatSpan` при дописывании новых строк справа (`basis ++ extra`),
    соответствующая шагу `basis ++ [(p, reduced)]` в `insertEchelon`. -/
theorem inRatSpan_append_right
    {basis extra : List (Nat × List Int)} {v : List Int}
    (hv : InRatSpan basis v) :
    InRatSpan (basis ++ extra) v := by
  rcases hv with ⟨s, coeffs, hs, hlen, hcomb⟩
  refine ⟨s, coeffs ++ List.replicate extra.length 0, hs, ?_, ?_⟩
  · simp [hlen]
  · intro col
    rw [linCombAt_append_zeros coeffs basis extra col hlen]
    exact hcomb col

/-- Каждая строка `entry` из `basis` принадлежит `InRatSpan basis` с масштабом `s = 1`. -/
theorem mem_inRatSpan :
    ∀ {basis : List (Nat × List Int)} {entry : Nat × List Int},
      entry ∈ basis → InRatSpan basis entry.2
  | [], _, hmem => by
    cases hmem
  | (_, _) :: rest, entry, hmem => by
    rcases List.mem_cons.mp hmem with rfl | htail
    · refine ⟨1, 1 :: List.replicate rest.length 0, by decide, by simp, ?_⟩
      intro col
      simp only [linCombAt, Int.one_mul, linCombAt_zero_coeffs, Int.add_zero]
    · rcases mem_inRatSpan htail with ⟨s, coeffs, hs, hlen, hcomb⟩
      refine ⟨s, 0 :: coeffs, hs, by simp [hlen], ?_⟩
      intro col
      simp only [linCombAt, Int.zero_mul, Int.zero_add]
      exact hcomb col

/-- Поэлементная целочисленная комбинация двух списков коэффициентов `a * c₁ + b * c₂`. -/
def combineCoeffs (a : Int) (c₁ : List Int) (b : Int) (c₂ : List Int) : List Int :=
  List.zipWith (fun x y => a * x + b * y) c₁ c₂

theorem combineCoeffs_length :
    ∀ (a : Int) (c₁ : List Int) (b : Int) (c₂ : List Int),
      c₁.length = c₂.length →
      (combineCoeffs a c₁ b c₂).length = c₁.length
  | _, [], _, [], _ => rfl
  | _, [], _, _ :: _, hlen => by cases hlen
  | _, _ :: _, _, [], hlen => by cases hlen
  | a, _ :: xs, b, _ :: ys, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [combineCoeffs, List.zipWith_cons_cons, List.length_cons]
    exact congrArg Nat.succ (combineCoeffs_length a xs b ys hlen)

theorem linCombAt_combineCoeffs :
    ∀ (a : Int) (c₁ : List Int) (b : Int) (c₂ : List Int)
      (basis : List (Nat × List Int)) (col : Nat),
      c₁.length = basis.length →
      c₂.length = basis.length →
      linCombAt (combineCoeffs a c₁ b c₂) basis col =
        a * linCombAt c₁ basis col + b * linCombAt c₂ basis col
  | _, [], _, [], [], _, _, _ => by
    simp [combineCoeffs, linCombAt]
  | _, [], _, _ :: _, [], _, _, h2 => by cases h2
  | _, _ :: _, _, [], [], _, h1, _ => by cases h1
  | _, _ :: _, _, _ :: _, [], _, h1, _ => by cases h1
  | _, [], _, [], _ :: _, _, h1, _ => by cases h1
  | _, [], _, _ :: _, _ :: _, _, h1, _ => by cases h1
  | _, _ :: _, _, [], _ :: _, _, _, h2 => by cases h2
  | a, x :: xs, b, y :: ys, (_, r) :: rest, col, h1, h2 => by
    simp only [List.length_cons, Nat.succ.injEq] at h1 h2
    have ih := linCombAt_combineCoeffs a xs b ys rest col h1 h2
    simp only [combineCoeffs, List.zipWith_cons_cons, linCombAt]
    simp only [combineCoeffs] at ih
    rw [ih, Int.add_mul, Int.mul_assoc a x (vecAt r col), Int.mul_assoc b y (vecAt r col),
      Int.mul_add a (x * vecAt r col) (linCombAt xs rest col),
      Int.mul_add b (y * vecAt r col) (linCombAt ys rest col)]
    ac_rfl

private theorem int_mul_ne_zero {a b : Int} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro hm
  rcases Int.mul_eq_zero.mp hm with h1 | h2
  · exact ha h1
  · exact hb h2

/-- Перенос `InRatSpan` при ненулевом масштабировании `k * vecAt u col = vecAt v col` (`k ≠ 0`). -/
theorem inRatSpan_of_rescale {basis : List (Nat × List Int)} {u v : List Int} {k : Int}
    (hk : k ≠ 0)
    (hscale : ∀ col : Nat, k * vecAt u col = vecAt v col)
    (hv : InRatSpan basis v) :
    InRatSpan basis u := by
  rcases hv with ⟨s, coeffs, hs, hlen, hcomb⟩
  refine ⟨s * k, coeffs, int_mul_ne_zero hs hk, hlen, ?_⟩
  intro col
  rw [Int.mul_assoc, hscale col]
  exact hcomb col

/-- Замкнутость `InRatSpan` относительно комбинации `α * vecAt v col + β * vecAt w col`
    при ненулевом множителе `α ≠ 0` (алгебраическая форма шага `eliminateRow`). -/
theorem inRatSpan_of_linComb {basis : List (Nat × List Int)} {u v w : List Int}
    {α β : Int} (_hα : α ≠ 0)
    (hrel : ∀ col : Nat, vecAt u col = α * vecAt v col + β * vecAt w col)
    (hv : InRatSpan basis v) (hw : InRatSpan basis w) :
    InRatSpan basis u := by
  rcases hv with ⟨sv, cv, hsv, hlenv, hcombv⟩
  rcases hw with ⟨sw, cw, hsw, hlenw, hcombw⟩
  have hlen_eq : cv.length = cw.length := hlenv.trans hlenw.symm
  refine ⟨sv * sw, combineCoeffs (sw * α) cv (sv * β) cw,
    int_mul_ne_zero hsv hsw, ?_, ?_⟩
  · rw [combineCoeffs_length _ _ _ _ hlen_eq, hlenv]
  · intro col
    rw [linCombAt_combineCoeffs (sw * α) cv (sv * β) cw basis col hlenv hlenw,
      hrel col, Int.mul_add, ← hcombv col, ← hcombw col]
    have hL : (sv * sw) * (α * vecAt v col) = (sw * α) * (sv * vecAt v col) := by ac_rfl
    have hR : (sv * sw) * (β * vecAt w col) = (sv * β) * (sw * vecAt w col) := by ac_rfl
    rw [hL, hR]

theorem primitiveVec_length (v : List Int) :
    (primitiveVec v).length = v.length := by
  unfold primitiveVec
  dsimp only
  split <;> simp

theorem eliminateRow_length (pivot : Nat) (b v : List Int)
    (hlen : b.length = v.length) :
    (eliminateRow pivot b v).length = v.length := by
  unfold eliminateRow
  cases b[pivot]? with
  | none => rfl
  | some bp =>
    cases v[pivot]? with
    | none => rfl
    | some vp =>
      dsimp only
      split
      · rfl
      · rw [primitiveVec_length, List.length_zipWith, hlen, Nat.min_self]

def AllLen (n : Nat) (basis : List (Nat × List Int)) : Prop :=
  ∀ entry ∈ basis, entry.2.length = n

private theorem foldl_eliminateRow_length (n : Nat) :
    ∀ (basis : List (Nat × List Int)) (cur : List Int),
      AllLen n basis →
      cur.length = n →
      (basis.foldl (fun acc (p, b) => eliminateRow p b acc) cur).length = n
  | [], cur, _, hcur => hcur
  | (p, b) :: rest, cur, hbasis, hcur => by
    have hb : b.length = n := hbasis (p, b) (List.mem_cons_self ..)
    have hrest : AllLen n rest :=
      fun e he => hbasis e (List.mem_cons_of_mem (p, b) he)
    have hstep : (eliminateRow p b cur).length = n := by
      rw [eliminateRow_length p b cur (hb.trans hcur.symm), hcur]
    exact foldl_eliminateRow_length n rest (eliminateRow p b cur) hrest hstep

theorem insertEchelon_allLen {n : Nat} {basis : List (Nat × List Int)} {v : List Int}
    (hbasis : AllLen n basis) (hv : v.length = n) :
    AllLen n (insertEchelon basis v) := by
  unfold insertEchelon
  dsimp only
  have hred :
      (basis.foldl (fun cur (p, b) => eliminateRow p b cur) (primitiveVec v)).length = n := by
    apply foldl_eliminateRow_length n basis (primitiveVec v) hbasis
    rw [primitiveVec_length, hv]
  cases firstPivot (basis.foldl (fun cur (p, b) => eliminateRow p b cur) (primitiveVec v)) with
  | none => exact hbasis
  | some p =>
    intro entry hmem
    rcases List.mem_append.mp hmem with hleft | hright
    · exact hbasis entry hleft
    · rw [List.mem_singleton.mp hright]
      exact hred

theorem flatten14_length (M : Mat14) : (flatten14 M).length = 196 := by
  unfold flatten14
  rw [List.length_flatMap]
  simp only [List.length_map, List.length_finRange]
  decide

private theorem foldl_insertEchelon_allLen (n : Nat) :
    ∀ (mats : List Mat14) (basis : List (Nat × List Int)),
      (∀ M ∈ mats, (flatten14 M).length = n) →
      AllLen n basis →
      AllLen n (mats.foldl (fun acc M => insertEchelon acc (flatten14 M)) basis)
  | [], basis, _, hbasis => hbasis
  | M :: rest, basis, hmats, hbasis => by
    have hM : (flatten14 M).length = n := hmats M (List.mem_cons_self ..)
    have hrest : ∀ N ∈ rest, (flatten14 N).length = n :=
      fun N hN => hmats N (List.mem_cons_of_mem M hN)
    have hnext : AllLen n (insertEchelon basis (flatten14 M)) :=
      insertEchelon_allLen hbasis hM
    exact foldl_insertEchelon_allLen n rest (insertEchelon basis (flatten14 M)) hrest hnext

theorem buildEchelon14_allLen (mats : List Mat14) :
    AllLen 196 (buildEchelon14 mats) := by
  unfold buildEchelon14
  apply foldl_insertEchelon_allLen 196 mats []
  · intro M _
    exact flatten14_length M
  · intro _ hmem
    cases hmem

theorem inRatSpan_insertEchelon {basis : List (Nat × List Int)} {v w : List Int}
    (hw : InRatSpan basis w) :
    InRatSpan (insertEchelon basis v) w := by
  unfold insertEchelon
  dsimp only
  cases firstPivot (basis.foldl (fun cur (p, b) => eliminateRow p b cur) (primitiveVec v)) with
  | none => exact hw
  | some _ => exact inRatSpan_append_right hw

private theorem inRatSpan_recover_from_elim {basis : List (Nat × List Int)} {u v w : List Int}
    {α β : Int} (hα : α ≠ 0)
    (hrel : ∀ col : Nat, vecAt u col = α * vecAt v col + β * vecAt w col)
    (hu : InRatSpan basis u) (hw : InRatSpan basis w) :
    InRatSpan basis v := by
  rcases hu with ⟨su, cu, hsu, hlenu, hcombu⟩
  rcases hw with ⟨sw, cw, hsw, hlenw, hcombw⟩
  have hlen_eq : cu.length = cw.length := hlenu.trans hlenw.symm
  refine ⟨su * sw * α, combineCoeffs sw cu (-(su * β)) cw,
    int_mul_ne_zero (int_mul_ne_zero hsu hsw) hα, ?_, ?_⟩
  · rw [combineCoeffs_length _ _ _ _ hlen_eq, hlenu]
  · intro col
    rw [linCombAt_combineCoeffs sw cu (-(su * β)) cw basis col hlenu hlenw,
      ← hcombu col, ← hcombw col, hrel col]
    rw [Int.mul_add su (α * vecAt v col) (β * vecAt w col),
      Int.mul_add sw (su * (α * vecAt v col)) (su * (β * vecAt w col))]
    have h1 : sw * (su * (α * vecAt v col)) = (su * sw * α) * vecAt v col := by ac_rfl
    have h2 : sw * (su * (β * vecAt w col)) + (-(su * β)) * (sw * vecAt w col) = 0 := by
      have ha : sw * (su * (β * vecAt w col)) = (su * β) * (sw * vecAt w col) := by ac_rfl
      rw [ha, Int.neg_mul, ← Int.sub_eq_add_neg, Int.sub_self]
    rw [h1, Int.add_assoc, h2, Int.add_zero]

private theorem vecAt_eq_zero_of_firstPivot_none :
    ∀ (v : List Int), firstPivot v = none → ∀ col : Nat, vecAt v col = 0
  | [], _, _ => by
    simp [vecAt]
  | x :: xs, hfp, col => by
    unfold firstPivot at hfp
    cases hx : (x != 0) with
    | true =>
      simp [hx] at hfp
    | false =>
      simp only [hx, Bool.false_eq_true, ↓reduceIte, Option.map_eq_none_iff] at hfp
      have hx0 : x = 0 := by
        cases h : (x == 0) with
        | true => exact beq_iff_eq.mp h
        | false =>
          have hne : (x != 0) = true := by simp [bne, h]
          rw [hx] at hne
          cases hne
      cases col with
      | zero =>
        simp [vecAt, hx0]
      | succ k =>
        simpa [vecAt] using vecAt_eq_zero_of_firstPivot_none xs hfp k

private def listGcdFrom (acc : Nat) : List Int → Nat
  | [] => acc
  | x :: xs => listGcdFrom (Nat.gcd acc x.natAbs) xs

private theorem listGcdFrom_eq_foldl (acc : Nat) (v : List Int) :
    v.foldl (fun a x => Nat.gcd a x.natAbs) acc = listGcdFrom acc v := by
  induction v generalizing acc with
  | nil => rfl
  | cons x xs ih => exact ih (Nat.gcd acc x.natAbs)

private theorem listGcdFrom_dvd_acc (acc : Nat) (v : List Int) :
    listGcdFrom acc v ∣ acc := by
  induction v generalizing acc with
  | nil => exact Nat.dvd_refl acc
  | cons x xs ih =>
    exact Nat.dvd_trans (ih (Nat.gcd acc x.natAbs)) (Nat.gcd_dvd_left acc x.natAbs)

private theorem listGcdFrom_dvd_mem (acc : Nat) (v : List Int) {x : Int} (hx : x ∈ v) :
    listGcdFrom acc v ∣ x.natAbs := by
  induction v generalizing acc with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hys
    · exact Nat.dvd_trans (listGcdFrom_dvd_acc (Nat.gcd acc x.natAbs) ys)
        (Nat.gcd_dvd_right acc x.natAbs)
    · exact ih (Nat.gcd acc y.natAbs) hys

private theorem primitiveVec_scale_vecAt (v : List Int) :
    ∃ k : Int, k ≠ 0 ∧ ∀ col : Nat, k * vecAt (primitiveVec v) col = vecAt v col := by
  unfold primitiveVec
  dsimp only
  let g : Nat := v.foldl (fun acc x => Nat.gcd acc x.natAbs) 0
  change ∃ k : Int, k ≠ 0 ∧
    ∀ col : Nat, k * vecAt (if g ≤ 1 then v else v.map (fun x => x / Int.ofNat g)) col = vecAt v col
  by_cases hg : g ≤ 1
  · refine ⟨1, by decide, ?_⟩
    intro col
    simp [hg]
  · have hg_ne : Int.ofNat g ≠ 0 := by
      intro h0
      have : g = 0 := Int.ofNat.inj h0
      omega
    refine ⟨Int.ofNat g, hg_ne, ?_⟩
    intro col
    simp only [hg, ↓reduceIte, vecAt, List.getElem?_map]
    cases hget : v[col]? with
    | none =>
      simp
    | some x =>
      have hmem : x ∈ v := List.mem_of_getElem? hget
      have hdvd_nat : g ∣ x.natAbs := by
        have h := listGcdFrom_dvd_mem 0 v hmem
        rwa [← listGcdFrom_eq_foldl 0 v] at h
      have hdvd : Int.ofNat g ∣ x := Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr hdvd_nat)

      simpa using Int.mul_ediv_cancel' hdvd

private theorem inRatSpan_primitiveVec_iff {basis : List (Nat × List Int)} {v : List Int} :
    InRatSpan basis (primitiveVec v) ↔ InRatSpan basis v := by
  rcases primitiveVec_scale_vecAt v with ⟨k, hk, hscale⟩
  constructor
  · intro hp
    exact inRatSpan_of_linComb (α := k) (β := 0) hk
      (fun col => by rw [← hscale col, Int.zero_mul, Int.add_zero]) hp hp
  · exact inRatSpan_of_rescale hk hscale
private theorem vecAt_zipWith_linear (α β : Int) :
    ∀ (b v : List Int) (col : Nat),
      b.length = v.length →
      vecAt (List.zipWith (fun bi vi => α * vi + β * bi) b v) col =
        α * vecAt v col + β * vecAt b col
  | [], [], _, _ => by
    simp [vecAt]
  | [], _ :: _, _, hlen => by cases hlen
  | _ :: _, [], _, hlen => by cases hlen
  | _ :: _, _ :: _, 0, _ => by
    simp [vecAt]
  | _ :: bs, _ :: vs, k + 1, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simpa [vecAt] using vecAt_zipWith_linear α β bs vs k hlen

private theorem inRatSpan_recover_from_elimRow
    {target : List (Nat × List Int)} {p : Nat} {b cur : List Int}
    (hlen : b.length = cur.length)
    (hb : InRatSpan target b)
    (hnext : InRatSpan target (eliminateRow p b cur)) :
    InRatSpan target cur := by
  unfold eliminateRow at hnext
  cases hbp : b[p]? with
  | none =>
    simp only [hbp] at hnext
    exact hnext
  | some bp =>
    cases hvp : cur[p]? with
    | none =>
      simp only [hbp, hvp] at hnext
      exact hnext
    | some vp =>
      simp only [hbp, hvp] at hnext
      by_cases hzero : (bp == 0 || vp == 0) = true
      · simp only [hzero, ↓reduceIte] at hnext
        exact hnext
      · simp only [hzero, Bool.false_eq_true, ↓reduceIte] at hnext
        have hbp_ne : bp ≠ 0 := by
          intro h0
          have : (bp == 0 || vp == 0) = true := by simp [h0]
          exact hzero this
        have hprim :
            InRatSpan target (List.zipWith (fun bi vi => bp * vi - vp * bi) b cur) :=
          inRatSpan_primitiveVec_iff.mp hnext
        have hrel :
            ∀ col : Nat,
              vecAt (List.zipWith (fun bi vi => bp * vi - vp * bi) b cur) col =
                bp * vecAt cur col + (-vp) * vecAt b col := by
          intro col
          have hz :
              List.zipWith (fun bi vi => bp * vi - vp * bi) b cur =
                List.zipWith (fun bi vi => bp * vi + (-vp) * bi) b cur := by
            congr 1
            funext bi vi
            rw [Int.sub_eq_add_neg, Int.neg_mul]
          rw [hz]
          exact vecAt_zipWith_linear bp (-vp) b cur col hlen
        exact inRatSpan_recover_from_elim hbp_ne hrel hprim hb

private theorem inRatSpan_recover_from_foldl {n : Nat} {target : List (Nat × List Int)} :
    ∀ (rest : List (Nat × List Int)) (cur : List Int),
      AllLen n rest →
      cur.length = n →
      (∀ entry ∈ rest, InRatSpan target entry.2) →
      InRatSpan target (rest.foldl (fun acc (p, b) => eliminateRow p b acc) cur) →
      InRatSpan target cur
  | [], _, _, _, _, hfin => hfin
  | (p, b) :: tail, cur, hlen_rest, hcur_len, hsub, hfin => by
    have hb_len : b.length = n := hlen_rest (p, b) (List.mem_cons_self ..)
    have htail_len : AllLen n tail :=
      fun e he => hlen_rest e (List.mem_cons_of_mem (p, b) he)
    have htail_sub : ∀ e ∈ tail, InRatSpan target e.2 :=
      fun e he => hsub e (List.mem_cons_of_mem (p, b) he)
    have hstep_len : (eliminateRow p b cur).length = n := by
      rw [eliminateRow_length p b cur (hb_len.trans hcur_len.symm), hcur_len]
    have hstep_in : InRatSpan target (eliminateRow p b cur) :=
      inRatSpan_recover_from_foldl tail (eliminateRow p b cur) htail_len hstep_len htail_sub hfin
    exact inRatSpan_recover_from_elimRow (hb_len.trans hcur_len.symm)
      (hsub (p, b) (List.mem_cons_self ..)) hstep_in

/-- Входная строка `v` длины `n` всегда принадлежит рациональной оболочке `insertEchelon basis v`. -/
theorem self_inRatSpan_insertEchelon {n : Nat} {basis : List (Nat × List Int)} {v : List Int}
    (hbasis : AllLen n basis) (hv : v.length = n) :
    InRatSpan (insertEchelon basis v) v := by
  have hred_in :
      InRatSpan (insertEchelon basis v)
        (basis.foldl (fun cur (p, b) => eliminateRow p b cur) (primitiveVec v)) := by
    unfold insertEchelon
    dsimp only
    cases hfp : firstPivot
        (basis.foldl (fun cur (p, b) => eliminateRow p b cur) (primitiveVec v)) with
    | none =>
      exact zero_inRatSpan basis _ (vecAt_eq_zero_of_firstPivot_none _ hfp)
    | some p =>
      exact mem_inRatSpan (entry := (p.1, _))
        (List.mem_append_right basis (List.mem_singleton_self _))
  have hsub : ∀ entry ∈ basis, InRatSpan (insertEchelon basis v) entry.2 :=
    fun entry hmem => inRatSpan_insertEchelon (mem_inRatSpan hmem)
  have hprim_len : (primitiveVec v).length = n := by
    rw [primitiveVec_length, hv]
  have hprim_in : InRatSpan (insertEchelon basis v) (primitiveVec v) :=
    inRatSpan_recover_from_foldl basis (primitiveVec v) hbasis hprim_len hsub hred_in
  exact inRatSpan_primitiveVec_iff.mp hprim_in

private theorem inRatSpan_foldl_insertEchelon {w : List Int} :
    ∀ (mats : List Mat14) (basis : List (Nat × List Int)),
      InRatSpan basis w →
      InRatSpan (mats.foldl (fun acc X => insertEchelon acc (flatten14 X)) basis) w
  | [], _, hw => hw
  | X :: rest, basis, hw =>
    inRatSpan_foldl_insertEchelon rest (insertEchelon basis (flatten14 X))
      (inRatSpan_insertEchelon hw)

private theorem foldl_insertEchelon_preserves_span (n : Nat) :
    ∀ (mats : List Mat14) (basis : List (Nat × List Int)),
      (∀ M ∈ mats, (flatten14 M).length = n) →
      AllLen n basis →
      ∀ M ∈ mats,
        InRatSpan (mats.foldl (fun acc X => insertEchelon acc (flatten14 X)) basis) (flatten14 M)
  | [], _, _, _, _, hmem => by
    cases hmem
  | head :: tail, basis, hmats, hbasis, M, hmem => by
    have hhead_len : (flatten14 head).length = n := hmats head (List.mem_cons_self ..)
    have htail_len : ∀ X ∈ tail, (flatten14 X).length = n :=
      fun X hX => hmats X (List.mem_cons_of_mem head hX)
    have hnext_all : AllLen n (insertEchelon basis (flatten14 head)) :=
      insertEchelon_allLen hbasis hhead_len
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact inRatSpan_foldl_insertEchelon tail (insertEchelon basis (flatten14 M))
        (self_inRatSpan_insertEchelon hbasis hhead_len)
    · exact foldl_insertEchelon_preserves_span n tail
        (insertEchelon basis (flatten14 head)) htail_len hnext_all M htail

/-- Каждая входная матрица `M ∈ mats` (в развёртке `flatten14 M`) принадлежит
    рациональной линейной оболочке базиса `buildEchelon14 mats`. -/
theorem mem_buildEchelon14_inRatSpan (mats : List Mat14) {M : Mat14} (hM : M ∈ mats) :
    InRatSpan (buildEchelon14 mats) (flatten14 M) := by
  unfold buildEchelon14
  apply foldl_insertEchelon_preserves_span 196 mats []
  · intro X _
    exact flatten14_length X
  · intro _ hmem
    cases hmem
  · exact hM

private theorem inRatSpan_elimRow_forward
    {target : List (Nat × List Int)} {p : Nat} {b cur : List Int}
    (hlen : b.length = cur.length)
    (hb : InRatSpan target b)
    (hcur : InRatSpan target cur) :
    InRatSpan target (eliminateRow p b cur) := by
  unfold eliminateRow
  cases hbp : b[p]? with
  | none =>
    exact hcur
  | some bp =>
    cases hvp : cur[p]? with
    | none =>
      exact hcur
    | some vp =>
      dsimp only
      by_cases hzero : (bp == 0 || vp == 0) = true
      · simp only [hzero, ↓reduceIte]
        exact hcur
      · simp only [hzero, Bool.false_eq_true, ↓reduceIte]
        have hbp_ne : bp ≠ 0 := by
          intro h0
          have : (bp == 0 || vp == 0) = true := by simp [h0]
          exact hzero this
        have hrel :
            ∀ col : Nat,
              vecAt (List.zipWith (fun bi vi => bp * vi - vp * bi) b cur) col =
                bp * vecAt cur col + (-vp) * vecAt b col := by
          intro col
          have hz :
              List.zipWith (fun bi vi => bp * vi - vp * bi) b cur =
                List.zipWith (fun bi vi => bp * vi + (-vp) * bi) b cur := by
            congr 1
            funext bi vi
            rw [Int.sub_eq_add_neg, Int.neg_mul]
          rw [hz]
          exact vecAt_zipWith_linear bp (-vp) b cur col hlen
        have hcomb :
            InRatSpan target (List.zipWith (fun bi vi => bp * vi - vp * bi) b cur) :=
          inRatSpan_of_linComb hbp_ne hrel hcur hb
        exact inRatSpan_primitiveVec_iff.mpr hcomb

private theorem inRatSpan_foldl_elimRow_forward {n : Nat} {target : List (Nat × List Int)} :
    ∀ (rest : List (Nat × List Int)) (cur : List Int),
      AllLen n rest →
      cur.length = n →
      (∀ entry ∈ rest, InRatSpan target entry.2) →
      InRatSpan target cur →
      InRatSpan target (rest.foldl (fun acc (p, b) => eliminateRow p b acc) cur)
  | [], _, _, _, _, hcur => hcur
  | (p, b) :: tail, cur, hlen_rest, hcur_len, hsub, hcur => by
    have hb_len : b.length = n := hlen_rest (p, b) (List.mem_cons_self ..)
    have htail_len : AllLen n tail :=
      fun e he => hlen_rest e (List.mem_cons_of_mem (p, b) he)
    have htail_sub : ∀ e ∈ tail, InRatSpan target e.2 :=
      fun e he => hsub e (List.mem_cons_of_mem (p, b) he)
    have hstep_len : (eliminateRow p b cur).length = n := by
      rw [eliminateRow_length p b cur (hb_len.trans hcur_len.symm), hcur_len]
    have hstep_in : InRatSpan target (eliminateRow p b cur) :=
      inRatSpan_elimRow_forward (hb_len.trans hcur_len.symm)
        (hsub (p, b) (List.mem_cons_self ..)) hcur
    exact inRatSpan_foldl_elimRow_forward tail (eliminateRow p b cur)
      htail_len hstep_len htail_sub hstep_in

private theorem insertEchelon_entries_inRatSpan {n : Nat} {target basis : List (Nat × List Int)}
    {v : List Int}
    (hbasis_len : AllLen n basis)
    (hv_len : v.length = n)
    (hbasis_sub : ∀ entry ∈ basis, InRatSpan target entry.2)
    (hv_in : InRatSpan target v) :
    ∀ entry ∈ insertEchelon basis v, InRatSpan target entry.2 := by
  have hprim_len : (primitiveVec v).length = n := by
    rw [primitiveVec_length, hv_len]
  have hprim_in : InRatSpan target (primitiveVec v) :=
    inRatSpan_primitiveVec_iff.mpr hv_in
  have hred_in :
      InRatSpan target
        (basis.foldl (fun cur (p, b) => eliminateRow p b cur) (primitiveVec v)) :=
    inRatSpan_foldl_elimRow_forward basis (primitiveVec v)
      hbasis_len hprim_len hbasis_sub hprim_in
  unfold insertEchelon
  dsimp only
  cases firstPivot
      (basis.foldl (fun cur (p, b) => eliminateRow p b cur) (primitiveVec v)) with
  | none =>
    exact hbasis_sub
  | some _ =>
    intro entry hmem
    rcases List.mem_append.mp hmem with hleft | hright
    · exact hbasis_sub entry hleft
    · rw [List.mem_singleton.mp hright]
      exact hred_in

private theorem foldl_insertEchelon_entries_inRatSpan (n : Nat) {target : List (Nat × List Int)} :
    ∀ (mats : List Mat14) (basis : List (Nat × List Int)),
      (∀ M ∈ mats, (flatten14 M).length = n) →
      (∀ M ∈ mats, InRatSpan target (flatten14 M)) →
      AllLen n basis →
      (∀ entry ∈ basis, InRatSpan target entry.2) →
      ∀ entry ∈ mats.foldl (fun acc X => insertEchelon acc (flatten14 X)) basis,
        InRatSpan target entry.2
  | [], _, _, _, _, hbasis_sub => hbasis_sub
  | head :: tail, basis, hmats_len, hmats_in, hbasis_len, hbasis_sub => by
    have hhead_len : (flatten14 head).length = n := hmats_len head (List.mem_cons_self ..)
    have hhead_in : InRatSpan target (flatten14 head) := hmats_in head (List.mem_cons_self ..)
    have htail_len : ∀ X ∈ tail, (flatten14 X).length = n :=
      fun X hX => hmats_len X (List.mem_cons_of_mem head hX)
    have htail_in : ∀ X ∈ tail, InRatSpan target (flatten14 X) :=
      fun X hX => hmats_in X (List.mem_cons_of_mem head hX)
    have hnext_len : AllLen n (insertEchelon basis (flatten14 head)) :=
      insertEchelon_allLen hbasis_len hhead_len
    have hnext_sub : ∀ entry ∈ insertEchelon basis (flatten14 head), InRatSpan target entry.2 :=
      insertEchelon_entries_inRatSpan hbasis_len hhead_len hbasis_sub hhead_in
    exact foldl_insertEchelon_entries_inRatSpan n tail
      (insertEchelon basis (flatten14 head)) htail_len htail_in hnext_len hnext_sub

/-- Исходный список матриц `mats`, представленный в формате строк `(0, flatten14 M)`. -/
def matRows14 (mats : List Mat14) : List (Nat × List Int) :=
  mats.map (fun M => (0, flatten14 M))

/-- Обратное включение: каждая строка `entry ∈ buildEchelon14 mats` лежит в рациональной
    линейной оболочке исходных матриц `matRows14 mats`. -/
theorem buildEchelon14_entry_inRatSpan (mats : List Mat14)
    {entry : Nat × List Int} (hentry : entry ∈ buildEchelon14 mats) :
    InRatSpan (matRows14 mats) entry.2 := by
  unfold buildEchelon14 at hentry
  apply foldl_insertEchelon_entries_inRatSpan 196 mats []
  · intro M _
    exact flatten14_length M
  · intro M hM
    exact mem_inRatSpan (entry := (0, flatten14 M))
      (List.mem_map_of_mem (f := fun X => (0, flatten14 X)) hM)
  · intro _ hmem
    cases hmem
  · intro _ hmem
    cases hmem
  · exact hentry

private theorem linComb_inRatSpan (dst : List (Nat × List Int)) :
    ∀ (src : List (Nat × List Int)) (coeffs : List Int),
      coeffs.length = src.length →
      (∀ entry ∈ src, InRatSpan dst entry.2) →
      ∃ (su : Int) (cu : List Int),
        su ≠ 0 ∧
        cu.length = dst.length ∧
        ∀ col : Nat, su * linCombAt coeffs src col = linCombAt cu dst col
  | [], [], _, _ =>
    ⟨1, List.replicate dst.length 0, by decide, by simp, fun col => by
      simp only [linCombAt, Int.mul_zero, linCombAt_zero_coeffs]⟩
  | [], _ :: _, hlen, _ => by cases hlen
  | _ :: _, [], hlen, _ => by cases hlen
  | (_p, r) :: rest, c :: cs, hlen, hsub => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    rcases hsub (_p, r) (List.mem_cons_self ..) with ⟨sr, cr, hsr, hlenr, hcombr⟩
    have hrest_sub : ∀ e ∈ rest, InRatSpan dst e.2 :=
      fun e he => hsub e (List.mem_cons_of_mem (_p, r) he)
    rcases linComb_inRatSpan dst rest cs hlen hrest_sub with ⟨st, ct, hst, hlent, hcombt⟩
    refine ⟨sr * st, combineCoeffs (st * c) cr sr ct,
      int_mul_ne_zero hsr hst, ?_, ?_⟩
    · rw [combineCoeffs_length _ _ _ _ (hlenr.trans hlent.symm), hlenr]
    · intro col
      simp only [linCombAt]
      rw [linCombAt_combineCoeffs (st * c) cr sr ct dst col hlenr hlent,
        Int.mul_add, ← hcombr col, ← hcombt col]
      have hL : (sr * st) * (c * vecAt r col) = (st * c) * (sr * vecAt r col) := by ac_rfl
      have hR : (sr * st) * linCombAt cs rest col = sr * (st * linCombAt cs rest col) := by ac_rfl
      rw [hL, hR]

private theorem inRatSpan_trans {src dst : List (Nat × List Int)} {w : List Int}
    (hsub : ∀ entry ∈ src, InRatSpan dst entry.2)
    (hw : InRatSpan src w) :
    InRatSpan dst w := by
  rcases hw with ⟨s, coeffs, hs, hlen, hcomb⟩
  rcases linComb_inRatSpan dst src coeffs hlen hsub with ⟨su, cu, hsu, hlencu, hcombu⟩
  refine ⟨su * s, cu, int_mul_ne_zero hsu hs, hlencu, ?_⟩
  intro col
  rw [Int.mul_assoc, hcomb col, hcombu col]

/-- Двусторонняя эквивалентность рациональных линейных оболочек:
    произвольный вектор `w : List Int` принадлежит оболочке `buildEchelon14 mats`
    тогда и только тогда, когда он принадлежит оболочке исходных матриц `matRows14 mats`. -/
theorem buildEchelon14_span_iff (mats : List Mat14) (w : List Int) :
    InRatSpan (buildEchelon14 mats) w ↔ InRatSpan (matRows14 mats) w := by
  constructor
  · exact inRatSpan_trans (fun _ hentry => buildEchelon14_entry_inRatSpan mats hentry)
  · apply inRatSpan_trans
    intro entry hentry
    unfold matRows14 at hentry
    rcases List.mem_map.mp hentry with ⟨M, hM, rfl⟩
    exact mem_buildEchelon14_inRatSpan mats hM

/-- Предикат того, что `basis` является рациональным базисом для пространства строк,
    порождённого матрицами `mats`: все строки имеют длину `196`, рациональная линейная
    оболочка совпадает с оболочкой `matRows14 mats`, и строки линейно независимы над `ℤ`
    (что для конечного целочисленного набора равносильно независимости над `ℚ`). -/
def IsRatBasis14 (mats : List Mat14) (basis : List (Nat × List Int)) : Prop :=
  AllLen 196 basis ∧
  (∀ w : List Int, InRatSpan basis w ↔ InRatSpan (matRows14 mats) w) ∧
  (∀ coeffs : List Int,
    coeffs.length = basis.length →
    (∀ col : Nat, linCombAt coeffs basis col = 0) →
    ∀ c ∈ coeffs, c = 0)

/-- В любом `IsRatBasis14` нет нулевых строк: иначе единичный коэффициент на нулевой строке
    давал бы нетривиальную линейную зависимость. -/
theorem isRatBasis14_no_zero_row {mats : List Mat14} {basis : List (Nat × List Int)}
    (hb : IsRatBasis14 mats basis) {entry : Nat × List Int} (hmem : entry ∈ basis) :
    ∃ col : Nat, vecAt entry.2 col ≠ 0 := by
  by_cases hex : ∃ col : Nat, vecAt entry.2 col ≠ 0
  · exact hex
  · exfalso
    have hzero_row : ∀ col : Nat, vecAt entry.2 col = 0 := by
      intro col
      by_cases hc : vecAt entry.2 col = 0
      · exact hc
      · exact False.elim (hex ⟨col, hc⟩)
    have hbuild :
        ∀ (xs : List (Nat × List Int)) (e : Nat × List Int),
          e ∈ xs →
          (∀ col : Nat, vecAt e.2 col = 0) →
          ∃ cs : List Int,
            cs.length = xs.length ∧
            (∀ col : Nat, linCombAt cs xs col = 0) ∧
            (1 : Int) ∈ cs := by
      intro xs e he hze
      rcases e with ⟨_p, b⟩
      induction xs with
      | nil => cases he
      | cons head tail ih =>
        rcases List.mem_cons.mp he with rfl | htail
        · refine ⟨1 :: List.replicate tail.length 0, by simp, ?_, List.mem_cons_self ..⟩
          intro col
          simp only [linCombAt, hze col, Int.mul_zero, linCombAt_zero_coeffs, Int.add_zero]
        · rcases ih htail with ⟨cs, hlen, hlc, h1⟩
          refine ⟨0 :: cs, by simp [hlen], ?_, List.mem_cons_of_mem 0 h1⟩
          intro col
          rcases head with ⟨_q, _r⟩
          simp only [linCombAt, Int.zero_mul, Int.zero_add]
          exact hlc col
    rcases hbuild basis entry hmem hzero_row with ⟨cs, hlen, hlc, h1⟩
    have h10 : (1 : Int) = 0 := hb.2.2 cs hlen hlc 1 h1
    cases h10

/-- Сводная теорема о базисе: если `buildEchelon14 mats` проходит булеву проверку
    ступенчатой формы `isRowEchelonBasis`, то он образует рациональный базис
    оболочки исходных матриц `matRows14 mats` без нулевых строк. -/
theorem buildEchelon14_isRatBasis14 (mats : List Mat14)
    (hech : isRowEchelonBasis (buildEchelon14 mats) = true) :
    IsRatBasis14 mats (buildEchelon14 mats) ∧
      (∀ entry ∈ buildEchelon14 mats, ∃ col : Nat, vecAt entry.2 col ≠ 0) := by
  have hbasis : IsRatBasis14 mats (buildEchelon14 mats) := by
    refine ⟨buildEchelon14_allLen mats, buildEchelon14_span_iff mats, ?_⟩
    intro coeffs hlen hzero
    exact isRowEchelonBasis_linearIndependent (buildEchelon14 mats) coeffs hlen hech hzero
  exact ⟨hbasis, fun _ hentry => isRatBasis14_no_zero_row hbasis hentry⟩

/-- Конструктивная дизъюнкция для отображений `φ : SignedBasis → Mat14` в ассоциативное
    матричное умножение `matMul`: при дефекте `-1` отображение `φ` либо нарушает
    мультипликативность на некоторой паре `(u, v)`, либо склеивает два различных элемента. -/
theorem mat14_map_not_hom_or_not_inj_of_reassocDefectTree_neg
    (s : BasisGauge) {F : SignCochain} {A B C : ParenIdx}
    (hdef : reassocDefectTree F A B C = -1)
    (hassoc : ∀ X Y Z : Mat14, matMul (matMul X Y) Z = matMul X (matMul Y Z))
    (φ : SignedBasis → Mat14) :
    (∃ u v : SignedBasis,
      φ (twistedBasisMul (applyGauge s F) u v) ≠ matMul (φ u) (φ v)) ∨
    (∃ u v : SignedBasis, φ u = φ v ∧ u ≠ v) := by
  by_cases hhom : ∀ u v : SignedBasis,
      φ (twistedBasisMul (applyGauge s F) u v) = matMul (φ u) (φ v)
  · right
    by_cases hinj : ∀ u v : SignedBasis, φ u = φ v → u = v
    · exact False.elim
        (no_injective_hom_of_reassocDefectTree_neg s hdef matMul hassoc φ hhom hinj)
    · by_cases hpair : ∃ u v : SignedBasis, φ u = φ v ∧ u ≠ v
      · exact hpair
      · exfalso
        apply hinj
        intro u v huv
        by_cases heq : u = v
        · exact heq
        · exact False.elim (hpair ⟨u, v, huv, heq⟩)
  · left
    by_cases hbad : ∃ u v : SignedBasis,
        φ (twistedBasisMul (applyGauge s F) u v) ≠ matMul (φ u) (φ v)
    · exact hbad
    · exfalso
      apply hhom
      intro u v
      by_cases heq : φ (twistedBasisMul (applyGauge s F) u v) = matMul (φ u) (φ v)
      · exact heq
      · exact False.elim (hbad ⟨u, v, heq⟩)

-- === PART 10a: ОБОБЩЁННАЯ СУММА ПО Fin 14 И СПЕЦИФИКАЦИЯ W ===

private theorem foldl_add_zero {α : Type} (l : List α) (f : α → Int) (acc : Int)
    (h : ∀ t ∈ l, f t = 0) : l.foldl (fun s t => s + f t) acc = acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, h x (List.mem_cons_self ..), Int.add_zero]
    exact ih acc (fun t ht => h t (List.mem_cons_of_mem x ht))

private theorem foldl_add_single {α : Type} (l : List α) (f : α → Int)
    (t₀ : α) (acc : Int) (hnodup : l.Nodup) (hmem : t₀ ∈ l)
    (hzero : ∀ t, t ≠ t₀ → f t = 0) :
    l.foldl (fun s t => s + f t) acc = acc + f t₀ := by
  induction l generalizing acc with
  | nil => cases hmem
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnodup with ⟨hx_not, hxs⟩
    rcases List.mem_cons.mp hmem with rfl | ht₀_xs
    · simp only [List.foldl_cons]
      exact foldl_add_zero xs f (acc + f t₀)
        (fun t ht => hzero t (fun heq => hx_not (heq ▸ ht)))
    · have hx0 : f x = 0 := hzero x (fun heq => hx_not (heq ▸ ht₀_xs))
      simp only [List.foldl_cons, hx0, Int.add_zero]
      exact ih acc hxs ht₀_xs

/-- Выделение единственного ненулевого слагаемого `t₀ : WorkIdx` в `sum14`. -/
theorem sum14_single (f : WorkIdx → Int) (t₀ : WorkIdx)
    (hzero : ∀ t : WorkIdx, t ≠ t₀ → f t = 0) : sum14 f = f t₀ := by
  unfold sum14
  rw [foldl_add_single (List.finRange 14) f t₀ 0
    (List.nodup_finRange 14) (List.mem_finRange t₀) hzero, Int.zero_add]

/-- Тождественное зануление `sum14`, если все слагаемые равны `0`. -/
theorem sum14_zero (f : WorkIdx → Int) (hzero : ∀ t : WorkIdx, f t = 0) :
    sum14 f = 0 :=
  foldl_add_zero (List.finRange 14) f 0 (fun t _ => hzero t)

/-- Признак попадания элемента `x ∈ Z_2^4` в рабочее подпространство `W = {1..14}`. -/
def inWorkMask (x : BasisIdx) : Bool :=
  1 ≤ x.val && x.val ≤ 14

/-- Точная спецификация `inWorkMask`: `true` тогда и только тогда, когда `x` в образе `embedWork`. -/
theorem inWorkMask_eq_true_iff (x : BasisIdx) :
    inWorkMask x = true ↔ ∃ t : WorkIdx, embedWork t = x := by
  unfold inWorkMask
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro hx
    exact ⟨⟨x.val - 1, by omega⟩, Fin.ext (by simp only [embedWork]; omega)⟩
  · rintro ⟨t, rfl⟩
    have ht := t.isLt
    simp only [embedWork]; omega

/-- Характеризация границы: `inWorkMask x = false ↔ x.val = 0 ∨ x.val = 15`. -/
theorem inWorkMask_false_iff (x : BasisIdx) :
    inWorkMask x = false ↔ x.val = 0 ∨ x.val = 15 := by
  have hlt := x.isLt
  unfold inWorkMask
  by_cases h1 : 1 ≤ x.val <;> by_cases h2 : x.val ≤ 14 <;> simp [h1, h2] <;> omega

-- === PART 10b: МАТРИЧНЫЕ ЭЛЕМЕНТЫ LR И RL С УЧЁТОМ ГРАНИЦЫ W ===

private theorem embedWork_inj {i j : WorkIdx} (h : embedWork i = embedWork j) : i = j :=
  Fin.ext (by have hv := congrArg Fin.val h; simp only [embedWork] at hv; omega)

private theorem no_embedWork_of_false {x : BasisIdx} (hx : inWorkMask x = false)
    (t : WorkIdx) : x ≠ embedWork t := fun heq => by
  have ht := (inWorkMask_eq_true_iff x).mpr ⟨t, heq.symm⟩
  rw [ht] at hx; cases hx

/-- Полная формула элемента `matMul (compressedL F a) (compressedR F b) i j`. -/
theorem matMul_LR_entry (F : SignCochain) (a b : Fin 4) (i j : WorkIdx) :
    matMul (compressedL F a) (compressedR F b) i j =
      if inWorkMask (xorIdx (embedWork j) (genIdx b)) &&
         (xorIdx (genIdx a) (xorIdx (embedWork j) (genIdx b)) == embedWork i) then
        F.val (embedWork j) (genIdx b) * F.val (genIdx a) (xorIdx (embedWork j) (genIdx b))
      else 0 := by
  cases hR : inWorkMask (xorIdx (embedWork j) (genIdx b)) with
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine sum14_zero _ fun t => ?_
    dsimp only [compressedR]; rw [ite_eq_right (no_embedWork_of_false hR t), Int.mul_zero]
  | true =>
    rcases (inWorkMask_eq_true_iff _).mp hR with ⟨tR, htR⟩
    unfold matMul; rw [sum14_single _ tR]
    · unfold compressedL compressedR; rw [← htR]
      simp only [Bool.true_and, ↓reduceIte]
      by_cases hi : xorIdx (genIdx a) (embedWork tR) = embedWork i
      · rw [ite_eq_left hi, ite_eq_left (beq_iff_eq.mpr hi)]; exact Int.mul_comm _ _
      · rw [ite_eq_right hi, ite_eq_right (by simp [beq_false_of_ne hi]), Int.zero_mul]
    · intro t hne
      have hneq : xorIdx (embedWork j) (genIdx b) ≠ embedWork t :=
        fun heq => hne (embedWork_inj (heq.symm.trans htR.symm))
      dsimp only [compressedR]; rw [ite_eq_right hneq, Int.mul_zero]

/-- Полная формула элемента `matMul (compressedR F b) (compressedL F a) i j`. -/
theorem matMul_RL_entry (F : SignCochain) (a b : Fin 4) (i j : WorkIdx) :
    matMul (compressedR F b) (compressedL F a) i j =
      if inWorkMask (xorIdx (genIdx a) (embedWork j)) &&
         (xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) == embedWork i) then
        F.val (genIdx a) (embedWork j) * F.val (xorIdx (genIdx a) (embedWork j)) (genIdx b)
      else 0 := by
  cases hL : inWorkMask (xorIdx (genIdx a) (embedWork j)) with
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine sum14_zero _ fun t => ?_
    dsimp only [compressedL]; rw [ite_eq_right (no_embedWork_of_false hL t), Int.mul_zero]
  | true =>
    rcases (inWorkMask_eq_true_iff _).mp hL with ⟨tL, htL⟩
    unfold matMul; rw [sum14_single _ tL]
    · unfold compressedR compressedL; rw [← htL]
      simp only [Bool.true_and, ↓reduceIte]
      by_cases hi : xorIdx (embedWork tL) (genIdx b) = embedWork i
      · rw [ite_eq_left hi, ite_eq_left (beq_iff_eq.mpr hi)]; exact Int.mul_comm _ _
      · rw [ite_eq_right hi, ite_eq_right (by simp [beq_false_of_ne hi]), Int.zero_mul]
    · intro t hne
      have hneq : xorIdx (genIdx a) (embedWork j) ≠ embedWork t :=
        fun heq => hne (embedWork_inj (heq.symm.trans htL.symm))
      dsimp only [compressedL]; rw [ite_eq_right hneq, Int.mul_zero]

-- === КОНЕЦ PART 10b (файл CliffordOdd/OddMat.lean) ===

-- === PART 10c: ГЛОБАЛЬНАЯ ФОРМУЛА КОММУТАТОРА [L_a, R_b] И ДЕФЕКТ ∂F ===

private theorem pm_sq_one {z : Int} (hz : z = 1 ∨ z = -1) : z * z = 1 := by
  rcases hz with rfl | rfl <;> rfl

/-- Глобальная формула `[compressedL F a, compressedR F b] i j` на всём `W × W`. -/
theorem matComm_LR_entry (F : SignCochain) (a b : Fin 4) (i j : WorkIdx) :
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

/-- Во внутренней области `W` элемент `[L_a, R_b] i j` факторизуется через `1 - ∂F`. -/
theorem matComm_LR_interior_entry (F : SignCochain) (a b : Fin 4) (i j : WorkIdx)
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
  · rw [ite_eq_left hi, ite_eq_left hi]
    simp only [↓reduceIte, Int.one_mul, coboundary3, Int.mul_sub, Int.mul_one]
    have h1 := pm_sq_one (F.pm_one (embedWork j) (genIdx b))
    have h2 := pm_sq_one (F.pm_one (genIdx a) (xorIdx (embedWork j) (genIdx b)))
    symm
    have hfact :
        (F.val (embedWork j) (genIdx b) * F.val (genIdx a) (xorIdx (embedWork j) (genIdx b))) *
        (F.val (genIdx a) (embedWork j) * F.val (xorIdx (genIdx a) (embedWork j)) (genIdx b) *
          F.val (embedWork j) (genIdx b) * F.val (genIdx a) (xorIdx (embedWork j) (genIdx b))) =
        F.val (genIdx a) (embedWork j) * F.val (xorIdx (genIdx a) (embedWork j)) (genIdx b) := by
      calc _ = (F.val (genIdx a) (embedWork j) * F.val (xorIdx (genIdx a) (embedWork j)) (genIdx b)) *
               ((F.val (embedWork j) (genIdx b) * F.val (embedWork j) (genIdx b)) *
                (F.val (genIdx a) (xorIdx (embedWork j) (genIdx b)) *
                 F.val (genIdx a) (xorIdx (embedWork j) (genIdx b)))) := by ac_rfl
        _ = _ := by rw [h1, h2, Int.mul_one, Int.mul_one]
    rw [hfact]
  · rw [ite_eq_right hi, ite_eq_right hi]

-- === КОНЕЦ PART 10c (файл CliffordOdd/OddMat.lean) ===

-- === PART 10d: КРИТЕРИИ ДЕФЕКТА ∂F = ±1 И КАЛИБРОВОЧНАЯ ИНВАРИАНТНОСТЬ ===

private theorem coboundary3_pm_one (F : SignCochain) (x y z : BasisIdx) :
    coboundary3 F x y z = 1 ∨ coboundary3 F x y z = -1 := by
  unfold coboundary3
  rcases F.pm_one x y with h1 | h1 <;>
  rcases F.pm_one (xorIdx x y) z with h2 | h2 <;>
  rcases F.pm_one y z with h3 | h3 <;>
  rcases F.pm_one x (xorIdx y z) with h4 | h4 <;>
  rw [h1, h2, h3, h4] <;> decide

private theorem pm_mul_eq_zero_iff {u z : Int} (hu : u = 1 ∨ u = -1) :
    u * z = 0 ↔ z = 0 := by
  rcases hu with rfl | rfl <;> omega

/-- При ассоциативном твисте (`∂F ≡ 1`) коммутатор `[L_a, R_b]` внутри `W` равен `0`. -/
theorem matComm_LR_interior_zero_of_assoc {F : SignCochain}
    (hassoc : IsAssociativeTwist F) (a b : Fin 4) (i j : WorkIdx)
    (hL : inWorkMask (xorIdx (genIdx a) (embedWork j)) = true)
    (hR : inWorkMask (xorIdx (embedWork j) (genIdx b)) = true) :
    matComm (compressedL F a) (compressedR F b) i j = 0 := by
  rw [matComm_LR_interior_entry F a b i j hL hR,
      hassoc (genIdx a) (embedWork j) (genIdx b), Int.sub_self, Int.mul_zero, ite_self]

/-- При дефекте `∂F = -1` внутренний элемент `[L_a, R_b] i j` равен `2` или `-2` (и не `0`). -/
theorem matComm_LR_interior_pm_two_of_defect {F : SignCochain} (a b : Fin 4) (i j : WorkIdx)
    (hL : inWorkMask (xorIdx (genIdx a) (embedWork j)) = true)
    (hR : inWorkMask (xorIdx (embedWork j) (genIdx b)) = true)
    (hi : xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i)
    (hdef : coboundary3 F (genIdx a) (embedWork j) (genIdx b) = -1) :
    matComm (compressedL F a) (compressedR F b) i j = 2 ∨
      matComm (compressedL F a) (compressedR F b) i j = -2 := by
  rw [matComm_LR_interior_entry F a b i j hL hR, ite_eq_left hi, hdef]
  rcases F.pm_one (embedWork j) (genIdx b) with h1 | h1 <;>
  rcases F.pm_one (genIdx a) (xorIdx (embedWork j) (genIdx b)) with h2 | h2 <;>
  rw [h1, h2] <;> decide

/-- Калибровочная инвариантность внутреннего носителя `[L_a, R_b]` относительно `BasisGauge`. -/
theorem matComm_LR_interior_eq_zero_applyGauge_iff (s : BasisGauge) (F : SignCochain)
    (a b : Fin 4) (i j : WorkIdx)
    (hL : inWorkMask (xorIdx (genIdx a) (embedWork j)) = true)
    (hR : inWorkMask (xorIdx (embedWork j) (genIdx b)) = true) :
    matComm (compressedL (applyGauge s F) a) (compressedR (applyGauge s F) b) i j = 0 ↔
      matComm (compressedL F a) (compressedR F b) i j = 0 := by
  rw [matComm_LR_interior_entry (applyGauge s F) a b i j hL hR,
      matComm_LR_interior_entry F a b i j hL hR,
      coboundary3_applyGauge s F (genIdx a) (embedWork j) (genIdx b)]
  by_cases hi : xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i
  · rw [ite_eq_left hi, ite_eq_left hi]
    have hG : ∀ G : SignCochain,
        G.val (embedWork j) (genIdx b) * G.val (genIdx a) (xorIdx (embedWork j) (genIdx b)) = 1 ∨
        G.val (embedWork j) (genIdx b) * G.val (genIdx a) (xorIdx (embedWork j) (genIdx b)) = -1 :=
      fun G => by
        rcases G.pm_one (embedWork j) (genIdx b) with h1 | h1 <;>
        rcases G.pm_one (genIdx a) (xorIdx (embedWork j) (genIdx b)) with h2 | h2 <;>
        rw [h1, h2] <;> decide
    exact (pm_mul_eq_zero_iff (hG (applyGauge s F))).trans (pm_mul_eq_zero_iff (hG F)).symm
  · rw [ite_eq_right hi, ite_eq_right hi]

-- === КОНЕЦ PART 10d (файл CliffordOdd/OddMat.lean) ===
-- === PART 11a: ГРАНИЧНЫЕ СЛАГАЕМЫЕ {0, 15} И ЧЁТНОСТЬ ДЛЯ [L_a, R_b] ===

private theorem pm_mul_pm {x y : Int} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x * y = 1 ∨ x * y = -1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

/-- Левая граница (`e_a ⊕ v ∈ {0, 15}`, `v ⊕ e_b ∈ W`): элемент `[L_a, R_b] i j`
    равен `±1` (строго нечётен) для любого твиста `F`. -/
theorem matComm_LR_left_boundary_pm_one (F : SignCochain) (a b : Fin 4) (i j : WorkIdx)
    (hL : inWorkMask (xorIdx (genIdx a) (embedWork j)) = false)
    (hR : inWorkMask (xorIdx (embedWork j) (genIdx b)) = true)
    (hi : xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i) :
    matComm (compressedL F a) (compressedR F b) i j = 1 ∨
      matComm (compressedL F a) (compressedR F b) i j = -1 := by
  rw [matComm_LR_entry F a b i j, ite_eq_left hi, hL, hR]
  simp only [Bool.false_eq_true, ↓reduceIte, Int.one_mul, Int.zero_mul, Int.sub_zero]
  exact pm_mul_pm (F.pm_one (embedWork j) (genIdx b))
    (F.pm_one (genIdx a) (xorIdx (embedWork j) (genIdx b)))

/-- Правая граница (`e_a ⊕ v ∈ W`, `v ⊕ e_b ∈ {0, 15}`): элемент `[L_a, R_b] i j`
    равен `±1` (строго нечётен) для любого твиста `F`. -/
theorem matComm_LR_right_boundary_pm_one (F : SignCochain) (a b : Fin 4) (i j : WorkIdx)
    (hL : inWorkMask (xorIdx (genIdx a) (embedWork j)) = true)
    (hR : inWorkMask (xorIdx (embedWork j) (genIdx b)) = false)
    (hi : xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i) :
    matComm (compressedL F a) (compressedR F b) i j = 1 ∨
      matComm (compressedL F a) (compressedR F b) i j = -1 := by
  rw [matComm_LR_entry F a b i j, ite_eq_left hi, hL, hR]
  simp only [Bool.false_eq_true, ↓reduceIte, Int.one_mul, Int.zero_mul, Int.zero_sub]
  rcases pm_mul_pm (F.pm_one (genIdx a) (embedWork j))
    (F.pm_one (xorIdx (genIdx a) (embedWork j)) (genIdx b)) with h | h
  · rw [h]; exact Or.inr rfl
  · rw [h, Int.neg_neg]; exact Or.inl rfl

/-- Двойная граница (`e_a ⊕ v, v ⊕ e_b ∈ {0, 15}`): оба пути обрезаются, элемент равен `0`. -/
theorem matComm_LR_double_boundary_zero (F : SignCochain) (a b : Fin 4) (i j : WorkIdx)
    (hL : inWorkMask (xorIdx (genIdx a) (embedWork j)) = false)
    (hR : inWorkMask (xorIdx (embedWork j) (genIdx b)) = false) :
    matComm (compressedL F a) (compressedR F b) i j = 0 := by
  rw [matComm_LR_entry F a b i j, hL, hR]
  simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_mul, Int.sub_self, ite_self]

/-- Разделение по чётности: на одинарной границе модуль `[L_a, R_b] i j` нечётен. -/
theorem matComm_LR_single_boundary_odd (F : SignCochain) (a b : Fin 4) (i j : WorkIdx)
    (hbd : inWorkMask (xorIdx (genIdx a) (embedWork j)) ≠
           inWorkMask (xorIdx (embedWork j) (genIdx b)))
    (hi : xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i) :
    (matComm (compressedL F a) (compressedR F b) i j).natAbs % 2 = 1 := by
  cases hL : inWorkMask (xorIdx (genIdx a) (embedWork j)) <;>
  cases hR : inWorkMask (xorIdx (embedWork j) (genIdx b))
  · exact absurd (hL.trans hR.symm) hbd
  · rcases matComm_LR_left_boundary_pm_one F a b i j hL hR hi with h | h <;> rw [h] <;> rfl
  · rcases matComm_LR_right_boundary_pm_one F a b i j hL hR hi with h | h <;> rw [h] <;> rfl
  · exact absurd (hL.trans hR.symm) hbd

-- === КОНЕЦ PART 11a (файл CliffordOdd/OddMat.lean) ===
-- === PART 11b: ЧЁТНОСТЬ ВО ВНУТРЕННЕЙ ОБЛАСТИ И СПЕКТР {0, ±1, ±2} ===

private theorem coboundary3_pm_11b (F : SignCochain) (x y z : BasisIdx) :
    coboundary3 F x y z = 1 ∨ coboundary3 F x y z = -1 := by
  unfold coboundary3
  exact pm_mul_pm (pm_mul_pm (pm_mul_pm (F.pm_one x y) (F.pm_one (xorIdx x y) z))
    (F.pm_one y z)) (F.pm_one x (xorIdx y z))

/-- Во внутренней области (`e_a ⊕ v, v ⊕ e_b ∈ W`) модуль `[L_a, R_b] i j` всегда чётен. -/
theorem matComm_LR_interior_even (F : SignCochain) (a b : Fin 4) (i j : WorkIdx)
    (hL : inWorkMask (xorIdx (genIdx a) (embedWork j)) = true)
    (hR : inWorkMask (xorIdx (embedWork j) (genIdx b)) = true) :
    (matComm (compressedL F a) (compressedR F b) i j).natAbs % 2 = 0 := by
  by_cases hi : xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i
  · rcases coboundary3_pm_11b F (genIdx a) (embedWork j) (genIdx b) with hd | hd
    · rw [matComm_LR_interior_entry F a b i j hL hR, ite_eq_left hi, hd,
          Int.sub_self, Int.mul_zero]
      rfl
    · rcases matComm_LR_interior_pm_two_of_defect a b i j hL hR hi hd with h | h <;>
        rw [h] <;> rfl
  · rw [matComm_LR_interior_entry F a b i j hL hR, ite_eq_right hi]
    rfl

/-- Полный спектр значений: любой элемент `[L_a, R_b] i j` лежит в `{0, 1, -1, 2, -2}`. -/
theorem matComm_LR_entry_spectrum (F : SignCochain) (a b : Fin 4) (i j : WorkIdx) :
    let v := matComm (compressedL F a) (compressedR F b) i j
    v = 0 ∨ v = 1 ∨ v = -1 ∨ v = 2 ∨ v = -2 := by
  dsimp only
  by_cases hi : xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i
  · cases hL : inWorkMask (xorIdx (genIdx a) (embedWork j)) <;>
    cases hR : inWorkMask (xorIdx (embedWork j) (genIdx b))
    · exact Or.inl (matComm_LR_double_boundary_zero F a b i j hL hR)
    · rcases matComm_LR_left_boundary_pm_one F a b i j hL hR hi with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · rcases matComm_LR_right_boundary_pm_one F a b i j hL hR hi with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · rcases coboundary3_pm_11b F (genIdx a) (embedWork j) (genIdx b) with hd | hd
      · left
        rw [matComm_LR_interior_entry F a b i j hL hR, ite_eq_left hi, hd,
            Int.sub_self, Int.mul_zero]
      · rcases matComm_LR_interior_pm_two_of_defect a b i j hL hR hi hd with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · left
    rw [matComm_LR_entry F a b i j, ite_eq_right hi]

-- === КОНЕЦ PART 11b (файл CliffordOdd/OddMat.lean) ===
-- === PART 11c: ДВУСТОРОННИЕ КРИТЕРИИ ГРАНИЦЫ И ДЕФЕКТА ДЛЯ [L_a, R_b] ===

private theorem coboundary3_pm_11c (F : SignCochain) (x y z : BasisIdx) :
    coboundary3 F x y z = 1 ∨ coboundary3 F x y z = -1 := by
  unfold coboundary3
  exact pm_mul_pm (pm_mul_pm (pm_mul_pm (F.pm_one x y) (F.pm_one (xorIdx x y) z))
    (F.pm_one y z)) (F.pm_one x (xorIdx y z))

/-- Двусторонний критерий одинарной границы: модуль `[L_a, R_b] i j` нечётен
    тогда и только тогда, когда целевой индекс совпал и ровно один шаг попал в `{0, 15}`. -/
theorem matComm_LR_odd_iff_single_boundary (F : SignCochain) (a b : Fin 4) (i j : WorkIdx) :
    (matComm (compressedL F a) (compressedR F b) i j).natAbs % 2 = 1 ↔
      xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i ∧
      inWorkMask (xorIdx (genIdx a) (embedWork j)) ≠
        inWorkMask (xorIdx (embedWork j) (genIdx b)) := by
  refine ⟨fun hodd => ?_, fun ⟨hi, hbd⟩ => matComm_LR_single_boundary_odd F a b i j hbd hi⟩
  by_cases hi : xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i
  · refine ⟨hi, ?_⟩
    cases hL : inWorkMask (xorIdx (genIdx a) (embedWork j)) <;>
    cases hR : inWorkMask (xorIdx (embedWork j) (genIdx b))
    · rw [matComm_LR_double_boundary_zero F a b i j hL hR] at hodd; cases hodd
    · decide
    · decide
    · rw [matComm_LR_interior_even F a b i j hL hR] at hodd; cases hodd
  · rw [matComm_LR_entry F a b i j, ite_eq_right hi] at hodd; cases hodd

/-- Двусторонний критерий объёмного дефекта: `[L_a, R_b] i j = ±2` тогда и только тогда,
    когда оба промежуточных шага лежат в `W`, целевой индекс совпал и `∂F = -1`. -/
theorem matComm_LR_pm_two_iff_interior_defect (F : SignCochain) (a b : Fin 4) (i j : WorkIdx) :
    (matComm (compressedL F a) (compressedR F b) i j = 2 ∨
      matComm (compressedL F a) (compressedR F b) i j = -2) ↔
      xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i ∧
      inWorkMask (xorIdx (genIdx a) (embedWork j)) = true ∧
      inWorkMask (xorIdx (embedWork j) (genIdx b)) = true ∧
      coboundary3 F (genIdx a) (embedWork j) (genIdx b) = -1 := by
  refine ⟨fun htwo => ?_, fun ⟨hi, hL, hR, hd⟩ =>
    matComm_LR_interior_pm_two_of_defect a b i j hL hR hi hd⟩
  by_cases hi : xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i
  · cases hL : inWorkMask (xorIdx (genIdx a) (embedWork j)) <;>
    cases hR : inWorkMask (xorIdx (embedWork j) (genIdx b))
    · rw [matComm_LR_double_boundary_zero F a b i j hL hR] at htwo
      rcases htwo with h | h <;> cases h
    · rcases matComm_LR_left_boundary_pm_one F a b i j hL hR hi with h1 | h1 <;>
        rw [h1] at htwo <;> rcases htwo with h | h <;> cases h
    · rcases matComm_LR_right_boundary_pm_one F a b i j hL hR hi with h1 | h1 <;>
        rw [h1] at htwo <;> rcases htwo with h | h <;> cases h
    · refine ⟨hi, rfl, rfl, ?_⟩
      rcases coboundary3_pm_11c F (genIdx a) (embedWork j) (genIdx b) with hd | hd
      · rw [matComm_LR_interior_entry F a b i j hL hR, ite_eq_left hi, hd,
            Int.sub_self, Int.mul_zero] at htwo
        rcases htwo with h | h <;> cases h
      · exact hd
  · rw [matComm_LR_entry F a b i j, ite_eq_right hi] at htwo
    rcases htwo with h | h <;> cases h

-- === КОНЕЦ PART 11c (файл CliffordOdd/OddMat.lean) ===
-- === PART 12a: ПОБИТОВЫЙ НОСИТЕЛЬ ДЕФЕКТА КУБИЧЕСКОЙ КОЦЕПИ ===
namespace CubicSupport

/-- Бит `k` натурального числа `x` как `Bool`. -/
def bitOf (x k : Nat) : Bool :=
  ((x >>> k) &&& 1) == 1

/-- Базисный вектор `e_p = 2^p`. -/
def eMask (p : Nat) : Nat :=
  1 <<< p

/-- Булев индикатор кубической 2-коцепи `D_{a,b,c}(x, y) = (-1)^{x_a y_b y_c}` (`b < c`). -/
def cubicBit (a b c x y : Nat) : Bool :=
  decide (b < c) && bitOf x a && bitOf y b && bitOf y c

/-- Булева 3-кограница (XOR четырёх значений коцепи). -/
def coboundaryBit (a b c x y z : Nat) : Bool :=
  xor (xor (cubicBit a b c x y) (cubicBit a b c (x ^^^ y) z))
      (xor (cubicBit a b c y z) (cubicBit a b c x (y ^^^ z)))

/-- Точный носитель дефекта на паре генераторов `(e_p, e_q)` и векторе `v`. -/
def defectSupport (a b c p q v : Nat) : Bool :=
  decide (b < c) && (p == a) &&
    (((q == b) && bitOf v c) || ((q == c) && bitOf v b))

theorem bitOf_eq_testBit (x k : Nat) : bitOf x k = x.testBit k := by
  dsimp only [bitOf]
  rw [Nat.testBit, Nat.and_comm 1 (x >>> k)]
  have hle : ((x >>> k) &&& 1) ≤ 1 := Nat.and_le_right
  by_cases h1 : ((x >>> k) &&& 1) = 1
  · rw [h1]; rfl
  · have h0 : ((x >>> k) &&& 1) = 0 := by omega
    rw [h0]; rfl

theorem bitOf_xor (x y k : Nat) :
    bitOf (x ^^^ y) k = xor (bitOf x k) (bitOf y k) := by
  rw [bitOf_eq_testBit, bitOf_eq_testBit, bitOf_eq_testBit, Nat.testBit_xor]

theorem bitOf_eMask (p k : Nat) :
    bitOf (eMask p) k = (p == k) := by
  rw [bitOf_eq_testBit]
  dsimp only [eMask]
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
  by_cases hpk : p = k <;> simp [hpk]

end CubicSupport
-- === КОНЕЦ PART 12a (файл CliffordOdd/OddMat.lean) ===
-- === PART 12b: ТОЧНАЯ ФОРМУЛА НОСИТЕЛЯ И МОСТ К cubicBasis ===
namespace CubicSupport

/-- Для любых `a, b, c, p, q, v : Nat` булева 3-кограница совпадает с `defectSupport`. -/
theorem coboundaryBit_gen_eq_support (a b c p q v : Nat) :
    coboundaryBit a b c (eMask p) v (eMask q) = defectSupport a b c p q v := by
  unfold coboundaryBit cubicBit defectSupport
  by_cases hbc : b < c
  · simp only [hbc, decide_true, Bool.true_and, bitOf_xor, bitOf_eMask]
    have hnotboth : ¬ ((q == b) = true ∧ (q == c) = true) := by
      rintro ⟨h1, h2⟩
      have hb : q = b := beq_iff_eq.mp h1
      have hc : q = c := beq_iff_eq.mp h2
      omega
    cases hpa : (p == a) <;> cases hqb : (q == b) <;> cases hqc : (q == c) <;>
    cases hva : bitOf v a <;> cases hvb : bitOf v b <;> cases hvc : bitOf v c <;>
    first
      | exact absurd ⟨hqb, hqc⟩ hnotboth
      | (simp only [hpa, hqb, hqc, hva, hvb, hvc]; rfl)
  · simp [hbc]

/-- Мост между знаком `cubicBasis` и булевым индикатором `cubicBit`. -/
theorem cubicBasis_val_eq_bit (a b c : Fin 4) (x y : BasisIdx) :
    (cubicBasis a b c).val x y =
      if cubicBit a.val b.val c.val x.val y.val then -1 else 1 := by
  unfold cubicBasis cubicBit bitOf
  dsimp only
  by_cases hbc : b.val < c.val <;>
  by_cases hxa : ((x.val >>> a.val) &&& 1) = 1 <;>
  by_cases hyb : ((y.val >>> b.val) &&& 1) = 1 <;>
  by_cases hyc : ((y.val >>> c.val) &&& 1) = 1 <;>
  simp [hbc, hxa, hyb, hyc]

private theorem xorIdx_val_fin16 (x y : BasisIdx) :
    (xorIdx x y).val = x.val ^^^ y.val := by
  revert x y; decide

private theorem genIdx_val_fin4 (k : Fin 4) : (genIdx k).val = eMask k.val := by
  revert k; decide

private theorem sign_bool_mul (u v : Bool) :
    (if u then (-1 : Int) else 1) * (if v then (-1 : Int) else 1) =
      if xor u v then -1 else 1 := by
  cases u <;> cases v <;> rfl

/-- Точный носитель дефекта `∂D_{a,b,c}(e_p, v, e_q) = -1` в `TwistedCliffordN4`. -/
theorem coboundary3_cubicBasis_gen_eq_neg_one_iff
    (a b c p q : Fin 4) (v : BasisIdx) :
    coboundary3 (cubicBasis a b c) (genIdx p) v (genIdx q) = -1 ↔
      defectSupport a.val b.val c.val p.val q.val v.val = true := by
  unfold coboundary3
  rw [cubicBasis_val_eq_bit, cubicBasis_val_eq_bit,
      cubicBasis_val_eq_bit, cubicBasis_val_eq_bit,
      xorIdx_val_fin16, xorIdx_val_fin16,
      genIdx_val_fin4 p, genIdx_val_fin4 q,
      sign_bool_mul, sign_bool_mul, sign_bool_mul, Bool.xor_assoc]
  change (if coboundaryBit a.val b.val c.val (eMask p.val) v.val (eMask q.val)
          then (-1 : Int) else 1) = -1 ↔ _
  rw [coboundaryBit_gen_eq_support]
  cases defectSupport a.val b.val c.val p.val q.val v.val <;> decide

end CubicSupport
-- === КОНЕЦ PART 12b (файл CliffordOdd/OddMat.lean) ===

-- === PART 13a: ±2-СПЕКТР deformClifford (cubicBasis a b c) И ЛОКАЛИЗАЦИЯ НА (a,b), (a,c) ===

/-- Для `F = deformClifford (cubicBasis a b c)` элемент `[L_p, R_q] i j` равен `±2`
    тогда и только тогда, когда оба шага лежат в `W`, индекс совпал и `defectSupport = true`. -/
theorem matComm_deformCubic_pm_two_iff_support (a b c p q : Fin 4) (i j : WorkIdx) :
    let F := deformClifford (cubicBasis a b c)
    (matComm (compressedL F p) (compressedR F q) i j = 2 ∨
      matComm (compressedL F p) (compressedR F q) i j = -2) ↔
      xorIdx (xorIdx (genIdx p) (embedWork j)) (genIdx q) = embedWork i ∧
      inWorkMask (xorIdx (genIdx p) (embedWork j)) = true ∧
      inWorkMask (xorIdx (embedWork j) (genIdx q)) = true ∧
      CubicSupport.defectSupport a.val b.val c.val p.val q.val (embedWork j).val = true := by
  dsimp only
  rw [matComm_LR_pm_two_iff_interior_defect,
      coboundary3_deformClifford,
      CubicSupport.coboundary3_cubicBasis_gen_eq_neg_one_iff]

/-- Вне двух пар `(a, b)` и `(a, c)` у `deformClifford (cubicBasis a b c)` нет ни одного
    объёмного элемента `±2` ни в одной ячейке `(i, j)` матрицы `[L_p, R_q]`. -/
theorem matComm_deformCubic_no_pm_two_outside_pair (a b c p q : Fin 4) (i j : WorkIdx)
    (hout : p ≠ a ∨ (q ≠ b ∧ q ≠ c)) :
    let F := deformClifford (cubicBasis a b c)
    ¬ (matComm (compressedL F p) (compressedR F q) i j = 2 ∨
       matComm (compressedL F p) (compressedR F q) i j = -2) := by
  dsimp only
  intro htwo
  have hsup := (matComm_deformCubic_pm_two_iff_support a b c p q i j).mp htwo |>.2.2.2
  unfold CubicSupport.defectSupport at hsup
  simp only [Bool.and_eq_true] at hsup
  rcases hout with hpa | ⟨hqb, hqc⟩
  · have hpf : (p.val == a.val) = false := beq_false_of_ne (fun hv => hpa (Fin.ext hv))
    rw [hpf] at hsup
    exact Bool.false_ne_true hsup.1.2
  · have hqbf : (q.val == b.val) = false := beq_false_of_ne (fun hv => hqb (Fin.ext hv))
    have hqcf : (q.val == c.val) = false := beq_false_of_ne (fun hv => hqc (Fin.ext hv))
    have hright := hsup.2
    rw [hqbf, hqcf] at hright
    simp only [Bool.false_and, Bool.or_self] at hright
    exact Bool.false_ne_true hright

-- === КОНЕЦ PART 13a (файл CliffordOdd/OddMat.lean) ===
end TwistedCliffordN4
