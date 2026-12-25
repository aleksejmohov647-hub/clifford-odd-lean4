<div align="center">

# Когомологический порог и граничное экранирование в скрученных алгебрах на $\mathbb{F}_2^n$

[![Lean 4](https://shields.io)](https://lean-lang.org)
[![Sorry](https://shields.io)](#проверка-и-сборка)
[![Core](https://shields.io)](#проверка-и-сборка)
[![Base Cl(4,0) DOI](https://shields.io)](https://zenodo.org)

[![1. Фазовый переход](https://shields.io)](#1-фазовый-переход-n--3--n--4)
[![2. Базис Шевалле](https://shields.io)](#2-базис-шевалле-mathfraksl2n-2-для-всех-n--4)
[![3. Порог Фано](https://shields.io)](#3-экранирование-плоскости-фано-pg22)
[![4. Калибровка](https://shields.io)](#4-калибровочная-инвариантность-3-кограницы)
[![5. Индукция](https://shields.io)](#5-конструктивный-граф-вращений-и-индукция-n-to-n1)
[![6. Предел Пеано](https://shields.io)](#6-ассоциативный-предел-и-преарифметика)

</div>

---

> [!IMPORTANT]
> **Основной результат:** На выколотом гиперкубе $W_n = \mathbb{F}_2^n \setminus \{0, \omega\}$ с поглощающими границами ($e_0 = e_\omega = 0$) сжатые сдвиги с кубической 2-коцепью $D_{0,1,2}$ ($\partial F = -1$) при $n = 3$ замкнуты в $\mathfrak{so}(6, \mathbb{Z})$. Начиная с $n = 4$ ($\dim W_4 = 14$), $W_n$ впервые вмещает плоскость Фано $PG(2,2)$ без касания полюсов $\{0, \omega\}$, что запускает каскадный рост ранга алгебры Ли:
> $$\mathfrak{so}(2^n-2) \longrightarrow \mathfrak{sl}\!\left(2^n-2, \mathbb{Z}\!\left[\tfrac{1}{2}\right]\right) \longrightarrow \mathfrak{gl}\!\left(2^n-2, \mathbb{Z}\!\left[\tfrac{1}{2}\right]\right) \longrightarrow \mathfrak{u}\!\left(2^n-2, \mathbb{Z}\!\left[\tfrac{1}{2}, i\right]\right)$$

---

## Основные теоремы

### 1. Фазовый переход $n = 3 \leftrightarrow n \ge 4$
* **Файл:** [`PhaseTransition.lean`](./PhaseTransition.lean)
* **Теоремы:** `dimension_four_phase_transition`, `dimension_three_screened_in_so6`, `dimension_four_escapes_so14`
* **Уравнения и суть:** Сжатые операторы умножения определяются усечением на полюсах $\{0, \omega\}$ ($\omega = 2^n - 1$):
  $$(L_a)_{i,j} = F(e_a, j)\,\delta_{e_a \oplus j,\, i}, \qquad (R_b)_{i,j} = F(j, e_b)\,\delta_{j \oplus e_b,\, i}, \qquad i,j \in W_n.$$
  При $n = 3$ для любой 2-коцепи $F$ выполняется $[L_a, R_b] \in \mathfrak{so}(6, \mathbb{Z})$. При $n \ge 4$ для кубической коцепи $F(x,y) = (-1)^{x_0 y_1 y_2}$ коммутатор порождает симметричные матрицы единичного ранга $S_{u,v} = E_{u,v} + E_{v,u}$ и поднимает алгебру до $\mathfrak{gl}(2^n - 2)$ и унитарной алгебры $\mathfrak{u}(2^n - 2, \mathbb{Z}[\frac{1}{2}, i])$.

### 2. Базис Шевалле $\mathfrak{sl}(2^n-2)$ для всех $n \ge 4$
* **Файл:** [`BridgeCliffordSl.lean`](./BridgeCliffordSl.lean)
* **Теоремы:** `cubic_twist_generates_chevalley_basis_for_all_n_ge_4`, `chevalley_basis_from_skew_and_sym`
* **Уравнения и суть:** Явная конструкция всех корневых и картановских элементов без использования теорем классификации Дынкина:
  $$E_{u,v} = \frac{1}{2}\big((E_{u,v} - E_{v,u}) + (E_{u,v} + E_{v,u})\big), \qquad H_{u,v} = [E_{u,v}, E_{v,u}] = E_{u,u} - E_{v,v}.$$

### 3. Экранирование плоскости Фано $PG(2,2)$
* **Файлы:** [`PhaseTransition.lean`](./PhaseTransition.lean), [`ProjectiveFano.lean`](./ProjectiveFano.lean)
* **Теоремы:** `no_fano_in_W3`, `fanoEmbeddingGe4`
* **Уравнения и суть:** Ненулевой ассоциатор $(e_x \cdot_F e_y) \cdot_F e_z = (\partial F)(x,y,z)\,e_x \cdot_F (e_y \cdot_F e_z)$ с $\partial F = -1$ требует тройки, порождающей подпространство размерности $3$ (плоскость Фано $PG(2,2)$). Доказано, что $\forall \varphi : PG(2,2) \hookrightarrow \mathbb{F}_2^3 \setminus \{0\},\ \omega \in \operatorname{Im}(\varphi)$ (граница обнуляет дефект), тогда как при $n \ge 4$ существует $\varphi : PG(2,2) \hookrightarrow W_n$.

### 4. Калибровочная инвариантность 3-кограницы
* **Файлы:** [`Z4Transition.lean`](./Z4Transition.lean), [`RankJump.lean`](./RankJump.lean)
* **Теоремы:** `coboundary3_applyGauge`, `applyGauge_preserves_escape_so`
* **Уравнения и суть:** При диагональной знаковой калибровке $F^\gamma(x,y) = \gamma(x)\gamma(y)\gamma(x \oplus y)F(x,y)$ 3-кограница остаётся неизменной:
  $$(\partial F^\gamma)(x,y,z) = (\partial F)(x,y,z) = F(y,z)\,F(x \oplus y, z)\,F(x, y \oplus z)\,F(x,y).$$
  Следовательно, выход из $\mathfrak{so}(2^n - 2)$ зависит только от класса когомологий $[\partial F] \in H^3(\mathbb{Z}_2^n, \mathbb{Z}_2)$.

### 5. Конструктивный граф вращений и индукция $n \to n+1$
* **Файл:** [`SkewTransport.lean`](./SkewTransport.lean)
* **Теоремы:** `reach4_all`, `liftLower_comm`, `liftUpper_comm`, `reach_all_ge_4`
* **Уравнения и суть:** Порождение всех элементарных поворотов $K_{u,v} = E_{u,v} - E_{v,u}$ на $W_n$ из сжатых генераторов за счёт граничного обнуления на $\{0, \omega\}$ и перенос связности $W_n \to W_{n+1}$ через изоляцию полукубов ($a < n$) и переброс через экватор ($a = n$). Базовый случай $n = 4$ согласован с целочисленной решёткой $\mathrm{Cl}(4,0) \subset \mathfrak{so}(14, \mathbb{Z})$ индекса $2^{50}$ ([Zenodo DOI: 10.5281/zenodo.25372742](https://zenodo.org)).

### 6. Ассоциативный предел и преарифметика
* **Файлы:** [`PreArithCore.lean`](./PreArithCore.lean), [`PeanoLimit.lean`](./PeanoLimit.lean)
* **Теоремы:** `peano_associative_limit`, `boundary_inversion_defect`
* **Уравнения и суть:** Классическая ассоциативная арифметика и стандартная групповая алгебра $\mathbb{Z}[\mathbb{Z}_2^n]$ получаются в плоском пределе $\partial F \equiv +1$ при снятии граничного усечения.

---

## Сводка по размерностям

| $n$ | $\dim W_n$ | $PG(2,2) \subset W_n$ | Порождаемая алгебра Ли ($\partial F = -1$) | Статус в коде |
| :---: | :---: | :---: | :--- | :---: |
| **$3$** | $6$ | Нет ($\omega = 7$ задет) | $\mathfrak{so}(6, \mathbb{Z})$ | Верифицировано |
| **$4$** | $14$ | Да (первый порог) | $\mathfrak{sl}(14) \to \mathfrak{gl}(14) \to \mathfrak{u}(14, \mathbb{Z}[\frac{1}{2}, i])$ | Верифицировано |
| **$n \ge 5$** | $2^n - 2$ | Да | $\mathfrak{sl}(2^n-2) \to \mathfrak{gl}(2^n-2) \to \mathfrak{u}(2^n-2, \mathbb{Z}[\frac{1}{2}, i])$ | Индукция $n \to n+1$ |

---

## Проверка и сборка

Код написан исключительно на базовом ядре **Lean 4 (`Init`)** без `Mathlib` и без `sorry`.

<details>
<summary><b>Команды проверки компилятором и аксиом</b></summary>

```bash
lean -DwarningAsError=true SkewTransport.lean
lean -DwarningAsError=true BridgeCliffordSl.lean
lean -DwarningAsError=true PhaseTransition.lean
```

```lean
import PhaseTransition
#print axioms CliffordOdd.PhaseTransition.dimension_four_phase_transition
-- Ожидаемый вывод: [propext, Classical.choice, Quot.sound]
```

</details>
