namespace CliffordGeneralParity

abbrev BasisIdx (n : Nat) := Fin (2 ^ n)
abbrev WorkIdx (n : Nat) := Fin (2 ^ n - 2)
abbrev WorkMat (n : Nat) := WorkIdx n → WorkIdx n → Int

def embedWork {n : Nat} (i : WorkIdx n) : BasisIdx n :=
  ⟨i.val + 1, by have hi := i.isLt; omega⟩

theorem embedWork_inj {n : Nat} {i j : WorkIdx n}
    (h : embedWork i = embedWork j) : i = j := by
  have hv : i.val + 1 = j.val + 1 := congrArg Fin.val h
  exact Fin.ext (by omega)

def inWorkMask {n : Nat} (x : BasisIdx n) : Bool :=
  decide (1 ≤ x.val) && decide (x.val + 1 < 2 ^ n)

theorem inWorkMask_eq_true_iff {n : Nat} (x : BasisIdx n) :
    inWorkMask x = true ↔ ∃ t : WorkIdx n, embedWork t = x := by
  unfold inWorkMask
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro hx
    exact ⟨⟨x.val - 1, by omega⟩, Fin.ext (by dsimp [embedWork]; omega)⟩
  · rintro ⟨t, rfl⟩
    have ht := t.isLt
    dsimp [embedWork]
    omega

theorem inWorkMask_false_iff {n : Nat} (x : BasisIdx n) :
    inWorkMask x = false ↔ x.val = 0 ∨ x.val = 2 ^ n - 1 := by
  have hlt := x.isLt
  unfold inWorkMask
  cases h1 : decide (1 ≤ x.val) <;> cases h2 : decide (x.val + 1 < 2 ^ n) <;>
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2 <;>
    simp <;> omega

theorem ne_embedWork_of_inWorkMask_false {n : Nat} {x : BasisIdx n}
    (hx : inWorkMask x = false) (t : WorkIdx n) : x ≠ embedWork t := by
  intro heq
  have ht : inWorkMask x = true := (inWorkMask_eq_true_iff x).mpr ⟨t, heq.symm⟩
  rw [ht] at hx
  cases hx

end CliffordGeneralParity
