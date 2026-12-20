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
    rw [ih, dif_pos (Nat.lt_succ_self m)]
    congr 1
    exact sumRec_congr m _ _ fun i hi => by
      rw [dif_pos hi, dif_pos (Nat.lt_succ_of_lt hi)]
      rfl

end ParityLatticeBridge
-- === КОНЕЦ PART 1 ===
