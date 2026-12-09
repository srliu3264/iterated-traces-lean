import Cattrace.Bicategory.Monoidal.NecklaceSigma.Formal

/-!
# D7a (frozen stubs, text protocol): the events of the swapped order, and its event list before and after the pair

Part `Cattrace.Bicategory.Monoidal.NecklaceSigma.SwapWindowIndependence.StepsD7a` of the head `SwapWindowIndependence` (node B,
`swapCellSp_comp_swapCellSp` = D7; G2 hand cb, 2026-11-17). Pure combinatorics of `Order n = Equiv.Perm (Ev n)`: `swapPos ℓ i = ℓ * adjSwap i`,
`adjSwap i = Equiv.swap i.castSucc i.succ` (`Cattrace.Combinatorics.MatsumotoFin`), `orderList ℓ = (List.finRange (n + 1)).map ℓ` (Formal).
READ-ONLY: statements frozen; proof texts come to the G2 lead and are pasted by cb (sorry lines replaced, private helpers allowed).
-/

universe w v u

open CategoryTheory

namespace Cattrace.MonoidalBicategory.NecklaceSigma

open Cattrace.Combinatorics Cattrace.NecklaceSigma

variable {n : ℕ}

/-- **D7a₁ (stub).** The swapped order puts the second event first: `(swapPos ℓ i) i.castSucc = ℓ i.succ`. PROOF: `swapPos`, `adjSwap`,
`Equiv.Perm.mul_apply`, `Equiv.swap_apply_left`. -/
theorem swapPos_castSucc (ℓ : Order n) (i : Pos n) : swapPos ℓ i i.castSucc = ℓ i.succ := by
  simp only [swapPos, adjSwap, Equiv.Perm.mul_apply, Equiv.swap_apply_left]

/-- **D7a₂ (stub).** … and the first event second: `(swapPos ℓ i) i.succ = ℓ i.castSucc` (`Equiv.swap_apply_right`). -/
theorem swapPos_succ (ℓ : Order n) (i : Pos n) : swapPos ℓ i i.succ = ℓ i.castSucc := by
  simp only [swapPos, adjSwap, Equiv.Perm.mul_apply, Equiv.swap_apply_right]

/-- (F2, D7a helper) The swapped order agrees with `ℓ` away from the two positions `i`, `i + 1` (`Equiv.swap_apply_of_ne_of_ne`). -/
private theorem swapPos_apply_of_ne_g4 (ℓ : Order n) (i : Pos n) (x : Ev n) (h₁ : x.val ≠ i.val) (h₂ : x.val ≠ i.val + 1) :
    swapPos ℓ i x = ℓ x := by
  simp only [swapPos, adjSwap, Equiv.Perm.mul_apply]
  rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne h₁) (Fin.ne_of_val_ne h₂)]

/-- **D7a₃ (stub).** The events before the pair are the same in both orders: `(orderList (swapPos ℓ i)).take i.val = (orderList ℓ).take i.val`.
PROOF: `orderList`, `List.map_take`; `List.ext_getElem` (both sides have length `min i.val (n+1)`); at an index `k < i.val` the entry is
`(swapPos ℓ i) (finRange k) = ℓ (Equiv.swap i.castSucc i.succ k') = ℓ k'` since `k' ≠ i.castSucc` and `k' ≠ i.succ` by `Fin.ext_iff` on the
values (`List.getElem_finRange`, `List.getElem_take`, `List.getElem_map`, `Equiv.swap_apply_of_ne_of_ne`, `Equiv.Perm.mul_apply`). -/
theorem orderList_swapPos_take (ℓ : Order n) (i : Pos n) :
    (orderList (swapPos ℓ i)).take i.val = (orderList ℓ).take i.val := by
  apply List.ext_getElem
  · simp only [orderList, List.length_take, List.length_map, List.length_finRange]
  · intro k h₁ h₂
    simp only [orderList, List.length_take, List.length_map, List.length_finRange] at h₁
    simp only [orderList, List.getElem_take, List.getElem_map, List.getElem_finRange]
    apply swapPos_apply_of_ne_g4 <;> simp only [Fin.val_cast] <;> omega

/-- **D7a₄ (stub).** The events after the pair are the same in both orders: `(orderList (swapPos ℓ i)).drop (i.val + 2) = (orderList ℓ).drop (i.val + 2)`.
PROOF: as D7a₃ with `List.map_drop`, `List.getElem_drop`; at an index `k` of the dropped list the entry sits at position `k + i.val + 2 > i.val + 1`,
so `≠ i.castSucc` (value `i.val`) and `≠ i.succ` (value `i.val + 1`). -/
theorem orderList_swapPos_drop (ℓ : Order n) (i : Pos n) :
    (orderList (swapPos ℓ i)).drop (i.val + 2) = (orderList ℓ).drop (i.val + 2) := by
  apply List.ext_getElem
  · simp only [orderList, List.length_drop, List.length_map, List.length_finRange]
  · intro k h₁ h₂
    simp only [orderList, List.getElem_drop, List.getElem_map, List.getElem_finRange]
    apply swapPos_apply_of_ne_g4 <;> simp only [Fin.val_cast] <;> omega

end Cattrace.MonoidalBicategory.NecklaceSigma
