import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# The passenger that comes from the LEFT of the box (abstract, any bicategory)

Proved, no `sorry`, over an ARBITRARY bicategory, Mathlib only (proved by SHEAF G4 hand PS, 2026-12-02). The left–right mirror of
`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassCore`, with `◁` and `▷` exchanged: the passenger letter sits right after a
source and travels to the RIGHT, to the box it joins from the left. In a word `l_z ⊙ b_N ⊙ …`, a LEFT ROUTE is `χ : l_z ≅ l ⊙ b_z` (the
left part gives up the passenger letter `b_z` at its right end) and the MERGE is `μ : b_z ⊙ b_N ≅ b_{zN}`.

* `passHead b_N μ χ : l_z ⊙ b_N ≅ l ⊙ b_{zN}` — the passenger iso (mirror of `Passenger.passTail`);
* `passCrossL a' k_z χ : l_z ⊙ a' ≅ (l ⊙ a') ⊙ b_z'` — one more letter `a'` crossed to the right by `k_z : b_z ⊙ a' ≅ a' ⊙ b_z'`
  (mirror of `Passenger.passCross`);
* `passHead_cell` — a cell of the left part passes the merge (mirror of `Passenger.passTail_cell`);
* `passHead_absorb` — a cell `k_N : a ⊙ b_N ≅ b_N' ⊙ a'` that moves the box one letter LEFT, towards the passenger, absorbs the route
  letter `a` (hypothesis: the cell at the merged box is the pasting of the cells at the passenger letter and at the box);
* `passHead_move` — a cell `k_N : b_N ⊙ a ≅ a' ⊙ b_N'` that moves the box one letter RIGHT, away from the passenger, makes `a'` a new
  letter of the route.

**Proof.** Each is the hypothesis pasted with one interchange (`whisker_exchange`); no coherence beyond the bicategory's.

**Source.** No document states it; it is the agents' bookkeeping (the passenger calculus of G4's direct route for the weak big
square; the passenger squares of a SOURCE, in later modules).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.Passenger

variable {C : Type u} [Bicategory.{w, v} C]

/-- The passenger iso of a word `l_z ⊙ b_N`: the left part gives up the passenger letter (`χ`), which joins the box letter (`μ`). -/
def passHead {Y W V : C} {l lz : Y ⟶ W} {bz : W ⟶ W} (bN : W ⟶ V) {bzN : W ⟶ V} (μ : bz ≫ bN ≅ bzN) (χ : lz ≅ l ≫ bz) :
    lz ≫ bN ≅ l ≫ bzN :=
  whiskerRightIso χ bN ≪≫ α_ l bz bN ≪≫ whiskerLeftIso l μ

/-- The crossing of one more letter `a'` to the right, by a cell `k_z : b_z ⊙ a' ≅ a' ⊙ b_z'`. -/
def passCrossL {Y W V' : C} {l lz : Y ⟶ W} {bz : W ⟶ W} (a' : W ⟶ V') {bz' : V' ⟶ V'} (kz : bz ≫ a' ≅ a' ≫ bz') (χ : lz ≅ l ≫ bz) :
    lz ≫ a' ≅ (l ≫ a') ≫ bz' :=
  whiskerRightIso χ a' ≪≫ α_ l bz a' ≪≫ whiskerLeftIso l kz ≪≫ (α_ l a' bz').symm

/-- A cell `ω` of the left part passes the merge of the passenger with the box letter. -/
theorem passHead_cell {Y W V : C} {l lz l' lz' : Y ⟶ W} {bz : W ⟶ W} (bN : W ⟶ V) {bzN : W ⟶ V} (μ : bz ≫ bN ≅ bzN)
    (χ : lz ≅ l ≫ bz) (χ' : lz' ≅ l' ≫ bz) (ω : l ⟶ l') (ωz : lz ⟶ lz') (h : χ.hom ≫ ω ▷ bz = ωz ≫ χ'.hom) :
    (passHead bN μ χ).hom ≫ ω ▷ bzN = ωz ▷ bN ≫ (passHead bN μ χ').hom := by
  simp only [passHead, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ χ.hom ▷ bN ⊗≫ (l ◁ μ.hom ≫ ω ▷ bzN) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ χ.hom ▷ bN ⊗≫ (ω ▷ (bz ≫ bN) ≫ l' ◁ μ.hom) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (χ.hom ≫ ω ▷ bz) ▷ bN ⊗≫ l' ◁ μ.hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [h]
        bicategory

/-- **The passenger square of a cell that moves the box one letter LEFT, towards the passenger**: the cell absorbs the route letter `a`.
If the cell at the merged box is the pasting of the crossing of `a` (inverted) and the cell at the box (`hcomp`), then the passenger iso
before the cell (through `a`), followed by the cell at the merged box, is the cell at the box followed by the passenger iso after it. -/
theorem passHead_absorb {Y U W V V' : C} {l lz : Y ⟶ U} {bz' : U ⟶ U} (a : U ⟶ W) {bz : W ⟶ W} (bN : W ⟶ V) {bzN : W ⟶ V}
    (bN' : U ⟶ V') {bzN' : U ⟶ V'} (a' : V' ⟶ V) (kN : a ≫ bN ≅ bN' ≫ a') (kz : bz' ≫ a ≅ a ≫ bz)
    (kNz : a ≫ bzN ≅ bzN' ≫ a') (μ : bz ≫ bN ≅ bzN) (μ' : bz' ≫ bN' ≅ bzN') (χ : lz ≅ l ≫ bz')
    (hcomp : kNz.hom = a ◁ μ.inv ≫ (α_ a bz bN).inv ≫ kz.inv ▷ bN ≫ (α_ bz' a bN).hom ≫ bz' ◁ kN.hom ≫
      (α_ bz' bN' a').inv ≫ μ'.hom ▷ a') :
    (passHead bN μ (passCrossL a kz χ)).hom ⊗≫ l ◁ kNz.hom ⊗≫ 𝟙 (l ≫ bzN' ≫ a') =
      𝟙 ((lz ≫ a) ≫ bN) ⊗≫ lz ◁ kN.hom ⊗≫ (passHead bN' μ' χ).hom ▷ a' ⊗≫ 𝟙 (l ≫ bzN' ≫ a') := by
  have h' : a ◁ μ.hom ≫ kNz.hom = (α_ a bz bN).inv ≫ kz.inv ▷ bN ≫ (α_ bz' a bN).hom ≫ bz' ◁ kN.hom ≫
      (α_ bz' bN' a').inv ≫ μ'.hom ▷ a' := by
    rw [hcomp, whiskerLeft_hom_inv_assoc]
  simp only [passHead, passCrossL, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ (χ.hom ▷ a) ▷ bN ⊗≫ l ◁ (kz.hom ▷ bN) ⊗≫ l ◁ (a ◁ μ.hom ≫ kNz.hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (χ.hom ▷ a) ▷ bN ⊗≫ l ◁ ((kz.hom ≫ kz.inv) ▷ bN) ⊗≫ l ◁ (bz' ◁ kN.hom) ⊗≫ l ◁ (μ'.hom ▷ a') ⊗≫ 𝟙 _ := by
        rw [h']
        bicategory
    _ = 𝟙 _ ⊗≫ (χ.hom ▷ (a ≫ bN) ≫ (l ≫ bz') ◁ kN.hom) ⊗≫ l ◁ (μ'.hom ▷ a') ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (lz ◁ kN.hom ≫ χ.hom ▷ (bN' ≫ a')) ⊗≫ l ◁ (μ'.hom ▷ a') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- **The passenger square of a cell that moves the box one letter RIGHT, away from the passenger**: the route gains the letter `a'`.
If the cell at the merged box is the pasting of the cell at the box and the crossing of `a'` (`hcomp`), then the passenger iso before the
cell, followed by the cell at the merged box, is the cell at the box followed by the passenger iso after it (through `a'`). -/
theorem passHead_move {Y W V U V' : C} {l lz : Y ⟶ W} {bz : W ⟶ W} (bN : W ⟶ V) {bzN : W ⟶ V} (a : V ⟶ U) (a' : W ⟶ V')
    {bz' : V' ⟶ V'} (bN' : V' ⟶ U) {bzN' : V' ⟶ U} (kN : bN ≫ a ≅ a' ≫ bN') (kz : bz ≫ a' ≅ a' ≫ bz')
    (kzN : bzN ≫ a ≅ a' ≫ bzN') (μ : bz ≫ bN ≅ bzN) (μ' : bz' ≫ bN' ≅ bzN') (χ : lz ≅ l ≫ bz)
    (hcomp : kzN.hom = μ.inv ▷ a ≫ (α_ bz bN a).hom ≫ bz ◁ kN.hom ≫ (α_ bz a' bN').inv ≫ kz.hom ▷ bN' ≫
      (α_ a' bz' bN').hom ≫ a' ◁ μ'.hom) :
    (passHead bN μ χ).hom ▷ a ⊗≫ l ◁ kzN.hom ⊗≫ 𝟙 ((l ≫ a') ≫ bzN') =
      𝟙 ((lz ≫ bN) ≫ a) ⊗≫ lz ◁ kN.hom ⊗≫ (passHead bN' μ' (passCrossL a' kz χ)).hom := by
  have h' : μ.hom ▷ a ≫ kzN.hom = (α_ bz bN a).hom ≫ bz ◁ kN.hom ≫ (α_ bz a' bN').inv ≫ kz.hom ▷ bN' ≫
      (α_ a' bz' bN').hom ≫ a' ◁ μ'.hom := by
    rw [hcomp, hom_inv_whiskerRight_assoc]
  simp only [passHead, passCrossL, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ (χ.hom ▷ bN) ▷ a ⊗≫ l ◁ (μ.hom ▷ a ≫ kzN.hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (χ.hom ▷ (bN ≫ a) ≫ (l ≫ bz) ◁ kN.hom) ⊗≫ l ◁ (kz.hom ▷ bN') ⊗≫ (l ≫ a') ◁ μ'.hom ⊗≫ 𝟙 _ := by
        rw [h']
        bicategory
    _ = 𝟙 _ ⊗≫ (lz ◁ kN.hom ≫ χ.hom ▷ (a' ≫ bN')) ⊗≫ l ◁ (kz.hom ▷ bN') ⊗≫ (l ≫ a') ◁ μ'.hom ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

end Cattrace.Passenger
