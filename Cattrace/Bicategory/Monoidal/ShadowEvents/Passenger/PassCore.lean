import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# The passenger core of a word, and its square with a box-moving cell (abstract, any bicategory)

Three cells and two theorems over an ARBITRARY bicategory, Mathlib only, proved, no `sorry` (proved by SHEAF G4 hand PK, 2026-12-02).
A PASSENGER is a 1-cell `z` that travels from a far letter of a word to the box letter it joins. In a word `a ⊙ b_N ⊙ r_z`, with `b_N`
the box letter and `r_z` the rest holding the passenger, the passenger iso is `passCore`: the rest gives up the passenger letter `b_z`
(`χ : r_z ≅ b_z ⊙ r`, the CROSSING of the letters between), and `b_z` joins the box letter (`μ : b_N ⊙ b_z ≅ b_{N⊙z}`, the MERGE).
`passCross` is the crossing of one more letter, `passTail` the passenger iso of a word whose first letter is the box letter.

* `passCore_move`: a cell `k_N : a ⊙ b_N ≅ b'_N ⊙ a'` that moves the box one letter to the left makes the letter `a'` a new letter of
  the route; the passenger crosses it by the same cell at `z`. If the cell at the composite box is the pasting of the cells at the
  two boxes (the hypothesis `hcomp`: the composition lemma of the cell), the two passenger isos commute with the cell.
* `passCore_merge`: the same for a cell that merges the box letter with the letter before it (no new letter on the route).

**Proof.** Each is the hypothesis pasted with one interchange (`whisker_exchange`); no coherence beyond the bicategory's.

**Source.** No document states it; it is the agents' bookkeeping (the passenger calculus of G4's direct route for the weak big
square). **Consumers.** The passenger squares of the raw lower rearrangement of the shadow, in later modules of
`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.Passenger

variable {C : Type u} [Bicategory.{w, v} C]

/-- The passenger iso of a word `(a ⊙ b_N) ⊙ r_z`: the rest gives up the passenger letter (`χ`), which joins the box letter (`μ`). -/
def passCore {U V W Y : C} (a : U ⟶ V) (bN : V ⟶ W) {bz : W ⟶ W} {bNz : V ⟶ W} (μ : bN ≫ bz ≅ bNz) {r rz : W ⟶ Y}
    (χ : rz ≅ bz ≫ r) : (a ≫ bN) ≫ rz ≅ (a ≫ bNz) ≫ r :=
  whiskerLeftIso (a ≫ bN) χ ≪≫ (α_ (a ≫ bN) bz r).symm ≪≫ whiskerRightIso (α_ a bN bz ≪≫ whiskerLeftIso a μ) r

/-- The crossing of one more letter `a'` of the route, by a cell `k_z : a' ⊙ b_z ≅ b'_z ⊙ a'`. -/
def passCross {V' W Y : C} (a' : V' ⟶ W) {bz : W ⟶ W} {bz' : V' ⟶ V'} (kz : a' ≫ bz ≅ bz' ≫ a') {r rz : W ⟶ Y}
    (χ : rz ≅ bz ≫ r) : a' ≫ rz ≅ bz' ≫ (a' ≫ r) :=
  whiskerLeftIso a' χ ≪≫ (α_ a' bz r).symm ≪≫ whiskerRightIso kz r ≪≫ α_ bz' a' r

/-- **The passenger square of a box-moving cell.** If the cell at the composite box is the pasting of the cells at the box and at the
passenger (`hcomp`), then the passenger core before the cell, followed by the cell at the composite box, is the cell at the box
followed by the passenger core after it (whose route has the new letter `a'`). -/
theorem passCore_move {U₀ U V W V' Y : C} (a₁ : U₀ ⟶ U) (a : U ⟶ V) (bN : V ⟶ W) {bz : W ⟶ W} {bNz : V ⟶ W}
    (bN' : U ⟶ V') {bz' : V' ⟶ V'} {bNz' : U ⟶ V'} (a' : V' ⟶ W) {r rz : W ⟶ Y}
    (kN : a ≫ bN ≅ bN' ≫ a') (kz : a' ≫ bz ≅ bz' ≫ a') (kNz : a ≫ bNz ≅ bNz' ≫ a')
    (μ : bN ≫ bz ≅ bNz) (μ' : bN' ≫ bz' ≅ bNz') (χ : rz ≅ bz ≫ r)
    (hcomp : kNz.hom = a ◁ μ.inv ≫ (α_ a bN bz).inv ≫ kN.hom ▷ bz ≫ (α_ bN' a' bz).hom ≫ bN' ◁ kz.hom ≫
      (α_ bN' bz' a').inv ≫ μ'.hom ▷ a') :
    a₁ ◁ (passCore a bN μ χ).hom ≫ a₁ ◁ (kNz.hom ▷ r) ⊗≫ 𝟙 ((a₁ ≫ bNz') ≫ (a' ≫ r)) =
      a₁ ◁ (kN.hom ▷ rz) ⊗≫ (passCore a₁ bN' μ' (passCross a' kz χ)).hom := by
  have h' : a ◁ μ.hom ≫ kNz.hom = (α_ a bN bz).inv ≫ kN.hom ▷ bz ≫ (α_ bN' a' bz).hom ≫ bN' ◁ kz.hom ≫
      (α_ bN' bz' a').inv ≫ μ'.hom ▷ a' := by
    rw [hcomp, whiskerLeft_hom_inv_assoc]
  simp only [passCore, passCross, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ a₁ ◁ ((a ≫ bN) ◁ χ.hom) ⊗≫ a₁ ◁ ((a ◁ μ.hom ≫ kNz.hom) ▷ r) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ a₁ ◁ ((a ≫ bN) ◁ χ.hom ≫ kN.hom ▷ (bz ≫ r)) ⊗≫ a₁ ◁ (bN' ◁ (kz.hom ▷ r)) ⊗≫
          a₁ ◁ ((μ'.hom ▷ a') ▷ r) ⊗≫ 𝟙 _ := by
        rw [h']
        bicategory
    _ = 𝟙 _ ⊗≫ a₁ ◁ (kN.hom ▷ rz ≫ (bN' ≫ a') ◁ χ.hom) ⊗≫ a₁ ◁ (bN' ◁ (kz.hom ▷ r)) ⊗≫
          a₁ ◁ ((μ'.hom ▷ a') ▷ r) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- The passenger iso of a word `b_N ⊙ r_z` whose first letter is the box letter. -/
def passTail {V W Y : C} (bN : V ⟶ W) {bz : W ⟶ W} {bNz : V ⟶ W} (μ : bN ≫ bz ≅ bNz) {r rz : W ⟶ Y}
    (χ : rz ≅ bz ≫ r) : bN ≫ rz ≅ bNz ≫ r :=
  whiskerLeftIso bN χ ≪≫ (α_ bN bz r).symm ≪≫ whiskerRightIso μ r

/-- **The passenger square of a cell that merges the box letter with the letter before it** (no new letter on the route): if the
cell at the composite box is the cell at the box followed by the merge (`hcomp`), the passenger core before the cell, followed by the
cell at the composite box, is the cell at the box followed by the crossing and the merge after it. -/
theorem passCore_merge {U V W Y : C} (a : U ⟶ V) (bN : V ⟶ W) {bz : W ⟶ W} {bNz : V ⟶ W} {cN cNz : U ⟶ W}
    {r rz : W ⟶ Y} (kN : a ≫ bN ≅ cN) (kNz : a ≫ bNz ≅ cNz) (μ : bN ≫ bz ≅ bNz) (μ' : cN ≫ bz ≅ cNz) (χ : rz ≅ bz ≫ r)
    (hcomp : kNz.hom = a ◁ μ.inv ≫ (α_ a bN bz).inv ≫ kN.hom ▷ bz ≫ μ'.hom) :
    (passCore a bN μ χ).hom ≫ kNz.hom ▷ r = kN.hom ▷ rz ≫ cN ◁ χ.hom ≫ (α_ cN bz r).inv ≫ μ'.hom ▷ r := by
  have h' : a ◁ μ.hom ≫ kNz.hom = (α_ a bN bz).inv ≫ kN.hom ▷ bz ≫ μ'.hom := by
    rw [hcomp, whiskerLeft_hom_inv_assoc]
  simp only [passCore, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ (a ≫ bN) ◁ χ.hom ⊗≫ (a ◁ μ.hom ≫ kNz.hom) ▷ r ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((a ≫ bN) ◁ χ.hom ≫ kN.hom ▷ (bz ≫ r)) ⊗≫ μ'.hom ▷ r ⊗≫ 𝟙 _ := by
        rw [h']
        bicategory
    _ = 𝟙 _ ⊗≫ (kN.hom ▷ rz ≫ cN ◁ χ.hom) ⊗≫ μ'.hom ▷ r ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

end Cattrace.Passenger
