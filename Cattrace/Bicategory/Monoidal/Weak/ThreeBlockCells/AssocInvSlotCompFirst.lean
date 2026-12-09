import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocSlotComp

/-!
# S2 toolkit (7): the inverse associator cell at a composite in the FIRST slot, identities in the others

`a•_{(f ≫ g, 𝟙 Y, 𝟙 Z)}` as the pasting of `a•_{(f, 𝟙 Y, 𝟙 Z)}`, `a•_{(g, 𝟙 Y, 𝟙 Z)}` with the constraints of the two bracketings — the
lower side's `k12` at the composite box `G` of `κ^{(b)}` (`assocInvNat (G ⊗ₘ 𝟙 S') (𝟙 S) (𝟙 R')`, once the slot `G ⊗ₘ 𝟙 S'` is split by
`tensorRightComp`; `lem_three_block_openings_sort_bot` step S2). The five-line pattern of `AssocSlotComp` ("the remaining slot variants
… follow the same five-line pattern when a cell needs them"): `StrongTrans.naturality_iso_comp_hom` at `(assocEquiv B).inv` along the
unit components `λ_ (𝟙 Y)`, `λ_ (𝟙 Z)`, the constraints identified with the tensorators (`assocTarget_constraint_comp_id_id`,
`assocSource_constraint_comp_id_id` of `AssocSlotComp`, read for `a•` with source and target exchanged). Generic over
`MonoidalBicategoryStruct`. MF's `AssocInvSlotComp` (G3) holds the SECOND-slot variant `assocInvNat_id_comp_id_hom` (k8); this module the
first slot.

G4 hand SB (text protocol for G2), 2026-11-14.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The source constraint of `a•` (the pseudofunctor `assocTarget`) at `(f, 𝟙 Y, 𝟙 Z) ≫ (g, 𝟙 Y, 𝟙 Z)` against `(f ≫ g, 𝟙 Y, 𝟙 Z)`:
the identity slot `𝟙 Y ⊗ₘ 𝟙 Z` split by `λ_ (𝟙 Y)` and `(tensorRightComp (𝟙 Y) (𝟙 Y) Z)⁻¹` inside the second slot, then the tensorator of
`⊗` (the inverse of `AssocSlotComp.assocTarget_constraint_comp_id_id`, read factor by factor). -/
theorem assocTarget_constraint_inv_comp_id_id {X₀ X₁ X₂ Y Z : B} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) :
    (tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ (tensorFun B).map₂ ((λ_ (𝟙 Y)).inv ×ₘ (λ_ (𝟙 Z)).inv)) ≫
        (tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ ((tensorFun B).mapComp (𝟙 Y ×ₘ 𝟙 Z) (𝟙 Y ×ₘ 𝟙 Z)).hom) ≫
          ((tensorFun B).mapComp (f ×ₘ (𝟙 Y ⊗ₘ 𝟙 Z)) (g ×ₘ (𝟙 Y ⊗ₘ 𝟙 Z))).hom =
      (tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ ((tensorFun B).map₂ ((λ_ (𝟙 Y)).inv ×ₘ 𝟙 (𝟙 Z)) ≫
          (tensorRightComp (𝟙 Y) (𝟙 Y) Z).inv)) ≫
        ((tensorFun B).mapComp (f ×ₘ (𝟙 Y ⊗ₘ 𝟙 Z)) (g ×ₘ (𝟙 Y ⊗ₘ 𝟙 Z))).hom := by
  simp only [tensorRightComp, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- The target constraint of `a•` (the pseudofunctor `assocSource`) at `(f, 𝟙 Y, 𝟙 Z) ≫ (g, 𝟙 Y, 𝟙 Z)`: the tensorators
`tensorRightComp (f ⊗ₘ 𝟙 Y) (g ⊗ₘ 𝟙 Y) Z` then `tensorRightComp f g Y` in the first slot (the inverse of
`AssocSlotComp.assocSource_constraint_comp_id_id`, read factor by factor). -/
theorem assocSource_constraint_inv_comp_id_id {X₀ X₁ X₂ Y Z : B} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) :
    (((tensorFun B).mapComp ((f ⊗ₘ 𝟙 Y) ×ₘ 𝟙 Z) ((g ⊗ₘ 𝟙 Y) ×ₘ 𝟙 Z)).inv ≫
        (tensorFun B).map₂ (((tensorFun B).mapComp (f ×ₘ 𝟙 Y) (g ×ₘ 𝟙 Y)).inv ×ₘ 𝟙 (𝟙 Z ≫ 𝟙 Z))) ≫
      (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 Y)).hom) ×ₘ (λ_ (𝟙 Z)).hom) =
    (tensorRightComp (f ⊗ₘ 𝟙 Y) (g ⊗ₘ 𝟙 Y) Z).hom ≫ (tensorFun B).map₂ ((tensorRightComp f g Y).hom ×ₘ 𝟙 (𝟙 Z)) := by
  simp only [tensorRightComp, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    Category.assoc]
  simp only [← PrelaxFunctor.map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- `a•_{(f ≫ g, 𝟙 Y, 𝟙 Z)}` as the pasting of `a•_{(f, 𝟙 Y, 𝟙 Z)}`, `a•_{(g, 𝟙 Y, 𝟙 Z)}`, raw constraints (the form of
`StrongTrans.naturality_iso_comp_hom` at `(assocEquiv B).inv` along the unit components `λ_ (𝟙 Y)`, `λ_ (𝟙 Z)`, with the
constraints of `Pseudofunctor.comp` written out). -/
theorem assocInvNat_comp_id_id_raw {X₀ X₁ X₂ Y Z : B} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) :
    (assocInvNat (f ≫ g) (𝟙 Y) (𝟙 Z)).hom =
      ((tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ (tensorFun B).map₂ ((λ_ (𝟙 Y)).inv ×ₘ (λ_ (𝟙 Z)).inv)) ≫
          (tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ ((tensorFun B).mapComp (𝟙 Y ×ₘ 𝟙 Z) (𝟙 Y ×ₘ 𝟙 Z)).hom) ≫
            ((tensorFun B).mapComp (f ×ₘ (𝟙 Y ⊗ₘ 𝟙 Z)) (g ×ₘ (𝟙 Y ⊗ₘ 𝟙 Z))).hom) ▷ assocInv X₂ Y Z ≫
        (α_ _ _ _).hom ≫ (f ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 Z)) ◁ (assocInvNat g (𝟙 Y) (𝟙 Z)).hom ≫ (α_ _ _ _).inv ≫
        (assocInvNat f (𝟙 Y) (𝟙 Z)).hom ▷ ((g ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ≫ (α_ _ _ _).hom ≫
        assocInv X₀ Y Z ◁ ((((tensorFun B).mapComp ((f ⊗ₘ 𝟙 Y) ×ₘ 𝟙 Z) ((g ⊗ₘ 𝟙 Y) ×ₘ 𝟙 Z)).inv ≫
            (tensorFun B).map₂ (((tensorFun B).mapComp (f ×ₘ 𝟙 Y) (g ×ₘ 𝟙 Y)).inv ×ₘ 𝟙 (𝟙 Z ≫ 𝟙 Z))) ≫
          (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 Y)).hom) ×ₘ (λ_ (𝟙 Z)).hom)) := by
  have h := (assocEquiv B).inv.naturality_iso_comp_hom (f ×ₘ (𝟙 Y ×ₘ 𝟙 Z)) (g ×ₘ (𝟙 Y ×ₘ 𝟙 Z))
    ((Iso.refl (f ≫ g)).prod ((λ_ (𝟙 Y)).prod (λ_ (𝟙 Z))))
  simp only [Pseudofunctor.comp_mapComp] at h
  have e : (((tensorFun B).prod (Pseudofunctor.id B)).comp (tensorFun B)).map₂Iso
      ((prodAssocInv B).mapComp (f ×ₘ (𝟙 Y ×ₘ 𝟙 Z)) (g ×ₘ (𝟙 Y ×ₘ 𝟙 Z))) = Iso.refl _ := by
    ext
    show (tensorFun B).map₂ (((tensorFun B).prod (Pseudofunctor.id B)).map₂ (eqToHom rfl)) = _
    rw [eqToHom_refl, PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]; rfl
  rw [e] at h
  erw [Iso.trans_hom, Iso.trans_inv, Iso.trans_inv, Iso.refl_inv, Category.comp_id] at h
  exact h

/-- S2 for the inverse associator cell at a composite in the FIRST slot, identities in the others (the lower `k12` at the box
`G`): `a•_{(f ≫ g, 𝟙 Y, 𝟙 Z)}` is the pasting of `a•_{(f, 𝟙 Y, 𝟙 Z)}` and `a•_{(g, 𝟙 Y, 𝟙 Z)}`, the source side split by the inverse of the
merge of the identity slot (`λ_ (𝟙 Y)`, `tensorRightComp (𝟙 Y) (𝟙 Y) Z`) and the tensorator of `⊗` at `(f, U_Y ⊗ U_Z), (g, U_Y ⊗ U_Z)`,
the target side merged by `tensorRightComp (f ⊗ₘ 𝟙 Y) (g ⊗ₘ 𝟙 Y) Z` then `tensorRightComp f g Y` in the first slot:
`StrongTrans.naturality_comp` of `a• = (assocEquiv B).inv` transported along the unit components (`assocInvNat_comp_id_id_raw`), the
constraints identified by `assocTarget_constraint_inv_comp_id_id`, `assocSource_constraint_inv_comp_id_id`. -/
theorem assocInvNat_comp_id_id {X₀ X₁ X₂ Y Z : B} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) :
    (assocInvNat (f ≫ g) (𝟙 Y) (𝟙 Z)).hom =
      ((tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ ((tensorFun B).map₂ ((λ_ (𝟙 Y)).inv ×ₘ 𝟙 (𝟙 Z)) ≫
            (tensorRightComp (𝟙 Y) (𝟙 Y) Z).inv)) ≫
          ((tensorFun B).mapComp (f ×ₘ (𝟙 Y ⊗ₘ 𝟙 Z)) (g ×ₘ (𝟙 Y ⊗ₘ 𝟙 Z))).hom) ▷ assocInv X₂ Y Z ≫
        (α_ _ _ _).hom ≫ (f ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 Z)) ◁ (assocInvNat g (𝟙 Y) (𝟙 Z)).hom ≫ (α_ _ _ _).inv ≫
        (assocInvNat f (𝟙 Y) (𝟙 Z)).hom ▷ ((g ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ≫ (α_ _ _ _).hom ≫
        assocInv X₀ Y Z ◁ ((tensorRightComp (f ⊗ₘ 𝟙 Y) (g ⊗ₘ 𝟙 Y) Z).hom ≫
          (tensorFun B).map₂ ((tensorRightComp f g Y).hom ×ₘ 𝟙 (𝟙 Z))) := by
  rw [assocInvNat_comp_id_id_raw, assocTarget_constraint_inv_comp_id_id, assocSource_constraint_inv_comp_id_id]

end Cattrace.MonoidalBicategory
