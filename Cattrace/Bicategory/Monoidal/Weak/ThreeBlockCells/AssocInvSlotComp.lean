import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeComp

/-!
# S2° toolkit (5): the inverse associator cell at a composite in the MIDDLE slot, identities outside

`a•_{(𝟙 X, f ≫ g, 𝟙 Z)}` as the pasting of `a•_{(𝟙 X, f, 𝟙 Z)}` and `a•_{(𝟙 X, g, 𝟙 Z)}` with the tensorators of the two
bracketings: the slot variant `AssocSlotComp` left open ("`a•` in slots 1 and 2 … follow the same five-line pattern when a
cell needs them"), needed by the brick `k8` of `kappaLower` (`(assocInvNat (𝟙 (P ⊗ P')) F (𝟙 R')).symm` with `F` a
composite) in the sorting of the three-block openings (`lem_three_block_openings_sort_top`, G4's bottom sorting, G2's
upper corollaries; registry `BRICKS.md`). Method as in `AssocSlotComp`: `StrongTrans.naturality_iso_comp_hom` at
`(assocEquiv B).inv` along the unit components `λ_ (𝟙 X)`, `λ_ (𝟙 Z)` that identify `(𝟙 X, f, 𝟙 Z) ≫ (𝟙 X, g, 𝟙 Z)` with
`(𝟙 X, f ≫ g, 𝟙 Z)` gives a RAW form whose constraint factors are those of `Pseudofunctor.comp` (`prodAssocInv`, `prod`,
`tensor`); two CLEAN identities rewrite them into the project's tensorators `tensorLeftComp`, `tensorRightComp`
(`lem_strong_trans_naturality_composite` (1), `mathlib_pseudofunctor_associator`, `lem_tensorator_natural`). Generic over
`MonoidalBicategoryStruct`: the weak class's pseudonaturality and bicategory coherence only, no cast and no quasistrict
field.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The source constraint of `a•` (the pseudofunctor `assocTarget`, `X ⊗ (Y ⊗ Z)`) at `(𝟙 X, f, 𝟙 Z) ≫ (𝟙 X, g, 𝟙 Z)`
against `(𝟙 X, f ≫ g, 𝟙 Z)`, in the words of the tensorators: `(tensorRightComp f g Z)⁻¹` inside the slot, then
`(tensorLeftComp X (f ⊗ₘ 𝟙 Z) (g ⊗ₘ 𝟙 Z))⁻¹`. -/
theorem assocTarget_constraint_inv_id_comp_id {X Y₀ Y₁ Y₂ Z : B} (f : Y₀ ⟶ Y₁) (g : Y₁ ⟶ Y₂) :
    (tensorFun B).map₂ ((λ_ (𝟙 X)).inv ×ₘ (tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 Z)).inv)) ≫
        (tensorFun B).map₂ (𝟙 (𝟙 X ≫ 𝟙 X) ×ₘ ((tensorFun B).mapComp (f ×ₘ 𝟙 Z) (g ×ₘ 𝟙 Z)).hom) ≫
          ((tensorFun B).mapComp (𝟙 X ×ₘ (f ⊗ₘ 𝟙 Z)) (𝟙 X ×ₘ (g ⊗ₘ 𝟙 Z))).hom =
      (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorRightComp f g Z).inv) ≫
        (tensorLeftComp X (f ⊗ₘ 𝟙 Z) (g ⊗ₘ 𝟙 Z)).inv := by
  simp only [tensorLeftComp, tensorRightComp, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv,
    Iso.refl_inv]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- The target constraint of `a•` (the pseudofunctor `assocSource`, `(X ⊗ Y) ⊗ Z`) at `(𝟙 X, f, 𝟙 Z) ≫ (𝟙 X, g, 𝟙 Z)`
against `(𝟙 X, f ≫ g, 𝟙 Z)`: `tensorRightComp (𝟙 X ⊗ₘ f) (𝟙 X ⊗ₘ g) Z` then `tensorLeftComp X f g` inside the first slot. -/
theorem assocSource_constraint_inv_id_comp_id {X Y₀ Y₁ Y₂ Z : B} (f : Y₀ ⟶ Y₁) (g : Y₁ ⟶ Y₂) :
    (((tensorFun B).mapComp ((𝟙 X ⊗ₘ f) ×ₘ 𝟙 Z) ((𝟙 X ⊗ₘ g) ×ₘ 𝟙 Z)).inv ≫
        (tensorFun B).map₂ (((tensorFun B).mapComp (𝟙 X ×ₘ f) (𝟙 X ×ₘ g)).inv ×ₘ 𝟙 (𝟙 Z ≫ 𝟙 Z))) ≫
      (tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ (𝟙 X)).hom ×ₘ 𝟙 (f ≫ g)) ×ₘ (λ_ (𝟙 Z)).hom) =
    (tensorRightComp (𝟙 X ⊗ₘ f) (𝟙 X ⊗ₘ g) Z).hom ≫
      (tensorFun B).map₂ ((tensorLeftComp X f g).hom ×ₘ 𝟙 (𝟙 Z)) := by
  simp only [tensorLeftComp, tensorRightComp, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, Category.assoc]
  simp only [← PrelaxFunctor.map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- `a•_{(𝟙 X, f ≫ g, 𝟙 Z)}` as the pasting of `a•_{(𝟙 X, f, 𝟙 Z)}`, `a•_{(𝟙 X, g, 𝟙 Z)}`, with the constraints of the
source and target pseudofunctors of `a•` written out as they come from `Pseudofunctor.comp` (the raw form of
`StrongTrans.naturality_iso_comp_hom` at `(assocEquiv B).inv`, the unit components `λ_ (𝟙 X)`, `λ_ (𝟙 Z)` transporting
`(𝟙 X, f, 𝟙 Z) ≫ (𝟙 X, g, 𝟙 Z)` to `(𝟙 X, f ≫ g, 𝟙 Z)`). -/
theorem assocInvNat_id_comp_id_raw {X Y₀ Y₁ Y₂ Z : B} (f : Y₀ ⟶ Y₁) (g : Y₁ ⟶ Y₂) :
    (assocInvNat (𝟙 X) (f ≫ g) (𝟙 Z)).hom =
      ((tensorFun B).map₂ ((λ_ (𝟙 X)).inv ×ₘ (tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 Z)).inv)) ≫
          (tensorFun B).map₂ (𝟙 (𝟙 X ≫ 𝟙 X) ×ₘ ((tensorFun B).mapComp (f ×ₘ 𝟙 Z) (g ×ₘ 𝟙 Z)).hom) ≫
            ((tensorFun B).mapComp (𝟙 X ×ₘ (f ⊗ₘ 𝟙 Z)) (𝟙 X ×ₘ (g ⊗ₘ 𝟙 Z))).hom) ▷ assocInv X Y₂ Z ≫
        (α_ _ _ _).hom ≫ (𝟙 X ⊗ₘ (f ⊗ₘ 𝟙 Z)) ◁ (assocInvNat (𝟙 X) g (𝟙 Z)).hom ≫ (α_ _ _ _).inv ≫
        (assocInvNat (𝟙 X) f (𝟙 Z)).hom ▷ ((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 Z) ≫ (α_ _ _ _).hom ≫
        assocInv X Y₀ Z ◁ ((((tensorFun B).mapComp ((𝟙 X ⊗ₘ f) ×ₘ 𝟙 Z) ((𝟙 X ⊗ₘ g) ×ₘ 𝟙 Z)).inv ≫
            (tensorFun B).map₂ (((tensorFun B).mapComp (𝟙 X ×ₘ f) (𝟙 X ×ₘ g)).inv ×ₘ 𝟙 (𝟙 Z ≫ 𝟙 Z))) ≫
          (tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ (𝟙 X)).hom ×ₘ 𝟙 (f ≫ g)) ×ₘ (λ_ (𝟙 Z)).hom)) := by
  have h := (assocEquiv B).inv.naturality_iso_comp_hom (𝟙 X ×ₘ (f ×ₘ 𝟙 Z)) (𝟙 X ×ₘ (g ×ₘ 𝟙 Z))
    ((λ_ (𝟙 X)).prod ((Iso.refl (f ≫ g)).prod (λ_ (𝟙 Z))))
  simp only [Pseudofunctor.comp_mapComp] at h
  have e : (((tensorFun B).prod (Pseudofunctor.id B)).comp (tensorFun B)).map₂Iso
      ((prodAssocInv B).mapComp (𝟙 X ×ₘ (f ×ₘ 𝟙 Z)) (𝟙 X ×ₘ (g ×ₘ 𝟙 Z))) = Iso.refl _ := by
    ext
    show (tensorFun B).map₂ (((tensorFun B).prod (Pseudofunctor.id B)).map₂ (eqToHom rfl)) = _
    rw [eqToHom_refl, PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]; rfl
  rw [e] at h
  erw [Iso.trans_hom, Iso.trans_inv, Iso.trans_inv, Iso.refl_inv, Category.comp_id] at h
  exact h

/-- S2° for the inverse associator cell with identity outer slots at a composite middle 1-cell (the brick `k8` of
`kappaLower`, `(assocInvNat (𝟙 (P ⊗ P')) F (𝟙 R')).symm` at the box `F`; the `a•` twin of `assocNat_id_comp_id_hom`):
`a•_{(𝟙 X, f ≫ g, 𝟙 Z)}` is the pasting of `a•_{(𝟙 X, f, 𝟙 Z)}` and `a•_{(𝟙 X, g, 𝟙 Z)}` with the tensorators of the two
bracketings — `(tensorRightComp f g Z)⁻¹` inside the slot then `(tensorLeftComp X (f ⊗ₘ 𝟙 Z) (g ⊗ₘ 𝟙 Z))⁻¹` on the source
side, `tensorRightComp (𝟙 X ⊗ₘ f) (𝟙 X ⊗ₘ g) Z` then `tensorLeftComp X f g` in the first slot on the target side:
`StrongTrans.naturality_comp` of `a• = (assocEquiv B).inv` transported along the unit components
(`assocInvNat_id_comp_id_raw`), the constraints identified by `assocTarget_constraint_inv_id_comp_id`,
`assocSource_constraint_inv_id_comp_id` (the pseudofunctor axioms of `⊗`, `lem_tensorator_natural`;
`lem_strong_trans_naturality_composite` (1)).
This is the hom-equation (over `MonoidalBicategoryStruct`, in the project's tensorators, every cell genuine) of the `Iso`
`Cattrace.MonoidalBicategory.assocInvNat_id_comp_id` of `Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpXiStretchT` l. 751
(the cast kit: binder `[SymmetricMonoidalBicategory B]`, stated with `tlWhisk`/`trWhisk`/`squarePaste`, proof through
`assocInvNat_comp` and `assocInvNat_natural`); hence the `_hom` suffix (Mathlib's convention for the hom-equation of an
`Iso`); this is the form the weak sorting uses. -/
theorem assocInvNat_id_comp_id_hom {X Y₀ Y₁ Y₂ Z : B} (f : Y₀ ⟶ Y₁) (g : Y₁ ⟶ Y₂) :
    (assocInvNat (𝟙 X) (f ≫ g) (𝟙 Z)).hom =
      ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorRightComp f g Z).inv) ≫
          (tensorLeftComp X (f ⊗ₘ 𝟙 Z) (g ⊗ₘ 𝟙 Z)).inv) ▷ assocInv X Y₂ Z ≫ (α_ _ _ _).hom ≫
        (𝟙 X ⊗ₘ (f ⊗ₘ 𝟙 Z)) ◁ (assocInvNat (𝟙 X) g (𝟙 Z)).hom ≫ (α_ _ _ _).inv ≫
        (assocInvNat (𝟙 X) f (𝟙 Z)).hom ▷ ((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 Z) ≫ (α_ _ _ _).hom ≫
        assocInv X Y₀ Z ◁ ((tensorRightComp (𝟙 X ⊗ₘ f) (𝟙 X ⊗ₘ g) Z).hom ≫
          (tensorFun B).map₂ ((tensorLeftComp X f g).hom ×ₘ 𝟙 (𝟙 Z))) := by
  rw [assocInvNat_id_comp_id_raw, assocTarget_constraint_inv_id_comp_id, assocSource_constraint_inv_id_comp_id]

/-- The inverse form of `assocInvNat_id_comp_id_hom`: `(a•_{(𝟙 X, f ≫ g, 𝟙 Z)})⁻¹` — the `.hom` of the brick `k8 =
(assocInvNat (𝟙 (P ⊗ P')) F (𝟙 R')).symm` of `kappaLower` — is the reversed pasting of the inverse cells with the inverse
tensorators (`Iso` calculus on the pasting of `assocInvNat_id_comp_id_hom`, read as the `Iso` `whiskerRightIso … ≪≫ α_ ≪≫ …`). -/
theorem assocInvNat_id_comp_id_inv {X Y₀ Y₁ Y₂ Z : B} (f : Y₀ ⟶ Y₁) (g : Y₁ ⟶ Y₂) :
    (assocInvNat (𝟙 X) (f ≫ g) (𝟙 Z)).inv =
      assocInv X Y₀ Z ◁ ((tensorFun B).map₂ ((tensorLeftComp X f g).inv ×ₘ 𝟙 (𝟙 Z)) ≫
          (tensorRightComp (𝟙 X ⊗ₘ f) (𝟙 X ⊗ₘ g) Z).inv) ≫ (α_ _ _ _).inv ≫
        (assocInvNat (𝟙 X) f (𝟙 Z)).inv ▷ ((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 Z) ≫ (α_ _ _ _).hom ≫
        (𝟙 X ⊗ₘ (f ⊗ₘ 𝟙 Z)) ◁ (assocInvNat (𝟙 X) g (𝟙 Z)).inv ≫ (α_ _ _ _).inv ≫
        ((tensorLeftComp X (f ⊗ₘ 𝟙 Z) (g ⊗ₘ 𝟙 Z)).hom ≫
          (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorRightComp f g Z).hom)) ▷ assocInv X Y₂ Z := by
  have hI : assocInvNat (𝟙 X) (f ≫ g) (𝟙 Z) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) (tensorRightComp f g Z).symm) ≪≫
          (tensorLeftComp X (f ⊗ₘ 𝟙 Z) (g ⊗ₘ 𝟙 Z)).symm) (assocInv X Y₂ Z) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (𝟙 X ⊗ₘ (f ⊗ₘ 𝟙 Z)) (assocInvNat (𝟙 X) g (𝟙 Z)) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (assocInvNat (𝟙 X) f (𝟙 Z)) ((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 Z) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (assocInv X Y₀ Z) (tensorRightComp (𝟙 X ⊗ₘ f) (𝟙 X ⊗ₘ g) Z ≪≫
          (tensorFun B).map₂Iso (Iso.prod (tensorLeftComp X f g) (Iso.refl (𝟙 Z)))) := by
    ext
    rw [assocInvNat_id_comp_id_hom]
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
      Iso.prod_hom, Iso.refl_hom]
  rw [hI]
  simp only [Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_inv, Iso.refl_inv, Category.assoc]

end Cattrace.MonoidalBicategory
