import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeComp

/-!
# S2° toolkit (4): the associator cells at a composite 1-cell in one slot, identities in the others

The second S2° brick bc left open (REPORT_TWINPREP.md, scratch/brick11.lean) and the k11 bricks: the pseudonaturality
2-cells `assocNat`, `assocInvNat` of `a`, `a•` at `(𝟙 X, f ≫ g, 𝟙 Z)` (`k8`/`k12` and their mirrors), at `(f ≫ g, 𝟙 Y, 𝟙 Z)`
(the lower `k11`) and at `(𝟙 X, 𝟙 Y, f ≫ g)` (the upper `k11Mirror`), as the pastings of the cells at `f` and `g` with the
tensorators of the two bracketings (`lem_strong_trans_naturality_composite` (1), `mathlib_pseudofunctor_associator`,
`lem_tensorator_natural`). Method, the same for every slot: `StrongTrans.naturality_iso_comp_hom` at `(assocEquiv B).hom`
(resp. `.inv`) along the unit components `λ_ (𝟙 X)`, `λ_ (𝟙 Z)` that identify `(𝟙 X, f, 𝟙 Z) ≫ (𝟙 X, g, 𝟙 Z)` with
`(𝟙 X, f ≫ g, 𝟙 Z)` gives a RAW form whose constraint factors are those of `Pseudofunctor.comp` (`prodAssocInv`, `prod`,
`tensor`); two CLEAN identities per slot rewrite them into the project's tensorators. Generic over `MonoidalBicategoryStruct`.
The remaining slot variants (`a•` in slots 1 and 2, `a` in slot 3) follow the same five-line pattern when a cell needs them.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The source constraint of `a` at `(𝟙 X, f, 𝟙 Z) ≫ (𝟙 X, g, 𝟙 Z)` against `(𝟙 X, f ≫ g, 𝟙 Z)`, in the words of the
tensorators: `(tensorLeftComp X f g)⁻¹` in the first slot, then `(tensorRightComp (𝟙 X ⊗ₘ f) (𝟙 X ⊗ₘ g) Z)⁻¹`. -/
theorem assocSource_constraint_id_comp_id {X Y₀ Y₁ Y₂ Z : B} (f : Y₀ ⟶ Y₁) (g : Y₁ ⟶ Y₂) :
    (tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ (𝟙 X)).inv ×ₘ 𝟙 (f ≫ g)) ×ₘ (λ_ (𝟙 Z)).inv) ≫
        (tensorFun B).map₂ (((tensorFun B).mapComp (𝟙 X ×ₘ f) (𝟙 X ×ₘ g)).hom ×ₘ 𝟙 (𝟙 Z ≫ 𝟙 Z)) ≫
          ((tensorFun B).mapComp ((𝟙 X ⊗ₘ f) ×ₘ 𝟙 Z) ((𝟙 X ⊗ₘ g) ×ₘ 𝟙 Z)).hom =
      (tensorFun B).map₂ ((tensorLeftComp X f g).inv ×ₘ 𝟙 (𝟙 Z)) ≫ (tensorRightComp (𝟙 X ⊗ₘ f) (𝟙 X ⊗ₘ g) Z).inv := by
  simp only [tensorLeftComp, tensorRightComp, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv,
    Iso.refl_inv]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- The target constraint of `a` at `(𝟙 X, f, 𝟙 Z) ≫ (𝟙 X, g, 𝟙 Z)` against `(𝟙 X, f ≫ g, 𝟙 Z)`:
`tensorLeftComp X (f ⊗ₘ 𝟙 Z) (g ⊗ₘ 𝟙 Z)` then `tensorRightComp f g Z` inside the second slot. -/
theorem assocTarget_constraint_id_comp_id {X Y₀ Y₁ Y₂ Z : B} (f : Y₀ ⟶ Y₁) (g : Y₁ ⟶ Y₂) :
    (((tensorFun B).mapComp (𝟙 X ×ₘ (f ⊗ₘ 𝟙 Z)) (𝟙 X ×ₘ (g ⊗ₘ 𝟙 Z))).inv ≫
        (tensorFun B).map₂ (𝟙 (𝟙 X ≫ 𝟙 X) ×ₘ ((tensorFun B).mapComp (f ×ₘ 𝟙 Z) (g ×ₘ 𝟙 Z)).inv)) ≫
      (tensorFun B).map₂ ((λ_ (𝟙 X)).hom ×ₘ (tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 Z)).hom)) =
    (tensorLeftComp X (f ⊗ₘ 𝟙 Z) (g ⊗ₘ 𝟙 Z)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorRightComp f g Z).hom) := by
  simp only [tensorLeftComp, tensorRightComp, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, Category.assoc]
  simp only [← PrelaxFunctor.map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- `a_{(𝟙 X, f ≫ g, 𝟙 Z)}` as the pasting of `a_{(𝟙 X, f, 𝟙 Z)}` and `a_{(𝟙 X, g, 𝟙 Z)}`, with the constraints of the
source and target pseudofunctors of `a` written out as they come from `Pseudofunctor.comp` (the raw form of
`StrongTrans.naturality_iso_comp_hom` at `(assocEquiv B).hom`, the unit components `λ_ (𝟙 X)`, `λ_ (𝟙 Z)` transporting
`(𝟙 X, f, 𝟙 Z) ≫ (𝟙 X, g, 𝟙 Z)` to `(𝟙 X, f ≫ g, 𝟙 Z)`). -/
theorem assocNat_id_comp_id_raw {X Y₀ Y₁ Y₂ Z : B} (f : Y₀ ⟶ Y₁) (g : Y₁ ⟶ Y₂) :
    (assocNat (𝟙 X) (f ≫ g) (𝟙 Z)).hom =
      ((tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ (𝟙 X)).inv ×ₘ 𝟙 (f ≫ g)) ×ₘ (λ_ (𝟙 Z)).inv) ≫
          (tensorFun B).map₂ (((tensorFun B).mapComp (𝟙 X ×ₘ f) (𝟙 X ×ₘ g)).hom ×ₘ 𝟙 (𝟙 Z ≫ 𝟙 Z)) ≫
            ((tensorFun B).mapComp ((𝟙 X ⊗ₘ f) ×ₘ 𝟙 Z) ((𝟙 X ⊗ₘ g) ×ₘ 𝟙 Z)).hom) ▷ assoc X Y₂ Z ≫
        (α_ _ _ _).hom ≫ ((𝟙 X ⊗ₘ f) ⊗ₘ 𝟙 Z) ◁ (assocNat (𝟙 X) g (𝟙 Z)).hom ≫ (α_ _ _ _).inv ≫
        (assocNat (𝟙 X) f (𝟙 Z)).hom ▷ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 Z)) ≫ (α_ _ _ _).hom ≫
        assoc X Y₀ Z ◁ ((((tensorFun B).mapComp (𝟙 X ×ₘ (f ⊗ₘ 𝟙 Z)) (𝟙 X ×ₘ (g ⊗ₘ 𝟙 Z))).inv ≫
            (tensorFun B).map₂ (𝟙 (𝟙 X ≫ 𝟙 X) ×ₘ ((tensorFun B).mapComp (f ×ₘ 𝟙 Z) (g ×ₘ 𝟙 Z)).inv)) ≫
          (tensorFun B).map₂ ((λ_ (𝟙 X)).hom ×ₘ (tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 Z)).hom))) := by
  have h := (assocEquiv B).hom.naturality_iso_comp_hom (𝟙 X ×ₘ (f ×ₘ 𝟙 Z)) (𝟙 X ×ₘ (g ×ₘ 𝟙 Z))
    ((λ_ (𝟙 X)).prod ((Iso.refl (f ≫ g)).prod (λ_ (𝟙 Z))))
  simp only [Pseudofunctor.comp_mapComp] at h
  have e : (((tensorFun B).prod (Pseudofunctor.id B)).comp (tensorFun B)).map₂Iso
      ((prodAssocInv B).mapComp (𝟙 X ×ₘ (f ×ₘ 𝟙 Z)) (𝟙 X ×ₘ (g ×ₘ 𝟙 Z))) = Iso.refl _ := by
    ext
    show (tensorFun B).map₂ (((tensorFun B).prod (Pseudofunctor.id B)).map₂ (eqToHom rfl)) = _
    rw [eqToHom_refl, PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]; rfl
  rw [e] at h
  erw [Iso.trans_hom, Iso.trans_hom, Iso.refl_hom, Category.id_comp] at h
  exact h

/-- S2° for the associator cell with identity outer slots at a composite middle 1-cell (`k8Mirror` at the box `F`,
`k12Mirror` at the box `G` after the slot is split, their lower originals `k8`, `k12`): `a_{(𝟙 X, f ≫ g, 𝟙 Z)}` is the
pasting of `a_{(𝟙 X, f, 𝟙 Z)}` and `a_{(𝟙 X, g, 𝟙 Z)}` with the tensorators of the two bracketings — `(tensorLeftComp X f g)⁻¹`
in the first slot then `(tensorRightComp (𝟙 X ⊗ₘ f) (𝟙 X ⊗ₘ g) Z)⁻¹` on the source side, `tensorLeftComp X (f ⊗ₘ 𝟙 Z)
(g ⊗ₘ 𝟙 Z)` then `tensorRightComp f g Z` in the second slot on the target side: `StrongTrans.naturality_comp` of
`a = (assocEquiv B).hom` transported along the unit components (`assocNat_id_comp_id_raw`), the constraints
identified by `assocSource_constraint_id_comp_id`, `assocTarget_constraint_id_comp_id` (the pseudofunctor axioms of `⊗`,
`lem_tensorator_natural`; `lem_strong_trans_naturality_composite` (1)).
This is the hom-component (over `MonoidalBicategoryStruct`, in the project's tensorators) of the `Iso` `Cattrace.BraidedMonoidalBicategory.assocNat_id_comp_id` of `Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpXiStretch` l. 610 (binder `[SyllepticMonoidalBicategory B]`, proof cast-free via SlotRemovalSteps' `assocNat_comp`); hence the `_hom` suffix (Mathlib's convention for the hom-equation of an `Iso`); this is the form the weak sorting uses. -/
theorem assocNat_id_comp_id_hom {X Y₀ Y₁ Y₂ Z : B} (f : Y₀ ⟶ Y₁) (g : Y₁ ⟶ Y₂) :
    (assocNat (𝟙 X) (f ≫ g) (𝟙 Z)).hom =
      ((tensorFun B).map₂ ((tensorLeftComp X f g).inv ×ₘ 𝟙 (𝟙 Z)) ≫
          (tensorRightComp (𝟙 X ⊗ₘ f) (𝟙 X ⊗ₘ g) Z).inv) ▷ assoc X Y₂ Z ≫ (α_ _ _ _).hom ≫
        ((𝟙 X ⊗ₘ f) ⊗ₘ 𝟙 Z) ◁ (assocNat (𝟙 X) g (𝟙 Z)).hom ≫ (α_ _ _ _).inv ≫
        (assocNat (𝟙 X) f (𝟙 Z)).hom ▷ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 Z)) ≫ (α_ _ _ _).hom ≫
        assoc X Y₀ Z ◁ ((tensorLeftComp X (f ⊗ₘ 𝟙 Z) (g ⊗ₘ 𝟙 Z)).hom ≫
          (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorRightComp f g Z).hom)) := by
  rw [assocNat_id_comp_id_raw, assocSource_constraint_id_comp_id, assocTarget_constraint_id_comp_id]


/-- The source constraint of `a` at `(f, 𝟙 Y, 𝟙 Z) ≫ (g, 𝟙 Y, 𝟙 Z)` against `(f ≫ g, 𝟙 Y, 𝟙 Z)`, in the words of the
tensorators (`tensorRightComp` twice). -/
theorem assocSource_constraint_comp_id_id {X₀ X₁ X₂ Y Z : B} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) :
    (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 Y)).inv) ×ₘ (λ_ (𝟙 Z)).inv) ≫
        (tensorFun B).map₂ (((tensorFun B).mapComp (f ×ₘ 𝟙 Y) (g ×ₘ 𝟙 Y)).hom ×ₘ 𝟙 (𝟙 Z ≫ 𝟙 Z)) ≫
          ((tensorFun B).mapComp ((f ⊗ₘ 𝟙 Y) ×ₘ 𝟙 Z) ((g ⊗ₘ 𝟙 Y) ×ₘ 𝟙 Z)).hom =
      (tensorFun B).map₂ ((tensorRightComp f g Y).inv ×ₘ 𝟙 (𝟙 Z)) ≫ (tensorRightComp (f ⊗ₘ 𝟙 Y) (g ⊗ₘ 𝟙 Y) Z).inv := by
  simp only [tensorRightComp, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- The target constraint of `a` at `(f, 𝟙 Y, 𝟙 Z) ≫ (g, 𝟙 Y, 𝟙 Z)`: the identity slot `𝟙 Y ⊗ₘ 𝟙 Z` is merged by
`tensorRightComp (𝟙 Y) (𝟙 Y) Z` and `λ_ (𝟙 Y)` (the per-cell corollary meets `tensorIdRight` here). -/
theorem assocTarget_constraint_comp_id_id {X₀ X₁ X₂ Y Z : B} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) :
    (((tensorFun B).mapComp (f ×ₘ (𝟙 Y ⊗ₘ 𝟙 Z)) (g ×ₘ (𝟙 Y ⊗ₘ 𝟙 Z))).inv ≫
        (tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ ((tensorFun B).mapComp (𝟙 Y ×ₘ 𝟙 Z) (𝟙 Y ×ₘ 𝟙 Z)).inv)) ≫
      (tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ (tensorFun B).map₂ ((λ_ (𝟙 Y)).hom ×ₘ (λ_ (𝟙 Z)).hom)) =
    ((tensorFun B).mapComp (f ×ₘ (𝟙 Y ⊗ₘ 𝟙 Z)) (g ×ₘ (𝟙 Y ⊗ₘ 𝟙 Z))).inv ≫
      (tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ ((tensorRightComp (𝟙 Y) (𝟙 Y) Z).hom ≫
        (tensorFun B).map₂ ((λ_ (𝟙 Y)).hom ×ₘ 𝟙 (𝟙 Z)))) := by
  simp only [tensorRightComp, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    Category.assoc]
  simp only [← PrelaxFunctor.map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- `a_{(f ≫ g, 𝟙 Y, 𝟙 Z)}` as the pasting of `a_{(f, 𝟙 Y, 𝟙 Z)}`, `a_{(g, 𝟙 Y, 𝟙 Z)}`, raw constraints. -/
theorem assocNat_comp_id_id_raw {X₀ X₁ X₂ Y Z : B} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) :
    (assocNat (f ≫ g) (𝟙 Y) (𝟙 Z)).hom =
      ((tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 Y)).inv) ×ₘ (λ_ (𝟙 Z)).inv) ≫
          (tensorFun B).map₂ (((tensorFun B).mapComp (f ×ₘ 𝟙 Y) (g ×ₘ 𝟙 Y)).hom ×ₘ 𝟙 (𝟙 Z ≫ 𝟙 Z)) ≫
            ((tensorFun B).mapComp ((f ⊗ₘ 𝟙 Y) ×ₘ 𝟙 Z) ((g ⊗ₘ 𝟙 Y) ×ₘ 𝟙 Z)).hom) ▷ assoc X₂ Y Z ≫
        (α_ _ _ _).hom ≫ ((f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ◁ (assocNat g (𝟙 Y) (𝟙 Z)).hom ≫ (α_ _ _ _).inv ≫
        (assocNat f (𝟙 Y) (𝟙 Z)).hom ▷ (g ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 Z)) ≫ (α_ _ _ _).hom ≫
        assoc X₀ Y Z ◁ ((((tensorFun B).mapComp (f ×ₘ (𝟙 Y ⊗ₘ 𝟙 Z)) (g ×ₘ (𝟙 Y ⊗ₘ 𝟙 Z))).inv ≫
            (tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ ((tensorFun B).mapComp (𝟙 Y ×ₘ 𝟙 Z) (𝟙 Y ×ₘ 𝟙 Z)).inv)) ≫
          (tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ (tensorFun B).map₂ ((λ_ (𝟙 Y)).hom ×ₘ (λ_ (𝟙 Z)).hom))) := by
  have h := (assocEquiv B).hom.naturality_iso_comp_hom (f ×ₘ (𝟙 Y ×ₘ 𝟙 Z)) (g ×ₘ (𝟙 Y ×ₘ 𝟙 Z))
    ((Iso.refl (f ≫ g)).prod ((λ_ (𝟙 Y)).prod (λ_ (𝟙 Z))))
  simp only [Pseudofunctor.comp_mapComp] at h
  have e : (((tensorFun B).prod (Pseudofunctor.id B)).comp (tensorFun B)).map₂Iso
      ((prodAssocInv B).mapComp (f ×ₘ (𝟙 Y ×ₘ 𝟙 Z)) (g ×ₘ (𝟙 Y ×ₘ 𝟙 Z))) = Iso.refl _ := by
    ext
    show (tensorFun B).map₂ (((tensorFun B).prod (Pseudofunctor.id B)).map₂ (eqToHom rfl)) = _
    rw [eqToHom_refl, PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]; rfl
  rw [e] at h
  erw [Iso.trans_hom, Iso.trans_hom, Iso.refl_hom, Category.id_comp] at h
  exact h

/-- S2° for the associator cell at a composite in the FIRST slot, identities in the others (the lower side's `k11` at the
box `G`: `assocNat G 1 1` with `tensorIdRight`): `a_{(f ≫ g, 𝟙 Y, 𝟙 Z)}` as the pasting of the cells at `f` and `g` with the
tensorators `tensorRightComp f g Y`, `tensorRightComp (f ⊗ₘ 𝟙 Y) (g ⊗ₘ 𝟙 Y) Z` (source) and the merge of the identity slot
(target). `StrongTrans.naturality_comp` of `a` transported along the unit components (`assocNat_comp_id_id_raw`), the
constraints identified by `assocSource_constraint_comp_id_id`, `assocTarget_constraint_comp_id_id`.
This is the hom-component (over `MonoidalBicategoryStruct`, in the project's tensorators) of the `Iso` `Cattrace.BraidedMonoidalBicategory.assocNat_comp_id_id` of `Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpXiStretchT` l. 802 (binder `[SyllepticMonoidalBicategory B]`); hence the `_hom` suffix; this is the form the weak sorting uses. -/
theorem assocNat_comp_id_id_hom {X₀ X₁ X₂ Y Z : B} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) :
    (assocNat (f ≫ g) (𝟙 Y) (𝟙 Z)).hom =
      ((tensorFun B).map₂ ((tensorRightComp f g Y).inv ×ₘ 𝟙 (𝟙 Z)) ≫
          (tensorRightComp (f ⊗ₘ 𝟙 Y) (g ⊗ₘ 𝟙 Y) Z).inv) ▷ assoc X₂ Y Z ≫ (α_ _ _ _).hom ≫
        ((f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ◁ (assocNat g (𝟙 Y) (𝟙 Z)).hom ≫ (α_ _ _ _).inv ≫
        (assocNat f (𝟙 Y) (𝟙 Z)).hom ▷ (g ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 Z)) ≫ (α_ _ _ _).hom ≫
        assoc X₀ Y Z ◁ (((tensorFun B).mapComp (f ×ₘ (𝟙 Y ⊗ₘ 𝟙 Z)) (g ×ₘ (𝟙 Y ⊗ₘ 𝟙 Z))).inv ≫
          (tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ ((tensorRightComp (𝟙 Y) (𝟙 Y) Z).hom ≫
            (tensorFun B).map₂ ((λ_ (𝟙 Y)).hom ×ₘ 𝟙 (𝟙 Z))))) := by
  rw [assocNat_comp_id_id_raw, assocSource_constraint_comp_id_id, assocTarget_constraint_comp_id_id]

/-- The source constraint of `a•` (the pseudofunctor `assocTarget`) at `(𝟙 X, 𝟙 Y, f) ≫ (𝟙 X, 𝟙 Y, g)` against
`(𝟙 X, 𝟙 Y, f ≫ g)`: `tensorLeftComp Y f g` inside the slot, then `tensorLeftComp X (𝟙 Y ⊗ₘ f) (𝟙 Y ⊗ₘ g)`. -/
theorem assocTarget_constraint_inv_id_id_comp {X Y Z₀ Z₁ Z₂ : B} (f : Z₀ ⟶ Z₁) (g : Z₁ ⟶ Z₂) :
    (tensorFun B).map₂ ((λ_ (𝟙 X)).inv ×ₘ (tensorFun B).map₂ ((λ_ (𝟙 Y)).inv ×ₘ 𝟙 (f ≫ g))) ≫
        (tensorFun B).map₂ (𝟙 (𝟙 X ≫ 𝟙 X) ×ₘ ((tensorFun B).mapComp (𝟙 Y ×ₘ f) (𝟙 Y ×ₘ g)).hom) ≫
          ((tensorFun B).mapComp (𝟙 X ×ₘ (𝟙 Y ⊗ₘ f)) (𝟙 X ×ₘ (𝟙 Y ⊗ₘ g))).hom =
      (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorLeftComp Y f g).inv) ≫ (tensorLeftComp X (𝟙 Y ⊗ₘ f) (𝟙 Y ⊗ₘ g)).inv := by
  simp only [tensorLeftComp, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- The target constraint of `a•` (the pseudofunctor `assocSource`) at `(𝟙 X, 𝟙 Y, f) ≫ (𝟙 X, 𝟙 Y, g)`: the identity slot
`𝟙 X ⊗ₘ 𝟙 Y` merged by `tensorLeftComp X (𝟙 Y) (𝟙 Y)` and `λ_ (𝟙 Y)` (the per-cell corollary meets `tensorIdLeft` here). -/
theorem assocSource_constraint_inv_id_id_comp {X Y Z₀ Z₁ Z₂ : B} (f : Z₀ ⟶ Z₁) (g : Z₁ ⟶ Z₂) :
    (((tensorFun B).mapComp ((𝟙 X ⊗ₘ 𝟙 Y) ×ₘ f) ((𝟙 X ⊗ₘ 𝟙 Y) ×ₘ g)).inv ≫
        (tensorFun B).map₂ (((tensorFun B).mapComp (𝟙 X ×ₘ 𝟙 Y) (𝟙 X ×ₘ 𝟙 Y)).inv ×ₘ 𝟙 (f ≫ g))) ≫
      (tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ (𝟙 X)).hom ×ₘ (λ_ (𝟙 Y)).hom) ×ₘ 𝟙 (f ≫ g)) =
    ((tensorFun B).mapComp ((𝟙 X ⊗ₘ 𝟙 Y) ×ₘ f) ((𝟙 X ⊗ₘ 𝟙 Y) ×ₘ g)).inv ≫
      (tensorFun B).map₂ (((tensorLeftComp X (𝟙 Y) (𝟙 Y)).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (λ_ (𝟙 Y)).hom)) ×ₘ 𝟙 (f ≫ g)) := by
  simp only [tensorLeftComp, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    Category.assoc]
  simp only [← PrelaxFunctor.map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- `a•_{(𝟙 X, 𝟙 Y, f ≫ g)}` as the pasting of `a•_{(𝟙 X, 𝟙 Y, f)}`, `a•_{(𝟙 X, 𝟙 Y, g)}`, raw constraints. -/
theorem assocInvNat_id_id_comp_raw {X Y Z₀ Z₁ Z₂ : B} (f : Z₀ ⟶ Z₁) (g : Z₁ ⟶ Z₂) :
    (assocInvNat (𝟙 X) (𝟙 Y) (f ≫ g)).hom =
      ((tensorFun B).map₂ ((λ_ (𝟙 X)).inv ×ₘ (tensorFun B).map₂ ((λ_ (𝟙 Y)).inv ×ₘ 𝟙 (f ≫ g))) ≫
          (tensorFun B).map₂ (𝟙 (𝟙 X ≫ 𝟙 X) ×ₘ ((tensorFun B).mapComp (𝟙 Y ×ₘ f) (𝟙 Y ×ₘ g)).hom) ≫
            ((tensorFun B).mapComp (𝟙 X ×ₘ (𝟙 Y ⊗ₘ f)) (𝟙 X ×ₘ (𝟙 Y ⊗ₘ g))).hom) ▷ assocInv X Y Z₂ ≫
        (α_ _ _ _).hom ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ f)) ◁ (assocInvNat (𝟙 X) (𝟙 Y) g).hom ≫ (α_ _ _ _).inv ≫
        (assocInvNat (𝟙 X) (𝟙 Y) f).hom ▷ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ g) ≫ (α_ _ _ _).hom ≫
        assocInv X Y Z₀ ◁ ((((tensorFun B).mapComp ((𝟙 X ⊗ₘ 𝟙 Y) ×ₘ f) ((𝟙 X ⊗ₘ 𝟙 Y) ×ₘ g)).inv ≫
            (tensorFun B).map₂ (((tensorFun B).mapComp (𝟙 X ×ₘ 𝟙 Y) (𝟙 X ×ₘ 𝟙 Y)).inv ×ₘ 𝟙 (f ≫ g))) ≫
          (tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ (𝟙 X)).hom ×ₘ (λ_ (𝟙 Y)).hom) ×ₘ 𝟙 (f ≫ g))) := by
  have h := (assocEquiv B).inv.naturality_iso_comp_hom (𝟙 X ×ₘ (𝟙 Y ×ₘ f)) (𝟙 X ×ₘ (𝟙 Y ×ₘ g))
    ((λ_ (𝟙 X)).prod ((λ_ (𝟙 Y)).prod (Iso.refl (f ≫ g))))
  simp only [Pseudofunctor.comp_mapComp] at h
  have e : (((tensorFun B).prod (Pseudofunctor.id B)).comp (tensorFun B)).map₂Iso
      ((prodAssocInv B).mapComp (𝟙 X ×ₘ (𝟙 Y ×ₘ f)) (𝟙 X ×ₘ (𝟙 Y ×ₘ g))) = Iso.refl _ := by
    ext
    show (tensorFun B).map₂ (((tensorFun B).prod (Pseudofunctor.id B)).map₂ (eqToHom rfl)) = _
    rw [eqToHom_refl, PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]; rfl
  rw [e] at h
  erw [Iso.trans_hom, Iso.trans_inv, Iso.trans_inv, Iso.refl_inv, Category.comp_id] at h
  exact h

/-- S2° for the inverse associator cell at a composite in the LAST slot, identities in the others (the upper side's
`k11Mirror` at the box `G`: `assocInvNat (𝟙 S) (𝟙 S') N` with `tensorIdLeft`; the mirror of `assocNat_comp_id_id_hom`):
`a•_{(𝟙 X, 𝟙 Y, f ≫ g)}` as the pasting of the cells at `f` and `g` with `tensorLeftComp Y f g`, `tensorLeftComp X (𝟙 Y ⊗ₘ f)
(𝟙 Y ⊗ₘ g)` (source) and the merge of the identity slot (target); `StrongTrans.naturality_comp` of `a• = (assocEquiv B).inv`
transported along the unit components (`assocInvNat_id_id_comp_raw`), constraints by `assocTarget_constraint_inv_id_id_comp`,
`assocSource_constraint_inv_id_id_comp`. -/
theorem assocInvNat_id_id_comp {X Y Z₀ Z₁ Z₂ : B} (f : Z₀ ⟶ Z₁) (g : Z₁ ⟶ Z₂) :
    (assocInvNat (𝟙 X) (𝟙 Y) (f ≫ g)).hom =
      ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorLeftComp Y f g).inv) ≫
          (tensorLeftComp X (𝟙 Y ⊗ₘ f) (𝟙 Y ⊗ₘ g)).inv) ▷ assocInv X Y Z₂ ≫ (α_ _ _ _).hom ≫
        (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ f)) ◁ (assocInvNat (𝟙 X) (𝟙 Y) g).hom ≫ (α_ _ _ _).inv ≫
        (assocInvNat (𝟙 X) (𝟙 Y) f).hom ▷ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ g) ≫ (α_ _ _ _).hom ≫
        assocInv X Y Z₀ ◁ (((tensorFun B).mapComp ((𝟙 X ⊗ₘ 𝟙 Y) ×ₘ f) ((𝟙 X ⊗ₘ 𝟙 Y) ×ₘ g)).inv ≫
          (tensorFun B).map₂ (((tensorLeftComp X (𝟙 Y) (𝟙 Y)).hom ≫
            (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (λ_ (𝟙 Y)).hom)) ×ₘ 𝟙 (f ≫ g))) := by
  rw [assocInvNat_id_id_comp_raw, assocTarget_constraint_inv_id_id_comp, assocSource_constraint_inv_id_id_comp]

end Cattrace.MonoidalBicategory
