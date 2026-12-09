import Cattrace.Bicategory.Monoidal.SlotUnitForms.EnclosedPrefix
import Cattrace.Bicategory.Monoidal.SlotUnitForms.ZsOpenCoreY
import Cattrace.Bicategory.Monoidal.SlotUnitForms.ZsRenest
import Cattrace.Bicategory.Monoidal.SlotUnitForms.FuseLift

/-! # The enclosed slide: naturality in the slot content and the core of G4's step 28

A part module of `Cattrace.Bicategory.Monoidal.SlotUnitForms` (imports the parts `EnclosedPrefix`, `ZsOpenCoreY`, `ZsRenest`,
`FuseLift`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory

noncomputable section

section Natural

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- **The enclosed slide is natural in the slot content**: for a 2-cell `e : Z ≅ Z'` of the content and the sink `K Z` of the
pair `(x, w)` built from it, the enclosed slide of `K Z'` after `e` (in the fused sink at the rest `z ⊗ T`) is the enclosed
slide of `K Z` followed by `e` in the fused sink at the rest `T` under `U_z ⊗ −` (`NatTrans.naturality` of
`enclosedSlideOverTNatK F₁ K z T`). -/
theorem enclosedSlideOverT_natural {x y₁ y₂ w : B} (F₁ : y₁ ⊗ y₂ ⟶ unitObj B) {X Y : B} {Z Z' : X ⟶ Y} (e : Z ≅ Z')
    (K : (X ⟶ Y) ⥤ (x ⊗ w ⟶ unitObj B)) (z T : B) :
    whiskerLeftIso (𝟙 x ⊗ₘ (assocInv y₁ y₂ (w ⊗ (z ⊗ T)) ≫ (F₁ ⊗ₘ 𝟙 (w ⊗ (z ⊗ T))) ≫ lunit (w ⊗ (z ⊗ T))))
        (whiskerLeftIso (assocInv x w (z ⊗ T))
          (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (K.mapIso e) (Iso.refl (𝟙 (z ⊗ T))))) (lunit (z ⊗ T)))) ≪≫
      enclosedSlideOverT F₁ (K.obj Z') z T =
    enclosedSlideOverT F₁ (K.obj Z) z T ≪≫
      whiskerLeftIso _ (whiskerLeftIso (𝟙 z ⊗ₘ (𝟙 x ⊗ₘ (assocInv y₁ y₂ (w ⊗ T) ≫ (F₁ ⊗ₘ 𝟙 (w ⊗ T)) ≫ lunit (w ⊗ T))))
        (tlWhisk z (whiskerLeftIso (assocInv x w T)
          (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (K.mapIso e) (Iso.refl (𝟙 T)))) (lunit T))))) := by
  ext
  have h := (enclosedSlideOverTNatK F₁ K z T).hom.naturality e.hom
  have h0 : ∀ Z, (enclosedSlideOverTNatK F₁ K z T).hom.app Z = (enclosedSlideOverT F₁ (K.obj Z) z T).hom := fun _ => rfl
  simp only [compPairF_obj, constF_obj, Functor.comp_obj, Functor.comp_map,
    id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id, h0] at h
  simp only [tlWhisk, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.prod_hom,
    Iso.refl_hom, Functor.mapIso_hom]
  exact h

end Natural

section CarryBox

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- The pass of a box `P` on the first strand through `a•`: `(P ⊗ U_{Y ⊗ R}) ⊙ a• ≅ a• ⊙ ((P ⊗ U_Y) ⊗ U_R)`
(`tensorIdRight`, the naturality of `a•` at `(P, U, U)`). -/
abbrev boxAssocInvPass {x : B} (P : x ⟶ x) (Y R : B) :
    (P ⊗ₘ 𝟙 (Y ⊗ R)) ≫ assocInv x Y R ≅ assocInv x Y R ≫ ((P ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) :=
  whiskerRightIso (tensorIdRight P Y R).symm (assocInv x Y R) ≪≫ assocInvNat P (𝟙 Y) (𝟙 R)

/-- **The carry of the box past the enclosed sink at the rest `R`, regrouped** (the box letter of the step-28 carry block):
the carry `blockInterchange P E6_R` of the box past the enclosed sink at the rest `w ⊗ R`, then the nesting `enclosedNest`
and the box's passes through the nesting letters `U_x ⊗ E_r` and `a•`, equal the box's pass through `a•_{x,w,R}`, the
nesting, and the rest-free carry `blockInterchange P E₀` tensored with `U_R` (`blockInterchange_split` at `sinkRegroup`,
`blockInterchange_strand_isModif`). -/
theorem boxCarry_nest {x y₁ y₂ w : B} (F₁ : y₁ ⊗ y₂ ⟶ unitObj B) (P : x ⟶ x) (R : B) :
    (α_ (𝟙 x ⊗ₘ (assocInv y₁ y₂ (w ⊗ R) ≫ (F₁ ⊗ₘ 𝟙 (w ⊗ R)) ≫ lunit (w ⊗ R))) (P ⊗ₘ 𝟙 (w ⊗ R)) (assocInv x w R)).symm ≪≫
      whiskerRightIso (blockInterchange P (assocInv y₁ y₂ (w ⊗ R) ≫ (F₁ ⊗ₘ 𝟙 (w ⊗ R)) ≫ lunit (w ⊗ R))) (assocInv x w R) ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso (P ⊗ₘ 𝟙 (y₁ ⊗ (y₂ ⊗ (w ⊗ R)))) (enclosedNest F₁ R) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso
        ((α_ _ _ _).symm ≪≫
          whiskerRightIso (blockInterchange P ((𝟙 y₁ ⊗ₘ assocInv y₂ w R) ≫ assocInv y₁ (y₂ ⊗ w) R)).symm
            (assocInv x (y₁ ⊗ (y₂ ⊗ w)) R) ≪≫
          α_ _ _ _ ≪≫
          whiskerLeftIso (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w R) ≫ assocInv y₁ (y₂ ⊗ w) R))
            (boxAssocInvPass P (y₁ ⊗ (y₂ ⊗ w)) R) ≪≫ (α_ _ _ _).symm)
        ((𝟙 x ⊗ₘ (assocInv y₁ y₂ w ≫ (F₁ ⊗ₘ 𝟙 w) ≫ lunit w)) ⊗ₘ 𝟙 R) ≪≫ α_ _ _ _ =
    whiskerLeftIso (𝟙 x ⊗ₘ (assocInv y₁ y₂ (w ⊗ R) ≫ (F₁ ⊗ₘ 𝟙 (w ⊗ R)) ≫ lunit (w ⊗ R))) (boxAssocInvPass P w R) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (enclosedNest F₁ R) ((P ⊗ₘ 𝟙 w) ⊗ₘ 𝟙 R) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso ((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w R) ≫ assocInv y₁ (y₂ ⊗ w) R)) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) R)
        (trComp₂₂ (blockInterchange P (assocInv y₁ y₂ w ≫ (F₁ ⊗ₘ 𝟙 w) ≫ lunit w)) R) := by
  have hs := blockInterchange_split P (sinkRegroup F₁ w R)
  have hb := (blockInterchange_strand_isModif P (assocInv y₁ y₂ w ≫ (F₁ ⊗ₘ 𝟙 w) ≫ lunit w) R).eq
  rw [← trComp₂₂_eq_whiskerNatRight] at hb
  ext
  simp only [enclosedNest, boxAssocInvPass, trComp₂₂, trWhisk, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight]
  simp only [tlComp₁₂, tlWhisk, squarePaste_hom, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, Category.assoc, comp_whiskerRight, whiskerLeft_comp] at hs
  simp only [compNat_hom, trComp₂₂, trWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight] at hb
  -- abbreviations of the letters
  set E₀ := assocInv y₁ y₂ w ≫ (F₁ ⊗ₘ 𝟙 w) ≫ lunit w with hE₀
  set Er := (𝟙 y₁ ⊗ₘ assocInv y₂ w R) ≫ assocInv y₁ (y₂ ⊗ w) R with hEr
  set E6 := assocInv y₁ y₂ (w ⊗ R) ≫ (F₁ ⊗ₘ 𝟙 (w ⊗ R)) ≫ lunit (w ⊗ R) with hE6
  calc _ = 𝟙 _ ⊗≫ ((blockInterchange P E6).hom ≫
            (P ⊗ₘ 𝟙 (y₁ ⊗ (y₂ ⊗ (w ⊗ R)))) ◁ (tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ (sinkRegroup F₁ w R).hom) ≫
              (P ⊗ₘ 𝟙 (y₁ ⊗ (y₂ ⊗ (w ⊗ R)))) ◁ (tensorLeftComp x Er (E₀ ⊗ₘ 𝟙 R)).inv) ▷ assocInv x w R ⊗≫
          (P ⊗ₘ 𝟙 (y₁ ⊗ (y₂ ⊗ (w ⊗ R)))) ◁ ((𝟙 x ⊗ₘ Er) ◁ (assocInvNat (𝟙 x) E₀ (𝟙 R)).hom) ⊗≫
          ((blockInterchange P Er).inv ▷ assocInv x (y₁ ⊗ (y₂ ⊗ w)) R) ▷ ((𝟙 x ⊗ₘ E₀) ⊗ₘ 𝟙 R) ⊗≫
          ((𝟙 x ⊗ₘ Er) ◁ ((tensorIdRight P (y₁ ⊗ (y₂ ⊗ w)) R).inv ▷ assocInv x (y₁ ⊗ (y₂ ⊗ w)) R)) ▷
            ((𝟙 x ⊗ₘ E₀) ⊗ₘ 𝟙 R) ⊗≫
          ((𝟙 x ⊗ₘ Er) ◁ (assocInvNat P (𝟙 (y₁ ⊗ (y₂ ⊗ w))) (𝟙 R)).hom) ▷ ((𝟙 x ⊗ₘ E₀) ⊗ₘ 𝟙 R) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ (sinkRegroup F₁ w R).hom) ▷ (P ⊗ₘ 𝟙 (w ⊗ R)) ≫
            (tensorLeftComp x Er (E₀ ⊗ₘ 𝟙 R)).inv ▷ (P ⊗ₘ 𝟙 (w ⊗ R)) ≫ (α_ _ _ _).hom ≫
            (𝟙 x ⊗ₘ Er) ◁ (blockInterchange P (E₀ ⊗ₘ 𝟙 R)).hom ≫ (α_ _ _ _).inv ≫
            (blockInterchange P Er).hom ▷ (𝟙 x ⊗ₘ (E₀ ⊗ₘ 𝟙 R)) ≫ (α_ _ _ _).hom) ▷ assocInv x w R ⊗≫
          (P ⊗ₘ 𝟙 (y₁ ⊗ (y₂ ⊗ (w ⊗ R)))) ◁ ((𝟙 x ⊗ₘ Er) ◁ (assocInvNat (𝟙 x) E₀ (𝟙 R)).hom) ⊗≫
          ((blockInterchange P Er).inv ▷ assocInv x (y₁ ⊗ (y₂ ⊗ w)) R) ▷ ((𝟙 x ⊗ₘ E₀) ⊗ₘ 𝟙 R) ⊗≫
          ((𝟙 x ⊗ₘ Er) ◁ ((tensorIdRight P (y₁ ⊗ (y₂ ⊗ w)) R).inv ▷ assocInv x (y₁ ⊗ (y₂ ⊗ w)) R)) ▷
            ((𝟙 x ⊗ₘ E₀) ⊗ₘ 𝟙 R) ⊗≫
          ((𝟙 x ⊗ₘ Er) ◁ (assocInvNat P (𝟙 (y₁ ⊗ (y₂ ⊗ w))) (𝟙 R)).hom) ▷ ((𝟙 x ⊗ₘ E₀) ⊗ₘ 𝟙 R) ⊗≫ 𝟙 _ := by
        rw [← hs]
    _ = 𝟙 _ ⊗≫ (tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ (sinkRegroup F₁ w R).hom) ▷ (P ⊗ₘ 𝟙 (w ⊗ R)) ▷ assocInv x w R ⊗≫
          (tensorLeftComp x Er (E₀ ⊗ₘ 𝟙 R)).inv ▷ (P ⊗ₘ 𝟙 (w ⊗ R)) ▷ assocInv x w R ⊗≫
          ((𝟙 x ⊗ₘ Er) ◁ (blockInterchange P (E₀ ⊗ₘ 𝟙 R)).hom) ▷ assocInv x w R ⊗≫
          ((blockInterchange P Er).hom ▷ ((𝟙 x ⊗ₘ (E₀ ⊗ₘ 𝟙 R)) ≫ assocInv x w R) ≫
            ((P ⊗ₘ 𝟙 (y₁ ⊗ (y₂ ⊗ (w ⊗ R)))) ≫ (𝟙 x ⊗ₘ Er)) ◁ (assocInvNat (𝟙 x) E₀ (𝟙 R)).hom) ⊗≫
          ((blockInterchange P Er).inv ▷ (assocInv x (y₁ ⊗ (y₂ ⊗ w)) R ≫ ((𝟙 x ⊗ₘ E₀) ⊗ₘ 𝟙 R))) ⊗≫
          ((𝟙 x ⊗ₘ Er) ◁ ((tensorIdRight P (y₁ ⊗ (y₂ ⊗ w)) R).inv ▷ assocInv x (y₁ ⊗ (y₂ ⊗ w)) R)) ▷
            ((𝟙 x ⊗ₘ E₀) ⊗ₘ 𝟙 R) ⊗≫
          ((𝟙 x ⊗ₘ Er) ◁ (assocInvNat P (𝟙 (y₁ ⊗ (y₂ ⊗ w))) (𝟙 R)).hom) ▷ ((𝟙 x ⊗ₘ E₀) ⊗ₘ 𝟙 R) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ (sinkRegroup F₁ w R).hom) ▷ (P ⊗ₘ 𝟙 (w ⊗ R)) ▷ assocInv x w R ⊗≫
          (tensorLeftComp x Er (E₀ ⊗ₘ 𝟙 R)).inv ▷ (P ⊗ₘ 𝟙 (w ⊗ R)) ▷ assocInv x w R ⊗≫
          ((𝟙 x ⊗ₘ Er) ◁ (blockInterchange P (E₀ ⊗ₘ 𝟙 R)).hom) ▷ assocInv x w R ⊗≫
          (((𝟙 x ⊗ₘ Er) ≫ (P ⊗ₘ 𝟙 ((y₁ ⊗ (y₂ ⊗ w)) ⊗ R))) ◁ (assocInvNat (𝟙 x) E₀ (𝟙 R)).hom ≫
            (blockInterchange P Er).hom ▷ (assocInv x (y₁ ⊗ (y₂ ⊗ w)) R ≫ ((𝟙 x ⊗ₘ E₀) ⊗ₘ 𝟙 R)) ≫
            (blockInterchange P Er).inv ▷ (assocInv x (y₁ ⊗ (y₂ ⊗ w)) R ≫ ((𝟙 x ⊗ₘ E₀) ⊗ₘ 𝟙 R))) ⊗≫
          ((𝟙 x ⊗ₘ Er) ◁ ((tensorIdRight P (y₁ ⊗ (y₂ ⊗ w)) R).inv ▷ assocInv x (y₁ ⊗ (y₂ ⊗ w)) R)) ▷
            ((𝟙 x ⊗ₘ E₀) ⊗ₘ 𝟙 R) ⊗≫
          ((𝟙 x ⊗ₘ Er) ◁ (assocInvNat P (𝟙 (y₁ ⊗ (y₂ ⊗ w))) (𝟙 R)).hom) ▷ ((𝟙 x ⊗ₘ E₀) ⊗ₘ 𝟙 R) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (blockInterchange P Er).hom (assocInvNat (𝟙 x) E₀ (𝟙 R)).hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ (sinkRegroup F₁ w R).hom) ▷ (P ⊗ₘ 𝟙 (w ⊗ R)) ▷ assocInv x w R ⊗≫
          (tensorLeftComp x Er (E₀ ⊗ₘ 𝟙 R)).inv ▷ (P ⊗ₘ 𝟙 (w ⊗ R)) ▷ assocInv x w R ⊗≫
          (𝟙 x ⊗ₘ Er) ◁ ((α_ _ _ _).inv ≫ (blockInterchange P (E₀ ⊗ₘ 𝟙 R)).hom ▷ assocInv x w R ≫ (α_ _ _ _).hom ≫
            (P ⊗ₘ 𝟙 ((y₁ ⊗ (y₂ ⊗ w)) ⊗ R)) ◁ (assocInvNat (𝟙 x) E₀ (𝟙 R)).hom ≫ (α_ _ _ _).inv ≫
            (tensorIdRight P (y₁ ⊗ (y₂ ⊗ w)) R).inv ▷ assocInv x (y₁ ⊗ (y₂ ⊗ w)) R ▷ ((𝟙 x ⊗ₘ E₀) ⊗ₘ 𝟙 R) ≫
            (assocInvNat P (𝟙 (y₁ ⊗ (y₂ ⊗ w))) (𝟙 R)).hom ▷ ((𝟙 x ⊗ₘ E₀) ⊗ₘ 𝟙 R)) ⊗≫ 𝟙 _ := by
        simp only [← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight]
        bicategory
    _ = 𝟙 _ ⊗≫ (tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ (sinkRegroup F₁ w R).hom) ▷ (P ⊗ₘ 𝟙 (w ⊗ R)) ▷ assocInv x w R ⊗≫
          (tensorLeftComp x Er (E₀ ⊗ₘ 𝟙 R)).inv ▷ (P ⊗ₘ 𝟙 (w ⊗ R)) ▷ assocInv x w R ⊗≫
          (𝟙 x ⊗ₘ Er) ◁ ((𝟙 x ⊗ₘ (E₀ ⊗ₘ 𝟙 R)) ◁ (tensorIdRight P w R).inv ▷ assocInv x w R ≫
            (𝟙 x ⊗ₘ (E₀ ⊗ₘ 𝟙 R)) ◁ (assocInvNat P (𝟙 w) (𝟙 R)).hom ≫ (α_ _ _ _).inv ≫
            (assocInvNat (𝟙 x) E₀ (𝟙 R)).hom ▷ ((P ⊗ₘ 𝟙 w) ⊗ₘ 𝟙 R) ≫ (α_ _ _ _).hom ≫
            assocInv x (y₁ ⊗ (y₂ ⊗ w)) R ◁ (tensorRightComp (𝟙 x ⊗ₘ E₀) (P ⊗ₘ 𝟙 w) R).hom ≫
              assocInv x (y₁ ⊗ (y₂ ⊗ w)) R ◁ (tensorFun B).map₂ ((blockInterchange P E₀).hom ×ₘ 𝟙 (𝟙 R)) ≫
              assocInv x (y₁ ⊗ (y₂ ⊗ w)) R ◁ (tensorRightComp (P ⊗ₘ 𝟙 (y₁ ⊗ (y₂ ⊗ w))) (𝟙 x ⊗ₘ E₀) R).inv ≫
              (α_ _ _ _).inv) ⊗≫ 𝟙 _ := by
        rw [← hb]
    _ = 𝟙 _ ⊗≫ (((tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ (sinkRegroup F₁ w R).hom) ≫ (tensorLeftComp x Er (E₀ ⊗ₘ 𝟙 R)).inv) ▷
            ((P ⊗ₘ 𝟙 (w ⊗ R)) ≫ assocInv x w R) ≫
          ((𝟙 x ⊗ₘ Er) ≫ (𝟙 x ⊗ₘ (E₀ ⊗ₘ 𝟙 R))) ◁
            ((tensorIdRight P w R).inv ▷ assocInv x w R ≫ (assocInvNat P (𝟙 w) (𝟙 R)).hom)) ⊗≫
          ((𝟙 x ⊗ₘ Er) ◁ (assocInvNat (𝟙 x) E₀ (𝟙 R)).hom) ▷ ((P ⊗ₘ 𝟙 w) ⊗ₘ 𝟙 R) ⊗≫
          ((𝟙 x ⊗ₘ Er) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) R) ◁ (tensorRightComp (𝟙 x ⊗ₘ E₀) (P ⊗ₘ 𝟙 w) R).hom ⊗≫
          ((𝟙 x ⊗ₘ Er) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) R) ◁ (tensorFun B).map₂ ((blockInterchange P E₀).hom ×ₘ 𝟙 (𝟙 R)) ⊗≫
          ((𝟙 x ⊗ₘ Er) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) R) ◁
            (tensorRightComp (P ⊗ₘ 𝟙 (y₁ ⊗ (y₂ ⊗ w))) (𝟙 x ⊗ₘ E₀) R).inv ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((𝟙 x ⊗ₘ E6) ◁ ((tensorIdRight P w R).inv ▷ assocInv x w R ≫ (assocInvNat P (𝟙 w) (𝟙 R)).hom) ≫
            ((tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ (sinkRegroup F₁ w R).hom) ≫ (tensorLeftComp x Er (E₀ ⊗ₘ 𝟙 R)).inv) ▷
              (assocInv x w R ≫ ((P ⊗ₘ 𝟙 w) ⊗ₘ 𝟙 R))) ⊗≫
          ((𝟙 x ⊗ₘ Er) ◁ (assocInvNat (𝟙 x) E₀ (𝟙 R)).hom) ▷ ((P ⊗ₘ 𝟙 w) ⊗ₘ 𝟙 R) ⊗≫
          ((𝟙 x ⊗ₘ Er) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) R) ◁ (tensorRightComp (𝟙 x ⊗ₘ E₀) (P ⊗ₘ 𝟙 w) R).hom ⊗≫
          ((𝟙 x ⊗ₘ Er) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) R) ◁ (tensorFun B).map₂ ((blockInterchange P E₀).hom ×ₘ 𝟙 (𝟙 R)) ⊗≫
          ((𝟙 x ⊗ₘ Er) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) R) ◁
            (tensorRightComp (P ⊗ₘ 𝟙 (y₁ ⊗ (y₂ ⊗ w))) (𝟙 x ⊗ₘ E₀) R).inv ⊗≫ 𝟙 _ := by
        rw [whisker_exchange ((tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ (sinkRegroup F₁ w R).hom) ≫
          (tensorLeftComp x Er (E₀ ⊗ₘ 𝟙 R)).inv) ((tensorIdRight P w R).inv ▷ assocInv x w R ≫
          (assocInvNat P (𝟙 w) (𝟙 R)).hom)]
    _ = _ := by
        bicategory

end CarryBox

section Interface

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- The pass of a nested letter `Kn` through `a^•_{a,b,U}` to the letter `K ⊗ 𝟙 U` of the pair, from its unnesting
`υ' : a^• ⊙ (K ⊗ 𝟙 U) ⊙ a ≅ Kn` (G4's form of the unnests `slotBoxLower`, `slotEventsUnnest`). -/
def unnestPass {a b U : B} {K : a ⊗ b ⟶ a ⊗ b} {Kn : a ⊗ (b ⊗ U) ⟶ a ⊗ (b ⊗ U)}
    (υ' : assocInv a b U ≫ (K ⊗ₘ 𝟙 U) ≫ assoc a b U ≅ Kn) :
    Kn ≫ assocInv a b U ≅ assocInv a b U ≫ (K ⊗ₘ 𝟙 U) :=
  whiskerRightIso υ'.symm (assocInv a b U) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (assocInv a b U) (α_ _ _ _ ≪≫ whiskerLeftIso (K ⊗ₘ 𝟙 U) (assocUnit a b U).symm ≪≫ ρ_ _)

/-- `boxCarry_nest` in the letter interface: the carry `blockInterchange P E6_R`, the nest pass
`compNat (blockInterchange P E_r)⁻¹ (boxAssocInvPass P Y R)`. -/
theorem boxCarry_nest' {x y₁ y₂ w : B} (F₁ : y₁ ⊗ y₂ ⟶ unitObj B) (P : x ⟶ x) (R : B) :
    (α_ _ _ _).symm ≪≫
      whiskerRightIso (blockInterchange P (assocInv y₁ y₂ (w ⊗ R) ≫ (F₁ ⊗ₘ 𝟙 (w ⊗ R)) ≫ lunit (w ⊗ R))) (assocInv x w R) ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso (P ⊗ₘ 𝟙 (y₁ ⊗ (y₂ ⊗ (w ⊗ R)))) (enclosedNest F₁ R) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso
        (compNat (blockInterchange P ((𝟙 y₁ ⊗ₘ assocInv y₂ w R) ≫ assocInv y₁ (y₂ ⊗ w) R)).symm
          (boxAssocInvPass P (y₁ ⊗ (y₂ ⊗ w)) R))
        ((𝟙 x ⊗ₘ (assocInv y₁ y₂ w ≫ (F₁ ⊗ₘ 𝟙 w) ≫ lunit w)) ⊗ₘ 𝟙 R) ≪≫ α_ _ _ _ =
    whiskerLeftIso (𝟙 x ⊗ₘ (assocInv y₁ y₂ (w ⊗ R) ≫ (F₁ ⊗ₘ 𝟙 (w ⊗ R)) ≫ lunit (w ⊗ R))) (boxAssocInvPass P w R) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (enclosedNest F₁ R) ((P ⊗ₘ 𝟙 w) ⊗ₘ 𝟙 R) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso ((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w R) ≫ assocInv y₁ (y₂ ⊗ w) R)) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) R)
        (trComp₂₂ (blockInterchange P (assocInv y₁ y₂ w ≫ (F₁ ⊗ₘ 𝟙 w) ≫ lunit w)) R) :=
  boxCarry_nest F₁ P R

/-- The right triangle of `a ⊣ a^•` in the inverse form `(ε⁻¹ ▷ a^•) ; α ; (a^• ◁ η⁻¹) = l ; r⁻¹`. -/
theorem assocCounit_inv_assocUnit_inv (a b U : B) :
    (assocCounit a b U).inv ▷ assocInv a b U ≫ (α_ _ _ _).hom ≫ assocInv a b U ◁ (assocUnit a b U).inv =
      (λ_ (assocInv a b U)).hom ≫ (ρ_ (assocInv a b U)).inv := by
  have T : (α_ (assocInv a b U) (assoc a b U) (assocInv a b U)).hom ≫ assocInv a b U ◁ (assocUnit a b U).inv ≫
      (ρ_ (assocInv a b U)).hom = (assocCounit a b U).hom ▷ assocInv a b U ≫ (λ_ (assocInv a b U)).hom :=
    ((assocEquiv B).app (a, b, U)).right_triangle_hom'
  rw [← cancel_mono (ρ_ (assocInv a b U)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [T, ← Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- The unnest pass of the box letter is `boxAssocInvPass` (the right triangle of `a ⊣ a^•`). -/
theorem unnestPass_slotBoxLower {a b U : B} (P : a ⟶ a) :
    unnestPass (slotBoxLower (y₂ := b) P U) = boxAssocInvPass P b U := by
  have T := assocCounit_inv_assocUnit_inv a b U
  ext
  simp only [unnestPass, slotBoxLower, boxAssocInvPass, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.refl_hom,
    Iso.refl_inv, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  calc _ = 𝟙 _ ⊗≫ (P ⊗ₘ 𝟙 (b ⊗ U)) ◁ ((assocCounit a b U).inv ▷ assocInv a b U) ⊗≫
          (((tensorIdRight P b U).inv ▷ assocInv a b U ≫ (assocInvNat P (𝟙 b) (𝟙 U)).hom) ▷
              (assoc a b U ≫ assocInv a b U) ≫
            (assocInv a b U ≫ ((P ⊗ₘ 𝟙 b) ⊗ₘ 𝟙 U)) ◁ (assocUnit a b U).inv) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (P ⊗ₘ 𝟙 (b ⊗ U)) ◁ ((assocCounit a b U).inv ▷ assocInv a b U) ⊗≫
          (((P ⊗ₘ 𝟙 (b ⊗ U)) ≫ assocInv a b U) ◁ (assocUnit a b U).inv ≫
            ((tensorIdRight P b U).inv ▷ assocInv a b U ≫ (assocInvNat P (𝟙 b) (𝟙 U)).hom) ▷ 𝟙 _) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange ((tensorIdRight P b U).inv ▷ assocInv a b U ≫ (assocInvNat P (𝟙 b) (𝟙 U)).hom)
          (assocUnit a b U).inv]
    _ = 𝟙 _ ⊗≫ (P ⊗ₘ 𝟙 (b ⊗ U)) ◁ ((assocCounit a b U).inv ▷ assocInv a b U ≫ (α_ _ _ _).hom ≫
            assocInv a b U ◁ (assocUnit a b U).inv) ⊗≫
          ((tensorIdRight P b U).inv ▷ assocInv a b U ≫ (assocInvNat P (𝟙 b) (𝟙 U)).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [T]
        bicategory

end Interface

section SlotEvents

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- `− ⊗ U_R` on the pasting of two squares: the tensorators at the two composites (`Pseudofunctor.map₂_compNat` for
`− ⊗ R`; the right twin of `tlComp₂₂_compNat`). -/
theorem trComp₂₂_compNat {P Q R S T U : B} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T} {y₁ : T ⟶ R}
    {t₂ : T ⟶ U} {y : U ⟶ S} (n₁ : x ≫ s₁ ≅ t₁ ≫ y₁) (n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y) (W : B) :
    trComp₂₂ (compNat n₁ n₂) W =
      whiskerLeftIso (x ⊗ₘ 𝟙 W) (tensorRightComp s₁ s₂ W).symm ≪≫ compNat (trComp₂₂ n₁ W) (trComp₂₂ n₂ W) ≪≫
        whiskerRightIso (tensorRightComp t₁ t₂ W) (y ⊗ₘ 𝟙 W) := by
  have h := Pseudofunctor.map₂_compNat (tensorRight W) n₁ n₂
  simp only [tensorRight_map, tensorRight_map₂, tensorRight_mapComp_eq, Iso.symm_hom, Iso.symm_inv] at h
  ext
  simp only [trComp₂₂, trWhisk, compNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc]
  exact h

/-- `blockInterchange_split` solved for the interchange past the composite. -/
theorem blockInterchange_hom_of_split {X X' Y Y' Y'' : B} (f : X ⟶ X') {g : Y ⟶ Y''} {g₁ : Y ⟶ Y'} {g₂ : Y' ⟶ Y''}
    (h : g ≅ g₁ ≫ g₂) :
    (blockInterchange f g).hom =
      (tlComp₁₂ X h).hom ▷ (f ⊗ₘ 𝟙 Y'') ≫ (α_ _ _ _).hom ≫ (𝟙 X ⊗ₘ g₁) ◁ (blockInterchange f g₂).hom ≫
        (α_ _ _ _).inv ≫ (blockInterchange f g₁).hom ▷ (𝟙 X' ⊗ₘ g₂) ≫ (α_ _ _ _).hom ≫
        (f ⊗ₘ 𝟙 Y) ◁ (tlComp₁₂ X' h).inv := by
  have hs := blockInterchange_split f h
  simp only [squarePaste_hom, Category.assoc] at hs
  rw [← cancel_mono ((f ⊗ₘ 𝟙 Y) ◁ (tlComp₁₂ X' h).hom)]
  simp only [Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]
  exact hs.symm

/-- `trComp₂₂_compNat` as a modification: `− ⊗ U_W` on a pasting is the pasting of the images, conjugated by the
tensorators. -/
theorem trComp₂₂_compNat_isModif {P Q R S T U : B} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T} {y₁ : T ⟶ R}
    {t₂ : T ⟶ U} {y : U ⟶ S} (n₁ : x ≫ s₁ ≅ t₁ ≫ y₁) (n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y) (W : B) :
    IsModif (trComp₂₂ (compNat n₁ n₂) W) (compNat (trComp₂₂ n₁ W) (trComp₂₂ n₂ W))
      (tensorRightComp s₁ s₂ W).inv (tensorRightComp t₁ t₂ W).inv := by
  unfold IsModif
  rw [trComp₂₂_compNat n₁ n₂ W]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    hom_inv_whiskerRight, Category.comp_id]

namespace TwoDualizableData

variable {A : B}

/-- **The sink half of the `Y`-unnesting is a modification in the pair strand**: along `E : Y' ⟶ Y` (the carry
`U_A ⊗ E` of the pair's second strand), the instances `slotSinkEventUnnestY d Y R`, `slotSinkEventUnnestY d Y' R` satisfy
the axiom from the carry of `C*_7 ⊗ U_R` (`sinkBottomPast C* (U_A ⊗ E)` at `− ⊗ U_R`, then `a` natural) to the
naturality of the re-nesting chain followed by the carry of the nested `C*_7` (`sinkBottomPast C* (U_A ⊗ (E ⊗ U_R))`).
Factor by factor: `assocUnit_isModif`, `whiskerLeftEquivUnit_isModif`, `sinkRegroup_isModif_strand`,
`sinkBottomPast_isModif_square`. -/
theorem slotSinkEventUnnestY_isModif_strand (d : TwoDualizableData A) {Y Y' : B} (E : Y' ⟶ Y) (R : B) :
    IsModif
      (compNat (whiskerNatRight (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ E)) (𝟙 R)) (assocNat (𝟙 A) E (𝟙 R)))
      (compNat (compNat (assocNat (𝟙 A) (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ E)) (𝟙 R))
          (compNat (whiskerNatLeft (𝟙 A) (assocNat (𝟙 d.dual) (𝟙 A ⊗ₘ E) (𝟙 R)))
            (whiskerNatLeft (𝟙 A) (whiskerNatLeft (𝟙 d.dual) (assocNat (𝟙 A) E (𝟙 R))))))
        (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (E ⊗ₘ 𝟙 R))))
      (d.slotSinkEventUnnestY Y R).hom (d.slotSinkEventUnnestY Y' R).hom := by
  have h₁ := (assocUnit_isModif (𝟙 A) (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ E)) (𝟙 R)).whiskerRight
    (compNat (whiskerNatRight (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ E)) (𝟙 R)) (assocNat (𝟙 A) E (𝟙 R)))
  have h₂ := ((whiskerLeftEquivUnit_isModif (assocUnit_isModif (𝟙 d.dual) (𝟙 A ⊗ₘ E) (𝟙 R)) A).whiskerRight
    (compNat (assocInvNat (𝟙 A) (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ E)) (𝟙 R))
      (compNat (whiskerNatRight (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ E)) (𝟙 R)) (assocNat (𝟙 A) E (𝟙 R))))).whiskerLeft
    (assocNat (𝟙 A) (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ E)) (𝟙 R))
  have h₃ := ((sinkRegroup_isModif_strand d.coevDual (𝟙 A ⊗ₘ E) (𝟙 R)).symm.whiskerRight
    (assocNat (𝟙 A) E (𝟙 R))).whiskerLeft
    (compNat (assocNat (𝟙 A) (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ E)) (𝟙 R))
      (whiskerNatLeft (𝟙 A) (assocNat (𝟙 d.dual) (𝟙 A ⊗ₘ E) (𝟙 R))))
  have h₄ := (sinkBottomPast_isModif_square d.coevDual (assocNat (𝟙 A) E (𝟙 R))).whiskerLeft
    (compNat (assocNat (𝟙 A) (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ E)) (𝟙 R))
      (whiskerNatLeft (𝟙 A) (assocNat (𝟙 d.dual) (𝟙 A ⊗ₘ E) (𝟙 R))))
  unfold TwoDualizableData.slotSinkEventUnnestY
  refine (IsModif.leftUnitor_inv _).trans (IsModif.bicategoricalIsoComp h₁ ?_ (IsModif.bicategoricalIsoComp h₂ ?_
    (IsModif.bicategoricalIsoComp h₃ ?_ (IsModif.bicategoricalIsoComp h₄ ?_ (IsModif.id _)))))
  all_goals
    unfold IsModif
    simp only [compNat_hom, idNat_hom, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
      Category.assoc, whiskerLeft_comp, comp_whiskerRight]
    bicategory

/-- **The source half of the `Y`-unnesting is a modification in the pair strand**: along `E : Y' ⟶ Y`, the instances of
`slotSrcEventUnnestY` satisfy the axiom from the pasting of `a•` natural, the carry of `E*_8 ⊗ U_R`
(`U_A ⊗ srcBottomPast E* E` at `− ⊗ U_R`) and the naturality of the re-nesting chain to the carry
`U_A ⊗ srcBottomPast E* (E ⊗ U_R)` of the nested source. Factor by factor: `assocInvNat_middle_isModif`,
`assocCounit_isModif`, `tensorLeftComp₃_isModif`, `srcBottomPast_srcRegroup` carried through `U_A ⊗ −`. -/
theorem slotSrcEventUnnestY_isModif_strand (d : TwoDualizableData A) {Y Y' : B} (E : Y' ⟶ Y) (R : B) :
    IsModif
      (compNat (assocInvNat (𝟙 A) E (𝟙 R))
        (compNat (whiskerNatRight (whiskerNatLeft (𝟙 A) (srcBottomPast d.evDual E)) (𝟙 R))
          (compNat (assocNat (𝟙 A) (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ E)) (𝟙 R))
            (compNat (whiskerNatLeft (𝟙 A) (assocNat (𝟙 d.dual) (𝟙 A ⊗ₘ E) (𝟙 R)))
              (whiskerNatLeft (𝟙 A) (whiskerNatLeft (𝟙 d.dual) (assocNat (𝟙 A) E (𝟙 R))))))))
      (whiskerNatLeft (𝟙 A) (srcBottomPast d.evDual (E ⊗ₘ 𝟙 R)))
      (d.slotSrcEventUnnestY Y R).hom (d.slotSrcEventUnnestY Y' R).hom := by
  have h₁ := (assocInvNat_middle_isModif A (srcBottomPast d.evDual E) (𝟙 R)).whiskerRight
    (compNat (assocNat (𝟙 A) (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ E)) (𝟙 R))
      (compNat (whiskerNatLeft (𝟙 A) (assocNat (𝟙 d.dual) (𝟙 A ⊗ₘ E) (𝟙 R)))
        (whiskerNatLeft (𝟙 A) (whiskerNatLeft (𝟙 d.dual) (assocNat (𝟙 A) E (𝟙 R))))))
  have h₂ := ((assocCounit_isModif (𝟙 A) (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ E)) (𝟙 R)).whiskerRight
    (compNat (whiskerNatLeft (𝟙 A) (assocNat (𝟙 d.dual) (𝟙 A ⊗ₘ E) (𝟙 R)))
      (whiskerNatLeft (𝟙 A) (whiskerNatLeft (𝟙 d.dual) (assocNat (𝟙 A) E (𝟙 R)))))).whiskerLeft
    (whiskerNatLeft (𝟙 A) (whiskerNatRight (srcBottomPast d.evDual E) (𝟙 R)))
  have h₃ := tensorLeftComp₃_isModif A (whiskerNatRight (srcBottomPast d.evDual E) (𝟙 R))
    (assocNat (𝟙 d.dual) (𝟙 A ⊗ₘ E) (𝟙 R)) (whiskerNatLeft (𝟙 d.dual) (assocNat (𝟙 A) E (𝟙 R)))
  have hsr : IsModif (srcBottomPast d.evDual (E ⊗ₘ 𝟙 R))
      (compNat (trComp₂₂ (srcBottomPast d.evDual E) R)
        (compNat (assocNat (𝟙 d.dual) (𝟙 A ⊗ₘ E) (𝟙 R)) (tlComp₂₂ d.dual (assocNat (𝟙 A) E (𝟙 R)))))
      (srcRegroup d.evDual Y R).hom (srcRegroup d.evDual Y' R).hom := by
    have h := congrArg Iso.hom (srcBottomPast_srcRegroup d.evDual E R)
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at h
    exact h.symm
  rw [trComp₂₂_eq_whiskerNatRight, tlComp₂₂_eq_whiskerNatLeft] at hsr
  have h₄ := IsModif.map₂ (tensorLeft A) hsr.symm
  simp only [postNat_tensorLeft] at h₄
  unfold TwoDualizableData.slotSrcEventUnnestY
  refine IsModif.bicategoricalIsoComp (IsModif.id _) ?_ (IsModif.bicategoricalIsoComp h₁ ?_
    (IsModif.bicategoricalIsoComp h₂ ?_ (h₃.trans h₄)))
  all_goals
    unfold IsModif
    simp only [compNat_hom, idNat_hom, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
      Category.assoc, whiskerLeft_comp, comp_whiskerRight]
    bicategory


/-- The opened slot letter `E*_8 ⊙ C*_7` at the rest `X` (the codomain of `upperTriangleOpen d X`). -/
abbrev slotEvents (d : TwoDualizableData A) (X : B) : A ⊗ X ⟶ A ⊗ X :=
  (𝟙 A ⊗ₘ srcAt d.evDual X) ≫ sinkAtF d.coevDual (A ⊗ X)

/-- The carry of the opened slot letter past `U_A ⊗ G` (G4's `x1 ⊙ x2`): the source past `G`, then the sink. -/
abbrev slotEventsCarry (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') :
    (𝟙 A ⊗ₘ G) ≫ d.slotEvents R' ≅ d.slotEvents R ≫ (𝟙 A ⊗ₘ G) :=
  compNat (tlComp₂₂ A (srcBottomPast d.evDual G)) (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ G))

/-- `upperTriangleOpen_natural` solved for the carry of the opened letter: the block interchange of `T*_A` past `G`
conjugated by the opened triangle at both rests. -/
theorem slotEventsCarry_hom (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') :
    (d.slotEventsCarry G).hom =
      (𝟙 A ⊗ₘ G) ◁ (d.upperTriangleOpen R').inv ≫ (blockInterchange d.TStar G).hom ≫
        (d.upperTriangleOpen R).hom ▷ (𝟙 A ⊗ₘ G) := by
  have h := congrArg Iso.hom (d.upperTriangleOpen_natural G)
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at h
  rw [h, ← Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]


/-- **The carry of the opened letter splits along a factorization of the rest morphism** `h : G ≅ G₁ ⊙ G₂`: the carry
past `G₁` then past `G₂`, conjugated by `U_A ⊗ h` (the carry is `blockInterchange T*_A G` conjugated by the opened triangles,
`slotEventsCarry_hom`, and `blockInterchange_split`). -/
theorem slotEventsCarry_split (d : TwoDualizableData A) {R₁ R₂ R₃ : B} {G : R₁ ⟶ R₃} {G₁ : R₁ ⟶ R₂} {G₂ : R₂ ⟶ R₃}
    (h : G ≅ G₁ ≫ G₂) :
    d.slotEventsCarry G =
      whiskerRightIso (tlComp₁₂ A h) (d.slotEvents R₃) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (𝟙 A ⊗ₘ G₁) (d.slotEventsCarry G₂) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (d.slotEventsCarry G₁) (𝟙 A ⊗ₘ G₂) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (d.slotEvents R₁) (tlComp₁₂ A h).symm := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, slotEventsCarry_hom,
    whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, ← whiskerLeft_comp, Iso.hom_inv_id,
    whiskerLeft_id, id_whiskerRight, Category.id_comp, blockInterchange_hom_of_split d.TStar h]
  calc _ = 𝟙 _ ⊗≫ ((𝟙 A ⊗ₘ G) ◁ (d.upperTriangleOpen R₃).inv ≫ (tlComp₁₂ A h).hom ▷ (d.TStar ⊗ₘ 𝟙 R₃)) ⊗≫
          (𝟙 A ⊗ₘ G₁) ◁ (blockInterchange d.TStar G₂).hom ⊗≫
          (blockInterchange d.TStar G₁).hom ▷ (𝟙 A ⊗ₘ G₂) ⊗≫
          ((d.TStar ⊗ₘ 𝟙 R₁) ◁ (tlComp₁₂ A h).inv ≫ (d.upperTriangleOpen R₁).hom ▷ (𝟙 A ⊗ₘ G)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((tlComp₁₂ A h).hom ▷ d.slotEvents R₃ ≫
            ((𝟙 A ⊗ₘ G₁) ≫ (𝟙 A ⊗ₘ G₂)) ◁ (d.upperTriangleOpen R₃).inv) ⊗≫
          (𝟙 A ⊗ₘ G₁) ◁ (blockInterchange d.TStar G₂).hom ⊗≫
          (blockInterchange d.TStar G₁).hom ▷ (𝟙 A ⊗ₘ G₂) ⊗≫
          ((d.upperTriangleOpen R₁).hom ▷ ((𝟙 A ⊗ₘ G₁) ≫ (𝟙 A ⊗ₘ G₂)) ≫
            d.slotEvents R₁ ◁ (tlComp₁₂ A h).inv) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (tlComp₁₂ A h).hom (d.upperTriangleOpen R₃).inv,
          whisker_exchange (d.upperTriangleOpen R₁).hom (tlComp₁₂ A h).inv]
    _ = _ := by
        bicategory


/-- **The `Y`-unnesting of the opened letter is a modification in the pair strand**: along `E : Y' ⟶ Y₀`, the instances
of `slotEventsUnnestY` satisfy the axiom from the pasting of `a^•` natural, the carry `trComp₂₂ (slotEventsCarry E) R` of
the letter of the pair and `a` natural to the carry `slotEventsCarry (E ⊗ U_R)` of the nested letter (the tensorator
`trComp₂₂_compNat_isModif`, the two halves `slotSinkEventUnnestY_isModif_strand`, `slotSrcEventUnnestY_isModif_strand`;
the `≪⊗≫` glue is structural). -/
theorem slotEventsUnnestY_isModif_strand (d : TwoDualizableData A) {Y₀ Y' : B} (E : Y' ⟶ Y₀) (R : B) :
    IsModif
      (compNat (assocInvNat (𝟙 A) E (𝟙 R))
        (compNat (trComp₂₂ (d.slotEventsCarry E) R) (assocNat (𝟙 A) E (𝟙 R))))
      (d.slotEventsCarry (E ⊗ₘ 𝟙 R))
      (d.slotEventsUnnestY Y₀ R).hom (d.slotEventsUnnestY Y' R).hom := by
  have h₁ := ((trComp₂₂_compNat_isModif (tlComp₂₂ A (srcBottomPast d.evDual E))
    (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ E)) R).whiskerRight (assocNat (𝟙 A) E (𝟙 R))).whiskerLeft
    (assocInvNat (𝟙 A) E (𝟙 R))
  have h₂ := (d.slotSinkEventUnnestY_isModif_strand E R).whiskerLeft
    (compNat (assocInvNat (𝟙 A) E (𝟙 R)) (trComp₂₂ (tlComp₂₂ A (srcBottomPast d.evDual E)) R))
  have h₃ := (d.slotSrcEventUnnestY_isModif_strand E R).whiskerRight
    (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (E ⊗ₘ 𝟙 R)))
  rw [← tlComp₂₂_eq_whiskerNatLeft A (srcBottomPast d.evDual E),
    ← trComp₂₂_eq_whiskerNatRight (tlComp₂₂ A (srcBottomPast d.evDual E)) R,
    ← tlComp₂₂_eq_whiskerNatLeft A (srcBottomPast d.evDual (E ⊗ₘ 𝟙 R))] at h₃
  rw [← trComp₂₂_eq_whiskerNatRight (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ E)) R] at h₂
  unfold TwoDualizableData.slotEventsUnnestY
  refine IsModif.bicategoricalIsoComp h₁ ?_ (IsModif.bicategoricalIsoComp h₂ ?_
    (IsModif.bicategoricalIsoComp h₃ ?_ (IsModif.id _)))
  all_goals
    unfold IsModif
    simp only [compNat_hom, idNat_hom, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
      Category.assoc, whiskerLeft_comp, comp_whiskerRight]
    bicategory

set_option maxHeartbeats 1000000 in
/-- **The strand identity of the opened letter** along `E : Y' ⟶ Y₀`: carrying the nested letter past `U_A ⊗ (E ⊗ U_R)`,
then `a^•` natural, then the unnest pass at `Y'` equals the unnest pass at `Y₀`, `a^•` natural, then the carry of the
letter of the pair past `(U_A ⊗ E) ⊗ U_R` (`trComp₂₂ (slotEventsCarry E) R`). From `slotEventsUnnestY_isModif_strand`
and `assocUnit_isModif`, three interchanges. -/
theorem slotEvents_strand (d : TwoDualizableData A) {Y₀ Y' : B} (E : Y' ⟶ Y₀) (R : B) :
    (α_ _ _ _).symm ≪≫ whiskerRightIso (d.slotEventsCarry (E ⊗ₘ 𝟙 R)) (assocInv A Y₀ R) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (d.slotEvents (Y' ⊗ R)) (assocInvNat (𝟙 A) E (𝟙 R)) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (unnestPass (d.slotEventsUnnestY Y' R)) ((𝟙 A ⊗ₘ E) ⊗ₘ 𝟙 R) ≪≫ α_ _ _ _ =
      whiskerLeftIso (𝟙 A ⊗ₘ (E ⊗ₘ 𝟙 R)) (unnestPass (d.slotEventsUnnestY Y₀ R)) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (assocInvNat (𝟙 A) E (𝟙 R)) (d.slotEvents Y₀ ⊗ₘ 𝟙 R) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (assocInv A Y' R) (trComp₂₂ (d.slotEventsCarry E) R) := by
  have hB := (d.slotEventsUnnestY_isModif_strand E R).eq
  have hU := (assocUnit_isModif (𝟙 A) E (𝟙 R)).eq
  have hB' : (d.slotEventsCarry (E ⊗ₘ 𝟙 R)).hom ≫ (d.slotEventsUnnestY Y' R).inv ▷ (𝟙 A ⊗ₘ (E ⊗ₘ 𝟙 R)) =
      (𝟙 A ⊗ₘ (E ⊗ₘ 𝟙 R)) ◁ (d.slotEventsUnnestY Y₀ R).inv ≫
        (compNat (assocInvNat (𝟙 A) E (𝟙 R))
          (compNat (trComp₂₂ (d.slotEventsCarry E) R) (assocNat (𝟙 A) E (𝟙 R)))).hom := by
    rw [← cancel_epi ((𝟙 A ⊗ₘ (E ⊗ₘ 𝟙 R)) ◁ (d.slotEventsUnnestY Y₀ R).hom), ← Category.assoc, hB]
    simp only [Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id,
      ← whiskerLeft_comp_assoc, whiskerLeft_id, Category.id_comp]
  have hU' : (compNat (assocNat (𝟙 A) E (𝟙 R)) (assocInvNat (𝟙 A) E (𝟙 R))).hom ≫
        (assocUnit A Y' R).inv ▷ ((𝟙 A ⊗ₘ E) ⊗ₘ 𝟙 R) =
      ((𝟙 A ⊗ₘ E) ⊗ₘ 𝟙 R) ◁ (assocUnit A Y₀ R).inv ≫ (ρ_ ((𝟙 A ⊗ₘ E) ⊗ₘ 𝟙 R)).hom ≫
        (λ_ ((𝟙 A ⊗ₘ E) ⊗ₘ 𝟙 R)).inv := by
    rw [← cancel_epi (((𝟙 A ⊗ₘ E) ⊗ₘ 𝟙 R) ◁ (assocUnit A Y₀ R).hom), ← Category.assoc, hU]
    simp only [idNat, Iso.trans_hom, Iso.symm_hom, Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id,
      id_whiskerRight, Category.comp_id, ← whiskerLeft_comp_assoc, whiskerLeft_id, Category.id_comp]
  ext
  simp only [unnestPass, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    whiskerLeft_comp, comp_whiskerRight]
  calc _ = 𝟙 _ ⊗≫ (d.slotEventsCarry (E ⊗ₘ 𝟙 R)).hom ▷ assocInv A Y₀ R ⊗≫
          (d.slotEvents (Y' ⊗ R) ◁ (assocInvNat (𝟙 A) E (𝟙 R)).hom ≫ (d.slotEventsUnnestY Y' R).inv ▷ (assocInv A Y' R ≫ ((𝟙 A ⊗ₘ E) ⊗ₘ 𝟙 R))) ⊗≫
          assocInv A Y' R ◁ ((d.slotEvents Y' ⊗ₘ 𝟙 R) ◁ ((assocUnit A Y' R).inv ▷ ((𝟙 A ⊗ₘ E) ⊗ₘ 𝟙 R))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (d.slotEventsCarry (E ⊗ₘ 𝟙 R)).hom ▷ assocInv A Y₀ R ⊗≫
          ((d.slotEventsUnnestY Y' R).inv ▷ ((𝟙 A ⊗ₘ (E ⊗ₘ 𝟙 R)) ≫ assocInv A Y₀ R) ≫
            (assocInv A Y' R ≫ (d.slotEvents Y' ⊗ₘ 𝟙 R) ≫ assoc A Y' R) ◁ (assocInvNat (𝟙 A) E (𝟙 R)).hom) ⊗≫
          assocInv A Y' R ◁ ((d.slotEvents Y' ⊗ₘ 𝟙 R) ◁ ((assocUnit A Y' R).inv ▷ ((𝟙 A ⊗ₘ E) ⊗ₘ 𝟙 R))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (d.slotEventsUnnestY Y' R).inv (assocInvNat (𝟙 A) E (𝟙 R)).hom]
    _ = 𝟙 _ ⊗≫ ((d.slotEventsCarry (E ⊗ₘ 𝟙 R)).hom ≫ (d.slotEventsUnnestY Y' R).inv ▷ (𝟙 A ⊗ₘ (E ⊗ₘ 𝟙 R))) ▷ assocInv A Y₀ R ⊗≫
          (assocInv A Y' R ≫ (d.slotEvents Y' ⊗ₘ 𝟙 R) ≫ assoc A Y' R) ◁ (assocInvNat (𝟙 A) E (𝟙 R)).hom ⊗≫
          assocInv A Y' R ◁ ((d.slotEvents Y' ⊗ₘ 𝟙 R) ◁ ((assocUnit A Y' R).inv ▷ ((𝟙 A ⊗ₘ E) ⊗ₘ 𝟙 R))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((𝟙 A ⊗ₘ (E ⊗ₘ 𝟙 R)) ◁ (d.slotEventsUnnestY Y₀ R).inv ≫ (compNat (assocInvNat (𝟙 A) E (𝟙 R)) (compNat (trComp₂₂ (d.slotEventsCarry E) R) (assocNat (𝟙 A) E (𝟙 R)))).hom) ▷ assocInv A Y₀ R ⊗≫
          (assocInv A Y' R ≫ (d.slotEvents Y' ⊗ₘ 𝟙 R) ≫ assoc A Y' R) ◁ (assocInvNat (𝟙 A) E (𝟙 R)).hom ⊗≫
          assocInv A Y' R ◁ ((d.slotEvents Y' ⊗ₘ 𝟙 R) ◁ ((assocUnit A Y' R).inv ▷ ((𝟙 A ⊗ₘ E) ⊗ₘ 𝟙 R))) ⊗≫ 𝟙 _ := by
        rw [hB']
    _ = 𝟙 _ ⊗≫ (𝟙 A ⊗ₘ (E ⊗ₘ 𝟙 R)) ◁ ((d.slotEventsUnnestY Y₀ R).inv ▷ assocInv A Y₀ R) ⊗≫
          (assocInvNat (𝟙 A) E (𝟙 R)).hom ▷ ((d.slotEvents Y₀ ⊗ₘ 𝟙 R) ≫ (assoc A Y₀ R ≫ assocInv A Y₀ R)) ⊗≫
          assocInv A Y' R ◁ ((trComp₂₂ (d.slotEventsCarry E) R).hom ▷ (assoc A Y₀ R ≫ assocInv A Y₀ R) ≫
            ((d.slotEvents Y' ⊗ₘ 𝟙 R) ≫ ((𝟙 A ⊗ₘ E) ⊗ₘ 𝟙 R)) ◁ (assocUnit A Y₀ R).inv) ⊗≫ 𝟙 _ := by
        simp only [compNat_hom]
        calc _ = 𝟙 _ ⊗≫ (𝟙 A ⊗ₘ (E ⊗ₘ 𝟙 R)) ◁ ((d.slotEventsUnnestY Y₀ R).inv ▷ assocInv A Y₀ R) ⊗≫
              (assocInvNat (𝟙 A) E (𝟙 R)).hom ▷ ((d.slotEvents Y₀ ⊗ₘ 𝟙 R) ≫ (assoc A Y₀ R ≫ assocInv A Y₀ R)) ⊗≫
              assocInv A Y' R ◁ ((trComp₂₂ (d.slotEventsCarry E) R).hom ▷ (assoc A Y₀ R ≫ assocInv A Y₀ R)) ⊗≫
              (assocInv A Y' R ≫ (d.slotEvents Y' ⊗ₘ 𝟙 R)) ◁
                ((compNat (assocNat (𝟙 A) E (𝟙 R)) (assocInvNat (𝟙 A) E (𝟙 R))).hom ≫
                  (assocUnit A Y' R).inv ▷ ((𝟙 A ⊗ₘ E) ⊗ₘ 𝟙 R)) ⊗≫ 𝟙 _ := by
              simp only [compNat_hom]
              bicategory
          _ = _ := by
              rw [hU']
              simp only [whiskerLeft_comp]
              bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 A ⊗ₘ (E ⊗ₘ 𝟙 R)) ◁ ((d.slotEventsUnnestY Y₀ R).inv ▷ assocInv A Y₀ R) ⊗≫
          (assocInvNat (𝟙 A) E (𝟙 R)).hom ▷ ((d.slotEvents Y₀ ⊗ₘ 𝟙 R) ≫ (assoc A Y₀ R ≫ assocInv A Y₀ R)) ⊗≫
          assocInv A Y' R ◁ ((((𝟙 A ⊗ₘ E) ⊗ₘ 𝟙 R) ≫ (d.slotEvents Y₀ ⊗ₘ 𝟙 R)) ◁ (assocUnit A Y₀ R).inv ≫
            (trComp₂₂ (d.slotEventsCarry E) R).hom ▷ 𝟙 _) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (trComp₂₂ (d.slotEventsCarry E) R).hom (assocUnit A Y₀ R).inv]
    _ = 𝟙 _ ⊗≫ (𝟙 A ⊗ₘ (E ⊗ₘ 𝟙 R)) ◁ ((d.slotEventsUnnestY Y₀ R).inv ▷ assocInv A Y₀ R) ⊗≫
          ((assocInvNat (𝟙 A) E (𝟙 R)).hom ▷ ((d.slotEvents Y₀ ⊗ₘ 𝟙 R) ≫ (assoc A Y₀ R ≫ assocInv A Y₀ R)) ≫
            (assocInv A Y' R ≫ ((𝟙 A ⊗ₘ E) ⊗ₘ 𝟙 R)) ◁ ((d.slotEvents Y₀ ⊗ₘ 𝟙 R) ◁ (assocUnit A Y₀ R).inv)) ⊗≫
          assocInv A Y' R ◁ (trComp₂₂ (d.slotEventsCarry E) R).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 A ⊗ₘ (E ⊗ₘ 𝟙 R)) ◁ ((d.slotEventsUnnestY Y₀ R).inv ▷ assocInv A Y₀ R) ⊗≫
          (((𝟙 A ⊗ₘ (E ⊗ₘ 𝟙 R)) ≫ assocInv A Y₀ R) ◁ ((d.slotEvents Y₀ ⊗ₘ 𝟙 R) ◁ (assocUnit A Y₀ R).inv) ≫
            (assocInvNat (𝟙 A) E (𝟙 R)).hom ▷ ((d.slotEvents Y₀ ⊗ₘ 𝟙 R) ≫ 𝟙 _)) ⊗≫
          assocInv A Y' R ◁ (trComp₂₂ (d.slotEventsCarry E) R).hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (assocInvNat (𝟙 A) E (𝟙 R)).hom ((d.slotEvents Y₀ ⊗ₘ 𝟙 R) ◁ (assocUnit A Y₀ R).inv)]
    _ = _ := by
        bicategory

set_option maxHeartbeats 1000000 in
/-- **The letter lemma of the opened slot at the rest `R`** (G4's `x1 ⊙ x2` with the nest passes of `x6`, `x7`): the carry
of the nested letter `E*_8 ⊙ C*_7` past `E_6` at the rest `A* ⊗ R`, the enclosed nest, and the nest pass (the inverse carry
past `E_r`, then the unnest pass at `Y`) equal the unnest pass at `A*`, the enclosed nest, and the carry of the letter of the
pair past `U_A ⊗ E_6` whiskered by `U_R` (`trComp₂₂ (slotEventsCarry E_6^0) R`). From `slotEventsCarry_split` along
`sinkRegroup` and the strand identity `slotEvents_strand` at `E_6^0 : Y ⟶ A*`. -/
theorem slotEventsCarry_nest (d : TwoDualizableData A) (R : B) :
    (α_ _ _ _).symm ≪≫
      whiskerRightIso (d.slotEventsCarry (sinkAtF d.ev (d.dual ⊗ R))) (assocInv A d.dual R) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (d.slotEvents (d.dual ⊗ (A ⊗ (d.dual ⊗ R)))) (enclosedNest (x := A) (w := d.dual) d.ev R) ≪≫
      (α_ _ _ _).symm ≪≫
      whiskerRightIso
        (compNat (d.slotEventsCarry ((𝟙 d.dual ⊗ₘ assocInv A d.dual R) ≫ assocInv d.dual (A ⊗ d.dual) R)).symm
          (unnestPass (d.slotEventsUnnestY (d.dual ⊗ (A ⊗ d.dual)) R)))
        ((𝟙 A ⊗ₘ sinkAtF d.ev d.dual) ⊗ₘ 𝟙 R) ≪≫ α_ _ _ _ =
    whiskerLeftIso (𝟙 A ⊗ₘ sinkAtF d.ev (d.dual ⊗ R)) (unnestPass (d.slotEventsUnnestY d.dual R)) ≪≫
      (α_ _ _ _).symm ≪≫
      whiskerRightIso (enclosedNest (x := A) (w := d.dual) d.ev R) (d.slotEvents d.dual ⊗ₘ 𝟙 R) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual R) ≫ assocInv d.dual (A ⊗ d.dual) R)) ≫
          assocInv A (d.dual ⊗ (A ⊗ d.dual)) R)
        (trComp₂₂ (d.slotEventsCarry (sinkAtF d.ev d.dual)) R) := by
  have hS := congrArg Iso.hom (d.slotEvents_strand (sinkAtF d.ev d.dual) R)
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at hS
  rw [d.slotEventsCarry_split (sinkRegroup d.ev d.dual R)]
  ext
  simp only [enclosedNest, tlComp₁₂, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [compNat_hom (d.slotEventsCarry ((𝟙 d.dual ⊗ₘ assocInv A d.dual R) ≫ assocInv d.dual (A ⊗ d.dual) R)).symm
    (unnestPass (d.slotEventsUnnestY (d.dual ⊗ (A ⊗ d.dual)) R))]
  simp only [Iso.symm_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  calc _ = 𝟙 _ ⊗≫ ((tlWhisk A (sinkRegroup d.ev d.dual R)).hom ≫
            (tensorLeftComp A ((𝟙 d.dual ⊗ₘ assocInv A d.dual R) ≫ assocInv d.dual (A ⊗ d.dual) R)
              (sinkAtF d.ev d.dual ⊗ₘ 𝟙 R)).inv) ▷ (d.slotEvents (d.dual ⊗ R) ≫ assocInv A d.dual R) ⊗≫
          (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual R) ≫ assocInv d.dual (A ⊗ d.dual) R)) ◁
            ((d.slotEventsCarry (sinkAtF d.ev d.dual ⊗ₘ 𝟙 R)).hom ▷ assocInv A d.dual R) ⊗≫
          (d.slotEventsCarry ((𝟙 d.dual ⊗ₘ assocInv A d.dual R) ≫ assocInv d.dual (A ⊗ d.dual) R)).hom ▷
            ((𝟙 A ⊗ₘ (sinkAtF d.ev d.dual ⊗ₘ 𝟙 R)) ≫ assocInv A d.dual R) ⊗≫
          d.slotEvents (d.dual ⊗ (A ⊗ (d.dual ⊗ R))) ◁
            (((tensorLeftComp A ((𝟙 d.dual ⊗ₘ assocInv A d.dual R) ≫ assocInv d.dual (A ⊗ d.dual) R)
                (sinkAtF d.ev d.dual ⊗ₘ 𝟙 R)).hom ≫ (tlWhisk A (sinkRegroup d.ev d.dual R)).inv ≫
              (tlWhisk A (sinkRegroup d.ev d.dual R)).hom ≫
              (tensorLeftComp A ((𝟙 d.dual ⊗ₘ assocInv A d.dual R) ≫ assocInv d.dual (A ⊗ d.dual) R)
                (sinkAtF d.ev d.dual ⊗ₘ 𝟙 R)).inv) ▷ assocInv A d.dual R) ⊗≫
          ((d.slotEvents (d.dual ⊗ (A ⊗ (d.dual ⊗ R))) ≫
                (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual R) ≫ assocInv d.dual (A ⊗ d.dual) R))) ◁
              (assocInvNat (𝟙 A) (sinkAtF d.ev d.dual) (𝟙 R)).hom ≫
            (d.slotEventsCarry ((𝟙 d.dual ⊗ₘ assocInv A d.dual R) ≫ assocInv d.dual (A ⊗ d.dual) R)).inv ▷
              (assocInv A (d.dual ⊗ (A ⊗ d.dual)) R ≫ ((𝟙 A ⊗ₘ sinkAtF d.ev d.dual) ⊗ₘ 𝟙 R))) ⊗≫
          (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual R) ≫ assocInv d.dual (A ⊗ d.dual) R)) ◁
            ((unnestPass (d.slotEventsUnnestY (d.dual ⊗ (A ⊗ d.dual)) R)).hom ▷
              ((𝟙 A ⊗ₘ sinkAtF d.ev d.dual) ⊗ₘ 𝟙 R)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((tlWhisk A (sinkRegroup d.ev d.dual R)).hom ≫
            (tensorLeftComp A ((𝟙 d.dual ⊗ₘ assocInv A d.dual R) ≫ assocInv d.dual (A ⊗ d.dual) R)
              (sinkAtF d.ev d.dual ⊗ₘ 𝟙 R)).inv) ▷ (d.slotEvents (d.dual ⊗ R) ≫ assocInv A d.dual R) ⊗≫
          (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual R) ≫ assocInv d.dual (A ⊗ d.dual) R)) ◁
            ((d.slotEventsCarry (sinkAtF d.ev d.dual ⊗ₘ 𝟙 R)).hom ▷ assocInv A d.dual R) ⊗≫
          (((d.slotEventsCarry ((𝟙 d.dual ⊗ₘ assocInv A d.dual R) ≫ assocInv d.dual (A ⊗ d.dual) R)).hom ▷
                ((𝟙 A ⊗ₘ (sinkAtF d.ev d.dual ⊗ₘ 𝟙 R)) ≫ assocInv A d.dual R) ≫
              (d.slotEvents (d.dual ⊗ (A ⊗ (d.dual ⊗ R))) ≫
                  (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual R) ≫ assocInv d.dual (A ⊗ d.dual) R))) ◁
                (assocInvNat (𝟙 A) (sinkAtF d.ev d.dual) (𝟙 R)).hom) ≫
            (d.slotEventsCarry ((𝟙 d.dual ⊗ₘ assocInv A d.dual R) ≫ assocInv d.dual (A ⊗ d.dual) R)).inv ▷
              (assocInv A (d.dual ⊗ (A ⊗ d.dual)) R ≫ ((𝟙 A ⊗ₘ sinkAtF d.ev d.dual) ⊗ₘ 𝟙 R))) ⊗≫
          (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual R) ≫ assocInv d.dual (A ⊗ d.dual) R)) ◁
            ((unnestPass (d.slotEventsUnnestY (d.dual ⊗ (A ⊗ d.dual)) R)).hom ▷
              ((𝟙 A ⊗ₘ sinkAtF d.ev d.dual) ⊗ₘ 𝟙 R)) ⊗≫ 𝟙 _ := by
        simp only [Iso.inv_hom_id_assoc, Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id]
        bicategory
    _ = 𝟙 _ ⊗≫ ((tlWhisk A (sinkRegroup d.ev d.dual R)).hom ≫
            (tensorLeftComp A ((𝟙 d.dual ⊗ₘ assocInv A d.dual R) ≫ assocInv d.dual (A ⊗ d.dual) R)
              (sinkAtF d.ev d.dual ⊗ₘ 𝟙 R)).inv) ▷ (d.slotEvents (d.dual ⊗ R) ≫ assocInv A d.dual R) ⊗≫
          (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual R) ≫ assocInv d.dual (A ⊗ d.dual) R)) ◁
            ((d.slotEventsCarry (sinkAtF d.ev d.dual ⊗ₘ 𝟙 R)).hom ▷ assocInv A d.dual R) ⊗≫
          ((((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual R) ≫ assocInv d.dual (A ⊗ d.dual) R)) ≫
                  d.slotEvents ((d.dual ⊗ (A ⊗ d.dual)) ⊗ R)) ◁ (assocInvNat (𝟙 A) (sinkAtF d.ev d.dual) (𝟙 R)).hom ≫
              (d.slotEventsCarry ((𝟙 d.dual ⊗ₘ assocInv A d.dual R) ≫ assocInv d.dual (A ⊗ d.dual) R)).hom ▷
                (assocInv A (d.dual ⊗ (A ⊗ d.dual)) R ≫ ((𝟙 A ⊗ₘ sinkAtF d.ev d.dual) ⊗ₘ 𝟙 R))) ≫
            (d.slotEventsCarry ((𝟙 d.dual ⊗ₘ assocInv A d.dual R) ≫ assocInv d.dual (A ⊗ d.dual) R)).inv ▷
              (assocInv A (d.dual ⊗ (A ⊗ d.dual)) R ≫ ((𝟙 A ⊗ₘ sinkAtF d.ev d.dual) ⊗ₘ 𝟙 R))) ⊗≫
          (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual R) ≫ assocInv d.dual (A ⊗ d.dual) R)) ◁
            ((unnestPass (d.slotEventsUnnestY (d.dual ⊗ (A ⊗ d.dual)) R)).hom ▷
              ((𝟙 A ⊗ₘ sinkAtF d.ev d.dual) ⊗ₘ 𝟙 R)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange
          (d.slotEventsCarry ((𝟙 d.dual ⊗ₘ assocInv A d.dual R) ≫ assocInv d.dual (A ⊗ d.dual) R)).hom
          (assocInvNat (𝟙 A) (sinkAtF d.ev d.dual) (𝟙 R)).hom]
    _ = 𝟙 _ ⊗≫ ((tlWhisk A (sinkRegroup d.ev d.dual R)).hom ≫
            (tensorLeftComp A ((𝟙 d.dual ⊗ₘ assocInv A d.dual R) ≫ assocInv d.dual (A ⊗ d.dual) R)
              (sinkAtF d.ev d.dual ⊗ₘ 𝟙 R)).inv) ▷ (d.slotEvents (d.dual ⊗ R) ≫ assocInv A d.dual R) ⊗≫
          (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual R) ≫ assocInv d.dual (A ⊗ d.dual) R)) ◁
            ((α_ _ _ _).inv ≫ (d.slotEventsCarry (sinkAtF d.ev d.dual ⊗ₘ 𝟙 R)).hom ▷ assocInv A d.dual R ≫
              (α_ _ _ _).hom ≫
              d.slotEvents ((d.dual ⊗ (A ⊗ d.dual)) ⊗ R) ◁ (assocInvNat (𝟙 A) (sinkAtF d.ev d.dual) (𝟙 R)).hom ≫
              (α_ _ _ _).inv ≫
              (unnestPass (d.slotEventsUnnestY (d.dual ⊗ (A ⊗ d.dual)) R)).hom ▷
                ((𝟙 A ⊗ₘ sinkAtF d.ev d.dual) ⊗ₘ 𝟙 R) ≫ (α_ _ _ _).hom) ⊗≫ 𝟙 _ := by
        simp only [Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id]
        bicategory
    _ = 𝟙 _ ⊗≫ ((tlWhisk A (sinkRegroup d.ev d.dual R)).hom ≫
            (tensorLeftComp A ((𝟙 d.dual ⊗ₘ assocInv A d.dual R) ≫ assocInv d.dual (A ⊗ d.dual) R)
              (sinkAtF d.ev d.dual ⊗ₘ 𝟙 R)).inv) ▷ (d.slotEvents (d.dual ⊗ R) ≫ assocInv A d.dual R) ⊗≫
          (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual R) ≫ assocInv d.dual (A ⊗ d.dual) R)) ◁
            ((𝟙 A ⊗ₘ (sinkAtF d.ev d.dual ⊗ₘ 𝟙 R)) ◁ (unnestPass (d.slotEventsUnnestY d.dual R)).hom ≫
              (α_ _ _ _).inv ≫
              (assocInvNat (𝟙 A) (sinkAtF d.ev d.dual) (𝟙 R)).hom ▷ (d.slotEvents d.dual ⊗ₘ 𝟙 R) ≫ (α_ _ _ _).hom ≫
              assocInv A (d.dual ⊗ (A ⊗ d.dual)) R ◁ (trComp₂₂ (d.slotEventsCarry (sinkAtF d.ev d.dual)) R).hom) ⊗≫
          𝟙 _ := by
        rw [hS]
    _ = 𝟙 _ ⊗≫ (((tlWhisk A (sinkRegroup d.ev d.dual R)).hom ≫
            (tensorLeftComp A ((𝟙 d.dual ⊗ₘ assocInv A d.dual R) ≫ assocInv d.dual (A ⊗ d.dual) R)
              (sinkAtF d.ev d.dual ⊗ₘ 𝟙 R)).inv) ▷ (d.slotEvents (d.dual ⊗ R) ≫ assocInv A d.dual R) ≫
            ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual R) ≫ assocInv d.dual (A ⊗ d.dual) R)) ≫
                (𝟙 A ⊗ₘ (sinkAtF d.ev d.dual ⊗ₘ 𝟙 R))) ◁ (unnestPass (d.slotEventsUnnestY d.dual R)).hom) ⊗≫
          (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual R) ≫ assocInv d.dual (A ⊗ d.dual) R)) ◁
            ((assocInvNat (𝟙 A) (sinkAtF d.ev d.dual) (𝟙 R)).hom ▷ (d.slotEvents d.dual ⊗ₘ 𝟙 R)) ⊗≫
          ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual R) ≫ assocInv d.dual (A ⊗ d.dual) R)) ≫
              assocInv A (d.dual ⊗ (A ⊗ d.dual)) R) ◁
            (trComp₂₂ (d.slotEventsCarry (sinkAtF d.ev d.dual)) R).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((𝟙 A ⊗ₘ sinkAtF d.ev (d.dual ⊗ R)) ◁ (unnestPass (d.slotEventsUnnestY d.dual R)).hom ≫
            ((tlWhisk A (sinkRegroup d.ev d.dual R)).hom ≫
              (tensorLeftComp A ((𝟙 d.dual ⊗ₘ assocInv A d.dual R) ≫ assocInv d.dual (A ⊗ d.dual) R)
                (sinkAtF d.ev d.dual ⊗ₘ 𝟙 R)).inv) ▷ (assocInv A d.dual R ≫ (d.slotEvents d.dual ⊗ₘ 𝟙 R))) ⊗≫
          (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual R) ≫ assocInv d.dual (A ⊗ d.dual) R)) ◁
            ((assocInvNat (𝟙 A) (sinkAtF d.ev d.dual) (𝟙 R)).hom ▷ (d.slotEvents d.dual ⊗ₘ 𝟙 R)) ⊗≫
          ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual R) ≫ assocInv d.dual (A ⊗ d.dual) R)) ≫
              assocInv A (d.dual ⊗ (A ⊗ d.dual)) R) ◁
            (trComp₂₂ (d.slotEventsCarry (sinkAtF d.ev d.dual)) R).hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by
        bicategory

end TwoDualizableData

end SlotEvents

end

end Cattrace
