import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTrianglesMirror
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Syllepsis
import Cattrace.Bicategory.VerticalMate

/-!
# The a•-naturality at `a_{W,Z,Y}` in the middle slot is the mate of the a•-naturality at `a•_{W,Z,Y}` (weak class; upper mirror)

The token mirror (su's dictionary: tensor factors reversed, `assoc ↔ assocInv`, `assocNat ↔ assocInvNat` with reversed arguments,
`assocUnit ↔ assocCounit.symm`, `whiskerLeftEquiv* ↔ whiskerRightEquiv*`, `unitLeftNest ↔ unitRightNest`) of G4 KIT's
`AssocNatAssocInvMidDemateWeak` (node `lem_assocnat_mid_demate_weak`, landed 2026-11-17 21:48Z) together with its bookkeeping module
`AssocNatMidDemateWeakBookkeeping`, for su's (O°) mirror of R4 (the mirrored step (7) of R4b). The proofs are the originals' with the mirrored
ingredients: `(assocEquiv B).inv.naturality_naturality`, `assocInvNat_comp`, `assocInvNat_id_id_id_conj`, `assocUnit_assocCounit_left_mirror`,
and the generic mate lemmas (`eq_vmate_of_whiskerRight`, `left_triangle_comp_of_explicit`, `right_triangle_of_left_triangle`,
`whiskerLeftEquiv_left_triangle`, `whiskerRightEquiv_left_triangle`). Binder `[MonoidalBicategoryWeak B]` as the original.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **Mirror of `midDemate_nestedCounit_eq`** (the nested counit of `U_V ⊗ (a• ⊗ U_X) ⊣ U_V ⊗ (a ⊗ U_X)` against the tensorator junk of
`assocInvNat_comp` at `(U_V ⊙ U_V, a ⊙ a•, U_X ⊙ U_X)`); same recipe as the original (unfold, merge the `map₂`s, `Prod.ext`). -/
theorem midDemate_nestedCounit_eq_mirror (X Y Z W V : B) :
    ((tensorFun B).mapComp (𝟙 V ×ₘ (assoc W Z Y ⊗ₘ 𝟙 X)) (𝟙 V ×ₘ (assocInv W Z Y ⊗ₘ 𝟙 X))).inv ≫ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 V ≫ 𝟙 V)) ((tensorFun B).mapComp (assoc W Z Y ×ₘ 𝟙 X) (assocInv W Z Y ×ₘ 𝟙 X)))).inv ≫ (tensorFun B).map₂ ((λ_ (𝟙 V)).hom ×ₘ (tensorFun B).map₂ ((assocUnit W Z Y).inv ×ₘ (λ_ (𝟙 X)).hom)) ≫ (unitLeftNest V ((W ⊗ Z) ⊗ Y) X).hom = (whiskerLeftEquivCounit V (whiskerRightEquivCounit (assocUnit W Z Y).symm X)).hom := by
  simp only [whiskerLeftEquivCounit, whiskerRightEquivCounit, tensorLeftComp, tensorRightComp, unitLeftNest, Iso.trans_hom,
    Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  have e1 : (𝟙 (assoc W Z Y ≫ assocInv W Z Y) ×ₘ (λ_ (𝟙 X)).hom) ≫ ((assocUnit W Z Y).inv ×ₘ 𝟙 (𝟙 X)) = (assocUnit W Z Y).inv ×ₘ (λ_ (𝟙 X)).hom := Prod.ext (Category.id_comp _) (Category.comp_id _)
  rw [e1]
  congr 3
  exact Prod.ext (by simp) (by simp)

/-- **Mirror of `midDemate_leftNestedCounit_eq`** (the nested counit of `(U_V ⊗ a•) ⊗ U_X ⊣ (U_V ⊗ a) ⊗ U_X` against the other tensorator junk;
the unit constraint `tensorIdLeft` meets the per-cell corollary here). -/
theorem midDemate_leftNestedCounit_eq_mirror (X Y Z W V : B) :
    ((tensorFun B).mapComp ((𝟙 V ⊗ₘ assoc W Z Y) ×ₘ 𝟙 X) ((𝟙 V ⊗ₘ assocInv W Z Y) ×ₘ 𝟙 X)).inv ≫ ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 V ×ₘ assoc W Z Y) (𝟙 V ×ₘ assocInv W Z Y)) (Iso.refl (𝟙 X ≫ 𝟙 X)))).inv ≫ (tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ (𝟙 V)).hom ×ₘ (assocUnit W Z Y).inv) ×ₘ (λ_ (𝟙 X)).hom) ≫ (unitRightNest V ((W ⊗ Z) ⊗ Y) X).hom = (whiskerRightEquivCounit (whiskerLeftEquivCounit V (assocUnit W Z Y).symm) X).hom := by
  simp only [whiskerRightEquivCounit, whiskerLeftEquivCounit, tensorRightComp, tensorLeftComp, unitRightNest, tensorIdLeft, Iso.trans_hom,
    Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  have e1 : ((λ_ (𝟙 V)).hom ×ₘ 𝟙 (assoc W Z Y ≫ assocInv W Z Y)) ≫ (𝟙 (𝟙 V) ×ₘ (assocUnit W Z Y).inv) = (λ_ (𝟙 V)).hom ×ₘ (assocUnit W Z Y).inv := Prod.ext (Category.comp_id _) (Category.id_comp _)
  rw [e1]
  congr 3
  exact Prod.ext (by simp) (by simp)

/-- **Mirror of `assocNat_assocInv_mid_counit_paste`**: the pasting of the a•-naturality squares at `(U_V, a_{W,Z,Y}, U_X)` and
`(U_V, a•_{W,Z,Y}, U_X)` is the counit of the mirrored letter `E° ⊣ E'°` on the left closed against that of `F° ⊣ F'°` on the right;
from the pseudonaturality of `a•` at the composite `(U ⊙ U, a ⊙ a•, U ⊙ U)` natural in `(λ, (η^a)⁻¹, λ)` (`assocInvNat_comp`,
`assocInvNat_id_id_id_conj`) and the two bookkeeping lemmas above. -/
theorem assocInvNat_assoc_mid_counit_paste_mirror (X Y Z W V : B) :
    (squarePaste (assocInvNat (𝟙 V) (assoc W Z Y) (𝟙 X)) (assocInvNat (𝟙 V) (assocInv W Z Y) (𝟙 X))).hom = (whiskerLeftEquivCounit V (whiskerRightEquivCounit (assocUnit W Z Y).symm X)).hom ▷ (assocInv V ((W ⊗ Z) ⊗ Y) X) ≫ (λ_ (assocInv V ((W ⊗ Z) ⊗ Y) X)).hom ≫ (ρ_ (assocInv V ((W ⊗ Z) ⊗ Y) X)).inv ≫ (assocInv V ((W ⊗ Z) ⊗ Y) X) ◁ (whiskerRightEquivCounit (whiskerLeftEquivCounit V (assocUnit W Z Y).symm) X).inv := by
  have hnat : (tensorFun B).map₂ ((λ_ (𝟙 V)).hom ×ₘ (tensorFun B).map₂ ((assocUnit W Z Y).inv ×ₘ (λ_ (𝟙 X)).hom)) ▷ (assocInv V ((W ⊗ Z) ⊗ Y) X) ≫ (assocInvNat (𝟙 V) (𝟙 ((W ⊗ Z) ⊗ Y)) (𝟙 X)).hom = (assocInvNat (𝟙 V ≫ 𝟙 V) (assoc W Z Y ≫ assocInv W Z Y) (𝟙 X ≫ 𝟙 X)).hom ≫ (assocInv V ((W ⊗ Z) ⊗ Y) X) ◁ (tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ (𝟙 V)).hom ×ₘ (assocUnit W Z Y).inv) ×ₘ (λ_ (𝟙 X)).hom) :=
    (assocEquiv B).inv.naturality_naturality (a := (V, (W ⊗ Z) ⊗ Y, X)) (b := (V, (W ⊗ Z) ⊗ Y, X))
      (f := (𝟙 V ≫ 𝟙 V) ×ₘ ((assoc W Z Y ≫ assocInv W Z Y) ×ₘ (𝟙 X ≫ 𝟙 X))) (g := 𝟙 V ×ₘ (𝟙 ((W ⊗ Z) ⊗ Y) ×ₘ 𝟙 X))
      ((λ_ (𝟙 V)).hom ×ₘ ((assocUnit W Z Y).inv ×ₘ (λ_ (𝟙 X)).hom))
  rw [BraidedMonoidalBicategory.assocInvNat_comp, assocInvNat_id_id_id_conj] at hnat
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom, squarePaste_hom,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc] at hnat
  have key : (whiskerLeftEquivCounit V (whiskerRightEquivCounit (assocUnit W Z Y).symm X)).hom ▷ (assocInv V ((W ⊗ Z) ⊗ Y) X) ≫ (λ_ (assocInv V ((W ⊗ Z) ⊗ Y) X)).hom ≫ (ρ_ (assocInv V ((W ⊗ Z) ⊗ Y) X)).inv = (squarePaste (assocInvNat (𝟙 V) (assoc W Z Y) (𝟙 X)) (assocInvNat (𝟙 V) (assocInv W Z Y) (𝟙 X))).hom ≫ (assocInv V ((W ⊗ Z) ⊗ Y) X) ◁ (whiskerRightEquivCounit (whiskerLeftEquivCounit V (assocUnit W Z Y).symm) X).hom := by
    rw [← midDemate_nestedCounit_eq_mirror, ← midDemate_leftNestedCounit_eq_mirror]
    rw [← cancel_epi ((((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 V ≫ 𝟙 V)) ((tensorFun B).mapComp (assoc W Z Y ×ₘ 𝟙 X) (assocInv W Z Y ×ₘ 𝟙 X)))).hom ≫ ((tensorFun B).mapComp (𝟙 V ×ₘ (assoc W Z Y ⊗ₘ 𝟙 X)) (𝟙 V ×ₘ (assocInv W Z Y ⊗ₘ 𝟙 X))).hom) ▷ (assocInv V ((W ⊗ Z) ⊗ Y) X)), ← cancel_mono ((assocInv V ((W ⊗ Z) ⊗ Y) X) ◁ (unitRightNest V ((W ⊗ Z) ⊗ Y) X).inv)]
    simp only [squarePaste_hom, comp_whiskerRight, whiskerLeft_comp, Category.assoc, hom_inv_whiskerRight_assoc,
      whiskerLeft_hom_inv, Category.comp_id]
    exact hnat
  have key' : (squarePaste (assocInvNat (𝟙 V) (assoc W Z Y) (𝟙 X)) (assocInvNat (𝟙 V) (assocInv W Z Y) (𝟙 X))).hom = (whiskerLeftEquivCounit V (whiskerRightEquivCounit (assocUnit W Z Y).symm X)).hom ▷ (assocInv V ((W ⊗ Z) ⊗ Y) X) ≫ (λ_ (assocInv V ((W ⊗ Z) ⊗ Y) X)).hom ≫ (ρ_ (assocInv V ((W ⊗ Z) ⊗ Y) X)).inv ≫ (assocInv V ((W ⊗ Z) ⊗ Y) X) ◁ (whiskerRightEquivCounit (whiskerLeftEquivCounit V (assocUnit W Z Y).symm) X).inv := by
    rw [← cancel_mono ((assocInv V ((W ⊗ Z) ⊗ Y) X) ◁ (whiskerRightEquivCounit (whiskerLeftEquivCounit V (assocUnit W Z Y).symm) X).hom), ← key]
    simp only [Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]
  exact key'

/-- **Mirror of `assocNat_assocInv_mid_eq_vmate`**: the middle-slot a•-naturality at `a_{W,Z,Y}` is the vertical mate of the a•-naturality at
`a•_{W,Z,Y}` along the mirrored letters (counit `whiskerLeftEquivCounit V (whiskerRightEquivCounit (assocUnit W Z Y).symm X)`, unit
`whiskerRightEquivUnit (whiskerLeftEquivUnit V (assocCounit W Z Y).symm) X`); by the uniqueness of mates with the right triangle of `F° ⊣ F'°`. -/
theorem assocInvNat_assoc_mid_eq_vmate_mirror (X Y Z W V : B) :
    assocInvNat (𝟙 V) (assoc W Z Y) (𝟙 X) = vmate (whiskerLeftEquivCounit V (whiskerRightEquivCounit (assocUnit W Z Y).symm X)) (whiskerRightEquivUnit (whiskerLeftEquivUnit V (assocCounit W Z Y).symm) X) (assocInvNat (𝟙 V) (assocInv W Z Y) (𝟙 X)) := by
  have tri_a := assocUnit_assocCounit_left_mirror Y Z W
  have triF := left_triangle_comp_of_explicit (whiskerRightEquivUnit (whiskerLeftEquivUnit V (assocCounit W Z Y).symm) X)
    (whiskerRightEquivCounit (whiskerLeftEquivCounit V (assocUnit W Z Y).symm) X)
    (whiskerRightEquiv_left_triangle (whiskerLeftEquivUnit V (assocCounit W Z Y).symm) (whiskerLeftEquivCounit V (assocUnit W Z Y).symm)
      (whiskerLeftEquiv_left_triangle V (assocCounit W Z Y).symm (assocUnit W Z Y).symm tri_a) X)
  have hT := right_triangle_of_left_triangle _ _ triF
  have k := assocInvNat_assoc_mid_counit_paste_mirror X Y Z W V
  rw [squarePaste_hom] at k
  have h : (assocInvNat (𝟙 V) (assoc W Z Y) (𝟙 X)).hom ▷ ((𝟙 V ⊗ₘ assocInv W Z Y) ⊗ₘ 𝟙 X) ≫ (α_ _ _ _).hom ≫ (assocInv V ((W ⊗ Z) ⊗ Y) X) ◁ (whiskerRightEquivCounit (whiskerLeftEquivCounit V (assocUnit W Z Y).symm) X).hom = (α_ _ _ _).hom ≫ (𝟙 V ⊗ₘ (assoc W Z Y ⊗ₘ 𝟙 X)) ◁ (assocInvNat (𝟙 V) (assocInv W Z Y) (𝟙 X)).inv ≫ (α_ _ _ _).inv ≫ (whiskerLeftEquivCounit V (whiskerRightEquivCounit (assocUnit W Z Y).symm X)).hom ▷ (assocInv V ((W ⊗ Z) ⊗ Y) X) ≫ (λ_ (assocInv V ((W ⊗ Z) ⊗ Y) X)).hom ≫ (ρ_ (assocInv V ((W ⊗ Z) ⊗ Y) X)).inv := by
    rw [← cancel_epi ((α_ (𝟙 V ⊗ₘ (assoc W Z Y ⊗ₘ 𝟙 X)) (𝟙 V ⊗ₘ (assocInv W Z Y ⊗ₘ 𝟙 X)) (assocInv V ((W ⊗ Z) ⊗ Y) X)).hom ≫ (𝟙 V ⊗ₘ (assoc W Z Y ⊗ₘ 𝟙 X)) ◁ (assocInvNat (𝟙 V) (assocInv W Z Y) (𝟙 X)).hom ≫ (α_ (𝟙 V ⊗ₘ (assoc W Z Y ⊗ₘ 𝟙 X)) (assocInv V (W ⊗ (Z ⊗ Y)) X) ((𝟙 V ⊗ₘ assocInv W Z Y) ⊗ₘ 𝟙 X)).inv)]
    simp only [Category.assoc] at k ⊢
    rw [reassoc_of% k]
    simp only [whiskerLeft_inv_hom, Category.comp_id, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, Iso.inv_hom_id_assoc]
  exact eq_vmate_of_whiskerRight _ _ _ hT _ _ h

/-- **Mirror of `assocNat_assocInv_mid_demate_weak`** (RB's variation form): `assocInvNat (𝟙 V) (assoc W Z Y) (𝟙 X) = varSrcLast η_{F°}
(α_ ≪≫ varTgtFirst ε_{E°} (assocInvNat (𝟙 V) (assocInv W Z Y) (𝟙 X)).symm)`. -/
theorem assocInvNat_assoc_mid_demate_weak_mirror (X Y Z W V : B) :
    assocInvNat (𝟙 V) (assoc W Z Y) (𝟙 X) = varSrcLast (whiskerRightEquivUnit (whiskerLeftEquivUnit V (assocCounit W Z Y).symm) X) (α_ _ _ _ ≪≫ varTgtFirst (whiskerLeftEquivCounit V (whiskerRightEquivCounit (assocUnit W Z Y).symm X)) (assocInvNat (𝟙 V) (assocInv W Z Y) (𝟙 X)).symm) := by
  rw [assocInvNat_assoc_mid_eq_vmate_mirror]
  ext
  simp [vmate, varSrcLast, varTgtFirst]

end Cattrace.MonoidalBicategory
