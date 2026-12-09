import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracket
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.BackDefs
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.BackMid.MidStrandSlot
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.BackMid.AssemblyAux

/-!
# The right tetrahedron T2 of (Σ), region B2: the mid-strand cell of the normal form on the cells

DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) of `lem_three_block_cyclic_shift_compat_weak`), part
`TetraRight/BackMid/CellsStrand` of `tetraRight_back_mid` (G3 hand PX for G2's hand t2, 2026-12-02; text protocol).

* `tetraRightBackMid_mid_strand` (hypothesis `h4` of the assembly `back_mid_chain`): the first four cells of `tetraRightBackMidNF` — two
  tensorators, `tetraRightMidStrand X X' Y' Z Z'` under `− ⊗ U_Y`, the inverse tensorator — are `chiSimp Z' Z X' X Y'` under `− ⊗ U_Y` with the
  tensorators of `rebracketPostA`, the counit `cancelInner Z' Bz X Y' Y` of `rebracketPostB`, and `pentagonCell Z' Z X' Bx` under `− ⊗ U_Y` with
  the tensorators of `swapsResidueLinkRightMid`; `pseudofunctor_mid_strand` at `tensorRight Y` and one interchange (`counit_split_exchange`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **The mid-strand cell under `− ⊗ U_Y`** (hypothesis `h4` of `back_mid_chain`). -/
theorem tetraRightBackMid_mid_strand (X X' Y Y' Z Z' : B) :
    (𝟙 _ ⊗≫ ((𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') X Y') ⊗ₘ 𝟙 Y) ◁ (tensorRightComp₃ (assocInv Z' ((Z ⊗ X') ⊗ X) Y') ((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 Y') (assoc (Z' ⊗ Z) (X' ⊗ X) Y') Y).hom ⊗≫
        (tensorRightComp (𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') X Y') (assocInv Z' ((Z ⊗ X') ⊗ X) Y' ≫ ((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 Y') ≫ assoc (Z' ⊗ Z) (X' ⊗ X) Y') Y).hom ⊗≫
        (tensorFun B).map₂ ((tetraRightMidStrand X X' Y' Z Z').hom ×ₘ 𝟙 (𝟙 Y)) ⊗≫
        (tensorRightComp₃ (𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y')) (assocInv Z' Z (X' ⊗ (X ⊗ Y'))) (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv X' X Y') Y).inv ⊗≫ 𝟙 _ :
      ((𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') X Y') ⊗ₘ 𝟙 Y) ≫ (assocInv Z' ((Z ⊗ X') ⊗ X) Y' ⊗ₘ 𝟙 Y) ≫ (((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 Y) ≫ (assoc (Z' ⊗ Z) (X' ⊗ X) Y' ⊗ₘ 𝟙 Y) ⟶
        (((𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ (assocInv Z' Z (X' ⊗ (X ⊗ Y')) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 (Z' ⊗ Z) ⊗ₘ assocInv X' X Y') ⊗ₘ 𝟙 Y)) =
      𝟙 _ ⊗≫
        ((𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') X Y') ⊗ₘ 𝟙 Y) ◁
          ((tensorRightComp₃ (assocInv Z' ((Z ⊗ X') ⊗ X) Y') ((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 Y') (assoc (Z' ⊗ Z) (X' ⊗ X) Y') Y).hom ≫ (tensorFun B).map₂ ((chiSimp Z' Z X' X Y').hom ×ₘ 𝟙 (𝟙 Y)) ≫
            (tensorRightComp (𝟙 Z' ⊗ₘ assoc (Z ⊗ X') X Y') (assocInv Z' (Z ⊗ X') (X ⊗ Y') ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 (X ⊗ Y')) ≫ assoc (Z' ⊗ Z) X' (X ⊗ Y') ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv X' X Y')) Y).inv ≫
            ((𝟙 Z' ⊗ₘ assoc (Z ⊗ X') X Y') ⊗ₘ 𝟙 Y) ◁ ((tensorRightComp (assocInv Z' (Z ⊗ X') (X ⊗ Y')) ((assocInv Z' Z X' ⊗ₘ 𝟙 (X ⊗ Y')) ≫ assoc (Z' ⊗ Z) X' (X ⊗ Y') ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv X' X Y')) Y).inv ≫
              (assocInv Z' (Z ⊗ X') (X ⊗ Y') ⊗ₘ 𝟙 Y) ◁ (tensorRightComp₃ (assocInv Z' Z X' ⊗ₘ 𝟙 (X ⊗ Y')) (assoc (Z' ⊗ Z) X' (X ⊗ Y')) (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv X' X Y') Y).inv)) ⊗≫
        (cancelInner Z' (Z ⊗ X') X Y' Y).hom ▷ ((assocInv Z' (Z ⊗ X') (X ⊗ Y') ⊗ₘ 𝟙 Y) ≫ ((assocInv Z' Z X' ⊗ₘ 𝟙 (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ (assoc (Z' ⊗ Z) X' (X ⊗ Y') ⊗ₘ 𝟙 Y) ≫ ((𝟙 (Z' ⊗ Z) ⊗ₘ assocInv X' X Y') ⊗ₘ 𝟙 Y)) ⊗≫
        ((assocInv Z' (Z ⊗ X') (X ⊗ Y') ⊗ₘ 𝟙 Y) ◁ (tensorRightComp (assocInv Z' Z X' ⊗ₘ 𝟙 (X ⊗ Y')) (assoc (Z' ⊗ Z) X' (X ⊗ Y')) Y).hom ≫ (tensorRightComp (assocInv Z' (Z ⊗ X') (X ⊗ Y')) ((assocInv Z' Z X' ⊗ₘ 𝟙 (X ⊗ Y')) ≫ assoc (Z' ⊗ Z) X' (X ⊗ Y')) Y).hom ≫
          (tensorFun B).map₂ ((pentagonCell Z' Z X' (X ⊗ Y')).hom ×ₘ 𝟙 (𝟙 Y)) ≫ (tensorRightComp (𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y')) (assocInv Z' Z (X' ⊗ (X ⊗ Y'))) Y).inv) ▷
          ((𝟙 (Z' ⊗ Z) ⊗ₘ assocInv X' X Y') ⊗ₘ 𝟙 Y) ⊗≫ 𝟙 _ := by
  have h := pseudofunctor_mid_strand (tensorRight Y) (chiSimp Z' Z X' X Y') (whiskerLeftEquivCounit Z' (assocCounit (Z ⊗ X') X Y'))
    (pentagonCell Z' Z X' (X ⊗ Y')) (tetraRightMidStrand X X' Y' Z Z')
    (by
      simp only [tetraRightMidStrand, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
      bicategory)
  dsimp only [tensorRight_obj, tensorRight_map, tensorRight_map₂] at h
  simp only [tensorRight_mapComp_eq, tensorRight_mapId, Iso.symm_hom, Iso.symm_inv] at h
  have hx := counit_split_exchange
    ((tensorRightComp₃ (assocInv Z' ((Z ⊗ X') ⊗ X) Y') ((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 Y') (assoc (Z' ⊗ Z) (X' ⊗ X) Y') Y).hom ≫ (tensorFun B).map₂ ((chiSimp Z' Z X' X Y').hom ×ₘ 𝟙 (𝟙 Y)) ≫
      (tensorRightComp (𝟙 Z' ⊗ₘ assoc (Z ⊗ X') X Y') (assocInv Z' (Z ⊗ X') (X ⊗ Y') ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 (X ⊗ Y')) ≫ assoc (Z' ⊗ Z) X' (X ⊗ Y') ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv X' X Y')) Y).inv)
    ((tensorRightComp (assocInv Z' (Z ⊗ X') (X ⊗ Y')) ((assocInv Z' Z X' ⊗ₘ 𝟙 (X ⊗ Y')) ≫ assoc (Z' ⊗ Z) X' (X ⊗ Y') ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv X' X Y')) Y).inv ≫ (assocInv Z' (Z ⊗ X') (X ⊗ Y') ⊗ₘ 𝟙 Y) ◁ (tensorRightComp₃ (assocInv Z' Z X' ⊗ₘ 𝟙 (X ⊗ Y')) (assoc (Z' ⊗ Z) X' (X ⊗ Y')) (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv X' X Y') Y).inv)
    (cancelInner Z' (Z ⊗ X') X Y' Y).hom
  refine Eq.trans ?_ ((congrArg (fun t => (𝟙 _ ⊗≫ ((𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') X Y') ⊗ₘ 𝟙 Y) ◁ (tensorRightComp₃ (assocInv Z' ((Z ⊗ X') ⊗ X) Y') ((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 Y') (assoc (Z' ⊗ Z) (X' ⊗ X) Y') Y).hom ⊗≫ t ⊗≫ 𝟙 _ :
      ((𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') X Y') ⊗ₘ 𝟙 Y) ≫ (assocInv Z' ((Z ⊗ X') ⊗ X) Y' ⊗ₘ 𝟙 Y) ≫ (((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 Y) ≫ (assoc (Z' ⊗ Z) (X' ⊗ X) Y' ⊗ₘ 𝟙 Y) ⟶
        (((𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ (assocInv Z' Z (X' ⊗ (X ⊗ Y')) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 (Z' ⊗ Z) ⊗ₘ assocInv X' X Y') ⊗ₘ 𝟙 Y))) h).trans ?_)
  · simp only [tensorRightComp₃, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
    bicategory
  · refine Eq.trans ?_ ((congrArg (fun t => (𝟙 _ ⊗≫ t ⊗≫
        ((assocInv Z' (Z ⊗ X') (X ⊗ Y') ⊗ₘ 𝟙 Y) ◁ (tensorRightComp (assocInv Z' Z X' ⊗ₘ 𝟙 (X ⊗ Y')) (assoc (Z' ⊗ Z) X' (X ⊗ Y')) Y).hom ≫ (tensorRightComp (assocInv Z' (Z ⊗ X') (X ⊗ Y')) ((assocInv Z' Z X' ⊗ₘ 𝟙 (X ⊗ Y')) ≫ assoc (Z' ⊗ Z) X' (X ⊗ Y')) Y).hom ≫
          (tensorFun B).map₂ ((pentagonCell Z' Z X' (X ⊗ Y')).hom ×ₘ 𝟙 (𝟙 Y)) ≫ (tensorRightComp (𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y')) (assocInv Z' Z (X' ⊗ (X ⊗ Y'))) Y).inv) ▷
          ((𝟙 (Z' ⊗ Z) ⊗ₘ assocInv X' X Y') ⊗ₘ 𝟙 Y) ⊗≫ 𝟙 _ :
        ((𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') X Y') ⊗ₘ 𝟙 Y) ≫ (assocInv Z' ((Z ⊗ X') ⊗ X) Y' ⊗ₘ 𝟙 Y) ≫ (((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 Y) ≫ (assoc (Z' ⊗ Z) (X' ⊗ X) Y' ⊗ₘ 𝟙 Y) ⟶
          (((𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ (assocInv Z' Z (X' ⊗ (X ⊗ Y')) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 (Z' ⊗ Z) ⊗ₘ assocInv X' X Y') ⊗ₘ 𝟙 Y))) hx.symm).trans ?_)
    · simp only [cancelInner, whiskerLeftEquivCounit, tensorRightComp₃, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
        whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
      bicategory
    · bicategory

end Cattrace.BraidedMonoidalBicategory
