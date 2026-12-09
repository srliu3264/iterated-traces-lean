import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracket
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentVarPentagonInvPair
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Syllepsis

/-!
# The forms of the pentagonator in `pentagonCell` letters

Generic kit (G3 hand PX, 2026-12-02; cut out of the parts of `tetraRight_front_tail`, DAG node `lem_three_block_swaps_residue_tetra_right`, for the
face bricks of the right tetrahedron and of T3, which cite it). A monoidal bicategory in Stay's fully weak sense carries the pentagonator
`π_{X,Y,Z,W}` in several landed forms. With the one letter

  `P := pentagonCell X Y Z W : a•_{X,YZ,W} ⊙ (a•_{X,Y,Z} ⊗ W) ⊙ a_{XY,Z,W} ≅ (X ⊗ a_{Y,Z,W}) ⊙ a•_{X,Y,ZW}`   (`Weak/Basic`)

the other forms are:

* `pentagonCell_symm_eq_pentagonInvPair_unit`: `P⁻¹` is `pentagonInvPair X Y Z W ▷ a•_{X,Y,ZW}` followed by the inverse unit of `a_{X,Y,ZW}` — the same
  four cells in the same order (coherence, through the landed `pentagonInvPair_inv_eq`); this is the body of `closeRebracket`;
* `pentagonInvPair_eq_counit_pentagonCell`: `pentagonInvPair X Y Z W` is the inverse counit of `a_{X,Y,ZW}` behind `X ⊗ a_{Y,Z,W}`, then `P⁻¹` (one
  interchange, the inverted right zigzag of `a`);
* `pentVar₁_eq_unit_pentagonCell`: `pentVar₁ X Y Z W` is the unit of `a_{X,YZ,W}` in front, then `a_{X,YZ,W} ◁ P` (`P = a• ◁ pentVar₁ ; ε` by coherence,
  one interchange, the left zigzag of `a`);
* `pentShiftRight_counit_eq_pentagonator`: `pentShiftRight X Y Z W` closed by the counit of `X ⊗ a_{Y,Z,W}` is `π_{X,Y,Z,W}` (three interchanges, the left
  zigzags of `a_{XY,Z,W}` and of `X ⊗ a_{Y,Z,W}`);
* `pentShiftRight_units_eq_pentVar₁_symm`: `pentShiftRight` between `(ε_{X,Y,Z} ⊗ W)⁻¹`, `X ⊗ ε_{Y,Z,W}` and `η⁻¹_{X,Y,ZW}` (the cells (4c)–(4f) of
  `openingsResidueBotTailSlot`) is `(pentVar₁ X Y Z W)⁻¹`.

Statements are the agent's (Stay's variations of the pentagonator, `ccb.tex` l. 666–688, 1663–1664, read against each other). No K5 face, no
braiding; binder `[MonoidalBicategoryWeak B]`. The forms that need a braided binder only because of the cell they convert
(`cyclicShiftPentR0`, `closeRebracket`) are in `SwapsResidue/TetraRight/PentR0Form`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `P⁻¹` in `pentagonInvPair` letters: `pentagonInvPair X Y Z W ▷ a•_{X,Y,ZW}`, then the inverse unit of `a_{X,Y,ZW}` behind the three associators — on
inverses, the unit, `π⁻¹`, the counit of `a_{X,Y,Z} ⊗ W` and the counit of `a_{X,YZ,W}` on both sides, in this order. -/
theorem pentagonCell_symm_eq_pentagonInvPair_unit (X Y Z W : B) :
    (pentagonCell X Y Z W).symm =
      Iso.refl _ ≪⊗≫ whiskerRightIso (pentagonInvPair X Y Z W) (assocInv X Y (Z ⊗ W)) ≪⊗≫
        whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) (assocUnit X Y (Z ⊗ W)).symm ≪⊗≫
        Iso.refl _ := by
  apply Iso.ext_inv
  simp only [bicategoricalIsoComp, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
  rw [pentagonInvPair_inv_eq]
  simp only [pentagonCell, whiskerRightEquivCounit, varSrcLast, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Category.assoc]
  bicategory

/-- **K3.** `pentagonInvPair` in `P` letters: the inverse counit of `a` at `(X, Y, ZW)` behind `X ⊗ a_{Y,Z,W}`, then `P⁻¹`. -/
theorem pentagonInvPair_eq_counit_pentagonCell (X Y Z W : B) :
    pentagonInvPair X Y Z W =
      (ρ_ _).symm ≪≫ whiskerLeftIso (𝟙 X ⊗ₘ assoc Y Z W) (assocCounit X Y (Z ⊗ W)).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (pentagonCell X Y Z W).symm (assoc X Y (Z ⊗ W)) ≪⊗≫ Iso.refl _ := by
  rw [pentagonCell_symm_eq_pentagonInvPair_unit]
  ext
  have tri := assocCounit_inv_assocUnit_inv_right X Y (Z ⊗ W)
  have ex := whisker_exchange (pentagonInvPair X Y Z W).hom (assocCounit X Y (Z ⊗ W)).inv
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  symm
  calc _ = 𝟙 _ ⊗≫ ((𝟙 X ⊗ₘ assoc Y Z W) ◁ (assocCounit X Y (Z ⊗ W)).inv ≫
            (pentagonInvPair X Y Z W).hom ▷ (assocInv X Y (Z ⊗ W) ≫ assoc X Y (Z ⊗ W))) ⊗≫
          (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ◁
            ((assocUnit X Y (Z ⊗ W)).inv ▷ assoc X Y (Z ⊗ W)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((pentagonInvPair X Y Z W).hom ▷ 𝟙 _ ≫
            (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ◁
              (assocCounit X Y (Z ⊗ W)).inv) ⊗≫
          (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ◁
            ((assocUnit X Y (Z ⊗ W)).inv ▷ assoc X Y (Z ⊗ W)) ⊗≫ 𝟙 _ := by
        rw [ex]
    _ = (pentagonInvPair X Y Z W).hom ⊗≫
          (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ◁
            (assoc X Y (Z ⊗ W) ◁ (assocCounit X Y (Z ⊗ W)).inv ≫
              (α_ (assoc X Y (Z ⊗ W)) (assocInv X Y (Z ⊗ W)) (assoc X Y (Z ⊗ W))).inv ≫
              (assocUnit X Y (Z ⊗ W)).inv ▷ assoc X Y (Z ⊗ W)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = (pentagonInvPair X Y Z W).hom ⊗≫
          (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ◁
            ((ρ_ (assoc X Y (Z ⊗ W))).hom ≫ (λ_ (assoc X Y (Z ⊗ W))).inv) ⊗≫ 𝟙 _ := by
        rw [tri]
    _ = _ := by
        bicategory

/-- **K4.** `pentVar₁` in `P` letters: the unit of `a` at `(X, YZ, W)` in front, then `a_{X,YZ,W} ◁ P`. -/
theorem pentVar₁_eq_unit_pentagonCell (X Y Z W : B) :
    pentVar₁ X Y Z W =
      (λ_ _).symm ≪≫ whiskerRightIso (assocUnit X (Y ⊗ Z) W) ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ≪⊗≫
        whiskerLeftIso (assoc X (Y ⊗ Z) W) (pentagonCell X Y Z W) ≪⊗≫ Iso.refl _ := by
  have hP : (pentagonCell X Y Z W).hom =
      𝟙 _ ⊗≫ assocInv X (Y ⊗ Z) W ◁ (pentVar₁ X Y Z W).hom ⊗≫
        (assocCounit X (Y ⊗ Z) W).hom ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) ⊗≫ 𝟙 _ := by
    simp only [pentagonCell, pentVar₁, varSrcLast, varTgtFirst, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  have tri := assocUnit_assocCounit_left X (Y ⊗ Z) W
  have ex := whisker_exchange (assocUnit X (Y ⊗ Z) W).hom (pentVar₁ X Y Z W).hom
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [hP]
  symm
  calc _ = 𝟙 _ ⊗≫ ((assocUnit X (Y ⊗ Z) W).hom ▷ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ≫
            (assoc X (Y ⊗ Z) W ≫ assocInv X (Y ⊗ Z) W) ◁ (pentVar₁ X Y Z W).hom) ⊗≫
          assoc X (Y ⊗ Z) W ◁ ((assocCounit X (Y ⊗ Z) W).hom ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ (pentVar₁ X Y Z W).hom ≫
            (assocUnit X (Y ⊗ Z) W).hom ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W))) ⊗≫
          assoc X (Y ⊗ Z) W ◁ ((assocCounit X (Y ⊗ Z) W).hom ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W))) ⊗≫ 𝟙 _ := by
        rw [← ex]
    _ = (pentVar₁ X Y Z W).hom ⊗≫
          ((assocUnit X (Y ⊗ Z) W).hom ▷ assoc X (Y ⊗ Z) W ≫ (α_ (assoc X (Y ⊗ Z) W) (assocInv X (Y ⊗ Z) W) (assoc X (Y ⊗ Z) W)).hom ≫
            assoc X (Y ⊗ Z) W ◁ (assocCounit X (Y ⊗ Z) W).hom) ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = (pentVar₁ X Y Z W).hom ⊗≫
          ((λ_ (assoc X (Y ⊗ Z) W)).hom ≫ (ρ_ (assoc X (Y ⊗ Z) W)).inv) ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) ⊗≫ 𝟙 _ := by
        rw [tri]
    _ = _ := by
        bicategory

/-- **K5a.** `pentShiftRight` closed by the counit of `X ⊗ a_{Y,Z,W}` is the pentagonator: the unit of `a_{XY,Z,W}` and the unit of `X ⊗ a_{Y,Z,W}` that
`pentShiftRight` inserts meet the counit `ε_{XY,Z,W}` of `pentVar₂⁻¹` and the closing counit in two zigzags. -/
theorem pentShiftRight_counit_eq_pentagonator (X Y Z W : B) :
    ((pentShiftRight X Y Z W).hom ▷ (𝟙 X ⊗ₘ assoc Y Z W) ⊗≫
        (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ◁ (whiskerLeftEquivCounit X (assocCounit Y Z W)).hom ⊗≫ 𝟙 _ :
      ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ≫ (𝟙 X ⊗ₘ assoc Y Z W) ⟶ assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) =
      𝟙 _ ⊗≫ (pentagonator X Y Z W).hom ⊗≫ 𝟙 _ := by
  have hS : (pentShiftRight X Y Z W).hom =
      𝟙 _ ⊗≫ (assocUnit (X ⊗ Y) Z W).hom ▷ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ⊗≫
        (assoc (X ⊗ Y) Z W ≫ assocInv (X ⊗ Y) Z W) ◁
          (((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁ (whiskerLeftEquivUnit X (assocUnit Y Z W)).hom) ⊗≫
        (assoc (X ⊗ Y) Z W ≫ assocInv (X ⊗ Y) Z W) ◁ ((pentagonator X Y Z W).hom ▷ (𝟙 X ⊗ₘ assocInv Y Z W)) ⊗≫
        assoc (X ⊗ Y) Z W ◁ ((assocCounit (X ⊗ Y) Z W).hom ▷ (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W))) ⊗≫ 𝟙 _ := by
    simp only [pentShiftRight, pentVar₂, varTgtLast, varSrcFirst, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
      Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
    bicategory
  have tri₃ := whiskerLeftEquiv_left_triangle X (assocUnit Y Z W) (assocCounit Y Z W) (assocUnit_assocCounit_left Y Z W)
  have tri₄ := assocUnit_assocCounit_left (X ⊗ Y) Z W
  have ex₁ := whisker_exchange ((assocCounit (X ⊗ Y) Z W).hom ▷ assoc X Y (Z ⊗ W)) (whiskerLeftEquivCounit X (assocCounit Y Z W)).hom
  have ex₂ := whisker_exchange (pentagonator X Y Z W).hom (whiskerLeftEquivCounit X (assocCounit Y Z W)).hom
  have ex₃ := whisker_exchange (assocUnit (X ⊗ Y) Z W).hom (pentagonator X Y Z W).hom
  rw [hS]
  calc _ = 𝟙 _ ⊗≫ (assocUnit (X ⊗ Y) Z W).hom ▷ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ⊗≫
          (assoc (X ⊗ Y) Z W ≫ assocInv (X ⊗ Y) Z W) ◁
            (((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁ ((whiskerLeftEquivUnit X (assocUnit Y Z W)).hom ▷ (𝟙 X ⊗ₘ assoc Y Z W))) ⊗≫
          (assoc (X ⊗ Y) Z W ≫ assocInv (X ⊗ Y) Z W) ◁
            ((pentagonator X Y Z W).hom ▷ ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ⊗≫
          assoc (X ⊗ Y) Z W ◁
            (((assocCounit (X ⊗ Y) Z W).hom ▷ assoc X Y (Z ⊗ W)) ▷ ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫
              (𝟙 _ ≫ assoc X Y (Z ⊗ W)) ◁ (whiskerLeftEquivCounit X (assocCounit Y Z W)).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocUnit (X ⊗ Y) Z W).hom ▷ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ⊗≫
          (assoc (X ⊗ Y) Z W ≫ assocInv (X ⊗ Y) Z W) ◁
            (((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁ ((whiskerLeftEquivUnit X (assocUnit Y Z W)).hom ▷ (𝟙 X ⊗ₘ assoc Y Z W))) ⊗≫
          (assoc (X ⊗ Y) Z W ≫ assocInv (X ⊗ Y) Z W) ◁
            ((pentagonator X Y Z W).hom ▷ ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ⊗≫
          assoc (X ⊗ Y) Z W ◁
            (((assocInv (X ⊗ Y) Z W ≫ assoc (X ⊗ Y) Z W) ≫ assoc X Y (Z ⊗ W)) ◁ (whiskerLeftEquivCounit X (assocCounit Y Z W)).hom ≫
              ((assocCounit (X ⊗ Y) Z W).hom ▷ assoc X Y (Z ⊗ W)) ▷ 𝟙 _) ⊗≫ 𝟙 _ := by
        rw [← ex₁]
    _ = 𝟙 _ ⊗≫ (assocUnit (X ⊗ Y) Z W).hom ▷ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ⊗≫
          (assoc (X ⊗ Y) Z W ≫ assocInv (X ⊗ Y) Z W) ◁
            (((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁ ((whiskerLeftEquivUnit X (assocUnit Y Z W)).hom ▷ (𝟙 X ⊗ₘ assoc Y Z W))) ⊗≫
          (assoc (X ⊗ Y) Z W ≫ assocInv (X ⊗ Y) Z W) ◁
            ((pentagonator X Y Z W).hom ▷ ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫
              (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ◁ (whiskerLeftEquivCounit X (assocCounit Y Z W)).hom) ⊗≫
          assoc (X ⊗ Y) Z W ◁ ((assocCounit (X ⊗ Y) Z W).hom ▷ assoc X Y (Z ⊗ W)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocUnit (X ⊗ Y) Z W).hom ▷ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ⊗≫
          (assoc (X ⊗ Y) Z W ≫ assocInv (X ⊗ Y) Z W) ◁
            (((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁ ((whiskerLeftEquivUnit X (assocUnit Y Z W)).hom ▷ (𝟙 X ⊗ₘ assoc Y Z W))) ⊗≫
          (assoc (X ⊗ Y) Z W ≫ assocInv (X ⊗ Y) Z W) ◁
            (((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ◁ (whiskerLeftEquivCounit X (assocCounit Y Z W)).hom ≫
              (pentagonator X Y Z W).hom ▷ 𝟙 _) ⊗≫
          assoc (X ⊗ Y) Z W ◁ ((assocCounit (X ⊗ Y) Z W).hom ▷ assoc X Y (Z ⊗ W)) ⊗≫ 𝟙 _ := by
        rw [← ex₂]
    _ = 𝟙 _ ⊗≫ (assocUnit (X ⊗ Y) Z W).hom ▷ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ⊗≫
          (assoc (X ⊗ Y) Z W ≫ assocInv (X ⊗ Y) Z W) ◁
            (((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁
              ((whiskerLeftEquivUnit X (assocUnit Y Z W)).hom ▷ (𝟙 X ⊗ₘ assoc Y Z W) ≫ (α_ _ _ _).hom ≫
                (𝟙 X ⊗ₘ assoc Y Z W) ◁ (whiskerLeftEquivCounit X (assocCounit Y Z W)).hom)) ⊗≫
          (assoc (X ⊗ Y) Z W ≫ assocInv (X ⊗ Y) Z W) ◁ (pentagonator X Y Z W).hom ⊗≫
          assoc (X ⊗ Y) Z W ◁ ((assocCounit (X ⊗ Y) Z W).hom ▷ assoc X Y (Z ⊗ W)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((assocUnit (X ⊗ Y) Z W).hom ▷ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫
            (assoc (X ⊗ Y) Z W ≫ assocInv (X ⊗ Y) Z W) ◁ (pentagonator X Y Z W).hom) ⊗≫
          assoc (X ⊗ Y) Z W ◁ ((assocCounit (X ⊗ Y) Z W).hom ▷ assoc X Y (Z ⊗ W)) ⊗≫ 𝟙 _ := by
        rw [tri₃]; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ (pentagonator X Y Z W).hom ≫
            (assocUnit (X ⊗ Y) Z W).hom ▷ (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W))) ⊗≫
          assoc (X ⊗ Y) Z W ◁ ((assocCounit (X ⊗ Y) Z W).hom ▷ assoc X Y (Z ⊗ W)) ⊗≫ 𝟙 _ := by
        rw [← ex₃]
    _ = 𝟙 _ ⊗≫ (pentagonator X Y Z W).hom ⊗≫
          ((assocUnit (X ⊗ Y) Z W).hom ▷ assoc (X ⊗ Y) Z W ≫ (α_ _ _ _).hom ≫
            assoc (X ⊗ Y) Z W ◁ (assocCounit (X ⊗ Y) Z W).hom) ▷ assoc X Y (Z ⊗ W) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [tri₄]; bicategory

/-- **K5.** The cells (4c)–(4f) of the bottom tail slot are `pentVar₁⁻¹`: `pentShiftRight` between the inverse counit of `a_{X,Y,Z} ⊗ W`, the counit
of `X ⊗ a_{Y,Z,W}` and the inverse unit of `a_{X,Y,ZW}`. -/
theorem pentShiftRight_units_eq_pentVar₁_symm (X Y Z W : B) :
    (Iso.refl _ ≪⊗≫
        whiskerRightIso (whiskerRightEquivCounit (assocCounit X Y Z) W).symm
          (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) ≪⊗≫
        whiskerLeftIso (assocInv X Y Z ⊗ₘ 𝟙 W)
          (whiskerRightIso (pentShiftRight X Y Z W) ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W))) ≪⊗≫
        whiskerLeftIso ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W))
          (whiskerRightIso (whiskerLeftEquivCounit X (assocCounit Y Z W)) (assocInv X Y (Z ⊗ W))) ≪⊗≫
        whiskerLeftIso ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) (assocUnit X Y (Z ⊗ W)).symm ≪⊗≫ Iso.refl _ :
      assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≅ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) =
      (pentVar₁ X Y Z W).symm := by
  have hK := pentShiftRight_counit_eq_pentagonator X Y Z W
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫
          (whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) ⊗≫
          (assocInv X Y Z ⊗ₘ 𝟙 W) ◁
            (((pentShiftRight X Y Z W).hom ▷ (𝟙 X ⊗ₘ assoc Y Z W) ⊗≫
                (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ◁ (whiskerLeftEquivCounit X (assocCounit Y Z W)).hom ⊗≫ 𝟙 _ :
              ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ≫ (𝟙 X ⊗ₘ assoc Y Z W) ⟶ assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ▷
              assocInv X Y (Z ⊗ W)) ⊗≫
          ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ◁ (assocUnit X Y (Z ⊗ W)).inv ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          (whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) ⊗≫
          (assocInv X Y Z ⊗ₘ 𝟙 W) ◁
            ((𝟙 _ ⊗≫ (pentagonator X Y Z W).hom ⊗≫ 𝟙 _ :
              ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ≫ (𝟙 X ⊗ₘ assoc Y Z W) ⟶ assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ▷
              assocInv X Y (Z ⊗ W)) ⊗≫
          ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ◁ (assocUnit X Y (Z ⊗ W)).inv ⊗≫ 𝟙 _ := by
        rw [hK]
    _ = _ := by
        simp only [pentVar₁, varSrcLast, varTgtFirst, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
        bicategory

end Cattrace.MonoidalBicategory
