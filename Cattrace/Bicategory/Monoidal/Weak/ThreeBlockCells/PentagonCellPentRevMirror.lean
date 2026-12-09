import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracket
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevCellsMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTrianglesInv

/-!
# The upper mirror of `PentagonCellPentRev`: `pentagonCellMirror` against `pentagonator` and `pentShiftRight`

Mirror (su's dictionary: `assoc ↔ assocInv` with the objects reversed, tensor factors swapped, `pentRev ↦ pentagonator`,
`pentagonCell ↦ pentagonCellMirror`, `pentShiftLeft ↦ pentShiftRight`, `whiskerLeftEquivCounit X ε ↔ whiskerRightEquivCounit ε.symm W`,
`assocUnit.hom ↦ assocCounit.inv`) of the landed `PentagonCellPentRev` (MF), for su's `SortBotLevelsCoevPeelAssocMirror` (G2/sort_upper): its
`rw [pentagonCell_shift_eq_pentShiftLeft_inv]` becomes `rw [pentagonCellMirror_shift_eq_pentShiftRight_inv]` at `(X, Y, Z, W) := (T, t, u, I)`.
* `pentagonator_hom_eq_pentagonCellMirror X Y Z W`: `π_{X,Y,Z,W}` as `pentagonCellMirror` whiskered into `(a ⊗ U_W) ◁ (− ▷ a_{X,Y,Z⊗W})`, opened by
  the counit `ε^a_{X,Y,Z⊗W}` inverted behind the source and closed by the counit of `a_{X,Y,Z} ⊗ U_W` against `a•_{X,Y,Z} ⊗ U_W`
  (`whiskerRightEquivCounit (assocUnit X Y Z).symm W`) in front of the target. Unlike its lower twin (coherence alone), `pentagonCellMirror`'s own
  cells (`whiskerRightEquivCounit (assocCounit X Y Z) W` inverted, `π`, `assocUnit X Y (Z⊗W)` inverted) meet the two outer cells in two zigzags:
  the triangle laws `assocCounit_inv_assocUnit_inv_right X Y (Z⊗W)` (AssocEquivTriangles) and `whiskerRightEquiv_assocCounit_inv_assocUnit_inv_right X Y Z W`
  (AssocEquivTrianglesInv), after two whisker exchanges.
* `pentagonCellMirror_shift_eq_pentShiftRight_inv X Y Z W` (statement frozen by DC/su, 06:38Z): `pentagonCellMirror⁻¹` with `(a ⊗ U_W) ⊙ (a• ⊗ U_W)`
  inserted in front and `a_{X,Y,Z⊗W} ⊙ a•_{X,Y,Z⊗W}` removed behind (both counits) equals `pentShiftRight⁻¹` with `(U_X ⊗ a•) ⊙ (U_X ⊗ a)` inserted
  behind (`whiskerLeftEquivCounit X (assocCounit Y Z W)` inverted). Both sides are `(pentagonator X Y Z W).inv`: the left by the first theorem, the
  right by `pentRev_hom_eq_pentShiftLeft_mirror` (EvalLinkPreCellsMirror); `cancel_mono (pentagonator X Y Z W).hom` and the pairs cancel.
BRICKS: `pentagonCellMirror_shift_eq_pentShiftRight_inv` — `pentagonCellMirror⁻¹` shifted = `pentShiftRight⁻¹` shifted — PentagonCellPentRevMirror (MF) —
su's SortBotLevelsCoevPeelAssocMirror (G2/lv B2 mirror); `pentagonator_hom_eq_pentagonCellMirror` — `π` through `pentagonCellMirror` — same module — companion.
Binder `MonoidalBicategoryWeak`; namespace `Cattrace.MonoidalBicategory`. No cast, no `sorry`.
G3 hand MF under the text protocol for G2, 2026-11-15.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **`π` through `pentagonCellMirror`** (the mirror of `pentRev_hom_eq_pentagonCell`): `(pentagonator X Y Z W).hom` is the counit
`ε^a_{X,Y,Z⊗W}` inverted behind the source, then `(a ⊗ U_W) ◁ ((pentagonCellMirror X Y Z W).hom ▷ a_{X,Y,Z⊗W})`, then the counit of
`a_{X,Y,Z} ⊗ U_W` against `a•_{X,Y,Z} ⊗ U_W` in front of the target; `⊗≫` is hom-category glue. -/
theorem pentagonator_hom_eq_pentagonCellMirror (X Y Z W : B) :
    (pentagonator X Y Z W).hom =
      𝟙 ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ◁ (assocCounit X Y (Z ⊗ W)).inv ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ ((pentagonCellMirror X Y Z W).hom ▷ assoc X Y (Z ⊗ W)) ⊗≫
        (whiskerRightEquivCounit (assocUnit X Y Z).symm W).hom ▷ (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ⊗≫
        𝟙 (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) := by
  -- the counit of `a ⊗ U_W` against `a• ⊗ U_W` is the whiskered unit of `a` inverted
  have hw : (whiskerRightEquivCounit (assocUnit X Y Z).symm W).hom = (whiskerRightEquivUnit (assocUnit X Y Z) W).inv := by
    simp only [whiskerRightEquivCounit, whiskerRightEquivUnit, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
  symm
  calc _ = 𝟙 _ ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ◁ (assocCounit X Y (Z ⊗ W)).inv ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷
          (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ assoc X Y (Z ⊗ W))) ⊗≫
        (((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) ◁
            ((pentagonator X Y Z W).hom ▷ (assocInv X Y (Z ⊗ W) ≫ assoc X Y (Z ⊗ W)) ⊗≫
              assoc (X ⊗ Y) Z W ◁ ((assocUnit X Y (Z ⊗ W)).inv ▷ assoc X Y (Z ⊗ W)) ⊗≫
              𝟙 (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W))) ≫
          (whiskerRightEquivCounit (assocUnit X Y Z).symm W).hom ▷ (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W))) ⊗≫
        𝟙 _ := by
        simp only [pentagonCellMirror, varTgtLast, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
          whiskerRightIso_hom, Iso.refl_hom]
        bicategory
    _ = 𝟙 _ ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ◁ (assocCounit X Y (Z ⊗ W)).inv ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷
          (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ assoc X Y (Z ⊗ W))) ⊗≫
        ((whiskerRightEquivCounit (assocUnit X Y Z).symm W).hom ▷
            (((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫ (assocInv X Y (Z ⊗ W) ≫ assoc X Y (Z ⊗ W))) ≫
          𝟙 _ ◁
            ((pentagonator X Y Z W).hom ▷ (assocInv X Y (Z ⊗ W) ≫ assoc X Y (Z ⊗ W)) ⊗≫
              assoc (X ⊗ Y) Z W ◁ ((assocUnit X Y (Z ⊗ W)).inv ▷ assoc X Y (Z ⊗ W)) ⊗≫
              𝟙 (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)))) ⊗≫
        𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ◁ (assocCounit X Y (Z ⊗ W)).inv ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivCounit (assocCounit X Y Z) W).inv ≫
            (α_ (assoc X Y Z ⊗ₘ 𝟙 W) (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc X Y Z ⊗ₘ 𝟙 W)).inv ≫
            (whiskerRightEquivUnit (assocUnit X Y Z) W).inv ▷ (assoc X Y Z ⊗ₘ 𝟙 W)) ▷
          (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ assoc X Y (Z ⊗ W)) ⊗≫
        (pentagonator X Y Z W).hom ▷ (assocInv X Y (Z ⊗ W) ≫ assoc X Y (Z ⊗ W)) ⊗≫
        assoc (X ⊗ Y) Z W ◁ ((assocUnit X Y (Z ⊗ W)).inv ▷ assoc X Y (Z ⊗ W)) ⊗≫
        𝟙 _ := by
        rw [hw]
        bicategory
    _ = 𝟙 _ ⊗≫
        (((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ◁ (assocCounit X Y (Z ⊗ W)).inv ≫
          (pentagonator X Y Z W).hom ▷ (assocInv X Y (Z ⊗ W) ≫ assoc X Y (Z ⊗ W))) ⊗≫
        assoc (X ⊗ Y) Z W ◁ ((assocUnit X Y (Z ⊗ W)).inv ▷ assoc X Y (Z ⊗ W)) ⊗≫
        𝟙 _ := by
        rw [whiskerRightEquiv_assocCounit_inv_assocUnit_inv_right]
        bicategory
    _ = 𝟙 _ ⊗≫
        ((pentagonator X Y Z W).hom ▷ 𝟙 _ ≫
          (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ◁ (assocCounit X Y (Z ⊗ W)).inv) ⊗≫
        assoc (X ⊗ Y) Z W ◁ ((assocUnit X Y (Z ⊗ W)).inv ▷ assoc X Y (Z ⊗ W)) ⊗≫
        𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (pentagonator X Y Z W).hom ⊗≫
        assoc (X ⊗ Y) Z W ◁
          (assoc X Y (Z ⊗ W) ◁ (assocCounit X Y (Z ⊗ W)).inv ≫
            (α_ (assoc X Y (Z ⊗ W)) (assocInv X Y (Z ⊗ W)) (assoc X Y (Z ⊗ W))).inv ≫
            (assocUnit X Y (Z ⊗ W)).inv ▷ assoc X Y (Z ⊗ W)) ⊗≫
        𝟙 _ := by
        bicategory
    _ = (pentagonator X Y Z W).hom := by
        rw [assocCounit_inv_assocUnit_inv_right]
        bicategory

/-- **The bridge su's mirror wants** (statement frozen by DC, 06:38Z, from su's stub l. 178–190 at `(T, t, u, I)`): `pentagonCellMirror`
inverted, with `(a_{X,Y,Z} ⊗ U_W) ⊙ (a•_{X,Y,Z} ⊗ U_W)` inserted in front (the counit of `a ⊗ U_W` against `a• ⊗ U_W` inverted) and
`a_{X,Y,Z⊗W} ⊙ a•_{X,Y,Z⊗W}` removed behind (the counit `ε^a_{X,Y,Z⊗W}`), equals `pentShiftRight` inverted with `(U_X ⊗ a•_{Y,Z,W}) ⊙ (U_X ⊗ a_{Y,Z,W})`
inserted behind (the whiskered counit of `a_{Y,Z,W}` inverted). Both sides: `a_{X⊗Y,Z,W} ⊙ a_{X,Y,Z⊗W} ⟶ (a_{X,Y,Z} ⊗ U_W) ⊙ a_{X,Y⊗Z,W} ⊙ (U_X ⊗ a_{Y,Z,W})`. -/
theorem pentagonCellMirror_shift_eq_pentShiftRight_inv (X Y Z W : B) :
    (𝟙 _ ⊗≫ (whiskerRightEquivCounit (assocUnit X Y Z).symm W).inv ▷ (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ ((pentagonCellMirror X Y Z W).inv ▷ assoc X Y (Z ⊗ W)) ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ (assoc X (Y ⊗ Z) W ◁ ((𝟙 X ⊗ₘ assoc Y Z W) ◁ (assocCounit X Y (Z ⊗ W)).hom)) ⊗≫ 𝟙 _ :
      assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W) ⟶
        (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) =
      𝟙 _ ⊗≫ (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ◁ (whiskerLeftEquivCounit X (assocCounit Y Z W)).inv ⊗≫
        (pentShiftRight X Y Z W).inv ▷ (𝟙 X ⊗ₘ assoc Y Z W) ⊗≫ 𝟙 _ := by
  -- the whiskered counit of `a_{Y,Z,W}` in the letters of `pentRev_hom_eq_pentShiftLeft_mirror`
  have hw' : (whiskerLeftEquivCounit X (assocCounit Y Z W)).hom =
      (tensorLeftComp X (assocInv Y Z W) (assoc Y Z W)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (assocCounit Y Z W).hom) ≫
        ((tensorFun B).mapId (X, Y ⊗ (Z ⊗ W))).hom := by
    simp only [whiskerLeftEquivCounit, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  -- both sides are `(pentagonator X Y Z W).inv`: compose with `(pentagonator X Y Z W).hom` and cancel
  rw [← cancel_mono (pentagonator X Y Z W).hom]
  refine Eq.trans (b := 𝟙 (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W))) ?_ (Eq.symm ?_)
  · -- the left side against `pentagonator_hom_eq_pentagonCellMirror`: the three pairs cancel from the inside out
    calc _ = 𝟙 _ ⊗≫ (whiskerRightEquivCounit (assocUnit X Y Z).symm W).inv ▷ (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ⊗≫
          (assoc X Y Z ⊗ₘ 𝟙 W) ◁ ((pentagonCellMirror X Y Z W).inv ▷ assoc X Y (Z ⊗ W)) ⊗≫
          (((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ◁ (assocCounit X Y (Z ⊗ W)).hom ≫
            ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ◁ (assocCounit X Y (Z ⊗ W)).inv) ⊗≫
          (assoc X Y Z ⊗ₘ 𝟙 W) ◁ ((pentagonCellMirror X Y Z W).hom ▷ assoc X Y (Z ⊗ W)) ⊗≫
          (whiskerRightEquivCounit (assocUnit X Y Z).symm W).hom ▷ (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ⊗≫
          𝟙 (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) := by
          rw [pentagonator_hom_eq_pentagonCellMirror]
          bicategory
      _ = 𝟙 _ ⊗≫ (whiskerRightEquivCounit (assocUnit X Y Z).symm W).inv ▷ (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ⊗≫
          (assoc X Y Z ⊗ₘ 𝟙 W) ◁ (((pentagonCellMirror X Y Z W).inv ≫ (pentagonCellMirror X Y Z W).hom) ▷ assoc X Y (Z ⊗ W)) ⊗≫
          (whiskerRightEquivCounit (assocUnit X Y Z).symm W).hom ▷ (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ⊗≫
          𝟙 (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) := by
          rw [← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id]
          bicategory
      _ = 𝟙 _ ⊗≫ ((whiskerRightEquivCounit (assocUnit X Y Z).symm W).inv ▷ (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ≫
            (whiskerRightEquivCounit (assocUnit X Y Z).symm W).hom ▷ (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W))) ⊗≫
          𝟙 (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) := by
          rw [Iso.inv_hom_id, id_whiskerRight]
          bicategory
      _ = 𝟙 _ := by
          rw [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]
          bicategory
  · -- the right side against `pentRev_hom_eq_pentShiftLeft_mirror`: the two pairs cancel
    calc _ = 𝟙 _ ⊗≫ (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ◁ (whiskerLeftEquivCounit X (assocCounit Y Z W)).inv ⊗≫
          ((pentShiftRight X Y Z W).inv ▷ (𝟙 X ⊗ₘ assoc Y Z W) ≫ (pentShiftRight X Y Z W).hom ▷ (𝟙 X ⊗ₘ assoc Y Z W)) ⊗≫
          (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ◁ (whiskerLeftEquivCounit X (assocCounit Y Z W)).hom ⊗≫
          𝟙 (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) := by
          rw [pentRev_hom_eq_pentShiftLeft_mirror W Z Y X, ← hw']
          bicategory
      _ = 𝟙 _ ⊗≫ ((assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ◁ (whiskerLeftEquivCounit X (assocCounit Y Z W)).inv ≫
            (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ◁ (whiskerLeftEquivCounit X (assocCounit Y Z W)).hom) ⊗≫
          𝟙 (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) := by
          rw [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]
          bicategory
      _ = 𝟙 _ := by
          rw [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]
          bicategory

end Cattrace.MonoidalBicategory
