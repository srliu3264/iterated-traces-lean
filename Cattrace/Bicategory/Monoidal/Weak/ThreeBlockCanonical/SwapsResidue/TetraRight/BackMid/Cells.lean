import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracket
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.LinksRight
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.BackDefs
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.BackMid.AssemblyChain
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.BackMid.CellsPairs
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.BackMid.CellsStrand
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.BackMid.CellsUnits

/-!
# The right tetrahedron T2 of (Σ), region B2: the identity on the cells

DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) of `lem_three_block_cyclic_shift_compat_weak`), part
`TetraRight/BackMid/Cells` of `tetraRight_back_mid` (G3 hand PX for G2's hand t2, 2026-12-02; text protocol).

* `tetraRightBackMid_cells`: the nine cells of `tetraRightBackMidCells` (as 2-cells, with their whiskers) compose to the seven cells of
  `tetraRightBackMidNF`. The assembly `back_mid_chain` at the cells of the stub, with its hypotheses `tetraRightBackMid_frame`,
  `tetraRightBackMid_pair_rev`, `tetraRightBackMid_pair_var` (the three pentagon pairs), `tetraRightBackMid_mid_strand` and
  `tetraRightBackMid_two_units`; `rebracketPostA`, `rebracketPostB`, `swapsResidueLinkRightMid` are unfolded.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **The cells between the two braidings are their normal form** (the identity of `tetraRight_back_mid` on the cells). -/
theorem tetraRightBackMid_cells (X X' Y Y' Z Z' : B) :
    (𝟙 _ ⊗≫ (((𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') X Y') ⊗ₘ 𝟙 Y) ≫ (assocInv Z' ((Z ⊗ X') ⊗ X) Y' ⊗ₘ 𝟙 Y) ≫ (((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 Y)) ◁ (pentShiftRight (Z' ⊗ Z) (X' ⊗ X) Y' Y).hom ⊗≫
        (((𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') X Y') ⊗ₘ 𝟙 Y) ≫ (assocInv Z' ((Z ⊗ X') ⊗ X) Y' ⊗ₘ 𝟙 Y)) ◁ ((assocNat (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) (𝟙 Y') (𝟙 Y)).hom ▷ (assoc (Z' ⊗ Z) (X' ⊗ X) (Y' ⊗ Y) ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv (X' ⊗ X) Y' Y))) ⊗≫
        (((𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') X Y') ⊗ₘ 𝟙 Y) ≫ (assocInv Z' ((Z ⊗ X') ⊗ X) Y' ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ ((Z ⊗ X') ⊗ X)) Y' Y) ◁ ((tensorIdRight (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) Y' Y).hom ▷ (assoc (Z' ⊗ Z) (X' ⊗ X) (Y' ⊗ Y) ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv (X' ⊗ X) Y' Y))) ⊗≫
        (assocUnit Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) Y).hom ▷ (((𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') X Y') ⊗ₘ 𝟙 Y) ≫ (assocInv Z' ((Z ⊗ X') ⊗ X) Y' ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ ((Z ⊗ X') ⊗ X)) Y' Y ≫ ((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 (Y' ⊗ Y)) ≫ assoc (Z' ⊗ Z) (X' ⊗ X) (Y' ⊗ Y) ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv (X' ⊗ X) Y' Y)) ⊗≫
        assoc Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) Y ◁ ((assocInvNat (𝟙 Z') (assocInv (Z ⊗ X') X Y') (𝟙 Y)).inv ▷
          ((assocInv Z' ((Z ⊗ X') ⊗ X) Y' ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ ((Z ⊗ X') ⊗ X)) Y' Y ≫ ((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 (Y' ⊗ Y)) ≫ assoc (Z' ⊗ Z) (X' ⊗ X) (Y' ⊗ Y) ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv (X' ⊗ X) Y' Y))) ⊗≫
        assoc Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) Y ◁ ((whiskerLeftEquivUnit Z' (assocUnit (Z ⊗ X') (X ⊗ Y') Y)).hom ▷
          ((𝟙 Z' ⊗ₘ (assocInv (Z ⊗ X') X Y' ⊗ₘ 𝟙 Y)) ≫ assocInv Z' (((Z ⊗ X') ⊗ X) ⊗ Y') Y ≫ (assocInv Z' ((Z ⊗ X') ⊗ X) Y' ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ ((Z ⊗ X') ⊗ X)) Y' Y ≫ ((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 (Y' ⊗ Y)) ≫ assoc (Z' ⊗ Z) (X' ⊗ X) (Y' ⊗ Y) ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv (X' ⊗ X) Y' Y))) ⊗≫
        (assoc Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) Y ≫ (𝟙 Z' ⊗ₘ assoc (Z ⊗ X') (X ⊗ Y') Y)) ◁
          ((tensorLeftComp Z' (assocInv (Z ⊗ X') (X ⊗ Y') Y) (assocInv (Z ⊗ X') X Y' ⊗ₘ 𝟙 Y)).hom ▷
            (assocInv Z' (((Z ⊗ X') ⊗ X) ⊗ Y') Y ≫ (assocInv Z' ((Z ⊗ X') ⊗ X) Y' ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ ((Z ⊗ X') ⊗ X)) Y' Y ≫ ((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 (Y' ⊗ Y)) ≫ assoc (Z' ⊗ Z) (X' ⊗ X) (Y' ⊗ Y) ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv (X' ⊗ X) Y' Y))) ⊗≫
        (assoc Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) Y ≫ (𝟙 Z' ⊗ₘ assoc (Z ⊗ X') (X ⊗ Y') Y)) ◁
          ((rebracketPostA Z' Z X' X Y' Y ≪≫ rebracketPostB Z' Z X' X Y' Y).hom ▷ (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv (X' ⊗ X) Y' Y)) ⊗≫
        (swapsResidueLinkRightMid X X' Y Y' Z Z').hom ▷ ((𝟙 (Z' ⊗ Z) ⊗ₘ (assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y)) ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv (X' ⊗ X) Y' Y)) ⊗≫ 𝟙 _ :
      ((𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') X Y') ⊗ₘ 𝟙 Y) ≫ (assocInv Z' ((Z ⊗ X') ⊗ X) Y' ⊗ₘ 𝟙 Y) ≫ (((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 Y) ≫ (assoc (Z' ⊗ Z) (X' ⊗ X) Y' ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ Z) ((X' ⊗ X) ⊗ Y') Y ⟶
        ((𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ (assocInv Z' Z (X' ⊗ (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) Y ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ assoc X' (X ⊗ Y') Y) ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ (assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y)) ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv (X' ⊗ X) Y' Y)) =
      𝟙 _ ⊗≫ ((𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') X Y') ⊗ₘ 𝟙 Y) ◁ ((tensorRightComp₃ (assocInv Z' ((Z ⊗ X') ⊗ X) Y') ((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 Y') (assoc (Z' ⊗ Z) (X' ⊗ X) Y') Y).hom ▷ assoc (Z' ⊗ Z) ((X' ⊗ X) ⊗ Y') Y) ⊗≫
        (tensorRightComp (𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') X Y') (assocInv Z' ((Z ⊗ X') ⊗ X) Y' ≫ ((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 Y') ≫ assoc (Z' ⊗ Z) (X' ⊗ X) Y') Y).hom ▷ assoc (Z' ⊗ Z) ((X' ⊗ X) ⊗ Y') Y ⊗≫
        (tensorRightIso₁₁ (tetraRightMidStrand X X' Y' Z Z') Y).hom ▷ assoc (Z' ⊗ Z) ((X' ⊗ X) ⊗ Y') Y ⊗≫
        (tensorRightComp₃ (𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y')) (assocInv Z' Z (X' ⊗ (X ⊗ Y'))) (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv X' X Y') Y).inv ▷ assoc (Z' ⊗ Z) ((X' ⊗ X) ⊗ Y') Y ⊗≫
        (((𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ (assocInv Z' Z (X' ⊗ (X ⊗ Y')) ⊗ₘ 𝟙 Y)) ◁ (assocNat (𝟙 (Z' ⊗ Z)) (assocInv X' X Y') (𝟙 Y)).hom ⊗≫
        (((𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ (assocInv Z' Z (X' ⊗ (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) Y) ◁ (tensorLeftIso₁₁ (Z' ⊗ Z) ((Iso.refl (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≪⊗≫ whiskerRightIso (assocUnit X' (X ⊗ Y') Y) (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≪⊗≫ whiskerLeftIso (assoc X' (X ⊗ Y') Y ≫ assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y)) (assocUnit (X' ⊗ X) Y' Y) ≪⊗≫ Iso.refl (assoc X' (X ⊗ Y') Y ≫ (assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ≫ assocInv (X' ⊗ X) Y' Y)))).hom ⊗≫
        (((𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ (assocInv Z' Z (X' ⊗ (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) Y) ◁
          (tensorLeftComp₃ (Z' ⊗ Z) (assoc X' (X ⊗ Y') Y) (assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) (assocInv (X' ⊗ X) Y' Y)).inv ⊗≫ 𝟙 _ := by

  have key := back_mid_chain
    (𝟙 _ ⊗≫ (((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 Y) ◁ (pentShiftRight (Z' ⊗ Z) (X' ⊗ X) Y' Y).hom ⊗≫
        ((assocNat (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) (𝟙 Y') (𝟙 Y)).hom ≫ assoc (Z' ⊗ ((Z ⊗ X') ⊗ X)) Y' Y ◁ (tensorIdRight (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) Y' Y).hom) ▷ (assoc (Z' ⊗ Z) (X' ⊗ X) (Y' ⊗ Y) ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv (X' ⊗ X) Y' Y)) ⊗≫ 𝟙 _ :
      ((((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 Y) ≫ (assoc (Z' ⊗ Z) (X' ⊗ X) Y' ⊗ₘ 𝟙 Y)) ≫ assoc (Z' ⊗ Z) ((X' ⊗ X) ⊗ Y') Y ⟶ assoc (Z' ⊗ ((Z ⊗ X') ⊗ X)) Y' Y ≫ ((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 (Y' ⊗ Y)) ≫ assoc (Z' ⊗ Z) (X' ⊗ X) (Y' ⊗ Y) ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv (X' ⊗ X) Y' Y))
    (𝟙 _ ⊗≫ (assoc (Z' ⊗ ((Z ⊗ X') ⊗ X)) Y' Y ◁ (tensorIdRight (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) Y' Y).inv ≫ (assocNat (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) (𝟙 Y') (𝟙 Y)).inv) ▷ (assoc (Z' ⊗ Z) (X' ⊗ X) (Y' ⊗ Y) ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv (X' ⊗ X) Y' Y)) ⊗≫
        (((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 Y) ◁ ((pentagonator (Z' ⊗ Z) (X' ⊗ X) Y' Y).inv ▷ (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv (X' ⊗ X) Y' Y)) ⊗≫ 𝟙 _ :
      assoc (Z' ⊗ ((Z ⊗ X') ⊗ X)) Y' Y ≫ ((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 (Y' ⊗ Y)) ≫ assoc (Z' ⊗ Z) (X' ⊗ X) (Y' ⊗ Y) ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv (X' ⊗ X) Y' Y) ⟶
        ((((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 Y) ≫ (assoc (Z' ⊗ Z) (X' ⊗ X) Y' ⊗ₘ 𝟙 Y)) ≫ assoc (Z' ⊗ Z) ((X' ⊗ X) ⊗ Y') Y ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ assoc (X' ⊗ X) Y' Y) ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv (X' ⊗ X) Y' Y))
    (whiskerLeftEquivUnit (Z' ⊗ Z) (assocUnit (X' ⊗ X) Y' Y)).hom
    ((tetraRightBackMid_frame X X' Y Y' Z Z').trans (by bicategory))
    (assocUnit Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) Y).hom
    (assocInvNat (𝟙 Z') (assocInv (Z ⊗ X') X Y') (𝟙 Y))
    (whiskerLeftEquivUnit Z' (assocUnit (Z ⊗ X') (X ⊗ Y') Y)).hom
    (tensorLeftComp Z' (assocInv (Z ⊗ X') (X ⊗ Y') Y) (assocInv (Z ⊗ X') X Y' ⊗ₘ 𝟙 Y))
    ((tensorRightComp₃ (assocInv Z' ((Z ⊗ X') ⊗ X) Y') ((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 Y') (assoc (Z' ⊗ Z) (X' ⊗ X) Y') Y).hom ≫ (tensorFun B).map₂ ((chiSimp Z' Z X' X Y').hom ×ₘ 𝟙 (𝟙 Y)) ≫
      (tensorRightComp (𝟙 Z' ⊗ₘ assoc (Z ⊗ X') X Y') (assocInv Z' (Z ⊗ X') (X ⊗ Y') ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 (X ⊗ Y')) ≫ assoc (Z' ⊗ Z) X' (X ⊗ Y') ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv X' X Y')) Y).inv ≫
      ((𝟙 Z' ⊗ₘ assoc (Z ⊗ X') X Y') ⊗ₘ 𝟙 Y) ◁ ((tensorRightComp (assocInv Z' (Z ⊗ X') (X ⊗ Y')) ((assocInv Z' Z X' ⊗ₘ 𝟙 (X ⊗ Y')) ≫ assoc (Z' ⊗ Z) X' (X ⊗ Y') ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv X' X Y')) Y).inv ≫
        (assocInv Z' (Z ⊗ X') (X ⊗ Y') ⊗ₘ 𝟙 Y) ◁ (tensorRightComp₃ (assocInv Z' Z X' ⊗ₘ 𝟙 (X ⊗ Y')) (assoc (Z' ⊗ Z) X' (X ⊗ Y')) (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv X' X Y') Y).inv))
    (cancelInner Z' (Z ⊗ X') X Y' Y).hom
    (pentRev Z' (Z ⊗ X') (X ⊗ Y') Y).hom
    ((assocInvNat (assocInv Z' Z X') (𝟙 (X ⊗ Y')) (𝟙 Y)).inv ≫ (tensorIdRight (assocInv Z' Z X') (X ⊗ Y') Y).hom ▷ assocInv ((Z' ⊗ Z) ⊗ X') (X ⊗ Y') Y)
    (assocNat (𝟙 (Z' ⊗ Z)) (assocInv X' X Y') (𝟙 Y)).hom
    (pentVar₂ (Z' ⊗ Z) X' (X ⊗ Y') Y).inv
    (tensorLeftComp₃ (Z' ⊗ Z) (assocInv X' (X ⊗ Y') Y) (assocInv X' X Y' ⊗ₘ 𝟙 Y) (assoc (X' ⊗ X) Y' Y)).hom
    (pentVar₁ Z' (Z ⊗ X') (X ⊗ Y') Y).inv
    (assoc (Z' ⊗ (Z ⊗ X')) (X ⊗ Y') Y ◁ (tensorIdRight (assocInv Z' Z X') (X ⊗ Y') Y).inv ≫ (assocNat (assocInv Z' Z X') (𝟙 (X ⊗ Y')) (𝟙 Y)).inv)
    (pentagonator (Z' ⊗ Z) X' (X ⊗ Y') Y).inv
    ((assocInv Z' (Z ⊗ X') (X ⊗ Y') ⊗ₘ 𝟙 Y) ◁ (tensorRightComp (assocInv Z' Z X' ⊗ₘ 𝟙 (X ⊗ Y')) (assoc (Z' ⊗ Z) X' (X ⊗ Y')) Y).hom ≫ (tensorRightComp (assocInv Z' (Z ⊗ X') (X ⊗ Y')) ((assocInv Z' Z X' ⊗ₘ 𝟙 (X ⊗ Y')) ≫ assoc (Z' ⊗ Z) X' (X ⊗ Y')) Y).hom ≫
      (tensorFun B).map₂ ((pentagonCell Z' Z X' (X ⊗ Y')).hom ×ₘ 𝟙 (𝟙 Y)) ≫ (tensorRightComp (𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y')) (assocInv Z' Z (X' ⊗ (X ⊗ Y'))) Y).inv)
    (assocUnit (Z' ⊗ (Z ⊗ X')) (X ⊗ Y') Y).hom
    (whiskerLeftEquivUnit (Z' ⊗ Z) (assocUnit X' (X ⊗ Y') Y)).hom
    (Eq.trans (by bicategory) ((tetraRightBackMid_pair_rev X X' Y Y' Z Z').trans (by bicategory)))
    (Eq.trans (by bicategory) ((tetraRightBackMid_pair_var X X' Y Y' Z Z').trans (by bicategory)))
    (𝟙 _ ⊗≫ ((𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') X Y') ⊗ₘ 𝟙 Y) ◁ (tensorRightComp₃ (assocInv Z' ((Z ⊗ X') ⊗ X) Y') ((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 Y') (assoc (Z' ⊗ Z) (X' ⊗ X) Y') Y).hom ⊗≫
        (tensorRightComp (𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') X Y') (assocInv Z' ((Z ⊗ X') ⊗ X) Y' ≫ ((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 Y') ≫ assoc (Z' ⊗ Z) (X' ⊗ X) Y') Y).hom ⊗≫
        (tensorFun B).map₂ ((tetraRightMidStrand X X' Y' Z Z').hom ×ₘ 𝟙 (𝟙 Y)) ⊗≫
        (tensorRightComp₃ (𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y')) (assocInv Z' Z (X' ⊗ (X ⊗ Y'))) (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv X' X Y') Y).inv ⊗≫ 𝟙 _ :
      ((𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') X Y') ⊗ₘ 𝟙 Y) ≫ (assocInv Z' ((Z ⊗ X') ⊗ X) Y' ⊗ₘ 𝟙 Y) ≫ (((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 Y) ≫ (assoc (Z' ⊗ Z) (X' ⊗ X) Y' ⊗ₘ 𝟙 Y) ⟶ (((𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ (assocInv Z' Z (X' ⊗ (X ⊗ Y')) ⊗ₘ 𝟙 Y)) ≫ ((𝟙 (Z' ⊗ Z) ⊗ₘ assocInv X' X Y') ⊗ₘ 𝟙 Y))
    ((tetraRightBackMid_mid_strand X X' Y Y' Z Z').trans (by bicategory))
    ((tensorFun B).map₂ (a := ((Z' ⊗ Z), (X' ⊗ (X ⊗ Y')) ⊗ Y)) (b := ((Z' ⊗ Z), ((X' ⊗ X) ⊗ Y') ⊗ Y)) (𝟙 (𝟙 (Z' ⊗ Z)) ×ₘ ((Iso.refl (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≪⊗≫ whiskerRightIso (assocUnit X' (X ⊗ Y') Y) (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≪⊗≫ whiskerLeftIso (assoc X' (X ⊗ Y') Y ≫ assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y)) (assocUnit (X' ⊗ X) Y' Y) ≪⊗≫ Iso.refl (assoc X' (X ⊗ Y') Y ≫ (assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ≫ assocInv (X' ⊗ X) Y' Y))).hom) ≫
      (tensorLeftComp₃ (Z' ⊗ Z) (assoc X' (X ⊗ Y') Y) (assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) (assocInv (X' ⊗ X) Y' Y)).inv)
    ((tetraRightBackMid_two_units X X' Y Y' Z Z').trans (by bicategory))
  refine Eq.trans ?_ ((congrArg (fun t => (𝟙 _ ⊗≫ t ⊗≫ 𝟙 _ :
      ((𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') X Y') ⊗ₘ 𝟙 Y) ≫ (assocInv Z' ((Z ⊗ X') ⊗ X) Y' ⊗ₘ 𝟙 Y) ≫ (((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 Y) ≫ (assoc (Z' ⊗ Z) (X' ⊗ X) Y' ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ Z) ((X' ⊗ X) ⊗ Y') Y ⟶
        ((𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ (assocInv Z' Z (X' ⊗ (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) Y ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ assoc X' (X ⊗ Y') Y) ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ (assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y)) ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv (X' ⊗ X) Y' Y))) key).trans ?_)
  · simp only [rebracketPostA, rebracketPostB, swapsResidueLinkRightMid, tensorRightIso₁₁, bicategoricalIsoComp, Iso.trans_hom,
      Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
    bicategory
  · simp only [tensorRightIso₁₁, tensorLeftIso₁₁, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
    bicategory

end Cattrace.BraidedMonoidalBicategory
