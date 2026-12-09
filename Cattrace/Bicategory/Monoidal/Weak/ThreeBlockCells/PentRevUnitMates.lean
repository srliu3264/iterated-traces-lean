import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracketUpper
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevUnitMates.DemateMaster
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevUnitMates.PentRevUnit
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevUnitMates.XIZWLeft
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevUnitMates.XIZWRight
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevUnitMates.XIZWAxiom
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevUnitMates.XYIWLeft
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevUnitMates.XYIWRight
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevUnitMates.XYIWAxiom

/-!
# Stay's unit axioms U2, U3 in `a•` form: the two pentagonator unit mates

DAG nodes `lem_unit_axiom_xizw_assoc_inv_form_weak`, `lem_unit_axiom_xyiw_assoc_inv_form_weak` (G3; hand PX, 2026-12-02; statements
typed by hand KT). Over a monoidal bicategory in the fully weak sense (`MonoidalBicategoryWeak`; no braiding): the class states the
unit axioms `unit_XIZW` (U2) and `unit_XYIW` (U3) with the pentagonator `π` and the associator `a`; here they are in `a•` form, with
the full reversal `π• = pentRev` at a MIDDLE unit — `π•_{X,I,Z,W}` against `μ•_{X,Z}`, `μ•_{X,Z⊗W}`, `λ•_{Z,W}`, and `π•_{X,Y,I,W}` against
`μ•_{Y,W}`, `ρ•_{X,Y}`, `μ•_{X⊗Y,W}` — the form in which the four pentagonator faces of Stay's axiom (3,1) at a middle unit are read
(the bridge `lem_braiding_naturality_unitor_bridge_weak`). The pattern is the landed `unit_XYZI_assocInv_form` (U4 in `a•` form).

Proof of both (parts under `PentRevUnitMates/`): the master step `demate_master` (whisker by the pentagon's words behind their
units; `pentRev_unit_demate` is the landed `pentRev_demate`), the two sides of the claim read behind the units
(`unit_…_assocInv_left`, `unit_…_assocInv_right`: each cell solved along an associator becomes the cell of the class, by the
triangle identities), one interchange per side that brings the unit of `a_{X,Z,W}` to the front, and the class axiom
(`unit_XIZW_hom_form`, `unit_XYIW_hom_form`). No coherence theorem.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **(M2) Stay's U2 in `a•` form**: `π•_{X,I,Z,W}` against `μ•_{X,Z}`, `μ•_{X,Z⊗W}`, `λ•_{Z,W}`; 2-cells from
`((X ⊗ a•_{I,Z,W}) ⊙ a•_{X,I⊗Z,W} ⊙ (a•_{X,I,Z} ⊗ W)) ⊙ ((R_X ⊗ Z) ⊗ W)` to `(X ⊗ L_{Z⊗W}) ⊙ a•_{X,Z,W}`. -/
theorem unit_XIZW_assocInv_form (X Z W : B) :
    (pentRev X (unitObj B) Z W).hom ▷ ((runit X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ⊗≫
        assocInv X (unitObj B) (Z ⊗ W) ◁
          ((assocInvNat (runit X) (𝟙 Z) (𝟙 W)).inv ≫ (tensorIdRight (runit X) Z W).hom ▷ assocInv X Z W) ⊗≫
        (middleTwoUnitorMirror X (Z ⊗ W)).inv ▷ assocInv X Z W =
      𝟙 (((𝟙 X ⊗ₘ assocInv (unitObj B) Z W) ≫ assocInv X (unitObj B ⊗ Z) W ≫ (assocInv X (unitObj B) Z ⊗ₘ 𝟙 W)) ≫
          ((runit X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)) ⊗≫
        (𝟙 X ⊗ₘ assocInv (unitObj B) Z W) ◁ assocInv X (unitObj B ⊗ Z) W ◁
          (trComp₂₁ (middleTwoUnitorMirror X Z).symm W).hom ⊗≫
        (𝟙 X ⊗ₘ assocInv (unitObj B) Z W) ◁ (assocInvNat (𝟙 X) (lunit Z) (𝟙 W)).inv ⊗≫
        (tlComp₂₁ X (leftTwoUnitorAssocInv Z W)).hom ▷ assocInv X Z W := by
  have hL := unit_XIZW_assocInv_left X Z W
  have hR := unit_XIZW_assocInv_right X Z W
  have hU := unit_XIZW_hom_form X Z W
  refine Eq.trans ?_ (demate_master
      (whiskerRightIso (α_ (𝟙 X ⊗ₘ assocInv (unitObj B) Z W) (assocInv X (unitObj B ⊗ Z) W) (assocInv X (unitObj B) Z ⊗ₘ 𝟙 W)).symm
          (pentSrc X (unitObj B) Z W) ≪≫
        compCounit₂ (whiskerRightEquivCounit (assocCounit X (unitObj B) Z) W)
          (compCounit₂ (assocCounit X (unitObj B ⊗ Z) W) (whiskerLeftEquivCounit X (assocCounit (unitObj B) Z W))))
      _ _ (pentagonator X (unitObj B) Z W) (pentRev X (unitObj B) Z W)
      ((α_ (assocInv X (unitObj B) (Z ⊗ W)) (assocInv (X ⊗ unitObj B) Z W) ((runit X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)).hom ≫
        assocInv X (unitObj B) (Z ⊗ W) ◁ ((assocInvNat (runit X) (𝟙 Z) (𝟙 W)).inv ≫
          (tensorIdRight (runit X) Z W).hom ▷ assocInv X Z W) ≫
        (α_ (assocInv X (unitObj B) (Z ⊗ W)) (runit X ⊗ₘ 𝟙 (Z ⊗ W)) (assocInv X Z W)).inv ≫
        (middleTwoUnitorMirror X (Z ⊗ W)).inv ▷ assocInv X Z W)
      _ (pentRev_unit_demate X (unitObj B) Z W) ?_)
  · bicategory
  · have hR2 := congrArg (fun t => t ≫ (pentagonator X (unitObj B) Z W).hom ▷ ((𝟙 X ⊗ₘ lunit (Z ⊗ W)) ≫ assocInv X Z W)) hR
    simp only [Category.assoc] at hR2
    rw [hL, hR2]
    calc _ = 𝟙 _ ⊗≫ ((runit X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ◁ (assocUnit X Z W).hom ⊗≫
          (𝟙 _ ⊗≫ (tensorRightIso₁₂ (middleTwoUnitor X Z) W).hom ▷ assoc X Z W ⊗≫
            (assoc X (unitObj B) Z ⊗ₘ 𝟙 W) ◁ (assocNat (𝟙 X) (lunit Z) (𝟙 W)).hom ⊗≫
            (assoc X (unitObj B) Z ⊗ₘ 𝟙 W) ◁ assoc X (unitObj B ⊗ Z) W ◁ (tensorLeftIso₁₂ X (leftTwoUnitor Z W)).hom ⊗≫
            (pentagonator X (unitObj B) Z W).hom ▷ (𝟙 X ⊗ₘ lunit (Z ⊗ W)) ⊗≫ 𝟙 _ :
            ((runit X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ assoc X Z W ⟶
              (assoc (X ⊗ unitObj B) Z W ≫ assoc X (unitObj B) (Z ⊗ W)) ≫ (𝟙 X ⊗ₘ lunit (Z ⊗ W))) ▷ assocInv X Z W ⊗≫ 𝟙 _ := by
          rw [hU]; bicategory
      _ = 𝟙 _ ⊗≫ (((runit X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ◁ (assocUnit X Z W).hom ≫
            (tensorRightIso₁₂ (middleTwoUnitor X Z) W).hom ▷ (assoc X Z W ≫ assocInv X Z W)) ⊗≫
          (assoc X (unitObj B) Z ⊗ₘ 𝟙 W) ◁ (assocNat (𝟙 X) (lunit Z) (𝟙 W)).hom ▷ assocInv X Z W ⊗≫
          (assoc X (unitObj B) Z ⊗ₘ 𝟙 W) ◁ assoc X (unitObj B ⊗ Z) W ◁
            ((tensorLeftIso₁₂ X (leftTwoUnitor Z W)).hom ▷ assocInv X Z W) ⊗≫
          (pentagonator X (unitObj B) Z W).hom ▷ ((𝟙 X ⊗ₘ lunit (Z ⊗ W)) ≫ assocInv X Z W) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ ((tensorRightIso₁₂ (middleTwoUnitor X Z) W).hom ▷ 𝟙 _ ≫
            ((assoc X (unitObj B) Z ⊗ₘ 𝟙 W) ≫ ((𝟙 X ⊗ₘ lunit Z) ⊗ₘ 𝟙 W)) ◁ (assocUnit X Z W).hom) ⊗≫
          (assoc X (unitObj B) Z ⊗ₘ 𝟙 W) ◁ (assocNat (𝟙 X) (lunit Z) (𝟙 W)).hom ▷ assocInv X Z W ⊗≫
          (assoc X (unitObj B) Z ⊗ₘ 𝟙 W) ◁ assoc X (unitObj B ⊗ Z) W ◁
            ((tensorLeftIso₁₂ X (leftTwoUnitor Z W)).hom ▷ assocInv X Z W) ⊗≫
          (pentagonator X (unitObj B) Z W).hom ▷ ((𝟙 X ⊗ₘ lunit (Z ⊗ W)) ≫ assocInv X Z W) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
      _ = _ := by bicategory

/-- **(M3) Stay's U3 in `a•` form**: `π•_{X,Y,I,W}` against `μ•_{Y,W}`, `ρ•_{X,Y}`, `μ•_{X⊗Y,W}`; 2-cells from
`((X ⊗ a•_{Y,I,W}) ⊙ a•_{X,Y⊗I,W} ⊙ (a•_{X,Y,I} ⊗ W)) ⊙ (R_{X⊗Y} ⊗ W)` to `(X ⊗ (Y ⊗ L_W)) ⊙ a•_{X,Y,W}`. -/
theorem unit_XYIW_assocInv_form (X Y W : B) :
    (pentRev X Y (unitObj B) W).hom ▷ (runit (X ⊗ Y) ⊗ₘ 𝟙 W) ⊗≫
        assocInv X Y ((unitObj B) ⊗ W) ◁ (middleTwoUnitorMirror (X ⊗ Y) W).inv ⊗≫
        (assocInv X Y ((unitObj B) ⊗ W) ◁ (tensorIdLeft X Y (lunit W)).inv ≫ (assocInvNat (𝟙 X) (𝟙 Y) (lunit W)).inv) =
      𝟙 (((𝟙 X ⊗ₘ assocInv Y (unitObj B) W) ≫ (assocInv X (Y ⊗ unitObj B) W) ≫ (assocInv X Y (unitObj B) ⊗ₘ 𝟙 W)) ≫ (runit (X ⊗ Y) ⊗ₘ 𝟙 W)) ⊗≫
        (𝟙 X ⊗ₘ assocInv Y (unitObj B) W) ◁ (assocInv X (Y ⊗ unitObj B) W) ◁ (trComp₂₁ (rightTwoUnitorAssocInv X Y) W).hom ⊗≫
        (𝟙 X ⊗ₘ assocInv Y (unitObj B) W) ◁ (assocInvNat (𝟙 X) (runit Y) (𝟙 W)).inv ⊗≫
        (tlComp₂₁ X (middleTwoUnitorMirror Y W).symm).hom ▷ assocInv X Y W := by
  have hL := unit_XYIW_assocInv_left X Y W
  have hR := unit_XYIW_assocInv_right X Y W
  have hU := unit_XYIW_hom_form X Y W
  refine Eq.trans ?_ (demate_master
      (whiskerRightIso (α_ (𝟙 X ⊗ₘ assocInv Y (unitObj B) W) (assocInv X (Y ⊗ unitObj B) W) (assocInv X Y (unitObj B) ⊗ₘ 𝟙 W)).symm (pentSrc X Y (unitObj B) W) ≪≫
        compCounit₂ (whiskerRightEquivCounit (assocCounit X Y (unitObj B)) W)
          (compCounit₂ (assocCounit X (Y ⊗ (unitObj B)) W) (whiskerLeftEquivCounit X (assocCounit Y (unitObj B) W))))
      _ _ (pentagonator X Y (unitObj B) W) (pentRev X Y (unitObj B) W)
      ((α_ (assocInv X Y ((unitObj B) ⊗ W)) (assocInv (X ⊗ Y) (unitObj B) W) (runit (X ⊗ Y) ⊗ₘ 𝟙 W)).hom ≫
        assocInv X Y ((unitObj B) ⊗ W) ◁ (middleTwoUnitorMirror (X ⊗ Y) W).inv ≫
        assocInv X Y ((unitObj B) ⊗ W) ◁ (tensorIdLeft X Y (lunit W)).inv ≫ (assocInvNat (𝟙 X) (𝟙 Y) (lunit W)).inv)
      _ (pentRev_unit_demate X Y (unitObj B) W) ?_)
  · bicategory
  · have hR2 := congrArg (fun t => t ≫ (pentagonator X Y (unitObj B) W).hom ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ lunit W)) ≫ assocInv X Y W)) hR
    simp only [Category.assoc] at hR2
    rw [hL, hR2]
    calc _ = 𝟙 _ ⊗≫ (((middleTwoUnitor (X ⊗ Y) W).hom ≫ (assoc (X ⊗ Y) (unitObj B) W) ◁ (tensorIdLeft X Y (lunit W)).inv) ▷ 𝟙 _ ≫
            ((assoc (X ⊗ Y) (unitObj B) W) ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ lunit W)) ◁ (assocUnit X Y W).hom) ⊗≫
          (assoc (X ⊗ Y) (unitObj B) W) ◁ (assocNat (𝟙 X) (𝟙 Y) (lunit W)).hom ▷ assocInv X Y W ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ ((runit (X ⊗ Y) ⊗ₘ 𝟙 W) ◁ (assocUnit X Y W).hom ≫
            ((middleTwoUnitor (X ⊗ Y) W).hom ≫ (assoc (X ⊗ Y) (unitObj B) W) ◁ (tensorIdLeft X Y (lunit W)).inv) ▷ (assoc X Y W ≫ assocInv X Y W)) ⊗≫
          (assoc (X ⊗ Y) (unitObj B) W) ◁ (assocNat (𝟙 X) (𝟙 Y) (lunit W)).hom ▷ assocInv X Y W ⊗≫ 𝟙 _ := by rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ (runit (X ⊗ Y) ⊗ₘ 𝟙 W) ◁ (assocUnit X Y W).hom ⊗≫
          (𝟙 _ ⊗≫ (middleTwoUnitor (X ⊗ Y) W).hom ▷ assoc X Y W ⊗≫
            (assoc (X ⊗ Y) (unitObj B) W) ◁ ((tensorIdLeft X Y (lunit W)).inv ▷ assoc X Y W ≫ (assocNat (𝟙 X) (𝟙 Y) (lunit W)).hom) ⊗≫ 𝟙 _ :
            (runit (X ⊗ Y) ⊗ₘ 𝟙 W) ≫ assoc X Y W ⟶ ((assoc (X ⊗ Y) (unitObj B) W) ≫ assoc X Y ((unitObj B) ⊗ W)) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ lunit W))) ▷ assocInv X Y W ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ ((runit (X ⊗ Y) ⊗ₘ 𝟙 W) ◁ (assocUnit X Y W).hom ≫
            (tensorRightIso₁₂ (rightTwoUnitor X Y) W).hom ▷ (assoc X Y W ≫ assocInv X Y W)) ⊗≫
          (assoc X Y (unitObj B) ⊗ₘ 𝟙 W) ◁ (assocNat (𝟙 X) (runit Y) (𝟙 W)).hom ▷ assocInv X Y W ⊗≫
          (assoc X Y (unitObj B) ⊗ₘ 𝟙 W) ◁ (assoc X (Y ⊗ unitObj B) W) ◁ ((tensorLeftIso₁₂ X (middleTwoUnitor Y W)).hom ▷ assocInv X Y W) ⊗≫
          (pentagonator X Y (unitObj B) W).hom ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ lunit W)) ≫ assocInv X Y W) ⊗≫ 𝟙 _ := by
          rw [← hU]; bicategory
      _ = 𝟙 _ ⊗≫ ((tensorRightIso₁₂ (rightTwoUnitor X Y) W).hom ▷ 𝟙 _ ≫
            ((assoc X Y (unitObj B) ⊗ₘ 𝟙 W) ≫ ((𝟙 X ⊗ₘ runit Y) ⊗ₘ 𝟙 W)) ◁ (assocUnit X Y W).hom) ⊗≫
          (assoc X Y (unitObj B) ⊗ₘ 𝟙 W) ◁ (assocNat (𝟙 X) (runit Y) (𝟙 W)).hom ▷ assocInv X Y W ⊗≫
          (assoc X Y (unitObj B) ⊗ₘ 𝟙 W) ◁ (assoc X (Y ⊗ unitObj B) W) ◁ ((tensorLeftIso₁₂ X (middleTwoUnitor Y W)).hom ▷ assocInv X Y W) ⊗≫
          (pentagonator X Y (unitObj B) W).hom ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ lunit W)) ≫ assocInv X Y W) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
      _ = _ := by bicategory

end Cattrace.MonoidalBicategory
