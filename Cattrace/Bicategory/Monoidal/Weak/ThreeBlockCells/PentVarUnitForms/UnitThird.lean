import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracketUpper
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Syllepsis
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor.TensoredMates
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentVarUnitForms.MateStepTwo
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentVarUnitForms.SquareMates
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# The unit form of the pentagon variant `pentVar₂` at a unit in the THIRD slot (Stay's U3)

Part of the second probe of the weak unit-leaf family ((Ξ₂), `lem_braiding_unit_u_tensor_weak`): the unit forms of the pentagon
variants that hand GR's proof consumes. Node `lem_pentagon_variant_unit_third_form_weak`. Statement (P-e) typed by G3 hand GR
(`lean/.sandbox/G3/xi2_faces_GR/scratch/PentVarUnitForms.lean` cfa00dd4); proof G3 hand TT, 2026-12-02, by hand RC's method
(`lean/.sandbox/G3/pentvar_unit_forms_RC`: a mate step in a bare bicategory, the tensored variations, the instance).

`pentVar₂_unit_third_form X Y Z`: `π₂(X,Y,I,Z)` whiskered by `U_X ⊗ (R_Y ⊗ U_Z)`; its target word collapses to
`(U_{X⊗Y} ⊗ L_Z) ⊙ a_{X,Y,Z}` by the square of `a` at `(U_X, R_Y, U_Z)`, `ρ_{X,Y}⁻¹ ⊗ U_Z` and `μ•_{X⊗Y,Z}⁻¹`, its source word by
`U_X ⊗ μ•_{Y,Z}⁻¹` and the square of `a` at `(U_X, U_Y, L_Z)` with the unit constraint; the two collapses agree.

**Proof.** `unit_XYIW_square_form`: the class axiom `unit_XYIW` (Stay's U3) solved for the square on its right side (the two
inverse pairs cancel). RC's mate step for the shape of `pentVar₂`, `varTgtLast_varSrcFirst_mate_form` (`MateStepTwo`), at the
pentagonator `π_{X,Y,I,Z}`, `Λ = U_X ⊗ μ_{Y,Z}`, the collapse `μ` behind `π` (the square of `a` at `(U_X, U_Y, L_Z)` with the unit
constraint), `K' = μ_{X⊗Y,Z}⁻¹ ▷ a_{X,Y,Z}` and its mate `Jc = μ•_{X⊗Y,Z}⁻¹ ▷ a_{X,Y,Z}` (`HJ` is the definition of `μ•` as a (V2)
variation: `μ⁻¹` against `μ•⁻¹` is the counit of `a_{X⊗Y,I,Z}`, which cancels against its inverse), with the counit of `a_{X⊗Y,I,Z}`
and the unit and counit of `U_X ⊗ a_{Y,I,Z}` (triangle: landed `whiskerLeftEquiv_left_triangle`, `assocUnit_assocCounit_left`). The
tensored cells of the statement are the cells of the step: `U_X ⊗ μ•_{Y,Z}⁻¹` by the landed `tlComp₂₁_varTgtFirst`
(`BraidingAtUnitor/TensoredMates`), `ρ_{X,Y}⁻¹ ⊗ U_Z` by RC's `trComp₂₁_symm` (`SquareMates`). Coherence for the bracketing.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- Stay's U3 solved for the square of `a` at `(U_X, R_Y, U_Z)` followed by `ρ_{X,Y}⁻¹ ⊗ U_Z` (the form the mate step takes): the
collapse behind the pentagonator and `μ_{X⊗Y,Z}⁻¹` moved to the left side. -/
theorem unit_XYIW_square_form (X Y Z : B) :
    (𝟙 _ ⊗≫ ((assoc X Y (unitObj B) ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ unitObj B) Z) ◁ (tensorLeftIso₁₂ X (middleTwoUnitor Y Z)).hom ⊗≫
        (pentagonator X Y (unitObj B) Z).hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ lunit Z)) ⊗≫
        assoc (X ⊗ Y) (unitObj B) Z ◁ ((assocNat (𝟙 X) (𝟙 Y) (lunit Z)).inv ≫ (tensorIdLeft X Y (lunit Z)).hom ▷ assoc X Y Z) ⊗≫
        (middleTwoUnitor (X ⊗ Y) Z).inv ▷ assoc X Y Z ⊗≫ 𝟙 _ :
        (assoc X Y (unitObj B) ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ unitObj B) Z ≫ (𝟙 X ⊗ₘ (runit Y ⊗ₘ 𝟙 Z)) ⟶
          (runit (X ⊗ Y) ⊗ₘ 𝟙 Z) ≫ assoc X Y Z) =
      𝟙 _ ⊗≫ (assoc X Y (unitObj B) ⊗ₘ 𝟙 Z) ◁ (assocNat (𝟙 X) (runit Y) (𝟙 Z)).inv ⊗≫
        (tensorRightIso₁₂ (rightTwoUnitor X Y) Z).inv ▷ assoc X Y Z ⊗≫ 𝟙 _ := by
  have hU := unit_XYIW X Y Z
  calc _ = 𝟙 _ ⊗≫ ((assoc X Y (unitObj B) ⊗ₘ 𝟙 Z) ◁ assoc X (Y ⊗ unitObj B) Z ◁ (tensorLeftIso₁₂ X (middleTwoUnitor Y Z)).hom ⊗≫
            (pentagonator X Y (unitObj B) Z).hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ lunit Z)) ⊗≫
            𝟙 (assoc (X ⊗ Y) (unitObj B) Z ≫ assoc X Y (unitObj B ⊗ Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ lunit Z)))) ⊗≫
          assoc (X ⊗ Y) (unitObj B) Z ◁ ((assocNat (𝟙 X) (𝟙 Y) (lunit Z)).inv ≫ (tensorIdLeft X Y (lunit Z)).hom ▷ assoc X Y Z) ⊗≫
          (middleTwoUnitor (X ⊗ Y) Z).inv ▷ assoc X Y Z ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assoc X Y (unitObj B) ⊗ₘ 𝟙 Z) ◁ (assocNat (𝟙 X) (runit Y) (𝟙 Z)).inv ⊗≫
          (tensorRightIso₁₂ (rightTwoUnitor X Y) Z).inv ▷ assoc X Y Z ⊗≫ (middleTwoUnitor (X ⊗ Y) Z).hom ▷ assoc X Y Z ⊗≫
          assoc (X ⊗ Y) (unitObj B) Z ◁ (((tensorIdLeft X Y (lunit Z)).inv ▷ assoc X Y Z ≫ (assocNat (𝟙 X) (𝟙 Y) (lunit Z)).hom) ≫
            ((assocNat (𝟙 X) (𝟙 Y) (lunit Z)).inv ≫ (tensorIdLeft X Y (lunit Z)).hom ▷ assoc X Y Z)) ⊗≫
          (middleTwoUnitor (X ⊗ Y) Z).inv ▷ assoc X Y Z ⊗≫ 𝟙 _ := by
        rw [hU]; bicategory
    _ = 𝟙 _ ⊗≫ (assoc X Y (unitObj B) ⊗ₘ 𝟙 Z) ◁ (assocNat (𝟙 X) (runit Y) (𝟙 Z)).inv ⊗≫
          (tensorRightIso₁₂ (rightTwoUnitor X Y) Z).inv ▷ assoc X Y Z ⊗≫
          ((middleTwoUnitor (X ⊗ Y) Z).hom ≫ (middleTwoUnitor (X ⊗ Y) Z).inv) ▷ assoc X Y Z ⊗≫ 𝟙 _ := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight, whiskerLeft_id]
        bicategory
    _ = _ := by
        rw [Iso.hom_inv_id]; bicategory

/-- **(P-e)** `π₂(X,Y,I,Z)` whiskered by `U_X ⊗ (R_Y ⊗ U_Z)`: both words collapse to `(U_{X⊗Y} ⊗ L_Z) ⊙ a_{X,Y,Z}` — target by the square of `a` at `(U_X, R_Y, U_Z)`, `ρ_{X,Y}⁻¹ ⊗ U_Z`, `μ•_{X⊗Y,Z}⁻¹`; source by `U_X ⊗ μ•_{Y,Z}⁻¹`, the square of `a` at `(U_X, U_Y, L_Z)` with the unit constraint. Stay's U3. Used at `(Z,W,Y)` (face L3): there the unit letter is the frame's `E`. -/
theorem pentVar₂_unit_third_form (X Y Z : B) :
    𝟙 (assoc X Y ((unitObj B) ⊗ Z) ≫ (𝟙 X ⊗ₘ assocInv Y (unitObj B) Z) ≫ (𝟙 X ⊗ₘ (runit Y ⊗ₘ 𝟙 Z))) ⊗≫
        (pentVar₂ X Y (unitObj B) Z).hom ▷ (𝟙 X ⊗ₘ (runit Y ⊗ₘ 𝟙 Z)) ⊗≫
        (assocInv (X ⊗ Y) (unitObj B) Z ≫ (assoc X Y (unitObj B) ⊗ₘ 𝟙 Z)) ◁ (assocNat (𝟙 X) (runit Y) (𝟙 Z)).inv ⊗≫
        assocInv (X ⊗ Y) (unitObj B) Z ◁ ((trComp₂₁ (rightTwoUnitor X Y).symm Z).hom ▷ assoc X Y Z) ⊗≫
        (middleTwoUnitorMirror (X ⊗ Y) Z).inv ▷ assoc X Y Z ⊗≫
        𝟙 ((𝟙 (X ⊗ Y) ⊗ₘ lunit Z) ≫ assoc X Y Z) =
      𝟙 (assoc X Y ((unitObj B) ⊗ Z) ≫ (𝟙 X ⊗ₘ assocInv Y (unitObj B) Z) ≫ (𝟙 X ⊗ₘ (runit Y ⊗ₘ 𝟙 Z))) ⊗≫
        assoc X Y ((unitObj B) ⊗ Z) ◁ (tlComp₂₁ X (middleTwoUnitorMirror Y Z).symm).hom ⊗≫
        ((assocNat (𝟙 X) (𝟙 Y) (lunit Z)).inv ≫
            (tensorIdLeft X Y (lunit Z)).hom ▷ assoc X Y Z) ⊗≫
        𝟙 ((𝟙 (X ⊗ Y) ⊗ₘ lunit Z) ≫ assoc X Y Z) := by
  have c1 : (tlComp₂₁ X (middleTwoUnitorMirror Y Z).symm).hom =
      (varTgtFirst (whiskerLeftEquivCounit X (assocCounit Y (unitObj B) Z)) (tensorLeftIso₁₂ X (middleTwoUnitor Y Z))).hom := by
    refine (tlComp₂₁_varTgtFirst X (assocCounit Y (unitObj B) Z) (middleTwoUnitor Y Z)).trans ?_
    simp only [varTgtFirst, tlComp₁₂, tensorLeftIso₁₂, tlWhisk, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  have c3 : (trComp₂₁ (rightTwoUnitor X Y).symm Z).hom = (tensorRightIso₁₂ (rightTwoUnitor X Y) Z).inv :=
    congrArg Iso.hom (trComp₂₁_symm (rightTwoUnitor X Y) Z)
  -- `μ⁻¹` against `μ•⁻¹` is the counit of `a_{X⊗Y,I,Z}`, which cancels against its inverse (the definition of `μ•`)
  have hM : (𝟙 _ ⊗≫ (assocCounit (X ⊗ Y) (unitObj B) Z).inv ▷ (𝟙 (X ⊗ Y) ⊗ₘ lunit Z) ⊗≫
        assocInv (X ⊗ Y) (unitObj B) Z ◁ (middleTwoUnitor (X ⊗ Y) Z).inv ⊗≫ (middleTwoUnitorMirror (X ⊗ Y) Z).inv ⊗≫ 𝟙 _ :
        (𝟙 (X ⊗ Y) ⊗ₘ lunit Z) ⟶ (𝟙 (X ⊗ Y) ⊗ₘ lunit Z)) = 𝟙 _ := by
    calc _ = 𝟙 _ ⊗≫ (assocCounit (X ⊗ Y) (unitObj B) Z).inv ▷ (𝟙 (X ⊗ Y) ⊗ₘ lunit Z) ⊗≫
            assocInv (X ⊗ Y) (unitObj B) Z ◁ ((middleTwoUnitor (X ⊗ Y) Z).inv ≫ (middleTwoUnitor (X ⊗ Y) Z).hom) ⊗≫
            (assocCounit (X ⊗ Y) (unitObj B) Z).hom ▷ (𝟙 (X ⊗ Y) ⊗ₘ lunit Z) ⊗≫ 𝟙 _ := by
          simp only [middleTwoUnitorMirror, varTgtFirst, Iso.symm_inv, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
            whiskerRightIso_hom]
          bicategory
      _ = 𝟙 _ ⊗≫ ((assocCounit (X ⊗ Y) (unitObj B) Z).inv ≫ (assocCounit (X ⊗ Y) (unitObj B) Z).hom) ▷
            (𝟙 (X ⊗ Y) ⊗ₘ lunit Z) ⊗≫ 𝟙 _ := by
          rw [Iso.inv_hom_id]; bicategory
      _ = _ := by
          rw [Iso.inv_hom_id]; bicategory
  have hg := varTgtLast_varSrcFirst_mate_form (assocCounit (X ⊗ Y) (unitObj B) Z)
    (whiskerLeftEquivUnit X (assocUnit Y (unitObj B) Z)) (whiskerLeftEquivCounit X (assocCounit Y (unitObj B) Z))
    (whiskerLeftEquiv_left_triangle X (assocUnit Y (unitObj B) Z) (assocCounit Y (unitObj B) Z)
      (assocUnit_assocCounit_left Y (unitObj B) Z))
    (pentagonator X Y (unitObj B) Z) (tensorLeftIso₁₂ X (middleTwoUnitor Y Z))
    ((assocNat (𝟙 X) (𝟙 Y) (lunit Z)).inv ≫ (tensorIdLeft X Y (lunit Z)).hom ▷ assoc X Y Z)
    (𝟙 _ ⊗≫ (assoc X Y (unitObj B) ⊗ₘ 𝟙 Z) ◁ (assocNat (𝟙 X) (runit Y) (𝟙 Z)).inv ⊗≫
        (tensorRightIso₁₂ (rightTwoUnitor X Y) Z).inv ▷ assoc X Y Z ⊗≫ 𝟙 _ :
      (assoc X Y (unitObj B) ⊗ₘ 𝟙 Z) ≫ assoc X (Y ⊗ unitObj B) Z ≫ (𝟙 X ⊗ₘ (runit Y ⊗ₘ 𝟙 Z)) ⟶ (runit (X ⊗ Y) ⊗ₘ 𝟙 Z) ≫ assoc X Y Z)
    (𝟙 _ ⊗≫ (middleTwoUnitor (X ⊗ Y) Z).inv ▷ assoc X Y Z ⊗≫ 𝟙 _ :
      assoc (X ⊗ Y) (unitObj B) Z ≫ (𝟙 (X ⊗ Y) ⊗ₘ lunit Z) ≫ assoc X Y Z ⟶ (runit (X ⊗ Y) ⊗ₘ 𝟙 Z) ≫ assoc X Y Z)
    (𝟙 _ ⊗≫ (middleTwoUnitorMirror (X ⊗ Y) Z).inv ▷ assoc X Y Z ⊗≫ 𝟙 _ :
      assocInv (X ⊗ Y) (unitObj B) Z ≫ (runit (X ⊗ Y) ⊗ₘ 𝟙 Z) ≫ assoc X Y Z ⟶ (𝟙 (X ⊗ Y) ⊗ₘ lunit Z) ≫ assoc X Y Z)
    (by refine Eq.trans ?_ (Eq.trans (unit_XYIW_square_form X Y Z) ?_) <;> bicategory)
    (by
      calc _ = 𝟙 _ ⊗≫ (𝟙 _ ⊗≫ (assocCounit (X ⊗ Y) (unitObj B) Z).inv ▷ (𝟙 (X ⊗ Y) ⊗ₘ lunit Z) ⊗≫
              assocInv (X ⊗ Y) (unitObj B) Z ◁ (middleTwoUnitor (X ⊗ Y) Z).inv ⊗≫ (middleTwoUnitorMirror (X ⊗ Y) Z).inv ⊗≫ 𝟙 _ :
              (𝟙 (X ⊗ Y) ⊗ₘ lunit Z) ⟶ (𝟙 (X ⊗ Y) ⊗ₘ lunit Z)) ▷ assoc X Y Z ⊗≫ 𝟙 _ := by
            bicategory
        _ = _ := by
            rw [hM]; bicategory)
  rw [c1, c3]
  refine Eq.trans ?_ (Eq.trans hg ?_)
  · simp only [pentVar₂, varTgtLast, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom]
    bicategory
  · bicategory

end Cattrace.MonoidalBicategory
