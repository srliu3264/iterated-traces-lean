import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocNatFirstDemate
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocInvNatSymmVmateWeak
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Syllepsis

/-!
# The first-slot naturality of `a` de-mated (brick L5 of `pentRev_associahedron`, node lem_pentrev_associahedron; statement FROZEN 2026-11-15 by G3 hand UE)

The demate relation `Dm(θ°, θ')` of PLAN.md §1 for the face g3° of the stub: `θ° = (assocInvNat (assocInv X Y Z) (𝟙 W) (𝟙 V))⁻¹ ≫ tensorIdRight ▷ a•`
(the a•-naturality at `(a•_{X,Y,Z}, U_W, U_V)` inverted, with the unit constraint), `θ' = (f4)⁻¹`, the inverse of the associahedron's face
`f4 = assocNat (assoc X Y Z) (𝟙 W) (𝟙 V) ≫ a ◁ tensorIdRight`. Instance in the stub: `(X, Y, Z, W, V) := (V, W, Z, Y, X)`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **The a•-naturality at `a•_{X,Y,Z}` in the first slot is the demate of the a-naturality at `a_{X,Y,Z}`.** Words `P = a_{(X⊗Y)⊗Z,W,V} ⊙ (a_{X,Y,Z} ⊗ U_{W⊗V})`,
`Q = ((a_{X,Y,Z} ⊗ U_W) ⊗ U_V) ⊙ a_{X⊗(Y⊗Z),W,V}`. Route: the vertical mate `assocInvNat_symm_eq_vmate_weak (assocInv X Y Z) (𝟙 W) (𝟙 V)` (DC's weak brick
AssocInvNatSymmVmateWeak) composed with the LANDED horizontal mate `assocNat_assocInv_first_demate X Y Z W V` (AssocNatFirstDemate:
`assocNatFirst (assocInv X Y Z) W V` against `assocNatFirst (assoc X Y Z) W V`; `assocNatFirst` = `assocNat … ≫ a ◁ tensorIdRight`, and
`assocInvNat_eq_k6Gen_symm`, SortBotLevelsBoxesBridges l.160, for the a•-form). Statement FROZEN; proof by a G2-routed hand. -/
theorem assocNat_first_demate_weak_dm (X Y Z W V : B) :
    (assoc ((X ⊗ Y) ⊗ Z) W V ≫ (assoc X Y Z ⊗ₘ 𝟙 (W ⊗ V))) ◁
          ((assocInvNat (assocInv X Y Z) (𝟙 W) (𝟙 V)).inv ≫
            (tensorIdRight (assocInv X Y Z) W V).hom ▷ assocInv ((X ⊗ Y) ⊗ Z) W V) ⊗≫
        (compUnit₂ (assocUnit ((X ⊗ Y) ⊗ Z) W V) (whiskerRightEquivUnit (assocUnit X Y Z) (W ⊗ V))).inv =
      (assoc ((X ⊗ Y) ⊗ Z) W V ◁ (tensorIdRight (assoc X Y Z) W V).inv ≫ (assocNat (assoc X Y Z) (𝟙 W) (𝟙 V)).inv) ▷
          (assocInv (X ⊗ (Y ⊗ Z)) W V ≫ ((assocInv X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V)) ⊗≫
        (compUnit₂ (whiskerRightEquivUnit (whiskerRightEquivUnit (assocUnit X Y Z) W) V) (assocUnit (X ⊗ (Y ⊗ Z)) W V)).inv := by
  -- notation (in words): a = assoc X Y Z, a• = assocInv X Y Z, A₁ = assoc ((X⊗Y)⊗Z) W V, A₂ = assoc (X⊗(Y⊗Z)) W V, U = identity 1-cells;
  -- P = A₁ ≫ (a ⊗ U), P• = (a• ⊗ U) ≫ A₁•, Q = ((a ⊗ U) ⊗ U) ≫ A₂, Q• = A₂• ≫ ((a• ⊗ U) ⊗ U); Γ = assocNatFirst a W V : Q ≅ P (the face f4);
  -- θ° = (assocInvNat a• U U)⁻¹ ≫ tensorIdRight ▷ A₁• (= k6Gen a• W V); ηP, ηQ the stub's nests; εQ = compCounit₂ of the letters' counits.
  -- (1) `assocNatFirst a• W V` is `assocNat a• U U` followed by `A₂ ◁ tensorIdRight` (its definition), read as an iso equation
  have hN : (assocNatFirst (assocInv X Y Z) W V).symm =
      whiskerLeftIso (assoc (X ⊗ (Y ⊗ Z)) W V) (tensorIdRight (assocInv X Y Z) W V).symm ≪≫ (assocNat (assocInv X Y Z) (𝟙 W) (𝟙 V)).symm := by
    ext; simp [assocNatFirst]
  -- (2) θ° is the vertical mate (along A₂ ⊣ A₂•, A₁ ⊣ A₁•) of `(assocNatFirst a• W V)⁻¹`: DC's `assocInvNat_symm_eq_vmate_weak` and (G1)
  have hA1 : (vmate (assocCounit (X ⊗ (Y ⊗ Z)) W V) (assocUnit ((X ⊗ Y) ⊗ Z) W V) (assocNatFirst (assocInv X Y Z) W V).symm).hom =
      (assocInvNat (assocInv X Y Z) (𝟙 W) (𝟙 V)).inv ≫ (tensorIdRight (assocInv X Y Z) W V).hom ▷ assocInv ((X ⊗ Y) ⊗ Z) W V := by
    rw [hN, vmate_whiskerLeftIso_trans, ← assocInvNat_symm_eq_vmate_weak]
    simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.symm_symm_eq]
  -- (3) the LANDED horizontal demate `assocNat_assocInv_first_demate` inverted: `(assocNatFirst a• W V).hom` is the unit of `a ⊗ U_(W⊗V)`
  -- inserted, `f4⁻¹` under `((a• ⊗ U) ⊗ U) ◁ (− ▷ (a• ⊗ U_(W⊗V)))`, the nested counit of `(a• ⊗ U) ⊗ U` closed
  have hNhom : (assocNatFirst (assocInv X Y Z) W V).hom =
      𝟙 _ ⊗≫ (((assocInv X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ assoc ((X ⊗ Y) ⊗ Z) W V) ◁ (whiskerRightEquivUnit (assocUnit X Y Z) (W ⊗ V)).hom ⊗≫
        ((assocInv X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ ((assocNatFirst (assoc X Y Z) W V).inv ▷ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V))) ⊗≫ (whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit X Y Z) W) V).hom ▷ (assoc (X ⊗ (Y ⊗ Z)) W V ≫ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V))) ⊗≫ 𝟙 _ := by
    rw [← cancel_epi (assocNatFirst (assocInv X Y Z) W V).inv, Iso.inv_hom_id, assocNat_assocInv_first_demate]
    symm
    calc _ = 𝟙 _ ⊗≫ (whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit X Y Z) W) V).inv ▷ (assoc (X ⊗ (Y ⊗ Z)) W V ≫ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V))) ⊗≫
          ((assocInv X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ ((assocNatFirst (assoc X Y Z) W V).hom ▷ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V))) ⊗≫ (((assocInv X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ assoc ((X ⊗ Y) ⊗ Z) W V) ◁ ((whiskerRightEquivUnit (assocUnit X Y Z) (W ⊗ V)).inv ≫ (whiskerRightEquivUnit (assocUnit X Y Z) (W ⊗ V)).hom) ⊗≫
          ((assocInv X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ ((assocNatFirst (assoc X Y Z) W V).inv ▷ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V))) ⊗≫ (whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit X Y Z) W) V).hom ▷ (assoc (X ⊗ (Y ⊗ Z)) W V ≫ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V))) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ (whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit X Y Z) W) V).inv ▷ (assoc (X ⊗ (Y ⊗ Z)) W V ≫ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V))) ⊗≫
          ((assocInv X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (((assocNatFirst (assoc X Y Z) W V).hom ≫ (assocNatFirst (assoc X Y Z) W V).inv) ▷ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V))) ⊗≫ (whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit X Y Z) W) V).hom ▷ (assoc (X ⊗ (Y ⊗ Z)) W V ≫ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V))) ⊗≫ 𝟙 _ := by
          rw [Iso.inv_hom_id, whiskerLeft_id]; bicategory
      _ = 𝟙 _ ⊗≫ ((whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit X Y Z) W) V).inv ≫ (whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit X Y Z) W) V).hom) ▷ (assoc (X ⊗ (Y ⊗ Z)) W V ≫ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V))) ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id]; bicategory
      _ = _ := by
          rw [Iso.inv_hom_id, id_whiskerRight]; bicategory
  -- (4) the vertical mate of (3) IS the full mate of f4 along εQ, ηP: the same five cells (η_A₁, u₂, f4⁻¹, c₁, ε_A₂) in the same order
  have hA2 : (vmate (assocCounit (X ⊗ (Y ⊗ Z)) W V) (assocUnit ((X ⊗ Y) ⊗ Z) W V) (assocNatFirst (assocInv X Y Z) W V).symm).hom =
      (fullMate (compCounit₂ (whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit X Y Z) W) V) (assocCounit (X ⊗ (Y ⊗ Z)) W V)) (compUnit₂ (assocUnit ((X ⊗ Y) ⊗ Z) W V) (whiskerRightEquivUnit (assocUnit X Y Z) (W ⊗ V))) (assocNatFirst (assoc X Y Z) W V)).hom := by
    rw [vmate_hom, Iso.symm_inv, hNhom]
    simp only [fullMate, compUnit₂, compCounit₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Category.assoc, whiskerLeft_comp, comp_whiskerRight]
    bicategory
  -- (5) f4⁻¹ as the stub writes it
  have hΓ : (assocNatFirst (assoc X Y Z) W V).inv =
      assoc ((X ⊗ Y) ⊗ Z) W V ◁ (tensorIdRight (assoc X Y Z) W V).inv ≫ (assocNat (assoc X Y Z) (𝟙 W) (𝟙 V)).inv := by
    simp [assocNatFirst]
  -- (6) the demate law: `fullMate_whiskerLeft_demate` with the left triangle of Q = ((a ⊗ U) ⊗ U) ≫ A₂ (compUnit₂ of the letters' triangles)
  have tri₁ := whiskerRightEquiv_left_triangle _ _
    (whiskerRightEquiv_left_triangle _ _ (assocUnit_assocCounit_left X Y Z) W) V
  have hdm := fullMate_whiskerLeft_demate (compCounit₂ (whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit X Y Z) W) V) (assocCounit (X ⊗ (Y ⊗ Z)) W V)) (compUnit₂ (whiskerRightEquivUnit (whiskerRightEquivUnit (assocUnit X Y Z) W) V) (assocUnit (X ⊗ (Y ⊗ Z)) W V)) (compUnit₂ (assocUnit ((X ⊗ Y) ⊗ Z) W V) (whiskerRightEquivUnit (assocUnit X Y Z) (W ⊗ V)))
    (compUnit₂_left_triangle _ _ _ _ tri₁ (assocUnit_assocCounit_left (X ⊗ (Y ⊗ Z)) W V)) (assocNatFirst (assoc X Y Z) W V)
  -- (7) assembly: θ° ↦ the full mate, f4⁻¹ folded, `⊗≫` is `≫` here
  rw [← hA1, hA2, ← hΓ]
  calc _ = (assoc ((X ⊗ Y) ⊗ Z) W V ≫ (assoc X Y Z ⊗ₘ 𝟙 (W ⊗ V))) ◁ (fullMate (compCounit₂ (whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit X Y Z) W) V) (assocCounit (X ⊗ (Y ⊗ Z)) W V)) (compUnit₂ (assocUnit ((X ⊗ Y) ⊗ Z) W V) (whiskerRightEquivUnit (assocUnit X Y Z) (W ⊗ V))) (assocNatFirst (assoc X Y Z) W V)).hom ≫ (compUnit₂ (assocUnit ((X ⊗ Y) ⊗ Z) W V) (whiskerRightEquivUnit (assocUnit X Y Z) (W ⊗ V))).inv := by
        bicategory
    _ = (assocNatFirst (assoc X Y Z) W V).inv ▷ (assocInv (X ⊗ (Y ⊗ Z)) W V ≫ ((assocInv X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V)) ≫ (compUnit₂ (whiskerRightEquivUnit (whiskerRightEquivUnit (assocUnit X Y Z) W) V) (assocUnit (X ⊗ (Y ⊗ Z)) W V)).inv := hdm
    _ = _ := by
        bicategory

end Cattrace.MonoidalBicategory
