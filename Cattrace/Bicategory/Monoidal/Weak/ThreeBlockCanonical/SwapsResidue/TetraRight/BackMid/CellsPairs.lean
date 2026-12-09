import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracket
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.PentPairs
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.BackMid.ShiftPentagonUnit
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.BackMid.RevVarOneUnits
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.BackMid.MateUnitPair
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.BackMid.AssemblyAux

/-!
# The right tetrahedron T2 of (Σ), region B2: the three pentagon pairs on the cells

DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) of `lem_three_block_cyclic_shift_compat_weak`), part
`TetraRight/BackMid/CellsPairs` of `tetraRight_back_mid` (G3 hand PX for G2's hand t2, 2026-12-02; text protocol).

The hypotheses `hFr`, `H2`, `H3` of the assembly `back_mid_chain` at the cells of `tetraRightBackMidCells` (letters `Bz = Z ⊗ X'`,
`Bx = X ⊗ Y'`, `Ez = Z' ⊗ Z`, `Ex = X' ⊗ X`, `ψ`, `f = a•_{Z',Z,X'}`):

* `tetraRightBackMid_frame`: `pentShiftRight Ez Ex Y' Y`, the frame cell (naturality of `a` at `(ψ, U_{Y'}, U_Y)` with the unit constraint),
  its inverse and `pentagonator Ez Ex Y' Y⁻¹` compose to the unit of `a_{Ex,Y',Y}` under `U_{Ez} ⊗ −` (pair `π(Ez,Ex,Y',Y)`);
* `tetraRightBackMid_pair_rev`: the units of `a` at `(Z', Bz ⊗ Bx, Y)` and of `a_{Bz,Bx,Y}` under `U_{Z'} ⊗ −`, `pentRev Z' Bz Bx Y` and
  `pentVar₁ Z' Bz Bx Y⁻¹` compose to the unit of `a` at `(Z' ⊗ Bz, Bx, Y)` (pair `π(Z',Bz,Bx,Y)`; cites `pentPairRevVar₁_eq` through
  `pentPairRevVar₁_units_eq`);
* `tetraRightBackMid_pair_var`: that unit, the naturality cells of `a•` and `a` at `(f, U_{Bx}, U_Y)` with the unit constraint,
  `pentVar₂ Ez X' Bx Y⁻¹` and `pentagonator Ez X' Bx Y⁻¹` compose to the unit of `a_{X',Bx,Y}` under `U_{Ez} ⊗ −` (pair `π(Ez,X',Bx,Y)`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **The pair `π(Ez,Ex,Y',Y)` with the frame cells** (hypothesis `hFr` of `back_mid_chain`). -/
theorem tetraRightBackMid_frame (X X' Y Y' Z Z' : B) :
    (𝟙 _ ⊗≫ (((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 Y) ◁ (pentShiftRight (Z' ⊗ Z) (X' ⊗ X) Y' Y).hom ⊗≫
          ((assocNat (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) (𝟙 Y') (𝟙 Y)).hom ≫ assoc (Z' ⊗ ((Z ⊗ X') ⊗ X)) Y' Y ◁ (tensorIdRight (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) Y' Y).hom) ▷
            (assoc (Z' ⊗ Z) (X' ⊗ X) (Y' ⊗ Y) ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv (X' ⊗ X) Y' Y)) ⊗≫ 𝟙 _ :
        ((((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 Y) ≫ (assoc (Z' ⊗ Z) (X' ⊗ X) Y' ⊗ₘ 𝟙 Y)) ≫ assoc (Z' ⊗ Z) ((X' ⊗ X) ⊗ Y') Y ⟶
          assoc (Z' ⊗ ((Z ⊗ X') ⊗ X)) Y' Y ≫ ((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 (Y' ⊗ Y)) ≫ assoc (Z' ⊗ Z) (X' ⊗ X) (Y' ⊗ Y) ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv (X' ⊗ X) Y' Y)) ≫
      (𝟙 _ ⊗≫
          (assoc (Z' ⊗ ((Z ⊗ X') ⊗ X)) Y' Y ◁ (tensorIdRight (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) Y' Y).inv ≫ (assocNat (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) (𝟙 Y') (𝟙 Y)).inv) ▷
            (assoc (Z' ⊗ Z) (X' ⊗ X) (Y' ⊗ Y) ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv (X' ⊗ X) Y' Y)) ⊗≫
          (((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 Y) ◁ ((pentagonator (Z' ⊗ Z) (X' ⊗ X) Y' Y).inv ▷ (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv (X' ⊗ X) Y' Y)) ⊗≫ 𝟙 _ :
        assoc (Z' ⊗ ((Z ⊗ X') ⊗ X)) Y' Y ≫ ((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 (Y' ⊗ Y)) ≫ assoc (Z' ⊗ Z) (X' ⊗ X) (Y' ⊗ Y) ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv (X' ⊗ X) Y' Y) ⟶
          ((((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 Y) ≫ (assoc (Z' ⊗ Z) (X' ⊗ X) Y' ⊗ₘ 𝟙 Y)) ≫ assoc (Z' ⊗ Z) ((X' ⊗ X) ⊗ Y') Y ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ assoc (X' ⊗ X) Y' Y) ≫
            (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv (X' ⊗ X) Y' Y)) =
      𝟙 _ ⊗≫ (((((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 Y) ≫ (assoc (Z' ⊗ Z) (X' ⊗ X) Y' ⊗ₘ 𝟙 Y)) ≫ assoc (Z' ⊗ Z) ((X' ⊗ X) ⊗ Y') Y) ◁
        (whiskerLeftEquivUnit (Z' ⊗ Z) (assocUnit (X' ⊗ X) Y' Y)).hom ⊗≫ 𝟙 _ := by
  have hT : ((assocNat (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) (𝟙 Y') (𝟙 Y)).hom ≫ assoc (Z' ⊗ ((Z ⊗ X') ⊗ X)) Y' Y ◁ (tensorIdRight (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) Y' Y).hom) ≫
      (assoc (Z' ⊗ ((Z ⊗ X') ⊗ X)) Y' Y ◁ (tensorIdRight (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) Y' Y).inv ≫ (assocNat (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) (𝟙 Y') (𝟙 Y)).inv) = 𝟙 _ := by
    simp only [Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id]
  have hP1 := pentShiftRight_pentagonator_inv_eq_unit (Z' ⊗ Z) (X' ⊗ X) Y' Y
  calc _ = 𝟙 _ ⊗≫ (((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 Y) ◁ (pentShiftRight (Z' ⊗ Z) (X' ⊗ X) Y' Y).hom ⊗≫
          (((assocNat (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) (𝟙 Y') (𝟙 Y)).hom ≫ assoc (Z' ⊗ ((Z ⊗ X') ⊗ X)) Y' Y ◁ (tensorIdRight (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) Y' Y).hom) ≫
            (assoc (Z' ⊗ ((Z ⊗ X') ⊗ X)) Y' Y ◁ (tensorIdRight (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) Y' Y).inv ≫ (assocNat (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) (𝟙 Y') (𝟙 Y)).inv)) ▷
            (assoc (Z' ⊗ Z) (X' ⊗ X) (Y' ⊗ Y) ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv (X' ⊗ X) Y' Y)) ⊗≫
          (((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 Y) ◁ ((pentagonator (Z' ⊗ Z) (X' ⊗ X) Y' Y).inv ▷ (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv (X' ⊗ X) Y' Y)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 Y) ◁
          (𝟙 _ ⊗≫ (pentShiftRight (Z' ⊗ Z) (X' ⊗ X) Y' Y).hom ⊗≫ (pentagonator (Z' ⊗ Z) (X' ⊗ X) Y' Y).inv ▷ (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv (X' ⊗ X) Y' Y) ⊗≫ 𝟙 _ :
            (assoc (Z' ⊗ Z) (X' ⊗ X) Y' ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ Z) ((X' ⊗ X) ⊗ Y') Y ⟶
              ((assoc (Z' ⊗ Z) (X' ⊗ X) Y' ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ Z) ((X' ⊗ X) ⊗ Y') Y ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ assoc (X' ⊗ X) Y' Y)) ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv (X' ⊗ X) Y' Y)) ⊗≫ 𝟙 _ := by
        rw [hT]; bicategory
    _ = _ := by
        rw [hP1]; bicategory

/-- **The pair `π(Z',Bz,Bx,Y)` behind its two units** (hypothesis `H2` of `back_mid_chain`). -/
theorem tetraRightBackMid_pair_rev (X X' Y Y' Z Z' : B) :
    (𝟙 _ ⊗≫
        (𝟙 _ ⊗≫ (assocUnit Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) Y).hom ⊗≫
            assoc Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) Y ◁ ((whiskerLeftEquivUnit Z' (assocUnit (Z ⊗ X') (X ⊗ Y') Y)).hom ▷ assocInv Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) Y) ⊗≫ 𝟙 _ :
          𝟙 ((Z' ⊗ ((Z ⊗ X') ⊗ (X ⊗ Y'))) ⊗ Y) ⟶
            assoc Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) Y ≫ (𝟙 Z' ⊗ₘ assoc (Z ⊗ X') (X ⊗ Y') Y) ≫ (𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') (X ⊗ Y') Y) ≫ assocInv Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) Y) ▷
          (assocInv Z' (Z ⊗ X') (X ⊗ Y') ⊗ₘ 𝟙 Y) ⊗≫
        (assoc Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) Y ≫ (𝟙 Z' ⊗ₘ assoc (Z ⊗ X') (X ⊗ Y') Y)) ◁ (pentRev Z' (Z ⊗ X') (X ⊗ Y') Y).hom ⊗≫
        (pentVar₁ Z' (Z ⊗ X') (X ⊗ Y') Y).inv ▷ assocInv (Z' ⊗ (Z ⊗ X')) (X ⊗ Y') Y ⊗≫ 𝟙 _ :
      (assocInv Z' (Z ⊗ X') (X ⊗ Y') ⊗ₘ 𝟙 Y) ⟶ (assocInv Z' (Z ⊗ X') (X ⊗ Y') ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ (Z ⊗ X')) (X ⊗ Y') Y ≫ assocInv (Z' ⊗ (Z ⊗ X')) (X ⊗ Y') Y) =
      𝟙 _ ⊗≫ (assocInv Z' (Z ⊗ X') (X ⊗ Y') ⊗ₘ 𝟙 Y) ◁ (assocUnit (Z' ⊗ (Z ⊗ X')) (X ⊗ Y') Y).hom ⊗≫ 𝟙 _ := by
  have h := pentPairRevVar₁_units_eq Z' (Z ⊗ X') (X ⊗ Y') Y
  simp only [pentPairRevVar₁, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom] at h
  exact Eq.trans (by bicategory) (h.trans (by bicategory))

/-- **The pair `π(Ez,X',Bx,Y)` behind the unit of `a` at `(Z' ⊗ Bz, Bx, Y)`** (hypothesis `H3` of `back_mid_chain`). -/
theorem tetraRightBackMid_pair_var (X X' Y Y' Z Z' : B) :
    (𝟙 _ ⊗≫
        (assocUnit (Z' ⊗ (Z ⊗ X')) (X ⊗ Y') Y).hom ▷
          (((assocInv Z' Z X' ⊗ₘ 𝟙 (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ (assoc (Z' ⊗ Z) X' (X ⊗ Y') ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) Y) ⊗≫
        assoc (Z' ⊗ (Z ⊗ X')) (X ⊗ Y') Y ◁
          (((assocInvNat (assocInv Z' Z X') (𝟙 (X ⊗ Y')) (𝟙 Y)).inv ≫ (tensorIdRight (assocInv Z' Z X') (X ⊗ Y') Y).hom ▷ assocInv ((Z' ⊗ Z) ⊗ X') (X ⊗ Y') Y) ▷
            ((assoc (Z' ⊗ Z) X' (X ⊗ Y') ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) Y)) ⊗≫
        (assoc (Z' ⊗ (Z ⊗ X')) (X ⊗ Y') Y ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 ((X ⊗ Y') ⊗ Y))) ◁ (pentVar₂ (Z' ⊗ Z) X' (X ⊗ Y') Y).inv ⊗≫
        (assoc (Z' ⊗ (Z ⊗ X')) (X ⊗ Y') Y ◁ (tensorIdRight (assocInv Z' Z X') (X ⊗ Y') Y).inv ≫ (assocNat (assocInv Z' Z X') (𝟙 (X ⊗ Y')) (𝟙 Y)).inv) ▷
          (assoc (Z' ⊗ Z) X' ((X ⊗ Y') ⊗ Y) ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv X' (X ⊗ Y') Y)) ⊗≫
        ((assocInv Z' Z X' ⊗ₘ 𝟙 (X ⊗ Y')) ⊗ₘ 𝟙 Y) ◁ ((pentagonator (Z' ⊗ Z) X' (X ⊗ Y') Y).inv ▷ (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv X' (X ⊗ Y') Y)) ⊗≫ 𝟙 _ :
      ((assocInv Z' Z X' ⊗ₘ 𝟙 (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ (assoc (Z' ⊗ Z) X' (X ⊗ Y') ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) Y ⟶
        ((assocInv Z' Z X' ⊗ₘ 𝟙 (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ (assoc (Z' ⊗ Z) X' (X ⊗ Y') ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) Y ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ assoc X' (X ⊗ Y') Y) ≫
          (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv X' (X ⊗ Y') Y)) =
      𝟙 _ ⊗≫ (((assocInv Z' Z X' ⊗ₘ 𝟙 (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ (assoc (Z' ⊗ Z) X' (X ⊗ Y') ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) Y) ◁
        (whiskerLeftEquivUnit (Z' ⊗ Z) (assocUnit X' (X ⊗ Y') Y)).hom ⊗≫ 𝟙 _ :=
  back_mid_pair_iso_transport (assocUnit (Z' ⊗ (Z ⊗ X')) (X ⊗ Y') Y).hom (assocInvNat (assocInv Z' Z X') (𝟙 (X ⊗ Y')) (𝟙 Y)).inv (tensorIdRight (assocInv Z' Z X') (X ⊗ Y') Y)
    (pentVar₂ (Z' ⊗ Z) X' (X ⊗ Y') Y).inv (assocNat (assocInv Z' Z X') (𝟙 (X ⊗ Y')) (𝟙 Y)).inv (pentagonator (Z' ⊗ Z) X' (X ⊗ Y') Y).inv
    (whiskerLeftEquivUnit (Z' ⊗ Z) (assocUnit X' (X ⊗ Y') Y)).hom
    (Eq.trans (by bicategory) ((congrArg (fun t => (𝟙 _ ⊗≫ t ⊗≫ 𝟙 _ :
      ((assocInv Z' Z X' ⊗ₘ 𝟙 (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ (assoc (Z' ⊗ Z) X' (X ⊗ Y') ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) Y ⟶
        ((assocInv Z' Z X' ⊗ₘ 𝟙 (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ (assoc (Z' ⊗ Z) X' (X ⊗ Y') ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) Y ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ assoc X' (X ⊗ Y') Y) ≫
          (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv X' (X ⊗ Y') Y)))
      (assocInvNat_pentVar₂_inv_pentagonator_inv_eq_unit (assocInv Z' Z X') (X ⊗ Y') Y)).trans (by bicategory)))

end Cattrace.BraidedMonoidalBicategory
