import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.PentPairs

/-!
# The right tetrahedron T2 of (Σ), region B2: the pair `π(Z',Bz,Bx,Y)` behind its two units

DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) of `lem_three_block_cyclic_shift_compat_weak`), part
`TetraRight/BackMid/RevVarOneUnits` of `tetraRight_back_mid` (G3 hand PX for G2's hand t2, 2026-12-02; text protocol).

In the cells between the two braidings the pair `pentRev`, `pentVar₁⁻¹` at `(Z', Bz, Bx, Y)` stands behind the unit of `a` at
`(Z', Bz ⊗ Bx, Y)` and the unit of `a` at `(Bz, Bx, Y)` under `U_{Z'} ⊗ −` (the fourth and sixth cells of `tetraRightBackMidCells`). The
brick `pentPairRevVar₁_eq` (`TetraRight/PentPairs`, cited, not restated) says that the pair is the zigzag of these two units inverted and
the unit of `a` at `(Z' ⊗ Bz, Bx, Y)`; so the two units and the pair compose to that one unit:

* `pentPairRevVar₁_units_eq` (four free letters, `[MonoidalBicategoryWeak B]`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] (X Y Z W : B)

/-- The unit of `a` at `(X, Y ⊗ Z, W)`, the unit of `a` at `(Y, Z, W)` under `U_X ⊗ −`, then the pair `pentRev`, `pentVar₁⁻¹`
(`pentPairRevVar₁ X Y Z W`), is the unit of `a` at `(X ⊗ Y, Z, W)` behind `a•_{X,Y,Z} ⊗ U_W`. -/
theorem pentPairRevVar₁_units_eq :
    (𝟙 _ ⊗≫ (assocUnit X (Y ⊗ Z) W).hom ▷ (assocInv X Y Z ⊗ₘ 𝟙 W) ⊗≫
        assoc X (Y ⊗ Z) W ◁
          ((whiskerLeftEquivUnit X (assocUnit Y Z W)).hom ▷ (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W))) ⊗≫
        (pentPairRevVar₁ X Y Z W).hom ⊗≫ 𝟙 _ :
      (assocInv X Y Z ⊗ₘ 𝟙 W) ⟶ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W ≫ assocInv (X ⊗ Y) Z W) =
      𝟙 _ ⊗≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (assocUnit (X ⊗ Y) Z W).hom ⊗≫ 𝟙 _ := by
  rw [pentPairRevVar₁_eq]
  simp only [pentPairRevVar₁Zigzag, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ (assocUnit X (Y ⊗ Z) W).hom ▷ (assocInv X Y Z ⊗ₘ 𝟙 W) ⊗≫
          assoc X (Y ⊗ Z) W ◁
            (((whiskerLeftEquivUnit X (assocUnit Y Z W)).hom ≫ (whiskerLeftEquivUnit X (assocUnit Y Z W)).inv) ▷
              (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W))) ⊗≫
          (assocUnit X (Y ⊗ Z) W).inv ▷ (assocInv X Y Z ⊗ₘ 𝟙 W) ⊗≫
          (assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (assocUnit (X ⊗ Y) Z W).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((assocUnit X (Y ⊗ Z) W).hom ≫ (assocUnit X (Y ⊗ Z) W).inv) ▷ (assocInv X Y Z ⊗ₘ 𝟙 W) ⊗≫
          (assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (assocUnit (X ⊗ Y) Z W).hom ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; bicategory
    _ = _ := by
        rw [Iso.hom_inv_id]; bicategory

end Cattrace.MonoidalBicategory
