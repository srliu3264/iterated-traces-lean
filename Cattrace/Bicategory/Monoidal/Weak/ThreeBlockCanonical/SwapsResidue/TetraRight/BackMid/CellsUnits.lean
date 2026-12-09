import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.BackMid.TwoUnitsSlot

/-!
# The right tetrahedron T2 of (Σ), region B2: the two units of the normal form on the cells

DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) of `lem_three_block_cyclic_shift_compat_weak`), part
`TetraRight/BackMid/CellsUnits` of `tetraRight_back_mid` (G3 hand PX for G2's hand t2, 2026-12-02; text protocol).

* `tetraRightBackMid_two_units` (hypothesis `h5` of the assembly `back_mid_chain`): the last two cells of `tetraRightBackMidNF` — the cell
  `g ⊗ U_Y = a_{X',Bx,Y} ⊙ φ ⊙ a•_{Ex,Y',Y}` under `U_{Ez} ⊗ −` and the inverse tensorator — are the unit of `a_{X',Bx,Y}` under `U_{Ez} ⊗ −`,
  the unit of `a_{Ex,Y',Y}` under `U_{Ez} ⊗ −` and the tensorator `tensorLeftComp₃` of `rebracketPostB`; `pseudofunctor_two_units` at
  `tensorLeft Ez`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **The two units of the normal form under `U_{Ez} ⊗ −`** (hypothesis `h5` of `back_mid_chain`). -/
theorem tetraRightBackMid_two_units (X X' Y Y' Z Z' : B) :
    (tensorFun B).map₂ (a := ((Z' ⊗ Z), (X' ⊗ (X ⊗ Y')) ⊗ Y)) (b := ((Z' ⊗ Z), ((X' ⊗ X) ⊗ Y') ⊗ Y))
        (𝟙 (𝟙 (Z' ⊗ Z)) ×ₘ
          (Iso.refl (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≪⊗≫
            whiskerRightIso (assocUnit X' (X ⊗ Y') Y) (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≪⊗≫
            whiskerLeftIso (assoc X' (X ⊗ Y') Y ≫ assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y)) (assocUnit (X' ⊗ X) Y' Y) ≪⊗≫
            Iso.refl (assoc X' (X ⊗ Y') Y ≫ (assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ≫ assocInv (X' ⊗ X) Y' Y)).hom) ≫
      (tensorLeftComp₃ (Z' ⊗ Z) (assoc X' (X ⊗ Y') Y) (assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) (assocInv (X' ⊗ X) Y' Y)).inv =
      𝟙 _ ⊗≫ (whiskerLeftEquivUnit (Z' ⊗ Z) (assocUnit X' (X ⊗ Y') Y)).hom ▷ (𝟙 (Z' ⊗ Z) ⊗ₘ (assocInv X' X Y' ⊗ₘ 𝟙 Y)) ⊗≫
        ((𝟙 (Z' ⊗ Z) ⊗ₘ assoc X' (X ⊗ Y') Y) ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv X' (X ⊗ Y') Y) ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ (assocInv X' X Y' ⊗ₘ 𝟙 Y))) ◁
          (whiskerLeftEquivUnit (Z' ⊗ Z) (assocUnit (X' ⊗ X) Y' Y)).hom ⊗≫
        (𝟙 (Z' ⊗ Z) ⊗ₘ assoc X' (X ⊗ Y') Y) ◁
          ((tensorLeftComp₃ (Z' ⊗ Z) (assocInv X' (X ⊗ Y') Y) (assocInv X' X Y' ⊗ₘ 𝟙 Y) (assoc (X' ⊗ X) Y' Y)).hom ▷
            (𝟙 (Z' ⊗ Z) ⊗ₘ assocInv (X' ⊗ X) Y' Y)) ⊗≫ 𝟙 _ := by
  have h := pseudofunctor_two_units (tensorLeft (Z' ⊗ Z)) (k := assocInv X' X Y' ⊗ₘ 𝟙 Y) (assocUnit X' (X ⊗ Y') Y) (assocUnit (X' ⊗ X) Y' Y)
  dsimp only [tensorLeft_obj, tensorLeft_map, tensorLeft_map₂] at h
  simp only [tensorLeft_mapComp_eq, tensorLeft_mapId, Iso.symm_hom, Iso.symm_inv] at h
  have hθ : (Iso.refl (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≪⊗≫
        whiskerRightIso (assocUnit X' (X ⊗ Y') Y) (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≪⊗≫
        whiskerLeftIso (assoc X' (X ⊗ Y') Y ≫ assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y)) (assocUnit (X' ⊗ X) Y' Y) ≪⊗≫
        Iso.refl (assoc X' (X ⊗ Y') Y ≫ (assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ≫ assocInv (X' ⊗ X) Y' Y)).hom =
      (λ_ (assocInv X' X Y' ⊗ₘ 𝟙 Y)).inv ≫ (assocUnit X' (X ⊗ Y') Y).hom ▷ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫
        (α_ (assoc X' (X ⊗ Y') Y) (assocInv X' (X ⊗ Y') Y) (assocInv X' X Y' ⊗ₘ 𝟙 Y)).hom ≫
        assoc X' (X ⊗ Y') Y ◁ ((ρ_ (assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y))).inv ≫
          (assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y)) ◁ (assocUnit (X' ⊗ X) Y' Y).hom ≫
          (α_ (assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y)) (assoc (X' ⊗ X) Y' Y) (assocInv (X' ⊗ X) Y' Y)).inv ≫
          (α_ (assocInv X' (X ⊗ Y') Y) (assocInv X' X Y' ⊗ₘ 𝟙 Y) (assoc (X' ⊗ X) Y' Y)).hom ▷ assocInv (X' ⊗ X) Y' Y) := by
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
    bicategory
  rw [hθ]
  refine Eq.trans ?_ (h.trans ?_)
  · simp only [tensorLeftComp₃, Iso.trans_inv, whiskerLeftIso_inv]
    rfl
  · simp only [whiskerLeftEquivUnit, tensorLeftComp₃, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom,
      Iso.prod_hom, Iso.refl_hom]
    bicategory

end Cattrace.BraidedMonoidalBicategory
