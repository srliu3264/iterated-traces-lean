import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f1a
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Jump
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Syllepsis
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTrianglesMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate

/-!
# The reversed pentagonator and its variations: round trips (generic bricks for the (γ) frame bricks)

Generic module for the Stage-2 frame bricks of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand RB, 2026-11-18, for CS's PB / DESIGN57.md
§7.5.D'''). The reversed pentagonator `π• = pentRev X Y Z W : (X ⊗ a•_{Y,Z,W}) ⊙ a•_{X,Y⊗Z,W} ⊙ (a•_{X,Y,Z} ⊗ W) ≅ a•_{X,Y,Z⊗W} ⊙ a•_{X⊗Y,Z,W}` has two
landed variations: `pentRevShift X Y Z W : a•_{X,Y⊗Z,W} ⊙ (a•_{X,Y,Z} ⊗ W) ≅ (X ⊗ a_{Y,Z,W}) ⊙ a•_{X,Y,Z⊗W} ⊙ a•_{X⊗Y,Z,W}` (NecklaceMoves: `π•` by (V1)
along `X ⊗ a•_{Y,Z,W} ⊣ X ⊗ a_{Y,Z,W}`) and `pentVar₃Mirror X Y Z W : a•_{X,Y⊗Z,W} ≅ (X ⊗ a_{Y,Z,W}) ⊙ a•_{X,Y,Z⊗W} ⊙ a•_{X⊗Y,Z,W} ⊙ (a_{X,Y,Z} ⊗ W)`
(CyclicShiftMirrorSyllepsisMate/Region6f1a: `pentRevShift` by (V3) along `a•_{X,Y,Z} ⊗ W ⊣ a_{X,Y,Z} ⊗ W`). This module states, under the weak binder:

* (private) the one `symm` bridge between the whiskered units and counits the library lacks publicly, `whiskerLeftEquivUnit X ε.symm =
  (whiskerLeftEquivCounit X ε).symm`; the other three are cited from FullMateDemate;
* the left triangles of the whiskered pairs `X ⊗ a•_{Y,Z,W} ⊣ X ⊗ a_{Y,Z,W}` and `a•_{X,Y,Z} ⊗ W ⊣ a_{X,Y,Z} ⊗ W` in the chain's spelling (unit
  `(whiskerLeftEquivCounit X ε^a)⁻¹`, counit `(whiskerLeftEquivUnit X η^a)⁻¹`, and the right-whiskered twins);
* the two Jump round trips: `pentRevShift_whiskerLeft_cancel` ((V1): `(X ⊗ a•) ◁ pentRevShift`, closed by the counit of the pair, is `π•`) and
  `pentVar₃Mirror_whiskerRight_cancel` ((V3): `pentVar₃Mirror ▷ (a• ⊗ W)`, closed by the counit `(a ⊗ W) ⊙ (a• ⊗ W) → 𝟙`, is `pentRevShift`);
* `pentRev_eq_pentVar₃Mirror_closed`: `π•` is `pentVar₃Mirror` whiskered by its two consumed letters and closed by the two counits — the form in which
  a bare `π•` of a chain, followed by the cancellations of its target letters, is traded for the frame cell `pentVar₃Mirror`;
* `pentVar₃Mirror_hom_eq` / `pentVar₃Mirror_inv_eq`: the hom and inv of `pentVar₃Mirror` unfolded to the chain's atoms (`π•`, the two whiskered units).

Binder `[MonoidalBicategoryWeak B]` throughout (as `pentVar₃Mirror`); namespaces `Cattrace.MonoidalBicategory` (the generic facts) and
`Cattrace.BraidedMonoidalBicategory` (the facts about `pentVar₃Mirror`, which lives there).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section SymmBridges

/-- `whiskerLeftEquivUnit` at an inverted counit is the inverted whiskered counit — the one of the four `symm` bridges the library has only as a
private lemma (AssocNatLastDemateWeak's `whiskerLeftEquivUnit_symm_eq_mirror_g4`); the other three are FullMateDemate's `whiskerLeftEquivCounit_symm_eq`,
`whiskerRightEquivCounit_symm_eq`, `whiskerRightEquivUnit_symm_eq`. Private here as there (rule 5). -/
private theorem whiskerLeftEquivUnit_symm_counit_weak (X : B) {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (ε : s' ≫ s ≅ 𝟙 Z) :
    whiskerLeftEquivUnit X ε.symm = (whiskerLeftEquivCounit X ε).symm := by
  ext; simp [whiskerLeftEquivCounit, whiskerLeftEquivUnit]

end SymmBridges

section WhiskeredTriangles

/-- The left triangle of `X ⊗ a•_{Y,Z,W} ⊣ X ⊗ a_{Y,Z,W}` with unit `(whiskerLeftEquivCounit X ε^a)⁻¹` and counit `(whiskerLeftEquivUnit X η^a)⁻¹`
(`whiskerLeftEquiv_left_triangle` on the left triangle of `a• ⊣ a`, `assocUnit_assocCounit_left_mirror`). -/
theorem whiskerLeftEquiv_assocInv_left_triangle (X Y Z W : B) :
    (whiskerLeftEquivCounit X (assocCounit Y Z W)).inv ▷ (𝟙 X ⊗ₘ assocInv Y Z W) ≫ (α_ _ _ _).hom ≫
        (𝟙 X ⊗ₘ assocInv Y Z W) ◁ (whiskerLeftEquivUnit X (assocUnit Y Z W)).inv =
      (λ_ (𝟙 X ⊗ₘ assocInv Y Z W)).hom ≫ (ρ_ (𝟙 X ⊗ₘ assocInv Y Z W)).inv := by
  have h := whiskerLeftEquiv_left_triangle X (assocCounit Y Z W).symm (assocUnit Y Z W).symm
    (assocUnit_assocCounit_left_mirror W Z Y)
  rwa [whiskerLeftEquivUnit_symm_counit_weak, whiskerLeftEquivCounit_symm_eq, Iso.symm_hom, Iso.symm_hom] at h

/-- The left triangle of `a•_{X,Y,Z} ⊗ W ⊣ a_{X,Y,Z} ⊗ W` with unit `(whiskerRightEquivCounit ε^a W)⁻¹` and counit `(whiskerRightEquivUnit η^a W)⁻¹`. -/
theorem whiskerRightEquiv_assocInv_left_triangle (X Y Z W : B) :
    (whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        (assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivUnit (assocUnit X Y Z) W).inv =
      (λ_ (assocInv X Y Z ⊗ₘ 𝟙 W)).hom ≫ (ρ_ (assocInv X Y Z ⊗ₘ 𝟙 W)).inv := by
  have h := whiskerRightEquiv_left_triangle (assocCounit X Y Z).symm (assocUnit X Y Z).symm
    (assocUnit_assocCounit_left_mirror Z Y X) W
  rwa [whiskerRightEquivUnit_symm_eq, whiskerRightEquivCounit_symm_eq, Iso.symm_hom, Iso.symm_hom] at h

end WhiskeredTriangles

end Cattrace.MonoidalBicategory

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `pentVar₃Mirror` is `pentRevShift` by (V3) along `a•_{X,Y,Z} ⊗ W ⊣ a_{X,Y,Z} ⊗ W` (by definition). -/
theorem pentVar₃Mirror_eq_pentRevShift (X Y Z W : B) :
    pentVar₃Mirror X Y Z W =
      varSrcLast (whiskerRightEquivCounit (assocCounit X Y Z) W).symm (pentRevShift X Y Z W) ≪⊗≫ Iso.refl _ := rfl

/-- **(V1) round trip**: `(X ⊗ a•_{Y,Z,W}) ◁ pentRevShift`, the pair `(X ⊗ a•) ⊙ (X ⊗ a)` cancelled by `whiskerLeftEquivCounit X ε^a`, is `π•`
(Jump's `varSrcFirst_whiskerLeft_cancel`). -/
theorem pentRevShift_whiskerLeft_cancel (X Y Z W : B) :
    (𝟙 X ⊗ₘ assocInv Y Z W) ◁ (pentRevShift X Y Z W).hom ≫ (α_ _ _ _).inv ≫
        (whiskerLeftEquivCounit X (assocCounit Y Z W)).hom ▷ (assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W) ≫ (λ_ _).hom =
      (pentRev X Y Z W).hom := by
  have h := varSrcFirst_whiskerLeft_cancel (whiskerLeftEquivCounit X (assocCounit Y Z W)).symm
    (whiskerLeftEquivUnit X (assocUnit Y Z W)).symm (whiskerLeftEquiv_assocInv_left_triangle X Y Z W) (pentRev X Y Z W)
  simp only [pentRevShift]
  simpa only [Iso.symm_inv] using h

/-- **(V3) round trip**: `pentVar₃Mirror ▷ (a•_{X,Y,Z} ⊗ W)`, the pair `(a ⊗ W) ⊙ (a• ⊗ W)` cancelled by `(whiskerRightEquivUnit η^a W)⁻¹`, is
`pentRevShift` (Jump's `varSrcLast_whiskerRight_cancel`). -/
theorem pentVar₃Mirror_whiskerRight_cancel (X Y Z W : B) :
    (pentVar₃Mirror X Y Z W).hom ▷ (assocInv X Y Z ⊗ₘ 𝟙 W) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W) ◁ (whiskerRightEquivUnit (assocUnit X Y Z) W).inv ⊗≫ 𝟙 _ =
      (pentRevShift X Y Z W).hom := by
  have h := varSrcLast_whiskerRight_cancel (whiskerRightEquivCounit (assocCounit X Y Z) W).symm
    (whiskerRightEquivUnit (assocUnit X Y Z) W).symm (whiskerRightEquiv_assocInv_left_triangle X Y Z W) (pentRevShift X Y Z W)
  simp only [Iso.symm_hom] at h
  rw [← h, pentVar₃Mirror_eq_pentRevShift]
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom]
  bicategory

/-- **`π•` traded for the frame cell**: `π• = (X ⊗ a•) ◁ pentVar₃Mirror ▷ (a• ⊗ W)`, closed by `(whiskerRightEquivUnit η^a W)⁻¹` on
`(a ⊗ W) ⊙ (a• ⊗ W)` and by `whiskerLeftEquivCounit X ε^a` on `(X ⊗ a•) ⊙ (X ⊗ a)` (the two round trips). -/
theorem pentRev_eq_pentVar₃Mirror_closed (X Y Z W : B) :
    (pentRev X Y Z W).hom =
      𝟙 _ ⊗≫ (𝟙 X ⊗ₘ assocInv Y Z W) ◁ ((pentVar₃Mirror X Y Z W).hom ▷ (assocInv X Y Z ⊗ₘ 𝟙 W)) ⊗≫
        (𝟙 X ⊗ₘ assocInv Y Z W) ◁ (((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W) ◁
          (whiskerRightEquivUnit (assocUnit X Y Z) W).inv) ⊗≫
        (whiskerLeftEquivCounit X (assocCounit Y Z W)).hom ▷ (assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W) ⊗≫ 𝟙 _ := by
  rw [← pentRevShift_whiskerLeft_cancel, ← pentVar₃Mirror_whiskerRight_cancel]
  bicategory

/-- `pentVar₃Mirror` unfolded to the chain's atoms: `a• ◁ (whiskerRightEquivCounit ε^a W)⁻¹`, `(whiskerLeftEquivUnit X η^a) ▷ _ ▷ (a ⊗ W)`,
`(X ⊗ a) ◁ π• ▷ (a ⊗ W)`. -/
theorem pentVar₃Mirror_hom_eq (X Y Z W : B) :
    (pentVar₃Mirror X Y Z W).hom =
      𝟙 _ ⊗≫ assocInv X (Y ⊗ Z) W ◁ (whiskerRightEquivCounit (assocCounit X Y Z) W).inv ⊗≫
        ((whiskerLeftEquivUnit X (assocUnit Y Z W)).hom ▷ (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W))) ▷ (assoc X Y Z ⊗ₘ 𝟙 W) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ◁ (pentRev X Y Z W).hom) ▷ (assoc X Y Z ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ := by
  simp only [pentVar₃Mirror, varSrcLast, varSrcFirst, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The inverse of `pentVar₃Mirror` unfolded. -/
theorem pentVar₃Mirror_inv_eq (X Y Z W : B) :
    (pentVar₃Mirror X Y Z W).inv =
      𝟙 _ ⊗≫ ((𝟙 X ⊗ₘ assoc Y Z W) ◁ (pentRev X Y Z W).inv) ▷ (assoc X Y Z ⊗ₘ 𝟙 W) ⊗≫
        ((whiskerLeftEquivUnit X (assocUnit Y Z W)).inv ▷ (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W))) ▷ (assoc X Y Z ⊗ₘ 𝟙 W) ⊗≫
        assocInv X (Y ⊗ Z) W ◁ (whiskerRightEquivCounit (assocCounit X Y Z) W).hom ⊗≫ 𝟙 _ := by
  simp only [pentVar₃Mirror, varSrcLast, varSrcFirst, bicategoricalIsoComp, Iso.trans_inv, Iso.refl_inv, Iso.symm_inv,
    Iso.symm_symm_eq, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

end Cattrace.BraidedMonoidalBicategory
