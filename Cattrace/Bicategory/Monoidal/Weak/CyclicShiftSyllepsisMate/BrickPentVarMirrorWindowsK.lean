import Cattrace.Bicategory.Monoidal.Weak.PentVarOneMirrorBridge
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentVarPentagonInvPair
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles

/-!
# Pentagon windows of the right strand, kit: `pentVar₁Mirror⁻¹` behind a unit, a zigzag of `X ⊗ a`, `pentVar₂Mirror` unfolded

Generic kit of the MIRROR frame junction JT-2ᵐ, `bJunctionMirror₂` (node `lem_cyclic_shift_braiding_syllepsis_compat_mirror`; G1 hand LA2,
2026-12-02). A frame junction compares two chains of cells on one word; the move engine rewrites a WINDOW of consecutive cells by an equation
of `⊗≫`-blocks on the window's own letters. Three such equations, generic in the objects:

* `unit_pentVar₁Mirror_inv_eq_unit_pentagonator_inv_counit X Y Z W` — on the two letters `(a•_{X,Y,Z} ⊗ W) ⊙ a_{X⊗Y,Z,W}`, with target
  `a_{X,Y⊗Z,W} ⊙ (X ⊗ a_{Y,Z,W}) ⊙ a•_{X,Y,Z⊗W}`: the unit of `a_{X,Y⊗Z,W}` in front and `(pentVar₁Mirror X Y Z W)⁻¹` behind the new `a`
  (the form of the paths of the mirror head) equal the unit of `a_{X,Y,Z⊗W}` behind, `π⁻¹_{X,Y,Z,W}`, and the cell
  `(whiskerRightEquivUnit ((assocCounit X Y Z).symm) W)⁻¹` removing `(a• ⊗ W) ⊙ (a ⊗ W)` (cells 1–3 of `strandRSlideAssocInv`). Both are
  `(pentVar₁ X Y Z W).hom`: the first by G3 hand PX's bridge (A₁) `pentVar₁_eq_pentVar₁Mirror_bridge` (PentVarOneMirrorBridge), the second
  by `pentVar₁_hom` (PentVarPentagonInvPair) and `whiskerRightEquivUnit_symm_eq` (FullMateDemate). The inverse of
  `pentagonator_counitInv_unitInv_eq_pentVar₁Mirror_unitInv` (BrickPentVarOneMirrorWindow) in the slide cell's texts.
* `whiskerLeft_assoc_unit_unitOfCounit_window X Y Z W` — the left triangle of `X ⊗ a ⊣ X ⊗ a•` as a window, in the texts of `pentVar₂Mirror_hom_weak` and of
  `strandRSlideNWinRight`: on the letter `X ⊗ a_{Y,Z,W}`, the unit `whiskerLeftEquivUnit X (assocUnit Y Z W)` in front and the cell
  `(whiskerLeftEquivUnit X ((assocCounit Y Z W).symm))⁻¹` (equal to the counit `whiskerLeftEquivCounit X (assocCounit Y Z W)`) behind
  compose to the identity (`whiskerLeftEquiv_assocUnit_assocCounit_left_id`, AssocEquivTriangles).
* `pentVar₂Mirror_hom_pentRev X Y Z W` — `pentVar₂Mirror` by its definition (`varTgtLast`, `varSrcFirst` of `pentRev⁻¹`): the unit of
  `a_{X,Y,Z⊗W}` in front, `(pentRev X Y Z W)⁻¹` behind the new `a`, the counit of `a_{X,Y,Z} ⊗ U_W` at the end. Definitional; the glue is
  `bicategory`.

No coherence theorem. Binder `[MonoidalBicategoryWeak B]`; namespace `Cattrace.MonoidalBicategory`.
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory
namespace Cattrace.MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **`pentVar₁Mirror⁻¹` behind a unit.** On `(a•_{X,Y,Z} ⊗ W) ⊙ a_{X⊗Y,Z,W}`: the unit of `a_{X,Y⊗Z,W}` in front and
`(pentVar₁Mirror X Y Z W)⁻¹` equal the unit of `a_{X,Y,Z⊗W}` behind, `π⁻¹`, and `(whiskerRightEquivUnit ((assocCounit X Y Z).symm) W)⁻¹`;
both are `(pentVar₁ X Y Z W).hom`. -/
theorem unit_pentVar₁Mirror_inv_eq_unit_pentagonator_inv_counit (X Y Z W : B) :
    𝟙 ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ⊗≫
        (assocUnit X (Y ⊗ Z) W).hom ▷ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ⊗≫
        (assoc X (Y ⊗ Z) W) ◁ ((pentVar₁Mirror X Y Z W).inv) ⊗≫
        𝟙 (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) =
    𝟙 ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ⊗≫
        ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ◁ ((assocUnit X Y (Z ⊗ W)).hom) ⊗≫
        ((assocInv X Y Z ⊗ₘ 𝟙 W)) ◁ ((pentagonator X Y Z W).inv ▷ (assocInv X Y (Z ⊗ W))) ⊗≫
        (whiskerRightEquivUnit ((assocCounit X Y Z).symm) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) ⊗≫
        𝟙 (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) := by
  have hL : (pentVar₁ X Y Z W).hom =
      𝟙 ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ⊗≫
          (assocUnit X (Y ⊗ Z) W).hom ▷ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ⊗≫
          (assoc X (Y ⊗ Z) W) ◁ ((pentVar₁Mirror X Y Z W).inv) ⊗≫
          𝟙 (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) := by
    rw [pentVar₁_eq_pentVar₁Mirror_bridge X Y Z W]
    simp only [varSrcFirst, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  have hR : (pentVar₁ X Y Z W).hom =
      𝟙 ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ⊗≫
          ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ◁ ((assocUnit X Y (Z ⊗ W)).hom) ⊗≫
          ((assocInv X Y Z ⊗ₘ 𝟙 W)) ◁ ((pentagonator X Y Z W).inv ▷ (assocInv X Y (Z ⊗ W))) ⊗≫
          (whiskerRightEquivUnit ((assocCounit X Y Z).symm) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) ⊗≫
          𝟙 (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) := by
    rw [whiskerRightEquivUnit_symm_eq (assocCounit X Y Z) W, Iso.symm_inv, pentVar₁_hom X Y Z W]
    bicategory
  exact hL.symm.trans hR

/-- The left triangle of `X ⊗ a ⊣ X ⊗ a•` as a window: on the letter `X ⊗ a_{Y,Z,W}`, the unit `whiskerLeftEquivUnit X (assocUnit Y Z W)`
in front and `(whiskerLeftEquivUnit X ((assocCounit Y Z W).symm))⁻¹` behind compose to the identity. -/
theorem whiskerLeft_assoc_unit_unitOfCounit_window (X Y Z W : B) :
    𝟙 ((𝟙 X ⊗ₘ assoc Y Z W)) ⊗≫
        (whiskerLeftEquivUnit X (assocUnit Y Z W)).hom ▷ ((𝟙 X ⊗ₘ assoc Y Z W)) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W)) ◁ ((whiskerLeftEquivUnit X ((assocCounit Y Z W).symm)).inv) ⊗≫
        𝟙 ((𝟙 X ⊗ₘ assoc Y Z W)) =
      𝟙 ((𝟙 X ⊗ₘ assoc Y Z W)) := by
  have h : whiskerLeftEquivUnit X ((assocCounit Y Z W).symm) = (whiskerLeftEquivCounit X (assocCounit Y Z W)).symm := by
    ext
    simp [whiskerLeftEquivUnit, whiskerLeftEquivCounit]
  rw [h, Iso.symm_inv]
  calc _ = (λ_ (𝟙 X ⊗ₘ assoc Y Z W)).inv ≫ (whiskerLeftEquivUnit X (assocUnit Y Z W)).hom ▷ (𝟙 X ⊗ₘ assoc Y Z W) ≫
        (α_ (𝟙 X ⊗ₘ assoc Y Z W) (𝟙 X ⊗ₘ assocInv Y Z W) (𝟙 X ⊗ₘ assoc Y Z W)).hom ≫
        (𝟙 X ⊗ₘ assoc Y Z W) ◁ (whiskerLeftEquivCounit X (assocCounit Y Z W)).hom ≫ (ρ_ (𝟙 X ⊗ₘ assoc Y Z W)).hom := by bicategory
    _ = _ := whiskerLeftEquiv_assocUnit_assocCounit_left_id X Y Z W

/-- `pentVar₂Mirror` by its definition: the unit of `a_{X,Y,Z⊗W}` in front, `(pentRev X Y Z W)⁻¹` behind the new `a`, the counit of
`a_{X,Y,Z} ⊗ U_W` at the end. -/
theorem pentVar₂Mirror_hom_pentRev (X Y Z W : B) :
    (pentVar₂Mirror X Y Z W).hom =
      𝟙 (assocInv (X ⊗ Y) Z W ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) ⊗≫
          (assocUnit X Y (Z ⊗ W)).hom ▷ (assocInv (X ⊗ Y) Z W ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) ⊗≫
          (assoc X Y (Z ⊗ W)) ◁ ((pentRev X Y Z W).inv ▷ ((assoc X Y Z ⊗ₘ 𝟙 W))) ⊗≫
          (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).hom) ⊗≫
          𝟙 (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W) := by
  simp only [pentVar₂Mirror, varTgtLast, varSrcFirst, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  bicategory

end Cattrace.MonoidalBicategory
