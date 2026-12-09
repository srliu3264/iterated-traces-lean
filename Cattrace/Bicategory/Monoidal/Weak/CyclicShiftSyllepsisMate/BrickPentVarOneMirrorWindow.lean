import Cattrace.Bicategory.Monoidal.Weak.PentVarOneMirrorBridge

/-!
# A pentagon window of the right strand: `π` between an inverse counit and an inverse unit is `pentVar₁Mirror` followed by an inverse unit

Generic window brick of the MIRROR frame junction JT-1ᵐ, `bJunctionMirror₁` (node `lem_cyclic_shift_braiding_syllepsis_compat_mirror`; G1 hand
LA2, 2026-12-02): the right-strand twin of `pentRev_unit_counit_eq_pentVar₁_counit` (BrickPentVarOneRevWindow) under BB's dictionary
(`pentRev ↦ pentagonator`, `pentVar₁ ↦ pentVar₁Mirror`, units ↦ inverse counits, counits ↦ inverse units; objects reversed — the statement
here is written in its own variables). On the three letters `a_{X,Y⊗Z,W} ⊙ (X ⊗ a_{Y,Z,W}) ⊙ a•_{X,Y,Z⊗W}`, with target
`(a•_{X,Y,Z} ⊗ W) ⊙ a_{X⊗Y,Z,W}`:

* the path form (Step 6ᵐ of the mirror head, `cyclicShiftMirrorBCSix`): the inverse counit `(whiskerRightEquivCounit (assocCounit X Y Z) W)⁻¹`
  inserting `(a•_{X,Y,Z} ⊗ W) ⊙ (a_{X,Y,Z} ⊗ W)` in front; `pentagonator X Y Z W` on `(a ⊗ W) ⊙ a ⊙ (X ⊗ a)`; the inverse unit of
  `a_{X,Y,Z⊗W}` behind;
* the slide form (cells 7, 8 of `strandRSlideAssoc`): `pentVar₁Mirror X Y Z W` on the last two letters; the inverse unit of `a_{X,Y⊗Z,W}`
  in front.

Both are `(pentVar₁ X Y Z W)⁻¹`. The path form is it by the definition of `pentVar₁` (`varSrcLast`, `varTgtFirst` of `π⁻¹`, inverted: the
inverse counit of `a ⊗ W`, `π`, the inverse unit of `a_{X,Y,Z⊗W}`). The slide form is it by G3 hand PX's bridge (A₁)
`pentVar₁_eq_pentVar₁Mirror_bridge` (PentVarOneMirrorBridge): `pentVar₁ = varSrcFirst η⁻¹_{X,Y⊗Z,W} (pentVar₁Mirror)⁻¹`, whose inverse is
`a_{X,Y⊗Z,W} ◁ pentVar₁Mirror` followed by the inverse unit on the pair `a a•` in front. The two unfoldings are definitional; the glue is
`bicategory` on three letters (the same cells in the same order). No coherence theorem. Binder `[MonoidalBicategoryWeak B]`; namespace
`Cattrace.MonoidalBicategory`. The two sides are `⊗≫`-blocks on the window's own letters, the form in which a move of the move engine
(specification `os_J1m.py`, hand LA2's sandbox) rewrites a window of consecutive cells.
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory
namespace Cattrace.MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **`π` between an inverse counit and an inverse unit is `pentVar₁Mirror` followed by an inverse unit.** On
`a_{X,Y⊗Z,W} ⊙ (X ⊗ a_{Y,Z,W}) ⊙ a•_{X,Y,Z⊗W}`: the inverse counit of `a_{X,Y,Z} ⊗ U_W` in front, `pentagonator X Y Z W`, the inverse unit of
`a_{X,Y,Z⊗W}` equal `pentVar₁Mirror X Y Z W`, the inverse unit of `a_{X,Y⊗Z,W}`; both are `(pentVar₁ X Y Z W)⁻¹`. -/
theorem pentagonator_counitInv_unitInv_eq_pentVar₁Mirror_unitInv (X Y Z W : B) :
    𝟙 (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) ⊗≫
        (whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) ⊗≫
        ((assocInv X Y Z ⊗ₘ 𝟙 W)) ◁ ((pentagonator X Y Z W).hom ▷ (assocInv X Y (Z ⊗ W))) ⊗≫
        ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ◁ ((assocUnit X Y (Z ⊗ W)).inv) ⊗≫
        𝟙 ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) =
    𝟙 (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) ⊗≫
        (assoc X (Y ⊗ Z) W) ◁ ((pentVar₁Mirror X Y Z W).hom) ⊗≫
        (assocUnit X (Y ⊗ Z) W).inv ▷ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ⊗≫
        𝟙 ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) := by
  have hL : (pentVar₁ X Y Z W).inv =
      𝟙 (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) ⊗≫
          (whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) ⊗≫
          ((assocInv X Y Z ⊗ₘ 𝟙 W)) ◁ ((pentagonator X Y Z W).hom ▷ (assocInv X Y (Z ⊗ W))) ⊗≫
          ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ◁ ((assocUnit X Y (Z ⊗ W)).inv) ⊗≫
          𝟙 ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) := by
    simp only [pentVar₁, varSrcLast, varTgtFirst, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
    bicategory
  have hR : (pentVar₁ X Y Z W).inv =
      𝟙 (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) ⊗≫
          (assoc X (Y ⊗ Z) W) ◁ ((pentVar₁Mirror X Y Z W).hom) ⊗≫
          (assocUnit X (Y ⊗ Z) W).inv ▷ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ⊗≫
          𝟙 ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) := by
    rw [pentVar₁_eq_pentVar₁Mirror_bridge X Y Z W]
    simp only [varSrcFirst, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
    bicategory
  exact hL.symm.trans hR

end Cattrace.MonoidalBicategory
