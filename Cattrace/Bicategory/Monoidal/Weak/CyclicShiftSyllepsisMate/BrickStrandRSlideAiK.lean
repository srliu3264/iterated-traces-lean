import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4b5k

/-!
# The zigzag of `a• ⊣ a` as a window of a chain of cells

Brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02; CS's fit of 2026-12-02 for the
right-strand twins: at the lower argument lists, beside the lower brick). The right-strand twin of RB's `BrickStrandSlideAK` (md5 c1117b68): kit of the slide identity of type A′ of a right strand (`strandRSlideAssocInv_eq`), generic in a monoidal bicategory:
`assocInv_unitHom_counitHom_window U V W` — on the one-letter window `a•_{W,V,U}`, the unit inserting `a a•` behind the letter followed by the
counit removing `a• a` in front of it is the identity (the right zigzag of `a ⊣ a•`, `assocCounit_inv_assocUnit_inv_right_mirror`, cited), in the
block form of the move engine (both sides `⊗≫` blocks on the window's letter: `… = 𝟙 a• ⊗≫ 𝟙 a•`; LA2's `assocInv_unit_counit_window`,
BrickFrameZigzagWindows, is the same triangle with the right side `𝟙 a•`) — and `whiskerRight_assocInv_unitHom_counitHom_window X U V W`, the
same under `− ⊗ X`.
Every declaration is the letterwise mirror (hand BB's generic mirror `gm.py`, run from `BB3/s3/`: objects reversed, `assoc ↔ assocInv`, `assocNat ↔ assocInvNat`, `hexR ↔ hexS` with their variations, `pentagonator ↔ pentRev`, `pentVar₁/₂ X Y Z W ↦ pentVar₁/₂Mirror W Z Y X`, `tensorIdLeft ↔ tensorIdRight`, `tensorLeftIso… X e ↔ tensorRightIso… eᵐ X`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `braidInterchange X Y Z W ↦ (braidInterchange W Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`)
of the lower declaration of the same place, statement and proof, at the same argument list (`assoc_counitInv_unitInv_window ↦ assocInv_unitHom_counitHom_window`, `whiskerLeft_… ↦ whiskerRight_…`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace MonoidalBicategory
open scoped Cattrace.MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The letterwise mirror of `assoc_counitInv_unitInv_window` (BrickStrandSlideAK), at the same arguments. -/
theorem assocInv_unitHom_counitHom_window (U V W : B) :
    𝟙 (assocInv W V U) ⊗≫ (assocInv W V U) ◁ ((assocUnit W V U).hom) ⊗≫
      (assocCounit W V U).hom ▷ (assocInv W V U) ⊗≫
      𝟙 (assocInv W V U) = 𝟙 (assocInv W V U) ⊗≫ 𝟙 (assocInv W V U) := by
  calc _ = 𝟙 (assocInv W V U) ⊗≫ (assocInv W V U ◁ (assocUnit W V U).hom ≫ (α_ (assocInv W V U) (assoc W V U) (assocInv W V U)).inv ≫ (assocCounit W V U).hom ▷ assocInv W V U) ⊗≫
        𝟙 (assocInv W V U) := by bicategory
    _ = 𝟙 (assocInv W V U) ⊗≫ ((ρ_ (assocInv W V U)).hom ≫ (λ_ (assocInv W V U)).inv) ⊗≫
          𝟙 (assocInv W V U) := by rw [assocCounit_inv_assocUnit_inv_right_mirror U V W]
    _ = _ := by bicategory

/-- The letterwise mirror of `whiskerLeft_assoc_counitInv_unitInv_window` (BrickStrandSlideAK), at the same arguments. -/
theorem whiskerRight_assocInv_unitHom_counitHom_window (X U V W : B) :
    𝟙 ((assocInv W V U ⊗ₘ 𝟙 X)) ⊗≫ ((assocInv W V U ⊗ₘ 𝟙 X)) ◁ ((whiskerRightEquivCounit ((assocUnit W V U).symm) X).inv) ⊗≫
      (whiskerRightEquivUnit ((assocCounit W V U).symm) X).inv ▷ ((assocInv W V U ⊗ₘ 𝟙 X)) ⊗≫
      𝟙 ((assocInv W V U ⊗ₘ 𝟙 X)) = 𝟙 ((assocInv W V U ⊗ₘ 𝟙 X)) ⊗≫
      𝟙 ((assocInv W V U ⊗ₘ 𝟙 X)) := by
  calc _ = 𝟙 ((assocInv W V U ⊗ₘ 𝟙 X)) ⊗≫ ((assocInv W V U ⊗ₘ 𝟙 X) ◁ (whiskerRightEquivCounit ((assocUnit W V U).symm) X).inv ≫ (α_ ((assocInv W V U ⊗ₘ 𝟙 X)) ((assoc W V U ⊗ₘ 𝟙 X)) ((assocInv W V U ⊗ₘ 𝟙 X))).inv ≫ (whiskerRightEquivUnit ((assocCounit W V U).symm) X).inv ▷ (assocInv W V U ⊗ₘ 𝟙 X)) ⊗≫
        𝟙 ((assocInv W V U ⊗ₘ 𝟙 X)) := by bicategory
    _ = 𝟙 ((assocInv W V U ⊗ₘ 𝟙 X)) ⊗≫ ((ρ_ ((assocInv W V U ⊗ₘ 𝟙 X))).hom ≫ (λ_ ((assocInv W V U ⊗ₘ 𝟙 X))).inv) ⊗≫
          𝟙 ((assocInv W V U ⊗ₘ 𝟙 X)) := by rw [zigzag_inv_of_left_triangle (whiskerRightEquivUnit ((assocCounit W V U).symm) X) (whiskerRightEquivCounit ((assocUnit W V U).symm) X) (whiskerLeftEquiv_assocUnit_assocCounit_left_mirror X U V W)]
    _ = _ := by bicategory

end MonoidalBicategory
end Cattrace

