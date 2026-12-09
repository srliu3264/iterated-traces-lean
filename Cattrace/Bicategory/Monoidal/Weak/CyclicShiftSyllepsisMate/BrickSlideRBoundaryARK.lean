import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideBoundaryAiLK
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTrianglesMirror
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.PentRevVariationRoundTrips

/-!
# BRK-Bᵐ(AR), right strand — kit: the frame mates

Brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02; CS's fit of 2026-12-02: the twin at the
lower argument lists, beside the lower brick). The right-strand twin of SU2's `BrickSlideBoundaryAiLK` (md5 8ac1d720), generic in the letters: the boundary of
a right strand passing the slide across `a` and then `b ⊗ Z` (the right-whiskered Breen slide). Every declaration is the letterwise mirror (BB's `cs/s3/gm.py`: objects reversed, `assoc ↔ assocInv`, `hexR ↔ hexS` and their variations `hexSVarFirst/Last ↔ hexRVarFirst/Last`, `hexRVar₁ ↔ hexSVar₁`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`)
of SU2's declaration of the same place, statement and proof, at the same argument list (`slideBoundaryAiL… ↦ slideRBoundaryAR…`; the slides are the twins `slideRAssocInvNF`/`slideRAssocNF` of Region6f4b1ᵐ/b2ᵐ and
`slideRWhisker…FreeBreen` of Region6fT20bᵐ).
Searched before writing (2026-12-02): `grep -rln unit_hom_eq_whiskerLeft_varSrcFirst lean/.sandbox/G2 G3 G4` finds no file; G2 hand o5's
`assocCounit_inv_last_pair_mirror` (AssocCounitLastPairMirror) is a different statement (one slot, `k6Gen`), not a twin of these.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace MonoidalBicategory
open scoped Cattrace.MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The letterwise mirror of `pentagonator_inv_eq_varSrcLast_counit` (BrickSlideBoundaryAiLK), at the same arguments. -/
theorem pentRev_inv_eq_varSrcLast_unitInv (P Q R T : B) :
    (pentRev T R Q P).inv = (varSrcLast ((assocCounit (T ⊗ R) Q P).symm) (pentRev T R Q P).symm).hom ▷ assocInv (T ⊗ R) Q P ≫ (α_ (((𝟙 T ⊗ₘ assocInv R Q P) ≫ assocInv T (R ⊗ Q) P ≫ (assocInv T R Q ⊗ₘ 𝟙 P))) (assoc (T ⊗ R) Q P) (assocInv (T ⊗ R) Q P)).hom ≫ ((𝟙 T ⊗ₘ assocInv R Q P) ≫ assocInv T (R ⊗ Q) P ≫ (assocInv T R Q ⊗ₘ 𝟙 P)) ◁ (assocUnit (T ⊗ R) Q P).inv ≫ (ρ_ (((𝟙 T ⊗ₘ assocInv R Q P) ≫ assocInv T (R ⊗ Q) P ≫ (assocInv T R Q ⊗ₘ 𝟙 P)))).hom :=
  hom_eq_varSrcLast_hom_whiskerRight_counit ((assocCounit (T ⊗ R) Q P).symm) ((assocUnit (T ⊗ R) Q P).symm) (assocUnit_assocCounit_left_mirror P Q (T ⊗ R)) (pentRev T R Q P).symm

/-- The letterwise mirror of `pentagonator_whiskerLeftCounitInv_eq` (BrickSlideBoundaryAiLK), at the same arguments. -/
theorem pentRev_whiskerRightUnit_eq (P Q R T : B) :
    (α_ (𝟙 T ⊗ₘ assocInv R Q P) (assocInv T (R ⊗ Q) P) (assocInv T R Q ⊗ₘ 𝟙 P)).hom ≫ (pentRev T R Q P).hom ≫ (ρ_ ((assocInv T R (Q ⊗ P) ≫ assocInv (T ⊗ R) Q P))).inv ≫ (assocInv T R (Q ⊗ P) ≫ assocInv (T ⊗ R) Q P) ◁ (whiskerRightEquivCounit ((assocUnit T R Q).symm) P).inv ≫ (α_ ((assocInv T R (Q ⊗ P) ≫ assocInv (T ⊗ R) Q P)) (assoc T R Q ⊗ₘ 𝟙 P) (assocInv T R Q ⊗ₘ 𝟙 P)).inv =
      (varSrcLast (whiskerRightEquivUnit ((assocCounit T R Q).symm) P) ((α_ (𝟙 T ⊗ₘ assocInv R Q P) (assocInv T (R ⊗ Q) P) (assocInv T R Q ⊗ₘ 𝟙 P)) ≪≫ pentRev T R Q P)).hom ▷ (assocInv T R Q ⊗ₘ 𝟙 P) := by
  have h := varSrcLast_hom_whiskerRight_eq (whiskerRightEquivUnit ((assocCounit T R Q).symm) P) (whiskerRightEquivCounit ((assocUnit T R Q).symm) P) (whiskerRightEquiv_left_triangle ((assocCounit T R Q).symm) ((assocUnit T R Q).symm) (assocUnit_assocCounit_left_mirror Q R T) P) ((α_ (𝟙 T ⊗ₘ assocInv R Q P) (assocInv T (R ⊗ Q) P) (assocInv T R Q ⊗ₘ 𝟙 P)) ≪≫ pentRev T R Q P)
  simpa only [Iso.trans_hom, Category.assoc] using h

end MonoidalBicategory

end Cattrace

