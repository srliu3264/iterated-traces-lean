import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTetrahedronRWordF
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTetrahedronRWordG

/-!
# BRK-Tᵐ on words, right strand — ROUTE FIRST = ROUTE LAST

Brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02; CS's fit of 2026-12-02 for the
right-strand twins: at the lower argument lists, beside the lower brick). The right-strand twin of LA's `BrickTetrahedronWordEq` (md5 00c77efd): `braidNatR_triangle_word_eq : triangleSlideRRouteFirst X Y Z W = triangleSlideRRouteLast X Y Z W`, from the two bookkeeping theorems and
`braidNatR_triangle_naturality_word` (BrickTetrahedronRWord).
Every declaration is the letterwise mirror (hand BB's generic mirror `gm.py`, run from `BB3/s3/`: objects reversed, `assoc ↔ assocInv`, `assocNat ↔ assocInvNat`, `hexR ↔ hexS` with their variations, `pentagonator ↔ pentRev`, `pentVar₁/₂ X Y Z W ↦ pentVar₁/₂Mirror W Z Y X`, `tensorIdLeft ↔ tensorIdRight`, `tensorLeftIso… X e ↔ tensorRightIso… eᵐ X`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `braidInterchange X Y Z W ↦ (braidInterchange W Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`)
of the lower declaration of the same place, statement and proof, at the same argument list (`triangleSlide… ↦ triangleSlideR…`, `braidNat_triangle… ↦ braidNatR_triangle…`; the slide cells and openings are those of BrickStrandRSlideCells).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `braidNat_triangle_word_eq` (BrickTetrahedronWordEq), at the same arguments. -/
theorem braidNatR_triangle_word_eq (X Y Z W : B) :
    triangleSlideRRouteFirst X Y Z W = triangleSlideRRouteLast X Y Z W := by
  rw [← triangleSlideRSideFirst_eq_route, ← triangleSlideRSideLast_eq_route]
  exact braidNatR_triangle_naturality_word X Y Z W

end BraidedMonoidalBicategory
end Cattrace

