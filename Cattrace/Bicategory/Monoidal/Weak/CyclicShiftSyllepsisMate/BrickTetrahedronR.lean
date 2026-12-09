import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTetrahedronRNat
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTetrahedronRE

/-!
# BRK-Tᵐ, right strand — (T-nat) in E-forms

Brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02; CS's fit of 2026-12-02: the twin at the
lower argument lists, beside the lower brick). The right-strand twin of `BrickTetrahedron` (md5 e5c377f6): the pseudonaturality of the braiding in its FIRST
slot at the Yang–Baxter cell `θ = breenFramedIsoMirrorR W Z Y` (a right strand `X` passing the triangle of crossings). Every declaration is the letterwise mirror (BB's `cs/s3/gm.py`: objects reversed, `assoc ↔ assocInv`, `hexR ↔ hexS` and their variations `hexSVarFirst/Last ↔ hexRVarFirst/Last`, `hexRVar₁ ↔ hexSVar₁`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`)
of the lower declaration of the same place, statement and proof, at the same argument list (`triangleSlide… ↦ triangleSlideR…`,
`braidNat_triangle… ↦ braidNatR_triangle…`, `braidNat_natural φ ψ ↦ braidNat_natural ψᵐ φᵐ`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `braidNat_triangle_naturality_E` (BrickTetrahedron), at the same arguments. -/
theorem braidNatR_triangle_naturality_E (X Y Z W : B) :
    (tensorRightIso₁₁ (breenFramedIsoMirrorR W Z Y) X).hom ▷ braid (Y ⊗ (Z ⊗ W)) X ≫ (triangleSlideRE' X Y Z W).hom =
      (triangleSlideRE X Y Z W).hom ≫ braid ((W ⊗ Z) ⊗ Y) X ◁ (tensorLeftIso₁₁ X (breenFramedIsoMirrorR W Z Y)).hom := by
  rw [← braidNatR_triangle_eq_E, ← braidNatR_triangle_eq_E']
  exact braidNatR_triangle_naturality X Y Z W

end BraidedMonoidalBicategory
end Cattrace

