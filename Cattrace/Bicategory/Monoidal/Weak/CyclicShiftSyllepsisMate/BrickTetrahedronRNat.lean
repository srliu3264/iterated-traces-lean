import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f1a
import Cattrace.Bicategory.Monoidal.BraidingNaturality

/-!
# BRK-Tᵐ, right strand — (T-nat)

Brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02; CS's fit of 2026-12-02: the twin at the
lower argument lists, beside the lower brick). The right-strand twin of `BrickTetrahedronNat` (md5 9646b4ad): the pseudonaturality of the braiding in its FIRST
slot at the Yang–Baxter cell `θ = breenFramedIsoMirrorR W Z Y` (a right strand `X` passing the triangle of crossings). Every declaration is the letterwise mirror (BB's `cs/s3/gm.py`: objects reversed, `assoc ↔ assocInv`, `hexR ↔ hexS` and their variations `hexSVarFirst/Last ↔ hexRVarFirst/Last`, `hexRVar₁ ↔ hexSVar₁`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`)
of the lower declaration of the same place, statement and proof, at the same argument list (`triangleSlide… ↦ triangleSlideR…`,
`braidNat_triangle… ↦ braidNatR_triangle…`, `braidNat_natural φ ψ ↦ braidNat_natural ψᵐ φᵐ`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- The letterwise mirror of `braidNat_triangle_naturality` (BrickTetrahedronNat), at the same arguments. -/
theorem braidNatR_triangle_naturality (X Y Z W : B) :
    (tensorRightIso₁₁ (breenFramedIsoMirrorR W Z Y) X).hom ▷ braid (Y ⊗ (Z ⊗ W)) X ≫ (braidNat ((braid W Z ⊗ₘ 𝟙 Y) ≫ assoc Z W Y ≫ (𝟙 Z ⊗ₘ braid W Y) ≫ assocInv Z Y W ≫ (braid Z Y ⊗ₘ 𝟙 W) ≫ assoc Y Z W) (𝟙 X)).hom =
      (braidNat (assoc W Z Y ≫ (𝟙 W ⊗ₘ braid Z Y) ≫ assocInv W Y Z ≫ (braid W Y ⊗ₘ 𝟙 Z) ≫ assoc Y W Z ≫ (𝟙 Y ⊗ₘ braid W Z)) (𝟙 X)).hom ≫ braid ((W ⊗ Z) ⊗ Y) X ◁ (tensorLeftIso₁₁ X (breenFramedIsoMirrorR W Z Y)).hom := by
  have h := braidNat_natural (breenFramedIsoMirrorR W Z Y).hom (𝟙 (𝟙 X))
  simpa only [tensorLeftIso₁₁, tensorRightIso₁₁, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom] using h

end BraidedMonoidalBicategory
end Cattrace

