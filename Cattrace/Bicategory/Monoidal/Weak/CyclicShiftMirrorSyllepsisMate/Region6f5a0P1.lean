import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5a0H1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4fD

/-!
# Region 6f₅a₀ (P1) of the MIRROR mate identity: the path `Pᵐ1`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5a0P1` (md5 24c75698): `cyclicShiftMirrorBPath₁ := cyclicShiftMirrorBHead₁ ≪≫
cyclicShiftMirrorRedWord₅ : cyclicShiftMirrorOpenWord₀ ≅ cyclicShiftMirrorMinWord` (the head of Region6f5a0H1ᵐ, framed, then the reduction of Region6f4fDᵐ).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `cyclicShiftBPath₁` (lower module Region6f5a0P1). -/
def cyclicShiftMirrorBPath₁ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ R R' S S' ≅ cyclicShiftMirrorMinWord R R' S S' :=
  cyclicShiftMirrorBHead₁ R R' S S' ≪≫ cyclicShiftMirrorRedWord₅ R R' S S'

end BraidedMonoidalBicategory
end Cattrace

