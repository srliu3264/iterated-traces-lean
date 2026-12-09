import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT15m3

/-!
# Region 6fT15m4 of the MIRROR mate identity: move S2.4Θᵐ, the final coherence

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18; generator `cs/t15/t15gen.py`). The cells after the five moves are those of `cyclicShiftMirrorMiddleTailΘ₈` in its order; the cut `cyclicShiftMirrorGBThetaSlide` unfolded; coherence.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The final cells are `cyclicShiftMirrorMiddleTailΘ₈`'s, in its order (coherence; the cut `cyclicShiftMirrorGBThetaSlide` unfolded). -/
theorem tailMirror_mid_final (R R' S S' : B) : cyclicShiftMirrorTailMid₅ R R' S S' = (cyclicShiftMirrorMiddleTailΘ₈ R R' S S').hom := by
  unfold cyclicShiftMirrorTailMid₅ cyclicShiftMirrorMiddleTailΘ₈ cyclicShiftMirrorGBThetaSlide
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
