import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3h

/-!
# Region 6f₃h₂ of the MIRROR mate identity: the inventory of `Mᵐ₁₅` — the f'ᵐ/Pᵐ-blocks

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the second part of the mirror of CS's Region6f3h (md5 34f1a9f2;
generator `gen_region6f3ghg2_mirror.py`), split for compile time. `middleFPMirror₂_blocks`: the f'ᵐ- and Pᵐ-cells are the blocks `Fᵐ_f'`, `Yᵐ₃`, `Yᵐ₄`, `Fᵐ₅` (coherence).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
/-- The f'ᵐ- and Pᵐ-cells are the blocks `Fᵐ_f'`, `Yᵐ₃`, `Yᵐ₄`, `Fᵐ₅` (the whisker pulled inside; coherence). -/
theorem middleFPMirror₂_blocks (R R' S S' : B) :
    whiskerRightIso (cyclicShiftMirrorMiddleFP₂ R R' S S') (blockBraidFront S S' R R' ≫ blockBraidWordL S S' R R' ≫ blockBraidBack S S' R R') =
      Iso.refl _ ≪⊗≫ cyclicShiftMirrorStage3Ff R R' S S' ≪⊗≫ cyclicShiftMirrorStage3Y₃ R R' S S' ≪⊗≫ cyclicShiftMirrorStage3Y₄ R R' S S' ≪⊗≫ cyclicShiftMirrorStage3F₅ R R' S S' ≪⊗≫ Iso.refl _ := by
  unfold cyclicShiftMirrorMiddleFP₂ cyclicShiftMirrorMiddlePSide₅ cyclicShiftMirrorStage3Ff cyclicShiftMirrorStage3Y₃ cyclicShiftMirrorStage3Y₄ cyclicShiftMirrorStage3F₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
