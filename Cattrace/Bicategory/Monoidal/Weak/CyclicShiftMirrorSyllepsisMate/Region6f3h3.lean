import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3h2

/-!
# Region 6f₃h₃ of the MIRROR mate identity: the inventory of `Mᵐ₁₅` — the regrouping

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the third part of the mirror of CS's Region6f3h (md5 34f1a9f2;
generator `gen_region6f3ghg2_mirror.py`), split for compile time (CS's one module's three `bicategory` coherences took 32 s in the mirror; one per module here).
`middleMMirror₁₅_blocks : cyclicShiftMirrorMiddleM₁₅ = Fᵐ₀ ≪⊗≫ Yᵐ₁ ≪⊗≫ Yᵐ₂ ≪⊗≫ GBᵐ ≪⊗≫ Fᵐ_f' ≪⊗≫ Yᵐ₃ ≪⊗≫ Yᵐ₄ ≪⊗≫ Fᵐ₅` (`pPartMirror₄_blocks`,
`middleFPMirror₂_blocks`; regrouping).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
/-- The inventory: `Mᵐ₁₅` is the eight blocks in order (`pPartMirror₄_blocks`, `middleFPMirror₂_blocks`; regrouping). -/
theorem middleMMirror₁₅_blocks (R R' S S' : B) :
    cyclicShiftMirrorMiddleM₁₅ R R' S S' =
      Iso.refl _ ≪⊗≫ cyclicShiftMirrorStage3F₀ R R' S S' ≪⊗≫ cyclicShiftMirrorStage3Y₁ R R' S S' ≪⊗≫ cyclicShiftMirrorStage3Y₂ R R' S S' ≪⊗≫
        cyclicShiftMirrorStage3GB R R' S S' ≪⊗≫ cyclicShiftMirrorStage3Ff R R' S S' ≪⊗≫ cyclicShiftMirrorStage3Y₃ R R' S S' ≪⊗≫ cyclicShiftMirrorStage3Y₄ R R' S S' ≪⊗≫
        cyclicShiftMirrorStage3F₅ R R' S S' ≪⊗≫ Iso.refl _ := by
  unfold cyclicShiftMirrorMiddleM₁₅ cyclicShiftMirrorStage3F₀ cyclicShiftMirrorStage3GB
  rw [pPartMirror₄_blocks, middleFPMirror₂_blocks]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
