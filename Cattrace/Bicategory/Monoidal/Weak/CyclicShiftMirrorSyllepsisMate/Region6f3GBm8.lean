import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3GBm7
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate

/-!
# Region 6f₃GBm8ᵐ: brick GBᵐ, the final coherence

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18; generator `cs/gb/gbgen.py`). The five cells left after the moves are the frame's, in its order: `S ⊗ η_{S',R,R'}`, `ε⁻¹_{S,S',Wᵐ}`, `ε⁻¹_{S,S'⊗R,R'}`, `pentRev S R R' S'`, `η_{R,R'⊗S,S'}` (coherence).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The final cells are `cyclicShiftMirrorGBFrame`'s, in its order (coherence; F1's `whiskerLeftEquivCounit … .symm` read as the unit). -/
theorem gbMirror_mid_final (R R' S S' : B) : cyclicShiftMirrorGBMid₁₄ R R' S S' = (cyclicShiftMirrorGBFrame R R' S S').hom := by
  unfold cyclicShiftMirrorGBMid₁₄ cyclicShiftMirrorGBFrame
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftEquivCounit_symm_eq]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
