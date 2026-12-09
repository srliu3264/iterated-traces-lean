import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f0
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6e4

/-!
# Region 6f₂a (mirror): the Mᵐ-half, entry — `X_Mᵐ` through the mirror chain

Part module of `lem_cyclic_shift_braiding_syllepsis_compat`, mirror chain (G1 hand SU2, 2026-11-18; the transcription of CS's Region6f2a e1136429).
`cyclicShiftMirrorMiddleM = O₀ᵐ⁻¹ ≪≫ Mᵐ₃ ≪≫ O₅ᵐ` (mirror Region6f0); BB's mirror chain `Mᵐ₃ = Mᵐ₄ = … = Mᵐ₁₂` (mirror Regions 6e1, 6e2, 6e5, 6e6, 6e3, 6e6z, 6e4)
puts `Mᵐ₁₂ = cyclicShiftMirrorMateStrand₉` in its place. `middleMMirror_eq_chain` is the starting point of the mirror's M-half. Nothing but the name pass
differs from the lower module (the same nine rewrites, `mateStrandMirror_eq₁ … eq₉`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `X_Mᵐ = O₀ᵐ⁻¹ ≪≫ Mᵐ₁₂ ≪≫ O₅ᵐ` (the mirror chain `Mᵐ₃ = … = Mᵐ₁₂`). -/
theorem middleMMirror_eq_chain (R R' S S' : B) :
    cyclicShiftMirrorMiddleM R R' S S' =
      (cyclicShiftMirrorOpen₀ R R' S S').symm ≪≫ cyclicShiftMirrorMateStrand₉ R R' S S' ≪≫ cyclicShiftMirrorOpen₅ R R' S S' := by
  unfold cyclicShiftMirrorMiddleM
  rw [mateStrandMirror_eq₁, mateStrandMirror_eq₂, mateStrandMirror_eq₃, mateStrandMirror_eq₄, mateStrandMirror_eq₅, mateStrandMirror_eq₆,
    mateStrandMirror_eq₇, mateStrandMirror_eq₈, mateStrandMirror_eq₉]

end BraidedMonoidalBicategory
end Cattrace
