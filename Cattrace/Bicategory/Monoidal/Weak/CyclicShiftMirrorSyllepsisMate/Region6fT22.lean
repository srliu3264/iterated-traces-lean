import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT26
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT21
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT18

/-!
# Region 6f (mirror), Θᵐ-half, Stage 3, part 22 — `middleThetaMirror_eq_canon`: the Θᵐ-half of (γ)ᵐ

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB2, 2026-12-02): the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT22` (md5 57cda262). The Θᵐ-half goal
`Dᵐ₀ ≪≫ Xᵐ_Θ ≪≫ Dᵐ₅⁻¹ = Reduceᵐ₀ ≪≫ Reduceᵐ₅⁻¹` (`Xᵐ_Θ = cyclicShiftMirrorMiddleΘ`, the Θᵐ middle between the fully opened mirror words; `Dᵐ₀`, `Dᵐ₅`
the dressings of Region5aᵐ; `Reduceᵐ₀`, `Reduceᵐ₅` the canonical reductions of `Word₀ᵐ`, `Word₅ᵐ` to the mirror's minimal word, Region6f1bᵐ/1cᵐ)
follows from its two halves by `middleThetaMirror_eq_canon_of_halves'` (Region6fT18ᵐ):

* (Θᵐ-head) `thetaHeadMirror_eq_reduce₀ : Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Reduceᵐ₀` (Region6fT26ᵐ);
* (Θᵐ-tail) `thetaTailMirror_eq_reduce₅ : Dᵐ₅ ≪≫ TailΘᵐ₁₀⁻¹ ≪≫ Ωᵐ = Reduceᵐ₅` (Region6fT21ᵐ), used inverted:
  `Ωᵐ⁻¹ ≪≫ TailΘᵐ₁₀ ≪≫ Dᵐ₅⁻¹ = Reduceᵐ₅⁻¹` (`Iso.trans_symm`, `Iso.symm_symm_eq`, `Iso.trans_assoc`).

No 2-cell computation here.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **The Θᵐ-half of (γ)ᵐ** (the mirror of `middleΘ_eq_canon`): `Dᵐ₀ ≪≫ Xᵐ_Θ ≪≫ Dᵐ₅⁻¹ = Reduceᵐ₀ ≪≫ Reduceᵐ₅⁻¹` — the Θᵐ middle between the opened
mirror words, dressed, is the canonical reduction of `Word₀ᵐ` to the mirror's minimal word followed by the inverse of that of `Word₅ᵐ`. From
(Θᵐ-head) `thetaHeadMirror_eq_reduce₀` and (Θᵐ-tail) `thetaTailMirror_eq_reduce₅` (inverted) by `middleThetaMirror_eq_canon_of_halves'`. -/
theorem middleThetaMirror_eq_canon (R R' S S' : B) :
    cyclicShiftMirrorDressing₀ R R' S S' ≪≫ cyclicShiftMirrorMiddleΘ R R' S S' ≪≫ (cyclicShiftMirrorDressing₅ R R' S S').symm =
      cyclicShiftMirrorReduce₀ R R' S S' ≪≫ (cyclicShiftMirrorReduce₅ R R' S S').symm := by
  refine middleThetaMirror_eq_canon_of_halves' R R' S S' (thetaHeadMirror_eq_reduce₀ R R' S S') ?_
  have h := congrArg Iso.symm (thetaTailMirror_eq_reduce₅ R R' S S')
  simpa only [Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc] using h

end BraidedMonoidalBicategory
end Cattrace
