import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3GBm8

/-!
# Region 6f₃GBᵐ: brick GBᵐ — `cyclicShiftMirrorGBLHS` is a frame cell

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18; generator `cs/gb/gbgen.py`). The mirror of RB's Region6f3GB (`gbLHS_eq_frame`). The left-hand side is opened to its 23 cells (Region6f3GBoᵐ); 14 moves (Region6f3GBm1–ᵐ) let the cells on disjoint letters pass each other and cancel the units against the units inverted, the closing `(R_{S,R,R'} ⊗ S')⁻¹` against the opening, the tail against the opening `S ⊗ R_{S',R,R'}` (after the S-story, Region6f3GBvᵐ); the five cells left are the frame opened. ASYMMETRY with RB's GB: his B2 frame cells are two MATES (the S'-story and S-story convert them through `gb_head`/`gb_tail`); the mirror's B2ᵐ cells are UNITS (the B1/B4 ↔ B2/B3 exchange), so there is no mate conversion, and the one non-cancellation identity is the triangle of `S ⊗ a_{S',R,R'} ⊣ S ⊗ a•_{S',R,R'}`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(GBᵐ)** `cyclicShiftMirrorGBLHS` is the frame cell `cyclicShiftMirrorGBFrame` (the mirror of RB's brick GB). -/
theorem gbLHSMirror_eq_frame (R R' S S' : B) : cyclicShiftMirrorGBLHS R R' S S' = cyclicShiftMirrorGBFrame R R' S S' := by
  ext
  rw [gbMirror_mid₀, gbMirror_mid₁, gbMirror_mid₂, gbMirror_mid₃, gbMirror_mid₄, gbMirror_mid₅, gbMirror_mid₆, gbMirror_mid₇, gbMirror_mid₈, gbMirror_mid₉, gbMirror_mid₁₀, gbMirror_mid₁₁, gbMirror_mid₁₂, gbMirror_mid₁₃, gbMirror_mid₁₄, gbMirror_mid_final]

end BraidedMonoidalBicategory
end Cattrace
