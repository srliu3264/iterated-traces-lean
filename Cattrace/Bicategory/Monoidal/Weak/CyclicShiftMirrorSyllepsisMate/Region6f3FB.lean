import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3FBm9

/-!
# Region 6f₃FB of the MIRROR mate identity: brick FBᵐ — the f'ᵐ-side frame identity of Stage 2

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18; the mirror of SU2's brick FB, Region6f3FB). In `Yᵐ_M` the f'ᵐ-cells
`cyclicShiftMirrorFPart` — the second-stage re-closing of `f'ᵐ` (`blockBraidHalfLToWordL⁻¹`: the two `₃₃` closings and `pentVar₄ R' S' R S`) and B1ᵐ's package
(four unit cancellations and `η⁻¹`) — are followed by KillLᵐ's opening of `R' ⊗ b_{S,Zᵐ}` (two unit insertions and `tensorLeftIso₃₃ R' (hexR S S' R)`) and by slide_Zᵐ's
letter preparation of `b_{R',Zᵐ} ⊗ S` (in units form: two unit insertions, `tensorRightIso₃₃ (hexR R' S' R) S`, the fusion). Each hexagon cell meets its inverse, each
re-inserted unit meets its cancellation, and `pentVar₄` with the two remaining re-insertions is `(pentRev R' S' R S)⁻¹`; what remains is the frame identity
`cyclicShiftMirrorFPartFrame`: the fusion, the counit `ε_{R',S⊗S',R}`, `(pentRev R' S' R S)⁻¹`, the two units — FRAME CELLS ONLY. The asymmetry with the lower brick
(SU2's FB-A/FB-C and fourteen moves): node F in the mirror chain is the LEFT-block-first opening at `(R', S, S', R)` and B1ᵐ is a units form, so FB's frame cells (A), (C)
are plain units here.

* `fPartKZMirror_eq_frame : cyclicShiftMirrorFPartKZ = cyclicShiftMirrorFPartFrame` — brick FBᵐ, PROVED (Region6f3FBz, FBp, FBa, the moves FBm1–FBm9).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(FBᵐ)** The f'ᵐ-cells of `Yᵐ_M` with KillLᵐ's opening and slide_Zᵐ's letter preparation are the tensorator fusion followed by frame cells only. -/
theorem fPartKZMirror_eq_frame (R R' S S' : B) : cyclicShiftMirrorFPartKZ R R' S S' = cyclicShiftMirrorFPartFrame R R' S S' := by
  ext
  rw [fbMirror_mid₀, fbMirror_mid₁, fbMirror_mid₂, fbMirror_mid₃, fbMirror_mid₄, fbMirror_mid₅, fbMirror_mid₆, fbMirror_mid₇, fbMirror_mid₈, fbMirror_mid₉, fbMirror_mid₁₀, fbMirror_mid₁₁, fbMirror_mid₁₂, fbMirror_mid₁₃, fbMirror_mid₁₄, fbMirror_mid₁₅, fbMirror_mid₁₆, fbMirror_mid₁₇, fbMirror_mid_frame]

end BraidedMonoidalBicategory
end Cattrace
