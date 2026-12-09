import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fTFBm5

/-!
# Region 6fTFB of the MIRROR mate identity: brick FBΘᵐ — `cyclicShiftMirrorThetaFPartK = cyclicShiftMirrorThetaFPartFrame`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18; pair 3 of the Θᵐ half — the mirror of SU2's brick FBΘ, but shaped
like SU2's M-side brick FB). The left-hand side is BB's `cyclicShiftMirrorThetaFPartK` (Region6fT8ᵐ), the right-hand side `cyclicShiftMirrorThetaFPartFrame`
(Region6fTFBaᵐ); the proof is the ten moves `fbtMirror_mid₁ … fbtMirror_mid₁₀` (Region6fTFBm1 … FBm5): `K_Lᵐ`'s unit (3) back to B3ᵐ's head MATE
(SU2's FB-A at the letters `(R', R, S', S)` gives the landed frame cell `cyclicShiftFrontFrame R' R S' S`), its unit (1) back to `(pentVar₃ S' R' S R)⁻¹` (the FBΘ-0
generic gives `cyclicShiftMirrorThetaMidFrame`), its `tensorRightIso₃₃ (hexS R' S S') R` forward to the closing of `HalfRToWordR⁻¹`, where the pair cancels; B3ᵐ's tail
mate stays as a frame cell (CS: in the Stage 3 vocabulary as is). The reverse asymmetry with the lower chain: the lower B3 is units, the mirror's B3ᵐ is CR's B1 pattern.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(FBΘᵐ)** The Θᵐ-side f'ᵐ-cells of `Yᵐ_Θ` with `K_Lᵐ`'s opening block are yΘ2ᵐ's remaining hexagon followed by frame cells only. -/
theorem thetaFPartKMirror_eq_frame (R R' S S' : B) : cyclicShiftMirrorThetaFPartK R R' S S' = cyclicShiftMirrorThetaFPartFrame R R' S S' := by
  ext
  rw [fbtMirror_mid₀, fbtMirror_mid₁, fbtMirror_mid₂, fbtMirror_mid₃, fbtMirror_mid₄, fbtMirror_mid₅, fbtMirror_mid₆, fbtMirror_mid₇, fbtMirror_mid₈, fbtMirror_mid₉, fbtMirror_mid₁₀, fbtMirror_mid_frame]

end BraidedMonoidalBicategory
end Cattrace
