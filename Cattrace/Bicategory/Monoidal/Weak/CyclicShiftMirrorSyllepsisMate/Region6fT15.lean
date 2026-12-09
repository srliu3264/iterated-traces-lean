import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT15m4

/-!
# Region 6fT15 of the MIRROR mate identity, Θᵐ-half, Stage 2, move S2.4Θᵐ — pair 6's cut brought to `g'ᵐ`'s second stage

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18; the mirror of CR's Region6fT15 (md5 853fffa6), pair 6 = GBΘᵐ).
After brick KSΘRᵐ (Region6fT13ᵐ) `Xᵐ_Θ`'s tail reads: slide_Vᵐ's letter slides, slide_Vᵐ's TAIL (to `R ⊗ b_{Vᵐ,R'}`), R5ᵐ inverted, B4ᵐ's cells (the two mates
inverted, the unit `η⁻¹_{R,R',Vᵐ}`), `η_{S,S',Wᵐ}`, pair 4's LHS, then `g'ᵐ`'s second stage `blockBraidHalfRToWordR S S' R R'` (`pentVar₃ R S S' R'`, `tensorRightIso₃₃ (hexS S S' R) R'`,
`tensorLeftIso₃₃ R (hexS S S' R')`). Five pinned interchanges (Region6fT15m1–m3, the final coherence in m4) bring the cut `cyclicShiftMirrorGBThetaSlide` — the tail, B4ᵐ's tail mate inverted,
`pentVar₃ R S S' R'`, `tensorLeftIso₃₃ R (hexS S S' R')` — together as ONE cell of the tail `cyclicShiftMirrorMiddleTailΘ₈` (Region6fT15aᵐ). ASYMMETRY with CR's T15: his
three iso-level interchanges move slide_V's tail with B4's UNITS 3, 4; the mirror's B4ᵐ cells are MATES (CR's B1 pattern at `(S, R', R, S')`), and the tail MATE
inverted is part of the cut (it supplies the frame letter `R ⊗ a•_{R',S,S'}` that CR's unit 3 supplies) — the brick GBΘᵐ (Region6fT16ᵐ) reads it through SU2's FB-C.

* `middleThetaMirror_tail₄_eq₈ : cyclicShiftMirrorMiddleTailΘ₄ = cyclicShiftMirrorMiddleTailΘ₈`; `cyclicShiftMirrorMiddleΘ₁₁ := cyclicShiftMirrorMiddleHeadΘ₉ ≪≫ cyclicShiftMirrorMiddleTailΘ₈`,
  `middleThetaMirror_eq₁₁ : cyclicShiftMirrorMiddleΘ₁₀ = cyclicShiftMirrorMiddleΘ₁₁` — PROVED. (CR's intermediate `TailΘ₅`–`TailΘ₇` have no mirror; the numbering keeps his final.)
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- S2.4Θᵐ: `Xᵐ_Θ`'s tail after KSΘRᵐ equals the tail with pair 6's cut as one cell (the five moves). -/
theorem middleThetaMirror_tail₄_eq₈ (R R' S S' : B) : cyclicShiftMirrorMiddleTailΘ₄ R R' S S' = cyclicShiftMirrorMiddleTailΘ₈ R R' S S' := by
  ext
  rw [tailMirror_mid₀, tailMirror_mid₁, tailMirror_mid₂, tailMirror_mid₃, tailMirror_mid₄, tailMirror_mid₅, tailMirror_mid_final]

/-- `Xᵐ_Θ¹¹`: `Xᵐ_Θ¹⁰` with pair 6's cut as one cell. -/
def cyclicShiftMirrorMiddleΘ₁₁ (R R' S S' : B) : cyclicShiftMirrorOpenWord₀Θ R R' S S' ≅ cyclicShiftMirrorOpenWord₅Θ R R' S S' :=
  cyclicShiftMirrorMiddleHeadΘ₉ R R' S S' ≪≫ cyclicShiftMirrorMiddleTailΘ₈ R R' S S'

/-- `Xᵐ_Θ¹⁰ = Xᵐ_Θ¹¹`. -/
theorem middleThetaMirror_eq₁₁ (R R' S S' : B) : cyclicShiftMirrorMiddleΘ₁₀ R R' S S' = cyclicShiftMirrorMiddleΘ₁₁ R R' S S' := by
  unfold cyclicShiftMirrorMiddleΘ₁₀ cyclicShiftMirrorMiddleΘ₁₁
  rw [middleThetaMirror_tail₄_eq₈]

end BraidedMonoidalBicategory
end Cattrace
