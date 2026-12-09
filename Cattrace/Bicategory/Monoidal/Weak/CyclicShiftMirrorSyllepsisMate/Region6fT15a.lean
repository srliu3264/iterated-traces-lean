import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT13
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT14
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3FBa

/-!
# Region 6fT15a of the MIRROR mate identity: pair 6's cut `cyclicShiftMirrorGBThetaSlide`, its frame side, and `Xᵐ_Θ`'s tail with the cut as one cell

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18; the mirror of the end of CR's Region6fT15: `cyclicShiftGBThetaSlide`,
`cyclicShiftGBThetaFrame`, `cyclicShiftMiddleTailΘ₈`). The brick GBΘᵐ `gbThetaMirror_core : cyclicShiftMirrorGBThetaSlide = cyclicShiftMirrorGBThetaFrame` is Region6fT16ᵐ;
the regrouping of the tail is Region6fT15m1–m4 and Region6fT15.

ASYMMETRY (the B1/B4 ↔ B2/B3 exchange of the mirror): CR's cut has B4's UNIT `η_{S',S,R'} ⊗ R` as the right frame and his frame side is `(pentVar₄)⁻¹` with one
cancellation; the mirror's cut has B4ᵐ's tail MATE inverted, `(blockBraidHalfRBackTail S R' R S')⁻¹`, which inserts `(R ⊗ a•_{R',S,S'}) ⊙ Back' ⊙ a_{R,R',Vᵐ}`, and the frame
side carries SU2's frame cell (C) `cyclicShiftBackFrame S R' R S'` inverted (FB-C at the letters `(S, R', R, S')`), besides `pentVar₃ R S S' R'` and the cancellation
`whiskerLeftEquivCounit R (assocCounit S S' R')` of its `R ⊗ a•_{S,S',R'}` against the tail's `R ⊗ a_{S,S',R'}`. CS (14:5xZ): B1's cells are in the Stage 3 vocabulary as is.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The slide side of brick GBΘᵐ on the left factor `R ⊗ −`: slide_Vᵐ's tail (to `R ⊗ b_{Vᵐ,R'}`, `Vᵐ = S ⊗ S'`), B4ᵐ's tail MATE inverted (inserting
`(R ⊗ a•_{R',S,S'}) ⊙ Back' ⊙ a_{R,R',Vᵐ}` — the right frame letter and the end of `g'ᵐ`), `pentVar₃ R S S' R'` on `a_{R,Vᵐ,R'}` (producing the left frame
`R ⊗ a•_{S,S',R'}`), then `blockBraidHalfRToWordR S S' R R'`'s `tensorLeftIso₃₃ R (hexS S S' R')`. -/
def cyclicShiftMirrorGBThetaSlide (R R' S S' : B) :
    assoc R (S ⊗ S') R' ≫ ((𝟙 R ⊗ₘ assoc S S' R') ≫ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S')) ≅
      ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R')) ≫ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫
        blockBraidBack S S' R R' ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R (S ⊗ S') R') (cyclicShiftMirrorSlideVTail R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R')) (blockBraidHalfRBackTail S R' R S').symm ≪⊗≫
    whiskerRightIso (pentVar₃ R S S' R') ((𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ blockBraidBack S S' R R' ≫ assoc R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R'))
      (whiskerRightIso (tensorLeftIso₃₃ R (hexS S S' R')) (blockBraidBack S S' R R' ≫ assoc R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- The frame side of brick GBΘᵐ: `pentVar₃ R S S' R'` on `a_{R,Vᵐ,R'}`, its `R ⊗ a•_{S,S',R'}` cancelled against the tail's `R ⊗ a_{S,S',R'}` by the left-whiskered
`whiskerLeftEquivCounit R (assocCounit S S' R')`, and the tail's `R ⊗ a_{R',S,S'}` turned into `Back' ⊙ a_{R,R',Vᵐ}` by SU2's frame cell (C) inverted,
`(cyclicShiftBackFrame S R' R S')⁻¹` under `(R ⊗ a•_{R',S,S'}) ◁` (FB-C at the letters `(S, R', R, S')`, B4ᵐ's tail mate) — no hexagon. -/
def cyclicShiftMirrorGBThetaFrame (R R' S S' : B) :
    assoc R (S ⊗ S') R' ≫ ((𝟙 R ⊗ₘ assoc S S' R') ≫ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S')) ≅
      ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R')) ≫ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫
        blockBraidBack S S' R R' ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (pentVar₃ R S S' R') ((𝟙 R ⊗ₘ assoc S S' R') ≫ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S')) ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R'))
      (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S S' R')) (((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S'))) ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')))
      (cyclicShiftBackFrame S R' R S').symm ≪⊗≫
    Iso.refl _

/-- `Xᵐ_Θ`'s tail with pair 6's cut as ONE cell `cyclicShiftMirrorGBThetaSlide` (the result of the five moves of Region6fT15m1–m3). -/
def cyclicShiftMirrorMiddleTailΘ₈ (R R' S S' : B) : cyclicShiftMirrorMid S S' R R' ≅ cyclicShiftMirrorOpenWord₅Θ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso ((braidNat (assoc R' S S') (𝟙 R)).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso ((cyclicShiftMirrorKillThetaRRest₂ R R' S S').symm) (braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorKSThetaRFrame R R' S S') (braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorSlideVMid R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ braid ((S ⊗ S') ⊗ R') R) (whiskerRightIso ((assocCounit R (S ⊗ S') R').symm) ((𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso (assocUnit (S ⊗ S') R' R) (braid ((S ⊗ S') ⊗ R') R ≫ assocInv R (S ⊗ S') R' ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) (whiskerRightIso (hexS (S ⊗ S') R' R) (assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) (whiskerRightIso ((blockBraidFrontHalfRHead S R' R S').symm) ((braid (S ⊗ S') R ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) (whiskerRightIso (assocUnit S S' (R ⊗ R')) (blockBraidFront S S' R R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ (braid (S ⊗ S') R ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorThetaPBpLHS R R' S S') (assocInv S S' (R ⊗ R') ≫ blockBraidFront S S' R R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ (braid (S ⊗ S') R ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R') ≫ blockBraidFront S S' R R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ (braid (S ⊗ S') R ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftMirrorGBThetaSlide R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R') ≫ blockBraidFront S S' R R') (whiskerRightIso (tensorRightIso₃₃ (hexS S S' R) R') (assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ blockBraidBack S S' R R' ≫ assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R') ≫ blockBraidFront S S' R R' ≫ ((𝟙 S ⊗ₘ braid S' R) ⊗ₘ 𝟙 R') ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ blockBraidBack S S' R R') ((assocUnit R R' (S ⊗ S')).symm) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
