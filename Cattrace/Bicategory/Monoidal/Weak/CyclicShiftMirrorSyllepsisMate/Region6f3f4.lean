import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3f3

/-!
# Region 6f₃f₄ of the MIRROR mate identity: the Mᵐ-half, Stage 2, P2.4dᵐ — GBᵐ's LHS `cyclicShiftMirrorGBLHS` as one cell of `Yᵐ_M`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3f4` (md5 31c7fdfa; generator `gen_region6f3f4_mirror.py`). In `Mᵐ₁₃` the f'ᵐ-cells
(`cyclicShiftMirrorFPartKZ`) and the Pᵐ-side (`cyclicShiftMirrorMiddlePSide₅`) sit between B2ᵐ's packaged units and node F's second-stage opening of `g'ᵐ`,
`Front' ◁ blockBraidHalfLToWordL S S' R R' ▷ Back'`; they act on the letters left of `Front'`, the opening on `blockBraidHalfL S S' R R'`. One iso-level interchange
puts the opening first; `KitR²ᵐ`'s closing block, slide_Wᵐ's tail, the unfusion, B2ᵐ's units and the opening are then one cell, `cyclicShiftMirrorGBLHS`.

* `cyclicShiftMirrorPPart₄`, `cyclicShiftMirrorMiddleFP`, `cyclicShiftMirrorGUnitsCore` (B2ᵐ's units without the common braid whisker), `cyclicShiftMirrorGBLHS`
  (GBᵐ's LHS); `middleMMirror₁₃_regroup` (coherence);
* `cyclicShiftMirrorMiddleM₁₄ : Wordᵐ₀ ≅ Wordᵐ₅`, `middleMMirror_eq₁₄` — PROVED. With FBᵐ (Region6f3FB), PB'ᵐ (Region6f3PBpCore), PBᵐ and GBᵐ applied to `Mᵐ₁₄`,
  the mirror's Stage 2 is complete.

ASYMMETRY of this module (the B1/B4 ↔ B2/B3 exchange of the mirror, Region6f2fᵐ): CS's GB LHS carries B2's two frame cells `blockBraidHalfRBackTailMate`,
`blockBraidAssocFrontHalfRHead` inverted; in the mirror B2ᵐ's frame is the ONE packaged units cell `cyclicShiftMirrorGUnits` (a counit and four units), so
`cyclicShiftMirrorGBLHS` carries its braid-free core `cyclicShiftMirrorGUnitsCore`, and the regroup unfolds `cyclicShiftMirrorGUnits` and the core in place of
`cyclicShiftGFrame₁`, `cyclicShiftGFrame₂`. The brick GBᵐ is to be stated on `cyclicShiftMirrorGBLHS` as written here. Everything else transcribes through the
Stage-2 atoms (`blockBraidWordR R' R S' S ↦ blockBraidWordL S S' R R'` added).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The `P'ᵐ`-cells of `Yᵐ_M` before GBᵐ's cells: `P'ᵐ`'s re-closing is `cyclicShiftMirrorPBLHS` (Region6f3eᵐ); then `Aᵐ` and the left cells. -/
def cyclicShiftMirrorPPart₄ (R R' S S' : B) :
    (((hexRTgt S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫ assocInv R R' (S ⊗ S') ≅ (braid ((S' ⊗ R) ⊗ R') S ≫ (((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R'))) ≫ (𝟙 S ⊗ₘ assocInv R R' S'))) ≫ assocInv S (R ⊗ R') S' ≫ ((assocInv S R R' ⊗ₘ 𝟙 S') ≫ (((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S')) ≫ (assocInv R R' S ⊗ₘ 𝟙 S')) ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((hexRTgt S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (cyclicShiftMirrorRCoreSuffixA R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorPPartLeft R R' S S') (((assocInv S R R' ⊗ₘ 𝟙 S') ≫ (((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S')) ≫ (assocInv R R' S ⊗ₘ 𝟙 S')) ≫ assoc (R ⊗ R') S S') ≪⊗≫ Iso.refl _

/-- The f'ᵐ- and Pᵐ-cells of `Yᵐ_M` as one iso on the left factor: FBᵐ's LHS `cyclicShiftMirrorFPartKZ` (whiskered), then the Pᵐ-side
`cyclicShiftMirrorMiddlePSide₅` (Region6f3PBpᵐ, with brick PB'ᵐ applied). -/
def cyclicShiftMirrorMiddleFP (R R' S S' : B) :
    ((blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S) ≫ ((braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R')) ≫ assocInv S S' (R ⊗ R')) ≅ assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R') :=
  whiskerRightIso (cyclicShiftMirrorFPartKZ R R' S S') ((braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R')) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫ cyclicShiftMirrorMiddlePSide₅ R R' S S'

/-- B2ᵐ's packaged units `cyclicShiftMirrorGUnits` (Region6f2fᵐ) without the common left whisker `b_{(S'⊗R)⊗R',S}`, which its cells do not touch: the counit
`ε⁻¹_{S,S',Wᵐ}` and the four unit cells of B2ᵐ, from `(S ⊗ a_{S',R,R'}) ⊙ hexSTgt S S' Wᵐ ⊙ a_{Wᵐ,S,S'}` to `(S ⊗ a_{S',R,R'}) ⊙ a•_{S,S',Wᵐ} ⊙ Front' ⊙ blockBraidHalfL S S' R R' ⊙ Back'`.
The mirror's counterpart of CS's two frame cells `blockBraidHalfRBackTailMate`, `blockBraidAssocFrontHalfRHead` (inverted) inside GB's LHS. -/
def cyclicShiftMirrorGUnitsCore (R R' S S' : B) :
    (𝟙 S ⊗ₘ assoc S' R R') ≫ (hexSTgt S S' (R ⊗ R') ≫ assoc (R ⊗ R') S S') ≅ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≫ (blockBraidFront S S' R R' ≫ blockBraidHalfL S S' R R' ≫ blockBraidBack S S' R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (𝟙 S ⊗ₘ assoc S' R R') (whiskerRightIso (assocCounit S S' (R ⊗ R')).symm (hexSTgt S S' (R ⊗ R') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))
      ((Iso.refl ((assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ braid S' (R ⊗ R')) ≫ assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S')) ≫ assoc (R ⊗ R') S S') ≪⊗≫ (whiskerLeftIso (assoc S S' (R ⊗ R')) (whiskerRightIso (whiskerLeftEquivCounit S (assocCounit S' R R')).symm (hexSTgt S S' (R ⊗ R') ≫ assoc (R ⊗ R') S S'))) ≪⊗≫ (whiskerLeftIso (assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R')) (whiskerRightIso (assocCounit S (S' ⊗ R) R').symm ((𝟙 S ⊗ₘ assoc S' R R') ≫ hexSTgt S S' (R ⊗ R') ≫ assoc (R ⊗ R') S S'))) ≪⊗≫ (whiskerLeftIso (blockBraidFront S S' R R' ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ hexSTgt S S' (R ⊗ R')) (whiskerRightIso (whiskerRightEquivCounit (assocUnit R R' S).symm S').symm (assoc (R ⊗ R') S S'))) ≪⊗≫ (whiskerLeftIso (blockBraidFront S S' R R' ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ hexSTgt S S' (R ⊗ R') ≫ (assoc R R' S ⊗ₘ 𝟙 S')) (whiskerRightIso (assocUnit R (R' ⊗ S) S') ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S'))) ≪⊗≫ Iso.refl (blockBraidFront S S' R R' ≫ blockBraidHalfL S S' R R' ≫ blockBraidBack S S' R R') :
        (assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ braid S' (R ⊗ R')) ≫ assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S')) ≫ assoc (R ⊗ R') S S' ≅ blockBraidFront S S' R R' ≫ blockBraidHalfL S S' R R' ≫ blockBraidBack S S' R R')) ≪⊗≫
    Iso.refl _

/-- GBᵐ's LHS: `KitR²ᵐ`'s closing block, slide_Wᵐ's tail, the unfusion, B2ᵐ's units (`cyclicShiftMirrorGUnitsCore`), node F's second-stage opening of `g'ᵐ`
(`blockBraidHalfLToWordL S S' R R'`) — the mirror of CS's `cyclicShiftGBLHS`, whose two B2 frame cells are here the packaged units cell. The brick GBᵐ
(the mirror of RB's `gbLHS_eq_frame`) says it is a frame cell. -/
def cyclicShiftMirrorGBLHS (R R' S S' : B) :
    (((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R'))) ≫ (𝟙 S ⊗ₘ assocInv R R' S')) ≫ assocInv S (R ⊗ R') S' ≫ ((assocInv S R R' ⊗ₘ 𝟙 S') ≫ (((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S')) ≫ (assocInv R R' S ⊗ₘ 𝟙 S')) ≫ assoc (R ⊗ R') S S' ≅ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≫ blockBraidFront S S' R R' ≫ blockBraidWordL S S' R R' ≫ blockBraidBack S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R'))) ≫ (𝟙 S ⊗ₘ assocInv R R' S')) ≫ assocInv S (R ⊗ R') S') (whiskerRightIso (cyclicShiftMirrorKitR2CloseCore R R' S S') (assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorSlideWHexTail R R' S S') (assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ≪⊗≫
    whiskerRightIso (tensorLeftComp S (assoc S' R R') (braid S' (R ⊗ R'))).symm (assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ≪⊗≫
    cyclicShiftMirrorGUnitsCore R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) (whiskerLeftIso (blockBraidFront S S' R R') (whiskerRightIso (blockBraidHalfLToWordL S S' R R') (blockBraidBack S S' R R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `Mᵐ₁₃` regrouped: `P'ᵐ`'s re-closing, the `P'ᵐ`-cells before GBᵐ, GBᵐ's cells in context, then the f'ᵐ/Pᵐ-cells and `g'ᵐ`'s opening as a composable pair
(`cyclicShiftMirrorGUnits` and its core unfolded; coherence). -/
theorem middleMMirror₁₃_regroup (R R' S S' : B) :
    cyclicShiftMirrorMiddleM₁₃ R R' S S' =
      Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R)
      (whiskerLeftIso (assocInv (S' ⊗ R) R' S) (whiskerRightIso (cyclicShiftMirrorPBLHS R R' S S') (assocInv R R' (S ⊗ S')))) ≪⊗≫
        whiskerLeftIso (((blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S)) (cyclicShiftMirrorPPart₄ R R' S S') ≪⊗≫
        whiskerLeftIso (((blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S) ≫ (braid ((S' ⊗ R) ⊗ R') S ≫ (((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R'))) ≫ (𝟙 S ⊗ₘ assocInv R R' S'))) ≫ assocInv S (R ⊗ R') S') (whiskerRightIso (cyclicShiftMirrorKitR2CloseCore R R' S S') (assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (((blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S)) (whiskerRightIso (whiskerLeftIso (braid ((S' ⊗ R) ⊗ R') S) (cyclicShiftMirrorSlideWHexTail R R' S S')) (assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (((blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S)) (whiskerRightIso (whiskerLeftIso (braid ((S' ⊗ R) ⊗ R') S) (tensorLeftComp S (assoc S' R R') (braid S' (R ⊗ R'))).symm) (assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (((blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S) ≫ braid ((S' ⊗ R) ⊗ R') S) (cyclicShiftMirrorGUnitsCore R R' S S') ≪⊗≫
        (whiskerRightIso (cyclicShiftMirrorMiddleFP R R' S S') (blockBraidFront S S' R R' ≫ blockBraidHalfL S S' R R' ≫ blockBraidBack S S' R R') ≪≫
          whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R')) (whiskerLeftIso (blockBraidFront S S' R R') (whiskerRightIso (blockBraidHalfLToWordL S S' R R') (blockBraidBack S S' R R')))) ≪⊗≫
        Iso.refl _ := by
  unfold cyclicShiftMirrorMiddleM₁₃ cyclicShiftMirrorPPart₃ cyclicShiftMirrorPPart₄ cyclicShiftMirrorMiddleFP cyclicShiftMirrorGUnits cyclicShiftMirrorGUnitsCore
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `Mᵐ₁₄`: `Mᵐ₁₃` with GBᵐ's LHS `cyclicShiftMirrorGBLHS` as one cell, before the f'ᵐ- and Pᵐ-cells. -/
def cyclicShiftMirrorMiddleM₁₄ (R R' S S' : B) : cyclicShiftMirrorOpenWord₀ R R' S S' ≅ cyclicShiftMirrorOpenWord₅ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R)
      (whiskerLeftIso (assocInv (S' ⊗ R) R' S) (whiskerRightIso (cyclicShiftMirrorPBLHS R R' S S') (assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (((blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S)) (cyclicShiftMirrorPPart₄ R R' S S') ≪⊗≫
    whiskerLeftIso (((blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S) ≫ braid ((S' ⊗ R) ⊗ R') S) (cyclicShiftMirrorGBLHS R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorMiddleFP R R' S S') (blockBraidFront S S' R R' ≫ blockBraidWordL S S' R R' ≫ blockBraidBack S S' R R') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- P2.4dᵐ: `cyclicShiftMirrorMiddleM₁₃ = cyclicShiftMirrorMiddleM₁₄` (`middleMMirror₁₃_regroup`, one iso-level interchange of `g'ᵐ`'s opening with the f'ᵐ/Pᵐ-cells,
coherence). -/
theorem middleMMirror_eq₁₄ (R R' S S' : B) : cyclicShiftMirrorMiddleM₁₃ R R' S S' = cyclicShiftMirrorMiddleM₁₄ R R' S S' := by
  rw [middleMMirror₁₃_regroup, ← whiskerIso_exchange_left_right]
  unfold cyclicShiftMirrorMiddleM₁₄ cyclicShiftMirrorGBLHS
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
