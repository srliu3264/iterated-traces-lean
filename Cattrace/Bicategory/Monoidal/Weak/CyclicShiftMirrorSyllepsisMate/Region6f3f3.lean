import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3f1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3f2

/-!
# Region 6f₃f₃ of the MIRROR mate identity: the Mᵐ-half, Stage 2, P2.4cᵐ — `KitR²ᵐ`'s closing block moved next to slide_Wᵐ's tail

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3f3` (md5 56bdf290; generator `gen_region6f3f3_mirror.py`). After Region6f3f₁ᵐ/f₂ᵐ the
`P'ᵐ`-cells of `Yᵐ_M` are: `Aᵐ` (the un-kill with the closing of `hexSTgt R' R S ⊗ S'`), `KitR²ᵐ`'s closing block (on the letters
`(a•_{S,R,R'} ⊗ S') ⊙ (hexRTgt S R R' ⊗ S') ⊙ (a•_{R,R',S} ⊗ S')`), `Bᵐ` and slide_Wᵐ's letter slides (on the letters LEFT of them), slide_Wᵐ's tail, the unfusion,
B2ᵐ's packaged units `cyclicShiftMirrorGUnits`. One iso-level interchange (CS's generic `whiskerIso_exchange_left_right`) moves the closing block past `Bᵐ` and
the letter slides (`cyclicShiftMirrorPPartLeft`), so that GBᵐ's cells — the closing block, slide_Wᵐ's tail, the unfusion, B2ᵐ's units,
`blockBraidHalfLToWordL S S' R R'` — are contiguous but for the f'ᵐ- and Pᵐ-cells, which Region6f3f₄ᵐ passes.

* `cyclicShiftMirrorRCoreSuffixBL`, `rCoreSuffixBMirror_eq_left`; `cyclicShiftMirrorPPartLeft`; `pPartMirror₂_regroup` (coherence);
* `cyclicShiftMirrorPPart₃`, `pPartMirror₂_eq₃`; `cyclicShiftMirrorMiddleM₁₃ : Wordᵐ₀ ≅ Wordᵐ₅`, `middleMMirror_eq₁₃` — PROVED.

Dictionary of this module: the Stage-2 atoms of Regions 6f3eᵐ–6f3f₂ᵐ (the W-side letters under `S` and `S'`, `KitR²ᵐ`'s letters `… ⊗ S'`, node G′ ↦ node G at
`(S', R, R', S)`), and the Stage-1 package `cyclicShiftGFrame₁ ≪⊗≫ cyclicShiftGFrame₂ ↦ cyclicShiftMirrorGUnits` (B2ᵐ's frame is the packaged units cell of
Region6f2fᵐ, the B1/B4 ↔ B2/B3 exchange of the mirror); the interchange transcribes.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `cyclicShiftMirrorRCoreSuffixB` without the right factor `(b_{S,Wᵐ} ⊗ S') ⊙ a_{Wᵐ,S,S'}`, which its cells do not touch (the mirror of CS's
`cyclicShiftRCoreSuffixBL`): the four cells of `Bᵐ` on the letters left of it. -/
def cyclicShiftMirrorRCoreSuffixBL (R R' S S' : B) :
    (assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (braid (R ⊗ R') S ⊗ₘ 𝟙 S') ≅ braid ((R ⊗ R') ⊗ S') S ≫ assocInv S (R ⊗ R') S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (braid (R ⊗ R') S ⊗ₘ 𝟙 S')) (assocUnit S (R ⊗ R') S') ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ R') S' S) (whiskerRightIso (hexS (R ⊗ R') S' S).symm (assoc S (R ⊗ R') S' ≫ assocInv S (R ⊗ R') S')) ≪⊗≫
    whiskerRightIso (assocUnit (R ⊗ R') S' S).symm (braid ((R ⊗ R') ⊗ S') S ≫ assocInv S (R ⊗ R') S' ≫ assoc S (R ⊗ R') S' ≫ assocInv S (R ⊗ R') S') ≪⊗≫
    whiskerLeftIso (braid ((R ⊗ R') ⊗ S') S) (whiskerRightIso (assocCounit S (R ⊗ R') S') (assocInv S (R ⊗ R') S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `cyclicShiftMirrorRCoreSuffixB` is its left part whiskered by `(b_{S,Wᵐ} ⊗ S') ⊙ a_{Wᵐ,S,S'}` (coherence). -/
theorem rCoreSuffixBMirror_eq_left (R R' S S' : B) :
    cyclicShiftMirrorRCoreSuffixB R R' S S' = Iso.refl _ ≪⊗≫ whiskerRightIso (cyclicShiftMirrorRCoreSuffixBL R R' S S') ((braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ≪⊗≫ Iso.refl _ := by
  unfold cyclicShiftMirrorRCoreSuffixB cyclicShiftMirrorRCoreSuffixBL
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The `P'ᵐ`-cells between `KitR²ᵐ`'s closing block and slide_Wᵐ's tail, on the letters left of the block: `Bᵐ`'s four cells and slide_Wᵐ's letter slides
(`cyclicShiftMirrorSlideWHexMid`). -/
def cyclicShiftMirrorPPartLeft (R R' S S' : B) :
    ((hexRTgt S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) ≫ ((assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (braid (R ⊗ R') S ⊗ₘ 𝟙 S')) ≅ (braid ((S' ⊗ R) ⊗ R') S ≫ (((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R'))) ≫ (𝟙 S ⊗ₘ assocInv R R' S'))) ≫ assocInv S (R ⊗ R') S' :=
  whiskerLeftIso ((hexRTgt S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (cyclicShiftMirrorRCoreSuffixBL R R' S S') ≪⊗≫ whiskerRightIso (cyclicShiftMirrorSlideWHexMid R R' S S') (assocInv S (R ⊗ R') S')

set_option maxHeartbeats 1000000 in
/-- `cyclicShiftMirrorPPart₂` regrouped: `Aᵐ`, then the closing block and the left cells as a composable pair, then slide_Wᵐ's tail, the unfusion, B2ᵐ's packaged
units (`rCoreSuffixMirror_split`, `rCoreSuffixBMirror_eq_left`, `slideWHexRestMirror_eq_tail`; coherence). -/
theorem pPartMirror₂_regroup (R R' S S' : B) :
    cyclicShiftMirrorPPart₂ R R' S S' =
      Iso.refl _ ≪⊗≫ whiskerLeftIso ((hexRTgt S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (cyclicShiftMirrorRCoreSuffixA R R' S S') ≪⊗≫
        (whiskerLeftIso (((hexRTgt S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) ≫ ((assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (braid (R ⊗ R') S ⊗ₘ 𝟙 S'))) (whiskerRightIso (cyclicShiftMirrorKitR2CloseCore R R' S S') (assoc (R ⊗ R') S S')) ≪≫ whiskerRightIso (cyclicShiftMirrorPPartLeft R R' S S') ((braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
        whiskerRightIso (whiskerLeftIso (braid ((S' ⊗ R) ⊗ R') S) (cyclicShiftMirrorSlideWHexTail R R' S S')) (assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ≪⊗≫
        whiskerRightIso (whiskerLeftIso (braid ((S' ⊗ R) ⊗ R') S) (tensorLeftComp S (assoc S' R R') (braid S' (R ⊗ R'))).symm) (assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ≪⊗≫
        cyclicShiftMirrorGUnits R R' S S' ≪⊗≫ Iso.refl _ := by
  unfold cyclicShiftMirrorPPart₂ cyclicShiftMirrorSlideWStrand₂Rest cyclicShiftMirrorPPartLeft
  rw [rCoreSuffixMirror_split, rCoreSuffixBMirror_eq_left, slideWHexRestMirror_eq_tail]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The `P'ᵐ`-cells of `Yᵐ_M` with `KitR²ᵐ`'s closing block moved next to slide_Wᵐ's tail. -/
def cyclicShiftMirrorPPart₃ (R R' S S' : B) :
    (((hexRTgt S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫ assocInv R R' (S ⊗ S') ≅ (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≫ (blockBraidFront S S' R R' ≫ blockBraidHalfL S S' R R' ≫ blockBraidBack S S' R R') :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((hexRTgt S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (cyclicShiftMirrorRCoreSuffixA R R' S S') ≪⊗≫
    (whiskerRightIso (cyclicShiftMirrorPPartLeft R R' S S') (((assocInv S R R' ⊗ₘ 𝟙 S') ≫ (((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S')) ≫ (assocInv R R' S ⊗ₘ 𝟙 S')) ≫ assoc (R ⊗ R') S S') ≪≫ whiskerLeftIso ((braid ((S' ⊗ R) ⊗ R') S ≫ (((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R'))) ≫ (𝟙 S ⊗ₘ assocInv R R' S'))) ≫ assocInv S (R ⊗ R') S') (whiskerRightIso (cyclicShiftMirrorKitR2CloseCore R R' S S') (assoc (R ⊗ R') S S'))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (braid ((S' ⊗ R) ⊗ R') S) (cyclicShiftMirrorSlideWHexTail R R' S S')) (assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ≪⊗≫
    whiskerRightIso (whiskerLeftIso (braid ((S' ⊗ R) ⊗ R') S) (tensorLeftComp S (assoc S' R R') (braid S' (R ⊗ R'))).symm) (assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ≪⊗≫
    cyclicShiftMirrorGUnits R R' S S' ≪⊗≫ Iso.refl _

/-- P2.4cᵐ: `cyclicShiftMirrorPPart₂ = cyclicShiftMirrorPPart₃` (the regrouping, one iso-level interchange — CS's generic `whiskerIso_exchange_left_right`). -/
theorem pPartMirror₂_eq₃ (R R' S S' : B) : cyclicShiftMirrorPPart₂ R R' S S' = cyclicShiftMirrorPPart₃ R R' S S' := by
  rw [pPartMirror₂_regroup, whiskerIso_exchange_left_right]
  rfl

/-- `Mᵐ₁₃`: `Mᵐ₁₂` with `KitR²ᵐ`'s closing block next to slide_Wᵐ's tail. -/
def cyclicShiftMirrorMiddleM₁₃ (R R' S S' : B) : cyclicShiftMirrorOpenWord₀ R R' S S' ≅ cyclicShiftMirrorOpenWord₅ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R)
      (whiskerLeftIso (assocInv (S' ⊗ R) R' S) (whiskerRightIso (cyclicShiftMirrorPBLHS R R' S S') (assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso ((blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S) (cyclicShiftMirrorPPart₃ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorFPartKZ R R' S S') ((braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≫ (blockBraidFront S S' R R' ≫ blockBraidHalfL S S' R R' ≫ blockBraidBack S S' R R')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorMiddlePSide₅ R R' S S') (blockBraidFront S S' R R' ≫ blockBraidHalfL S S' R R' ≫ blockBraidBack S S' R R') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R')) (whiskerLeftIso (blockBraidFront S S' R R') (whiskerRightIso (blockBraidHalfLToWordL S S' R R') (blockBraidBack S S' R R'))) ≪⊗≫
    Iso.refl _

/-- P2.4cᵐ: `cyclicShiftMirrorMiddleM₁₂ = cyclicShiftMirrorMiddleM₁₃` (`pPartMirror₂_eq₃`). -/
theorem middleMMirror_eq₁₃ (R R' S S' : B) : cyclicShiftMirrorMiddleM₁₂ R R' S S' = cyclicShiftMirrorMiddleM₁₃ R R' S S' := by
  unfold cyclicShiftMirrorMiddleM₁₂ cyclicShiftMirrorMiddleM₁₃
  rw [pPartMirror₂_eq₃]

end BraidedMonoidalBicategory
end Cattrace
