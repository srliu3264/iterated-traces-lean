import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3PBp

/-!
# Region 6f₃e of the MIRROR mate identity: the Mᵐ-half, Stage 2, P2.3aᵐ — slide_Wᵐ's letter preparation exposed and brought next to `P'ᵐ`'s re-closing; PBᵐ's LHS

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3e` (md5 dcd455ba; generator `gen_region6f3e_mirror.py`). In `Yᵐ_M` the `P'ᵐ`-cells begin with
`strandBlockNestedRest⁻¹`, then `Λᵐ_R`'s core₄RestPre: thirteen cells on the letters AFTER `(a_{S',R,R'} ⊗ S) ⊙ (b_{S',Wᵐ} ⊗ S)` (`cyclicShiftMirrorRCoreSuffix`),
then the fused slide of `S`, whose first four cells — the fusion, `(trWhisk μ_Wᵐ S)⁻¹`, the unfusion, `trWhisk (hexR S' R R') S` — prepare exactly those two
letters (`cyclicShiftMirrorSlideWPrep`). One generic interchange (CS's `squarePaste_whiskerRight_trans`) separates the preparation from the slide of
`a•_{R,R',S'} ⊗ S` inside `cyclicShiftMirrorSlideWHex`; one iso-level interchange (CS's `whiskerIso_exchange_left_right`) moves it past the thirteen cells to sit
right after `strandBlockNestedRest⁻¹`: together they are PBᵐ's LHS `cyclicShiftMirrorPBLHS`.

* `cyclicShiftMirrorSlideWPrep₀`, `cyclicShiftMirrorSlideWPrep`, `cyclicShiftMirrorSlideWHexRest`, `slideWHexMirror_eq_prep`;
* `cyclicShiftMirrorSlideWStrand₂Rest`, `slideWStrandMirror₂Pre_split`; `cyclicShiftMirrorRCoreSuffix`, `lambdaRMirrorCore₄RestPre_regroup`;
* `cyclicShiftMirrorPBLHS` (PBᵐ's LHS), `cyclicShiftMirrorPPart₂`, `cyclicShiftMirrorMiddleM₁₂ : Word₀ᵐ ≅ Word₅ᵐ`, `middleMMirror_eq₁₂ : cyclicShiftMirrorMiddleM₁₁ = cyclicShiftMirrorMiddleM₁₂` — PROVED.

Dictionary of this module: CS's text letter for letter through the M-side atoms, the slide-W atoms of Region6e6ᵐ (`tlWhisk S e ↦ trWhisk eᵐ S`, `tensorLeftComp S x y ↦
tensorRightComp xᵐ yᵐ S`, `braidNat (𝟙 S) x ↦ braidNat xᵐ (𝟙 S)`; the fused letter `a•_{R',R,S'} ⊙ b_{W,S'} ↦ a_{S',R,R'} ⊙ b_{S',Wᵐ}`, `hexS R' R S' ↦ hexR S' R R'`), the
P'ᵐ-side letters `𝟙 S ⊗ₘ y ↦ yᵐ ⊗ₘ 𝟙 S`, node G′ ↦ node G at `(S', R, R', S)`, and the Stage-1 package `GFrame₁ ≪⊗≫ GFrame₂ ↦ cyclicShiftMirrorGUnits` (unwhiskered, as in
Region6f3aᵐ). The split, the regroupings and the two cited interchanges transcribe.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- slide_Wᵐ's letter preparation on the fused letter: `(trWhisk μ_Wᵐ S)⁻¹`, the unfusion, `trWhisk (hexR S' R R') S` — from `(a_{S',R,R'} ⊙ b_{S',Wᵐ}) ⊗ S` to
`(hexRTgt S' R R' ⊗ S) ⊙ (a•_{R,R',S'} ⊗ S)`. -/
def cyclicShiftMirrorSlideWPrep₀ (R R' S S' : B) :
    ((assoc S' R R' ≫ braid S' (R ⊗ R')) ⊗ₘ 𝟙 S) ≅ (hexRTgt S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) :=
  (trWhisk (cyclicShiftMirrorSlideWLetter R R' S') S).symm ≪≫
    (tensorRightComp (hexRSrc S' R R') (assocInv R R' S') S).symm ≪≫
    whiskerRightIso (trWhisk (hexR S' R R') S) (assocInv R R' S' ⊗ₘ 𝟙 S)

/-- slide_Wᵐ's letter preparation with the fusion in front: from `(a_{S',R,R'} ⊗ S) ⊙ (b_{S',Wᵐ} ⊗ S)` — `NFT`ᵐ's first two letters — to
`(hexRTgt S' R R' ⊗ S) ⊙ (a•_{R,R',S'} ⊗ S)`. The partner of `strandBlockNestedRest⁻¹`'s `(tensorRightIso₃₃ (hexR S' R R') S)⁻¹` (PBᵐ). -/
def cyclicShiftMirrorSlideWPrep (R R' S S' : B) :
    (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≅ (hexRTgt S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) :=
  tensorRightComp (assoc S' R R') (braid S' (R ⊗ R')) S ≪≫ cyclicShiftMirrorSlideWPrep₀ R R' S S'

/-- `cyclicShiftMirrorSlideWHex` after the preparation: the slides of the letters of `hexRTgt S' R R' ⊗ S` (with their unfusions) and of `a•_{R,R',S'} ⊗ S` across `S`,
the fusions, `(tlWhisk S (hexR S' R R'))⁻¹`, `tlWhisk S μ_Wᵐ` — the same cells as in `cyclicShiftMirrorSlideWHex`. -/
def cyclicShiftMirrorSlideWHexRest (R R' S S' : B) :
    ((hexRTgt S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) ≫ braid ((R ⊗ R') ⊗ S') S ≅ braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ (assoc S' R R' ≫ braid S' (R ⊗ R'))) :=
  squarePaste
      (          (whiskerRightIso (tensorRightComp (braid S' R ⊗ₘ 𝟙 R') (assoc R S' R' ≫ (𝟙 R ⊗ₘ braid S' R')) S).symm (braid (R ⊗ (R' ⊗ S')) S) ≪≫
            squarePaste (braidNat (braid S' R ⊗ₘ 𝟙 R') (𝟙 S))
              (whiskerRightIso (tensorRightComp (assoc R S' R') (𝟙 R ⊗ₘ braid S' R') S).symm (braid (R ⊗ (R' ⊗ S')) S) ≪≫
                squarePaste (braidNat (assoc R S' R') (𝟙 S)) (braidNat (𝟙 R ⊗ₘ braid S' R') (𝟙 S)) ≪≫
                whiskerLeftIso (braid ((R ⊗ S') ⊗ R') S) (tensorLeftComp S (assoc R S' R') (𝟙 R ⊗ₘ braid S' R'))) ≪≫
            whiskerLeftIso (braid ((S' ⊗ R) ⊗ R') S) (tensorLeftComp S (braid S' R ⊗ₘ 𝟙 R') (assoc R S' R' ≫ (𝟙 R ⊗ₘ braid S' R')))) ≪≫
          whiskerLeftIso (braid ((S' ⊗ R) ⊗ R') S) (tlWhisk S (hexR S' R R')).symm)
      (braidNat (assocInv R R' S') (𝟙 S)) ≪≫
    whiskerLeftIso (braid ((S' ⊗ R) ⊗ R') S) (tensorLeftComp S (hexRSrc S' R R') (assocInv R R' S')) ≪≫
    whiskerLeftIso (braid ((S' ⊗ R) ⊗ R') S) (tlWhisk S (cyclicShiftMirrorSlideWLetter R R' S'))

set_option maxHeartbeats 1000000 in
/-- slide_Wᵐ's hex form is the preparation (whiskered by the braid) followed by the rest: one interchange of `trWhisk (hexR S' R R') S` with the slide of
`a•_{R,R',S'} ⊗ S` (CS's generic `squarePaste_whiskerRight_trans`), then coherence. -/
theorem slideWHexMirror_eq_prep (R R' S S' : B) :
    cyclicShiftMirrorSlideWHex R R' S S' = whiskerRightIso (cyclicShiftMirrorSlideWPrep₀ R R' S S') (braid ((R ⊗ R') ⊗ S') S) ≪≫ cyclicShiftMirrorSlideWHexRest R R' S S' := by
  unfold cyclicShiftMirrorSlideWHex
  rw [squarePaste_whiskerRight_trans]
  ext
  simp only [cyclicShiftMirrorSlideWPrep₀, cyclicShiftMirrorSlideWHexRest, squarePaste_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The strand tail's pre-part after slide_Wᵐ's preparation. -/
def cyclicShiftMirrorSlideWStrand₂Rest (R R' S S' : B) :
    (((hexRTgt S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) ≫ braid ((R ⊗ R') ⊗ S') S) ≫ (assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ≅ (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R')) ≫ (hexSTgt S S' (R ⊗ R') ≫ assoc (R ⊗ R') S S') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso
      (cyclicShiftMirrorSlideWHexRest R R' S S' ≪⊗≫ whiskerLeftIso (braid ((S' ⊗ R) ⊗ R') S) (tensorLeftComp S (assoc S' R R') (braid S' (R ⊗ R'))).symm)
      (assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `cyclicShiftMirrorSlideWStrand₂Pre` is slide_Wᵐ's preparation (with its fusion) followed by the rest (`slideWHexMirror_eq_prep`; regrouping). -/
theorem slideWStrandMirror₂Pre_split (R R' S S' : B) :
    cyclicShiftMirrorSlideWStrand₂Pre R R' S S' =
      Iso.refl _ ≪⊗≫ whiskerRightIso (cyclicShiftMirrorSlideWPrep R R' S S') (braid ((R ⊗ R') ⊗ S') S ≫ assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ≪⊗≫ cyclicShiftMirrorSlideWStrand₂Rest R R' S S' := by
  unfold cyclicShiftMirrorSlideWStrand₂Pre cyclicShiftMirrorSlideWStrand₂Rest cyclicShiftMirrorSlideWPrep
  rw [slideWHexMirror_eq_prep]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `Λᵐ_R`'s core₄RestPre without its last cell (the fused slide) and without the common left whisker `(a_{S',R,R'} ⊗ S) ⊙ (b_{S',Wᵐ} ⊗ S)`, which its
thirteen cells do not touch (the mirror of CS's `cyclicShiftRCoreSuffix`). -/
def cyclicShiftMirrorRCoreSuffix (R R' S S' : B) :
    (assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S') ≅ braid ((R ⊗ R') ⊗ S') S ≫ assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) (assocUnit R R' (S ⊗ S')).symm ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) (assocCounit (R ⊗ R') S S').symm ≪⊗≫
    whiskerLeftIso ((assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S') (whiskerRightIso (whiskerRightEquivCounit (assocUnit R R' S).symm S').symm (assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso ((assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S')) (whiskerRightIso (syllepsisHexSStrandsWR R R' S S').symm ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso ((assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid R' S) ⊗ₘ 𝟙 S') ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S')) (whiskerRightIso (tensorRightIso₃₃ (hexR S R R') S').symm ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso ((assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S')) (whiskerRightIso (tensorRightIso₃₃ (hexS R R' S) S').symm (((assoc S R R' ⊗ₘ 𝟙 S') ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S')) ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso ((assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S') (whiskerRightIso (whiskerRightEquivCounit (assocUnit R R' S).symm S') ((braid (R ⊗ R') S ⊗ₘ 𝟙 S') ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso ((assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (braid (R ⊗ R') S ⊗ₘ 𝟙 S') ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerRightEquivCounit (assocUnit R R' S).symm S') (assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso ((assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (braid (R ⊗ R') S ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerRightEquivCounit (assocCounit S R R') S') ((braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso ((assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (braid (R ⊗ R') S ⊗ₘ 𝟙 S')) (whiskerRightIso (assocUnit S (R ⊗ R') S') ((braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ R') S' S) (whiskerRightIso (hexS (R ⊗ R') S' S).symm
        (assoc S (R ⊗ R') S' ≫ assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    (whiskerRightIso (assocUnit (R ⊗ R') S' S).symm
        (braid ((R ⊗ R') ⊗ S') S ≫ assocInv S (R ⊗ R') S' ≫ assoc S (R ⊗ R') S' ≫ assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫
          assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (braid ((R ⊗ R') ⊗ S') S) (whiskerRightIso (assocCounit S (R ⊗ R') S') (assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `Λᵐ_R`'s core₄RestPre regrouped: the thirteen cells under the whisker, then slide_Wᵐ's preparation, then the rest of the fused slide
(`slideWStrandMirror₂Pre_split`; coherence). -/
theorem lambdaRMirrorCore₄RestPre_regroup (R R' S S' : B) :
    cyclicShiftMirrorLambdaRCore₄RestPre R R' S S' =
      Iso.refl _ ≪⊗≫
        (whiskerLeftIso ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S)) (cyclicShiftMirrorRCoreSuffix R R' S S') ≪≫ whiskerRightIso (cyclicShiftMirrorSlideWPrep R R' S S') (braid ((R ⊗ R') ⊗ S') S ≫ assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
        cyclicShiftMirrorSlideWStrand₂Rest R R' S S' ≪⊗≫ Iso.refl _ := by
  unfold cyclicShiftMirrorLambdaRCore₄RestPre cyclicShiftMirrorRCoreSuffix
  rw [slideWStrandMirror₂Pre_split]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- PBᵐ's LHS: `P'ᵐ`'s second-stage re-closing `strandBlockNestedRest⁻¹` followed by slide_Wᵐ's preparation — from `strandBlockWord S' R R' S` to
`(hexRTgt S' R R' ⊗ S) ⊙ (a•_{R,R',S'} ⊗ S) ⊙ a_{Wᵐ,S',S} ⊙ (Wᵐ ⊗ b_{S',S}) ⊙ a_{R,R',Vᵐ}`. The mirror of CS's `cyclicShiftPBLHS` (RB's brick `pbLHS_eq_frame` is about the lower one). -/
def cyclicShiftMirrorPBLHS (R R' S S' : B) :
    strandBlockWord S' R R' S ≅ ((hexRTgt S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S') :=
  (strandBlockNestedRest S' R R' S).symm ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorSlideWPrep R R' S S') (assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≪⊗≫ Iso.refl _

/-- The `P'ᵐ`-cells of `Yᵐ_M` after PBᵐ's LHS: the thirteen cells of `Λᵐ_R`'s core₄RestPre under the prepared letters, the rest of the fused slide, the packaged B2ᵐ
units `cyclicShiftMirrorGUnits`. -/
def cyclicShiftMirrorPPart₂ (R R' S S' : B) :
    (((hexRTgt S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫ assocInv R R' (S ⊗ S') ≅ (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≫ (blockBraidFront S S' R R' ≫ blockBraidHalfL S S' R R' ≫ blockBraidBack S S' R R') :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((hexRTgt S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (cyclicShiftMirrorRCoreSuffix R R' S S') ≪⊗≫ cyclicShiftMirrorSlideWStrand₂Rest R R' S S' ≪⊗≫
    cyclicShiftMirrorGUnits R R' S S' ≪⊗≫ Iso.refl _

/-- `Mᵐ₁₂`: `Mᵐ₁₁` with PBᵐ's LHS `cyclicShiftMirrorPBLHS` as one cell, the rest of the `P'ᵐ`-cells after it. -/
def cyclicShiftMirrorMiddleM₁₂ (R R' S S' : B) : cyclicShiftMirrorOpenWord₀ R R' S S' ≅ cyclicShiftMirrorOpenWord₅ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R)
      (whiskerLeftIso (assocInv (S' ⊗ R) R' S) (whiskerRightIso (cyclicShiftMirrorPBLHS R R' S S') (assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso ((blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S) (cyclicShiftMirrorPPart₂ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorFPartKZ R R' S S') ((braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≫ (blockBraidFront S S' R R' ≫ blockBraidHalfL S S' R R' ≫ blockBraidBack S S' R R')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorMiddlePSide₅ R R' S S') (blockBraidFront S S' R R' ≫ blockBraidHalfL S S' R R' ≫ blockBraidBack S S' R R') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R')) (whiskerLeftIso (blockBraidFront S S' R R') (whiskerRightIso (blockBraidHalfLToWordL S S' R R') (blockBraidBack S S' R R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- P2.3aᵐ: `cyclicShiftMirrorMiddleM₁₁ = cyclicShiftMirrorMiddleM₁₂` (`lambdaRMirrorCore₄RestPre_regroup`, one iso-level interchange, coherence). -/
theorem middleMMirror_eq₁₂ (R R' S S' : B) : cyclicShiftMirrorMiddleM₁₁ R R' S S' = cyclicShiftMirrorMiddleM₁₂ R R' S S' := by
  unfold cyclicShiftMirrorMiddleM₁₁ cyclicShiftMirrorMiddleM₁₂ cyclicShiftMirrorPPart cyclicShiftMirrorPPart₂ cyclicShiftMirrorPBLHS
  rw [lambdaRMirrorCore₄RestPre_regroup, whiskerIso_exchange_left_right]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
