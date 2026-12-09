import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT5

/-!
# Region 6f of the MIRROR mate identity, Θᵐ-half, Stage 1, move S1.4Θᵐ — the g'ᵐ-openings cancel

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT6` (md5 c19335c8; generator `gen_region6fT6_mirror.py`). In `cyclicShiftMirrorMiddleTailΘ₁`,
`(Θᵐ_R'³₃)`'s rest inverted ends with S4 inverted — brick B4ᵐ inverted. NOT a transcription: CR's R4 is BB's units lemma (B4 solved for the chain cell: node F's
opening of `g'`, then four unit cells), whose inverse is the g'-closing proper followed by the four units; BB's B4ᵐ is `varSrcLast η_{R,R',Vᵐ} (F'open ≪⊗≫ Head' ≪⊗≫
Tail' ≪⊗≫ 𝟙)` (CR's B1 pattern at `(S, R', R, S')`), whose inverse is `Tail'⁻¹ ▷ a•_{R,R',Vᵐ}`, `Head'⁻¹ ▷ a•`, the g'ᵐ-closing proper `F'open⁻¹ ▷ a•` (node F's
HalfR-opening of `g'ᵐ` inverted, under `a_{R,R',Vᵐ} ≫ a•_{R,R',Vᵐ}`) and then the unit cell `g'ᵐ ◁ η⁻¹_{R,R',Vᵐ}`. So the closing first passes `η⁻¹` (one pinned
interchange, `whisker_exchange CLOSE η⁻¹`: they act on `g'ᵐ` and on the pair `a ≫ a•`), then the two Pᵐ-cells left by S1.5Θᵐ (`η_{S,S',Wᵐ}`, `a• ◁ strandBlockNestedRest ▷ a•`;
CR's two interchanges), and the `FramedIso`/`FramedToHalfR` pairs cancel against `O₅Θᵐ`'s opening of `g'ᵐ`: B4ᵐ's two mate cells (inverted), the unit cell
`(prefix ≫ Front' ≫ HalfR' ≫ Back') ◁ η⁻¹` and `Front' ◁ blockBraidHalfRToWordR ▷ Back'` remain — where CR keeps his four units.

* `cyclicShiftMirrorThetaRRest₄ : W₅ᵐ ⊙ (Gᵐ-word ⊙ a•_{R,R',Vᵐ}) ≅ Midᵐ` — `Θᵐ_R'³₃` after S4 (the S5 trio, S6 at strand level, S7, S8), BB's own text;
  `thetaRMirrorRest₃_split : cyclicShiftMirrorThetaRRest₃ = S4 (B4ᵐ's cell) ≪⊗≫ cyclicShiftMirrorThetaRRest₄` (coherence);
* `cyclicShiftMirrorMiddleTailΘ₂ : Midᵐ ≅ Word₅Θᵐ` — the tail after S1.4Θᵐ: `(cyclicShiftMirrorThetaRRest₄)⁻¹`, B4ᵐ's two mates inverted (`▷ a•_{R,R',Vᵐ}`), the unit cell,
  the two Pᵐ-cells, then `Front' ◁ blockBraidHalfRToWordR S S' R R' ▷ Back'`;
* `middleThetaMirror_tail₂ : cyclicShiftMirrorMiddleTailΘ₁ = cyclicShiftMirrorMiddleTailΘ₂` (THREE pinned `whisker_exchange`s — `η⁻¹`, then the two Pᵐ-cells — one cancellation, coherence);
* `cyclicShiftMirrorMiddleΘ₅ := cyclicShiftMirrorMiddleHeadΘ₃ ≪≫ cyclicShiftMirrorMiddleTailΘ₂`, `middleThetaMirror_eq₅ : cyclicShiftMirrorMiddleΘ₄ = cyclicShiftMirrorMiddleΘ₅`,
  `middleThetaMirror_eq_stage1 : cyclicShiftMirrorMiddleΘ = cyclicShiftMirrorMiddleΘ₅` — the end of Stage 1Θᵐ (`Yᵐ_Θ`).

Dictionary of this module: the Θ-R atoms of the mirror Region6fT5 (g'ᵐ opened RIGHT-first: CR's L-forms at `(R', R, S', S)` ↦ R-forms at `(S, S', R, R')`; G′ ↦ G);
CR's four units ↦ B4ᵐ's two mates inverted + the unit cell of `varSrcLast`; CR's two interchanges ↦ three. The cancellation `hpair` and the final `rw` transcribe.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `Θᵐ_R'³₃` after S4: the S5 trio, S6 at strand level (6e₁₂ᵐ), S7, S8 (the suffix of BB's `cyclicShiftMirrorThetaRRest₃`). -/
def cyclicShiftMirrorThetaRRest₄ (R R' S S' : B) :
    (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) ≫ ((assocInv (S ⊗ S') R R' ≫ (braid (S ⊗ S') R ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R')) ≫ assocInv R R' (S ⊗ S')) ≅ cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    -- S5: `R⁻¹`
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫
        assoc (S ⊗ S') R' R)
      (whiskerRightIso (hexS (S ⊗ S') R' R).symm
        (assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- S5: the two cancellations
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R))
      (whiskerRightIso (assocUnit (S ⊗ S') R' R).symm
        (braid ((S ⊗ S') ⊗ R') R ≫ assocInv R (S ⊗ S') R' ≫ assoc R (S ⊗ S') R' ≫
          (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫
        braid ((S ⊗ S') ⊗ R') R)
      (whiskerRightIso (assocCounit R (S ⊗ S') R')
        ((𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- S6 at strand level
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R))
      (whiskerRightIso (cyclicShiftMirrorThetaSlideVHex R R' S S').symm (assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- S7
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R))
      (whiskerRightIso (cyclicShiftMirrorKillThetaR R R' S S')
        (braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- S8
    whiskerLeftIso (assocInv (R' ⊗ S) S' R)
      (whiskerRightIso (braidNat (assoc R' S S') (𝟙 R)) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- `cyclicShiftMirrorThetaRRest₃` is S4 (brick B4ᵐ: `varSrcLast η_{R,R',Vᵐ}` of node F's HalfR-opening with the two mate frame cells) followed by `cyclicShiftMirrorThetaRRest₄`. -/
theorem thetaRMirrorRest₃_split (R R' S S' : B) :
    cyclicShiftMirrorThetaRRest₃ R R' S S' =
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫
        assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R))
      (varSrcLast (assocUnit R R' (S ⊗ S'))
        (whiskerRightIso (blockBraidFramedIso S S' R R' ≪≫
            whiskerLeftIso (blockBraidFront S S' R R')
              (whiskerRightIso (blockBraidFramedToHalfR S S' R R') (blockBraidBack S S' R R')))
          (assoc R R' (S ⊗ S')) ≪⊗≫
        whiskerRightIso (blockBraidFrontHalfRHead S R' R S')
          (hexRTgt (S ⊗ S') R R' ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ blockBraidBack S S' R R' ≫ assoc R R' (S ⊗ S')) ≪⊗≫
        whiskerLeftIso (assocInv (S ⊗ S') R R' ≫ hexRTgt (S ⊗ S') R R') (blockBraidHalfRBackTail S R' R S') ≪⊗≫
        Iso.refl (assocInv (S ⊗ S') R R' ≫ (braid (S ⊗ S') R ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫
          (𝟙 R ⊗ₘ braid (S ⊗ S') R')))) ≪⊗≫
      cyclicShiftMirrorThetaRRest₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaRRest₃ cyclicShiftMirrorThetaRRest₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The tail of `Xᵐ_Θ` after S1.4Θᵐ: the rest inverted, B4ᵐ's two mates inverted (`▷ a•_{R,R',Vᵐ}`), the unit cell `η⁻¹_{R,R',Vᵐ}`, the two Pᵐ-cells,
`Front' ◁ HalfRToWordR ▷ Back'`. -/
def cyclicShiftMirrorMiddleTailΘ₂ (R R' S S' : B) :
    cyclicShiftMirrorMid S S' R R' ≅ cyclicShiftMirrorOpenWord₅Θ R R' S S' :=
  (cyclicShiftMirrorThetaRRest₄ R R' S S').symm ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R))
      (whiskerRightIso
        (Iso.refl (assocInv (S ⊗ S') R R' ≫ (braid (S ⊗ S') R ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R')) ≪⊗≫ (whiskerLeftIso (assocInv (S ⊗ S') R R' ≫ hexRTgt (S ⊗ S') R R') (blockBraidHalfRBackTail S R' R S')).symm ≪⊗≫ (whiskerRightIso (blockBraidFrontHalfRHead S R' R S') (hexRTgt (S ⊗ S') R R' ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ blockBraidBack S S' R R' ≫ assoc R R' (S ⊗ S'))).symm ≪⊗≫
          Iso.refl ((blockBraidFront S S' R R' ≫ blockBraidHalfR S S' R R' ≫ blockBraidBack S S' R R') ≫ assoc R R' (S ⊗ S')))
        (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) ≫ blockBraidFront S S' R R' ≫ blockBraidHalfR S S' R R' ≫ blockBraidBack S S' R R') (assocUnit R R' (S ⊗ S')).symm ≪⊗≫
    whiskerRightIso
      (whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) (assocUnit S S' (R ⊗ R')))
      (blockBraidFront S S' R R' ≫ blockBraidHalfR S S' R R' ≫ blockBraidBack S S' R R') ≪⊗≫
    whiskerRightIso
      (whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (strandBlockNestedRest R' S S' R) (assocInv S S' (R ⊗ R'))))
      (blockBraidFront S S' R R' ≫ blockBraidHalfR S S' R R' ≫ blockBraidBack S S' R R') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R'))
      (whiskerLeftIso (blockBraidFront S S' R R') (whiskerRightIso (blockBraidHalfRToWordR S S' R R') (blockBraidBack S S' R R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- S1.4Θᵐ: the g'ᵐ-closing proper past `η⁻¹_{R,R',Vᵐ}`, then past `η_{S,S',Wᵐ}` and `strandBlockNestedRest` (three pinned interchanges), then
`blockBraidFramedIso⁻¹ ; blockBraidFramedIso` and `blockBraidFramedToHalfR⁻¹ ; blockBraidFramedToHalfR` cancel. -/
theorem middleThetaMirror_tail₂ (R R' S S' : B) : cyclicShiftMirrorMiddleTailΘ₁ R R' S S' = cyclicShiftMirrorMiddleTailΘ₂ R R' S S' := by
  have hpair : (blockBraidFront S S' R R' ◁ ((blockBraidFramedToHalfR S S' R R').inv ▷ blockBraidBack S S' R R') ≫ (blockBraidFramedIso S S' R R').inv) ≫ ((blockBraidFramedIso S S' R R').hom ≫ blockBraidFront S S' R R' ◁ (((blockBraidFramedToHalfR S S' R R').hom ≫ (blockBraidHalfRToWordR S S' R R').hom) ▷ blockBraidBack S S' R R')) =
      blockBraidFront S S' R R' ◁ ((blockBraidHalfRToWordR S S' R R').hom ▷ blockBraidBack S S' R R') := by
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp, ← comp_whiskerRight, Iso.inv_hom_id_assoc]
  unfold cyclicShiftMirrorMiddleTailΘ₁ cyclicShiftMirrorMiddleTailΘ₂
  rw [thetaRMirrorRest₃_split]
  ext
  simp only [varSrcLast, blockBraidOpenR, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  calc _ = 𝟙 (cyclicShiftMirrorMid S S' R R') ⊗≫ (cyclicShiftMirrorThetaRRest₄ R R' S S').inv ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) ◁ (((assocInv (S ⊗ S') R R' ≫ hexRTgt (S ⊗ S') R R') ◁ (blockBraidHalfRBackTail S R' R S').inv) ▷ assocInv R R' (S ⊗ S')) ⊗≫ (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) ◁ (((blockBraidFrontHalfRHead S R' R S').inv ▷ (hexRTgt (S ⊗ S') R R' ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ blockBraidBack S S' R R' ≫ assoc R R' (S ⊗ S'))) ▷ assocInv R R' (S ⊗ S')) ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) ◁ ((blockBraidFront S S' R R' ◁ ((blockBraidFramedToHalfR S S' R R').inv ▷ blockBraidBack S S' R R') ≫ (blockBraidFramedIso S S' R R').inv) ▷ (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S')) ≫ braid (S ⊗ S') (R ⊗ R') ◁ (assocUnit R R' (S ⊗ S')).inv) ⊗≫
        ((assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) ◁ (assocUnit S S' (R ⊗ R')).hom) ▷ braid (S ⊗ S') (R ⊗ R') ⊗≫ (assocInv (R' ⊗ S) S' R ◁ ((strandBlockNestedRest R' S S' R).hom ▷ assocInv S S' (R ⊗ R'))) ▷ braid (S ⊗ S') (R ⊗ R') ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R')) ◁ ((blockBraidFramedIso S S' R R').hom ≫ blockBraidFront S S' R R' ◁ (((blockBraidFramedToHalfR S S' R R').hom ≫ (blockBraidHalfRToWordR S S' R R').hom) ▷ blockBraidBack S S' R R')) ⊗≫ 𝟙 (cyclicShiftMirrorOpenWord₅Θ R R' S S') := by
        bicategory
    _ = 𝟙 (cyclicShiftMirrorMid S S' R R') ⊗≫ (cyclicShiftMirrorThetaRRest₄ R R' S S').inv ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) ◁ (((assocInv (S ⊗ S') R R' ≫ hexRTgt (S ⊗ S') R R') ◁ (blockBraidHalfRBackTail S R' R S').inv) ▷ assocInv R R' (S ⊗ S')) ⊗≫ (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) ◁ (((blockBraidFrontHalfRHead S R' R S').inv ▷ (hexRTgt (S ⊗ S') R R' ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ blockBraidBack S S' R R' ≫ assoc R R' (S ⊗ S'))) ▷ assocInv R R' (S ⊗ S')) ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) ◁ ((blockBraidFront S S' R R' ≫ blockBraidHalfR S S' R R' ≫ blockBraidBack S S' R R') ◁ (assocUnit R R' (S ⊗ S')).inv ≫ (blockBraidFront S S' R R' ◁ ((blockBraidFramedToHalfR S S' R R').inv ▷ blockBraidBack S S' R R') ≫ (blockBraidFramedIso S S' R R').inv) ▷ 𝟙 ((R ⊗ R') ⊗ (S ⊗ S'))) ⊗≫
        ((assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) ◁ (assocUnit S S' (R ⊗ R')).hom) ▷ braid (S ⊗ S') (R ⊗ R') ⊗≫ (assocInv (R' ⊗ S) S' R ◁ ((strandBlockNestedRest R' S S' R).hom ▷ assocInv S S' (R ⊗ R'))) ▷ braid (S ⊗ S') (R ⊗ R') ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R')) ◁ ((blockBraidFramedIso S S' R R').hom ≫ blockBraidFront S S' R R' ◁ (((blockBraidFramedToHalfR S S' R R').hom ≫ (blockBraidHalfRToWordR S S' R R').hom) ▷ blockBraidBack S S' R R')) ⊗≫ 𝟙 (cyclicShiftMirrorOpenWord₅Θ R R' S S') := by
        rw [← whisker_exchange (blockBraidFront S S' R R' ◁ ((blockBraidFramedToHalfR S S' R R').inv ▷ blockBraidBack S S' R R') ≫ (blockBraidFramedIso S S' R R').inv) (assocUnit R R' (S ⊗ S')).inv]
    _ = 𝟙 (cyclicShiftMirrorMid S S' R R') ⊗≫ (cyclicShiftMirrorThetaRRest₄ R R' S S').inv ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) ◁ (((assocInv (S ⊗ S') R R' ≫ hexRTgt (S ⊗ S') R R') ◁ (blockBraidHalfRBackTail S R' R S').inv) ▷ assocInv R R' (S ⊗ S')) ⊗≫ (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) ◁ (((blockBraidFrontHalfRHead S R' R S').inv ▷ (hexRTgt (S ⊗ S') R R' ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ blockBraidBack S S' R R' ≫ assoc R R' (S ⊗ S'))) ▷ assocInv R R' (S ⊗ S')) ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) ◁ ((blockBraidFront S S' R R' ≫ blockBraidHalfR S S' R R' ≫ blockBraidBack S S' R R') ◁ (assocUnit R R' (S ⊗ S')).inv) ⊗≫
        (((assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) ≫ 𝟙 ((S ⊗ S') ⊗ (R ⊗ R'))) ◁ (blockBraidFront S S' R R' ◁ ((blockBraidFramedToHalfR S S' R R').inv ▷ blockBraidBack S S' R R') ≫ (blockBraidFramedIso S S' R R').inv) ≫ ((assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) ◁ (assocUnit S S' (R ⊗ R')).hom) ▷ braid (S ⊗ S') (R ⊗ R')) ⊗≫
        (assocInv (R' ⊗ S) S' R ◁ ((strandBlockNestedRest R' S S' R).hom ▷ assocInv S S' (R ⊗ R'))) ▷ braid (S ⊗ S') (R ⊗ R') ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R')) ◁ ((blockBraidFramedIso S S' R R').hom ≫ blockBraidFront S S' R R' ◁ (((blockBraidFramedToHalfR S S' R R').hom ≫ (blockBraidHalfRToWordR S S' R R').hom) ▷ blockBraidBack S S' R R')) ⊗≫ 𝟙 (cyclicShiftMirrorOpenWord₅Θ R R' S S') := by
        bicategory
    _ = 𝟙 (cyclicShiftMirrorMid S S' R R') ⊗≫ (cyclicShiftMirrorThetaRRest₄ R R' S S').inv ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) ◁ (((assocInv (S ⊗ S') R R' ≫ hexRTgt (S ⊗ S') R R') ◁ (blockBraidHalfRBackTail S R' R S').inv) ▷ assocInv R R' (S ⊗ S')) ⊗≫ (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) ◁ (((blockBraidFrontHalfRHead S R' R S').inv ▷ (hexRTgt (S ⊗ S') R R' ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ blockBraidBack S S' R R' ≫ assoc R R' (S ⊗ S'))) ▷ assocInv R R' (S ⊗ S')) ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) ◁ ((blockBraidFront S S' R R' ≫ blockBraidHalfR S S' R R' ≫ blockBraidBack S S' R R') ◁ (assocUnit R R' (S ⊗ S')).inv) ⊗≫
        (((assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) ◁ (assocUnit S S' (R ⊗ R')).hom) ▷ (blockBraidFront S S' R R' ≫ blockBraidHalfR S S' R R' ≫ blockBraidBack S S' R R') ≫ ((assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) ≫ (assoc S S' (R ⊗ R') ≫ assocInv S S' (R ⊗ R'))) ◁ (blockBraidFront S S' R R' ◁ ((blockBraidFramedToHalfR S S' R R').inv ▷ blockBraidBack S S' R R') ≫ (blockBraidFramedIso S S' R R').inv)) ⊗≫
        (assocInv (R' ⊗ S) S' R ◁ ((strandBlockNestedRest R' S S' R).hom ▷ assocInv S S' (R ⊗ R'))) ▷ braid (S ⊗ S') (R ⊗ R') ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R')) ◁ ((blockBraidFramedIso S S' R R').hom ≫ blockBraidFront S S' R R' ◁ (((blockBraidFramedToHalfR S S' R R').hom ≫ (blockBraidHalfRToWordR S S' R R').hom) ▷ blockBraidBack S S' R R')) ⊗≫ 𝟙 (cyclicShiftMirrorOpenWord₅Θ R R' S S') := by
        rw [whisker_exchange ((assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) ◁ (assocUnit S S' (R ⊗ R')).hom) (blockBraidFront S S' R R' ◁ ((blockBraidFramedToHalfR S S' R R').inv ▷ blockBraidBack S S' R R') ≫ (blockBraidFramedIso S S' R R').inv)]
    _ = 𝟙 (cyclicShiftMirrorMid S S' R R') ⊗≫ (cyclicShiftMirrorThetaRRest₄ R R' S S').inv ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) ◁ (((assocInv (S ⊗ S') R R' ≫ hexRTgt (S ⊗ S') R R') ◁ (blockBraidHalfRBackTail S R' R S').inv) ▷ assocInv R R' (S ⊗ S')) ⊗≫ (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) ◁ (((blockBraidFrontHalfRHead S R' R S').inv ▷ (hexRTgt (S ⊗ S') R R' ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ blockBraidBack S S' R R' ≫ assoc R R' (S ⊗ S'))) ▷ assocInv R R' (S ⊗ S')) ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) ◁ ((blockBraidFront S S' R R' ≫ blockBraidHalfR S S' R R' ≫ blockBraidBack S S' R R') ◁ (assocUnit R R' (S ⊗ S')).inv) ⊗≫
        ((assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) ◁ (assocUnit S S' (R ⊗ R')).hom) ▷ (blockBraidFront S S' R R' ≫ blockBraidHalfR S S' R R' ≫ blockBraidBack S S' R R') ⊗≫
        ((assocInv (R' ⊗ S) S' R ≫ (((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R')) ≫ assocInv S S' (R ⊗ R'))) ◁ (blockBraidFront S S' R R' ◁ ((blockBraidFramedToHalfR S S' R R').inv ▷ blockBraidBack S S' R R') ≫ (blockBraidFramedIso S S' R R').inv) ≫ (assocInv (R' ⊗ S) S' R ◁ ((strandBlockNestedRest R' S S' R).hom ▷ assocInv S S' (R ⊗ R'))) ▷ braid (S ⊗ S') (R ⊗ R')) ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R')) ◁ ((blockBraidFramedIso S S' R R').hom ≫ blockBraidFront S S' R R' ◁ (((blockBraidFramedToHalfR S S' R R').hom ≫ (blockBraidHalfRToWordR S S' R R').hom) ▷ blockBraidBack S S' R R')) ⊗≫ 𝟙 (cyclicShiftMirrorOpenWord₅Θ R R' S S') := by
        bicategory
    _ = 𝟙 (cyclicShiftMirrorMid S S' R R') ⊗≫ (cyclicShiftMirrorThetaRRest₄ R R' S S').inv ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) ◁ (((assocInv (S ⊗ S') R R' ≫ hexRTgt (S ⊗ S') R R') ◁ (blockBraidHalfRBackTail S R' R S').inv) ▷ assocInv R R' (S ⊗ S')) ⊗≫ (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) ◁ (((blockBraidFrontHalfRHead S R' R S').inv ▷ (hexRTgt (S ⊗ S') R R' ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ blockBraidBack S S' R R' ≫ assoc R R' (S ⊗ S'))) ▷ assocInv R R' (S ⊗ S')) ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) ◁ ((blockBraidFront S S' R R' ≫ blockBraidHalfR S S' R R' ≫ blockBraidBack S S' R R') ◁ (assocUnit R R' (S ⊗ S')).inv) ⊗≫
        ((assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) ◁ (assocUnit S S' (R ⊗ R')).hom) ▷ (blockBraidFront S S' R R' ≫ blockBraidHalfR S S' R R' ≫ blockBraidBack S S' R R') ⊗≫
        ((assocInv (R' ⊗ S) S' R ◁ ((strandBlockNestedRest R' S S' R).hom ▷ assocInv S S' (R ⊗ R'))) ▷ (blockBraidFront S S' R R' ≫ blockBraidHalfR S S' R R' ≫ blockBraidBack S S' R R') ≫ (assocInv (R' ⊗ S) S' R ≫ (strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R'))) ◁ (blockBraidFront S S' R R' ◁ ((blockBraidFramedToHalfR S S' R R').inv ▷ blockBraidBack S S' R R') ≫ (blockBraidFramedIso S S' R R').inv)) ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R')) ◁ ((blockBraidFramedIso S S' R R').hom ≫ blockBraidFront S S' R R' ◁ (((blockBraidFramedToHalfR S S' R R').hom ≫ (blockBraidHalfRToWordR S S' R R').hom) ▷ blockBraidBack S S' R R')) ⊗≫ 𝟙 (cyclicShiftMirrorOpenWord₅Θ R R' S S') := by
        rw [whisker_exchange (assocInv (R' ⊗ S) S' R ◁ ((strandBlockNestedRest R' S S' R).hom ▷ assocInv S S' (R ⊗ R'))) (blockBraidFront S S' R R' ◁ ((blockBraidFramedToHalfR S S' R R').inv ▷ blockBraidBack S S' R R') ≫ (blockBraidFramedIso S S' R R').inv)]
    _ = 𝟙 (cyclicShiftMirrorMid S S' R R') ⊗≫ (cyclicShiftMirrorThetaRRest₄ R R' S S').inv ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) ◁ (((assocInv (S ⊗ S') R R' ≫ hexRTgt (S ⊗ S') R R') ◁ (blockBraidHalfRBackTail S R' R S').inv) ▷ assocInv R R' (S ⊗ S')) ⊗≫ (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) ◁ (((blockBraidFrontHalfRHead S R' R S').inv ▷ (hexRTgt (S ⊗ S') R R' ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ blockBraidBack S S' R R' ≫ assoc R R' (S ⊗ S'))) ▷ assocInv R R' (S ⊗ S')) ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) ◁ ((blockBraidFront S S' R R' ≫ blockBraidHalfR S S' R R' ≫ blockBraidBack S S' R R') ◁ (assocUnit R R' (S ⊗ S')).inv) ⊗≫
        ((assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) ◁ (assocUnit S S' (R ⊗ R')).hom) ▷ (blockBraidFront S S' R R' ≫ blockBraidHalfR S S' R R' ≫ blockBraidBack S S' R R') ⊗≫ (assocInv (R' ⊗ S) S' R ◁ ((strandBlockNestedRest R' S S' R).hom ▷ assocInv S S' (R ⊗ R'))) ▷ (blockBraidFront S S' R R' ≫ blockBraidHalfR S S' R R' ≫ blockBraidBack S S' R R') ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R')) ◁ ((blockBraidFront S S' R R' ◁ ((blockBraidFramedToHalfR S S' R R').inv ▷ blockBraidBack S S' R R') ≫ (blockBraidFramedIso S S' R R').inv) ≫ ((blockBraidFramedIso S S' R R').hom ≫ blockBraidFront S S' R R' ◁ (((blockBraidFramedToHalfR S S' R R').hom ≫ (blockBraidHalfRToWordR S S' R R').hom) ▷ blockBraidBack S S' R R'))) ⊗≫ 𝟙 (cyclicShiftMirrorOpenWord₅Θ R R' S S') := by
        bicategory
    _ = _ := by
        rw [hpair]
        bicategory

/-- `Xᵐ_Θ` after Stage 1Θᵐ (`Yᵐ_Θ`). -/
def cyclicShiftMirrorMiddleΘ₅ (R R' S S' : B) : cyclicShiftMirrorOpenWord₀Θ R R' S S' ≅ cyclicShiftMirrorOpenWord₅Θ R R' S S' :=
  cyclicShiftMirrorMiddleHeadΘ₃ R R' S S' ≪≫ cyclicShiftMirrorMiddleTailΘ₂ R R' S S'

/-- `Xᵐ_Θ⁴ = Xᵐ_Θ⁵`. -/
theorem middleThetaMirror_eq₅ (R R' S S' : B) : cyclicShiftMirrorMiddleΘ₄ R R' S S' = cyclicShiftMirrorMiddleΘ₅ R R' S S' := by
  unfold cyclicShiftMirrorMiddleΘ₄ cyclicShiftMirrorMiddleΘ₅
  rw [middleThetaMirror_tail₂]

/-- Stage 1Θᵐ: `Xᵐ_Θ = Yᵐ_Θ` (the five moves S1.1Θ–S1.5Θ, in the order S1.1, S1.2, S1.3, S1.5, S1.4). -/
theorem middleThetaMirror_eq_stage1 (R R' S S' : B) : cyclicShiftMirrorMiddleΘ R R' S S' = cyclicShiftMirrorMiddleΘ₅ R R' S S' := by
  rw [middleThetaMirror_eq₁, middleThetaMirror_eq₂, middleThetaMirror_eq₃, middleThetaMirror_eq₄, middleThetaMirror_eq₅]

end BraidedMonoidalBicategory
end Cattrace
