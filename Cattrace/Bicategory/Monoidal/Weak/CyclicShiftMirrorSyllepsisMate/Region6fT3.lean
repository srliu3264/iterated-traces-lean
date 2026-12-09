import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT2

/-!
# Region 6f of the MIRROR mate identity, Θᵐ-half, Stage 1, move S1.2Θᵐ — the f'ᵐ-openings cancel

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT3` (md5 6db0795d; generator `gen_region6fT3_mirror.py`; the role-swap of the mirror Region6f2c).
In `cyclicShiftMirrorMiddleHeadΘ₁` the f'ᵐ-re-closing `(blockBraidFramedIso ≪≫ Front ◁ blockBraidOpenR ▷ Back)⁻¹` (from `O₀Θᵐ⁻¹`) is followed by the B5ᵐ block on
`P'ᵐ` (disjoint factor) and then by brick B3ᵐ's form of `f'ᵐ`'s opening, `blockBraidFramedIso ≪≫ Front ◁ blockBraidFramedToHalfR ▷ Back` whiskered, then the two
frame cells `blockBraidFrontHalfRHead R' R S' S`, `blockBraidHalfRBackTail R' R S' S` (CR's B1-pattern mates). One interchange (the f'ᵐ-re-closing past the B5ᵐ
block) puts the closing next to the opening; since `blockBraidOpenR = blockBraidFramedToHalfR ≪≫ blockBraidHalfRToWordR`, the `FramedIso` pair and the
`FramedToHalfR` pair cancel; what remains of `O₀Θᵐ`'s f'ᵐ-part is the second stage inverted, `Front ◁ blockBraidHalfRToWordR⁻¹ ▷ Back`.

* `cyclicShiftMirrorThetaLRest₂ : (a•_{Qᵐ,S',R} ⊙ hexRTgt Qᵐ S' R) ⊙ (a•_{S',R,Qᵐ} ⊙ hexRTgt S' R Qᵐ ⊙ (R ⊗ a_{R',S,S'}) ⊙ a•_{R,R',Vᵐ}) ≅ Midᵐ` — L3, L4 at strand
  level, L5 (BB's own text); `thetaLMirrorRest_split : cyclicShiftMirrorThetaLRest = B3ᵐ's cell ≪⊗≫ cyclicShiftMirrorThetaLRest₂` (coherence);
* `cyclicShiftMirrorMiddleHeadΘ₂ : Word₀Θᵐ ≅ Midᵐ` — the head after S1.2Θᵐ: `P'ᵐ` re-closed to `strandBlockFramed` and reopened by the B5ᵐ block (both on
  `P'ᵐ`, now adjacent), then `Front ◁ HalfRToWordR⁻¹ ▷ Back`, B3ᵐ's two frame cells, the rest;
* `middleThetaMirror_head₂ : cyclicShiftMirrorMiddleHeadΘ₁ = cyclicShiftMirrorMiddleHeadΘ₂` (one pinned `whisker_exchange`, the two cancellations, coherence);
* `cyclicShiftMirrorMiddleΘ₂ := cyclicShiftMirrorMiddleHeadΘ₂ ≪≫ (Θᵐ_R'³₃)⁻¹ ≪≫ O₅Θᵐ`, `middleThetaMirror_eq₂ : cyclicShiftMirrorMiddleΘ₁ = cyclicShiftMirrorMiddleΘ₂`.

Dictionary of this module: the Θ-side atoms of the mirror Region6fT2 (f'ᵐ opened RIGHT-first: CR's L-forms at `(R, S', S, R')` ↦ R-forms at `(R', S, S', R)`; G′ ↦ G).
B3's three cells (units) ↦ B3ᵐ's three cells (mates) cell for cell: `blockBraidFrontHalfLHead R R' S S' ↦ blockBraidFrontHalfRHead R' R S' S`,
`blockBraidHalfLBackTail R R' S S' ↦ blockBraidHalfRBackTail R' R S' S`; the ONE non-letter-by-letter piece is the Head's right whisker (HalfL's two closing
letters `(a_{S,R',R} ⊗ S') ⊙ a_{S,W,S'}` ↦ HalfR's one `S' ⊗ a•_{R,R',S}`): `hexSTgt R S' Q ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ Back ≫ a•_{Q,R,S'} ↦
hexRTgt Qᵐ S' R ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ Back ≫ a_{S',R,Qᵐ}`. The pinned interchange (on `Bl.hom`, the B5ᵐ block) and the tactic lines transcribe.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `Θᵐ_L'³₃`'s rest after B3ᵐ's cell: L3, L4 at strand level, L5 (the suffix of BB's `cyclicShiftMirrorThetaLRest`). -/
def cyclicShiftMirrorThetaLRest₂ (R R' S S' : B) :
        (assocInv (R' ⊗ S) S' R ≫ hexRTgt (R' ⊗ S) S' R) ≫
        (assocInv S' R (R' ⊗ S) ≫ hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≅
      cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    -- L3: `R⁻¹`
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R)
      (whiskerRightIso (hexS S' (R' ⊗ S) R).symm
        (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ braid S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫
          assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- L3: the two cancellations
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R))
      (whiskerRightIso (assocUnit S' (R' ⊗ S) R).symm
        (braid (S' ⊗ (R' ⊗ S)) R ≫ assocInv R S' (R' ⊗ S) ≫ assoc R S' (R' ⊗ S) ≫
          (𝟙 R ⊗ₘ braid S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ braid (S' ⊗ (R' ⊗ S)) R)
      (whiskerRightIso (assocCounit R S' (R' ⊗ S))
        ((𝟙 R ⊗ₘ braid S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- L4 at strand level
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R))
      (whiskerRightIso (cyclicShiftMirrorThetaSlideQHex R R' S S').symm
        ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- L5
    whiskerLeftIso (assocInv (R' ⊗ S) S' R)
      (whiskerRightIso (cyclicShiftMirrorKillThetaL R R' S S')
        (braid ((R' ⊗ S) ⊗ S') R ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- `cyclicShiftMirrorThetaLRest` is B3ᵐ's cell followed by `cyclicShiftMirrorThetaLRest₂`. -/
theorem thetaLMirrorRest_split (R R' S S' : B) :
    cyclicShiftMirrorThetaLRest R R' S S' =
      whiskerRightIso
        (whiskerRightIso (blockBraidFramedIso R' S S' R ≪≫
            whiskerLeftIso (blockBraidFront R' S S' R)
              (whiskerRightIso (blockBraidFramedToHalfR R' S S' R) (blockBraidBack R' S S' R)))
          (assoc S' R (R' ⊗ S)) ≪⊗≫
        whiskerRightIso (blockBraidFrontHalfRHead R' R S' S)
          (hexRTgt (R' ⊗ S) S' R ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S)) ≪⊗≫
        whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ hexRTgt (R' ⊗ S) S' R) (blockBraidHalfRBackTail R' R S' S) ≪⊗≫
        Iso.refl (assocInv (R' ⊗ S) S' R ≫ hexRTgt (R' ⊗ S) S' R))
        (assocInv S' R (R' ⊗ S) ≫ hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
      cyclicShiftMirrorThetaLRest₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaLRest cyclicShiftMirrorThetaLRest₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  bicategory

/-- The head after S1.2Θᵐ: `P'ᵐ` re-closed and reopened (the two P'ᵐ-cells adjacent), `Front ◁ HalfRToWordR⁻¹ ▷ Back`, B3ᵐ's frame cells (the mates), the rest. -/
def cyclicShiftMirrorMiddleHeadΘ₂ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀Θ R R' S S' ≅ cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R)
      (whiskerLeftIso (assocInv (S' ⊗ R) R' S) (whiskerRightIso (strandBlockOpenAssoc S' R R' S).symm (assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R)
        (whiskerLeftIso (assocInv (S' ⊗ R) R' S)
              (whiskerRightIso (strandBlockFramedToHex S' R R' S) (assocInv R R' (S ⊗ S'))) ≪⊗≫
          whiskerRightIso (assocCounit (S' ⊗ R) R' S)
            (hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
          whiskerRightIso (assocUnit S' R (R' ⊗ S))
            (hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
          Iso.refl (assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫
            assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso
      (whiskerLeftIso (blockBraidFront R' S S' R) (whiskerRightIso (blockBraidHalfRToWordR R' S S' R).symm (blockBraidBack R' S S' R)))
      (assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerRightIso
      (whiskerRightIso (blockBraidFrontHalfRHead R' R S' S)
        (hexRTgt (R' ⊗ S) S' R ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S)))
      (assocInv S' R (R' ⊗ S) ≫ hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerRightIso
      (whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ hexRTgt (R' ⊗ S) S' R) (blockBraidHalfRBackTail R' R S' S))
      (assocInv S' R (R' ⊗ S) ≫ hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaLRest₂ R R' S S'

set_option maxHeartbeats 1000000 in
/-- S1.2Θᵐ: the f'ᵐ-re-closing past the B5ᵐ block (one interchange), then `blockBraidFramedIso⁻¹ ; blockBraidFramedIso` and
`blockBraidFramedToHalfR⁻¹ ; blockBraidFramedToHalfR` cancel. -/
theorem middleThetaMirror_head₂ (R R' S S' : B) : cyclicShiftMirrorMiddleHeadΘ₁ R R' S S' = cyclicShiftMirrorMiddleHeadΘ₂ R R' S S' := by
  have hpair : (blockBraidFront R' S S' R ◁ ((blockBraidFramedToHalfR R' S S' R).inv ▷ blockBraidBack R' S S' R) ≫
        (blockBraidFramedIso R' S S' R).inv) ≫
      ((blockBraidFramedIso R' S S' R).hom ≫
        blockBraidFront R' S S' R ◁ ((blockBraidFramedToHalfR R' S S' R).hom ▷ blockBraidBack R' S S' R)) =
      𝟙 _ := by
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
      whiskerLeft_id]
  unfold cyclicShiftMirrorMiddleHeadΘ₁ cyclicShiftMirrorMiddleHeadΘ₂
  rw [thetaLMirrorRest_split]
  generalize hB :
        (whiskerLeftIso (assocInv (S' ⊗ R) R' S)
              (whiskerRightIso (strandBlockFramedToHex S' R R' S) (assocInv R R' (S ⊗ S'))) ≪⊗≫
          whiskerRightIso (assocCounit (S' ⊗ R) R' S)
            (hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
          whiskerRightIso (assocUnit S' R (R' ⊗ S))
            (hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
          Iso.refl (assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫
            assocInv R R' (S ⊗ S'))) = Bl
  ext
  simp only [blockBraidOpenR, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  calc _ = 𝟙 (cyclicShiftMirrorOpenWord₀Θ R R' S S') ⊗≫
        (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ◁ (assocInv (S' ⊗ R) R' S ◁ ((strandBlockOpenAssoc S' R R' S).inv ▷ assocInv R R' (S ⊗ S'))) ⊗≫
        ((blockBraidFront R' S S' R ◁ ((blockBraidHalfRToWordR R' S S' R).inv ≫ (blockBraidFramedToHalfR R' S S' R).inv) ▷ blockBraidBack R' S S' R ≫ (blockBraidFramedIso R' S S' R).inv) ▷ (assocInv (S' ⊗ R) R' S ≫ strandBlockFramed S' R R' S ≫ assocInv R R' (S ⊗ S')) ≫ braid (R' ⊗ S) (S' ⊗ R) ◁ Bl.hom) ⊗≫
        ((blockBraidFramedIso R' S S' R).hom ≫ blockBraidFront R' S S' R ◁ ((blockBraidFramedToHalfR R' S S' R).hom ▷ blockBraidBack R' S S' R)) ▷ (assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ⊗≫
        ((blockBraidFrontHalfRHead R' R S' S).hom ▷ (hexRTgt (R' ⊗ S) S' R ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S))) ▷ (assocInv S' R (R' ⊗ S) ≫ hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ⊗≫
        ((assocInv (R' ⊗ S) S' R ≫ hexRTgt (R' ⊗ S) S' R) ◁ (blockBraidHalfRBackTail R' R S' S).hom) ▷ (assocInv S' R (R' ⊗ S) ≫ hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ⊗≫
        (cyclicShiftMirrorThetaLRest₂ R R' S S').hom ⊗≫ 𝟙 (cyclicShiftMirrorMid S S' R R') := by
        bicategory
    _ = 𝟙 (cyclicShiftMirrorOpenWord₀Θ R R' S S') ⊗≫
        (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ◁ (assocInv (S' ⊗ R) R' S ◁ ((strandBlockOpenAssoc S' R R' S).inv ▷ assocInv R R' (S ⊗ S'))) ⊗≫
        ((blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ◁ Bl.hom ≫ (blockBraidFront R' S S' R ◁ ((blockBraidHalfRToWordR R' S S' R).inv ≫ (blockBraidFramedToHalfR R' S S' R).inv) ▷ blockBraidBack R' S S' R ≫ (blockBraidFramedIso R' S S' R).inv) ▷ (assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ⊗≫
        ((blockBraidFramedIso R' S S' R).hom ≫ blockBraidFront R' S S' R ◁ ((blockBraidFramedToHalfR R' S S' R).hom ▷ blockBraidBack R' S S' R)) ▷ (assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ⊗≫
        ((blockBraidFrontHalfRHead R' R S' S).hom ▷ (hexRTgt (R' ⊗ S) S' R ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S))) ▷ (assocInv S' R (R' ⊗ S) ≫ hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ⊗≫
        ((assocInv (R' ⊗ S) S' R ≫ hexRTgt (R' ⊗ S) S' R) ◁ (blockBraidHalfRBackTail R' R S' S).hom) ▷ (assocInv S' R (R' ⊗ S) ≫ hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ⊗≫
        (cyclicShiftMirrorThetaLRest₂ R R' S S').hom ⊗≫ 𝟙 (cyclicShiftMirrorMid S S' R R') := by
        rw [← whisker_exchange (blockBraidFront R' S S' R ◁ ((blockBraidHalfRToWordR R' S S' R).inv ≫ (blockBraidFramedToHalfR R' S S' R).inv) ▷ blockBraidBack R' S S' R ≫ (blockBraidFramedIso R' S S' R).inv) Bl.hom]
    _ = 𝟙 (cyclicShiftMirrorOpenWord₀Θ R R' S S') ⊗≫
        (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ◁ (assocInv (S' ⊗ R) R' S ◁ ((strandBlockOpenAssoc S' R R' S).inv ▷ assocInv R R' (S ⊗ S'))) ⊗≫
        (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ◁ Bl.hom ⊗≫
        (blockBraidFront R' S S' R ◁ ((blockBraidHalfRToWordR R' S S' R).inv ▷ blockBraidBack R' S S' R)) ▷ (assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ⊗≫
        ((blockBraidFront R' S S' R ◁ ((blockBraidFramedToHalfR R' S S' R).inv ▷ blockBraidBack R' S S' R) ≫ (blockBraidFramedIso R' S S' R).inv) ≫
          ((blockBraidFramedIso R' S S' R).hom ≫ blockBraidFront R' S S' R ◁ ((blockBraidFramedToHalfR R' S S' R).hom ▷ blockBraidBack R' S S' R))) ▷ (assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ⊗≫
        ((blockBraidFrontHalfRHead R' R S' S).hom ▷ (hexRTgt (R' ⊗ S) S' R ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S))) ▷ (assocInv S' R (R' ⊗ S) ≫ hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ⊗≫
        ((assocInv (R' ⊗ S) S' R ≫ hexRTgt (R' ⊗ S) S' R) ◁ (blockBraidHalfRBackTail R' R S' S).hom) ▷ (assocInv S' R (R' ⊗ S) ≫ hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ⊗≫
        (cyclicShiftMirrorThetaLRest₂ R R' S S').hom ⊗≫ 𝟙 (cyclicShiftMirrorMid S S' R R') := by
        bicategory
    _ = _ := by
        rw [hpair, id_whiskerRight]
        bicategory

/-- `Xᵐ_Θ` after S1.2Θ. -/
def cyclicShiftMirrorMiddleΘ₂ (R R' S S' : B) : cyclicShiftMirrorOpenWord₀Θ R R' S S' ≅ cyclicShiftMirrorOpenWord₅Θ R R' S S' :=
  cyclicShiftMirrorMiddleHeadΘ₂ R R' S S' ≪≫ (cyclicShiftMirrorThetaRStrand₃ R R' S S').symm ≪≫ cyclicShiftMirrorOpen₅Θ R R' S S'

/-- `Xᵐ_Θ¹ = Xᵐ_Θ²`. -/
theorem middleThetaMirror_eq₂ (R R' S S' : B) : cyclicShiftMirrorMiddleΘ₁ R R' S S' = cyclicShiftMirrorMiddleΘ₂ R R' S S' := by
  unfold cyclicShiftMirrorMiddleΘ₁ cyclicShiftMirrorMiddleΘ₂
  rw [middleThetaMirror_head₂]

end BraidedMonoidalBicategory
end Cattrace
