import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f2g

/-!
# Region 6f₃a of the MIRROR mate identity: the Mᵐ-half, Stage 2, P2.2aᵐ — the f'ᵐ-cells of `Yᵐ_M` brought next to slide_Zᵐ

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3a` (md5 e76d7f8c; generator `gen_region6f3a_mirror.py`). In `Yᵐ_M = cyclicShiftMirrorMiddleM₆`
the f'ᵐ-cells (the second-stage re-closing of `f'ᵐ`, the packaged B1ᵐ cell: `cyclicShiftMirrorFPart : W₀f'ᵐ ⊙ a•_{Zᵐ,R',S} ≅ a_{R',S,Zᵐ} ⊙ hexSTgt R' S Zᵐ`) precede the
`P'ᵐ`-cells (`Λᵐ_R`'s core without `NestedFirst`, the packaged B2ᵐ units: `cyclicShiftMirrorPPart`); they act on disjoint factors of the word. One interchange puts
the `P'ᵐ`-cells first, so that the f'ᵐ-cells are directly followed by the Pᵐ-side (whose first cell is slide_Zᵐ).

* `cyclicShiftMirrorFPart`, `cyclicShiftMirrorPPart`, `cyclicShiftMirrorMiddleM₆'` (regrouped), `middleMMirror₆_regroup`;
* `cyclicShiftMirrorMiddleM₇ : Word₀ᵐ ≅ Word₅ᵐ`, `middleMMirror_eq₇ : cyclicShiftMirrorMiddleM₆ = cyclicShiftMirrorMiddleM₇` — PROVED (one pinned `whisker_exchange`).

Dictionary of this module: the Region-6a–6c and F/G atoms at `(R, R', S, S')`; the Stage-1 packages in their unwhiskered shapes (`Head ▷ W ≪⊗≫ (a• ≫ hexRTgt) ◁ Tail ↦
cyclicShiftMirrorHalfLToHex`; `GFrame₁ ≪⊗≫ GFrame₂ ↦ cyclicShiftMirrorGUnits`); CS's `PPart` codomain, MIDpre followed by node F's HalfR word of `g'` unfolded,
↦ `cyclicShiftMirrorGUnits`'s codomain `(MIDpreᵐ ≫ a•_{S,S',Wᵐ}) ≫ (Front' ≫ blockBraidHalfL S S' R R' ≫ Back')` with HalfL folded (one atom; the letter-mirror of HalfR's
frame is not HalfL's, SU2's Finding 1 — the mirror words carry the abbrev). The regroup and the pinned interchange transcribe.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The f'ᵐ-cells of `Yᵐ_M`: the second-stage re-closing of `f'ᵐ`, then the packaged B1ᵐ cell `cyclicShiftMirrorHalfLToHex` — from the fully opened `f'ᵐ` with `P'ᵐ`'s frame to KitLᵐ's `a_{R',S,Zᵐ} ⊙ hexSTgt R' S Zᵐ`. -/
def cyclicShiftMirrorFPart (R R' S S' : B) : (blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S ≅ (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R) (whiskerRightIso (blockBraidHalfLToWordL R' S S' R).symm (blockBraidBack R' S S' R))) (assocInv (S' ⊗ R) R' S) ≪⊗≫
    cyclicShiftMirrorHalfLToHex R R' S S' ≪⊗≫
    Iso.refl _

/-- The `P'ᵐ`-cells of `Yᵐ_M` between the two frames: `Λᵐ_R`'s core without `NestedFirst` and without B2ᵐ's closing, then the packaged B2ᵐ units `cyclicShiftMirrorGUnits`. -/
def cyclicShiftMirrorPPart (R R' S S' : B) : ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫ assocInv R R' (S ⊗ S') ≅ (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≫ (blockBraidFront S S' R R' ≫ blockBraidHalfL S S' R R' ≫ blockBraidBack S S' R R') :=
  Iso.refl _ ≪⊗≫ cyclicShiftMirrorLambdaRCore₄RestPre R R' S S' ≪⊗≫ cyclicShiftMirrorGUnits R R' S S'

/-- `Yᵐ_M` regrouped: `y0ᵐ`, the f'ᵐ-cells on the left factor, the `P'ᵐ`-cells on the right factor, the Pᵐ-side, the g'ᵐ-second stage. -/
def cyclicShiftMirrorMiddleM₆' (R R' S S' : B) : cyclicShiftMirrorOpenWord₀ R R' S S' ≅ cyclicShiftMirrorOpenWord₅ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R)
      (whiskerLeftIso (assocInv (S' ⊗ R) R' S) (whiskerRightIso (strandBlockNestedRest S' R R' S).symm (assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorFPart R R' S S') (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) (cyclicShiftMirrorPPart R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorMiddlePSide R R' S S') (blockBraidFront S S' R R' ≫ blockBraidHalfL S S' R R' ≫ blockBraidBack S S' R R') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R')) (whiskerLeftIso (blockBraidFront S S' R R') (whiskerRightIso (blockBraidHalfLToWordL S S' R R') (blockBraidBack S S' R R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `Yᵐ_M` is the regrouped form (coherence). -/
theorem middleMMirror₆_regroup (R R' S S' : B) : cyclicShiftMirrorMiddleM₆ R R' S S' = cyclicShiftMirrorMiddleM₆' R R' S S' := by
  ext
  simp only [cyclicShiftMirrorMiddleM₆, cyclicShiftMirrorMiddleM₆', cyclicShiftMirrorFPart, cyclicShiftMirrorPPart, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `Xᵐ_M` after P2.2a: the `P'ᵐ`-cells first, then the f'ᵐ-cells (so that the f'ᵐ-cells meet slide_Zᵐ). -/
def cyclicShiftMirrorMiddleM₇ (R R' S S' : B) : cyclicShiftMirrorOpenWord₀ R R' S S' ≅ cyclicShiftMirrorOpenWord₅ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R)
      (whiskerLeftIso (assocInv (S' ⊗ R) R' S) (whiskerRightIso (strandBlockNestedRest S' R R' S).symm (assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso ((blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S) (cyclicShiftMirrorPPart R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorFPart R R' S S') ((braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≫ (blockBraidFront S S' R R' ≫ blockBraidHalfL S S' R R' ≫ blockBraidBack S S' R R')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorMiddlePSide R R' S S') (blockBraidFront S S' R R' ≫ blockBraidHalfL S S' R R' ≫ blockBraidBack S S' R R') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R')) (whiskerLeftIso (blockBraidFront S S' R R') (whiskerRightIso (blockBraidHalfLToWordL S S' R R') (blockBraidBack S S' R R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- P2.2aᵐ: the `P'ᵐ`-cells and the f'ᵐ-cells act on disjoint factors — one interchange. -/
theorem middleMMirror_eq₇ (R R' S S' : B) : cyclicShiftMirrorMiddleM₆ R R' S S' = cyclicShiftMirrorMiddleM₇ R R' S S' := by
  rw [middleMMirror₆_regroup]
  unfold cyclicShiftMirrorMiddleM₆' cyclicShiftMirrorMiddleM₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 (cyclicShiftMirrorOpenWord₀ R R' S S') ⊗≫ (blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ◁ (assocInv (S' ⊗ R) R' S ◁ ((strandBlockNestedRest S' R R' S).inv ▷ assocInv R R' (S ⊗ S'))) ⊗≫
        ((cyclicShiftMirrorFPart R R' S S').hom ▷ (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫ assocInv R R' (S ⊗ S')) ≫ (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) ◁ (cyclicShiftMirrorPPart R R' S S').hom) ⊗≫
        (cyclicShiftMirrorMiddlePSide R R' S S').hom ▷ (blockBraidFront S S' R R' ≫ blockBraidHalfL S S' R R' ≫ blockBraidBack S S' R R') ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R')) ◁ (blockBraidFront S S' R R' ◁ (blockBraidHalfLToWordL S S' R R').hom ▷ blockBraidBack S S' R R') ⊗≫
        𝟙 (cyclicShiftMirrorOpenWord₅ R R' S S') := by bicategory
    _ = 𝟙 (cyclicShiftMirrorOpenWord₀ R R' S S') ⊗≫ (blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ◁ (assocInv (S' ⊗ R) R' S ◁ ((strandBlockNestedRest S' R R' S).inv ▷ assocInv R R' (S ⊗ S'))) ⊗≫
        (((blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S) ◁ (cyclicShiftMirrorPPart R R' S S').hom ≫ (cyclicShiftMirrorFPart R R' S S').hom ▷ ((braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≫ (blockBraidFront S S' R R' ≫ blockBraidHalfL S S' R R' ≫ blockBraidBack S S' R R'))) ⊗≫
        (cyclicShiftMirrorMiddlePSide R R' S S').hom ▷ (blockBraidFront S S' R R' ≫ blockBraidHalfL S S' R R' ≫ blockBraidBack S S' R R') ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R')) ◁ (blockBraidFront S S' R R' ◁ (blockBraidHalfLToWordL S S' R R').hom ▷ blockBraidBack S S' R R') ⊗≫
        𝟙 (cyclicShiftMirrorOpenWord₅ R R' S S') := by rw [whisker_exchange (cyclicShiftMirrorFPart R R' S S').hom (cyclicShiftMirrorPPart R R' S S').hom]
    _ = _ := by bicategory

end BraidedMonoidalBicategory
end Cattrace
