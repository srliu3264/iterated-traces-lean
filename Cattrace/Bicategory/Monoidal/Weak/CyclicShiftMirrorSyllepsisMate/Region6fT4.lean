import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT3
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f2e

/-!
# Region 6f of the MIRROR mate identity, Θᵐ-half, Stage 1, move S1.3Θᵐ — the hexagon of `P'ᵐ`'s opening cancels

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT4` (md5 b0ebefb0; generator `gen_region6fT4_mirror.py`; the role-swap of the mirror Region6f2d, with
the mirror Region6f2e's shape). In `cyclicShiftMirrorMiddleHeadΘ₂` the P'ᵐ-re-closing `a• ◁ strandBlockOpenAssoc⁻¹ ▷ a•` is immediately followed by the B5ᵐ block,
whose first cell is `a• ◁ strandBlockFramedToHex ▷ a•`; with `strandBlockOpenAssoc = strandBlockFramedToHalf ≪≫ strandBlockHalfToWord` (`strandBlockOpenAssoc_eq`,
the mirror Region6f2e) and `strandBlockFramedToHalf = strandBlockFramedToHex ≪≫ strandBlockHexToHalf` (SU2's `strandBlockFramedToHalf_eq_hex`, the mirror Region6eB5),
the pair `ToHex⁻¹ ; ToHex` is adjacent and cancels — no interchange.

* `cyclicShiftMirrorMiddleHeadΘ₃ : Word₀Θᵐ ≅ Midᵐ` — `P'ᵐ` re-closed only through `(strandBlockHexToHalf ≪≫ strandBlockHalfToWord)⁻¹` (its second stage, in the
  frame), then B5ᵐ's two units `ε_{Zᵐ,R',S}`, `η_{S',R,Qᵐ}`, then the f'ᵐ-cells and the rest as in `cyclicShiftMirrorMiddleHeadΘ₂`;
* `middleThetaMirror_head₃ : cyclicShiftMirrorMiddleHeadΘ₂ = cyclicShiftMirrorMiddleHeadΘ₃` (the two splits, one cancellation, coherence);
* `cyclicShiftMirrorMiddleΘ₃ := cyclicShiftMirrorMiddleHeadΘ₃ ≪≫ (Θᵐ_R'³₃)⁻¹ ≪≫ O₅Θᵐ`, `middleThetaMirror_eq₃ : cyclicShiftMirrorMiddleΘ₂ = cyclicShiftMirrorMiddleΘ₃`.

Dictionary of this module: the Θ-side atoms of the mirror Regions 6fT2/6fT3 (f'ᵐ RIGHT-first; B3's cells ↦ B3ᵐ's cells; G′ ↦ G); CS's G′ twins
`blockStrandHalfToWord`/`blockStrandOpenAssoc_eq` ↦ BB's G twins `strandBlockHalfToWord`/`strandBlockOpenAssoc_eq` (the mirror Region6f2e); the tactic lines transcribe.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The head after S1.3Θᵐ: `P'ᵐ` re-closed only through its second stage inverted, B5ᵐ's two units, the f'ᵐ-cells, the rest. -/
def cyclicShiftMirrorMiddleHeadΘ₃ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀Θ R R' S S' ≅ cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R)
      (whiskerLeftIso (assocInv (S' ⊗ R) R' S)
        (whiskerRightIso (strandBlockHexToHalf S' R R' S ≪≫ strandBlockHalfToWord S' R R' S).symm (assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R)
        (whiskerRightIso (assocCounit (S' ⊗ R) R' S)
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
/-- S1.3Θᵐ: `strandBlockFramedToHex⁻¹ ; strandBlockFramedToHex` cancel (adjacent after S1.2Θᵐ). -/
theorem middleThetaMirror_head₃ (R R' S S' : B) : cyclicShiftMirrorMiddleHeadΘ₂ R R' S S' = cyclicShiftMirrorMiddleHeadΘ₃ R R' S S' := by
  have hcancel : (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ◁ (assocInv (S' ⊗ R) R' S ◁ ((strandBlockFramedToHex S' R R' S).inv ▷ assocInv R R' (S ⊗ S'))) ≫
      (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ◁ (assocInv (S' ⊗ R) R' S ◁ ((strandBlockFramedToHex S' R R' S).hom ▷ assocInv R R' (S ⊗ S'))) = 𝟙 _ := by
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id, whiskerLeft_id]
  unfold cyclicShiftMirrorMiddleHeadΘ₂ cyclicShiftMirrorMiddleHeadΘ₃
  rw [strandBlockOpenAssoc_eq, strandBlockFramedToHalf_eq_hex]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 (cyclicShiftMirrorOpenWord₀Θ R R' S S') ⊗≫
        (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ◁ (assocInv (S' ⊗ R) R' S ◁ ((((strandBlockHalfToWord S' R R' S).inv ≫ (strandBlockHexToHalf S' R R' S).inv)) ▷ assocInv R R' (S ⊗ S'))) ⊗≫
        ((blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ◁ (assocInv (S' ⊗ R) R' S ◁ ((strandBlockFramedToHex S' R R' S).inv ▷ assocInv R R' (S ⊗ S'))) ≫
          (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ◁ (assocInv (S' ⊗ R) R' S ◁ ((strandBlockFramedToHex S' R R' S).hom ▷ assocInv R R' (S ⊗ S')))) ⊗≫
        (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ◁ ((assocCounit (S' ⊗ R) R' S).hom ▷ (hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ⊗≫
        (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ◁ ((assocUnit S' R (R' ⊗ S)).hom ▷ (hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ⊗≫
        (blockBraidFront R' S S' R ◁ ((blockBraidHalfRToWordR R' S S' R).inv ▷ blockBraidBack R' S S' R)) ▷ (assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ⊗≫
        ((blockBraidFrontHalfRHead R' R S' S).hom ▷ (hexRTgt (R' ⊗ S) S' R ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S))) ▷ (assocInv S' R (R' ⊗ S) ≫ hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ⊗≫
        ((assocInv (R' ⊗ S) S' R ≫ hexRTgt (R' ⊗ S) S' R) ◁ (blockBraidHalfRBackTail R' R S' S).hom) ▷ (assocInv S' R (R' ⊗ S) ≫ hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ⊗≫
        (cyclicShiftMirrorThetaLRest₂ R R' S S').hom ⊗≫ 𝟙 (cyclicShiftMirrorMid S S' R R') := by
        bicategory
    _ = _ := by
        rw [hcancel]
        bicategory

/-- `Xᵐ_Θ` after S1.3Θ. -/
def cyclicShiftMirrorMiddleΘ₃ (R R' S S' : B) : cyclicShiftMirrorOpenWord₀Θ R R' S S' ≅ cyclicShiftMirrorOpenWord₅Θ R R' S S' :=
  cyclicShiftMirrorMiddleHeadΘ₃ R R' S S' ≪≫ (cyclicShiftMirrorThetaRStrand₃ R R' S S').symm ≪≫ cyclicShiftMirrorOpen₅Θ R R' S S'

/-- `Xᵐ_Θ² = Xᵐ_Θ³`. -/
theorem middleThetaMirror_eq₃ (R R' S S' : B) : cyclicShiftMirrorMiddleΘ₂ R R' S S' = cyclicShiftMirrorMiddleΘ₃ R R' S S' := by
  unfold cyclicShiftMirrorMiddleΘ₂ cyclicShiftMirrorMiddleΘ₃
  rw [middleThetaMirror_head₃]

end BraidedMonoidalBicategory
end Cattrace
