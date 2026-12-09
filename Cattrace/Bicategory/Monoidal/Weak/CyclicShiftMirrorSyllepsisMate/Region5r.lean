import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region5a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region4b
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.FullMateVarCommute
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracketUpper

/-!
# Region 5r of the MIRROR mate identity: frame reconciliation between the bricks and the mirror cyclic-shift cells

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (the mate identity `cyclicShiftMirrorBraid_swap_eq_vmate`,
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate`; G1 hand BB, 2026-11-17): the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region5r` (landing 20261117T233414-G1-1811305, md5 c136b65b) through the cell dictionary
(`lean/.sandbox/G1/direct_plans/BB/cs/DICTIONARY.md`; generator `gen_region5r_mirror.py`). Letters `Zᵐ = S' ⊗ R`, `Qᵐ = R' ⊗ S`, `Wᵐ = R ⊗ R'`,
`Vᵐ = S ⊗ S'`; `P'ᵐ = cyclicShiftMirror S S' R R'`.

The bricks F, G (`Weak.BlockBraidingTwoOpenings`, `Weak.StrandBlockTwoOpenings`) and the mirror cyclic-shift cells (`CyclicShiftBraidingMirror`, the
mirror `Region4b`, `Region5a`) frame the same block braidings by different variations of the same pentagon instances; the reconciliation is
variation calculus. The inverse laws of the variations are landed and generic: `varTgtLast_symm`, `varSrcLast_symm`, `varSrcFirst_symm`
(`Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.FullMateVarCommute`) and `varTgtFirst_symm` (`Cattrace.Bicategory.VerticalMate`) — (L0), cited.

* (L1ᵐ) `pentVar₂Mirror_eq_cyclicShiftMirrorPentR3_symm`: the mirrored `π₂(S', R, R', S)` — the library's `pentVar₂Mirror`
  (`Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracketUpper`, from `π• = pentRev` by (V1) along `a•_{S',R,Qᵐ}` and (V4) along `a•_{S',R,R'} ⊗ S`) —
  is the inverse of the mirror node's R3 cell `cyclicShiftMirrorPentR3 R R' S S'` (`π•` by (V2) along `a•_{S',R,Qᵐ}`, then (V3) along `a•_{S',R,R'} ⊗ S`):
  both are mates of `pentRev S' R R' S` along `(whiskerRightEquivCounit (assocCounit S' R R') S).symm` and `(assocUnit S' R (R' ⊗ S)).symm`. This is the
  TRUE mirror of CR's (L1) (`pentVar₂ S R' R S' = (cyclicShiftPentR3 R R' S S').symm`): under the dictionary `pentagonator ↦ pentRev`,
  `assocUnit ↦ assocCounit.symm`, `whiskerLeftEquivUnit ↦ whiskerRightEquivCounit.symm`, Stay's `pentVar₂` goes to `pentVar₂Mirror`, NOT to
  `pentVar₂ S' R R' S`. Caveat for the mirror of Regions 5a2/5b/5d: node F's `blockBraidOpenR R' S S' R` (Θ'ᵐ's opening of `f'ᵐ`) carries Stay's
  `pentVar₂ S' R R' S` (from `π`), of type `a_{S',R,Qᵐ} ⊙ (S' ⊗ a•_{R,R',S}) ≅ a•_{Zᵐ,R',S} ⊙ (a_{S',R,R'} ⊗ S) ⊙ a_{S',Wᵐ,S}`, while
  `(cyclicShiftMirrorPentR3 R R' S S').symm : a•_{Zᵐ,R',S} ⊙ (a_{S',R,R'} ⊗ S) ≅ a_{S',R,Qᵐ} ⊙ (S' ⊗ a•_{R,R',S}) ⊙ a•_{S',Wᵐ,S}`; relating THOSE two needs
  a variation along `a_{S',Wᵐ,S}` and the relation `π• = π^•` (`pentRev` is the `fullMate` of `pentagonator`) — not in this module.
* `strandBlockNestedFirst X Y Z W`: the first cell of `strandBlockOpenNested X Y Z W` (the axiom's R1, `R_{X,Y⊗Z,W}` in the frame), as a 2-cell
  `strandBlockFramed X Y Z W ≅ (a_{X,Y,Z} ⊗ W) ⊙ hexRTgt X (Y⊗Z) W ⊙ a_{Y,Z,W⊗X}` (the mirror of `blockStrandNestedFirst`).
* (L2ᵐ) `cyclicShiftMirrorBraidRHead_eq_framedLast`: the head `cyclicShiftMirrorBraidRHead R R' S S'` of `Θᵐ_R` (R0–R3 on `P'ᵐ`, the mirror `Region4b`) is
  `cyclicShiftMirrorFramedLast S S' R R'` (R0, R1, `ε⁻¹_{S',Wᵐ,S}`, R3, `η_{R,R',Vᵐ}`; the mirror `Region5a`) followed by
  `a•_{Zᵐ,R',S} ◁ strandBlockNestedFirst S' R R' S ▷ a•_{R,R',Vᵐ}` and the cancellation `prefix₄ᵐ ◁ η⁻¹_{R,R',Vᵐ}`. The two sides carry the same cells in
  different orders: the head applies `R_{S',Wᵐ,S}` (inside its R2 = `varSrcFirst ε R`) BEFORE R3, the framed form AFTER R3 and after the insertion of
  `η`; so the proof is two interchanges (`whisker_exchange`, both pinned: `R_{S',Wᵐ,S}` past `η_{R,R',Vᵐ}`, then past `cyclicShiftMirrorPentR3`) and the
  cancellation `η ; η⁻¹ = 𝟙`, with `bicategory` for the glue; it is split off the common prefix R0, R1, `ε⁻¹` (`cyclicShiftMirrorBraidRHeadPre`) by two
  `bicategory` steps.

What is NOT a transcription of CR's text: (L1ᵐ) names `pentVar₂Mirror` (and the caveat above); the inserted pair is `η_{R,R',Vᵐ} = assocUnit R R' (S ⊗ S')`
in place of `ε⁻¹_{V,R',R}` (so the cancellation is `Iso.hom_inv_id`, not `Iso.inv_hom_id`), and the head's R2 varies along `assocCounit` in place of
`assocUnit.symm`; `strandBlockNestedFirst` is G's cell (`hexR`), not the letter image of G′'s. The two interchanges stay where they are.
No axiom beyond the landed cells; the only non-coherence facts are the four inverse laws (L0) and the interchange law.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryWeak B]

/-- (L1ᵐ) The mirrored `π₂(S', R, R', S)` (`pentVar₂Mirror`, `Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracketUpper`: `π•⁻¹` by (V1) along
`a•_{S',R,Qᵐ}`, then (V4) along `a•_{S',R,R'} ⊗ S`) is the inverse of the mirror node's R3 cell: `pentVar₂Mirror S' R R' S =
(cyclicShiftMirrorPentR3 R R' S S').symm`. Both are variations of `pentRev S' R R' S` along the unit `(whiskerRightEquivCounit (assocCounit S' R R') S).symm`
of `a•_{S',R,R'} ⊗ S` and the counit `(assocUnit S' R (R' ⊗ S)).symm` of `a•_{S',R,Qᵐ}`: `π₂ᵐ = varTgtLast η (varSrcFirst ε π•⁻¹ ≪⊗≫ 𝟙)`,
`R3ᵐ = varSrcLast η (𝟙 ≪⊗≫ varTgtFirst ε π•)`; `varSrcLast_symm` and `varTgtFirst_symm` reduce the claim to the `⊗≫`-glue — CR's proof verbatim.
NOTE: this is the TRUE mirror of (L1), with the library's `pentVar₂Mirror` (built from `π• = pentRev`), not Stay's `pentVar₂ S' R R' S` (built from
`π`), which is what node F's `blockBraidOpenR R' S S' R` carries; the two differ by a variation along `a_{S',Wᵐ,S}` and by `π• = (π)^•`. -/
theorem pentVar₂Mirror_eq_cyclicShiftMirrorPentR3_symm (R R' S S' : B) :
    pentVar₂Mirror S' R R' S = (cyclicShiftMirrorPentR3 R R' S S').symm := by
  rw [cyclicShiftMirrorPentR3, varSrcLast_symm, pentVar₂Mirror]
  congr 1
  rw [← varTgtFirst_symm]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv]
  bicategory

/-- The first cell of `strandBlockOpenNested X Y Z W` (node G, the axiom's R1): the hexagon `R_{X,Y⊗Z,W}` applied to the framed strand-past-block
braiding `strandBlockFramed X Y Z W = (a_{X,Y,Z} ⊗ W) ⊙ hexRSrc X (Y⊗Z) W ⊙ a_{Y,Z,W⊗X}`, giving `(a_{X,Y,Z} ⊗ W) ⊙ hexRTgt X (Y⊗Z) W ⊙ a_{Y,Z,W⊗X}`
(`≪⊗≫` for the associators of `B`). The mirror of CR's `blockStrandNestedFirst` (node G′'s first cell). -/
def strandBlockNestedFirst (X Y Z W : B) :
    strandBlockFramed X Y Z W ≅
      (assoc X Y Z ⊗ₘ 𝟙 W) ≫ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ assoc (Y ⊗ Z) X W ≫ (𝟙 (Y ⊗ Z) ⊗ₘ braid X W) ≫
        assoc Y Z (W ⊗ X) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc X Y Z ⊗ₘ 𝟙 W)
      (whiskerRightIso (hexR X (Y ⊗ Z) W) (assoc Y Z (W ⊗ X))) ≪⊗≫
    Iso.refl _

/-- The common prefix of `cyclicShiftMirrorBraidRHead R R' S S'` and `cyclicShiftMirrorFramedLast S S' R R'`: R0 (`cyclicShiftMirrorPentR0⁻¹`), R1 (the
inverse naturality of `b` at `(U_{S'}, a•_{R,R',S})`) and the inverse counit `ε⁻¹_{S',Wᵐ,S}` inserted after `S' ⊗ a•_{R,R',S}`. -/
private def cyclicShiftMirrorBraidRHeadPre (R R' S S' : B) :
    cyclicShiftMirror S S' R R' ≅
      assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫
        braid S' ((R ⊗ R') ⊗ S) ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ braid S' (R ⊗ (R' ⊗ S))) (cyclicShiftMirrorPentR0 R R' S S').symm ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S))
      (whiskerRightIso (braidNat (𝟙 S') (assocInv R R' S)).symm (assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S))
      (whiskerRightIso (assocCounit S' (R ⊗ R') S).symm (braid S' ((R ⊗ R') ⊗ S) ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The tails after the common prefix agree: R3, `η_{R,R',Vᵐ}`, `R_{S',Wᵐ,S}` in the frame, `η⁻¹_{R,R',Vᵐ}` (the framed form) equals `R_{S',Wᵐ,S}`, R3
(the head). Two interchanges (`R_{S',Wᵐ,S}` past `η`, then past R3) and `η ; η⁻¹ = 𝟙`. The mirror of CR's `cyclicShiftBraidRHeadTail_eq`. -/
private theorem cyclicShiftMirrorBraidRHeadTail_eq (R R' S S' : B) :
    (whiskerRightIso (cyclicShiftMirrorPentR3 R R' S S')
        (assoc S' (R ⊗ R') S ≫ braid S' ((R ⊗ R') ⊗ S) ≫ assoc (R ⊗ R') S S') ≪⊗≫
      whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫
          braid S' ((R ⊗ R') ⊗ S) ≫ assoc (R ⊗ R') S S')
        (assocUnit R R' (S ⊗ S')) ≪⊗≫
      whiskerLeftIso (assocInv (S' ⊗ R) R' S)
        (whiskerRightIso (strandBlockNestedFirst S' R R' S) (assocInv R R' (S ⊗ S'))) ≪⊗≫
      whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫
          assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S))
        (assocUnit R R' (S ⊗ S')).symm ≪⊗≫
      Iso.refl (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫
          assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S))) =
    (whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S)
        (hexR S' (R ⊗ R') S) ≪⊗≫
      whiskerRightIso (cyclicShiftMirrorPentR3 R R' S S')
        ((braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≪⊗≫
      Iso.refl (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫
          assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S))) := by
  ext
  simp only [strandBlockNestedFirst, bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.refl_hom, Iso.symm_hom]
  calc _ = (cyclicShiftMirrorPentR3 R R' S S').hom ▷
            (assoc S' (R ⊗ R') S ≫ braid S' ((R ⊗ R') ⊗ S) ≫ assoc (R ⊗ R') S S') ⊗≫
          (((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S)) ≫
                (assoc S' (R ⊗ R') S ≫ braid S' ((R ⊗ R') ⊗ S) ≫ assoc (R ⊗ R') S S')) ◁
              (assocUnit R R' (S ⊗ S')).hom ≫
            ((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S)) ◁ (hexR S' (R ⊗ R') S).hom) ▷
              (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S'))) ⊗≫
          (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫
              assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ◁ (assocUnit R R' (S ⊗ S')).inv ⊗≫
          𝟙 (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫
              assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) := by
        bicategory
    -- first interchange: `S_{S,W,S'}` passes the insertion `ε⁻¹_{V,R',R}`
    _ = (cyclicShiftMirrorPentR3 R R' S S').hom ▷
            (assoc S' (R ⊗ R') S ≫ braid S' ((R ⊗ R') ⊗ S) ≫ assoc (R ⊗ R') S S') ⊗≫
          (((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S)) ◁ (hexR S' (R ⊗ R') S).hom) ▷
              𝟙 ((R ⊗ R') ⊗ (S ⊗ S')) ≫
            ((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S)) ≫
                ((braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S))) ◁
              (assocUnit R R' (S ⊗ S')).hom) ⊗≫
          (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫
              assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ◁ (assocUnit R R' (S ⊗ S')).inv ⊗≫
          𝟙 (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫
              assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) := by
        rw [whisker_exchange ((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S)) ◁ (hexR S' (R ⊗ R') S).hom)
          (assocUnit R R' (S ⊗ S')).hom]
    -- the cancellation `ε⁻¹ ; ε = 𝟙`
    _ = (cyclicShiftMirrorPentR3 R R' S S').hom ▷
            (assoc S' (R ⊗ R') S ≫ braid S' ((R ⊗ R') ⊗ S) ≫ assoc (R ⊗ R') S S') ⊗≫
          (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S)) ◁ (hexR S' (R ⊗ R') S).hom ⊗≫
          ((assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫
                assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ◁ (assocUnit R R' (S ⊗ S')).hom ≫
            (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫
                assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ◁ (assocUnit R R' (S ⊗ S')).inv) ⊗≫
          𝟙 (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫
              assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) := by
        bicategory
    _ = (cyclicShiftMirrorPentR3 R R' S S').hom ▷
            (assoc S' (R ⊗ R') S ≫ braid S' ((R ⊗ R') ⊗ S) ≫ assoc (R ⊗ R') S S') ⊗≫
          (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S)) ◁ (hexR S' (R ⊗ R') S).hom ⊗≫
          𝟙 (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫
              assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) := by
        rw [← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id]
        bicategory
    -- second interchange: `S_{S,W,S'}` passes R3
    _ = ((cyclicShiftMirrorPentR3 R R' S S').hom ▷
            (assoc S' (R ⊗ R') S ≫ braid S' ((R ⊗ R') ⊗ S) ≫ assoc (R ⊗ R') S S') ≫
          (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S)) ◁ (hexR S' (R ⊗ R') S).hom) ⊗≫
          𝟙 (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫
              assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) := by
        bicategory
    _ = ((assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S) ◁ (hexR S' (R ⊗ R') S).hom ≫
          (cyclicShiftMirrorPentR3 R R' S S').hom ▷
            ((braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S))) ⊗≫
          𝟙 (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫
              assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) := by
        rw [← whisker_exchange (cyclicShiftMirrorPentR3 R R' S S').hom (hexR S' (R ⊗ R') S).hom]
    _ = _ := by
        bicategory

set_option maxHeartbeats 1000000 in
/-- (L2ᵐ) The head of `Θᵐ_R` in the frame of node G: `cyclicShiftMirrorBraidRHead R R' S S' = cyclicShiftMirrorFramedLast S S' R R' ≪≫
(a•_{Zᵐ,R',S} ◁ strandBlockNestedFirst S' R R' S ▷ a•_{R,R',Vᵐ}) ≪⊗≫ (prefix₄ᵐ ◁ η⁻¹_{R,R',Vᵐ}) ≪⊗≫ 𝟙` — the head's R2 (`R_{S',Wᵐ,S}` by (V1) along
`a_{S',Wᵐ,S}`) and R3 are the framed form's `ε⁻¹_{S',Wᵐ,S}`, R3, `η_{R,R',Vᵐ}`, `R_{S',Wᵐ,S}` (node G's first cell) and the cancellation of `η_{R,R',Vᵐ}`,
after two interchanges. `prefix₄ᵐ = a•_{Zᵐ,R',S} ⊙ (a_{S',R,R'} ⊗ S) ⊙ (b_{S',Wᵐ} ⊗ S) ⊙ a_{Wᵐ,S',S} ⊙ (Wᵐ ⊗ b_{S',S})` is the head's target
(the mirror `Region4b`). The mirror of CR's `cyclicShiftBraidRHead_eq_framedLast`, cell for cell. -/
theorem cyclicShiftMirrorBraidRHead_eq_framedLast (R R' S S' : B) :
    cyclicShiftMirrorBraidRHead R R' S S' =
      cyclicShiftMirrorFramedLast S S' R R' ≪≫
        whiskerLeftIso (assocInv (S' ⊗ R) R' S)
          (whiskerRightIso (strandBlockNestedFirst S' R R' S) (assocInv R R' (S ⊗ S'))) ≪⊗≫
        whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫
            assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S))
          (assocUnit R R' (S ⊗ S')).symm ≪⊗≫
        Iso.refl _ := by
  -- the head is the common prefix followed by `S_{S,W,S'}`, R3
  have h1 : cyclicShiftMirrorBraidRHead R R' S S' =
      cyclicShiftMirrorBraidRHeadPre R R' S S' ≪⊗≫
        (whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S)
            (hexR S' (R ⊗ R') S) ≪⊗≫
          whiskerRightIso (cyclicShiftMirrorPentR3 R R' S S')
            ((braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≪⊗≫
          Iso.refl (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫
              assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S))) := by
    ext
    simp only [cyclicShiftMirrorBraidRHead, cyclicShiftMirrorBraidRHeadPre, varSrcFirst, bicategoricalIsoComp, Iso.trans_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, Iso.symm_hom]
    bicategory
  -- the framed form is the common prefix followed by R3, `ε⁻¹`, `S_{S,W,S'}` in the frame, `ε`
  have h2 : cyclicShiftMirrorFramedLast S S' R R' ≪≫
      whiskerLeftIso (assocInv (S' ⊗ R) R' S)
        (whiskerRightIso (strandBlockNestedFirst S' R R' S) (assocInv R R' (S ⊗ S'))) ≪⊗≫
      whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫
          assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S))
        (assocUnit R R' (S ⊗ S')).symm ≪⊗≫
      Iso.refl (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫
          assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) =
      cyclicShiftMirrorBraidRHeadPre R R' S S' ≪⊗≫
        (whiskerRightIso (cyclicShiftMirrorPentR3 R R' S S')
            (assoc S' (R ⊗ R') S ≫ braid S' ((R ⊗ R') ⊗ S) ≫ assoc (R ⊗ R') S S') ≪⊗≫
          whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫
              braid S' ((R ⊗ R') ⊗ S) ≫ assoc (R ⊗ R') S S')
            (assocUnit R R' (S ⊗ S')) ≪⊗≫
          whiskerLeftIso (assocInv (S' ⊗ R) R' S)
            (whiskerRightIso (strandBlockNestedFirst S' R R' S) (assocInv R R' (S ⊗ S'))) ≪⊗≫
          whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫
              assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S))
            (assocUnit R R' (S ⊗ S')).symm ≪⊗≫
          Iso.refl (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫
              assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S))) := by
    ext
    simp only [cyclicShiftMirrorFramedLast, cyclicShiftMirrorBraidRHeadPre, strandBlockNestedFirst, bicategoricalIsoComp,
      Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, Iso.symm_hom]
    bicategory
  rw [h1, h2, cyclicShiftMirrorBraidRHeadTail_eq]

end BraidedMonoidalBicategory

end Cattrace
