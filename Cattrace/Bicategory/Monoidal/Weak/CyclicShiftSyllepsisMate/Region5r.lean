import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region5a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region4b
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.FullMateVarCommute

/-!
# Region 5r of the lower mate identity: frame reconciliation between the bricks and the cyclic-shift cells

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (the mate identity `cyclicShiftBraid_swap_eq_vmate`,
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate`; design `lean/.sandbox/G1/direct_plans/CS/DESIGN57.md` §6(c); G1 hand CR,
2026-11-17). Letters `Z = R ⊗ S'`, `Q = S ⊗ R'`, `W = R' ⊗ R`, `V = S' ⊗ S`; `P' = cyclicShift S S' R R'`.

The bricks F, G′ (`Weak.BlockBraidingTwoOpenings`, `Weak.BlockStrandTwoOpenings`) and the cyclic-shift cells (`CyclicShiftBraiding`,
`Region4b`, `Region5a`) frame the same block braidings by different variations of the same pentagonator instances; the reconciliation is
variation calculus, not coherence of `B` alone. The general inverse laws of the variations are landed: `varTgtLast_symm`, `varSrcLast_symm`,
`varSrcFirst_symm` (`Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.FullMateVarCommute`) and `varTgtFirst_symm`
(`Cattrace.Bicategory.VerticalMate`) — the design's (L0), cited here, not restated.

* (L1) `pentVar₂_eq_cyclicShiftPentR3_symm`: Stay's `π₂(S, R', R, S')` (`Weak/Basic.lean`: `π⁻¹` by (V1) along `a_{Q,R,S'}`, then (V4) along
  `S ⊗ a_{R',R,S'}`) is the inverse of the node's R3 cell `cyclicShiftPentR3 R R' S S'` (`π` by (V2) along `a_{Q,R,S'}`, then (V3) along
  `S ⊗ a_{R',R,S'}`): both are mates of `pentagonator S R' R S'` along `whiskerLeftEquivUnit S (assocUnit R' R S')` and
  `assocCounit (S ⊗ R') R S'`. Proof: `varSrcLast_symm`, `varTgtFirst_symm`, then the `⊗≫`-glue.
* `blockStrandNestedFirst X Y Z W`: the first cell of `blockStrandOpenNested X Y Z W` (the axiom's R1, `S_{X,Y⊗Z,W}` in the frame), as a
  2-cell `blockStrandFramed X Y Z W ≅ (X ⊗ a•_{Y,Z,W}) ⊙ hexSTgt X (Y⊗Z) W ⊙ a•_{W⊗X,Y,Z}` (CS adopts the name in `Region5a2`).
* (L2) `cyclicShiftBraidRHead_eq_framedLast`: the head `cyclicShiftBraidRHead R R' S S'` of `Θ_R` (R0–R3 on `P'`, `Region4b`) is
  `cyclicShiftFramedLast S S' R R'` (R0, R1, `η_{S,W,S'}`, R3, `ε⁻¹_{V,R',R}`; `Region5a`) followed by `a_{S,R',Z} ◁ blockStrandNestedFirst S R' R S' ▷ a_{V,R',R}`
  and the cancellation `prefix₄ ◁ ε_{V,R',R}`. The two sides carry the same cells in different orders: the head applies `S_{S,W,S'}` (inside
  its R2 = `varSrcFirst η⁻¹ S`) BEFORE R3, the framed form AFTER R3 and after the insertion of `ε⁻¹`; so the proof is two interchanges
  (`whisker_exchange`, both pinned: `S_{S,W,S'}` past `ε⁻¹_{V,R',R}`, then past `cyclicShiftPentR3`) and the cancellation `ε⁻¹ ; ε = 𝟙`, with
  `bicategory` for the glue; it is split off the common prefix R0, R1, `η` (`cyclicShiftBraidRHeadPre`) by two `bicategory` steps.

No axiom beyond the landed cells; the only non-coherence facts are the four inverse laws (L0) and the interchange law.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryWeak B]

/-- (L1) Stay's `π₂(S, R', R, S')` is the inverse of the node's R3 cell: `pentVar₂ S R' R S' = (cyclicShiftPentR3 R R' S S').symm`. Both are mates
of `pentagonator S R' R S'` along the unit `whiskerLeftEquivUnit S (assocUnit R' R S')` of `S ⊗ a_{R',R,S'}` and the counit
`assocCounit (S ⊗ R') R S'` of `a_{Q,R,S'}`: `π₂ = varTgtLast η (varSrcFirst ε π⁻¹ ≪⊗≫ 𝟙)`, `R3 = varSrcLast η (𝟙 ≪⊗≫ varTgtFirst ε π)`;
`varSrcLast_symm` and `varTgtFirst_symm` (the inverse laws of the variations) reduce the claim to the `⊗≫`-glue. -/
theorem pentVar₂_eq_cyclicShiftPentR3_symm (R R' S S' : B) :
    pentVar₂ S R' R S' = (cyclicShiftPentR3 R R' S S').symm := by
  rw [cyclicShiftPentR3, varSrcLast_symm, pentVar₂]
  congr 1
  rw [← varTgtFirst_symm]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv]
  bicategory

/-- The first cell of `blockStrandOpenNested X Y Z W` (node G′, the axiom's R1): the hexagon `S_{X,Y⊗Z,W}` applied to the framed block braiding
`blockStrandFramed X Y Z W = (X ⊗ a•_{Y,Z,W}) ⊙ hexSSrc X (Y⊗Z) W ⊙ a•_{W⊗X,Y,Z}`, giving `(X ⊗ a•_{Y,Z,W}) ⊙ hexSTgt X (Y⊗Z) W ⊙ a•_{W⊗X,Y,Z}`
(`≪⊗≫` for the associators of `B`). -/
def blockStrandNestedFirst (X Y Z W : B) :
    blockStrandFramed X Y Z W ≅
      (𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ braid (Y ⊗ Z) W) ≫ assocInv X W (Y ⊗ Z) ≫ (braid X W ⊗ₘ 𝟙 (Y ⊗ Z)) ≫
        assocInv (W ⊗ X) Y Z :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (𝟙 X ⊗ₘ assocInv Y Z W)
      (whiskerRightIso (hexS X (Y ⊗ Z) W) (assocInv (W ⊗ X) Y Z)) ≪⊗≫
    Iso.refl _

/-- The common prefix of `cyclicShiftBraidRHead R R' S S'` and `cyclicShiftFramedLast S S' R R'`: R0 (`cyclicShiftPentR0⁻¹`), R1 (the inverse
naturality of `b` at `(a_{S,R',R}, U_{S'})`) and the unit `η_{S,W,S'}` inserted after `a_{S,R',R} ⊗ S'`. -/
private def cyclicShiftBraidRHeadPre (R R' S S' : B) :
    cyclicShift S S' R R' ≅
      assocInv (S ⊗ R') R S' ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ assocInv S (R' ⊗ R) S' ≫
        braid (S ⊗ (R' ⊗ R)) S' ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S ⊗ R') R S' ≫ braid ((S ⊗ R') ⊗ R) S') (cyclicShiftPentR0 R R' S S').symm ≪⊗≫
    whiskerLeftIso (assocInv (S ⊗ R') R S')
      (whiskerRightIso (braidNat (assoc S R' R) (𝟙 S')).symm (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (assocInv (S ⊗ R') R S' ≫ (assoc S R' R ⊗ₘ 𝟙 S'))
      (whiskerRightIso (assocUnit S (R' ⊗ R) S') (braid (S ⊗ (R' ⊗ R)) S' ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The tails after the common prefix agree: R3, `ε⁻¹_{V,R',R}`, `S_{S,W,S'}` in the frame, `ε_{V,R',R}` (the framed form) equals `S_{S,W,S'}`, R3 (the
head). Two interchanges (`S_{S,W,S'}` past `ε⁻¹`, then past R3) and `ε⁻¹ ; ε = 𝟙`. -/
private theorem cyclicShiftBraidRHeadTail_eq (R R' S S' : B) :
    (whiskerRightIso (cyclicShiftPentR3 R R' S S')
        (assocInv S (R' ⊗ R) S' ≫ braid (S ⊗ (R' ⊗ R)) S' ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫
      whiskerLeftIso (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ assocInv S (R' ⊗ R) S' ≫
          braid (S ⊗ (R' ⊗ R)) S' ≫ assocInv S' S (R' ⊗ R))
        (assocCounit (S' ⊗ S) R' R).symm ≪⊗≫
      whiskerLeftIso (assoc S R' (R ⊗ S'))
        (whiskerRightIso (blockStrandNestedFirst S R' R S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
      whiskerLeftIso (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫
          assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)))
        (assocCounit (S' ⊗ S) R' R) ≪⊗≫
      Iso.refl (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫
          assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)))) =
    (whiskerLeftIso (assocInv (S ⊗ R') R S' ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S')
        (hexS S (R' ⊗ R) S') ≪⊗≫
      whiskerRightIso (cyclicShiftPentR3 R R' S S')
        ((𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≪⊗≫
      Iso.refl (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫
          assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)))) := by
  ext
  simp only [blockStrandNestedFirst, bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.refl_hom, Iso.symm_hom]
  calc _ = (cyclicShiftPentR3 R R' S S').hom ▷
            (assocInv S (R' ⊗ R) S' ≫ braid (S ⊗ (R' ⊗ R)) S' ≫ assocInv S' S (R' ⊗ R)) ⊗≫
          (((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S')) ≫
                (assocInv S (R' ⊗ R) S' ≫ braid (S ⊗ (R' ⊗ R)) S' ≫ assocInv S' S (R' ⊗ R))) ◁
              (assocCounit (S' ⊗ S) R' R).inv ≫
            ((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S')) ◁ (hexS S (R' ⊗ R) S').hom) ▷
              (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ⊗≫
          (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫
              assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ◁ (assocCounit (S' ⊗ S) R' R).hom ⊗≫
          𝟙 (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫
              assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) := by
        bicategory
    -- first interchange: `S_{S,W,S'}` passes the insertion `ε⁻¹_{V,R',R}`
    _ = (cyclicShiftPentR3 R R' S S').hom ▷
            (assocInv S (R' ⊗ R) S' ≫ braid (S ⊗ (R' ⊗ R)) S' ≫ assocInv S' S (R' ⊗ R)) ⊗≫
          (((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S')) ◁ (hexS S (R' ⊗ R) S').hom) ▷
              𝟙 ((S' ⊗ S) ⊗ (R' ⊗ R)) ≫
            ((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S')) ≫
                ((𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)))) ◁
              (assocCounit (S' ⊗ S) R' R).inv) ⊗≫
          (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫
              assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ◁ (assocCounit (S' ⊗ S) R' R).hom ⊗≫
          𝟙 (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫
              assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) := by
        rw [whisker_exchange ((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S')) ◁ (hexS S (R' ⊗ R) S').hom)
          (assocCounit (S' ⊗ S) R' R).inv]
    -- the cancellation `ε⁻¹ ; ε = 𝟙`
    _ = (cyclicShiftPentR3 R R' S S').hom ▷
            (assocInv S (R' ⊗ R) S' ≫ braid (S ⊗ (R' ⊗ R)) S' ≫ assocInv S' S (R' ⊗ R)) ⊗≫
          (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S')) ◁ (hexS S (R' ⊗ R) S').hom ⊗≫
          ((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫
                assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ◁ (assocCounit (S' ⊗ S) R' R).inv ≫
            (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫
                assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ◁ (assocCounit (S' ⊗ S) R' R).hom) ⊗≫
          𝟙 (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫
              assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) := by
        bicategory
    _ = (cyclicShiftPentR3 R R' S S').hom ▷
            (assocInv S (R' ⊗ R) S' ≫ braid (S ⊗ (R' ⊗ R)) S' ≫ assocInv S' S (R' ⊗ R)) ⊗≫
          (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S')) ◁ (hexS S (R' ⊗ R) S').hom ⊗≫
          𝟙 (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫
              assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) := by
        rw [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]
        bicategory
    -- second interchange: `S_{S,W,S'}` passes R3
    _ = ((cyclicShiftPentR3 R R' S S').hom ▷
            (assocInv S (R' ⊗ R) S' ≫ braid (S ⊗ (R' ⊗ R)) S' ≫ assocInv S' S (R' ⊗ R)) ≫
          (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S')) ◁ (hexS S (R' ⊗ R) S').hom) ⊗≫
          𝟙 (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫
              assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) := by
        bicategory
    _ = ((assocInv (S ⊗ R') R S' ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S') ◁ (hexS S (R' ⊗ R) S').hom ≫
          (cyclicShiftPentR3 R R' S S').hom ▷
            ((𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)))) ⊗≫
          𝟙 (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫
              assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) := by
        rw [← whisker_exchange (cyclicShiftPentR3 R R' S S').hom (hexS S (R' ⊗ R) S').hom]
    _ = _ := by
        bicategory

set_option maxHeartbeats 1000000 in
/-- (L2) The head of `Θ_R` in the frame of node G′: `cyclicShiftBraidRHead R R' S S' = cyclicShiftFramedLast S S' R R' ≪≫
(a_{S,R',Z} ◁ blockStrandNestedFirst S R' R S' ▷ a_{V,R',R}) ≪⊗≫ (prefix₄ ◁ ε_{V,R',R}) ≪⊗≫ 𝟙` — the head's R2 (`S_{S,W,S'}` by (V1) along `a•_{S,W,S'}`) and
R3 are the framed form's `η_{S,W,S'}`, R3, `ε⁻¹_{V,R',R}`, `S_{S,W,S'}` (node G′'s first cell) and the cancellation of `ε⁻¹_{V,R',R}`, after two interchanges.
`prefix₄ = a_{S,R',Z} ⊙ (S ⊗ a•_{R',R,S'}) ⊙ (S ⊗ b_{W,S'}) ⊙ a•_{S,S',W} ⊙ (b_{S,S'} ⊗ W)` is the head's target (`Region4b`). -/
theorem cyclicShiftBraidRHead_eq_framedLast (R R' S S' : B) :
    cyclicShiftBraidRHead R R' S S' =
      cyclicShiftFramedLast S S' R R' ≪≫
        whiskerLeftIso (assoc S R' (R ⊗ S'))
          (whiskerRightIso (blockStrandNestedFirst S R' R S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
        whiskerLeftIso (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫
            assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)))
          (assocCounit (S' ⊗ S) R' R) ≪⊗≫
        Iso.refl _ := by
  -- the head is the common prefix followed by `S_{S,W,S'}`, R3
  have h1 : cyclicShiftBraidRHead R R' S S' =
      cyclicShiftBraidRHeadPre R R' S S' ≪⊗≫
        (whiskerLeftIso (assocInv (S ⊗ R') R S' ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S')
            (hexS S (R' ⊗ R) S') ≪⊗≫
          whiskerRightIso (cyclicShiftPentR3 R R' S S')
            ((𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≪⊗≫
          Iso.refl (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫
              assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)))) := by
    ext
    simp only [cyclicShiftBraidRHead, cyclicShiftBraidRHeadPre, varSrcFirst, bicategoricalIsoComp, Iso.trans_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, Iso.symm_hom, Iso.symm_inv]
    bicategory
  -- the framed form is the common prefix followed by R3, `ε⁻¹`, `S_{S,W,S'}` in the frame, `ε`
  have h2 : cyclicShiftFramedLast S S' R R' ≪≫
      whiskerLeftIso (assoc S R' (R ⊗ S'))
        (whiskerRightIso (blockStrandNestedFirst S R' R S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
      whiskerLeftIso (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫
          assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)))
        (assocCounit (S' ⊗ S) R' R) ≪⊗≫
      Iso.refl (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫
          assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) =
      cyclicShiftBraidRHeadPre R R' S S' ≪⊗≫
        (whiskerRightIso (cyclicShiftPentR3 R R' S S')
            (assocInv S (R' ⊗ R) S' ≫ braid (S ⊗ (R' ⊗ R)) S' ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫
          whiskerLeftIso (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ assocInv S (R' ⊗ R) S' ≫
              braid (S ⊗ (R' ⊗ R)) S' ≫ assocInv S' S (R' ⊗ R))
            (assocCounit (S' ⊗ S) R' R).symm ≪⊗≫
          whiskerLeftIso (assoc S R' (R ⊗ S'))
            (whiskerRightIso (blockStrandNestedFirst S R' R S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
          whiskerLeftIso (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫
              assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)))
            (assocCounit (S' ⊗ S) R' R) ≪⊗≫
          Iso.refl (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫
              assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)))) := by
    ext
    simp only [cyclicShiftFramedLast, cyclicShiftBraidRHeadPre, blockStrandNestedFirst, bicategoricalIsoComp,
      Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, Iso.symm_hom]
    bicategory
  rw [h1, h2, cyclicShiftBraidRHeadTail_eq]

end BraidedMonoidalBicategory

end Cattrace
