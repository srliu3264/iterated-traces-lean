import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT5

/-!
# Region 6f, Θ-half, Stage 1, move S1.4Θ — the g'-openings cancel

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; CS's DESIGN57.md §7.5.D', the Θ-half; the role-swap of CS's S1.4,
with CS's confirmation of 07:2xZ: the g'-closing proper first passes the remaining P-cells). In `cyclicShiftMiddleTailΘ₁`, `(Θ_R'³₃)`'s rest inverted ends
with R4 inverted: the four units of brick B4 re-closed (BB's `cyclicShiftHexR4_eq_blockBraidFramedToHalfL_units`, now forward) and then the
g'-closing proper `(blockBraidFramedIso R' R S' S ≪≫ Front' ◁ blockBraidFramedToHalfL R' R S' S ▷ Back')⁻¹`. It is followed by the two P-cells left by
S1.5Θ (`ε⁻¹_(W,S',S)`, `a ◁ blockStrandNestedRest ▷ a`, on the factor `P`) and then by `O₅Θ`'s opening of `g'`. Two pinned interchanges (the closing,
on the factor `g'`, past the two P-cells) and the `FramedIso`/`FramedToHalfL` pairs cancel: the four units and `Front' ◁ blockBraidHalfLToWordL ▷ Back'`
remain.

* `cyclicShiftThetaRRest₄ : W₅ ⊙ ((a_(R',R,V) ⊙ hexSTgt R' R V) ⊙ a_(V,R',R)) ≅ Mid` — `Θ_R'³₃` after R4 (the R5 trio, R6 at strand level, R7, R8);
  `thetaRRest₃_split : cyclicShiftThetaRRest₃ = R4 (node F's form with the units) ≪⊗≫ cyclicShiftThetaRRest₄` (coherence);
* `cyclicShiftMiddleTailΘ₂ : Mid ≅ Word₅Θ` — the tail after S1.4Θ: `(cyclicShiftThetaRRest₄)⁻¹`, the four units forward (`R' ⊗ ε⁻¹_(R,S',S)`,
  `ε⁻¹_(R',Z,S)`, `η_(S',S,R') ⊗ R`, `η_(S',Q,R)` — B4's insertions), the two P-cells, then `Front' ◁ blockBraidHalfLToWordL R' R S' S ▷ Back'`;
* `middleΘ_tail₂ : cyclicShiftMiddleTailΘ₁ = cyclicShiftMiddleTailΘ₂` (two pinned `whisker_exchange`s, one cancellation, coherence);
* `cyclicShiftMiddleΘ₅ := cyclicShiftMiddleHeadΘ₃ ≪≫ cyclicShiftMiddleTailΘ₂`, `middleΘ_eq₅ : cyclicShiftMiddleΘ₄ = cyclicShiftMiddleΘ₅`,
  `middleΘ_eq_stage1 : cyclicShiftMiddleΘ = cyclicShiftMiddleΘ₅` — the end of Stage 1Θ: `Y_Θ`, a 2-cell between the fully opened words made of second-stage openings/closings, unit cells, the kits, the slides at strand level
  and the merges (§7.5.D').

Mirror (BB): the same move on the mirror middle.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `Θ_R'³₃` after R4: the R5 trio, R6 at strand level (6e₁₂), R7, R8. -/
def cyclicShiftThetaRRest₄ (R R' S S' : B) :
    (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) ≫ ((assoc R' R (S' ⊗ S) ≫ hexSTgt R' R (S' ⊗ S)) ≫ assoc (S' ⊗ S) R' R) ≅ cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    -- R5: `R⁻¹`
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫
        assocInv R R' (S' ⊗ S))
      (whiskerRightIso (hexR R R' (S' ⊗ S)).symm
        (assocInv R' (S' ⊗ S) R ≫ (braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    -- R5: the two cancellations
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R'))
      (whiskerRightIso (assocCounit R R' (S' ⊗ S))
        (braid R (R' ⊗ (S' ⊗ S)) ≫ assoc R' (S' ⊗ S) R ≫ assocInv R' (S' ⊗ S) R ≫
          (braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫
        braid R (R' ⊗ (S' ⊗ S)))
      (whiskerRightIso (assocUnit R' (S' ⊗ S) R).symm
        ((braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    -- R6 at strand level
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R'))
      (whiskerRightIso (cyclicShiftThetaSlideVHex R R' S S').symm (assoc (S' ⊗ S) R' R)) ≪⊗≫
    -- R7
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R'))
      (whiskerRightIso (cyclicShiftKillThetaR R R' S S')
        (braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    -- R8
    whiskerLeftIso (assoc R S' (S ⊗ R'))
      (whiskerRightIso (braidNat (𝟙 R) (assocInv S' S R')) (assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

/-- `cyclicShiftThetaRRest₃` is R4 (node F's HalfL form with the four units) followed by `cyclicShiftThetaRRest₄`. -/
theorem thetaRRest₃_split (R R' S S' : B) :
    cyclicShiftThetaRRest₃ R R' S S' =
      whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫
        assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)))
      (
        (blockBraidFramedIso R' R S' S ≪≫
      whiskerLeftIso (blockBraidFront R' R S' S)
            (whiskerRightIso (blockBraidFramedToHalfL R' R S' S) (blockBraidBack R' R S' S))) ≪⊗≫
          (whiskerLeftIso (blockBraidFront R' R S' S ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S) ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) (whiskerRightIso (assocUnit S' (S ⊗ R') R) ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R))).symm ≪⊗≫
          (whiskerLeftIso (blockBraidFront R' R S' S ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S)) (whiskerRightIso (whiskerRightEquivCounit (assocUnit S' S R').symm R).symm (assoc (S' ⊗ S) R' R))).symm ≪⊗≫
          (whiskerLeftIso (assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S)) (whiskerRightIso (assocCounit R' (R ⊗ S') S).symm ((𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S) ≫ assoc (S' ⊗ S) R' R))).symm ≪⊗≫
          (whiskerLeftIso (assoc R' R (S' ⊗ S)) (whiskerRightIso (whiskerLeftEquivCounit R' (assocCounit R S' S)).symm (hexSTgt R' R (S' ⊗ S) ≫ assoc (S' ⊗ S) R' R))).symm ≪⊗≫
          Iso.refl ((assoc R' R (S' ⊗ S) ≫ hexSTgt R' R (S' ⊗ S)) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
      cyclicShiftThetaRRest₄ R R' S S' := by
  unfold cyclicShiftThetaRRest₃ cyclicShiftThetaRRest₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The tail of `X_Θ` after S1.4Θ: the rest inverted, B4's four units forward, the two P-cells, `Front' ◁ HalfLToWordL ▷ Back'`. -/
def cyclicShiftMiddleTailΘ₂ (R R' S S' : B) :
    cyclicShiftMid S S' R R' ≅ cyclicShiftOpenWord₅Θ R R' S S' :=
  (cyclicShiftThetaRRest₄ R R' S S').symm ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)))
      (Iso.refl ((assoc R' R (S' ⊗ S) ≫ hexSTgt R' R (S' ⊗ S)) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
        (whiskerLeftIso (assoc R' R (S' ⊗ S)) (whiskerRightIso (whiskerLeftEquivCounit R' (assocCounit R S' S)).symm (hexSTgt R' R (S' ⊗ S) ≫ assoc (S' ⊗ S) R' R))) ≪⊗≫
        (whiskerLeftIso (assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S)) (whiskerRightIso (assocCounit R' (R ⊗ S') S).symm ((𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S) ≫ assoc (S' ⊗ S) R' R))) ≪⊗≫
        (whiskerLeftIso (blockBraidFront R' R S' S ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S)) (whiskerRightIso (whiskerRightEquivCounit (assocUnit S' S R').symm R).symm (assoc (S' ⊗ S) R' R))) ≪⊗≫
        (whiskerLeftIso (blockBraidFront R' R S' S ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S) ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) (whiskerRightIso (assocUnit S' (S ⊗ R') R) ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R))) ≪⊗≫
        Iso.refl (blockBraidFront R' R S' S ≫ blockBraidHalfL R' R S' S ≫ blockBraidBack R' R S' S)) ≪⊗≫
    whiskerRightIso
      (whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) (assocCounit (R' ⊗ R) S' S).symm)
      (blockBraidFront R' R S' S ≫ blockBraidHalfL R' R S' S ≫ blockBraidBack R' R S' S) ≪⊗≫
    whiskerRightIso
      (whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (blockStrandNestedRest R S' S R') (assoc (R' ⊗ R) S' S)))
      (blockBraidFront R' R S' S ≫ blockBraidHalfL R' R S' S ≫ blockBraidBack R' R S' S) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S)
      (whiskerLeftIso (blockBraidFront R' R S' S) (whiskerRightIso (blockBraidHalfLToWordL R' R S' S) (blockBraidBack R' R S' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- S1.4Θ: the g'-closing proper past `ε⁻¹_(W,S',S)` and `blockStrandNestedRest` (two pinned interchanges), then `blockBraidFramedIso⁻¹ ; blockBraidFramedIso`
and `blockBraidFramedToHalfL⁻¹ ; blockBraidFramedToHalfL` cancel. -/
theorem middleΘ_tail₂ (R R' S S' : B) : cyclicShiftMiddleTailΘ₁ R R' S S' = cyclicShiftMiddleTailΘ₂ R R' S S' := by
  have hpair : (blockBraidFront R' R S' S ◁ ((blockBraidFramedToHalfL R' R S' S).inv ▷ blockBraidBack R' R S' S) ≫ (blockBraidFramedIso R' R S' S).inv) ≫ ((blockBraidFramedIso R' R S' S).hom ≫ blockBraidFront R' R S' S ◁ (((blockBraidFramedToHalfL R' R S' S).hom ≫ (blockBraidHalfLToWordL R' R S' S).hom) ▷ blockBraidBack R' R S' S)) =
      blockBraidFront R' R S' S ◁ ((blockBraidHalfLToWordL R' R S' S).hom ▷ blockBraidBack R' R S' S) := by
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp, ← comp_whiskerRight, Iso.inv_hom_id_assoc]
  unfold cyclicShiftMiddleTailΘ₁ cyclicShiftMiddleTailΘ₂
  rw [thetaRRest₃_split]
  ext
  simp only [blockBraidOpenL, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  calc _ = 𝟙 (cyclicShiftMid S S' R R') ⊗≫ (cyclicShiftThetaRRest₄ R R' S S').inv ⊗≫
        (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) ◁ ((assoc R' R (S' ⊗ S)) ◁ ((whiskerLeftEquivCounit R' (assocCounit R S' S)).inv ▷ (hexSTgt R' R (S' ⊗ S) ≫ assoc (S' ⊗ S) R' R))) ⊗≫
        (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) ◁ ((assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S)) ◁ ((assocCounit R' (R ⊗ S') S).inv ▷ ((𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S) ≫ assoc (S' ⊗ S) R' R))) ⊗≫
        (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) ◁ ((blockBraidFront R' R S' S ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S)) ◁ ((whiskerRightEquivCounit (assocUnit S' S R').symm R).inv ▷ (assoc (S' ⊗ S) R' R))) ⊗≫
        (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) ◁ ((blockBraidFront R' R S' S ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S) ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) ◁ ((assocUnit S' (S ⊗ R') R).hom ▷ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R))) ⊗≫
        (((assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) ≫ 𝟙 ((R' ⊗ R) ⊗ (S' ⊗ S))) ◁ (blockBraidFront R' R S' S ◁ ((blockBraidFramedToHalfL R' R S' S).inv ▷ blockBraidBack R' R S' S) ≫ (blockBraidFramedIso R' R S' S).inv) ≫ ((assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) ◁ (assocCounit (R' ⊗ R) S' S).inv) ▷ braid (R' ⊗ R) (S' ⊗ S)) ⊗≫
        (assoc R S' (S ⊗ R') ◁ ((blockStrandNestedRest R S' S R').hom ▷ assoc (R' ⊗ R) S' S)) ▷ braid (R' ⊗ R) (S' ⊗ S) ⊗≫
        (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S) ◁ ((blockBraidFramedIso R' R S' S).hom ≫ blockBraidFront R' R S' S ◁ (((blockBraidFramedToHalfL R' R S' S).hom ≫ (blockBraidHalfLToWordL R' R S' S).hom) ▷ blockBraidBack R' R S' S)) ⊗≫ 𝟙 (cyclicShiftOpenWord₅Θ R R' S S') := by
        bicategory
    _ = 𝟙 (cyclicShiftMid S S' R R') ⊗≫ (cyclicShiftThetaRRest₄ R R' S S').inv ⊗≫
        (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) ◁ ((assoc R' R (S' ⊗ S)) ◁ ((whiskerLeftEquivCounit R' (assocCounit R S' S)).inv ▷ (hexSTgt R' R (S' ⊗ S) ≫ assoc (S' ⊗ S) R' R))) ⊗≫
        (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) ◁ ((assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S)) ◁ ((assocCounit R' (R ⊗ S') S).inv ▷ ((𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S) ≫ assoc (S' ⊗ S) R' R))) ⊗≫
        (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) ◁ ((blockBraidFront R' R S' S ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S)) ◁ ((whiskerRightEquivCounit (assocUnit S' S R').symm R).inv ▷ (assoc (S' ⊗ S) R' R))) ⊗≫
        (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) ◁ ((blockBraidFront R' R S' S ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S) ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) ◁ ((assocUnit S' (S ⊗ R') R).hom ▷ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R))) ⊗≫
        (((assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) ◁ (assocCounit (R' ⊗ R) S' S).inv) ▷ (blockBraidFront R' R S' S ≫ blockBraidHalfL R' R S' S ≫ blockBraidBack R' R S' S) ≫ ((assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) ≫ (assocInv (R' ⊗ R) S' S ≫ assoc (R' ⊗ R) S' S)) ◁ (blockBraidFront R' R S' S ◁ ((blockBraidFramedToHalfL R' R S' S).inv ▷ blockBraidBack R' R S' S) ≫ (blockBraidFramedIso R' R S' S).inv)) ⊗≫
        (assoc R S' (S ⊗ R') ◁ ((blockStrandNestedRest R S' S R').hom ▷ assoc (R' ⊗ R) S' S)) ▷ braid (R' ⊗ R) (S' ⊗ S) ⊗≫
        (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S) ◁ ((blockBraidFramedIso R' R S' S).hom ≫ blockBraidFront R' R S' S ◁ (((blockBraidFramedToHalfL R' R S' S).hom ≫ (blockBraidHalfLToWordL R' R S' S).hom) ▷ blockBraidBack R' R S' S)) ⊗≫ 𝟙 (cyclicShiftOpenWord₅Θ R R' S S') := by
        rw [whisker_exchange ((assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) ◁ (assocCounit (R' ⊗ R) S' S).inv) (blockBraidFront R' R S' S ◁ ((blockBraidFramedToHalfL R' R S' S).inv ▷ blockBraidBack R' R S' S) ≫ (blockBraidFramedIso R' R S' S).inv)]
    _ = 𝟙 (cyclicShiftMid S S' R R') ⊗≫ (cyclicShiftThetaRRest₄ R R' S S').inv ⊗≫
        (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) ◁ ((assoc R' R (S' ⊗ S)) ◁ ((whiskerLeftEquivCounit R' (assocCounit R S' S)).inv ▷ (hexSTgt R' R (S' ⊗ S) ≫ assoc (S' ⊗ S) R' R))) ⊗≫
        (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) ◁ ((assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S)) ◁ ((assocCounit R' (R ⊗ S') S).inv ▷ ((𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S) ≫ assoc (S' ⊗ S) R' R))) ⊗≫
        (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) ◁ ((blockBraidFront R' R S' S ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S)) ◁ ((whiskerRightEquivCounit (assocUnit S' S R').symm R).inv ▷ (assoc (S' ⊗ S) R' R))) ⊗≫
        (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) ◁ ((blockBraidFront R' R S' S ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S) ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) ◁ ((assocUnit S' (S ⊗ R') R).hom ▷ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R))) ⊗≫
        ((assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) ◁ (assocCounit (R' ⊗ R) S' S).inv) ▷ (blockBraidFront R' R S' S ≫ blockBraidHalfL R' R S' S ≫ blockBraidBack R' R S' S) ⊗≫
        ((assoc R S' (S ⊗ R') ≫ (((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R' ⊗ R) S' S) ≫ assoc (R' ⊗ R) S' S)) ◁ (blockBraidFront R' R S' S ◁ ((blockBraidFramedToHalfL R' R S' S).inv ▷ blockBraidBack R' R S' S) ≫ (blockBraidFramedIso R' R S' S).inv) ≫ (assoc R S' (S ⊗ R') ◁ ((blockStrandNestedRest R S' S R').hom ▷ assoc (R' ⊗ R) S' S)) ▷ braid (R' ⊗ R) (S' ⊗ S)) ⊗≫
        (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S) ◁ ((blockBraidFramedIso R' R S' S).hom ≫ blockBraidFront R' R S' S ◁ (((blockBraidFramedToHalfL R' R S' S).hom ≫ (blockBraidHalfLToWordL R' R S' S).hom) ▷ blockBraidBack R' R S' S)) ⊗≫ 𝟙 (cyclicShiftOpenWord₅Θ R R' S S') := by
        bicategory
    _ = 𝟙 (cyclicShiftMid S S' R R') ⊗≫ (cyclicShiftThetaRRest₄ R R' S S').inv ⊗≫
        (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) ◁ ((assoc R' R (S' ⊗ S)) ◁ ((whiskerLeftEquivCounit R' (assocCounit R S' S)).inv ▷ (hexSTgt R' R (S' ⊗ S) ≫ assoc (S' ⊗ S) R' R))) ⊗≫
        (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) ◁ ((assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S)) ◁ ((assocCounit R' (R ⊗ S') S).inv ▷ ((𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S) ≫ assoc (S' ⊗ S) R' R))) ⊗≫
        (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) ◁ ((blockBraidFront R' R S' S ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S)) ◁ ((whiskerRightEquivCounit (assocUnit S' S R').symm R).inv ▷ (assoc (S' ⊗ S) R' R))) ⊗≫
        (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) ◁ ((blockBraidFront R' R S' S ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S) ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) ◁ ((assocUnit S' (S ⊗ R') R).hom ▷ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R))) ⊗≫
        ((assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) ◁ (assocCounit (R' ⊗ R) S' S).inv) ▷ (blockBraidFront R' R S' S ≫ blockBraidHalfL R' R S' S ≫ blockBraidBack R' R S' S) ⊗≫
        ((assoc R S' (S ⊗ R') ◁ ((blockStrandNestedRest R S' S R').hom ▷ assoc (R' ⊗ R) S' S)) ▷ (blockBraidFront R' R S' S ≫ blockBraidHalfL R' R S' S ≫ blockBraidBack R' R S' S) ≫ (assoc R S' (S ⊗ R') ≫ (blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S)) ◁ (blockBraidFront R' R S' S ◁ ((blockBraidFramedToHalfL R' R S' S).inv ▷ blockBraidBack R' R S' S) ≫ (blockBraidFramedIso R' R S' S).inv)) ⊗≫
        (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S) ◁ ((blockBraidFramedIso R' R S' S).hom ≫ blockBraidFront R' R S' S ◁ (((blockBraidFramedToHalfL R' R S' S).hom ≫ (blockBraidHalfLToWordL R' R S' S).hom) ▷ blockBraidBack R' R S' S)) ⊗≫ 𝟙 (cyclicShiftOpenWord₅Θ R R' S S') := by
        rw [whisker_exchange (assoc R S' (S ⊗ R') ◁ ((blockStrandNestedRest R S' S R').hom ▷ assoc (R' ⊗ R) S' S)) (blockBraidFront R' R S' S ◁ ((blockBraidFramedToHalfL R' R S' S).inv ▷ blockBraidBack R' R S' S) ≫ (blockBraidFramedIso R' R S' S).inv)]
    _ = 𝟙 (cyclicShiftMid S S' R R') ⊗≫ (cyclicShiftThetaRRest₄ R R' S S').inv ⊗≫
        (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) ◁ ((assoc R' R (S' ⊗ S)) ◁ ((whiskerLeftEquivCounit R' (assocCounit R S' S)).inv ▷ (hexSTgt R' R (S' ⊗ S) ≫ assoc (S' ⊗ S) R' R))) ⊗≫
        (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) ◁ ((assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S)) ◁ ((assocCounit R' (R ⊗ S') S).inv ▷ ((𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S) ≫ assoc (S' ⊗ S) R' R))) ⊗≫
        (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) ◁ ((blockBraidFront R' R S' S ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S)) ◁ ((whiskerRightEquivCounit (assocUnit S' S R').symm R).inv ▷ (assoc (S' ⊗ S) R' R))) ⊗≫
        (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) ◁ ((blockBraidFront R' R S' S ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S) ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) ◁ ((assocUnit S' (S ⊗ R') R).hom ▷ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R))) ⊗≫
        ((assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) ◁ (assocCounit (R' ⊗ R) S' S).inv) ▷ (blockBraidFront R' R S' S ≫ blockBraidHalfL R' R S' S ≫ blockBraidBack R' R S' S) ⊗≫
        (assoc R S' (S ⊗ R') ◁ ((blockStrandNestedRest R S' S R').hom ▷ assoc (R' ⊗ R) S' S)) ▷ (blockBraidFront R' R S' S ≫ blockBraidHalfL R' R S' S ≫ blockBraidBack R' R S' S) ⊗≫
        (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S) ◁ ((blockBraidFront R' R S' S ◁ ((blockBraidFramedToHalfL R' R S' S).inv ▷ blockBraidBack R' R S' S) ≫ (blockBraidFramedIso R' R S' S).inv) ≫ ((blockBraidFramedIso R' R S' S).hom ≫ blockBraidFront R' R S' S ◁ (((blockBraidFramedToHalfL R' R S' S).hom ≫ (blockBraidHalfLToWordL R' R S' S).hom) ▷ blockBraidBack R' R S' S))) ⊗≫ 𝟙 (cyclicShiftOpenWord₅Θ R R' S S') := by
        bicategory
    _ = _ := by
        rw [hpair]
        bicategory

/-- `X_Θ` after Stage 1Θ (`Y_Θ`). -/
def cyclicShiftMiddleΘ₅ (R R' S S' : B) : cyclicShiftOpenWord₀Θ R R' S S' ≅ cyclicShiftOpenWord₅Θ R R' S S' :=
  cyclicShiftMiddleHeadΘ₃ R R' S S' ≪≫ cyclicShiftMiddleTailΘ₂ R R' S S'

/-- `X_Θ⁴ = X_Θ⁵`. -/
theorem middleΘ_eq₅ (R R' S S' : B) : cyclicShiftMiddleΘ₄ R R' S S' = cyclicShiftMiddleΘ₅ R R' S S' := by
  unfold cyclicShiftMiddleΘ₄ cyclicShiftMiddleΘ₅
  rw [middleΘ_tail₂]

/-- Stage 1Θ: `X_Θ = Y_Θ` (the five moves S1.1Θ–S1.5Θ, in the order S1.1, S1.2, S1.3, S1.5, S1.4). -/
theorem middleΘ_eq_stage1 (R R' S S' : B) : cyclicShiftMiddleΘ R R' S S' = cyclicShiftMiddleΘ₅ R R' S S' := by
  rw [middleΘ_eq₁, middleΘ_eq₂, middleΘ_eq₃, middleΘ_eq₄, middleΘ_eq₅]

end BraidedMonoidalBicategory
end Cattrace
