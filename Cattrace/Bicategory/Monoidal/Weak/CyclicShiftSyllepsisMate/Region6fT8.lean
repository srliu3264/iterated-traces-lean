import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT7

/-!
# Region 6f, Θ-half, Stage 2, move S2.1Θ (end) — the f'-cells grouped; FBΘ's LHS `cyclicShiftThetaFPartK`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; CS's DESIGN57.md §7.5.D''Θ, pair 3; the twin of CS's Region6f3a
and of the end of Region6f3b). In `cyclicShiftMiddleHeadΘ₃` the f'-cells yΘ2 (`Front ◁ (blockBraidHalfLToWordL R S' S R')⁻¹ ▷ Back`) and yΘ3 (B3's two
frame cells) act on `Front ⊙ WordL ⊙ Back ⊙ a•_{Q,R,S'}` and produce `a_{R,S',Q} ⊙ hexSTgt R S' Q`; grouped as `cyclicShiftThetaFPart` and followed by `K_L`'s
opening block (Region6fT7) they are FBΘ's LHS `cyclicShiftThetaFPartK`, one cell of `X_Θ⁶`.

* `cyclicShiftThetaFPart`, `cyclicShiftThetaFPartK : Front ⊙ WordL ⊙ Back ⊙ a•_{Q,R,S'} ≅ a_{R,S',Q} ⊙ [R ⊗ b_{S',Q} opened] ⊙ a•_{R,Q,S'} ⊙ (b_{R,Q} ⊗ S')`
  (FBΘ's LHS for SU2: the hexagons `(tensorLeftIso₃₃ R (hexR S' S R'))⁻¹` of yΘ2 and `tensorLeftIso₃₃ R (hexR S' S R')` of the kill's cell (4) cancel; yΘ2's
  `(tensorRightIso₃₃ (hexR R S R') S')⁻¹` stays — Stage 3);
* `cyclicShiftMiddleHeadΘ₄`, `middleΘ_head₄ : cyclicShiftMiddleHeadΘ₃ = cyclicShiftMiddleHeadΘ₄` (`thetaLRest₂_eq₃`, coherence);
* `cyclicShiftMiddleΘ₆ := cyclicShiftMiddleHeadΘ₄ ≪≫ cyclicShiftMiddleTailΘ₂`, `middleΘ_eq₆ : cyclicShiftMiddleΘ₅ = cyclicShiftMiddleΘ₆`.

Mirror (BB): the same grouping at the mirrored letters; M-half (CS): `cyclicShiftFPart`, `cyclicShiftFPartKZ`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The f'-cells of `Y_Θ` (yΘ2, yΘ3): `f'` re-closed through the L-route's second stage inverted (`Front ◁ (blockBraidHalfLToWordL R S' S R')⁻¹ ▷ Back`),
then B3's two frame cells — from `Front ⊙ WordL ⊙ Back ⊙ a•_{Q,R,S'}` to `a_{R,S',Q} ⊙ hexSTgt R S' Q`. The twin of `cyclicShiftFPart`. -/
def cyclicShiftThetaFPart (R R' S S' : B) :
    (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ≫ assocInv (S ⊗ R') R S' ≅ assoc R S' (S ⊗ R') ≫ hexSTgt R S' (S ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R') (whiskerRightIso (blockBraidHalfLToWordL R S' S R').symm (blockBraidBack R S' S R')))
      (assocInv (S ⊗ R') R S') ≪⊗≫
    whiskerRightIso (blockBraidFrontHalfLHead R R' S S')
      (hexSTgt R S' (S ⊗ R') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ hexSTgt R S' (S ⊗ R')) (blockBraidHalfLBackTail R R' S S') ≪⊗≫
    Iso.refl _

/-- FBΘ's LHS: the f'-cells of `Y_Θ` (`cyclicShiftThetaFPart`), then `K_L`'s opening block `cyclicShiftKillThetaLOpen` — from
`Front ⊙ WordL ⊙ Back ⊙ a•_{Q,R,S'}` to `a_{R,S',Q} ⊙ ((R ⊗ a•_{S',S,R'}) ⊙ (R ⊗ hexRTgt S' S R')[three letters] ⊙ (R ⊗ a•_{S,R',S'})) ⊙ a•_{R,Q,S'} ⊙ (b_{R,Q} ⊗ S')`.
SU2's brick FBΘ is about it (DESIGN57 §7.5.D''Θ, pair 3): its two `tensorLeftIso₃₃ R (hexR S' S R')` cancel, `(tensorRightIso₃₃ (hexR R S R') S')⁻¹` stays (Stage 3). -/
def cyclicShiftThetaFPartK (R R' S S' : B) :
    (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ≫ assocInv (S ⊗ R') R S' ≅
      assoc R S' (S ⊗ R') ≫ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) ≫ assocInv R (S ⊗ R') S' ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') :=
  cyclicShiftThetaFPart R R' S S' ≪≫ cyclicShiftKillThetaLOpen R R' S S'

/-- `X_Θ`'s head after Stage 2's first move: yΘ0, yΘ1, FBΘ's LHS as one cell, then `Θ_L'`'s rest after `K_L`'s opening block. -/
def cyclicShiftMiddleHeadΘ₄ (R R' S S' : B) :
    cyclicShiftOpenWord₀Θ R R' S S' ≅ cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R')
      (whiskerLeftIso (assoc S R' (R ⊗ S'))
        (whiskerRightIso (blockStrandHexToHalf S R' R S' ≪≫ blockStrandHalfToWord S R' R S').symm (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R')
        (whiskerRightIso (assocUnit S R' (R ⊗ S')).symm
            (hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
          whiskerRightIso (assocCounit (S ⊗ R') R S').symm
            (hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
          Iso.refl (assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫
            assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaFPartK R R' S S') (assoc (S ⊗ R') R S' ≫ hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    cyclicShiftThetaLRest₃ R R' S S'

set_option maxHeartbeats 1000000 in
/-- `cyclicShiftMiddleHeadΘ₃ = cyclicShiftMiddleHeadΘ₄` (`thetaLRest₂_eq₃`; regrouping). -/
theorem middleΘ_head₄ (R R' S S' : B) : cyclicShiftMiddleHeadΘ₃ R R' S S' = cyclicShiftMiddleHeadΘ₄ R R' S S' := by
  unfold cyclicShiftMiddleHeadΘ₃ cyclicShiftMiddleHeadΘ₄ cyclicShiftThetaFPartK cyclicShiftThetaFPart
  rw [thetaLRest₂_eq₃]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `X_Θ⁶`: `X_Θ⁵` with FBΘ's LHS as one cell. -/
def cyclicShiftMiddleΘ₆ (R R' S S' : B) : cyclicShiftOpenWord₀Θ R R' S S' ≅ cyclicShiftOpenWord₅Θ R R' S S' :=
  cyclicShiftMiddleHeadΘ₄ R R' S S' ≪≫ cyclicShiftMiddleTailΘ₂ R R' S S'

/-- `X_Θ⁵ = X_Θ⁶`. -/
theorem middleΘ_eq₆ (R R' S S' : B) : cyclicShiftMiddleΘ₅ R R' S S' = cyclicShiftMiddleΘ₆ R R' S S' := by
  unfold cyclicShiftMiddleΘ₅ cyclicShiftMiddleΘ₆
  rw [middleΘ_head₄]

end BraidedMonoidalBicategory
end Cattrace
