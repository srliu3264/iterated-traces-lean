import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT7

/-!
# Region 6f of the MIRROR mate identity, Θᵐ-half, Stage 2, move S2.1Θᵐ (end) — the f'ᵐ-cells grouped; FBΘᵐ's LHS `cyclicShiftMirrorThetaFPartK`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT8` (md5 080e67a8; generator `gen_region6fT8_mirror.py`; the Θᵐ twin of BB's Region6f3aᵐ and of
the end of Region6f3bᵐ). In `cyclicShiftMirrorMiddleHeadΘ₃` the f'ᵐ-cells yΘ2ᵐ (`Front ◁ (blockBraidHalfRToWordR R' S S' R)⁻¹ ▷ Back`) and yΘ3ᵐ (B3ᵐ's two frame
cells, the mates) act on `Front ⊙ WordR ⊙ Back ⊙ a_{S',R,Qᵐ}` and produce `a•_{Qᵐ,S',R} ⊙ hexRTgt Qᵐ S' R`; grouped as `cyclicShiftMirrorThetaFPart` and followed
by `K_Lᵐ`'s opening block (Region6fT7ᵐ) they are FBΘᵐ's LHS `cyclicShiftMirrorThetaFPartK`, one cell of `Xᵐ_Θ⁶`.

* `cyclicShiftMirrorThetaFPart`, `cyclicShiftMirrorThetaFPartK : Front ⊙ WordR ⊙ Back ⊙ a_{S',R,Qᵐ} ≅ a•_{Qᵐ,S',R} ⊙ [b_{Qᵐ,S'} ⊗ R opened] ⊙ a_{S',Qᵐ,R} ⊙ (S' ⊗ b_{Qᵐ,R})`
  (FBΘᵐ's LHS — the statement the brick FBΘᵐ is about; see the node fragment for whether FBΘ's frame cells collapse in the mirror as FB's did);
* `cyclicShiftMirrorMiddleHeadΘ₄`, `middleThetaMirror_head₄ : cyclicShiftMirrorMiddleHeadΘ₃ = cyclicShiftMirrorMiddleHeadΘ₄` (`thetaLMirrorRest₂_eq₃`, coherence);
* `cyclicShiftMirrorMiddleΘ₆ := cyclicShiftMirrorMiddleHeadΘ₄ ≪≫ cyclicShiftMirrorMiddleTailΘ₂`, `middleThetaMirror_eq₆ : cyclicShiftMirrorMiddleΘ₅ = cyclicShiftMirrorMiddleΘ₆`.

Dictionary of this module: as Region6fT7ᵐ (the Θ atoms; B3ᵐ's frame cells `blockBraidFrontHalfRHead R' R S' S`, `blockBraidHalfRBackTail R' R S' S` with the Head's
whisker as one atom); CR's `cyclicShiftMiddleHeadΘ₃` maps onto BB's landed definition verbatim (`theta_check.py`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The f'ᵐ-cells of `Yᵐ_Θ` (yΘ2ᵐ, yΘ3ᵐ): `f'ᵐ` re-closed through the R-route's second stage inverted (`Front ◁ (blockBraidHalfRToWordR R' S S' R)⁻¹ ▷ Back`),
then B3ᵐ's two frame cells (CR's B1-pattern mates at `(R', R, S', S)`) — from `Front ⊙ WordR ⊙ Back ⊙ a_{S',R,Qᵐ}` to `a•_{Qᵐ,S',R} ⊙ hexRTgt Qᵐ S' R`. The mirror of
CR's `cyclicShiftThetaFPart`. -/
def cyclicShiftMirrorThetaFPart (R R' S S' : B) :
    (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assoc S' R (R' ⊗ S) ≅ assocInv (R' ⊗ S) S' R ≫ hexRTgt (R' ⊗ S) S' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R) (whiskerRightIso (blockBraidHalfRToWordR R' S S' R).symm (blockBraidBack R' S S' R)))
      (assoc S' R (R' ⊗ S)) ≪⊗≫
    whiskerRightIso (blockBraidFrontHalfRHead R' R S' S)
      (hexRTgt (R' ⊗ S) S' R ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S)) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ hexRTgt (R' ⊗ S) S' R) (blockBraidHalfRBackTail R' R S' S) ≪⊗≫
    Iso.refl _

/-- FBΘᵐ's LHS: the f'ᵐ-cells of `Yᵐ_Θ` (`cyclicShiftMirrorThetaFPart`), then `K_Lᵐ`'s opening block `cyclicShiftMirrorKillThetaLOpen` — from
`Front ⊙ WordR ⊙ Back ⊙ a_{S',R,Qᵐ}` to `a•_{Qᵐ,S',R} ⊙ ((a_{R',S,S'} ⊗ R) ⊙ (hexSTgt R' S S' ⊗ R)[three letters] ⊙ (a•_{S',R',S} ⊗ R)) ⊙ a_{S',Qᵐ,R} ⊙ (S' ⊗ b_{Qᵐ,R})`.
The brick FBΘᵐ (the mirror of SU2's FBΘ) is about it: yΘ2ᵐ's `(tensorRightIso₃₃ (hexS R' S S') R)⁻¹` and the kill's cell (4) cancel; the other closing stays (Stage 3). -/
def cyclicShiftMirrorThetaFPartK (R R' S S' : B) :
    (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assoc S' R (R' ⊗ S) ≅
      assocInv (R' ⊗ S) S' R ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) :=
  cyclicShiftMirrorThetaFPart R R' S S' ≪≫ cyclicShiftMirrorKillThetaLOpen R R' S S'

/-- `Xᵐ_Θ`'s head after Stage 2's first move: yΘ0ᵐ, yΘ1ᵐ, FBΘᵐ's LHS as one cell, then `Θᵐ_L'`'s rest after `K_Lᵐ`'s opening block. -/
def cyclicShiftMirrorMiddleHeadΘ₄ (R R' S S' : B) :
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
    whiskerRightIso (cyclicShiftMirrorThetaFPartK R R' S S') (assocInv S' R (R' ⊗ S) ≫ hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaLRest₃ R R' S S'

set_option maxHeartbeats 1000000 in
/-- `cyclicShiftMirrorMiddleHeadΘ₃ = cyclicShiftMirrorMiddleHeadΘ₄` (`thetaLMirrorRest₂_eq₃`; regrouping). -/
theorem middleThetaMirror_head₄ (R R' S S' : B) : cyclicShiftMirrorMiddleHeadΘ₃ R R' S S' = cyclicShiftMirrorMiddleHeadΘ₄ R R' S S' := by
  unfold cyclicShiftMirrorMiddleHeadΘ₃ cyclicShiftMirrorMiddleHeadΘ₄ cyclicShiftMirrorThetaFPartK cyclicShiftMirrorThetaFPart
  rw [thetaLMirrorRest₂_eq₃]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `Xᵐ_Θ⁶`: `Xᵐ_Θ⁵` with FBΘᵐ's LHS as one cell. -/
def cyclicShiftMirrorMiddleΘ₆ (R R' S S' : B) : cyclicShiftMirrorOpenWord₀Θ R R' S S' ≅ cyclicShiftMirrorOpenWord₅Θ R R' S S' :=
  cyclicShiftMirrorMiddleHeadΘ₄ R R' S S' ≪≫ cyclicShiftMirrorMiddleTailΘ₂ R R' S S'

/-- `Xᵐ_Θ⁵ = Xᵐ_Θ⁶`. -/
theorem middleThetaMirror_eq₆ (R R' S S' : B) : cyclicShiftMirrorMiddleΘ₅ R R' S S' = cyclicShiftMirrorMiddleΘ₆ R R' S S' := by
  unfold cyclicShiftMirrorMiddleΘ₅ cyclicShiftMirrorMiddleΘ₆
  rw [middleThetaMirror_head₄]

end BraidedMonoidalBicategory
end Cattrace
