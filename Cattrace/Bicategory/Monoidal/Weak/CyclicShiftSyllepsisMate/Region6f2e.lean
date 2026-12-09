import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f2d
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6eB5

/-!
# Region 6f₂e: the M-half, Stage 1, move S1.5 — the tail of `P` against `O₅`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-11-18; DESIGN57.md §7.5.D'). `Λ_L`'s core₃ ends with brick B5 inverted
(`P`'s G′-framing: `cyclicShiftFramedLast R R' S S'`, `blockStrandFramedToHex R S' S R'`, two unit cells — `lambdaLCore₃_eq_pre` splits it off), and `O₅`
opens `P` by `cyclicShiftFramedLast ≪≫ a ◁ blockStrandOpenAssoc R S' S R' ▷ a` with `blockStrandOpenAssoc = blockStrandFramedToHalf ≪≫ blockStrandHalfToWord`
(`blockStrandOpenAssoc_eq`, by definition) and `blockStrandFramedToHalf = blockStrandFramedToHex ≪≫ blockStrandHexToHalf` (SU2, Region6eB5). The two cells
are adjacent (both act on the `P`-factor, whiskered by `g'`): `FramedLast⁻¹ ; FramedLast` and `ToHex⁻¹ ; ToHex` cancel; what remains of the `P`-side is B5's
two units inverted, `blockStrandHexToHalf`, and the second stage `blockStrandHalfToWord` — then `O₅`'s g'-opening, untouched.

* `blockStrandHalfToWord X Y Z W`, `blockStrandOpenAssoc_eq` (generic);
* `cyclicShiftLambdaLTail₂Pre`, `lambdaLTail₂_eq_pre`, `cyclicShiftLambdaLCore₃Pre`, `lambdaLCore₃_eq_pre` (coherence);
* `cyclicShiftMiddleM₄ : Word₀ ≅ Word₅` — `X_M` after S1.5, fully explicit (no `O₅` factor left);
* `middleM_head₄ : cyclicShiftMiddleHead₃ ≪≫ O₅ = cyclicShiftMiddleM₄` — PROVED (two cancellations, coherence);
* `middleM_eq₄ : cyclicShiftMiddleM₃ = cyclicShiftMiddleM₄`.

Mirror (BB) / Θ-half (CR): the same with B5 at the Θ letters against `O₀Θ`'s `blockStrandOpenAssoc S R' R S'` (CR's S1.3). Next (S1.4): the g'-tail (B2's
closing of `g'` past `Λ_L`-core₃Pre and the P-cells, then the cancellations with `O₅`'s g'-opening).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The second stage of node G′'s `blockStrandOpenAssoc`: from `blockStrandHalf` to `blockStrandWord` (`S_{X,Y,W} ⊗ Z`). -/
def blockStrandHalfToWord (X Y Z W : B) : blockStrandHalf X Y Z W ≅ blockStrandWord X Y Z W :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z)
      (tensorRightIso₃₃ (hexS X Y W) Z) ≪⊗≫
    Iso.refl _

/-- Node G′'s `blockStrandOpenAssoc` is `blockStrandFramedToHalf` followed by the second stage (by definition). -/
theorem blockStrandOpenAssoc_eq (X Y Z W : B) :
    blockStrandOpenAssoc X Y Z W = blockStrandFramedToHalf X Y Z W ≪≫ blockStrandHalfToWord X Y Z W := rfl

/-- `cyclicShiftLambdaLTail₂` without its last cell (B5 inverted): `η⁻¹_{S,Z,R'}`, the kill. -/
def cyclicShiftLambdaLTail₂Pre (R R' S S' : B) :
    (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) ≫ ((assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R') ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≅ assocInv (R ⊗ S') S R' ≫ assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R')) (whiskerRightIso (assocUnit S (R ⊗ S') R').symm ((braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ ((assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R') ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R') (whiskerRightIso (cyclicShiftKillLStrand R R' S S') ((assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R') ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))) ≪⊗≫
    Iso.refl (assocInv (R ⊗ S') S R' ≫ assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)

/-- The tail is its first two cells followed by B5's form inverted. -/
theorem lambdaLTail₂_eq_pre (R R' S S' : B) :
    cyclicShiftLambdaLTail₂ R R' S S' = cyclicShiftLambdaLTail₂Pre R R' S S' ≪⊗≫ (((cyclicShiftFramedLast R R' S S' ≪≫
          whiskerLeftIso (assoc R S' (S ⊗ R'))
            (whiskerRightIso (blockStrandFramedToHex R S' S R') (assoc (R' ⊗ R) S' S))) ≪⊗≫
        whiskerRightIso (assocUnit R S' (S ⊗ R')).symm
          (hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≪⊗≫
        whiskerRightIso (assocCounit (R ⊗ S') S R').symm
          (hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≪⊗≫
        Iso.refl (assocInv (R ⊗ S') S R' ≫ assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))).symm := by
  ext
  simp only [cyclicShiftLambdaLTail₂, cyclicShiftLambdaLTail₂Pre, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `Λ_L`'s core₃ without its last cell (B5 inverted). -/
def cyclicShiftLambdaLCore₃Pre (R R' S S' : B) :
    assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R' ≫ (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≅ assocInv (R ⊗ S') S R' ≫ assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R') (whiskerRightIso (cyclicShiftSlideZHex R R' S S') ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))
    ≪⊗≫ whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R')) (whiskerRightIso (assocUnit (R ⊗ S') R' S) ((braid (R ⊗ S') R' ⊗ₘ 𝟙 S) ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)))
    ≪⊗≫ whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R') (whiskerRightIso (assocCounit S (R ⊗ S') R').symm (braid S ((R ⊗ S') ⊗ R') ≫ assoc (R ⊗ S') R' S ≫ assocInv (R ⊗ S') R' S ≫ (braid (R ⊗ S') R' ⊗ₘ 𝟙 S) ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)))
    ≪⊗≫ whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R') (whiskerRightIso (hexR S (R ⊗ S') R') (assocInv (R ⊗ S') R' S ≫ (braid (R ⊗ S') R' ⊗ₘ 𝟙 S) ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))) ≪⊗≫
    cyclicShiftLambdaLTail₂Pre R R' S S'

/-- `Λ_L`'s core₃ is `cyclicShiftLambdaLCore₃Pre` followed by B5's form inverted. -/
theorem lambdaLCore₃_eq_pre (R R' S S' : B) :
    cyclicShiftLambdaLCore₃ R R' S S' = cyclicShiftLambdaLCore₃Pre R R' S S' ≪⊗≫ (((cyclicShiftFramedLast R R' S S' ≪≫
          whiskerLeftIso (assoc R S' (S ⊗ R'))
            (whiskerRightIso (blockStrandFramedToHex R S' S R') (assoc (R' ⊗ R) S' S))) ≪⊗≫
        whiskerRightIso (assocUnit R S' (S ⊗ R')).symm
          (hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≪⊗≫
        whiskerRightIso (assocCounit (R ⊗ S') S R').symm
          (hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≪⊗≫
        Iso.refl (assocInv (R ⊗ S') S R' ≫ assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))).symm := by
  rw [cyclicShiftLambdaLCore₃, lambdaLTail₂_eq_pre]
  ext
  simp only [cyclicShiftLambdaLCore₃Pre, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `X_M` after S1.5: `P`'s tail reconciled with `O₅`'s P-opening (B5's two units inverted, then `HexToHalf`, then the second stage). -/
def cyclicShiftMiddleM₄ (R R' S S' : B) : cyclicShiftOpenWord₀ R R' S S' ≅ cyclicShiftOpenWord₅ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R')
      (whiskerLeftIso (assoc S R' (R ⊗ S')) (whiskerRightIso (blockStrandNestedRest S R' R S').symm (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R') (whiskerRightIso (blockBraidHalfRToWordR R S' S R').symm (blockBraidBack R S' S R'))) (assoc S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerRightIso (blockBraidFrontHalfRHead R R' S S') ((hexRTgt (R ⊗ S') S R' ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S')) ≫ ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') (whiskerRightIso (blockBraidHalfRBackTail R R' S S') (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') (cyclicShiftLambdaRCore₄Rest R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftLambdaLCore₃Pre R R' S S') (braid (R' ⊗ R) (S' ⊗ S)) ≪⊗≫
    whiskerRightIso (whiskerRightIso (assocCounit (R ⊗ S') S R') (hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) (braid (R' ⊗ R) (S' ⊗ S)) ≪⊗≫
    whiskerRightIso (whiskerRightIso (assocUnit R S' (S ⊗ R')) (hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) (braid (R' ⊗ R) (S' ⊗ S)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (blockStrandHexToHalf R S' S R') (assoc (R' ⊗ R) S' S))) (braid (R' ⊗ R) (S' ⊗ S)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (blockStrandHalfToWord R S' S R') (assoc (R' ⊗ R) S' S))) (braid (R' ⊗ R) (S' ⊗ S)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S)
      (blockBraidFramedIso R' R S' S ≪≫
        whiskerLeftIso (blockBraidFront R' R S' S) (whiskerRightIso (blockBraidOpenR R' R S' S) (blockBraidBack R' R S' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- S1.5: `cyclicShiftFramedLast R R' S S'⁻¹ ; cyclicShiftFramedLast` and `blockStrandFramedToHex⁻¹ ; blockStrandFramedToHex` cancel between `Λ_L`'s core₃ and `O₅`'s P-opening (`blockStrandOpenAssoc_eq`, SU2's `blockStrandFramedToHalf_eq_hex`); B5's two units (inverted), `blockStrandHexToHalf` and the second stage remain. -/
theorem middleM_head₄ (R R' S S' : B) :
    cyclicShiftMiddleHead₃ R R' S S' ≪≫ cyclicShiftOpen₅ R R' S S' = cyclicShiftMiddleM₄ R R' S S' := by
  have hFL : (cyclicShiftFramedLast R R' S S').inv ▷ braid (R' ⊗ R) (S' ⊗ S) ≫ (cyclicShiftFramedLast R R' S S').hom ▷ braid (R' ⊗ R) (S' ⊗ S) = 𝟙 _ := inv_hom_whiskerRight _ _
  have hTH : (assoc R S' (S ⊗ R') ◁ ((blockStrandFramedToHex R S' S R').inv ▷ assoc (R' ⊗ R) S' S)) ▷ braid (R' ⊗ R) (S' ⊗ S) ≫ (assoc R S' (S ⊗ R') ◁ ((blockStrandFramedToHex R S' S R').hom ▷ assoc (R' ⊗ R) S' S)) ▷ braid (R' ⊗ R) (S' ⊗ S) = 𝟙 _ := by
    rw [← comp_whiskerRight, ← whiskerLeft_comp, inv_hom_whiskerRight, Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight]
  unfold cyclicShiftMiddleHead₃ cyclicShiftMiddleM₄ cyclicShiftOpen₅
  rw [lambdaLCore₃_eq_pre, blockStrandOpenAssoc_eq, blockStrandFramedToHalf_eq_hex]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  calc _ = 𝟙 (cyclicShiftOpenWord₀ R R' S S') ⊗≫ (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ◁ (assoc S R' (R ⊗ S') ◁ ((blockStrandNestedRest S R' R S').inv ▷ assoc (S' ⊗ S) R' R)) ⊗≫ (blockBraidFront R S' S R' ◁ (blockBraidHalfRToWordR R S' S R').inv ▷ blockBraidBack R S' S R') ▷ (assoc S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R) ⊗≫ (blockBraidFrontHalfRHead R R' S S').hom ▷ ((hexRTgt (R ⊗ S') S R' ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S')) ≫ ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R) ⊗≫ (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ ((blockBraidHalfRBackTail R R' S S').hom ▷ (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R)) ⊗≫ (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ (cyclicShiftLambdaRCore₄Rest R R' S S').hom ⊗≫ (cyclicShiftLambdaLCore₃Pre R R' S S').hom ▷ braid (R' ⊗ R) (S' ⊗ S) ⊗≫ ((assocCounit (R ⊗ S') S R').hom ▷ (hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ▷ braid (R' ⊗ R) (S' ⊗ S) ⊗≫ ((assocUnit R S' (S ⊗ R')).hom ▷ (hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ▷ braid (R' ⊗ R) (S' ⊗ S) ⊗≫
        ((assoc R S' (S ⊗ R') ◁ ((blockStrandFramedToHex R S' S R').inv ▷ assoc (R' ⊗ R) S' S)) ▷ braid (R' ⊗ R) (S' ⊗ S) ≫ ((cyclicShiftFramedLast R R' S S').inv ▷ braid (R' ⊗ R) (S' ⊗ S) ≫ (cyclicShiftFramedLast R R' S S').hom ▷ braid (R' ⊗ R) (S' ⊗ S)) ≫ (assoc R S' (S ⊗ R') ◁ ((blockStrandFramedToHex R S' S R').hom ▷ assoc (R' ⊗ R) S' S)) ▷ braid (R' ⊗ R) (S' ⊗ S)) ⊗≫
        (assoc R S' (S ⊗ R') ◁ ((blockStrandHexToHalf R S' S R').hom ▷ assoc (R' ⊗ R) S' S)) ▷ braid (R' ⊗ R) (S' ⊗ S) ⊗≫ (assoc R S' (S ⊗ R') ◁ ((blockStrandHalfToWord R S' S R').hom ▷ assoc (R' ⊗ R) S' S)) ▷ braid (R' ⊗ R) (S' ⊗ S) ⊗≫ (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S) ◁ ((blockBraidFramedIso R' R S' S).hom ≫ blockBraidFront R' R S' S ◁ (blockBraidOpenR R' R S' S).hom ▷ blockBraidBack R' R S' S) ⊗≫ 𝟙 (cyclicShiftOpenWord₅ R R' S S') := by bicategory
    _ = 𝟙 (cyclicShiftOpenWord₀ R R' S S') ⊗≫ (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ◁ (assoc S R' (R ⊗ S') ◁ ((blockStrandNestedRest S R' R S').inv ▷ assoc (S' ⊗ S) R' R)) ⊗≫ (blockBraidFront R S' S R' ◁ (blockBraidHalfRToWordR R S' S R').inv ▷ blockBraidBack R S' S R') ▷ (assoc S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R) ⊗≫ (blockBraidFrontHalfRHead R R' S S').hom ▷ ((hexRTgt (R ⊗ S') S R' ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S')) ≫ ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R) ⊗≫ (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ ((blockBraidHalfRBackTail R R' S S').hom ▷ (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R)) ⊗≫ (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ (cyclicShiftLambdaRCore₄Rest R R' S S').hom ⊗≫ (cyclicShiftLambdaLCore₃Pre R R' S S').hom ▷ braid (R' ⊗ R) (S' ⊗ S) ⊗≫ ((assocCounit (R ⊗ S') S R').hom ▷ (hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ▷ braid (R' ⊗ R) (S' ⊗ S) ⊗≫ ((assocUnit R S' (S ⊗ R')).hom ▷ (hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ▷ braid (R' ⊗ R) (S' ⊗ S) ⊗≫
        𝟙 ((assoc R S' (S ⊗ R') ≫ (assocInv R S' (S ⊗ R') ≫ hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ assoc (R' ⊗ R) S' S) ≫ braid (R' ⊗ R) (S' ⊗ S)) ⊗≫
        (assoc R S' (S ⊗ R') ◁ ((blockStrandHexToHalf R S' S R').hom ▷ assoc (R' ⊗ R) S' S)) ▷ braid (R' ⊗ R) (S' ⊗ S) ⊗≫ (assoc R S' (S ⊗ R') ◁ ((blockStrandHalfToWord R S' S R').hom ▷ assoc (R' ⊗ R) S' S)) ▷ braid (R' ⊗ R) (S' ⊗ S) ⊗≫ (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S) ◁ ((blockBraidFramedIso R' R S' S).hom ≫ blockBraidFront R' R S' S ◁ (blockBraidOpenR R' R S' S).hom ▷ blockBraidBack R' R S' S) ⊗≫ 𝟙 (cyclicShiftOpenWord₅ R R' S S') := by rw [hFL, Category.id_comp, hTH]
    _ = _ := by bicategory

/-- `X_M³ = X_M⁴`. -/
theorem middleM_eq₄ (R R' S S' : B) : cyclicShiftMiddleM₃ R R' S S' = cyclicShiftMiddleM₄ R R' S S' := by
  unfold cyclicShiftMiddleM₃
  exact middleM_head₄ R R' S S'

end BraidedMonoidalBicategory
end Cattrace
