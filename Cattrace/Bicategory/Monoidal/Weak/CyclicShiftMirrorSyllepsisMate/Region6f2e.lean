import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f2d
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6eB5

/-!
# Region 6f₂e of the MIRROR mate identity: the Mᵐ-half, Stage 1, move S1.5ᵐ — the tail of `Pᵐ` against `O₅ᵐ`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f2e` (md5 39351378; generator `gen_region6f2e_mirror.py`). `Λᵐ_L`'s core₃ ends with brick B5ᵐ inverted
(`Pᵐ`'s G-framing: `cyclicShiftMirrorFramedLast R R' S S'`, `strandBlockFramedToHex R' S S' R`, two unit cells — `lambdaLMirrorCore₃_eq_pre` splits it off), and `O₅ᵐ`
opens `Pᵐ` by `cyclicShiftMirrorFramedLast ≪≫ a• ◁ strandBlockOpenAssoc R' S S' R ▷ a•` with `strandBlockOpenAssoc = strandBlockFramedToHalf ≪≫ strandBlockHalfToWord`
(`strandBlockOpenAssoc_eq`, by definition) and `strandBlockFramedToHalf = strandBlockFramedToHex ≪≫ strandBlockHexToHalf` (SU2, the mirror Region6eB5). The two cells
are adjacent (both act on the `Pᵐ`-factor, whiskered by `g'ᵐ`): `FramedLastᵐ⁻¹ ; FramedLastᵐ` and `ToHex⁻¹ ; ToHex` cancel; what remains of the `Pᵐ`-side is B5ᵐ's
two units inverted, `strandBlockHexToHalf`, and the second stage `strandBlockHalfToWord` — then `O₅ᵐ`'s g'ᵐ-opening, untouched.

* `strandBlockHalfToWord X Y Z W`, `strandBlockOpenAssoc_eq` (generic, the G twins of CS's bricks);
* `cyclicShiftMirrorLambdaLTail₂Pre`, `lambdaLMirrorTail₂_eq_pre`, `cyclicShiftMirrorLambdaLCore₃Pre`, `lambdaLMirrorCore₃_eq_pre` (coherence);
* `cyclicShiftMirrorMiddleM₄ : Word₀ᵐ ≅ Word₅ᵐ` — `Xᵐ_M` after S1.5, fully explicit (no `O₅ᵐ` factor left);
* `middleMMirror_head₄ : cyclicShiftMirrorMiddleHead₃ ≪≫ O₅ᵐ = cyclicShiftMirrorMiddleM₄` — PROVED (two cancellations, coherence);
* `middleMMirror_eq₄ : cyclicShiftMirrorMiddleM₃ = cyclicShiftMirrorMiddleM₄`.

Dictionary of this module: the Region-6a–6c and F/G atoms at `(R, R', S, S')` (node F at the mirror letters with L ↔ R exchanged; G′ `blockStrand*` at `(S, R', R, S')` /
`(R, S', S, R')` ↦ G `strandBlock*` at `(S', R, R', S)` / `(R', S, S', R)`; B5 ↦ B5ᵐ with `η⁻¹_{R,S',Q} ↦ ε_{Qᵐ,S',R}`, `ε⁻¹_{Z,S,R'} ↦ η_{R',S,Zᵐ}`); the B1 Head/Tail pair ↦
the packaged `cyclicShiftMirrorHalfLToHex` (the mirror Region6f2c) wherever it is carried along. The tactic lines transcribe.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The second stage of node G's `strandBlockOpenAssoc`: from `strandBlockHalf` to `strandBlockWord` (`Y ⊗ R_{X,Z,W}`); the G twin of CS's `blockStrandHalfToWord`. -/
def strandBlockHalfToWord (X Y Z W : B) : strandBlockHalf X Y Z W ≅ strandBlockWord X Y Z W :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W) ≫ assoc Y (X ⊗ Z) W)
      (tensorLeftIso₃₃ Y (hexR X Z W)) ≪⊗≫
    Iso.refl _

/-- Node G's `strandBlockOpenAssoc` is `strandBlockFramedToHalf` followed by the second stage (by definition). -/
theorem strandBlockOpenAssoc_eq (X Y Z W : B) :
    strandBlockOpenAssoc X Y Z W = strandBlockFramedToHalf X Y Z W ≪≫ strandBlockHalfToWord X Y Z W := rfl

/-- `cyclicShiftMirrorLambdaLTail₂` without its last cell (B5ᵐ inverted): `ε_{R',Zᵐ,S}`, the kill. -/
def cyclicShiftMirrorLambdaLTail₂Pre (R R' S S' : B) :
    (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ assocInv R' (S' ⊗ R) S ≫ assoc R' (S' ⊗ R) S ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ R) S)) ≫ ((assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≅ assoc R' S (S' ⊗ R) ≫ assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R))) (whiskerRightIso (assocCounit R' (S' ⊗ R) S) ((𝟙 R' ⊗ₘ braid (S' ⊗ R) S) ≫ ((assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))))) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerRightIso (cyclicShiftMirrorKillLStrand R R' S S') ((assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))) ≪⊗≫
    Iso.refl (assoc R' S (S' ⊗ R) ≫ assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))

/-- The tail is its first two cells followed by B5ᵐ's form inverted. -/
theorem lambdaLMirrorTail₂_eq_pre (R R' S S' : B) :
    cyclicShiftMirrorLambdaLTail₂ R R' S S' = cyclicShiftMirrorLambdaLTail₂Pre R R' S S' ≪⊗≫ (((cyclicShiftMirrorFramedLast R R' S S' ≪≫
          whiskerLeftIso (assocInv (R' ⊗ S) S' R)
            (whiskerRightIso (strandBlockFramedToHex R' S S' R) (assocInv S S' (R ⊗ R')))) ≪⊗≫
        whiskerRightIso (assocCounit (R' ⊗ S) S' R)
          (hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
        whiskerRightIso (assocUnit R' S (S' ⊗ R))
          (hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
        Iso.refl (assoc R' S (S' ⊗ R) ≫ assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))).symm := by
  ext
  simp only [cyclicShiftMirrorLambdaLTail₂, cyclicShiftMirrorLambdaLTail₂Pre, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `Λᵐ_L`'s core₃ without its last cell (B5ᵐ inverted). -/
def cyclicShiftMirrorLambdaLCore₃Pre (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R) ≫ (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≅ assoc R' S (S' ⊗ R) ≫ assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ assocInv R' (S' ⊗ R) S) (whiskerRightIso (cyclicShiftMirrorSlideZHex R R' S S') ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))
    ≪⊗≫ whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ assocInv R' (S' ⊗ R) S ≫ braid (R' ⊗ (S' ⊗ R)) S) (whiskerRightIso (assocCounit S R' (S' ⊗ R)).symm ((𝟙 S ⊗ₘ braid R' (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))))
    ≪⊗≫ whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ assocInv R' (S' ⊗ R) S) (whiskerRightIso (assocUnit R' (S' ⊗ R) S) (braid (R' ⊗ (S' ⊗ R)) S ≫ assocInv S R' (S' ⊗ R) ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ braid R' (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))))
    ≪⊗≫ whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ assocInv R' (S' ⊗ R) S ≫ assoc R' (S' ⊗ R) S) (whiskerRightIso (hexS R' (S' ⊗ R) S) (assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ braid R' (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))) ≪⊗≫
    cyclicShiftMirrorLambdaLTail₂Pre R R' S S'

/-- `Λᵐ_L`'s core₃ is `cyclicShiftMirrorLambdaLCore₃Pre` followed by B5ᵐ's form inverted. -/
theorem lambdaLMirrorCore₃_eq_pre (R R' S S' : B) :
    cyclicShiftMirrorLambdaLCore₃ R R' S S' = cyclicShiftMirrorLambdaLCore₃Pre R R' S S' ≪⊗≫ (((cyclicShiftMirrorFramedLast R R' S S' ≪≫
          whiskerLeftIso (assocInv (R' ⊗ S) S' R)
            (whiskerRightIso (strandBlockFramedToHex R' S S' R) (assocInv S S' (R ⊗ R')))) ≪⊗≫
        whiskerRightIso (assocCounit (R' ⊗ S) S' R)
          (hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
        whiskerRightIso (assocUnit R' S (S' ⊗ R))
          (hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
        Iso.refl (assoc R' S (S' ⊗ R) ≫ assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))).symm := by
  rw [cyclicShiftMirrorLambdaLCore₃, lambdaLMirrorTail₂_eq_pre]
  ext
  simp only [cyclicShiftMirrorLambdaLCore₃Pre, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `Xᵐ_M` after S1.5: `Pᵐ`'s tail reconciled with `O₅ᵐ`'s P-opening (B5ᵐ's two units inverted, then `strandBlockHexToHalf`, then the second stage). -/
def cyclicShiftMirrorMiddleM₄ (R R' S S' : B) : cyclicShiftMirrorOpenWord₀ R R' S S' ≅ cyclicShiftMirrorOpenWord₅ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R)
      (whiskerLeftIso (assocInv (S' ⊗ R) R' S) (whiskerRightIso (strandBlockNestedRest S' R R' S).symm (assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R) (whiskerRightIso (blockBraidHalfLToWordL R' S S' R).symm (blockBraidBack R' S S' R))) (assocInv (S' ⊗ R) R' S ≫ ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorHalfLToHex R R' S S') (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) (cyclicShiftMirrorLambdaRCore₄Rest R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorLambdaLCore₃Pre R R' S S') (braid (S ⊗ S') (R ⊗ R')) ≪⊗≫
    whiskerRightIso (whiskerRightIso (assocUnit R' S (S' ⊗ R)).symm (hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) (braid (S ⊗ S') (R ⊗ R')) ≪⊗≫
    whiskerRightIso (whiskerRightIso (assocCounit (R' ⊗ S) S' R).symm (hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) (braid (S ⊗ S') (R ⊗ R')) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (strandBlockHexToHalf R' S S' R) (assocInv S S' (R ⊗ R')))) (braid (S ⊗ S') (R ⊗ R')) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (strandBlockHalfToWord R' S S' R) (assocInv S S' (R ⊗ R')))) (braid (S ⊗ S') (R ⊗ R')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R'))
      (blockBraidFramedIso S S' R R' ≪≫
        whiskerLeftIso (blockBraidFront S S' R R') (whiskerRightIso (blockBraidOpenL S S' R R') (blockBraidBack S S' R R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- S1.5ᵐ: `cyclicShiftMirrorFramedLast⁻¹ ; cyclicShiftMirrorFramedLast` and `strandBlockFramedToHex⁻¹ ; strandBlockFramedToHex` cancel between `Λᵐ_L`'s core₃ and `O₅ᵐ`'s P-opening (`strandBlockOpenAssoc_eq`, SU2's `strandBlockFramedToHalf_eq_hex`); B5ᵐ's two units (inverted), `strandBlockHexToHalf` and the second stage remain. -/
theorem middleMMirror_head₄ (R R' S S' : B) :
    cyclicShiftMirrorMiddleHead₃ R R' S S' ≪≫ cyclicShiftMirrorOpen₅ R R' S S' = cyclicShiftMirrorMiddleM₄ R R' S S' := by
  have hFL : (cyclicShiftMirrorFramedLast R R' S S').inv ▷ braid (S ⊗ S') (R ⊗ R') ≫ (cyclicShiftMirrorFramedLast R R' S S').hom ▷ braid (S ⊗ S') (R ⊗ R') = 𝟙 _ := inv_hom_whiskerRight _ _
  have hTH : (assocInv (R' ⊗ S) S' R ◁ ((strandBlockFramedToHex R' S S' R).inv ▷ assocInv S S' (R ⊗ R'))) ▷ braid (S ⊗ S') (R ⊗ R') ≫ (assocInv (R' ⊗ S) S' R ◁ ((strandBlockFramedToHex R' S S' R).hom ▷ assocInv S S' (R ⊗ R'))) ▷ braid (S ⊗ S') (R ⊗ R') = 𝟙 _ := by
    rw [← comp_whiskerRight, ← whiskerLeft_comp, inv_hom_whiskerRight, Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight]
  unfold cyclicShiftMirrorMiddleHead₃ cyclicShiftMirrorMiddleM₄ cyclicShiftMirrorOpen₅
  rw [lambdaLMirrorCore₃_eq_pre, strandBlockOpenAssoc_eq, strandBlockFramedToHalf_eq_hex]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  calc _ = 𝟙 (cyclicShiftMirrorOpenWord₀ R R' S S') ⊗≫ (blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ◁ (assocInv (S' ⊗ R) R' S ◁ ((strandBlockNestedRest S' R R' S).inv ▷ assocInv R R' (S ⊗ S'))) ⊗≫ (blockBraidFront R' S S' R ◁ (blockBraidHalfLToWordL R' S S' R).inv ▷ blockBraidBack R' S S' R) ▷ (assocInv (S' ⊗ R) R' S ≫ ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫ assocInv R R' (S ⊗ S')) ⊗≫ (cyclicShiftMirrorHalfLToHex R R' S S').hom ▷ (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫ assocInv R R' (S ⊗ S')) ⊗≫ (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) ◁ (cyclicShiftMirrorLambdaRCore₄Rest R R' S S').hom ⊗≫ (cyclicShiftMirrorLambdaLCore₃Pre R R' S S').hom ▷ braid (S ⊗ S') (R ⊗ R') ⊗≫ ((assocUnit R' S (S' ⊗ R)).inv ▷ (hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ▷ braid (S ⊗ S') (R ⊗ R') ⊗≫ ((assocCounit (R' ⊗ S) S' R).inv ▷ (hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ▷ braid (S ⊗ S') (R ⊗ R') ⊗≫
        ((assocInv (R' ⊗ S) S' R ◁ ((strandBlockFramedToHex R' S S' R).inv ▷ assocInv S S' (R ⊗ R'))) ▷ braid (S ⊗ S') (R ⊗ R') ≫ ((cyclicShiftMirrorFramedLast R R' S S').inv ▷ braid (S ⊗ S') (R ⊗ R') ≫ (cyclicShiftMirrorFramedLast R R' S S').hom ▷ braid (S ⊗ S') (R ⊗ R')) ≫ (assocInv (R' ⊗ S) S' R ◁ ((strandBlockFramedToHex R' S S' R).hom ▷ assocInv S S' (R ⊗ R'))) ▷ braid (S ⊗ S') (R ⊗ R')) ⊗≫
        (assocInv (R' ⊗ S) S' R ◁ ((strandBlockHexToHalf R' S S' R).hom ▷ assocInv S S' (R ⊗ R'))) ▷ braid (S ⊗ S') (R ⊗ R') ⊗≫ (assocInv (R' ⊗ S) S' R ◁ ((strandBlockHalfToWord R' S S' R).hom ▷ assocInv S S' (R ⊗ R'))) ▷ braid (S ⊗ S') (R ⊗ R') ⊗≫ (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R')) ◁ ((blockBraidFramedIso S S' R R').hom ≫ blockBraidFront S S' R R' ◁ (blockBraidOpenL S S' R R').hom ▷ blockBraidBack S S' R R') ⊗≫ 𝟙 (cyclicShiftMirrorOpenWord₅ R R' S S') := by bicategory
    _ = 𝟙 (cyclicShiftMirrorOpenWord₀ R R' S S') ⊗≫ (blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ◁ (assocInv (S' ⊗ R) R' S ◁ ((strandBlockNestedRest S' R R' S).inv ▷ assocInv R R' (S ⊗ S'))) ⊗≫ (blockBraidFront R' S S' R ◁ (blockBraidHalfLToWordL R' S S' R).inv ▷ blockBraidBack R' S S' R) ▷ (assocInv (S' ⊗ R) R' S ≫ ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫ assocInv R R' (S ⊗ S')) ⊗≫ (cyclicShiftMirrorHalfLToHex R R' S S').hom ▷ (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫ assocInv R R' (S ⊗ S')) ⊗≫ (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) ◁ (cyclicShiftMirrorLambdaRCore₄Rest R R' S S').hom ⊗≫ (cyclicShiftMirrorLambdaLCore₃Pre R R' S S').hom ▷ braid (S ⊗ S') (R ⊗ R') ⊗≫ ((assocUnit R' S (S' ⊗ R)).inv ▷ (hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ▷ braid (S ⊗ S') (R ⊗ R') ⊗≫ ((assocCounit (R' ⊗ S) S' R).inv ▷ (hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ▷ braid (S ⊗ S') (R ⊗ R') ⊗≫
        𝟙 ((assocInv (R' ⊗ S) S' R ≫ (assoc (R' ⊗ S) S' R ≫ hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R')) ≫ assocInv S S' (R ⊗ R')) ≫ braid (S ⊗ S') (R ⊗ R')) ⊗≫
        (assocInv (R' ⊗ S) S' R ◁ ((strandBlockHexToHalf R' S S' R).hom ▷ assocInv S S' (R ⊗ R'))) ▷ braid (S ⊗ S') (R ⊗ R') ⊗≫ (assocInv (R' ⊗ S) S' R ◁ ((strandBlockHalfToWord R' S S' R).hom ▷ assocInv S S' (R ⊗ R'))) ▷ braid (S ⊗ S') (R ⊗ R') ⊗≫ (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R')) ◁ ((blockBraidFramedIso S S' R R').hom ≫ blockBraidFront S S' R R' ◁ (blockBraidOpenL S S' R R').hom ▷ blockBraidBack S S' R R') ⊗≫ 𝟙 (cyclicShiftMirrorOpenWord₅ R R' S S') := by rw [hFL, Category.id_comp, hTH]
    _ = _ := by bicategory

/-- `Xᵐ_M³ = Xᵐ_M⁴`. -/
theorem middleMMirror_eq₄ (R R' S S' : B) : cyclicShiftMirrorMiddleM₃ R R' S S' = cyclicShiftMirrorMiddleM₄ R R' S S' := by
  unfold cyclicShiftMirrorMiddleM₃
  exact middleMMirror_head₄ R R' S S'

end BraidedMonoidalBicategory
end Cattrace
