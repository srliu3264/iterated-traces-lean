import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3f1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3f2

/-!
# Region 6f₃f₃: the M-half, Stage 2, P2.4c — `KitR²`'s closing block moved next to slide_W's tail

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-11-18; DESIGN57.md §7.5.D'''' GB). After Region6f3f₁/f₂ the `P'`-cells of `Y_M`
are: `A` (the un-kill with the closing of `S' ⊗ hexRTgt S R' R`), `KitR²`'s closing block (on the letters `(S' ⊗ a_{R',R,S}) ⊙ (S' ⊗ hexSTgt R' R S) ⊙ (S' ⊗ a_{S,R',R})`),
`B` and slide_W's letter slides (on the letters LEFT of them), slide_W's tail, the unfusion, B2's frame cells. One iso-level interchange
(`whiskerIso_exchange_left_right`) moves the closing block past `B` and the letter slides (`cyclicShiftPPartLeft`), so that GB's cells — the closing block,
slide_W's tail, the unfusion, B2's frame cells, `blockBraidHalfRToWordR R' R S' S` — are contiguous but for the f'- and P-cells, which Region6f3f₄ passes.

* `cyclicShiftRCoreSuffixBL`, `rCoreSuffixB_eq_left`; `cyclicShiftPPartLeft`; `pPart₂_regroup` (coherence);
* `cyclicShiftPPart₃`, `pPart₂_eq₃`; `cyclicShiftMiddleM₁₃ : Word₀ ≅ Word₅`, `middleM_eq₁₃` — PROVED.

Mirror (BB) / Θ-half (CR): the same regrouping.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `cyclicShiftRCoreSuffixB` without the right factor `(S' ⊗ b_{W,S}) ⊙ a•_{S',S,W}`, which its cells do not touch: `ε⁻¹_{S',W,S}`, `hexR⁻¹_{S,S',W}`,
`ε_{S,S',W}`, `η⁻¹_{S',W,S}` on `a•_{S,S',W} ⊙ (b_{S,S'} ⊗ W) ⊙ a_{S',S,W} ⊙ (S' ⊗ b_{S,W})`. -/
def cyclicShiftRCoreSuffixBL (R R' S S' : B) :
    (assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ braid S (R' ⊗ R)) ≅ braid S (S' ⊗ (R' ⊗ R)) ≫ assoc S' (R' ⊗ R) S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ braid S (R' ⊗ R))) (assocCounit S' (R' ⊗ R) S).symm ≪⊗≫
    whiskerLeftIso (assocInv S S' (R' ⊗ R)) (whiskerRightIso (hexR S S' (R' ⊗ R)).symm (assocInv S' (R' ⊗ R) S ≫ assoc S' (R' ⊗ R) S)) ≪⊗≫
    whiskerRightIso (assocCounit S S' (R' ⊗ R)) (braid S (S' ⊗ (R' ⊗ R)) ≫ assoc S' (R' ⊗ R) S ≫ assocInv S' (R' ⊗ R) S ≫ assoc S' (R' ⊗ R) S) ≪⊗≫
    whiskerLeftIso (braid S (S' ⊗ (R' ⊗ R))) (whiskerRightIso (assocUnit S' (R' ⊗ R) S).symm (assoc S' (R' ⊗ R) S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `cyclicShiftRCoreSuffixB` is its left part whiskered by `(S' ⊗ b_{W,S}) ⊙ a•_{S',S,W}` (coherence). -/
theorem rCoreSuffixB_eq_left (R R' S S' : B) :
    cyclicShiftRCoreSuffixB R R' S S' = Iso.refl _ ≪⊗≫ whiskerRightIso (cyclicShiftRCoreSuffixBL R R' S S') ((𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫ Iso.refl _ := by
  unfold cyclicShiftRCoreSuffixB cyclicShiftRCoreSuffixBL
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The `P'`-cells between `KitR²`'s closing block and slide_W's tail, on the letters left of the block: `B`'s four cells and slide_W's letter slides — from
`(S ⊗ hexSTgt R' R S') ⊙ (S ⊗ a_{S',R',R}) ⊙ a•_{S,S',W} ⊙ (b_{S,S'} ⊗ W) ⊙ a_{S',S,W} ⊙ (S' ⊗ b_{S,W})` to `b_{S,R'⊗Z} ⊙ (hexSTgt R' R S' ⊗ S) ⊙ (a_{S',R',R} ⊗ S) ⊙ a_{S',W,S}`. -/
def cyclicShiftPPartLeft (R R' S S' : B) :
    ((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R)) ≫ ((assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ braid S (R' ⊗ R))) ≅ (braid S (R' ⊗ (R ⊗ S')) ≫ ((((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ≫ assoc S' (R' ⊗ R) S :=
  whiskerLeftIso ((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R)) (cyclicShiftRCoreSuffixBL R R' S S') ≪⊗≫ whiskerRightIso (cyclicShiftSlideWHexMid R R' S S') (assoc S' (R' ⊗ R) S)

set_option maxHeartbeats 1000000 in
/-- `cyclicShiftPPart₂` regrouped: `A`, then the closing block and the left cells as a composable pair, then slide_W's tail, the unfusion, B2's frame cells
(`rCoreSuffix_split`, `rCoreSuffixB_eq_left`, `slideWHexRest_eq_tail`; coherence). -/
theorem pPart₂_regroup (R R' S S' : B) :
    cyclicShiftPPart₂ R R' S S' =
      Iso.refl _ ≪⊗≫ whiskerLeftIso ((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R)) (cyclicShiftRCoreSuffixA R R' S S') ≪⊗≫
        (whiskerLeftIso (((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R)) ≫ ((assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ braid S (R' ⊗ R)))) (whiskerRightIso (cyclicShiftKitR2CloseCore R R' S S') (assocInv S' S (R' ⊗ R))) ≪≫ whiskerRightIso (cyclicShiftPPartLeft R R' S S') ((𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
        whiskerRightIso (whiskerLeftIso (braid S (R' ⊗ (R ⊗ S'))) (cyclicShiftSlideWHexTail R R' S S')) (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫
        whiskerRightIso (whiskerLeftIso (braid S (R' ⊗ (R ⊗ S'))) (tensorRightComp (assocInv R' R S') (braid (R' ⊗ R) S') S).symm) (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫
        cyclicShiftGFrame₁ R R' S S' ≪⊗≫ cyclicShiftGFrame₂ R R' S S' ≪⊗≫ Iso.refl _ := by
  unfold cyclicShiftPPart₂ cyclicShiftSlideWStrand₂Rest cyclicShiftPPartLeft
  rw [rCoreSuffix_split, rCoreSuffixB_eq_left, slideWHexRest_eq_tail]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The `P'`-cells of `Y_M` with `KitR²`'s closing block moved next to slide_W's tail. -/
def cyclicShiftPPart₃ (R R' S S' : B) :
    (((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R)) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R ≅ (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ ((assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ hexRTgt (R' ⊗ R) S' S ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R)) (cyclicShiftRCoreSuffixA R R' S S') ≪⊗≫
    (whiskerRightIso (cyclicShiftPPartLeft R R' S S') (((𝟙 S' ⊗ₘ assoc R' R S) ≫ ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R))) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) ≫ assocInv S' S (R' ⊗ R)) ≪≫ whiskerLeftIso ((braid S (R' ⊗ (R ⊗ S')) ≫ ((((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ≫ assoc S' (R' ⊗ R) S) (whiskerRightIso (cyclicShiftKitR2CloseCore R R' S S') (assocInv S' S (R' ⊗ R)))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (braid S (R' ⊗ (R ⊗ S'))) (cyclicShiftSlideWHexTail R R' S S')) (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (braid S (R' ⊗ (R ⊗ S'))) (tensorRightComp (assocInv R' R S') (braid (R' ⊗ R) S') S).symm) (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫
    cyclicShiftGFrame₁ R R' S S' ≪⊗≫ cyclicShiftGFrame₂ R R' S S' ≪⊗≫ Iso.refl _

/-- P2.4c: `cyclicShiftPPart₂ = cyclicShiftPPart₃` (the regrouping, one iso-level interchange). -/
theorem pPart₂_eq₃ (R R' S S' : B) : cyclicShiftPPart₂ R R' S S' = cyclicShiftPPart₃ R R' S S' := by
  rw [pPart₂_regroup, whiskerIso_exchange_left_right]
  rfl

/-- `M₁₃`: `M₁₂` with `KitR²`'s closing block next to slide_W's tail. -/
def cyclicShiftMiddleM₁₃ (R R' S S' : B) : cyclicShiftOpenWord₀ R R' S S' ≅ cyclicShiftOpenWord₅ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R')
      (whiskerLeftIso (assoc S R' (R ⊗ S')) (whiskerRightIso (cyclicShiftPBLHS R R' S S') (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S')) (cyclicShiftPPart₃ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftFPartKZ R R' S S') ((braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ ((assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ hexRTgt (R' ⊗ R) S' S ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S)) ≪⊗≫
    whiskerRightIso (cyclicShiftMiddlePSide₅ R R' S S') (blockBraidFront R' R S' S ≫ blockBraidHalfR R' R S' S ≫ blockBraidBack R' R S' S) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S) (whiskerLeftIso (blockBraidFront R' R S' S) (whiskerRightIso (blockBraidHalfRToWordR R' R S' S) (blockBraidBack R' R S' S))) ≪⊗≫
    Iso.refl _

/-- P2.4c: `cyclicShiftMiddleM₁₂ = cyclicShiftMiddleM₁₃` (`pPart₂_eq₃`). -/
theorem middleM_eq₁₃ (R R' S S' : B) : cyclicShiftMiddleM₁₂ R R' S S' = cyclicShiftMiddleM₁₃ R R' S S' := by
  unfold cyclicShiftMiddleM₁₂ cyclicShiftMiddleM₁₃
  rw [pPart₂_eq₃]

end BraidedMonoidalBicategory
end Cattrace
