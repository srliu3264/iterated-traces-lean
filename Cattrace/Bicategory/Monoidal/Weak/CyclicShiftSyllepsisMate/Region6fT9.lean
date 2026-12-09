import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT8
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3d2

/-!
# Region 6f, Θ-half, Stage 2, move S2.2Θ and brick PBΘ (pair 1) — L4's tail brought back to yΘ0's `₃₃⁻¹`; M's PB' at σ, inverted

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; CS's DESIGN57.md §7.5.D''Θ, pair 1; the twin of CS's Region6f3c,
6f3d₁, 6f3d₂ and of Region6f3PBp, read backwards). Pair 1 is M's PB' at the letter swap σ : (R, R', S, S') ↦ (S, S', R, R') and inverted:
`cyclicShiftThetaSlideQHex R R' S S' = cyclicShiftSlideZHex S S' R R'` and `cyclicShiftThetaSlideQLetter S R' S' = cyclicShiftSlideZLetter S S' R'` hold by
`rfl`, so CS's `slideZHex_eq_prep`, `slideZHexRest_eq_tail`, `pBrickPSlide_eq_tail` and CR's `pBrickP_core` at `(S, S', R, R')` are the cells of the pair — no
new brick. In `cyclicShiftMiddleHeadΘ₄`, yΘ0 re-closes `P'` by `(blockStrandHexToHalf ≪≫ blockStrandHalfToWord S R' R S')⁻¹`: first `HalfToWord⁻¹`, i.e.
`(tensorRightIso₃₃ (hexS S R' S') R)⁻¹` producing `(a•_{S,R',S'} ⊗ R) ⊙ (b_{Q,S'} ⊗ R) ⊙ (a•_{S',S,R'} ⊗ R)`, then `HexToHalf⁻¹` (L6⁻¹ = `pentRev` forward
eating the left frame, L5⁻¹); L4 (slide_Q inverted) comes much later, in `Θ_L'`'s rest after L3, and its tail (read backwards) opens `b_{Q,S'} ⊗ R` again.
Everything between — `HexToHalf⁻¹`, B6's units, FBΘ's LHS, L3 — acts on the letters LEFT of `b_{Q,S'} ⊗ R` (`blockStrandHexToHalfLeft`, generic from
Region6f3d₂): one interchange (`whiskerIso_exchange_left_right`) puts the tail right after `₃₃⁻¹`, where the two frames still stand, and the pair is
`(cyclicShiftPBrickPSlide S S' R R')⁻¹` as one cell; `pBrickP_core S S' R R'` replaces it by `(cyclicShiftPBrickPFrame S S' R R')⁻¹`: the two right-whiskered
unit cancellations `whiskerRightEquivCounit ε_{S,R',S'} R`, `whiskerRightEquivCounit η⁻¹_{S',S,R'} R` inverted — no hexagon on `b_{Q,S'} ⊗ R` remains.

* `cyclicShiftThetaLCoreL3`, `thetaLCoreΦ_split` (L3 on its own letters, then slide_Q inverted; coherence);
* `cyclicShiftThetaPSideLeft` (the left cells as one iso: `HexToHalfLeft⁻¹`, yΘ1's units, `cyclicShiftThetaFPartK`, L3), `cyclicShiftThetaLRest₄` (slide_Q's
  letter slides and preparation inverted — `cyclicShiftSlideZMid S S' R R'`⁻¹, `cyclicShiftSlideZPrep S S' R R'`⁻¹ — then `K_L`'s rest), `middleΘ_head₄_regroup`;
* `cyclicShiftMiddleHeadΘ₅`, `middleΘ_head₅` (the interchange); `cyclicShiftMiddleHeadΘ₆` (the cut as one cell), `middleΘ_head₆` (`pBrickPSlide_eq_tail`);
* `cyclicShiftMiddleHeadΘ₇`, `middleΘ_head₇` (`pBrickP_core S S' R R'`); `cyclicShiftMiddleΘ₇ := cyclicShiftMiddleHeadΘ₇ ≪≫ cyclicShiftMiddleTailΘ₂`,
  `middleΘ_eq₇ : cyclicShiftMiddleΘ₆ = cyclicShiftMiddleΘ₇` — PROVED. `Y_Θ` after pairs 3's grouping and 1 is `cyclicShiftMiddleΘ₇`.

Next (pair 2, KSΘL): `cyclicShiftThetaLRest₄`'s `(cyclicShiftSlideZPrep S S' R R')⁻¹` (closing to `R ⊗ b_{Q,S'}`) against `K_L`'s rest's cell (5)
(`tensorLeftIso₃₃ R (hexS S R' S')`), with the units (1), (2) as frames. Mirror (BB): the same at the mirrored letters.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- L3 of `Θ_L'` on its own letters: `R⁻¹_{R,Q,S'}` on `(b_{R,Q} ⊗ S') ⊙ a_{Q,R,S'} ⊙ (Q ⊗ b_{R,S'})`, then the two cancellations with `a•_{R,Q,S'}`
and `a•_{Q,S',R}` — from `a•_{R,Q,S'} ⊙ hexRTgt R Q S' ⊙ a•_{Q,S',R}` to `b_{R,Q⊗S'}`. -/
def cyclicShiftThetaLCoreL3 (R R' S S' : B) :
    assocInv R (S ⊗ R') S' ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≅ braid R ((S ⊗ R') ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ R') S') (whiskerRightIso (hexR R (S ⊗ R') S').symm (assocInv (S ⊗ R') S' R)) ≪⊗≫
    whiskerRightIso (assocCounit R (S ⊗ R') S') (braid R ((S ⊗ R') ⊗ S') ≫ assoc (S ⊗ R') S' R ≫ assocInv (S ⊗ R') S' R) ≪⊗≫
    whiskerLeftIso (braid R ((S ⊗ R') ⊗ S')) (assocUnit (S ⊗ R') S' R).symm ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `Φ_Θ` is L3 on its own letters, then L4 (slide_Q at strand level, inverted) — coherence. -/
theorem thetaLCoreΦ_split (R R' S S' : B) :
    cyclicShiftThetaLCoreΦ R R' S S' =
      Iso.refl _ ≪⊗≫ whiskerRightIso (cyclicShiftThetaLCoreL3 R R' S S') ((braid (S ⊗ R') S' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
        whiskerRightIso (cyclicShiftThetaSlideQHex R R' S S').symm ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫ Iso.refl _ := by
  ext
  simp only [cyclicShiftThetaLCoreΦ, cyclicShiftThetaLCoreL3, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

/-- The cells of `X_Θ`'s head between yΘ0's `(tensorRightIso₃₃ (hexS S R' S') R)⁻¹` and L4's tail (read backwards), on the letters LEFT of `b_{Q,S'} ⊗ R`:
`blockStrandHexToHalfLeft S R' R S'` inverted (yΘ0's L6⁻¹, L5⁻¹), B6's two units (yΘ1), FBΘ's LHS (yΘ2, yΘ3, `K_L`'s opening block), L3 — from
`Front ⊙ WordL ⊙ Back ⊙ a_{S,R',Z} ⊙ (S ⊗ (R' ⊗ b_{R,S'})) ⊙ (S ⊗ a•_{R',S',R}) ⊙ a•_{S,R'⊗S',R} ⊙ (a•_{S,R',S'} ⊗ R)` to
`a_{R,S',Q} ⊙ [R ⊗ b_{S',Q} opened] ⊙ b_{R,Q⊗S'}`. The twin of `cyclicShiftPSideLeft`. -/
def cyclicShiftThetaPSideLeft (R R' S S' : B) :
    (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≅ assoc R S' (S ⊗ R') ≫ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) ≫ braid R ((S ⊗ R') ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S')) (blockStrandHexToHalfLeft S R' R S').symm ≪⊗≫
    whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') (whiskerRightIso (assocUnit S R' (R ⊗ S')).symm ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R)) ≪⊗≫
    whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') (whiskerRightIso (assocCounit (S ⊗ R') R S').symm ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaFPartK R R' S S') (assoc (S ⊗ R') R S' ≫ ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) ≫ (𝟙 R ⊗ₘ assocInv S R' S'))) (cyclicShiftThetaLCoreL3 R R' S S') ≪⊗≫
    Iso.refl _

/-- `Θ_L'`'s rest after L4's tail has left: the letter slides of slide_Q inverted (`cyclicShiftSlideZMid S S' R R'`⁻¹), slide_Q's preparation inverted
(`cyclicShiftSlideZPrep S S' R R'`⁻¹, closing to `R ⊗ b_{Q,S'}`), then `K_L`'s rest. -/
def cyclicShiftThetaLRest₄ (R R' S S' : B) :
    (assoc R S' (S ⊗ R') ≫ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) ≫ braid R ((S ⊗ R') ⊗ S') ≫ ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≫ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≅ cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) ≫ (𝟙 R ⊗ₘ assocInv S R' S'))) (whiskerRightIso (cyclicShiftSlideZMid S S' R R').symm ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) ≫ (𝟙 R ⊗ₘ assocInv S R' S')))
      (whiskerRightIso (whiskerRightIso (cyclicShiftSlideZPrep S S' R R').symm (braid R (S' ⊗ (S ⊗ R')))) ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftKillThetaLRest R R' S S') (braid R (S' ⊗ (S ⊗ R')) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `X_Θ`'s head regrouped: yΘ0's second stage inverted, the left cells, L4's tail inverted, the rest (`blockStrandHexToHalf_eq_left`, `thetaLCoreΦ_split`,
`slideZHex_eq_prep`/`slideZHexRest_eq_tail` at σ — `cyclicShiftThetaSlideQHex R R' S S' = cyclicShiftSlideZHex S S' R R'` by `rfl` — coherence). -/
theorem middleΘ_head₄_regroup (R R' S S' : B) :
    cyclicShiftMiddleHeadΘ₄ R R' S S' =
      Iso.refl _ ≪⊗≫
        whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') (whiskerLeftIso (assoc S R' (R ⊗ S')) (whiskerRightIso (blockStrandHalfToWord S R' R S').symm (assoc (S' ⊗ S) R' R))) ≪⊗≫
        (whiskerRightIso (cyclicShiftThetaPSideLeft R R' S S') ((braid (S ⊗ R') S' ⊗ₘ 𝟙 R) ≫ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪≫
          whiskerLeftIso (assoc R S' (S ⊗ R') ≫ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) ≫ braid R ((S ⊗ R') ⊗ S')) (whiskerRightIso (cyclicShiftSlideZTail S S' R R').symm ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R))) ≪⊗≫
        cyclicShiftThetaLRest₄ R R' S S' ≪⊗≫ Iso.refl _ := by
  unfold cyclicShiftMiddleHeadΘ₄ cyclicShiftThetaPSideLeft cyclicShiftThetaLRest₃ cyclicShiftThetaLRest₄
  rw [thetaLCoreΦ_split, blockStrandHexToHalf_eq_left, show cyclicShiftThetaSlideQHex R R' S S' = cyclicShiftSlideZHex S S' R R' from rfl,
    slideZHex_eq_prep, slideZHexRest_eq_tail]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `X_Θ`'s head with L4's tail (inverted) moved back next to yΘ0's `(tensorRightIso₃₃ (hexS S R' S') R)⁻¹`, before the left cells. -/
def cyclicShiftMiddleHeadΘ₅ (R R' S S' : B) :
    cyclicShiftOpenWord₀Θ R R' S S' ≅ cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') (whiskerLeftIso (assoc S R' (R ⊗ S')) (whiskerRightIso (blockStrandHalfToWord S R' R S').symm (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftSlideZTail S S' R R').symm ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaPSideLeft R R' S S') (((assoc S R' S' ⊗ₘ 𝟙 R) ≫ (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) ≫ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaLRest₄ R R' S S' ≪⊗≫ Iso.refl _

set_option maxHeartbeats 1000000 in
/-- S2.2Θ: L4's tail passes the left cells (one interchange, `whiskerIso_exchange_left_right`). -/
theorem middleΘ_head₅ (R R' S S' : B) : cyclicShiftMiddleHeadΘ₄ R R' S S' = cyclicShiftMiddleHeadΘ₅ R R' S S' := by
  rw [middleΘ_head₄_regroup, ← whiskerIso_exchange_left_right]
  unfold cyclicShiftMiddleHeadΘ₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `X_Θ`'s head with pair 1's cut as ONE cell: `(cyclicShiftPBrickPSlide S S' R R')⁻¹` — M's PB' slide side at σ : (R, R', S, S') ↦ (S, S', R, R'),
inverted — under `Front ⊙ WordL ⊙ Back ⊙ a_{S,R',Z} ⊙ [HalfToWord's prefix] ◁ − ▷ a_{V,R',R}`. -/
def cyclicShiftMiddleHeadΘ₆ (R R' S S' : B) :
    cyclicShiftOpenWord₀Θ R R' S S' ≅ cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R')
      (whiskerLeftIso (assoc S R' (R ⊗ S')) (whiskerRightIso (whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) (cyclicShiftPBrickPSlide S S' R R').symm) (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaPSideLeft R R' S S') (((assoc S R' S' ⊗ₘ 𝟙 R) ≫ (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) ≫ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaLRest₄ R R' S S' ≪⊗≫ Iso.refl _

set_option maxHeartbeats 1000000 in
/-- yΘ0's `₃₃⁻¹` followed by L4's tail inverted between the frames is `(cyclicShiftPBrickPSlide S S' R R')⁻¹` (`pBrickPSlide_eq_tail`; coherence). -/
theorem middleΘ_head₆ (R R' S S' : B) : cyclicShiftMiddleHeadΘ₅ R R' S S' = cyclicShiftMiddleHeadΘ₆ R R' S S' := by
  unfold cyclicShiftMiddleHeadΘ₅ cyclicShiftMiddleHeadΘ₆ blockStrandHalfToWord
  rw [pBrickPSlide_eq_tail]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `X_Θ`'s head after brick PBΘ: the frame side `(cyclicShiftPBrickPFrame S S' R R')⁻¹` in place of the slide side. -/
def cyclicShiftMiddleHeadΘ₇ (R R' S S' : B) :
    cyclicShiftOpenWord₀Θ R R' S S' ≅ cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R')
      (whiskerLeftIso (assoc S R' (R ⊗ S')) (whiskerRightIso (whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) (cyclicShiftPBrickPFrame S S' R R').symm) (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaPSideLeft R R' S S') (((assoc S R' S' ⊗ₘ 𝟙 R) ≫ (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) ≫ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaLRest₄ R R' S S' ≪⊗≫ Iso.refl _

/-- Brick PBΘ (pair 1) is `pBrickP_core S S' R R'`: `cyclicShiftMiddleHeadΘ₆ = cyclicShiftMiddleHeadΘ₇`. -/
theorem middleΘ_head₇ (R R' S S' : B) : cyclicShiftMiddleHeadΘ₆ R R' S S' = cyclicShiftMiddleHeadΘ₇ R R' S S' := by
  unfold cyclicShiftMiddleHeadΘ₆ cyclicShiftMiddleHeadΘ₇
  rw [pBrickP_core]

/-- `X_Θ⁷`: `X_Θ⁶` after pair 1 (PBΘ). -/
def cyclicShiftMiddleΘ₇ (R R' S S' : B) : cyclicShiftOpenWord₀Θ R R' S S' ≅ cyclicShiftOpenWord₅Θ R R' S S' :=
  cyclicShiftMiddleHeadΘ₇ R R' S S' ≪≫ cyclicShiftMiddleTailΘ₂ R R' S S'

/-- `X_Θ⁶ = X_Θ⁷`. -/
theorem middleΘ_eq₇ (R R' S S' : B) : cyclicShiftMiddleΘ₆ R R' S S' = cyclicShiftMiddleΘ₇ R R' S S' := by
  unfold cyclicShiftMiddleΘ₆ cyclicShiftMiddleΘ₇
  rw [middleΘ_head₅, middleΘ_head₆, middleΘ_head₇]

end BraidedMonoidalBicategory
end Cattrace
