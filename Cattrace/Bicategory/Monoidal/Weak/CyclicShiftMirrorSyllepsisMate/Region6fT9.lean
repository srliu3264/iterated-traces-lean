import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT8
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3d2

/-!
# Region 6f of the MIRROR mate identity, Θᵐ-half, Stage 2, move S2.2Θᵐ and brick PBΘᵐ (pair 1) — L4's tail brought back to yΘ0ᵐ's `₃₃⁻¹`; Mᵐ's PB'ᵐ at σ, inverted

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT9` (md5 447352cc; generator `gen_region6fT9_mirror.py`). Pair 1 is Mᵐ's PB'ᵐ at the letter swap
σ : (R, R', S, S') ↦ (S, S', R, R') and inverted — in the mirror as in the lower chain: `cyclicShiftMirrorThetaSlideQHex R R' S S' = cyclicShiftMirrorSlideZHex S S' R R'`
and `cyclicShiftMirrorThetaSlideQLetter S R' S' = cyclicShiftMirrorSlideZLetter S S' R'` hold by `rfl`, so BB's `slideZHexMirror_eq_prep`, `slideZHexRestMirror_eq_tail`,
`pBrickPSlideMirror_eq_tail` and `pBrickPMirror_core` at `(S, S', R, R')` are the cells of the pair — no new brick. In `cyclicShiftMirrorMiddleHeadΘ₄`, yΘ0ᵐ re-closes
`P'ᵐ` by `(strandBlockHexToHalf ≪≫ strandBlockHalfToWord S' R R' S)⁻¹`: first `HalfToWord⁻¹`, i.e. `(tensorLeftIso₃₃ R (hexR S' R' S))⁻¹` producing
`(R ⊗ a_{S',R',S}) ⊙ (R ⊗ b_{S',Qᵐ}) ⊙ (R ⊗ a_{R',S,S'})`, then `HexToHalf⁻¹`; L4 (slide_Qᵐ inverted) comes much later, in `Θᵐ_L'`'s rest after L3, and its tail (read
backwards) opens `R ⊗ b_{S',Qᵐ}` again. Everything between acts on the letters LEFT of it (`strandBlockHexToHalfLeft`, BB's G twin of CS's generic, Region6f3d₂ᵐ):
one interchange puts the tail right after `₃₃⁻¹`, where the two frames still stand, and the pair is `(cyclicShiftMirrorPBrickPSlide S S' R R')⁻¹` as one cell;
`pBrickPMirror_core S S' R R'` replaces it by `(cyclicShiftMirrorPBrickPFrame S S' R R')⁻¹`: the two LEFT-whiskered unit cancellations
`whiskerLeftEquivCounit R (assocUnit S' R' S).symm`, `whiskerLeftEquivCounit R (assocCounit R' S S')` inverted — no hexagon on `R ⊗ b_{S',Qᵐ}` remains.

* `cyclicShiftMirrorThetaLCoreL3`, `thetaLMirrorCoreΦ_split`; `cyclicShiftMirrorThetaPSideLeft`, `cyclicShiftMirrorThetaLRest₄`, `middleThetaMirror_head₄_regroup`;
* `cyclicShiftMirrorMiddleHeadΘ₅`, `middleThetaMirror_head₅` (the interchange); `cyclicShiftMirrorMiddleHeadΘ₆`, `middleThetaMirror_head₆` (`pBrickPSlideMirror_eq_tail`);
* `cyclicShiftMirrorMiddleHeadΘ₇`, `middleThetaMirror_head₇` (`pBrickPMirror_core S S' R R'`); `cyclicShiftMirrorMiddleΘ₇`, `middleThetaMirror_eq₇` — PROVED.

Dictionary of this module: the Θ atoms of Regions 6fT7ᵐ/T8ᵐ plus the M-side mirror atoms transported by σ (`theta_atoms.THETA_SIGMA`; 0 conflicts between the two
tables); the mirror's pair 1 is left-whiskered (`R ⊗ −`) where CR's is right-whiskered (`− ⊗ R`), as BB's PB'ᵐ core is the left twin of CR's PB' core.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- L3 of `Θᵐ_L'` on its own letters: `S⁻¹_{S',Qᵐ,R}` on `(S' ⊗ b_{Qᵐ,R}) ⊙ a•_{S',Qᵐ,R} ⊙ (b_{S',Qᵐ} ⊗ R)`, then the two cancellations with `a_{S',Qᵐ,R}`
and `a_{R,S',Qᵐ}` (`Qᵐ = R' ⊗ S`) — the mirror of CR's `cyclicShiftThetaLCoreL3`. -/
def cyclicShiftMirrorThetaLCoreL3 (R R' S S' : B) :
    assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≅ braid (S' ⊗ (R' ⊗ S)) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' (R' ⊗ S) R) (whiskerRightIso (hexS S' (R' ⊗ S) R).symm (assoc R S' (R' ⊗ S))) ≪⊗≫
    whiskerRightIso (assocUnit S' (R' ⊗ S) R).symm (braid (S' ⊗ (R' ⊗ S)) R ≫ assocInv R S' (R' ⊗ S) ≫ assoc R S' (R' ⊗ S)) ≪⊗≫
    whiskerLeftIso (braid (S' ⊗ (R' ⊗ S)) R) (assocCounit R S' (R' ⊗ S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `Φ_Θᵐ` is L3 on its own letters, then L4 (slide_Qᵐ at strand level, inverted) — coherence. -/
theorem thetaLMirrorCoreΦ_split (R R' S S' : B) :
    cyclicShiftMirrorThetaLCoreΦ R R' S S' =
      Iso.refl _ ≪⊗≫ whiskerRightIso (cyclicShiftMirrorThetaLCoreL3 R R' S S') ((𝟙 R ⊗ₘ braid S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
        whiskerRightIso (cyclicShiftMirrorThetaSlideQHex R R' S S').symm ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫ Iso.refl _ := by
  ext
  simp only [cyclicShiftMirrorThetaLCoreΦ, cyclicShiftMirrorThetaLCoreL3, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

/-- The cells of `Xᵐ_Θ`'s head between yΘ0ᵐ's `(tensorLeftIso₃₃ R (hexR S' R' S))⁻¹` and L4's tail (read backwards), on the letters LEFT of `R ⊗ b_{S',Qᵐ}`:
`strandBlockHexToHalfLeft S' R R' S` inverted (yΘ0ᵐ's second stage), yΘ1ᵐ's two units, FBΘᵐ's LHS (`cyclicShiftMirrorThetaFPartK`), L3 — the mirror of CR's
`cyclicShiftThetaPSideLeft` (the Θᵐ twin of `cyclicShiftMirrorPSideLeft`). -/
def cyclicShiftMirrorThetaPSideLeft (R R' S S' : B) :
    (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S ≫ (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≅ assocInv (R' ⊗ S) S' R ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) ≫ braid (S' ⊗ (R' ⊗ S)) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S) (strandBlockHexToHalfLeft S' R R' S).symm ≪⊗≫
    whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerRightIso (assocCounit (S' ⊗ R) R' S) ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S))) ≪⊗≫
    whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerRightIso (assocUnit S' R (R' ⊗ S)) ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaFPartK R R' S S') (assocInv S' R (R' ⊗ S) ≫ ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫ (assoc S' R' S ⊗ₘ 𝟙 R))) (cyclicShiftMirrorThetaLCoreL3 R R' S S') ≪⊗≫
    Iso.refl _

/-- `Θᵐ_L'`'s rest after L4's tail has left: the letter slides of slide_Qᵐ inverted (`cyclicShiftMirrorSlideZMid S S' R R'`⁻¹), slide_Qᵐ's preparation inverted
(`cyclicShiftMirrorSlideZPrep S S' R R'`⁻¹, closing to `b_{S',Qᵐ} ⊗ R`), then `K_Lᵐ`'s rest. -/
def cyclicShiftMirrorThetaLRest₄ (R R' S S' : B) :
    (assocInv (R' ⊗ S) S' R ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) ≫ braid (S' ⊗ (R' ⊗ S)) R ≫ ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≫ ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≅ cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫ (assoc S' R' S ⊗ₘ 𝟙 R))) (whiskerRightIso (cyclicShiftMirrorSlideZMid S S' R R').symm ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)))
      (whiskerRightIso (whiskerRightIso (cyclicShiftMirrorSlideZPrep S S' R R').symm (braid ((R' ⊗ S) ⊗ S') R)) ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorKillThetaLRest R R' S S') (braid ((R' ⊗ S) ⊗ S') R ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `Xᵐ_Θ`'s head regrouped: yΘ0ᵐ's second stage inverted, the left cells, L4's tail inverted, the rest (`strandBlockHexToHalf_eq_left`, `thetaLMirrorCoreΦ_split`,
`slideZHexMirror_eq_prep`/`slideZHexRestMirror_eq_tail` at σ — `cyclicShiftMirrorThetaSlideQHex R R' S S' = cyclicShiftMirrorSlideZHex S S' R R'` by `rfl` — coherence). -/
theorem middleThetaMirror_head₄_regroup (R R' S S' : B) :
    cyclicShiftMirrorMiddleHeadΘ₄ R R' S S' =
      Iso.refl _ ≪⊗≫
        whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerLeftIso (assocInv (S' ⊗ R) R' S) (whiskerRightIso (strandBlockHalfToWord S' R R' S).symm (assocInv R R' (S ⊗ S')))) ≪⊗≫
        (whiskerRightIso (cyclicShiftMirrorThetaPSideLeft R R' S S') ((𝟙 R ⊗ₘ braid S' (R' ⊗ S)) ≫ ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪≫
          whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) ≫ braid (S' ⊗ (R' ⊗ S)) R) (whiskerRightIso (cyclicShiftMirrorSlideZTail S S' R R').symm ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')))) ≪⊗≫
        cyclicShiftMirrorThetaLRest₄ R R' S S' ≪⊗≫ Iso.refl _ := by
  unfold cyclicShiftMirrorMiddleHeadΘ₄ cyclicShiftMirrorThetaPSideLeft cyclicShiftMirrorThetaLRest₃ cyclicShiftMirrorThetaLRest₄
  rw [thetaLMirrorCoreΦ_split, strandBlockHexToHalf_eq_left, show cyclicShiftMirrorThetaSlideQHex R R' S S' = cyclicShiftMirrorSlideZHex S S' R R' from rfl,
    slideZHexMirror_eq_prep, slideZHexRestMirror_eq_tail]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `Xᵐ_Θ`'s head with L4's tail (inverted) moved back next to yΘ0ᵐ's `(tensorLeftIso₃₃ R (hexR S' R' S))⁻¹`, before the left cells. -/
def cyclicShiftMirrorMiddleHeadΘ₅ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀Θ R R' S S' ≅ cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) (whiskerLeftIso (assocInv (S' ⊗ R) R' S) (whiskerRightIso (strandBlockHalfToWord S' R R' S).symm (assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso ((blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S ≫ (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ≫ (𝟙 R ⊗ₘ assoc S' R' S)) (whiskerRightIso (cyclicShiftMirrorSlideZTail S S' R R').symm ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaPSideLeft R R' S S') (((𝟙 R ⊗ₘ assocInv S' R' S) ≫ ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≫ (𝟙 R ⊗ₘ assocInv R' S S')) ≫ ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaLRest₄ R R' S S' ≪⊗≫ Iso.refl _

set_option maxHeartbeats 1000000 in
/-- S2.2Θᵐ: L4's tail passes the left cells (one interchange, CS's generic `whiskerIso_exchange_left_right`). -/
theorem middleThetaMirror_head₅ (R R' S S' : B) : cyclicShiftMirrorMiddleHeadΘ₄ R R' S S' = cyclicShiftMirrorMiddleHeadΘ₅ R R' S S' := by
  rw [middleThetaMirror_head₄_regroup, ← whiskerIso_exchange_left_right]
  unfold cyclicShiftMirrorMiddleHeadΘ₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `Xᵐ_Θ`'s head with pair 1's cut as ONE cell: `(cyclicShiftMirrorPBrickPSlide S S' R R')⁻¹` — Mᵐ's PB'ᵐ slide side at σ : (R, R', S, S') ↦ (S, S', R, R'),
inverted. -/
def cyclicShiftMirrorMiddleHeadΘ₆ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀Θ R R' S S' ≅ cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R)
      (whiskerLeftIso (assocInv (S' ⊗ R) R' S) (whiskerRightIso (whiskerLeftIso (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) (cyclicShiftMirrorPBrickPSlide S S' R R').symm) (assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaPSideLeft R R' S S') (((𝟙 R ⊗ₘ assocInv S' R' S) ≫ ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≫ (𝟙 R ⊗ₘ assocInv R' S S')) ≫ ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaLRest₄ R R' S S' ≪⊗≫ Iso.refl _

set_option maxHeartbeats 1000000 in
/-- yΘ0ᵐ's `₃₃⁻¹` followed by L4's tail inverted between the frames is `(cyclicShiftMirrorPBrickPSlide S S' R R')⁻¹` (`pBrickPSlideMirror_eq_tail`; coherence). -/
theorem middleThetaMirror_head₆ (R R' S S' : B) : cyclicShiftMirrorMiddleHeadΘ₅ R R' S S' = cyclicShiftMirrorMiddleHeadΘ₆ R R' S S' := by
  unfold cyclicShiftMirrorMiddleHeadΘ₅ cyclicShiftMirrorMiddleHeadΘ₆ strandBlockHalfToWord
  rw [pBrickPSlideMirror_eq_tail]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `Xᵐ_Θ`'s head after brick PBΘᵐ: the frame side `(cyclicShiftMirrorPBrickPFrame S S' R R')⁻¹` in place of the slide side. -/
def cyclicShiftMirrorMiddleHeadΘ₇ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀Θ R R' S S' ≅ cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R)
      (whiskerLeftIso (assocInv (S' ⊗ R) R' S) (whiskerRightIso (whiskerLeftIso (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) (cyclicShiftMirrorPBrickPFrame S S' R R').symm) (assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaPSideLeft R R' S S') (((𝟙 R ⊗ₘ assocInv S' R' S) ≫ ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≫ (𝟙 R ⊗ₘ assocInv R' S S')) ≫ ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaLRest₄ R R' S S' ≪⊗≫ Iso.refl _

/-- Brick PBΘᵐ (pair 1) is `pBrickPMirror_core S S' R R'`: `cyclicShiftMirrorMiddleHeadΘ₆ = cyclicShiftMirrorMiddleHeadΘ₇`. -/
theorem middleThetaMirror_head₇ (R R' S S' : B) : cyclicShiftMirrorMiddleHeadΘ₆ R R' S S' = cyclicShiftMirrorMiddleHeadΘ₇ R R' S S' := by
  unfold cyclicShiftMirrorMiddleHeadΘ₆ cyclicShiftMirrorMiddleHeadΘ₇
  rw [pBrickPMirror_core]

/-- `Xᵐ_Θ⁷`: `Xᵐ_Θ⁶` after pair 1 (PBΘᵐ). -/
def cyclicShiftMirrorMiddleΘ₇ (R R' S S' : B) : cyclicShiftMirrorOpenWord₀Θ R R' S S' ≅ cyclicShiftMirrorOpenWord₅Θ R R' S S' :=
  cyclicShiftMirrorMiddleHeadΘ₇ R R' S S' ≪≫ cyclicShiftMirrorMiddleTailΘ₂ R R' S S'

/-- `Xᵐ_Θ⁶ = Xᵐ_Θ⁷`. -/
theorem middleThetaMirror_eq₇ (R R' S S' : B) : cyclicShiftMirrorMiddleΘ₆ R R' S S' = cyclicShiftMirrorMiddleΘ₇ R R' S S' := by
  unfold cyclicShiftMirrorMiddleΘ₆ cyclicShiftMirrorMiddleΘ₇
  rw [middleThetaMirror_head₅, middleThetaMirror_head₆, middleThetaMirror_head₇]

end BraidedMonoidalBicategory
end Cattrace
