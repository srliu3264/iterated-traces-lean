import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f2g

/-!
# Region 6f₃a: the M-half, Stage 2, P2.2a — the f'-cells of `Y_M` brought next to slide_Z

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-11-18; DESIGN57.md §7.5.D''). In `Y_M = cyclicShiftMiddleM₆` the f'-cells
(the second-stage re-closing of `f'`, B1's two frame cells: `cyclicShiftFPart : W₀f ⊙ a_{S,R',Z} ≅ a•_{Z,S,R'} ⊙ hexRTgt Z S R'`) precede the `P'`-cells
(`Λ_R`'s core without `NestedFirst`, B2's frame cells inverted: `cyclicShiftPPart`); they act on disjoint factors of the word. One interchange puts the
`P'`-cells first, so that the f'-cells are directly followed by the P-side (whose first cell is slide_Z, the partner of the re-closing of `S ⊗ b_{Z,R'}`).

* `cyclicShiftFPart`, `cyclicShiftPPart`, `cyclicShiftMiddleM₆'` (regrouped), `middleM₆_regroup`;
* `cyclicShiftMiddleM₇ : Word₀ ≅ Word₅`, `middleM_eq₇ : cyclicShiftMiddleM₆ = cyclicShiftMiddleM₇` — PROVED (one pinned `whisker_exchange`).

Next (P2.2b): the frame brick — `cyclicShiftFPart` followed by slide_Z's letter preparation: the second-stage closing `(tensorLeftIso₃₃ S (hexS R S' R'))⁻¹`
of `S ⊗ b_{Z,R'}`, `pentVar₃⁻¹`, `blockBraidHalfRBackTail` against `(tlWhisk S cyclicShiftSlideZLetter)⁻¹`, the tensorators and `tlWhisk S (hexS R S' R')`.
Mirror (BB) / Θ-half (CR): the same regrouping and exchange.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The f'-cells of `Y_M`: the second-stage re-closing of `f'`, B1's two frame cells — from the fully opened `f'` with `P'`'s frame to KitL's `a•_{Z,S,R'} ⊙ hexRTgt Z S R'`. -/
def cyclicShiftFPart (R R' S S' : B) : (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S') ≅ (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R') (whiskerRightIso (blockBraidHalfRToWordR R S' S R').symm (blockBraidBack R S' S R'))) (assoc S R' (R ⊗ S')) ≪⊗≫
    whiskerRightIso (blockBraidFrontHalfRHead R R' S S') (hexRTgt (R ⊗ S') S R' ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S')) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') (blockBraidHalfRBackTail R R' S S') ≪⊗≫
    Iso.refl _

/-- The `P'`-cells of `Y_M` between the two frames: `Λ_R`'s core without `NestedFirst` and without B2's closing, B2's two frame cells inverted. -/
def cyclicShiftPPart (R R' S S' : B) : ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R ≅ (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ ((assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ hexRTgt (R' ⊗ R) S' S ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S) :=
  Iso.refl _ ≪⊗≫ cyclicShiftLambdaRCore₄RestPre R R' S S' ≪⊗≫ cyclicShiftGFrame₁ R R' S S' ≪⊗≫ cyclicShiftGFrame₂ R R' S S'

/-- `Y_M` regrouped: `y0`, the f'-cells on the left factor, the `P'`-cells on the right factor, the P-side, the g'-second stage. -/
def cyclicShiftMiddleM₆' (R R' S S' : B) : cyclicShiftOpenWord₀ R R' S S' ≅ cyclicShiftOpenWord₅ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R')
      (whiskerLeftIso (assoc S R' (R ⊗ S')) (whiskerRightIso (blockStrandNestedRest S R' R S').symm (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerRightIso (cyclicShiftFPart R R' S S') (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') (cyclicShiftPPart R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMiddlePSide R R' S S') (blockBraidFront R' R S' S ≫ blockBraidHalfR R' R S' S ≫ blockBraidBack R' R S' S) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S) (whiskerLeftIso (blockBraidFront R' R S' S) (whiskerRightIso (blockBraidHalfRToWordR R' R S' S) (blockBraidBack R' R S' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `Y_M` is the regrouped form (coherence). -/
theorem middleM₆_regroup (R R' S S' : B) : cyclicShiftMiddleM₆ R R' S S' = cyclicShiftMiddleM₆' R R' S S' := by
  ext
  simp only [cyclicShiftMiddleM₆, cyclicShiftMiddleM₆', cyclicShiftFPart, cyclicShiftPPart, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `X_M` after P2.2a: the `P'`-cells first, then the f'-cells (so that the f'-cells meet slide_Z). -/
def cyclicShiftMiddleM₇ (R R' S S' : B) : cyclicShiftOpenWord₀ R R' S S' ≅ cyclicShiftOpenWord₅ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R')
      (whiskerLeftIso (assoc S R' (R ⊗ S')) (whiskerRightIso (blockStrandNestedRest S R' R S').symm (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S')) (cyclicShiftPPart R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftFPart R R' S S') ((braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ ((assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ hexRTgt (R' ⊗ R) S' S ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S)) ≪⊗≫
    whiskerRightIso (cyclicShiftMiddlePSide R R' S S') (blockBraidFront R' R S' S ≫ blockBraidHalfR R' R S' S ≫ blockBraidBack R' R S' S) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S) (whiskerLeftIso (blockBraidFront R' R S' S) (whiskerRightIso (blockBraidHalfRToWordR R' R S' S) (blockBraidBack R' R S' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- P2.2a: the `P'`-cells and the f'-cells act on disjoint factors — one interchange. -/
theorem middleM_eq₇ (R R' S S' : B) : cyclicShiftMiddleM₆ R R' S S' = cyclicShiftMiddleM₇ R R' S S' := by
  rw [middleM₆_regroup]
  unfold cyclicShiftMiddleM₆' cyclicShiftMiddleM₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 (cyclicShiftOpenWord₀ R R' S S') ⊗≫ (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ◁ (assoc S R' (R ⊗ S') ◁ ((blockStrandNestedRest S R' R S').inv ▷ assoc (S' ⊗ S) R' R)) ⊗≫
        ((cyclicShiftFPart R R' S S').hom ▷ (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R) ≫ (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ (cyclicShiftPPart R R' S S').hom) ⊗≫
        (cyclicShiftMiddlePSide R R' S S').hom ▷ (blockBraidFront R' R S' S ≫ blockBraidHalfR R' R S' S ≫ blockBraidBack R' R S' S) ⊗≫
        (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S) ◁ (blockBraidFront R' R S' S ◁ (blockBraidHalfRToWordR R' R S' S).hom ▷ blockBraidBack R' R S' S) ⊗≫
        𝟙 (cyclicShiftOpenWord₅ R R' S S') := by bicategory
    _ = 𝟙 (cyclicShiftOpenWord₀ R R' S S') ⊗≫ (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ◁ (assoc S R' (R ⊗ S') ◁ ((blockStrandNestedRest S R' R S').inv ▷ assoc (S' ⊗ S) R' R)) ⊗≫
        (((blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S')) ◁ (cyclicShiftPPart R R' S S').hom ≫ (cyclicShiftFPart R R' S S').hom ▷ ((braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ ((assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ hexRTgt (R' ⊗ R) S' S ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S))) ⊗≫
        (cyclicShiftMiddlePSide R R' S S').hom ▷ (blockBraidFront R' R S' S ≫ blockBraidHalfR R' R S' S ≫ blockBraidBack R' R S' S) ⊗≫
        (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S) ◁ (blockBraidFront R' R S' S ◁ (blockBraidHalfRToWordR R' R S' S).hom ▷ blockBraidBack R' R S' S) ⊗≫
        𝟙 (cyclicShiftOpenWord₅ R R' S S') := by rw [whisker_exchange (cyclicShiftFPart R R' S S').hom (cyclicShiftPPart R R' S S').hom]
    _ = _ := by bicategory

end BraidedMonoidalBicategory
end Cattrace
