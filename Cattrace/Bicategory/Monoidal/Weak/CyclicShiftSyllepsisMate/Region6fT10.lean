import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT9
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3PBpCore

/-!
# Region 6f, Θ-half, Stage 2, brick KSΘL (pair 2) — slide_Q's preparation inverted against `K_L`'s opening of `R ⊗ b_{Q,S'}`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; CS's DESIGN57.md §7.5.D''Θ, pair 2, a new type: "fusions +
units only"). After pair 1 (Region6fT9) `Θ_L'`'s rest reads: slide_Q's letter slides inverted, slide_Q's preparation inverted — `(R ⊗ a_{S,R',S'}) ⊙
(R ⊗ hexSTgt S R' S') ⊙ (R ⊗ a_{S',S,R'})` closed to `R ⊗ b_{Q,S'}` by `(tlWhisk R (hexS S R' S'))⁻¹`, two fusions and `tlWhisk R μ_Q` — then `K_L`'s rest:
unit (2) `(R ⊗ a•_{S',S,R'}) ⊙ (R ⊗ a_{S',S,R'})` inserted after `R ⊗ b_{Q,S'}`, cell (5) `tensorLeftIso₃₃ R (hexS S R' S')` opening
`(R ⊗ a•_{S,R',S'}) ⊙ (R ⊗ b_{Q,S'}) ⊙ (R ⊗ a•_{S',S,R'})` (the leading `R ⊗ a•_{S,R',S'}` is `K_L`'s unit (1), already in place since Region6fT7),
then cells (6), (7). The three cells of the cut are adjacent (no interchange): on the letters `(R ⊗ a•_{S,R',S'}) ⊙ (R ⊗ a_{S,R',S'}) ⊙ (R ⊗ hexSTgt) ⊙
(R ⊗ a_{S',S,R'})` they equal the cancellation of `(R ⊗ a•_{S,R',S'}) ⊙ (R ⊗ a_{S,R',S'})` by `whiskerLeftEquivCounit R ε_{S,R',S'}` followed by the
unfusion of `R ⊗ hexSTgt S R' S'` into its three letters — no hexagon.

The brick: `μ_Q = cyclicShiftSlideZLetter S S' R'` is `unitDressedLetter η_{S,R',S'} b_{Q,S'} ε_{S',S,R'}` (rfl), so BB's left-slot lemma
`tensorLeftComp₃_tlWhisk_unitDressedLetter` (CyclicShiftMirrorSyllepsisMate.Region6f3PBpCore; cited, not restated) reads `tlWhisk R μ_Q` after the fusions as
the two whiskered cancellations `whiskerLeftEquivCounit R η.symm`, `whiskerLeftEquivCounit R ε_{S',S,R'}`; `map₂Iso_eq_tensorLeftIso₃₃` reads
`tlWhisk R (hexS S R' S')` as the `₃₃` between fusions; unit (2) cancels the second whiskered cancellation (`Iso.hom_inv_id`); the right zigzag
`whiskerLeftEquiv_assocUnit_assocCounit_right R S R' S'` turns the first one, under `(R ⊗ a•_{S,R',S'}) ◁`, into `whiskerLeftEquivCounit R ε_{S,R',S'} ▷ …`,
which one interchange moves before the `₃₃⁻¹`; the `₃₃⁻¹ ; ₃₃` pair cancels.

* `cyclicShiftKSThetaLSlide` (the cut: `[R ⊗ a•] ◁ (cyclicShiftSlideZPrep S S' R R')⁻¹`, unit (2), cell (5)), `cyclicShiftKSThetaLFrame`
  (`whiskerLeftEquivCounit R ε_{S,R',S'} ▷ …`, `(tensorLeftComp₃ R …)⁻¹ ▷ …`), `ksThetaL_core : cyclicShiftKSThetaLSlide = cyclicShiftKSThetaLFrame`;
* `cyclicShiftKillThetaLOpenQ` (cells (2), (5)), `cyclicShiftKillThetaLRest₂` (cells (6), (7)), `killThetaLRest_split` (coherence);
* `cyclicShiftThetaLRest₅` (the cut as one cell), `thetaLRest₄_eq₅` (coherence); `cyclicShiftThetaLRest₆`, `thetaLRest₅_eq₆` (`ksThetaL_core`);
* `cyclicShiftMiddleHeadΘ₈`, `middleΘ_head₈`; `cyclicShiftMiddleHeadΘ₉`, `middleΘ_head₉`; `cyclicShiftMiddleΘ₈ := cyclicShiftMiddleHeadΘ₉ ≪≫
  cyclicShiftMiddleTailΘ₂`, `middleΘ_eq₈ : cyclicShiftMiddleΘ₇ = cyclicShiftMiddleΘ₈` — PROVED. `Y_Θ` after pairs 3 (grouped), 1, 2 is `cyclicShiftMiddleΘ₈`.

Pair 5 (KSΘR) is the same brick on the un-kill side with `hexR R' S' S`, `μ_V` and the roles of `η`/`ε` swapped. Mirror (BB): the same at the mirrored letters.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
open scoped CategoryTheory.Prod
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The slide side of brick KSΘL (pair 2) on the left factor `R ⊗ −`: slide_Q's preparation inverted (closing `(R ⊗ a_{S,R',S'}) ⊙ (R ⊗ hexSTgt S R' S') ⊙
(R ⊗ a_{S',S,R'})` to `R ⊗ b_{Q,S'}`), `K_L`'s unit (2) `(R ⊗ a•_{S',S,R'}) ⊙ (R ⊗ a_{S',S,R'})` inserted, `K_L`'s cell (5) `R ⊗ S_{S,R',S'}` opening
`(R ⊗ a•_{S,R',S'}) ⊙ (R ⊗ b_{Q,S'}) ⊙ (R ⊗ a•_{S',S,R'})` — the leading `R ⊗ a•_{S,R',S'}` is `K_L`'s unit (1). -/
def cyclicShiftKSThetaLSlide (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ hexSTgt S R' S') ≫ (𝟙 R ⊗ₘ assoc S' S R') ≅
      (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ assocInv S R' S') (cyclicShiftSlideZPrep S S' R R').symm ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ braid (S ⊗ R') S')) (whiskerLeftEquivCounit R (assocCounit S' S R')).symm ≪⊗≫
    whiskerRightIso (tensorLeftIso₃₃ R (hexS S R' S')) (𝟙 R ⊗ₘ assoc S' S R') ≪⊗≫
    Iso.refl _

/-- The frame side of brick KSΘL: the unit `(R ⊗ a•_{S,R',S'}) ⊙ (R ⊗ a_{S,R',S'})` cancelled by `whiskerLeftEquivCounit R ε_{S,R',S'}`, the fused letter
`R ⊗ hexSTgt S R' S'` split into its three letters — fusions and units only, no hexagon. -/
def cyclicShiftKSThetaLFrame (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ hexSTgt S R' S') ≫ (𝟙 R ⊗ₘ assoc S' S R') ≅
      (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) ((𝟙 R ⊗ₘ hexSTgt S R' S') ≫ (𝟙 R ⊗ₘ assoc S' S R')) ≪⊗≫
    whiskerRightIso (tensorLeftComp₃ R (𝟙 S ⊗ₘ braid R' S') (assocInv S S' R') (braid S S' ⊗ₘ 𝟙 R')).symm (𝟙 R ⊗ₘ assoc S' S R') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- **KSΘL core.** The slide side equals the frame side. -/
theorem ksThetaL_core (R R' S S' : B) : cyclicShiftKSThetaLSlide R R' S S' = cyclicShiftKSThetaLFrame R R' S S' := by
  have hT : (𝟙 R ⊗ₘ assocInv S R' S') ◁ (whiskerLeftEquivUnit R (assocUnit S R' S')).inv =
      (α_ _ _ _).inv ≫ (whiskerLeftEquivCounit R (assocCounit S R' S')).hom ▷ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
    have h := whiskerLeftEquiv_assocUnit_assocCounit_right R S R' S'
    calc (𝟙 R ⊗ₘ assocInv S R' S') ◁ (whiskerLeftEquivUnit R (assocUnit S R' S')).inv
        = (𝟙 R ⊗ₘ assocInv S R' S') ◁ (whiskerLeftEquivUnit R (assocUnit S R' S')).inv ≫
            ((𝟙 R ⊗ₘ assocInv S R' S') ◁ (whiskerLeftEquivUnit R (assocUnit S R' S')).hom ≫
              (α_ (𝟙 R ⊗ₘ assocInv S R' S') (𝟙 R ⊗ₘ assoc S R' S') (𝟙 R ⊗ₘ assocInv S R' S')).inv ≫
              (whiskerLeftEquivCounit R (assocCounit S R' S')).hom ▷ (𝟙 R ⊗ₘ assocInv S R' S')) ≫
            ((λ_ _).hom ≫ (ρ_ _).inv) := by
          rw [h]; simp
      _ = _ := by simp only [Category.assoc, whiskerLeft_inv_hom_assoc]
  unfold cyclicShiftKSThetaLSlide cyclicShiftKSThetaLFrame cyclicShiftSlideZPrep
  have hμ : cyclicShiftSlideZLetter S S' R' = unitDressedLetter (assocUnit S R' S') (braid (S ⊗ R') S') (assocCounit S' S R') := rfl
  rw [hμ]
  have hP : (tlWhisk R (unitDressedLetter (assocUnit S R' S') (braid (S ⊗ R') S') (assocCounit S' S R'))).symm ≪≫
      (tensorLeftComp R (assoc S R' S') (hexSSrc S R' S' ≫ assoc S' S R')).symm ≪≫
      whiskerLeftIso (𝟙 R ⊗ₘ assoc S R' S') ((tensorLeftComp R (hexSSrc S R' S') (assoc S' S R')).symm ≪≫
        whiskerRightIso (tlWhisk R (hexS S R' S')) (𝟙 R ⊗ₘ assoc S' S R')) =
      (tensorLeftComp₃ R (assoc S R' S') (assocInv S R' S' ≫ braid (S ⊗ R') S' ≫ assocInv S' S R') (assoc S' S R') ≪≫
        tlWhisk R (unitDressedLetter (assocUnit S R' S') (braid (S ⊗ R') S') (assocCounit S' S R'))).symm ≪≫
      whiskerLeftIso (𝟙 R ⊗ₘ assoc S R' S') (whiskerRightIso (tlWhisk R (hexS S R' S')) (𝟙 R ⊗ₘ assoc S' S R')) := by
    ext
    simp [tensorLeftComp₃]
  rw [hP, tensorLeftComp₃_tlWhisk_unitDressedLetter, whiskerLeftEquivCounit_symm_eq,
    show tlWhisk R (hexS S R' S') = (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 R)) (hexS S R' S')) from rfl, map₂Iso_eq_tensorLeftIso₃₃]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, tensorLeftComp₃, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  calc _ = 𝟙 ((𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ hexSTgt S R' S') ≫ (𝟙 R ⊗ₘ assoc S' S R')) ⊗≫
        (𝟙 R ⊗ₘ assocInv S R' S') ◁ ((𝟙 R ⊗ₘ assoc S R' S') ◁ (((tensorLeftComp R (𝟙 S ⊗ₘ braid R' S') (assocInv S S' R' ≫ (braid S S' ⊗ₘ 𝟙 R'))).inv ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ◁ (tensorLeftComp R (assocInv S S' R') (braid S S' ⊗ₘ 𝟙 R')).inv ≫ (tensorLeftIso₃₃ R (hexS S R' S')).inv) ▷ (𝟙 R ⊗ₘ assoc S' S R'))) ⊗≫
        (𝟙 R ⊗ₘ assocInv S R' S') ◁ ((𝟙 R ⊗ₘ assoc S R' S') ◁ ((((𝟙 R ⊗ₘ assocInv S R' S') ◁ (tensorLeftComp R (braid (S ⊗ R') S') (assocInv S' S R')).hom) ≫ ((tensorLeftComp R (assocInv S R' S') (braid (S ⊗ R') S' ≫ assocInv S' S R')).hom ≫ (tensorLeftComp R (assocInv S R' S') (braid (S ⊗ R') S' ≫ assocInv S' S R')).inv) ≫ ((𝟙 R ⊗ₘ assocInv S R' S') ◁ (tensorLeftComp R (braid (S ⊗ R') S') (assocInv S' S R')).inv)) ▷ (𝟙 R ⊗ₘ assoc S' S R'))) ⊗≫
        ((𝟙 R ⊗ₘ assocInv S R' S') ◁ (whiskerLeftEquivUnit R (assocUnit S R' S')).inv) ▷ ((𝟙 R ⊗ₘ braid (S ⊗ R') S') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ assoc S' S R')) ⊗≫
        (𝟙 R ⊗ₘ assocInv S R' S') ◁ ((𝟙 R ⊗ₘ braid (S ⊗ R') S') ◁ ((whiskerLeftEquivCounit R (assocCounit S' S R')).hom ≫ (whiskerLeftEquivCounit R (assocCounit S' S R')).inv)) ⊗≫
        (tensorLeftIso₃₃ R (hexS S R' S')).hom ▷ (𝟙 R ⊗ₘ assoc S' S R') ⊗≫ 𝟙 ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R')) := by
        bicategory
    _ = 𝟙 ((𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ hexSTgt S R' S') ≫ (𝟙 R ⊗ₘ assoc S' S R')) ⊗≫
        (𝟙 R ⊗ₘ assocInv S R' S') ◁ ((𝟙 R ⊗ₘ assoc S R' S') ◁ (((tensorLeftComp R (𝟙 S ⊗ₘ braid R' S') (assocInv S S' R' ≫ (braid S S' ⊗ₘ 𝟙 R'))).inv ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ◁ (tensorLeftComp R (assocInv S S' R') (braid S S' ⊗ₘ 𝟙 R')).inv ≫ (tensorLeftIso₃₃ R (hexS S R' S')).inv) ▷ (𝟙 R ⊗ₘ assoc S' S R'))) ⊗≫
        ((𝟙 R ⊗ₘ assocInv S R' S') ◁ (whiskerLeftEquivUnit R (assocUnit S R' S')).inv) ▷ ((𝟙 R ⊗ₘ braid (S ⊗ R') S') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ assoc S' S R')) ⊗≫
        (tensorLeftIso₃₃ R (hexS S R' S')).hom ▷ (𝟙 R ⊗ₘ assoc S' S R') ⊗≫ 𝟙 ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R')) := by
        simp only [Iso.hom_inv_id, Category.id_comp, whiskerLeft_hom_inv, whiskerLeft_id, id_whiskerRight]
        bicategory
    _ = 𝟙 ((𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ hexSTgt S R' S') ≫ (𝟙 R ⊗ₘ assoc S' S R')) ⊗≫
        (((𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ assoc S R' S')) ◁ (((tensorLeftComp R (𝟙 S ⊗ₘ braid R' S') (assocInv S S' R' ≫ (braid S S' ⊗ₘ 𝟙 R'))).inv ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ◁ (tensorLeftComp R (assocInv S S' R') (braid S S' ⊗ₘ 𝟙 R')).inv ≫ (tensorLeftIso₃₃ R (hexS S R' S')).inv) ▷ (𝟙 R ⊗ₘ assoc S' S R')) ≫ (whiskerLeftEquivCounit R (assocCounit S R' S')).hom ▷ (((𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ braid (S ⊗ R') S') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) ≫ (𝟙 R ⊗ₘ assoc S' S R'))) ⊗≫
        (tensorLeftIso₃₃ R (hexS S R' S')).hom ▷ (𝟙 R ⊗ₘ assoc S' S R') ⊗≫ 𝟙 ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R')) := by
        rw [hT]; bicategory
    _ = 𝟙 ((𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ hexSTgt S R' S') ≫ (𝟙 R ⊗ₘ assoc S' S R')) ⊗≫
        ((whiskerLeftEquivCounit R (assocCounit S R' S')).hom ▷ ((𝟙 R ⊗ₘ hexSTgt S R' S') ≫ (𝟙 R ⊗ₘ assoc S' S R')) ≫ 𝟙 (R ⊗ (S ⊗ (R' ⊗ S'))) ◁ (((tensorLeftComp R (𝟙 S ⊗ₘ braid R' S') (assocInv S S' R' ≫ (braid S S' ⊗ₘ 𝟙 R'))).inv ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ◁ (tensorLeftComp R (assocInv S S' R') (braid S S' ⊗ₘ 𝟙 R')).inv ≫ (tensorLeftIso₃₃ R (hexS S R' S')).inv) ▷ (𝟙 R ⊗ₘ assoc S' S R'))) ⊗≫
        (tensorLeftIso₃₃ R (hexS S R' S')).hom ▷ (𝟙 R ⊗ₘ assoc S' S R') ⊗≫ 𝟙 ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R')) := by
        rw [whisker_exchange]
    _ = 𝟙 ((𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ hexSTgt S R' S') ≫ (𝟙 R ⊗ₘ assoc S' S R')) ⊗≫
        (whiskerLeftEquivCounit R (assocCounit S R' S')).hom ▷ ((𝟙 R ⊗ₘ hexSTgt S R' S') ≫ (𝟙 R ⊗ₘ assoc S' S R')) ⊗≫
        ((tensorLeftComp R (𝟙 S ⊗ₘ braid R' S') (assocInv S S' R' ≫ (braid S S' ⊗ₘ 𝟙 R'))).inv ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ◁ (tensorLeftComp R (assocInv S S' R') (braid S S' ⊗ₘ 𝟙 R')).inv) ▷ (𝟙 R ⊗ₘ assoc S' S R') ⊗≫
        ((tensorLeftIso₃₃ R (hexS S R' S')).inv ≫ (tensorLeftIso₃₃ R (hexS S R' S')).hom) ▷ (𝟙 R ⊗ₘ assoc S' S R') ⊗≫ 𝟙 ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R')) := by
        bicategory
    _ = _ := by
        rw [Iso.inv_hom_id, id_whiskerRight]; bicategory

/-- `K_L`'s cells (2) and (5) on the letters `(R ⊗ a•_{S,R',S'}) ⊙ (R ⊗ b_{Q,S'})`: the unit `(R ⊗ a•_{S',S,R'}) ⊙ (R ⊗ a_{S',S,R'})` inserted after, then
`R ⊗ S_{S,R',S'}` opens `(R ⊗ a•) ⊙ (R ⊗ b_{Q,S'}) ⊙ (R ⊗ a•)`. -/
def cyclicShiftKillThetaLOpenQ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ braid (S ⊗ R') S') ≅ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R'))) ≫ (𝟙 R ⊗ₘ assoc S' S R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ braid (S ⊗ R') S')) (whiskerLeftEquivCounit R (assocCounit S' S R')).symm ≪⊗≫
    whiskerRightIso (tensorLeftIso₃₃ R (hexS S R' S')) (𝟙 R ⊗ₘ assoc S' S R') ≪⊗≫
    Iso.refl _

/-- `K_L`'s cells (6), (7): the four strand-level cancellations and the closing unit. -/
def cyclicShiftKillThetaLRest₂ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) ≫ (((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R'))) ≫ (𝟙 R ⊗ₘ assoc S' S R')) ≅ 𝟙 (R ⊗ (S' ⊗ (S ⊗ R'))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (syllepsisHexRStrandsW R S' S R') (𝟙 R ⊗ₘ assoc S' S R')) ≪⊗≫
    whiskerLeftEquivCounit R (assocCounit S' S R') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `K_L`'s rest is cells (2), (5) on `(R ⊗ a•_{S,R',S'}) ⊙ (R ⊗ b_{Q,S'})`, then cells (6), (7) (coherence). -/
theorem killThetaLRest_split (R R' S S' : B) :
    cyclicShiftKillThetaLRest R R' S S' =
      Iso.refl _ ≪⊗≫ whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (cyclicShiftKillThetaLOpenQ R R' S S') ≪⊗≫
        cyclicShiftKillThetaLRest₂ R R' S S' ≪⊗≫ Iso.refl _ := by
  ext
  simp only [cyclicShiftKillThetaLRest, cyclicShiftKillThetaLOpenQ, cyclicShiftKillThetaLRest₂, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `Θ_L'`'s rest with pair 2's cut as ONE cell: slide_Q's letter slides inverted, `cyclicShiftKSThetaLSlide` (slide_Q's preparation inverted, `K_L`'s unit (2) and cell (5)), `K_L`'s cells (6), (7). -/
def cyclicShiftThetaLRest₅ (R R' S S' : B) :
    (assoc R S' (S ⊗ R') ≫ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) ≫ braid R ((S ⊗ R') ⊗ S') ≫ ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≫ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≅ cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) ≫ (𝟙 R ⊗ₘ assocInv S R' S'))) (whiskerRightIso (cyclicShiftSlideZMid S S' R R').symm ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))))) (whiskerRightIso (cyclicShiftKSThetaLSlide R R' S S') (braid R (S' ⊗ (S ⊗ R')) ≫ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftKillThetaLRest₂ R R' S S') (braid R (S' ⊗ (S ⊗ R')) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `cyclicShiftThetaLRest₄ = cyclicShiftThetaLRest₅` (`killThetaLRest_split`; coherence — the cut's three cells are adjacent already). -/
theorem thetaLRest₄_eq₅ (R R' S S' : B) : cyclicShiftThetaLRest₄ R R' S S' = cyclicShiftThetaLRest₅ R R' S S' := by
  unfold cyclicShiftThetaLRest₄ cyclicShiftThetaLRest₅ cyclicShiftKSThetaLSlide
  rw [killThetaLRest_split]
  unfold cyclicShiftKillThetaLOpenQ
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `Θ_L'`'s rest after brick KSΘL: the frame side `cyclicShiftKSThetaLFrame` in place of the slide side. -/
def cyclicShiftThetaLRest₆ (R R' S S' : B) :
    (assoc R S' (S ⊗ R') ≫ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) ≫ braid R ((S ⊗ R') ⊗ S') ≫ ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≫ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≅ cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) ≫ (𝟙 R ⊗ₘ assocInv S R' S'))) (whiskerRightIso (cyclicShiftSlideZMid S S' R R').symm ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))))) (whiskerRightIso (cyclicShiftKSThetaLFrame R R' S S') (braid R (S' ⊗ (S ⊗ R')) ≫ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftKillThetaLRest₂ R R' S S') (braid R (S' ⊗ (S ⊗ R')) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

/-- Brick KSΘL (pair 2) is `ksThetaL_core`: `cyclicShiftThetaLRest₅ = cyclicShiftThetaLRest₆`. -/
theorem thetaLRest₅_eq₆ (R R' S S' : B) : cyclicShiftThetaLRest₅ R R' S S' = cyclicShiftThetaLRest₆ R R' S S' := by
  unfold cyclicShiftThetaLRest₅ cyclicShiftThetaLRest₆
  rw [ksThetaL_core]

/-- `X_Θ`'s head with pair 2's cut as one cell. -/
def cyclicShiftMiddleHeadΘ₈ (R R' S S' : B) :
    cyclicShiftOpenWord₀Θ R R' S S' ≅ cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R')
      (whiskerLeftIso (assoc S R' (R ⊗ S')) (whiskerRightIso (whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) (cyclicShiftPBrickPFrame S S' R R').symm) (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaPSideLeft R R' S S') (((assoc S R' S' ⊗ₘ 𝟙 R) ≫ (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) ≫ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaLRest₅ R R' S S' ≪⊗≫ Iso.refl _

/-- `cyclicShiftMiddleHeadΘ₇ = cyclicShiftMiddleHeadΘ₈` (`thetaLRest₄_eq₅`). -/
theorem middleΘ_head₈ (R R' S S' : B) : cyclicShiftMiddleHeadΘ₇ R R' S S' = cyclicShiftMiddleHeadΘ₈ R R' S S' := by
  unfold cyclicShiftMiddleHeadΘ₇ cyclicShiftMiddleHeadΘ₈
  rw [thetaLRest₄_eq₅]

/-- `X_Θ`'s head after brick KSΘL. -/
def cyclicShiftMiddleHeadΘ₉ (R R' S S' : B) :
    cyclicShiftOpenWord₀Θ R R' S S' ≅ cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R')
      (whiskerLeftIso (assoc S R' (R ⊗ S')) (whiskerRightIso (whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) (cyclicShiftPBrickPFrame S S' R R').symm) (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaPSideLeft R R' S S') (((assoc S R' S' ⊗ₘ 𝟙 R) ≫ (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) ≫ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaLRest₆ R R' S S' ≪⊗≫ Iso.refl _

/-- `cyclicShiftMiddleHeadΘ₈ = cyclicShiftMiddleHeadΘ₉` (`thetaLRest₅_eq₆`). -/
theorem middleΘ_head₉ (R R' S S' : B) : cyclicShiftMiddleHeadΘ₈ R R' S S' = cyclicShiftMiddleHeadΘ₉ R R' S S' := by
  unfold cyclicShiftMiddleHeadΘ₈ cyclicShiftMiddleHeadΘ₉
  rw [thetaLRest₅_eq₆]

/-- `X_Θ⁸`: `X_Θ⁷` after pair 2 (KSΘL). -/
def cyclicShiftMiddleΘ₈ (R R' S S' : B) : cyclicShiftOpenWord₀Θ R R' S S' ≅ cyclicShiftOpenWord₅Θ R R' S S' :=
  cyclicShiftMiddleHeadΘ₉ R R' S S' ≪≫ cyclicShiftMiddleTailΘ₂ R R' S S'

/-- `X_Θ⁷ = X_Θ⁸`. -/
theorem middleΘ_eq₈ (R R' S S' : B) : cyclicShiftMiddleΘ₇ R R' S S' = cyclicShiftMiddleΘ₈ R R' S S' := by
  unfold cyclicShiftMiddleΘ₇ cyclicShiftMiddleΘ₈
  rw [middleΘ_head₈, middleΘ_head₉]

end BraidedMonoidalBicategory
end Cattrace
