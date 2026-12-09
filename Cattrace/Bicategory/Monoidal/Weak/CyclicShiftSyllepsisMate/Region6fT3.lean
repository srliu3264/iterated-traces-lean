import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT2

/-!
# Region 6f, Θ-half, Stage 1, move S1.2Θ — the f'-openings cancel

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; CS's DESIGN57.md §7.5.D', the Θ-half; the role-swap of CS's
Region6f2c). In `cyclicShiftMiddleHeadΘ₁` the f'-re-closing `(blockBraidFramedIso ≪≫ Front ◁ blockBraidOpenL ▷ Back)⁻¹` (from `O₀Θ⁻¹`) is followed by
the B6 block on `P'` (disjoint factor) and then by brick B3's form of `f'`'s opening, `blockBraidFramedIso ≪≫ Front ◁ blockBraidFramedToHalfL ▷ Back`
whiskered, then the two frame cells `blockBraidFrontHalfLHead`, `blockBraidHalfLBackTail`. One interchange (the f'-re-closing past the B6 block) puts
the closing next to the opening; since `blockBraidOpenL = blockBraidFramedToHalfL ≪≫ blockBraidHalfLToWordL`, the `FramedIso` pair and the
`FramedToHalfL` pair cancel; what remains of `O₀Θ`'s f'-part is the second stage inverted, `Front ◁ blockBraidHalfLToWordL⁻¹ ▷ Back`.

* `cyclicShiftThetaLRest₂ : (a_(R,S',Q) ⊙ hexSTgt R S' Q) ⊙ (a_(Q,R,S') ⊙ hexSTgt Q R S' ⊙ (a•_(S',S,R') ⊗ R) ⊙ a_(V,R',R)) ≅ Mid` — L3, L4 at strand
  level, L5; `thetaLRest_split : cyclicShiftThetaLRest = B3's cell ≪⊗≫ cyclicShiftThetaLRest₂` (coherence);
* `cyclicShiftMiddleHeadΘ₂ : Word₀Θ ≅ Mid` — the head after S1.2Θ: `P'` re-closed to `blockStrandFramed` and reopened by the B6 block (both on `P'`,
  now adjacent), then `Front ◁ HalfLToWordL⁻¹ ▷ Back`, B3's two frame cells, the rest;
* `middleΘ_head₂ : cyclicShiftMiddleHeadΘ₁ = cyclicShiftMiddleHeadΘ₂` (one pinned `whisker_exchange`, the two cancellations, coherence);
* `cyclicShiftMiddleΘ₂ := cyclicShiftMiddleHeadΘ₂ ≪≫ (Θ_R'³₃)⁻¹ ≪≫ O₅Θ`, `middleΘ_eq₂ : cyclicShiftMiddleΘ₁ = cyclicShiftMiddleΘ₂`.

Difference from CS's S1.2: on the Θ side the B6 block (P''s opening) sits between the f'-closing and B3's opening, so one interchange precedes the
cancellations; afterwards the two P'-cells are adjacent, which saves S1.3Θ the three interchanges of CS's S1.3.

Mirror (BB): the same move on the mirror middle.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `Θ_L'³₃`'s rest after B3's cell: L3, L4 at strand level, L5. -/
def cyclicShiftThetaLRest₂ (R R' S S' : B) :
    (assoc R S' (S ⊗ R') ≫ hexSTgt R S' (S ⊗ R')) ≫
        (assoc (S ⊗ R') R S' ≫ hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≅
      cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    -- L3: `R⁻¹`
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ braid S' (S ⊗ R')) ≫ assocInv R (S ⊗ R') S')
      (whiskerRightIso (hexR R (S ⊗ R') S').symm
        (assocInv (S ⊗ R') S' R ≫ (braid (S ⊗ R') S' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫
          assoc (S' ⊗ S) R' R)) ≪⊗≫
    -- L3: the two cancellations
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ braid S' (S ⊗ R')))
      (whiskerRightIso (assocCounit R (S ⊗ R') S')
        (braid R ((S ⊗ R') ⊗ S') ≫ assoc (S ⊗ R') S' R ≫ assocInv (S ⊗ R') S' R ≫
          (braid (S ⊗ R') S' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ braid S' (S ⊗ R')) ≫ braid R ((S ⊗ R') ⊗ S'))
      (whiskerRightIso (assocUnit (S ⊗ R') S' R).symm
        ((braid (S ⊗ R') S' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    -- L4
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ braid S' (S ⊗ R')))
      (whiskerRightIso (cyclicShiftThetaSlideQHex R R' S S').symm
        ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    -- L5
    whiskerLeftIso (assoc R S' (S ⊗ R'))
      (whiskerRightIso (cyclicShiftKillThetaL R R' S S')
        (braid R (S' ⊗ (S ⊗ R')) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

/-- `cyclicShiftThetaLRest` is B3's cell followed by `cyclicShiftThetaLRest₂`. -/
theorem thetaLRest_split (R R' S S' : B) :
    cyclicShiftThetaLRest R R' S S' =
      whiskerRightIso
        (whiskerRightIso (blockBraidFramedIso R S' S R' ≪≫
            whiskerLeftIso (blockBraidFront R S' S R')
              (whiskerRightIso (blockBraidFramedToHalfL R S' S R') (blockBraidBack R S' S R')))
          (assocInv (S ⊗ R') R S') ≪⊗≫
        whiskerRightIso (blockBraidFrontHalfLHead R R' S S')
          (hexSTgt R S' (S ⊗ R') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫
            assocInv (S ⊗ R') R S') ≪⊗≫
        whiskerLeftIso (assoc R S' (S ⊗ R') ≫ hexSTgt R S' (S ⊗ R')) (blockBraidHalfLBackTail R R' S S') ≪⊗≫
        Iso.refl (assoc R S' (S ⊗ R') ≫ hexSTgt R S' (S ⊗ R')))
        (assoc (S ⊗ R') R S' ≫ hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
      cyclicShiftThetaLRest₂ R R' S S' := by
  unfold cyclicShiftThetaLRest cyclicShiftThetaLRest₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  bicategory

/-- The head after S1.2Θ: `P'` re-closed and reopened (the two P'-cells adjacent), `Front ◁ HalfLToWordL⁻¹ ▷ Back`, B3's frame cells, the rest. -/
def cyclicShiftMiddleHeadΘ₂ (R R' S S' : B) :
    cyclicShiftOpenWord₀Θ R R' S S' ≅ cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R')
      (whiskerLeftIso (assoc S R' (R ⊗ S')) (whiskerRightIso (blockStrandOpenAssoc S R' R S').symm (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R')
        (whiskerLeftIso (assoc S R' (R ⊗ S'))
              (whiskerRightIso (blockStrandFramedToHex S R' R S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
          whiskerRightIso (assocUnit S R' (R ⊗ S')).symm
            (hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
          whiskerRightIso (assocCounit (S ⊗ R') R S').symm
            (hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
          Iso.refl (assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫
            assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso
      (whiskerLeftIso (blockBraidFront R S' S R') (whiskerRightIso (blockBraidHalfLToWordL R S' S R').symm (blockBraidBack R S' S R')))
      (assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerRightIso
      (whiskerRightIso (blockBraidFrontHalfLHead R R' S S')
        (hexSTgt R S' (S ⊗ R') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫
          assocInv (S ⊗ R') R S'))
      (assoc (S ⊗ R') R S' ≫ hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerRightIso
      (whiskerLeftIso (assoc R S' (S ⊗ R') ≫ hexSTgt R S' (S ⊗ R')) (blockBraidHalfLBackTail R R' S S'))
      (assoc (S ⊗ R') R S' ≫ hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    cyclicShiftThetaLRest₂ R R' S S'

set_option maxHeartbeats 1000000 in
/-- S1.2Θ: the f'-re-closing past the B6 block (one interchange), then `blockBraidFramedIso⁻¹ ; blockBraidFramedIso` and
`blockBraidFramedToHalfL⁻¹ ; blockBraidFramedToHalfL` cancel. -/
theorem middleΘ_head₂ (R R' S S' : B) : cyclicShiftMiddleHeadΘ₁ R R' S S' = cyclicShiftMiddleHeadΘ₂ R R' S S' := by
  have hpair : (blockBraidFront R S' S R' ◁ ((blockBraidFramedToHalfL R S' S R').inv ▷ blockBraidBack R S' S R') ≫
        (blockBraidFramedIso R S' S R').inv) ≫
      ((blockBraidFramedIso R S' S R').hom ≫
        blockBraidFront R S' S R' ◁ ((blockBraidFramedToHalfL R S' S R').hom ▷ blockBraidBack R S' S R')) =
      𝟙 _ := by
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
      whiskerLeft_id]
  unfold cyclicShiftMiddleHeadΘ₁ cyclicShiftMiddleHeadΘ₂
  rw [thetaLRest_split]
  generalize hB :
        (whiskerLeftIso (assoc S R' (R ⊗ S'))
              (whiskerRightIso (blockStrandFramedToHex S R' R S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
          whiskerRightIso (assocUnit S R' (R ⊗ S')).symm
            (hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
          whiskerRightIso (assocCounit (S ⊗ R') R S').symm
            (hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
          Iso.refl (assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫
            assoc (S' ⊗ S) R' R)) = Bl
  ext
  simp only [blockBraidOpenL, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  calc _ = 𝟙 (cyclicShiftOpenWord₀Θ R R' S S') ⊗≫
        (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ◁ (assoc S R' (R ⊗ S') ◁ ((blockStrandOpenAssoc S R' R S').inv ▷ assoc (S' ⊗ S) R' R)) ⊗≫
        ((blockBraidFront R S' S R' ◁ ((blockBraidHalfLToWordL R S' S R').inv ≫ (blockBraidFramedToHalfL R S' S R').inv) ▷ blockBraidBack R S' S R' ≫ (blockBraidFramedIso R S' S R').inv) ▷ (assoc S R' (R ⊗ S') ≫ blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R) ≫ braid (R ⊗ S') (S ⊗ R') ◁ Bl.hom) ⊗≫
        ((blockBraidFramedIso R S' S R').hom ≫ blockBraidFront R S' S R' ◁ ((blockBraidFramedToHalfL R S' S R').hom ▷ blockBraidBack R S' S R')) ▷ (assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ⊗≫
        ((blockBraidFrontHalfLHead R R' S S').hom ▷ (hexSTgt R S' (S ⊗ R') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫
          assocInv (S ⊗ R') R S')) ▷ (assoc (S ⊗ R') R S' ≫ hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ⊗≫
        ((assoc R S' (S ⊗ R') ≫ hexSTgt R S' (S ⊗ R')) ◁ (blockBraidHalfLBackTail R R' S S').hom) ▷ (assoc (S ⊗ R') R S' ≫ hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ⊗≫
        (cyclicShiftThetaLRest₂ R R' S S').hom ⊗≫ 𝟙 (cyclicShiftMid S S' R R') := by
        bicategory
    _ = 𝟙 (cyclicShiftOpenWord₀Θ R R' S S') ⊗≫
        (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ◁ (assoc S R' (R ⊗ S') ◁ ((blockStrandOpenAssoc S R' R S').inv ▷ assoc (S' ⊗ S) R' R)) ⊗≫
        ((blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ◁ Bl.hom ≫ (blockBraidFront R S' S R' ◁ ((blockBraidHalfLToWordL R S' S R').inv ≫ (blockBraidFramedToHalfL R S' S R').inv) ▷ blockBraidBack R S' S R' ≫ (blockBraidFramedIso R S' S R').inv) ▷ (assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ⊗≫
        ((blockBraidFramedIso R S' S R').hom ≫ blockBraidFront R S' S R' ◁ ((blockBraidFramedToHalfL R S' S R').hom ▷ blockBraidBack R S' S R')) ▷ (assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ⊗≫
        ((blockBraidFrontHalfLHead R R' S S').hom ▷ (hexSTgt R S' (S ⊗ R') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫
          assocInv (S ⊗ R') R S')) ▷ (assoc (S ⊗ R') R S' ≫ hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ⊗≫
        ((assoc R S' (S ⊗ R') ≫ hexSTgt R S' (S ⊗ R')) ◁ (blockBraidHalfLBackTail R R' S S').hom) ▷ (assoc (S ⊗ R') R S' ≫ hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ⊗≫
        (cyclicShiftThetaLRest₂ R R' S S').hom ⊗≫ 𝟙 (cyclicShiftMid S S' R R') := by
        rw [← whisker_exchange (blockBraidFront R S' S R' ◁ ((blockBraidHalfLToWordL R S' S R').inv ≫ (blockBraidFramedToHalfL R S' S R').inv) ▷ blockBraidBack R S' S R' ≫ (blockBraidFramedIso R S' S R').inv) Bl.hom]
    _ = 𝟙 (cyclicShiftOpenWord₀Θ R R' S S') ⊗≫
        (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ◁ (assoc S R' (R ⊗ S') ◁ ((blockStrandOpenAssoc S R' R S').inv ▷ assoc (S' ⊗ S) R' R)) ⊗≫
        (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ◁ Bl.hom ⊗≫
        (blockBraidFront R S' S R' ◁ ((blockBraidHalfLToWordL R S' S R').inv ▷ blockBraidBack R S' S R')) ▷ (assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ⊗≫
        ((blockBraidFront R S' S R' ◁ ((blockBraidFramedToHalfL R S' S R').inv ▷ blockBraidBack R S' S R') ≫ (blockBraidFramedIso R S' S R').inv) ≫
          ((blockBraidFramedIso R S' S R').hom ≫ blockBraidFront R S' S R' ◁ ((blockBraidFramedToHalfL R S' S R').hom ▷ blockBraidBack R S' S R'))) ▷ (assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ⊗≫
        ((blockBraidFrontHalfLHead R R' S S').hom ▷ (hexSTgt R S' (S ⊗ R') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫
          assocInv (S ⊗ R') R S')) ▷ (assoc (S ⊗ R') R S' ≫ hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ⊗≫
        ((assoc R S' (S ⊗ R') ≫ hexSTgt R S' (S ⊗ R')) ◁ (blockBraidHalfLBackTail R R' S S').hom) ▷ (assoc (S ⊗ R') R S' ≫ hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ⊗≫
        (cyclicShiftThetaLRest₂ R R' S S').hom ⊗≫ 𝟙 (cyclicShiftMid S S' R R') := by
        bicategory
    _ = _ := by
        rw [hpair, id_whiskerRight]
        bicategory

/-- `X_Θ` after S1.2Θ. -/
def cyclicShiftMiddleΘ₂ (R R' S S' : B) : cyclicShiftOpenWord₀Θ R R' S S' ≅ cyclicShiftOpenWord₅Θ R R' S S' :=
  cyclicShiftMiddleHeadΘ₂ R R' S S' ≪≫ (cyclicShiftThetaRStrand₃ R R' S S').symm ≪≫ cyclicShiftOpen₅Θ R R' S S'

/-- `X_Θ¹ = X_Θ²`. -/
theorem middleΘ_eq₂ (R R' S S' : B) : cyclicShiftMiddleΘ₁ R R' S S' = cyclicShiftMiddleΘ₂ R R' S S' := by
  unfold cyclicShiftMiddleΘ₁ cyclicShiftMiddleΘ₂
  rw [middleΘ_head₂]

end BraidedMonoidalBicategory
end Cattrace
