import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT1

/-!
# Region 6f, Θ-half, Stage 1, move S1.1Θ — the head of `X_Θ`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; CS's DESIGN57.md §7.5.D', the Θ-half; the role-swap of CS's
Region6f2b). In `X_Θ = O₀Θ⁻¹ ≪≫ Θ_L'³₃ ≪≫ (Θ_R'³₃)⁻¹ ≪≫ O₅Θ` (`middleΘ_eq_chain`), `O₀Θ⁻¹` re-closes `P'` (to `cyclicShift S S' R R'`, through
`blockStrandOpenAssoc⁻¹` and `cyclicShiftFramedLast⁻¹`) and then `f'` (`blockBraidOpenL⁻¹`, `blockBraidFramedIso⁻¹`), while `Θ_L'³₃` starts with
`f' ◁ (cyclicShiftFramedLast S S' R R' ≪≫ …)` (brick B6's form of `P'`'s opening, Region6eT10). The f'-re-closing (on the factor `f'`) and
`FramedLast` (on `P'`) act on disjoint factors: one interchange, and `FramedLast⁻¹ ; FramedLast` cancels.

* `cyclicShiftThetaLRest : (f' ⊙ a•_{Q,R,S'}) ⊙ (a_{Q,R,S'} ⊙ hexSTgt Q R S' ⊙ (a•_{S',S,R'} ⊗ R) ⊙ a_{V,R',R}) ≅ Mid` — `Θ_L'³₃` after its first
  cell (B3's form of `f'`'s opening, L3, L4 at strand level, L5); `thetaLStrand₃_split : Θ_L'³₃ = f' ◁ (B6 block) ≪⊗≫ cyclicShiftThetaLRest` (`rfl`);
* `cyclicShiftMiddleHeadΘ₁ : Word₀Θ ≅ Mid` — `P'` re-closed only to `blockStrandFramed` (inside `FramedLast`'s frame, `blockStrandOpenAssoc⁻¹`),
  `f'` re-closed, then `Θ_L'³₃` from the `blockStrandFramedToHex` cell on;
* `middleΘ_head₁ : O₀Θ⁻¹ ≪≫ Θ_L'³₃ = cyclicShiftMiddleHeadΘ₁` (`whisker_exchange`, `whiskerLeft_inv_hom`, coherence);
* `cyclicShiftMiddleΘ₁ := cyclicShiftMiddleHeadΘ₁ ≪≫ (Θ_R'³₃)⁻¹ ≪≫ O₅Θ`, `middleΘ_eq₁ : cyclicShiftMiddleΘ = cyclicShiftMiddleΘ₁`.

Mirror (BB): the same move on the mirror middle. Next (S1.2Θ): `blockBraidFramedIso⁻¹ ; blockBraidFramedIso` and `blockBraidFramedToHalfL⁻¹ ;
blockBraidFramedToHalfL` cancel (B3's form, `blockBraidOpenL = blockBraidFramedToHalfL ≪≫ blockBraidHalfLToWordL`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `Θ_L'³₃` after its first cell: `f'` in node F's HalfL form (brick B3), L3, L4 at strand level (6e₁₁), L5. -/
def cyclicShiftThetaLRest (R R' S S' : B) :
    (braid (R ⊗ S') (S ⊗ R') ≫ assocInv (S ⊗ R') R S') ≫
        (assoc (S ⊗ R') R S' ≫ hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≅
      cyclicShiftMid S S' R R' :=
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

/-- `Θ_L'³₃` is the B6 block followed by the rest (a syntactic suffix). -/
theorem thetaLStrand₃_split (R R' S S' : B) :
    cyclicShiftThetaLStrand₃ R R' S S' =
        whiskerLeftIso (braid (R ⊗ S') (S ⊗ R'))
        ((cyclicShiftFramedLast S S' R R' ≪≫
            whiskerLeftIso (assoc S R' (R ⊗ S'))
              (whiskerRightIso (blockStrandFramedToHex S R' R S') (assoc (S' ⊗ S) R' R))) ≪⊗≫
          whiskerRightIso (assocUnit S R' (R ⊗ S')).symm
            (hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
          whiskerRightIso (assocCounit (S ⊗ R') R S').symm
            (hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
          Iso.refl (assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫
            assoc (S' ⊗ S) R' R)) ≪⊗≫
      cyclicShiftThetaLRest R R' S S' := rfl

/-- The head of `X_Θ` after S1.1Θ: `P'` re-closed (inside `FramedLast`'s frame) to `blockStrandFramed`, then `f'` re-closed, then `Θ_L'³₃` from the
`blockStrandFramedToHex` cell on. -/
def cyclicShiftMiddleHeadΘ₁ (R R' S S' : B) :
    cyclicShiftOpenWord₀Θ R R' S S' ≅ cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R')
      (whiskerLeftIso (assoc S R' (R ⊗ S')) (whiskerRightIso (blockStrandOpenAssoc S R' R S').symm (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerRightIso (blockBraidFramedIso R S' S R' ≪≫
        whiskerLeftIso (blockBraidFront R S' S R') (whiskerRightIso (blockBraidOpenL R S' S R') (blockBraidBack R S' S R'))).symm
      (assoc S R' (R ⊗ S') ≫ blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (braid (R ⊗ S') (S ⊗ R'))
        (whiskerLeftIso (assoc S R' (R ⊗ S'))
              (whiskerRightIso (blockStrandFramedToHex S R' R S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
          whiskerRightIso (assocUnit S R' (R ⊗ S')).symm
            (hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
          whiskerRightIso (assocCounit (S ⊗ R') R S').symm
            (hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
          Iso.refl (assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫
            assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaLRest R R' S S'

set_option maxHeartbeats 1000000 in
/-- S1.1Θ: one interchange (the f'-re-closing, on the factor `f'`, past `f' ◁ FramedLast`, on `P'`), then `FramedLast⁻¹ ; FramedLast` cancels. -/
theorem middleΘ_head₁ (R R' S S' : B) :
    (cyclicShiftOpen₀Θ R R' S S').symm ≪≫ cyclicShiftThetaLStrand₃ R R' S S' = cyclicShiftMiddleHeadΘ₁ R R' S S' := by
  rw [thetaLStrand₃_split]
  unfold cyclicShiftOpen₀Θ cyclicShiftMiddleHeadΘ₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, whiskerLeft_comp]
  calc _ = 𝟙 (cyclicShiftOpenWord₀Θ R R' S S') ⊗≫
        (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ◁
          (assoc S R' (R ⊗ S') ◁ ((blockStrandOpenAssoc S R' R S').inv ▷ assoc (S' ⊗ S) R' R)) ⊗≫
        (((blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ◁ (cyclicShiftFramedLast S S' R R').inv ≫
            (blockBraidFront R S' S R' ◁ (blockBraidOpenL R S' S R').inv ▷ blockBraidBack R S' S R' ≫ (blockBraidFramedIso R S' S R').inv) ▷
              cyclicShift S S' R R') ≫
          braid (R ⊗ S') (S ⊗ R') ◁ (cyclicShiftFramedLast S S' R R').hom) ⊗≫
        braid (R ⊗ S') (S ⊗ R') ◁ (assoc S R' (R ⊗ S') ◁ ((blockStrandFramedToHex S R' R S').hom ▷ assoc (S' ⊗ S) R' R)) ⊗≫
        braid (R ⊗ S') (S ⊗ R') ◁
          ((assocUnit S R' (R ⊗ S')).inv ▷ (hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ⊗≫
        braid (R ⊗ S') (S ⊗ R') ◁
          ((assocCounit (S ⊗ R') R S').inv ▷ (hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ⊗≫
        (cyclicShiftThetaLRest R R' S S').hom ⊗≫ 𝟙 (cyclicShiftMid S S' R R') := by
        bicategory
    _ = 𝟙 (cyclicShiftOpenWord₀Θ R R' S S') ⊗≫
        (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ◁
          (assoc S R' (R ⊗ S') ◁ ((blockStrandOpenAssoc S R' R S').inv ▷ assoc (S' ⊗ S) R' R)) ⊗≫
        (((blockBraidFront R S' S R' ◁ (blockBraidOpenL R S' S R').inv ▷ blockBraidBack R S' S R' ≫ (blockBraidFramedIso R S' S R').inv) ▷
              (assoc S R' (R ⊗ S') ≫ blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R) ≫
            braid (R ⊗ S') (S ⊗ R') ◁ (cyclicShiftFramedLast S S' R R').inv) ≫
          braid (R ⊗ S') (S ⊗ R') ◁ (cyclicShiftFramedLast S S' R R').hom) ⊗≫
        braid (R ⊗ S') (S ⊗ R') ◁ (assoc S R' (R ⊗ S') ◁ ((blockStrandFramedToHex S R' R S').hom ▷ assoc (S' ⊗ S) R' R)) ⊗≫
        braid (R ⊗ S') (S ⊗ R') ◁
          ((assocUnit S R' (R ⊗ S')).inv ▷ (hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ⊗≫
        braid (R ⊗ S') (S ⊗ R') ◁
          ((assocCounit (S ⊗ R') R S').inv ▷ (hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ⊗≫
        (cyclicShiftThetaLRest R R' S S').hom ⊗≫ 𝟙 (cyclicShiftMid S S' R R') := by
        rw [whisker_exchange
          (blockBraidFront R S' S R' ◁ (blockBraidOpenL R S' S R').inv ▷ blockBraidBack R S' S R' ≫ (blockBraidFramedIso R S' S R').inv)
          (cyclicShiftFramedLast S S' R R').inv]
    _ = _ := by
        simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
        bicategory

/-- `X_Θ` after S1.1Θ. -/
def cyclicShiftMiddleΘ₁ (R R' S S' : B) : cyclicShiftOpenWord₀Θ R R' S S' ≅ cyclicShiftOpenWord₅Θ R R' S S' :=
  cyclicShiftMiddleHeadΘ₁ R R' S S' ≪≫ (cyclicShiftThetaRStrand₃ R R' S S').symm ≪≫ cyclicShiftOpen₅Θ R R' S S'

/-- `X_Θ = X_Θ¹`. -/
theorem middleΘ_eq₁ (R R' S S' : B) : cyclicShiftMiddleΘ R R' S S' = cyclicShiftMiddleΘ₁ R R' S S' := by
  rw [middleΘ_eq_chain]
  unfold cyclicShiftThetaStrand₃ cyclicShiftMiddleΘ₁
  rw [← middleΘ_head₁]
  simp only [Iso.trans_assoc]

end BraidedMonoidalBicategory
end Cattrace
