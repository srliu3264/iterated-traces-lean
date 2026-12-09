import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT3
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f2e

/-!
# Region 6f, Θ-half, Stage 1, move S1.3Θ — the hexagon of `P'`'s opening cancels

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; CS's DESIGN57.md §7.5.D', the Θ-half; the role-swap of CS's
Region6f2d, with CS's S1.5 shape). In `cyclicShiftMiddleHeadΘ₂` the P'-re-closing `a ◁ blockStrandOpenAssoc⁻¹ ▷ a` is immediately followed by the
B6 block, whose first cell is `a ◁ blockStrandFramedToHex ▷ a`; with `blockStrandOpenAssoc = blockStrandFramedToHalf ≪≫ blockStrandHalfToWord`
(`blockStrandOpenAssoc_eq`, Region6f2e) and `blockStrandFramedToHalf = blockStrandFramedToHex ≪≫ blockStrandHexToHalf` (`blockStrandFramedToHalf_eq_hex`,
Region6eB5), the pair `ToHex⁻¹ ; ToHex` is adjacent and cancels — no interchange (unlike CS's S1.3, because S1.2Θ left the two P'-cells adjacent).

* `cyclicShiftMiddleHeadΘ₃ : Word₀Θ ≅ Mid` — `P'` re-closed only through `(blockStrandHexToHalf ≪≫ blockStrandHalfToWord)⁻¹` (its second stage, in
  the frame), then B6's two units `η⁻¹_(S,R',Z)`, `ε⁻¹_(Q,R,S')`, then the f'-cells and the rest as in `cyclicShiftMiddleHeadΘ₂`;
* `middleΘ_head₃ : cyclicShiftMiddleHeadΘ₂ = cyclicShiftMiddleHeadΘ₃` (the two splits, one cancellation, coherence);
* `cyclicShiftMiddleΘ₃ := cyclicShiftMiddleHeadΘ₃ ≪≫ (Θ_R'³₃)⁻¹ ≪≫ O₅Θ`, `middleΘ_eq₃ : cyclicShiftMiddleΘ₂ = cyclicShiftMiddleΘ₃`.

Mirror (BB): the same move on the mirror middle.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The head after S1.3Θ: `P'` re-closed only through its second stage inverted, B6's two units, the f'-cells, the rest. -/
def cyclicShiftMiddleHeadΘ₃ (R R' S S' : B) :
    cyclicShiftOpenWord₀Θ R R' S S' ≅ cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R')
      (whiskerLeftIso (assoc S R' (R ⊗ S'))
        (whiskerRightIso (blockStrandHexToHalf S R' R S' ≪≫ blockStrandHalfToWord S R' R S').symm (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R')
        (whiskerRightIso (assocUnit S R' (R ⊗ S')).symm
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
/-- S1.3Θ: `blockStrandFramedToHex⁻¹ ; blockStrandFramedToHex` cancel (adjacent after S1.2Θ). -/
theorem middleΘ_head₃ (R R' S S' : B) : cyclicShiftMiddleHeadΘ₂ R R' S S' = cyclicShiftMiddleHeadΘ₃ R R' S S' := by
  have hcancel : (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ◁ (assoc S R' (R ⊗ S') ◁ ((blockStrandFramedToHex S R' R S').inv ▷ assoc (S' ⊗ S) R' R)) ≫
      (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ◁ (assoc S R' (R ⊗ S') ◁ ((blockStrandFramedToHex S R' R S').hom ▷ assoc (S' ⊗ S) R' R)) = 𝟙 _ := by
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id, whiskerLeft_id]
  unfold cyclicShiftMiddleHeadΘ₂ cyclicShiftMiddleHeadΘ₃
  rw [blockStrandOpenAssoc_eq, blockStrandFramedToHalf_eq_hex]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 (cyclicShiftOpenWord₀Θ R R' S S') ⊗≫
        (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ◁ (assoc S R' (R ⊗ S') ◁ ((((blockStrandHalfToWord S R' R S').inv ≫ (blockStrandHexToHalf S R' R S').inv)) ▷ assoc (S' ⊗ S) R' R)) ⊗≫
        ((blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ◁ (assoc S R' (R ⊗ S') ◁ ((blockStrandFramedToHex S R' R S').inv ▷ assoc (S' ⊗ S) R' R)) ≫
          (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ◁ (assoc S R' (R ⊗ S') ◁ ((blockStrandFramedToHex S R' R S').hom ▷ assoc (S' ⊗ S) R' R))) ⊗≫
        (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ◁ ((assocUnit S R' (R ⊗ S')).inv ▷ (hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ⊗≫
        (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ◁ ((assocCounit (S ⊗ R') R S').inv ▷ (hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ⊗≫
        (blockBraidFront R S' S R' ◁ ((blockBraidHalfLToWordL R S' S R').inv ▷ blockBraidBack R S' S R')) ▷ (assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ⊗≫
        ((blockBraidFrontHalfLHead R R' S S').hom ▷ (hexSTgt R S' (S ⊗ R') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫
          assocInv (S ⊗ R') R S')) ▷ (assoc (S ⊗ R') R S' ≫ hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ⊗≫
        ((assoc R S' (S ⊗ R') ≫ hexSTgt R S' (S ⊗ R')) ◁ (blockBraidHalfLBackTail R R' S S').hom) ▷ (assoc (S ⊗ R') R S' ≫ hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ⊗≫
        (cyclicShiftThetaLRest₂ R R' S S').hom ⊗≫ 𝟙 (cyclicShiftMid S S' R R') := by
        bicategory
    _ = _ := by
        rw [hcancel]
        bicategory

/-- `X_Θ` after S1.3Θ. -/
def cyclicShiftMiddleΘ₃ (R R' S S' : B) : cyclicShiftOpenWord₀Θ R R' S S' ≅ cyclicShiftOpenWord₅Θ R R' S S' :=
  cyclicShiftMiddleHeadΘ₃ R R' S S' ≪≫ (cyclicShiftThetaRStrand₃ R R' S S').symm ≪≫ cyclicShiftOpen₅Θ R R' S S'

/-- `X_Θ² = X_Θ³`. -/
theorem middleΘ_eq₃ (R R' S S' : B) : cyclicShiftMiddleΘ₂ R R' S S' = cyclicShiftMiddleΘ₃ R R' S S' := by
  unfold cyclicShiftMiddleΘ₂ cyclicShiftMiddleΘ₃
  rw [middleΘ_head₃]

end BraidedMonoidalBicategory
end Cattrace
