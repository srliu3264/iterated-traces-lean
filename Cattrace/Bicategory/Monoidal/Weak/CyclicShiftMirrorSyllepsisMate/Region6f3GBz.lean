import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3f1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3PBz
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotMateKit
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPastingLeft
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate

/-!
# Region 6f₃GBzᵐ: slide_Wᵐ's tail in units form (brick GBᵐ, sub-brick GB-Wᵐ)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of RB's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3GBz` (md5 046e9be4). `cyclicShiftMirrorSlideWHexTail` (Region6f3f1ᵐ) is the slide of `S`
(first slot) across the three letters of `S ⊗ hexRTgt S' R R'` and `S ⊗ a•_{R,R',S'}`: the fusion, `S ⊗ hexR⁻¹`, the unfusion `S ⊗ (hexRSrc ⊙ a•)`, `S ⊗ μ_Wᵐ`.
In units form it is: the fusion of the three letters into `S ⊗ hexRTgt S' R R'`, `(S ⊗ hexR S' R R')⁻¹`, the unfusion into `(S ⊗ a_{S',R,R'}) ⊙ (S ⊗ b_{S',Wᵐ}) ⊙ (S ⊗ a_{R,R',S'})`,
the unit `whiskerLeftEquivCounit S (assocUnit R R' S').symm` on the last letter and `S ⊗ a•_{R,R',S'}`, then the fusion of the first two letters.

Where RB reads the letter through the right-slot tensorator kit (`− ⊗ S`), the mirror's slot is `S ⊗ −`: `μ_Wᵐ` as the (V4) mate
`varTgtLast (assocUnit R R' S') (α_ …).symm` (`slideWLetterMirror_eq_varTgtLast`, Region6f3PBzᵐ) lifted by the LEFT-slot kit (`tensorLeft_map₂_varTgtLast`,
`tensorLeft_map₂_associator_inv`); then the coherence glue unfolded, the fusions cancelled, one `whisker_exchange` (the fusion of the first two letters passes the
unit) and coherence.
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(GB-Wᵐ)** `cyclicShiftMirrorSlideWHexTail` in units form (the mirror of RB's `slideWHexTail_eq_units`). -/
theorem slideWHexTailMirror_eq_units (R R' S S' : B) :
    cyclicShiftMirrorSlideWHexTail R R' S S' =
      Iso.refl _ ≪⊗≫
        whiskerRightIso (tensorLeftComp₃ S (braid S' R ⊗ₘ 𝟙 R') (assoc R S' R') (𝟙 R ⊗ₘ braid S' R') ≪≫
            (tlWhisk S (hexR S' R R')).symm ≪≫ (tensorLeftComp₃ S (assoc S' R R') (braid S' (R ⊗ R')) (assoc R R' S')).symm)
          (𝟙 S ⊗ₘ assocInv R R' S') ≪⊗≫
        whiskerLeftIso ((𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ braid S' (R ⊗ R'))) (whiskerLeftEquivCounit S (assocUnit R R' S').symm) ≪⊗≫
        tensorLeftComp S (assoc S' R R') (braid S' (R ⊗ R')) ≪⊗≫
        Iso.refl _ := by
  unfold cyclicShiftMirrorSlideWHexTail
  rw [slideWLetterMirror_eq_varTgtLast, whiskerLeftEquivCounit_symm_eq]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, tlWhisk,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, varTgtLast]
  rw [tensorLeft_map₂_varTgtLast, tensorLeft_map₂_associator_inv]
  simp only [hexRSrc, tensorLeftComp₃, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.right_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, Category.id_comp, Category.comp_id, Category.assoc, comp_whiskerRight,
    Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, id_whiskerRight]
  calc _ = 𝟙 (((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R'))) ≫ (𝟙 S ⊗ₘ assocInv R R' S')) ⊗≫ ((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ◁ (tensorLeftComp S (assoc R S' R') (𝟙 R ⊗ₘ braid S' R')).hom) ▷ (𝟙 S ⊗ₘ assocInv R R' S') ⊗≫ (tensorLeftComp S (braid S' R ⊗ₘ 𝟙 R') (assoc R S' R' ≫ (𝟙 R ⊗ₘ braid S' R'))).hom ▷ (𝟙 S ⊗ₘ assocInv R R' S') ⊗≫ (tensorFun B).map₂ (𝟙 (𝟙 S) ×ₘ (hexR S' R R').inv) ▷ (𝟙 S ⊗ₘ assocInv R R' S') ⊗≫ (tensorLeftComp S (assoc S' R R') (braid S' (R ⊗ R') ≫ assoc R R' S')).inv ▷ (𝟙 S ⊗ₘ assocInv R R' S') ⊗≫ ((𝟙 S ⊗ₘ assoc S' R R') ◁ (tensorLeftComp S (braid S' (R ⊗ R')) (assoc R R' S')).inv) ▷ (𝟙 S ⊗ₘ assocInv R R' S') ⊗≫
        ((tensorLeftComp S (assoc S' R R') (braid S' (R ⊗ R'))).hom ▷ ((𝟙 S ⊗ₘ assoc R R' S') ≫ (𝟙 S ⊗ₘ assocInv R R' S')) ≫ (𝟙 S ⊗ₘ (assoc S' R R' ≫ braid S' (R ⊗ R'))) ◁ (whiskerLeftEquivUnit S (assocUnit R R' S')).inv) ⊗≫ 𝟙 (𝟙 S ⊗ₘ (assoc S' R R' ≫ braid S' (R ⊗ R'))) := by
        bicategory
    _ = 𝟙 (((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R'))) ≫ (𝟙 S ⊗ₘ assocInv R R' S')) ⊗≫ ((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ◁ (tensorLeftComp S (assoc R S' R') (𝟙 R ⊗ₘ braid S' R')).hom) ▷ (𝟙 S ⊗ₘ assocInv R R' S') ⊗≫ (tensorLeftComp S (braid S' R ⊗ₘ 𝟙 R') (assoc R S' R' ≫ (𝟙 R ⊗ₘ braid S' R'))).hom ▷ (𝟙 S ⊗ₘ assocInv R R' S') ⊗≫ (tensorFun B).map₂ (𝟙 (𝟙 S) ×ₘ (hexR S' R R').inv) ▷ (𝟙 S ⊗ₘ assocInv R R' S') ⊗≫ (tensorLeftComp S (assoc S' R R') (braid S' (R ⊗ R') ≫ assoc R R' S')).inv ▷ (𝟙 S ⊗ₘ assocInv R R' S') ⊗≫ ((𝟙 S ⊗ₘ assoc S' R R') ◁ (tensorLeftComp S (braid S' (R ⊗ R')) (assoc R R' S')).inv) ▷ (𝟙 S ⊗ₘ assocInv R R' S') ⊗≫
        (((𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ braid S' (R ⊗ R'))) ◁ (whiskerLeftEquivUnit S (assocUnit R R' S')).inv ≫ (tensorLeftComp S (assoc S' R R') (braid S' (R ⊗ R'))).hom ▷ 𝟙 (S ⊗ ((R ⊗ R') ⊗ S'))) ⊗≫ 𝟙 (𝟙 S ⊗ₘ (assoc S' R R' ≫ braid S' (R ⊗ R'))) := by
        rw [← whisker_exchange]
    _ = _ := by
        bicategory

end BraidedMonoidalBicategory
end Cattrace
