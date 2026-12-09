import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3e
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotMateKit2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPasting
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate

/-!
# Region 6f₃PBzᵐ: slide_Wᵐ's letter preparation in units form (brick PBᵐ, sub-brick PB-Wᵐ)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of RB's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3PBz` (md5 2a0ec5c5). `cyclicShiftMirrorSlideWPrep` (Region6f3eᵐ) turns the two
letters `a_{S',R,R'} ⊗ S`, `b_{S',Wᵐ} ⊗ S` into `(hexRTgt S' R R' ⊗ S) ⊙ (a•_{R,R',S'} ⊗ S)`: the fusion, `μ_Wᵐ⁻¹ ⊗ S` (`cyclicShiftMirrorSlideWLetter`
inverted), the unfusion, `hexR S' R R' ⊗ S`. In units form it is: the whiskered unit `(whiskerRightEquivCounit (assocUnit R R' S').symm S)⁻¹` after the
two letters, then the fusion `tensorRightComp₃ … S` of the three letters into `hexRSrc S' R R' ⊗ S` and `trWhisk (hexR S' R R') S`.

Where RB's proof reads the letter through SU2's left-slot tensorator kit (`map₂_id_prod_*_weak`), the mirror reads `μ_Wᵐ` as the (V4) mate
`varTgtLast (assocUnit R R' S') (α_ …).symm` (`slideWLetterMirror_eq_varTgtLast`) and lifts it to the slot `− ⊗ S` by the right-slot kit
(`tensorRight_map₂_varSrcLast`, `tensorRight_map₂_associator`); then one `whisker_exchange` (the unit insertion passes the fusion) and the
cancellation of the fusion with its inverse.
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `μ_Wᵐ = cyclicShiftMirrorSlideWLetter` is the (V4) mate along `a_{R,R',S'} ⊣ a•_{R,R',S'}` of the associator `hexRSrc S' R R' ≅ (a_{S',R,R'} ⊙ b_{S',Wᵐ}) ⊙ a_{R,R',S'}`
(coherence). -/
theorem slideWLetterMirror_eq_varTgtLast (R R' S' : B) :
    cyclicShiftMirrorSlideWLetter R R' S' =
      varTgtLast (assocUnit R R' S') (α_ (assoc S' R R') (braid S' (R ⊗ R')) (assoc R R' S')).symm := by
  ext
  simp only [cyclicShiftMirrorSlideWLetter, varTgtLast, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- **(PB-Wᵐ)** `cyclicShiftMirrorSlideWPrep` in units form: `(whiskerRightEquivCounit (assocUnit R R' S').symm S)⁻¹` after the two letters, then the fusion
`tensorRightComp₃ … S` of the three letters `a_{S',R,R'} ⊗ S`, `b_{S',Wᵐ} ⊗ S`, `a_{R,R',S'} ⊗ S` into `hexRSrc S' R R' ⊗ S` and `trWhisk (hexR S' R R') S`
(the mirror of RB's `slideWPrep_eq_units`). -/
theorem slideWPrepMirror_eq_units (R R' S S' : B) :
    cyclicShiftMirrorSlideWPrep R R' S S' =
      Iso.refl _ ≪⊗≫
        whiskerLeftIso ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S))
          (whiskerRightEquivCounit (assocUnit R R' S').symm S).symm ≪⊗≫
        whiskerRightIso (tensorRightComp₃ (assoc S' R R') (braid S' (R ⊗ R')) (assoc R R' S') S ≪≫ trWhisk (hexR S' R R') S)
          (assocInv R R' S' ⊗ₘ 𝟙 S) ≪⊗≫
        Iso.refl _ := by
  unfold cyclicShiftMirrorSlideWPrep cyclicShiftMirrorSlideWPrep₀
  rw [slideWLetterMirror_eq_varTgtLast, whiskerRightEquivCounit_symm_eq]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, trWhisk, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, varTgtLast, Category.assoc]
  rw [tensorRight_map₂_varSrcLast, tensorRight_map₂_associator]
  simp only [tensorRightComp₃, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc, comp_whiskerRight, Iso.hom_inv_id_assoc]
  calc _ = 𝟙 ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S)) ⊗≫ ((tensorRightComp (assoc S' R R') (braid S' (R ⊗ R')) S).hom ▷ 𝟙 (((R ⊗ R') ⊗ S') ⊗ S) ≫ ((assoc S' R R' ≫ braid S' (R ⊗ R')) ⊗ₘ 𝟙 S) ◁ (whiskerRightEquivUnit (assocUnit R R' S') S).hom) ⊗≫
        (tensorRightComp (assoc S' R R') (braid S' (R ⊗ R')) S).inv ▷ ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) ⊗≫ ((assoc S' R R' ⊗ₘ 𝟙 S) ◁ (tensorRightComp (braid S' (R ⊗ R')) (assoc R R' S') S).hom) ▷ (assocInv R R' S' ⊗ₘ 𝟙 S) ⊗≫ (tensorRightComp (assoc S' R R') (braid S' (R ⊗ R') ≫ assoc R R' S') S).hom ▷ (assocInv R R' S' ⊗ₘ 𝟙 S) ⊗≫ (tensorFun B).map₂ ((hexR S' R R').hom ×ₘ 𝟙 (𝟙 S)) ▷ (assocInv R R' S' ⊗ₘ 𝟙 S) ⊗≫ 𝟙 ((hexRTgt S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) := by
        bicategory
    _ = 𝟙 ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S)) ⊗≫ (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S)) ◁ (whiskerRightEquivUnit (assocUnit R R' S') S).hom ≫ (tensorRightComp (assoc S' R R') (braid S' (R ⊗ R')) S).hom ▷ ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S))) ⊗≫
        (tensorRightComp (assoc S' R R') (braid S' (R ⊗ R')) S).inv ▷ ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) ⊗≫ ((assoc S' R R' ⊗ₘ 𝟙 S) ◁ (tensorRightComp (braid S' (R ⊗ R')) (assoc R R' S') S).hom) ▷ (assocInv R R' S' ⊗ₘ 𝟙 S) ⊗≫ (tensorRightComp (assoc S' R R') (braid S' (R ⊗ R') ≫ assoc R R' S') S).hom ▷ (assocInv R R' S' ⊗ₘ 𝟙 S) ⊗≫ (tensorFun B).map₂ ((hexR S' R R').hom ×ₘ 𝟙 (𝟙 S)) ▷ (assocInv R R' S' ⊗ₘ 𝟙 S) ⊗≫ 𝟙 ((hexRTgt S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) := by
        rw [← whisker_exchange]
    _ = 𝟙 ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S)) ⊗≫ (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S)) ◁ (whiskerRightEquivUnit (assocUnit R R' S') S).hom ≫ (tensorRightComp (assoc S' R R') (braid S' (R ⊗ R')) S).hom ▷ ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) ≫ (tensorRightComp (assoc S' R R') (braid S' (R ⊗ R')) S).inv ▷ ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S))) ⊗≫ ((assoc S' R R' ⊗ₘ 𝟙 S) ◁ (tensorRightComp (braid S' (R ⊗ R')) (assoc R R' S') S).hom) ▷ (assocInv R R' S' ⊗ₘ 𝟙 S) ⊗≫ (tensorRightComp (assoc S' R R') (braid S' (R ⊗ R') ≫ assoc R R' S') S).hom ▷ (assocInv R R' S' ⊗ₘ 𝟙 S) ⊗≫ (tensorFun B).map₂ ((hexR S' R R').hom ×ₘ 𝟙 (𝟙 S)) ▷ (assocInv R R' S' ⊗ₘ 𝟙 S) ⊗≫ 𝟙 ((hexRTgt S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) := by
        bicategory
    _ = _ := by
        rw [hom_inv_whiskerRight, Category.comp_id]
        bicategory

end BraidedMonoidalBicategory
end Cattrace
