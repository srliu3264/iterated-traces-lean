import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.ClosedGallery.NaturalKappa

/-!
# N1a, part σ: the hand side's phase-B tail `lcrSigmaTail` and phase-C cell `lcrTailC1` are natural in the boxes

`lcrSigmaTail d M N : b ≫ lcrNeck d M N ≅ lcrNeck d N M` (SlotCells.lean l. 116–127) is `s2 ≪⊗≫ cyclicShiftBraid ≪⊗≫ s4` without the prefix
`L•_I ⊙ (C ⊗ C)` and without `s1`; `lcnSigmaTail_natural` is the library's `sigmaLower_natural` (ShadowRearrangementSigmaNatural.lean, node
`lem_shadow_rearrangement_sigma_natural_lower`) with those removed: `s2 = (braidNat (M ⊗ 1) (N ⊗ 1)).symm` by `braidNat_natural_inv`,
`cyclicShiftBraid` and `s4` by `whisker_exchange`, the glue by `bicategory`. `lcrTailC1 d M N` (`(k6)⁻¹` on the suffix, l. 129–137) does not
meet `N`: one `whisker_exchange`. Node `lem_left_composite_hand_natural_box` (N1a), steps "lcrSigmaTail", "lcrTailC1". G1 hand LC, 2026-11-17.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A)

/-- **`lcrSigmaTail` is natural in both boxes**: `b ◁ Φ(α, β) ; σ-tail(M', N') = σ-tail(M, N) ; Φ'(β, α)`. -/
theorem lcnSigmaTail_natural {M M' N N' : A ⟶ A} (α : M ⟶ M') (β : N ⟶ N') :
    braid (A ⊗ (lowerDatum d).dual) (A ⊗ (lowerDatum d).dual) ◁ lcnNeckMap d α β ≫ (lcrSigmaTail d M' N').hom =
      (lcrSigmaTail d M N).hom ≫ lcnNeckMap d β α := by
  calc braid (A ⊗ (lowerDatum d).dual) (A ⊗ (lowerDatum d).dual) ◁ lcnNeckMap d α β ≫ (lcrSigmaTail d M' N').hom
      = 𝟙 _ ⊗≫ ((braid (A ⊗ (lowerDatum d).dual) (A ⊗ (lowerDatum d).dual) ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ×ₘ (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 (lowerDatum d).dual))) ≫ (ShadowDatum.s2 (lowerDatum d) (lowerDatum d) M' N').hom) ▷ (cyclicShift A (lowerDatum d).dual A (lowerDatum d).dual ≫ ((lowerDatum d).ev ⊗ₘ (lowerDatum d).ev) ≫ lunit (unitObj B))) ⊗≫
        ((M' ⊗ₘ 𝟙 (lowerDatum d).dual) ⊗ₘ (N' ⊗ₘ 𝟙 (lowerDatum d).dual)) ◁ ((cyclicShiftBraid A (lowerDatum d).dual A (lowerDatum d).dual).hom ▷ (((lowerDatum d).ev ⊗ₘ (lowerDatum d).ev) ≫ lunit (unitObj B))) ⊗≫
        ((M' ⊗ₘ 𝟙 (lowerDatum d).dual) ⊗ₘ (N' ⊗ₘ 𝟙 (lowerDatum d).dual)) ◁ cyclicShift A (lowerDatum d).dual A (lowerDatum d).dual ◁ (ShadowDatum.s4 (lowerDatum d) (lowerDatum d)).hom := by
        simp only [lcnNeckMap, lcrSigmaTail, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ ((braid (A ⊗ (lowerDatum d).dual) (A ⊗ (lowerDatum d).dual) ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ×ₘ (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 (lowerDatum d).dual))) ≫ (ShadowDatum.s2 (lowerDatum d) (lowerDatum d) M' N').hom) ▷ (cyclicShift A (lowerDatum d).dual A (lowerDatum d).dual ≫ ((lowerDatum d).ev ⊗ₘ (lowerDatum d).ev) ≫ lunit (unitObj B))) ⊗≫
        ((M' ⊗ₘ 𝟙 (lowerDatum d).dual) ⊗ₘ (N' ⊗ₘ 𝟙 (lowerDatum d).dual)) ◁ ((cyclicShiftBraid A (lowerDatum d).dual A (lowerDatum d).dual).hom ▷ (((lowerDatum d).ev ⊗ₘ (lowerDatum d).ev) ≫ lunit (unitObj B))) ⊗≫
        ((M' ⊗ₘ 𝟙 (lowerDatum d).dual) ⊗ₘ (N' ⊗ₘ 𝟙 (lowerDatum d).dual)) ◁ cyclicShift A (lowerDatum d).dual A (lowerDatum d).dual ◁ (ShadowDatum.s4 (lowerDatum d) (lowerDatum d)).hom := by
        bicategory
    _ = 𝟙 _ ⊗≫ (((ShadowDatum.s2 (lowerDatum d) (lowerDatum d) M N).hom ≫ (tensorFun B).map₂ ((tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ×ₘ (tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 (lowerDatum d).dual))) ▷ braid (A ⊗ (lowerDatum d).dual) (A ⊗ (lowerDatum d).dual)) ▷ (cyclicShift A (lowerDatum d).dual A (lowerDatum d).dual ≫ ((lowerDatum d).ev ⊗ₘ (lowerDatum d).ev) ≫ lunit (unitObj B))) ⊗≫
        ((M' ⊗ₘ 𝟙 (lowerDatum d).dual) ⊗ₘ (N' ⊗ₘ 𝟙 (lowerDatum d).dual)) ◁ ((cyclicShiftBraid A (lowerDatum d).dual A (lowerDatum d).dual).hom ▷ (((lowerDatum d).ev ⊗ₘ (lowerDatum d).ev) ≫ lunit (unitObj B))) ⊗≫
        ((M' ⊗ₘ 𝟙 (lowerDatum d).dual) ⊗ₘ (N' ⊗ₘ 𝟙 (lowerDatum d).dual)) ◁ cyclicShift A (lowerDatum d).dual A (lowerDatum d).dual ◁ (ShadowDatum.s4 (lowerDatum d) (lowerDatum d)).hom := by
        simp only [ShadowDatum.s2, Iso.symm_hom]
        rw [braidNat_natural_inv]
    _ = 𝟙 _ ⊗≫ ((ShadowDatum.s2 (lowerDatum d) (lowerDatum d) M N).hom ▷ (cyclicShift A (lowerDatum d).dual A (lowerDatum d).dual ≫ ((lowerDatum d).ev ⊗ₘ (lowerDatum d).ev) ≫ lunit (unitObj B))) ⊗≫
        (((tensorFun B).map₂ ((tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ×ₘ (tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 (lowerDatum d).dual))) ▷ (braid (A ⊗ (lowerDatum d).dual) (A ⊗ (lowerDatum d).dual) ≫ cyclicShift A (lowerDatum d).dual A (lowerDatum d).dual) ≫ ((M' ⊗ₘ 𝟙 (lowerDatum d).dual) ⊗ₘ (N' ⊗ₘ 𝟙 (lowerDatum d).dual)) ◁ (cyclicShiftBraid A (lowerDatum d).dual A (lowerDatum d).dual).hom) ▷ (((lowerDatum d).ev ⊗ₘ (lowerDatum d).ev) ≫ lunit (unitObj B))) ⊗≫
        ((M' ⊗ₘ 𝟙 (lowerDatum d).dual) ⊗ₘ (N' ⊗ₘ 𝟙 (lowerDatum d).dual)) ◁ cyclicShift A (lowerDatum d).dual A (lowerDatum d).dual ◁ (ShadowDatum.s4 (lowerDatum d) (lowerDatum d)).hom := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((ShadowDatum.s2 (lowerDatum d) (lowerDatum d) M N).hom ▷ (cyclicShift A (lowerDatum d).dual A (lowerDatum d).dual ≫ ((lowerDatum d).ev ⊗ₘ (lowerDatum d).ev) ≫ lunit (unitObj B))) ⊗≫
        ((((M ⊗ₘ 𝟙 (lowerDatum d).dual) ⊗ₘ (N ⊗ₘ 𝟙 (lowerDatum d).dual)) ◁ (cyclicShiftBraid A (lowerDatum d).dual A (lowerDatum d).dual).hom ≫ (tensorFun B).map₂ ((tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ×ₘ (tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 (lowerDatum d).dual))) ▷ (cyclicShift A (lowerDatum d).dual A (lowerDatum d).dual ≫ braid ((lowerDatum d).dual ⊗ A) ((lowerDatum d).dual ⊗ A))) ▷ (((lowerDatum d).ev ⊗ₘ (lowerDatum d).ev) ≫ lunit (unitObj B))) ⊗≫
        ((M' ⊗ₘ 𝟙 (lowerDatum d).dual) ⊗ₘ (N' ⊗ₘ 𝟙 (lowerDatum d).dual)) ◁ cyclicShift A (lowerDatum d).dual A (lowerDatum d).dual ◁ (ShadowDatum.s4 (lowerDatum d) (lowerDatum d)).hom := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((ShadowDatum.s2 (lowerDatum d) (lowerDatum d) M N).hom ▷ (cyclicShift A (lowerDatum d).dual A (lowerDatum d).dual ≫ ((lowerDatum d).ev ⊗ₘ (lowerDatum d).ev) ≫ lunit (unitObj B))) ⊗≫
        ((M ⊗ₘ 𝟙 (lowerDatum d).dual) ⊗ₘ (N ⊗ₘ 𝟙 (lowerDatum d).dual)) ◁ ((cyclicShiftBraid A (lowerDatum d).dual A (lowerDatum d).dual).hom ▷ (((lowerDatum d).ev ⊗ₘ (lowerDatum d).ev) ≫ lunit (unitObj B))) ⊗≫
        ((tensorFun B).map₂ ((tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ×ₘ (tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 (lowerDatum d).dual))) ▷ (cyclicShift A (lowerDatum d).dual A (lowerDatum d).dual ≫ braid ((lowerDatum d).dual ⊗ A) ((lowerDatum d).dual ⊗ A) ≫ ((lowerDatum d).ev ⊗ₘ (lowerDatum d).ev) ≫ lunit (unitObj B)) ≫ ((M' ⊗ₘ 𝟙 (lowerDatum d).dual) ⊗ₘ (N' ⊗ₘ 𝟙 (lowerDatum d).dual)) ◁ (cyclicShift A (lowerDatum d).dual A (lowerDatum d).dual ◁ (ShadowDatum.s4 (lowerDatum d) (lowerDatum d)).hom)) := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((ShadowDatum.s2 (lowerDatum d) (lowerDatum d) M N).hom ▷ (cyclicShift A (lowerDatum d).dual A (lowerDatum d).dual ≫ ((lowerDatum d).ev ⊗ₘ (lowerDatum d).ev) ≫ lunit (unitObj B))) ⊗≫
        ((M ⊗ₘ 𝟙 (lowerDatum d).dual) ⊗ₘ (N ⊗ₘ 𝟙 (lowerDatum d).dual)) ◁ ((cyclicShiftBraid A (lowerDatum d).dual A (lowerDatum d).dual).hom ▷ (((lowerDatum d).ev ⊗ₘ (lowerDatum d).ev) ≫ lunit (unitObj B))) ⊗≫
        (((M ⊗ₘ 𝟙 (lowerDatum d).dual) ⊗ₘ (N ⊗ₘ 𝟙 (lowerDatum d).dual)) ◁ (cyclicShift A (lowerDatum d).dual A (lowerDatum d).dual ◁ (ShadowDatum.s4 (lowerDatum d) (lowerDatum d)).hom) ≫ (tensorFun B).map₂ ((tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ×ₘ (tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 (lowerDatum d).dual))) ▷ (cyclicShift A (lowerDatum d).dual A (lowerDatum d).dual ≫ ((lowerDatum d).ev ⊗ₘ (lowerDatum d).ev) ≫ lunit (unitObj B))) := by
        rw [← whisker_exchange]
    _ = (lcrSigmaTail d M N).hom ≫ lcnNeckMap d β α := by
        simp only [lcnNeckMap, lcrSigmaTail, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
          whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory



/-- `β` placed on `lcrW0 d N M` at its box `N` (the second letter `((U ⊗ N) ⊗ U)`). -/
def lcnW0MapFst {N N' : A ⟶ A} (β : N ⟶ N') (M : A ⟶ A) : lcrW0 d N M ⟶ lcrW0 d N' M :=
  assocInv (A ⊗ (lowerDatum d).dual) A (lowerDatum d).dual ◁
    ((tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ (lowerDatum d).dual)) ×ₘ β) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷
      ((assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫
        (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))

/-- **`lcrTailC1` (`(k6)⁻¹` on the suffix) is natural in the box `N`** of its suffix: `k6` does not meet `N`; one `whisker_exchange`. -/
theorem lcnTailC1_natural (M : A ⟶ A) {N N' : A ⟶ A} (β : N ⟶ N') :
    ((lowerDatum d).coev ⊗ₘ 𝟙 (A ⊗ (lowerDatum d).dual)) ◁ lcnW0MapFst d β M ≫ (lcrTailC1 d M N').hom =
      (lcrTailC1 d M N).hom ≫
        assocInv (unitObj B) A (lowerDatum d).dual ◁ ((((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ (lowerDatum d).dual)) ×ₘ β) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ ((assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))) := by
  calc ((lowerDatum d).coev ⊗ₘ 𝟙 (A ⊗ (lowerDatum d).dual)) ◁ lcnW0MapFst d β M ≫ (lcrTailC1 d M N').hom
      = 𝟙 _ ⊗≫ ((((lowerDatum d).coev ⊗ₘ 𝟙 (A ⊗ (lowerDatum d).dual)) ≫ assocInv (A ⊗ (lowerDatum d).dual) A (lowerDatum d).dual) ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ (lowerDatum d).dual)) ×ₘ β) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ ((assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)) ≫
          (ShadowDatum.k6 (lowerDatum d) (lowerDatum d)).inv ▷ (((𝟙 (A ⊗ (lowerDatum d).dual) ⊗ₘ N') ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))) ⊗≫ 𝟙 _ := by
        simp only [lcrTailC1, lcnW0MapFst, bicategoricalIsoComp, Iso.symm_hom, Iso.trans_inv, Iso.refl_inv, whiskerRightIso_inv]
        bicategory
    _ = 𝟙 _ ⊗≫ ((ShadowDatum.k6 (lowerDatum d) (lowerDatum d)).inv ▷ (((𝟙 (A ⊗ (lowerDatum d).dual) ⊗ₘ N) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)) ≫
          (assocInv (unitObj B) A (lowerDatum d).dual ≫ (((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual)) ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ (lowerDatum d).dual)) ×ₘ β) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ ((assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = (lcrTailC1 d M N).hom ≫
        assocInv (unitObj B) A (lowerDatum d).dual ◁ ((((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ (lowerDatum d).dual)) ×ₘ β) ×ₘ 𝟙 (𝟙 (lowerDatum d).dual)) ▷ ((assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))) := by
        simp only [lcrTailC1, bicategoricalIsoComp, Iso.symm_hom, Iso.trans_inv, Iso.refl_inv, whiskerRightIso_inv]
        bicategory

end TwoDualizableData

end Cattrace
