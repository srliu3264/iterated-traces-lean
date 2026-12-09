import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailAsmDefs
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailCellsAtoms3
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailCellsAtoms4

/-! # `XiCoreL_S1Id_TailCells`: the two segment cells compose to the braid-word cell whiskered by the sink (G2 worker ad5f)

`xcLS1_tCell ≪≫ xcLS1_uCell = α⁻¹ ≪≫ xcLS1_tail_Ψ ▷ ((F ⊗ₘ 𝟙) ≫ lunit) ≪≫ α`: the middle of the composite is
`(transport HWZ)⁻¹ ≫ s.hom F ◁ [(eraseNat HWZ)⁻¹ ≫ ε_s ◁ (rebr ≫ rebr) ≫ eraseNat HWPi] ≫ transport HWPi` between `tSinkT⁻¹`/`tSinkT`
and `tAInMerge`/`tAInMerge⁻¹`, which cancel; (F) `xcLS1_firedErase` turns the bracket into `(cellH d 𝟙).hom ▷ ε_t`, (L) `xcLS1_ladder`
turns `s.hom F ◁ (cellH d 𝟙).hom` conjugated by the transports into `(cellH d (A ⊗ d.dual)).hom ▷ t.hom F`; the remaining `tSinkT`
pair and the `rebr`s give `Ψ` with the sink `(F ⊗ₘ 𝟙) ≫ lunit` whiskered on the right. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false

noncomputable section

section Generic
variable {a₀ p q r i₁ i₂ i₃ q' : B}

omit [SymmetricMonoidalBicategory B] in
/-- **The cells glue over abstract atoms**: the shape of `xcLS1_tCell ≪≫ xcLS1_uCell` with the sink's forms `sT`, `sS`, the transports
`nZ`, `nPi`, the unit removals `eZn`, `ePin`, the bookkeeping `r₁`, `r₂`, `re₁`, `re₂`, `mrg`; (F) is `hF`, (L) is `hL`. The composite is the
braid-word cell `r₁ ≪≫ I ◁ c₁ ≪≫ r₂` whiskered by the sink `K`. -/
private theorem xcLS1_tailC_core (W W' : a₀ ⟶ p) (a : p ⟶ q) (K : q ⟶ r) (I : a₀ ⟶ i₁) (Hσ HPiσ : i₁ ⟶ q) (hT : q ⟶ q') (εT : q' ⟶ r)
    (hS : i₁ ⟶ i₂) (HZI HPiI : i₂ ⟶ q') (εS : i₂ ⟶ i₃) (eZ ePi W45 : i₃ ⟶ r) (M : i₁ ⟶ i₃) (M' : a₀ ⟶ i₃)
    (r₁ : W ≫ a ≅ I ≫ Hσ) (sT : hT ≫ εT ≅ K) (nZ : hS ≫ HZI ≅ Hσ ≫ hT) (eZn : εS ≫ eZ ≅ HZI ≫ εT) (sS : hS ≫ εS ≅ M)
    (re₁ : eZ ≅ W45) (mrg : I ≫ M ≅ M') (re₂ : W45 ≅ ePi) (ePin : εS ≫ ePi ≅ HPiI ≫ εT) (nPi : hS ≫ HPiI ≅ HPiσ ≫ hT)
    (r₂ : I ≫ HPiσ ≅ W' ≫ a) (c₀ : HZI ≅ HPiI) (c₁ : Hσ ≅ HPiσ) (re : eZ ≅ ePi)
    (hre : re₁ ≪≫ re₂ = re)
    (hF : εS ◁ re.hom ≫ ePin.hom = eZn.hom ≫ c₀.hom ▷ εT)
    (hL : hS ◁ c₀.hom ≫ nPi.hom = nZ.hom ≫ c₁.hom ▷ hT) :
    ((α_ _ _ _).symm ≪≫ whiskerRightIso r₁ K ≪≫ whiskerLeftIso (I ≫ Hσ) sT.symm ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso I ((α_ _ _ _).symm ≪≫ whiskerRightIso nZ.symm εT ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso hS eZn.symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso sS eZ ≪≫ whiskerLeftIso M re₁) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso mrg W45) ≪≫
      (whiskerRightIso mrg.symm W45 ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso I (whiskerLeftIso M re₂ ≪≫ whiskerRightIso sS.symm ePi ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso hS ePin ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso nPi εT ≪≫ α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerLeftIso (I ≫ HPiσ) sT ≪≫ whiskerRightIso r₂ K ≪≫ α_ _ _ _) =
    (α_ _ _ _).symm ≪≫ whiskerRightIso (r₁ ≪≫ whiskerLeftIso I c₁ ≪≫ r₂) K ≪≫ α_ _ _ _ := by
  have hre' : re₁.hom ≫ re₂.hom = re.hom := by rw [← hre]; rfl
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  calc _ = 𝟙 (W ≫ a ≫ K) ⊗≫ r₁.hom ▷ K ⊗≫ (I ≫ Hσ) ◁ sT.inv ⊗≫ I ◁ (nZ.inv ▷ εT) ⊗≫ (I ≫ hS) ◁ eZn.inv ⊗≫
          I ◁ (sS.hom ▷ eZ ≫ M ◁ re₁.hom) ⊗≫ (mrg.hom ▷ W45 ≫ mrg.inv ▷ W45) ⊗≫ I ◁ (M ◁ re₂.hom ≫ sS.inv ▷ ePi) ⊗≫
          (I ≫ hS) ◁ ePin.hom ⊗≫ I ◁ (nPi.hom ▷ εT) ⊗≫ (I ≫ HPiσ) ◁ sT.hom ⊗≫ r₂.hom ▷ K ⊗≫ 𝟙 (W' ≫ a ≫ K) := by
        bicategory
    _ = 𝟙 (W ≫ a ≫ K) ⊗≫ r₁.hom ▷ K ⊗≫ (I ≫ Hσ) ◁ sT.inv ⊗≫ I ◁ (nZ.inv ▷ εT) ⊗≫ (I ≫ hS) ◁ eZn.inv ⊗≫
          I ◁ (sS.hom ▷ eZ ≫ M ◁ (re₁.hom ≫ re₂.hom) ≫ sS.inv ▷ ePi) ⊗≫
          (I ≫ hS) ◁ ePin.hom ⊗≫ I ◁ (nPi.hom ▷ εT) ⊗≫ (I ≫ HPiσ) ◁ sT.hom ⊗≫ r₂.hom ▷ K ⊗≫ 𝟙 (W' ≫ a ≫ K) := by
        rw [hom_inv_whiskerRight]
        bicategory
    _ = 𝟙 (W ≫ a ≫ K) ⊗≫ r₁.hom ▷ K ⊗≫ (I ≫ Hσ) ◁ sT.inv ⊗≫ I ◁ (nZ.inv ▷ εT) ⊗≫
          (I ≫ hS) ◁ (eZn.inv ≫ εS ◁ re.hom ≫ ePin.hom) ⊗≫ I ◁ (nPi.hom ▷ εT) ⊗≫ (I ≫ HPiσ) ◁ sT.hom ⊗≫ r₂.hom ▷ K ⊗≫
          𝟙 (W' ≫ a ≫ K) := by
        rw [hre', ← whisker_exchange_assoc, hom_inv_whiskerRight, Category.comp_id]
        bicategory
    _ = 𝟙 (W ≫ a ≫ K) ⊗≫ r₁.hom ▷ K ⊗≫ (I ≫ Hσ) ◁ sT.inv ⊗≫ I ◁ ((nZ.inv ≫ hS ◁ c₀.hom ≫ nPi.hom) ▷ εT) ⊗≫
          (I ≫ HPiσ) ◁ sT.hom ⊗≫ r₂.hom ▷ K ⊗≫ 𝟙 (W' ≫ a ≫ K) := by
        rw [hF, Iso.inv_hom_id_assoc]
        bicategory
    _ = 𝟙 (W ≫ a ≫ K) ⊗≫ r₁.hom ▷ K ⊗≫
          ((I ≫ Hσ) ◁ sT.inv ≫ (I ◁ c₁.hom) ▷ (hT ≫ εT) ≫ (I ≫ HPiσ) ◁ sT.hom) ⊗≫ r₂.hom ▷ K ⊗≫ 𝟙 (W' ≫ a ≫ K) := by
        rw [hL, Iso.inv_hom_id_assoc]
        bicategory
    _ = _ := by
        rw [whisker_exchange_assoc, whiskerLeft_inv_hom, Category.comp_id]
        bicategory

end Generic

/-- **(T) and (U) compose to the braid-word cell `xcLS1_tail_Ψ` whiskered by the sink.** Source: a652's Transport design
(`XiCoreL_S1Transport.Defs`: `xcLS1_tCell`, `xcLS1_uCell`), (F) `xcLS1_firedErase`, (L) `xcLS1_ladder`.
Proof. Unfold `xcLS1_tCell`, `xcLS1_uCell` and write both sides as `.hom`s (`Iso.ext`; `simp only [Iso.trans_hom, whiskerLeftIso_hom,
whiskerRightIso_hom, Iso.symm_hom, Category.assoc]`). With `s, t` the ends of `xcLS1_HWZ d` and `F := d.coevDual`, the composite is
`α⁻¹ ≫ rebr(tW39⊙tAOut)(tAIn⊙tHWZσ) ▷ K ≫ _ ◁ tSinkT⁻¹ ≫ α ≫ tAIn.eval ◁ [α⁻¹ ≫ (transport F HWZ)⁻¹ ▷ ε_t ≫ α ≫ s.hom F ◁ (eraseNat HWZ)⁻¹
≫ α⁻¹ ≫ tSinkS ▷ _ ≫ _ ◁ rebr(feHWZe)(tW45)] ≫ α⁻¹ ≫ tAInMerge ▷ _ ≫ tAInMerge⁻¹ ▷ _ ≫ α ≫ tAIn.eval ◁ [_ ◁ rebr(tW45)(feHWPie) ≫
tSinkS⁻¹ ▷ _ ≫ α ≫ s.hom F ◁ eraseNat HWPi ≫ α⁻¹ ≫ transport F HWPi ▷ ε_t ≫ α] ≫ α⁻¹ ≫ _ ◁ tSinkT ≫ rebr(tAIn⊙tHWPiσ)(tW50⊙tAOut) ▷ K ≫ α`
(`K = (F ⊗ₘ 𝟙) ≫ lunit`, `ε = Obj.eraseHom`). (1) `tAInMerge ≫ tAInMerge⁻¹`, `tSinkS ≫ tSinkS⁻¹` cancel (`Iso.hom_inv_id_assoc`);
`rebr_hom_trans` merges the two erased `rebr`s into `rebr (feHWZe) (feHWPie) (feBrE)`. (2) (F) is the equation `ε_s ◁ rebr.hom ≫ (eraseNat
HWPi).hom = (eraseNat HWZ).hom ≫ (cellH d 𝟙).hom ▷ ε_t` (`IsModif`); rewriting it leaves `(cellH d 𝟙).hom ▷ ε_t` between the transports.
(3) `whisker_assoc` regroups `s.hom F ◁ ((cellH d 𝟙).hom ▷ ε_t)` to `(s.hom F ◁ (cellH d 𝟙).hom) ▷ ε_t` and (L) `s.hom F ◁ (cellH d 𝟙).hom ≫
(transport HWPi).hom = (transport HWZ).hom ≫ (cellH d (A ⊗ d.dual)).hom ▷ t.hom F` cancels the transports: the middle is
`(cellH d (A ⊗ d.dual)).hom ▷ (t.hom F ≫ ε_t)` up to associators. (4) `whisker_exchange` moves `tSinkT⁻¹` past it and `tSinkT⁻¹ ≫ tSinkT`
cancels, leaving `tAIn.eval ◁ ((cellH d (A ⊗ d.dual)).hom ▷ K)`. (5) `xcLS1_tail_cellHs d` is `xcLS1_cellH d (A ⊗ d.dual)` by `delta`, the
words `tAIn ⊙ tHWZσ` and `tAIn ⊙ xcLS1_tail_S d HWZ` are the same word (`Word.fill` of a hole-free word; `rfl` after `dsimp only [Word.subst,
Word.fill, Obj.subst, Obj.fill]`), so the two `rebr`s are those of `xcLS1_tail_Ψ` (proof irrelevance in the braids argument). The result
is `(α⁻¹ ≪≫ Ψ ▷ K ≪≫ α).hom` by `rebrConj_hom`/`Iso.trans_hom`. -/
theorem xcLS1_tail_cells (d : TwoDualizableData A) :
    xcLS1_tCell d ≪≫ xcLS1_uCell d =
      (α_ _ _ _).symm ≪≫ whiskerRightIso (xcLS1_tail_Ψ d) ((d.coevDual ⊗ₘ 𝟙 (A ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ lunit (A ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ≪≫ α_ _ _ _ := by
  rw [xcLS1_tailC_tCell_eq, xcLS1_tailC_uCell_eq, xcLS1_tailC_Ψ_eq]
  exact xcLS1_tailC_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (xcLS1_tailC_hre d) (xcLS1_tailC_F d)
    (xcLS1_tailC_L d)

end

end TwoDualizableData

end Cattrace
