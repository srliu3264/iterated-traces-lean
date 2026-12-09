import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Lift
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.HoleFree

/-! # `XiCoreL_S1Transport.AsmCell`: the transport cell as a letter skeleton

Support for (T) `xcLS1_transport` (G1 worker, 2026-10-30, after G3 worker a450e's unlanded draft `Assembly3.lean` of 2026-10-27; module
`Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.AsmCell`; no `sorry`; prefix `xcLS1_t`). `xcLS1_tCell d` (Defs) is the
letter skeleton `xcLS1_tlift_skel` (Lift) on the station `xcLS1_HWZ` with the sink forms `xcLS1_tSinkT`, `xcLS1_tSinkS`, the merge
`xcLS1_tAInMerge`, the identity merge at the end station and the two bookkeeping `rebr`s of the cell (**`xcLS1_tCell_eq_skel`**, from the
abstract shape `xcLS1_t_cell_shape_eq_skel`: the associator of the cell's sink form moves by naturality, `(squarePaste 𝕋 𝔼).symm` expands).
Its statement pays the `fill` boundary of the whole station once (the transport `Word.transport d.coevDual (xcLS1_HWZ d)` typed at the
ten-strand station `xcLS1_tHWZσ`, as `xcLS1_tCell` itself does). -/


universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- A left whiskering by a composite in front of the associator is the associator in front of the nested whiskerings (naturality of `α`). -/
theorem xcLS1_t_wl_comp_assoc {X Y Z W : B} (a : X ⟶ Y) (b : Y ⟶ Z) {c c' : Z ⟶ W} (θ : c ≅ c') {T : X ⟶ W} (R : a ≫ (b ≫ c') ≅ T) :
    whiskerLeftIso (a ≫ b) θ ≪≫ (α_ a b c' ≪≫ R) = α_ a b c ≪≫ (whiskerLeftIso a (whiskerLeftIso b θ) ≪≫ R) := by
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, associator_naturality_right_assoc]

/-- **The shape of the transport cell is a skeleton** (abstract data): the cell's associator of the sink form moved by naturality, its
expanded `(squarePaste 𝕋 𝔼).symm`, and the identity merge at the end station. -/
theorem xcLS1_t_cell_shape_eq_skel {X₀ X₁ X₁' X₀' X₀'' Y S₁ E₁ : B} {c : X₀ ⟶ X₁} {AIn₁ : X₁ ⟶ X₁'} {s' : X₁' ⟶ Y} {AIn₀ : X₀ ⟶ X₀''}
    {tσ : X₀'' ⟶ X₁'} {r : c ≫ AIn₁ ≅ AIn₀ ≫ tσ} {hE₁ : X₁' ⟶ E₁} {hE₂ : E₁ ⟶ Y} {σend : hE₁ ≫ hE₂ ≅ s'} {hS₁ : X₀'' ⟶ S₁} {hS₂ : S₁ ⟶ X₀'}
    {tI : S₁ ⟶ E₁} {tE : X₀' ⟶ Y} {𝕋 : hS₁ ≫ tI ≅ tσ ≫ hE₁} {𝔼 : hS₂ ≫ tE ≅ tI ≫ hE₂} {S : X₀'' ⟶ X₀'} {σstart : hS₁ ≫ hS₂ ≅ S}
    {c' : X₀' ⟶ Y} {rE : tE ≅ c'} {Cstart : X₀ ⟶ X₀'} {Mstart : AIn₀ ≫ S ≅ Cstart} :
    (α_ c AIn₁ s').symm ≪≫ whiskerRightIso r s' ≪≫ whiskerLeftIso (AIn₀ ≫ tσ) σend.symm ≪≫ α_ AIn₀ tσ (hE₁ ≫ hE₂) ≪≫
        whiskerLeftIso AIn₀ ((α_ tσ hE₁ hE₂).symm ≪≫ whiskerRightIso 𝕋.symm hE₂ ≪≫ α_ hS₁ tI hE₂ ≪≫ whiskerLeftIso hS₁ 𝔼.symm ≪≫
          (α_ hS₁ hS₂ tE).symm ≪≫ whiskerRightIso σstart tE ≪≫ whiskerLeftIso S rE) ≪≫
        (α_ AIn₀ S c').symm ≪≫ whiskerRightIso Mstart c' =
      xcLS1_tlift_skel c AIn₁ s' (Iso.refl _) AIn₀ tσ r hE₁ hE₂ σend hS₁ hS₂ tI tE 𝕋 𝔼 S σstart c' rE Mstart := by
  unfold xcLS1_tlift_skel
  rw [xcLS1_t_squarePaste_symm]
  simp only [compNat, Iso.refl_symm, whiskerLeftIso_refl', Iso.refl_trans, Iso.trans_assoc, whiskerLeftIso_trans']
  rw [xcLS1_t_wl_comp_assoc]

variable [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- **The transport cell is a skeleton** on the station `xcLS1_HWZ`. -/
theorem xcLS1_tCell_eq_skel (d : TwoDualizableData A) :
    xcLS1_tCell d =
      xcLS1_tlift_skel (xcLS1_tW39 d).eval (xcLS1_tAOut d).eval (xcLS1_tS6 d) (Iso.refl _) (xcLS1_tAIn d).eval (xcLS1_tHWZσ d).eval
        (rebr (Word.comp (xcLS1_tW39 d) (xcLS1_tAOut d)) (Word.comp (xcLS1_tAIn d) (xcLS1_tHWZσ d)) (xcLS1_tBr39 d)) _ _ (xcLS1_tSinkT d) _ _ _ _
        (Word.transport d.coevDual (xcLS1_HWZ d)) (Word.eraseNat (xcLS1_HWZ d) (xcLS1_feHWZp d) (xcLS1_feHWZh d)) (xcLS1_tS0 d) (xcLS1_tSinkS d)
        (xcLS1_tW45 d).eval (rebr (xcLS1_feHWZe d) (xcLS1_tW45 d) (xcLS1_tBr45 d)) (xcLS1_tAInMerge d) := by
  unfold xcLS1_tCell
  exact xcLS1_t_cell_shape_eq_skel

end

end TwoDualizableData

end Cattrace
