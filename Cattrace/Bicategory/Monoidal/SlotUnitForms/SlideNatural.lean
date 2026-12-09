import Cattrace.Bicategory.Monoidal.SlotUnitForms.ZsOpen

/-! # The naturality of the block slide in the sink

A part module of `Cattrace.Bicategory.Monoidal.SlotUnitForms` (imports the part `ZsOpen`). `sinkSlideUpBlockT F Z T`
(`NecklaceSinkMoves`) is natural in the sink `F : Y → I`: along `θ : F ⟶ F'` the slides of `F` and `F'` form a modification
with `(θ ⊗ U_{Z⊗T}) ▷ L_{Z⊗T}` before and `U_Z ⊗ ((θ ⊗ U_T) ▷ L_T)` after the crossing (`sinkSlideUpBlockT_natural`: the
core form `sinkSlideUpBlockT_eq_core'`, `corePass_natural`, one interchange with the unit strand's crossing, the naturality
of the tensorator). Its instance for a swap `γ : K ≅ K'` of the letters in front of the sink is `sinkSlideUpBlockT_swap`: the
side-B stage squares of kind "enclosed slide" carry the opened letters of the slot past the sink `E_6` before and after the
slide (G4's step 28). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

noncomputable section

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- **The block slide is natural in the sink**: `(θ ⊗ U) ▷ L ⊙ slide F' = slide F ⊙ cross ◁ (U_Z ⊗ ((θ ⊗ U_T) ▷ L_T))`
(the core form of both slides, `corePass_natural θ`, the interchange with `unitCross`, `tensorLeftComp_natural_left`). -/
theorem sinkSlideUpBlockT_natural {Y : B} {F F' : Y ⟶ unitObj B} (θ : F ⟶ F') (Z T : B) :
    (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 (Z ⊗ T))) ▷ lunit (Z ⊗ T) ≫ (sinkSlideUpBlockT F' Z T).hom =
      (sinkSlideUpBlockT F Z T).hom ≫
        (assocInv Y Z T ≫ (braid Y Z ⊗ₘ 𝟙 T) ≫ assoc Z Y T) ◁
          (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 T)) ▷ lunit T)) := by
  have hc := corePass_natural θ Z T
  unfold IsModif at hc
  have hc' : (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 (Z ⊗ T))) ▷
        (assocInv (unitObj B) Z T ≫ (braid (unitObj B) Z ⊗ₘ 𝟙 T) ≫ assoc Z (unitObj B) T) ≫ (corePass F' Z T).inv =
      (corePass F Z T).inv ≫ (assocInv Y Z T ≫ (braid Y Z ⊗ₘ 𝟙 T) ≫ assoc Z Y T) ◁
        (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 T))) := by
    rw [Iso.comp_inv_eq, Category.assoc, hc, Iso.inv_hom_id_assoc]
  have ht := DualPair.tensorLeftComp_natural_left Z ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 T)) : F ⊗ₘ 𝟙 T ⟶ F' ⊗ₘ 𝟙 T) (lunit T)
  rw [sinkSlideUpBlockT_eq_core', sinkSlideUpBlockT_eq_core']
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hc',
    comp_whiskerRight_assoc, associator_naturality_middle_assoc, ← whiskerLeft_comp, ht, whiskerLeft_comp]

/-- **The swap law of the block slide**: a swap `γ : K ≅ K'` of the letters in front of the sink `F` commutes with the slide
of the composite sink (`sinkSlideUpBlockT_natural` at `γ.hom ▷ F`). -/
theorem sinkSlideUpBlockT_swap {Y Y' : B} {K K' : Y ⟶ Y'} (γ : K ≅ K') (F : Y' ⟶ unitObj B) (Z T : B) :
    (tensorFun B).map₂ ((γ.hom ▷ F) ×ₘ 𝟙 (𝟙 (Z ⊗ T))) ▷ lunit (Z ⊗ T) ≫ (sinkSlideUpBlockT (K' ≫ F) Z T).hom =
      (sinkSlideUpBlockT (K ≫ F) Z T).hom ≫
        (assocInv Y Z T ≫ (braid Y Z ⊗ₘ 𝟙 T) ≫ assoc Z Y T) ◁
          (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ ((tensorFun B).map₂ ((γ.hom ▷ F) ×ₘ 𝟙 (𝟙 T)) ▷ lunit T)) :=
  sinkSlideUpBlockT_natural (γ.hom ▷ F) Z T

end

end Cattrace
