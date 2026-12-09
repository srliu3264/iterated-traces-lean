import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Syllepsis
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotMateKit2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotMateKit2Left
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentVarTensorRightAssocNatSwap

/-!
# A tensored cell solved along an equivalence, behind the tensored unit (part of `Weak/ThreeBlockCells/PentRevUnitMates`)

G3 hand PX, 2026-12-02; for `unit_XIZW_assocInv_form`, `unit_XYIW_assocInv_form`. For an adjoint equivalence `e ⊣ e'` (unit `η`, counit
`ε`, left triangle `tri`) and `θ : F ≅ e ≫ G'`: behind the unit of `e ⊗ U_W` (resp. `U_X ⊗ e`), the tensored variation
`trComp₂₁ (varTgtFirst ε θ) W` (resp. `tlComp₂₁ X (varTgtFirst ε θ)`) is `θ` tensored, `tensorRightIso₁₂ θ W` (resp. `tensorLeftIso₁₂ X θ`).
From the landed slot lemmas `tensorRight_map₂_varTgtFirst`, `tensorLeft_map₂_varTgtFirst` (the slot carries the (V2) mate to the (V2)
mate along the tensored equivalence), the landed `unit_whiskerLeft_varTgtFirst_cancel` and the tensored left triangles.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- Behind the unit of `e ⊗ U_W`, the tensored (V2) variation of `θ` is `θ ⊗ U_W`. -/
theorem unit_trComp₂₁_varTgtFirst {a b c : B} {e : a ⟶ b} {e' : b ⟶ a} (η : 𝟙 a ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 b)
    (tri : η.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom = (λ_ e).hom ≫ (ρ_ e).inv) {F : a ⟶ c} {G' : b ⟶ c} (θ : F ≅ e ≫ G') (W : B) :
    (whiskerRightEquivUnit η W).hom ▷ (F ⊗ₘ 𝟙 W) ≫ (α_ (e ⊗ₘ 𝟙 W) (e' ⊗ₘ 𝟙 W) (F ⊗ₘ 𝟙 W)).hom ≫
        (e ⊗ₘ 𝟙 W) ◁ (trComp₂₁ (varTgtFirst ε θ) W).hom =
      (λ_ (F ⊗ₘ 𝟙 W)).hom ≫ (tensorRightIso₁₂ θ W).hom := by
  have h := unit_whiskerLeft_varTgtFirst_cancel (whiskerRightEquivUnit η W) (whiskerRightEquivCounit ε W)
    (whiskerRightEquiv_left_triangle η ε tri W) (tensorRightIso₁₂ θ W).hom
  have e1 : (trComp₂₁ (varTgtFirst ε θ) W).hom =
      (e' ⊗ₘ 𝟙 W) ◁ (tensorRightIso₁₂ θ W).hom ≫ (α_ (e' ⊗ₘ 𝟙 W) (e ⊗ₘ 𝟙 W) (G' ⊗ₘ 𝟙 W)).inv ≫
        (whiskerRightEquivCounit ε W).hom ▷ (G' ⊗ₘ 𝟙 W) ≫ (λ_ (G' ⊗ₘ 𝟙 W)).hom := by
    simp only [trComp₂₁, trWhisk, varTgtFirst, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom,
      PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, tensorRightIso₁₂]
    rw [tensorRight_map₂_varTgtFirst, Iso.hom_inv_id_assoc]
  rw [e1]
  exact (Iso.inv_comp_eq (λ_ _)).mp h

/-- Behind the unit of `U_X ⊗ e`, the tensored (V2) variation of `θ` is `U_X ⊗ θ`. -/
theorem unit_tlComp₂₁_varTgtFirst (X : B) {a b c : B} {e : a ⟶ b} {e' : b ⟶ a} (η : 𝟙 a ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 b)
    (tri : η.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom = (λ_ e).hom ≫ (ρ_ e).inv) {F : a ⟶ c} {G' : b ⟶ c} (θ : F ≅ e ≫ G') :
    (whiskerLeftEquivUnit X η).hom ▷ (𝟙 X ⊗ₘ F) ≫ (α_ (𝟙 X ⊗ₘ e) (𝟙 X ⊗ₘ e') (𝟙 X ⊗ₘ F)).hom ≫
        (𝟙 X ⊗ₘ e) ◁ (tlComp₂₁ X (varTgtFirst ε θ)).hom =
      (λ_ (𝟙 X ⊗ₘ F)).hom ≫ (tensorLeftIso₁₂ X θ).hom := by
  have h := unit_whiskerLeft_varTgtFirst_cancel (whiskerLeftEquivUnit X η) (whiskerLeftEquivCounit X ε)
    (whiskerLeftEquiv_left_triangle X η ε tri) (tensorLeftIso₁₂ X θ).hom
  have e1 : (tlComp₂₁ X (varTgtFirst ε θ)).hom =
      (𝟙 X ⊗ₘ e') ◁ (tensorLeftIso₁₂ X θ).hom ≫ (α_ (𝟙 X ⊗ₘ e') (𝟙 X ⊗ₘ e) (𝟙 X ⊗ₘ G')).inv ≫
        (whiskerLeftEquivCounit X ε).hom ▷ (𝟙 X ⊗ₘ G') ≫ (λ_ (𝟙 X ⊗ₘ G')).hom := by
    simp only [tlComp₂₁, tlWhisk, varTgtFirst, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom,
      PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, tensorLeftIso₁₂]
    rw [tensorLeft_map₂_varTgtFirst, Iso.hom_inv_id_assoc]
  rw [e1]
  exact (Iso.inv_comp_eq (λ_ _)).mp h

end Cattrace.MonoidalBicategory
