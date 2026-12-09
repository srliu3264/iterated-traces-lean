import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPasting
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorMapUnitorSlots
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairTensorRight
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.PentagonNormalFormsRows2

/-!
# Mates and the slot `(−) ⊗ U_W`: the tensorRight twins of SlotMateKit (G1 hand RB, 2026-11-17; for su's R4b° mirror generator)

The four slot lemmas of SlotMateKit read in the slot `(−) ⊗ U_W` (`tensorRight W`): the slot carries (V1)/(V4) mates to the mates along the
whiskered equivalence `e ⊗ U_W ⊣ e' ⊗ U_W` (`whiskerRightEquivCounit ε W`, `whiskerRightEquivUnit η W`) between the tensorators
`tensorRightComp` (`tensorRight_map₂_varSrcFirst`, `tensorRight_map₂_varTgtLast`), from the landed slot lemmas (TensorSlotLift, TensorSlotPasting,
TensorMapUnitorSlots, `tensorRight_map₂_leftUnitor_inv`, `tensorRight_map₂_comp_slot`, `tensorRight_map₂_rightUnitor`); and `tensorRightComp` against
`tensorRightComp₃⁻¹` is the inner split (`tensorRightComp_tensorRightComp₃_inv(_assoc)`). A module of its own (not an addition to SlotMateKit) because
the slot `(−) ⊗ U_W` needs other imports. No cast, no `sorry`. Namespace `Cattrace.MonoidalBicategory`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

section SlotMatesRight

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The slot `(−) ⊗ U_W` carries the (V1) mate of `θ` along `e ⊣ e'` (counit `ε`) to the (V1) mate of the slot lift of `θ` along
`e ⊗ U_W ⊣ e' ⊗ U_W` (counit `whiskerRightEquivCounit ε W`), between the tensorators. The tensorRight twin of `tensorLeft_map₂_varSrcFirst`. -/
theorem tensorRight_map₂_varSrcFirst {a b c : B} {e : a ⟶ b} {e' : b ⟶ a} (ε : e' ≫ e ≅ 𝟙 b)
    {F' : b ⟶ c} {G : a ⟶ c} (θ : e ≫ F' ⟶ G) (W : B) :
    (tensorFun B).map₂ (((λ_ F').inv ≫ ε.inv ▷ F' ≫ (α_ e' e F').hom ≫ e' ◁ θ) ×ₘ 𝟙 (𝟙 W)) =
      (λ_ (F' ⊗ₘ 𝟙 W)).inv ≫ (whiskerRightEquivCounit ε W).inv ▷ (F' ⊗ₘ 𝟙 W) ≫
        (α_ (e' ⊗ₘ 𝟙 W) (e ⊗ₘ 𝟙 W) (F' ⊗ₘ 𝟙 W)).hom ≫
        (e' ⊗ₘ 𝟙 W) ◁ ((tensorRightComp e F' W).hom ≫ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 W))) ≫ (tensorRightComp e' G W).hom := by
  rw [tensorRight_map₂_comp_slot, tensorRight_map₂_comp_slot, tensorRight_map₂_comp_slot, tensorRight_map₂_leftUnitor_inv,
    tensorRight_map₂_whiskerRight_weak, tensorRight_map₂_associator, tensorRight_map₂_whiskerLeft_weak]
  simp only [whiskerRightEquivCounit, Iso.trans_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, Category.assoc,
    Iso.hom_inv_id_assoc, whiskerLeft_comp, comp_whiskerRight]

/-- The slot `(−) ⊗ U_W` carries the (V4) mate of `θ` along `e ⊣ e'` (unit `η`) to the (V4) mate of the slot lift of `θ` along
`e ⊗ U_W ⊣ e' ⊗ U_W` (unit `whiskerRightEquivUnit η W`), between the tensorators. The tensorRight twin of `tensorLeft_map₂_varTgtLast`. -/
theorem tensorRight_map₂_varTgtLast {a b c : B} {e : a ⟶ b} {e' : b ⟶ a} (η : 𝟙 a ≅ e ≫ e')
    {F : c ⟶ b} {G' : c ⟶ a} (θ : F ⟶ G' ≫ e) (W : B) :
    (tensorFun B).map₂ ((θ ▷ e' ≫ (α_ G' e e').hom ≫ G' ◁ η.inv ≫ (ρ_ G').hom) ×ₘ 𝟙 (𝟙 W)) =
      (tensorRightComp F e' W).inv ≫ ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp G' e W).inv) ▷ (e' ⊗ₘ 𝟙 W) ≫
        (α_ (G' ⊗ₘ 𝟙 W) (e ⊗ₘ 𝟙 W) (e' ⊗ₘ 𝟙 W)).hom ≫ (G' ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivUnit η W).inv ≫ (ρ_ (G' ⊗ₘ 𝟙 W)).hom := by
  rw [tensorRight_map₂_comp_slot, tensorRight_map₂_comp_slot, tensorRight_map₂_comp_slot, tensorRight_map₂_whiskerRight_weak,
    tensorRight_map₂_associator, tensorRight_map₂_whiskerLeft_weak, tensorRight_map₂_rightUnitor]
  simp only [whiskerRightEquivUnit, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, Category.assoc,
    Iso.hom_inv_id_assoc, whiskerLeft_comp, comp_whiskerRight]

/-- `tensorRightComp s₁ (s₂ ≫ s₃) W` followed by `tensorRightComp₃⁻¹` is the inner split under `s₁ ⊗ U_W`. -/
theorem tensorRightComp_tensorRightComp₃_inv {X Y Z V : B} (s₁ : X ⟶ Y) (s₂ : Y ⟶ Z) (s₃ : Z ⟶ V) (W : B) :
    (tensorRightComp s₁ (s₂ ≫ s₃) W).hom ≫ (tensorRightComp₃ s₁ s₂ s₃ W).inv =
      (s₁ ⊗ₘ 𝟙 W) ◁ (tensorRightComp s₂ s₃ W).inv := by
  simp only [tensorRightComp₃, Iso.trans_inv, whiskerLeftIso_inv, Iso.hom_inv_id_assoc]

theorem tensorRightComp_tensorRightComp₃_inv_assoc {X Y Z V : B} (s₁ : X ⟶ Y) (s₂ : Y ⟶ Z) (s₃ : Z ⟶ V) (W : B)
    {K : X ⊗ W ⟶ V ⊗ W} (k : (s₁ ⊗ₘ 𝟙 W) ≫ (s₂ ⊗ₘ 𝟙 W) ≫ (s₃ ⊗ₘ 𝟙 W) ⟶ K) :
    (tensorRightComp s₁ (s₂ ≫ s₃) W).hom ≫ (tensorRightComp₃ s₁ s₂ s₃ W).inv ≫ k =
      (s₁ ⊗ₘ 𝟙 W) ◁ (tensorRightComp s₂ s₃ W).inv ≫ k := by
  simp only [tensorRightComp₃, Iso.trans_inv, whiskerLeftIso_inv, Category.assoc, Iso.hom_inv_id_assoc]

end SlotMatesRight

end Cattrace.MonoidalBicategory
