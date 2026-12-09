import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotMateKit

/-!
# Slot mates, the `U_X ⊗ (−)` slot, (V2) and (V3) (G1 hand RB, 2026-11-18)

The tensorLeft twins of SlotMateKit2's `tensorRight_map₂_varTgtFirst` / `tensorRight_map₂_varSrcLast` (the slot `U_X ⊗ (−)` carries the (V2)/(V3)
mates of a cell to the (V2)/(V3) mates of its slot lift along `U_X ⊗ e ⊣ U_X ⊗ e'`, between the tensorators `tensorLeftComp`), completing
SlotMateKit's (V1)/(V4) rows `tensorLeft_map₂_varSrcFirst` / `tensorLeft_map₂_varTgtLast`. Proofs: the tensorLeft slot lemmas
(`tensorLeft_map₂_id_comp`, `_whiskerLeft_weak`, `_associator_inv`, `_whiskerRight_weak`, `_leftUnitor` / `_rightUnitor_inv`) and the
definitions of `whiskerLeftEquivCounit` / `whiskerLeftEquivUnit`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The slot `U_X ⊗ (−)` carries the (V2) mate `e' ◁ θ ≫ α⁻¹ ≫ ε ▷ G' ≫ λ` of `θ : F ⟶ e ≫ G'` to the (V2) mate of the slot lift along
`U_X ⊗ e ⊣ U_X ⊗ e'` (counit `whiskerLeftEquivCounit X ε`), between the tensorators. -/
theorem tensorLeft_map₂_varTgtFirst (X : B) {a b c : B} {e : a ⟶ b} {e' : b ⟶ a} (ε : e' ≫ e ≅ 𝟙 b)
    {F : a ⟶ c} {G' : b ⟶ c} (θ : F ⟶ e ≫ G') :
    (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (e' ◁ θ ≫ (α_ e' e G').inv ≫ ε.hom ▷ G' ≫ (λ_ G').hom)) =
      (tensorLeftComp X e' F).inv ≫ (𝟙 X ⊗ₘ e') ◁ ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ θ) ≫ (tensorLeftComp X e G').inv) ≫
        (α_ (𝟙 X ⊗ₘ e') (𝟙 X ⊗ₘ e) (𝟙 X ⊗ₘ G')).inv ≫ (whiskerLeftEquivCounit X ε).hom ▷ (𝟙 X ⊗ₘ G') ≫
        (λ_ (𝟙 X ⊗ₘ G')).hom := by
  rw [tensorLeft_map₂_id_comp, tensorLeft_map₂_id_comp, tensorLeft_map₂_id_comp, tensorLeft_map₂_whiskerLeft_weak,
    tensorLeft_map₂_associator_inv, tensorLeft_map₂_whiskerRight_weak, tensorLeft_map₂_leftUnitor]
  simp only [whiskerLeftEquivCounit, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc,
    Iso.hom_inv_id_assoc, whiskerLeft_comp, comp_whiskerRight]

/-- The slot `U_X ⊗ (−)` carries the (V3) mate `ρ⁻¹ ≫ F' ◁ η ≫ α⁻¹ ≫ θ ▷ e'` of `θ : F' ≫ e ⟶ G` to the (V3) mate of the slot lift along
`U_X ⊗ e ⊣ U_X ⊗ e'` (unit `whiskerLeftEquivUnit X η`), between the tensorators. -/
theorem tensorLeft_map₂_varSrcLast (X : B) {a b c : B} {e : a ⟶ b} {e' : b ⟶ a} (η : 𝟙 a ≅ e ≫ e')
    {F' : c ⟶ a} {G : c ⟶ b} (θ : F' ≫ e ⟶ G) :
    (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ ((ρ_ F').inv ≫ F' ◁ η.hom ≫ (α_ F' e e').inv ≫ θ ▷ e')) =
      (ρ_ (𝟙 X ⊗ₘ F')).inv ≫ (𝟙 X ⊗ₘ F') ◁ (whiskerLeftEquivUnit X η).hom ≫
        (α_ (𝟙 X ⊗ₘ F') (𝟙 X ⊗ₘ e) (𝟙 X ⊗ₘ e')).inv ≫
        ((tensorLeftComp X F' e).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ θ)) ▷ (𝟙 X ⊗ₘ e') ≫ (tensorLeftComp X G e').hom := by
  rw [tensorLeft_map₂_id_comp, tensorLeft_map₂_id_comp, tensorLeft_map₂_id_comp, tensorLeft_map₂_rightUnitor_inv,
    tensorLeft_map₂_whiskerLeft_weak, tensorLeft_map₂_associator_inv, tensorLeft_map₂_whiskerRight_weak]
  simp only [whiskerLeftEquivUnit, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc,
    Iso.hom_inv_id_assoc, whiskerLeft_comp, comp_whiskerRight]

end Cattrace.MonoidalBicategory
