import Cattrace.Bicategory.Monoidal.TensorInterchange
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift

/-!
# S2 toolkit (5): the slot `(−) ⊗ 1_Z` carries a pasting of two squares to the pasting of their slot lifts

Generic over `MonoidalBicategoryStruct`. The lower-side cells `k9`-`k11` of `def_shadow_rearrangement_either_side_lower`
(and their output-free forms `w9`-`w11` of `ShadowThreeBlockOpeningCells`) are SLOT LIFTS: a 2-cell `θ : s₀ ≫ m ⟶ m' ≫ s₂`
of `B` (the naturality of `R` at the box, the interchange of the box with `E'`, the naturality of `a` at the box) carried
into the slot `(−) ⊗ 1_Z` of the passive strand `Z = R'` as `tensorRightComp ≪≫ ⊗.map₂Iso (θ, 𝟙) ≪≫ tensorRightComp⁻¹`
(Stay, `ccb.tex` lines 694-696, "`A e`"). Step S2 of `lem_three_block_openings_sort_bot` decomposes such a cell at a
COMPOSITE box `m = a ≫ b` (the box `G = N ⊙ (T_P ⊙ Q)` of `κ^{(b)}`): the inner `θ` is a pasting of the cells `θ₁`, `θ₂` at the
factors with constraint 2-cells `cs`, `ct` (`UnitNatComp.runitNat_comp_hom`, `BlockInterchangeComp`, `AssocSlotComp`), and
this module's `tensorRight_slot_pasting` says the slot lift of that pasting is the pasting of the slot lifts of `θ₁`, `θ₂`,
with the tensorators `tensorRightComp` splitting and merging the box factors. It is the pseudofunctoriality of `(−) ⊗ 1_Z`
(DAG node `def_tensor_with_0_cell`, not yet stated as a pseudofunctor; here spelled in the tensorators): the axioms
`map₂_whisker_left/right` of `⊗` in the slot (`TensorSlotLift.tensorRight_map₂_whiskerLeft/Right_weak`) and the
associativity of merging along a unit strand (`TensorInterchange.tensorRightMerge_assoc`,
`lem_tensor_interchange_unit_strand_assoc`), read as the slot form of `⊗.map₂ (α_, 𝟙)` (`tensorRight_map₂_associator`).

G4 hand SB (sort_bot, text protocol for G2), 2026-11-14.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The slot form of `⊗.map₂ ((α_ f g h)⁻¹, 𝟙)` in `(−) ⊗ 1_Z`: `tensorRightMerge_assoc` solved for the associator cell —
`⊗.map₂ (α⁻¹_{f,g,h} ×ₘ 𝟙) = χ⁻¹_{f,g⊙h} ; ([f] ◁ χ⁻¹_{g,h}) ; α⁻¹ ; (χ_{f,g} ▷ [h]) ; χ_{f⊙g,h}` with `[x] = x ⊗ₘ 𝟙 Z`,
`χ = tensorRightComp`. -/
theorem tensorRight_map₂_associator_inv {A₀ A₁ A₂ A₃ : B} (f : A₀ ⟶ A₁) (g : A₁ ⟶ A₂) (h : A₂ ⟶ A₃) (Z : B) :
    (tensorFun B).map₂ ((α_ f g h).inv ×ₘ 𝟙 (𝟙 Z)) =
      (tensorRightComp f (g ≫ h) Z).inv ≫ (f ⊗ₘ 𝟙 Z) ◁ (tensorRightComp g h Z).inv ≫ (α_ _ _ _).inv ≫
        (tensorRightComp f g Z).hom ▷ (h ⊗ₘ 𝟙 Z) ≫ (tensorRightComp (f ≫ g) h Z).hom := by
  have h₀ := tensorRightMerge_assoc f g h Z
  simp only [tensorRightMerge_eq_tensorRightComp_hom] at h₀
  rw [Iso.eq_inv_comp, h₀]
  simp only [Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]

/-- The slot form of `⊗.map₂ (α_ f g h, 𝟙)` in `(−) ⊗ 1_Z`, the inverse of `tensorRight_map₂_associator_inv`:
`⊗.map₂ (α_{f,g,h} ×ₘ 𝟙) = χ⁻¹_{f⊙g,h} ; (χ⁻¹_{f,g} ▷ [h]) ; α ; ([f] ◁ χ_{g,h}) ; χ_{f,g⊙h}`. -/
theorem tensorRight_map₂_associator {A₀ A₁ A₂ A₃ : B} (f : A₀ ⟶ A₁) (g : A₁ ⟶ A₂) (h : A₂ ⟶ A₃) (Z : B) :
    (tensorFun B).map₂ ((α_ f g h).hom ×ₘ 𝟙 (𝟙 Z)) =
      (tensorRightComp (f ≫ g) h Z).inv ≫ (tensorRightComp f g Z).inv ▷ (h ⊗ₘ 𝟙 Z) ≫ (α_ _ _ _).hom ≫
        (f ⊗ₘ 𝟙 Z) ◁ (tensorRightComp g h Z).hom ≫ (tensorRightComp f (g ≫ h) Z).hom := by
  rw [← cancel_mono (((tensorFun B).map₂Iso ((α_ f g h).prod (Iso.refl (𝟙 Z)))).inv)]
  simp only [PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv]
  rw [← PrelaxFunctor.map₂_comp]
  have e : ((α_ f g h).hom ×ₘ 𝟙 (𝟙 Z)) ≫ ((α_ f g h).inv ×ₘ 𝟙 (𝟙 Z)) = 𝟙 _ := Prod.ext (by simp) (by simp)
  rw [e, PrelaxFunctor.map₂_id, tensorRight_map₂_associator_inv]
  simp

/-- **The slot `(−) ⊗ 1_Z` carries a pasting to the pasting of the slot lifts.** For strands `s₀, s₁, s₂`, box factors
`a, b` (source side) and `a', b'` (target side), squares `θ₁ : s₀ ⊙ a ⟶ a' ⊙ s₁`, `θ₂ : s₁ ⊙ b ⟶ b' ⊙ s₂` and constraint
2-cells `cs : m ⟶ a ⊙ b`, `ct : a' ⊙ b' ⟶ m'` (the composite boxes `m`, `m'` against their factors): the slot lift
`χ_{s₀,m} ; ⊗.map₂ (θ, 𝟙) ; χ⁻¹_{m',s₂}` of the pasting `θ = (s₀ ◁ cs) ; α⁻¹ ; (θ₁ ▷ b) ; α ; (a' ◁ θ₂) ; α⁻¹ ; (ct ▷ s₂)`
equals the pasting of the slot lifts of `θ₁` and `θ₂`, with `[s₀] ◁ ⊗.map₂ (cs, 𝟙)`, `[s₀] ◁ χ⁻¹_{a,b}` splitting the box
and `χ_{a',b'} ▷ [s₂]`, `⊗.map₂ (ct, 𝟙) ▷ [s₂]` merging it (`[x] = x ⊗ₘ 𝟙 Z`, `χ = tensorRightComp`). Proof: `⊗.map₂` is
functorial in the 2-cell (`map₂_comp`; the identity component `𝟙 (𝟙 Z)` splits as `𝟙 ≫ ⋯ ≫ 𝟙`), each factor is carried
into the slot by `tensorRight_map₂_whiskerLeft/Right_weak` and `tensorRight_map₂_associator(_inv)_weak`, and the adjacent
tensorators `χ ; χ⁻¹` cancel. This is the shape of `UnitNatComp.runitNat_comp_hom`, `BlockInterchangeComp` and
`AssocSlotComp` (the inner cells at a composite box), lifted into the slot of the passive strand. -/
theorem tensorRight_slot_pasting {A₀ A₁ A₂ A₀' A₁' A₂' : B}
    (s₀ : A₀ ⟶ A₀') (s₁ : A₁ ⟶ A₁') (s₂ : A₂ ⟶ A₂')
    (a : A₀' ⟶ A₁') (b : A₁' ⟶ A₂') (a' : A₀ ⟶ A₁) (b' : A₁ ⟶ A₂)
    {m : A₀' ⟶ A₂'} (cs : m ⟶ a ≫ b) {m' : A₀ ⟶ A₂} (ct : a' ≫ b' ⟶ m')
    (θ₁ : s₀ ≫ a ⟶ a' ≫ s₁) (θ₂ : s₁ ≫ b ⟶ b' ≫ s₂) (Z : B) :
    (tensorRightComp s₀ m Z).hom ≫
      (tensorFun B).map₂ ((s₀ ◁ cs ≫ (α_ s₀ a b).inv ≫ θ₁ ▷ b ≫ (α_ a' s₁ b).hom ≫ a' ◁ θ₂ ≫
        (α_ a' b' s₂).inv ≫ ct ▷ s₂) ×ₘ 𝟙 (𝟙 Z)) ≫
      (tensorRightComp m' s₂ Z).inv =
    (s₀ ⊗ₘ 𝟙 Z) ◁ (tensorFun B).map₂ (cs ×ₘ 𝟙 (𝟙 Z)) ≫
      (s₀ ⊗ₘ 𝟙 Z) ◁ (tensorRightComp a b Z).inv ≫
      (α_ (s₀ ⊗ₘ 𝟙 Z) (a ⊗ₘ 𝟙 Z) (b ⊗ₘ 𝟙 Z)).inv ≫
      ((tensorRightComp s₀ a Z).hom ≫ (tensorFun B).map₂ (θ₁ ×ₘ 𝟙 (𝟙 Z)) ≫ (tensorRightComp a' s₁ Z).inv) ▷
        (b ⊗ₘ 𝟙 Z) ≫
      (α_ (a' ⊗ₘ 𝟙 Z) (s₁ ⊗ₘ 𝟙 Z) (b ⊗ₘ 𝟙 Z)).hom ≫
      (a' ⊗ₘ 𝟙 Z) ◁ ((tensorRightComp s₁ b Z).hom ≫
        (tensorFun B).map₂ (θ₂ ×ₘ 𝟙 (𝟙 Z)) ≫ (tensorRightComp b' s₂ Z).inv) ≫
      (α_ (a' ⊗ₘ 𝟙 Z) (b' ⊗ₘ 𝟙 Z) (s₂ ⊗ₘ 𝟙 Z)).inv ≫ (tensorRightComp a' b' Z).hom ▷ (s₂ ⊗ₘ 𝟙 Z) ≫
      (tensorFun B).map₂ (ct ×ₘ 𝟙 (𝟙 Z)) ▷ (s₂ ⊗ₘ 𝟙 Z) := by
  have e : ((s₀ ◁ cs ≫ (α_ s₀ a b).inv ≫ θ₁ ▷ b ≫ (α_ a' s₁ b).hom ≫ a' ◁ θ₂ ≫ (α_ a' b' s₂).inv ≫ ct ▷ s₂) ×ₘ
        𝟙 (𝟙 Z)) =
      ((s₀ ◁ cs) ×ₘ 𝟙 (𝟙 Z)) ≫ ((α_ s₀ a b).inv ×ₘ 𝟙 (𝟙 Z)) ≫ ((θ₁ ▷ b) ×ₘ 𝟙 (𝟙 Z)) ≫
        ((α_ a' s₁ b).hom ×ₘ 𝟙 (𝟙 Z)) ≫ ((a' ◁ θ₂) ×ₘ 𝟙 (𝟙 Z)) ≫ ((α_ a' b' s₂).inv ×ₘ 𝟙 (𝟙 Z)) ≫
        ((ct ▷ s₂) ×ₘ 𝟙 (𝟙 Z)) :=
    Prod.ext (by simp) (by simp)
  rw [e, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp,
    PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp]
  rw [tensorRight_map₂_whiskerLeft_weak, tensorRight_map₂_whiskerRight_weak, tensorRight_map₂_whiskerLeft_weak,
    tensorRight_map₂_whiskerRight_weak, tensorRight_map₂_associator, tensorRight_map₂_associator_inv,
    tensorRight_map₂_associator_inv]
  simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

end Cattrace.MonoidalBicategory
