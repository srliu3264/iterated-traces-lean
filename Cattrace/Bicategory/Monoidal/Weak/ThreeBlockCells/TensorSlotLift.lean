import Cattrace.Bicategory.Monoidal.Struct

/-!
# S2° toolkit (2): lifting a pasting into a tensor slot (the `_weak` twins of Gray.TensorRightCasts' cast forms)

Generic over `MonoidalBicategoryStruct`. The cells of `def_shadow_rearrangement_either_side_upper` act inside the slot
`1_X ⊗ (−)` of the box: `k2Mirror`, `k3Mirror`, `k9Mirror`-`k11Mirror` are `tensorLeftComp ≪≫ ⊗.map₂Iso (𝟙, e) ≪≫ tensorLeftComp⁻¹`
for a 2-cell `e` of the slot (Stay's "`A e`", `ccb.tex` lines 694-696). Step S2° of the residue twins splits `e` at a
composite 1-cell into a pasting of whiskered cells (`UnitNatComp`); these lemmas carry the whiskerings `f ◁ η`, `η ▷ h`
through `⊗.map₂ (𝟙 (𝟙 X), −)`: the pseudofunctor axioms `map₂_whisker_left`, `map₂_whisker_right` of `⊗`
(`mathlib_pseudofunctor_associator`, `lem_tensorator_natural`) read in the slot, with the tensorator `tensorLeftComp`
(`mapComp⁻¹` followed by `(λ_ (𝟙 X), 𝟙)`) absorbing the identity component `𝟙 X ◁ 𝟙 (𝟙 X)`. The right-slot twins
`(−) ⊗ 1_X` serve the lower side.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- `⊗.map₂ (𝟙, f ◁ η)` in the slot `1_X ⊗ (−)` is `(1_X ⊗ f) ◁ ⊗.map₂ (𝟙, η)` conjugated by the tensorators
`tensorLeftComp X f g`, `tensorLeftComp X f h` (the axiom `map₂_whisker_left` of `⊗` at `(𝟙 X, f)`, `(𝟙 (𝟙 X), η)`).
WEAK TWIN of the cast-defined `Cattrace.MonoidalBicategory.tensorLeft_map₂_whiskerLeft` of `Cattrace.Bicategory.Monoidal.Gray.TensorRightCasts` (binder `[MonoidalBicategory B] [IsGrayMonoid B]`, an `eqToHom` of the Gray equation `id_tensorHom_comp`): the same fact with the tensorator `tensorLeftComp`/`tensorRightComp` in place of the cast; that copy stays for its cast-route users. -/
theorem tensorLeft_map₂_whiskerLeft_weak (X : B) {Y Z W : B} (f : Y ⟶ Z) {g h : Z ⟶ W} (η : g ⟶ h) :
    (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (f ◁ η)) =
      (tensorLeftComp X f g).inv ≫ (𝟙 X ⊗ₘ f) ◁ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ η) ≫
        (tensorLeftComp X f h).hom := by
  have key := (tensorFun B).map₂_whisker_left (g := 𝟙 X ×ₘ g) (h := 𝟙 X ×ₘ h) (𝟙 X ×ₘ f) (𝟙 (𝟙 X) ×ₘ η)
  have e : (𝟙 (𝟙 X) ×ₘ (f ◁ η) : 𝟙 X ×ₘ (f ≫ g) ⟶ 𝟙 X ×ₘ (f ≫ h)) = ((λ_ (𝟙 X)).inv ×ₘ 𝟙 (f ≫ g)) ≫ ((𝟙 X ×ₘ f) ◁ (𝟙 (𝟙 X) ×ₘ η : 𝟙 X ×ₘ g ⟶ 𝟙 X ×ₘ h)) ≫ ((λ_ (𝟙 X)).hom ×ₘ 𝟙 (f ≫ h)) := Prod.ext (by simp) (by simp)
  rw [e, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, key]
  simp only [tensorLeftComp, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
    Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc]

/-- `⊗.map₂ (𝟙, η ▷ h)` in the slot `1_X ⊗ (−)` is `⊗.map₂ (𝟙, η) ▷ (1_X ⊗ h)` conjugated by the tensorators
(the axiom `map₂_whisker_right` of `⊗`).
WEAK TWIN of the cast-defined `Cattrace.MonoidalBicategory.tensorLeft_map₂_whiskerRight` of `Cattrace.Bicategory.Monoidal.Gray.TensorRightCasts` (binder `[MonoidalBicategory B] [IsGrayMonoid B]`, an `eqToHom` of the Gray equation `id_tensorHom_comp`): the same fact with the tensorator `tensorLeftComp`/`tensorRightComp` in place of the cast; that copy stays for its cast-route users. -/
theorem tensorLeft_map₂_whiskerRight_weak (X : B) {Y Z W : B} {f g : Y ⟶ Z} (η : f ⟶ g) (h : Z ⟶ W) :
    (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (η ▷ h)) =
      (tensorLeftComp X f h).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ η) ▷ (𝟙 X ⊗ₘ h) ≫
        (tensorLeftComp X g h).hom := by
  have key := (tensorFun B).map₂_whisker_right (f := 𝟙 X ×ₘ f) (g := 𝟙 X ×ₘ g) (𝟙 (𝟙 X) ×ₘ η) (𝟙 X ×ₘ h)
  have e : (𝟙 (𝟙 X) ×ₘ (η ▷ h) : 𝟙 X ×ₘ (f ≫ h) ⟶ 𝟙 X ×ₘ (g ≫ h)) = ((λ_ (𝟙 X)).inv ×ₘ 𝟙 (f ≫ h)) ≫ ((𝟙 (𝟙 X) ×ₘ η : 𝟙 X ×ₘ f ⟶ 𝟙 X ×ₘ g) ▷ (𝟙 X ×ₘ h)) ≫ ((λ_ (𝟙 X)).hom ×ₘ 𝟙 (g ≫ h)) := Prod.ext (by simp) (by simp)
  rw [e, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, key]
  simp only [tensorLeftComp, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
    Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc]

/-- The right-slot twin of `tensorLeft_map₂_whiskerLeft`: `⊗.map₂ (f ◁ η, 𝟙)` in the slot `(−) ⊗ 1_W`.
WEAK TWIN of the cast-defined `Cattrace.MonoidalBicategory.tensorRight_map₂_whiskerLeft` of `Cattrace.Bicategory.Monoidal.Gray.TensorRightCasts` (binder `[MonoidalBicategory B] [IsGrayMonoid B]`, an `eqToHom` of the Gray equation `id_tensorHom_comp`): the same fact with the tensorator `tensorLeftComp`/`tensorRightComp` in place of the cast; that copy stays for its cast-route users. -/
theorem tensorRight_map₂_whiskerLeft_weak {Y Z V : B} (f : Y ⟶ Z) {g h : Z ⟶ V} (η : g ⟶ h) (W : B) :
    (tensorFun B).map₂ ((f ◁ η) ×ₘ 𝟙 (𝟙 W)) =
      (tensorRightComp f g W).inv ≫ (f ⊗ₘ 𝟙 W) ◁ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 W)) ≫
        (tensorRightComp f h W).hom := by
  have key := (tensorFun B).map₂_whisker_left (g := g ×ₘ 𝟙 W) (h := h ×ₘ 𝟙 W) (f ×ₘ 𝟙 W) (η ×ₘ 𝟙 (𝟙 W))
  have e : ((f ◁ η) ×ₘ 𝟙 (𝟙 W) : (f ≫ g) ×ₘ 𝟙 W ⟶ (f ≫ h) ×ₘ 𝟙 W) = (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 W)).inv) ≫ ((f ×ₘ 𝟙 W) ◁ (η ×ₘ 𝟙 (𝟙 W) : g ×ₘ 𝟙 W ⟶ h ×ₘ 𝟙 W)) ≫ (𝟙 (f ≫ h) ×ₘ (λ_ (𝟙 W)).hom) := Prod.ext (by simp) (by simp)
  rw [e, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, key]
  simp only [tensorRightComp, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
    Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc]

/-- The right-slot twin of `tensorLeft_map₂_whiskerRight`: `⊗.map₂ (η ▷ h, 𝟙)` in the slot `(−) ⊗ 1_W`.
WEAK TWIN of the cast-defined `Cattrace.MonoidalBicategory.tensorRight_map₂_whiskerRight` of `Cattrace.Bicategory.Monoidal.Gray.TensorRightCasts` (binder `[MonoidalBicategory B] [IsGrayMonoid B]`, an `eqToHom` of the Gray equation `id_tensorHom_comp`): the same fact with the tensorator `tensorLeftComp`/`tensorRightComp` in place of the cast; that copy stays for its cast-route users. -/
theorem tensorRight_map₂_whiskerRight_weak {Y Z V : B} {f g : Y ⟶ Z} (η : f ⟶ g) (h : Z ⟶ V) (W : B) :
    (tensorFun B).map₂ ((η ▷ h) ×ₘ 𝟙 (𝟙 W)) =
      (tensorRightComp f h W).inv ≫ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 W)) ▷ (h ⊗ₘ 𝟙 W) ≫
        (tensorRightComp g h W).hom := by
  have key := (tensorFun B).map₂_whisker_right (f := f ×ₘ 𝟙 W) (g := g ×ₘ 𝟙 W) (η ×ₘ 𝟙 (𝟙 W)) (h ×ₘ 𝟙 W)
  have e : ((η ▷ h) ×ₘ 𝟙 (𝟙 W) : (f ≫ h) ×ₘ 𝟙 W ⟶ (g ≫ h) ×ₘ 𝟙 W) = (𝟙 (f ≫ h) ×ₘ (λ_ (𝟙 W)).inv) ≫ ((η ×ₘ 𝟙 (𝟙 W) : f ×ₘ 𝟙 W ⟶ g ×ₘ 𝟙 W) ▷ (h ×ₘ 𝟙 W)) ≫ (𝟙 (g ≫ h) ×ₘ (λ_ (𝟙 W)).hom) := Prod.ext (by simp) (by simp)
  rw [e, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, key]
  simp only [tensorRightComp, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
    Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc]

end Cattrace.MonoidalBicategory
