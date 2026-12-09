import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells

/-!
# The tensorator cells `compTensorLeftId`, `tensorIdCompLeft` at a composite second factor

(G3 hand MS; brick for `lem_three_block_openings_sort_top_levels`, Part B3.) `compTensorLeftId f g h : (f ⊗ g) ⊙ (U_{X'} ⊗ h) ≅
f ⊗ (g ⊙ h)` and `tensorIdCompLeft f g h : (U_X ⊗ g) ⊙ (f ⊗ h) ≅ f ⊗ (g ⊙ h)` (`ShadowThreeBlockOpeningCells`) at a composite
`h ⊙ k` in the slot are the cells at `h` and then at `g ⊙ h`, with the slot's tensorator `tensorLeftComp X' h k` splitting
`U_{X'} ⊗ (h ⊙ k)` first and the associator of `⊙` inside `f ⊗ (−)` last: the associator axiom `Pseudofunctor.map₂_associator`
of `⊗` at `((f, g), (U, h), (U, k))`, resp. `((U, g), (f, h), (U, k))`, read through `ρ_ f`, resp. `λ_ f`, and the unit
coherences of `B`. They re-split a lifted word at a later letter: the way `innerOpen`'s cells `k5` (the prefix `C'_R ⊙ L•` becomes
`L• ⊙ (U ⊗ C'_R)`) and `unitBlockMerge` (the prefix `(U ⊗ C'_R) ⊙ (C'_S ⊗ U)` becomes `C'_S ⊗ C'_R`) are reached inside the slot
`dP.coev ⊗ (−)` by `compTensorLeftId_natural_left`/`tensorIdCompLeft_natural` (`CompTensorLeftIdNatural`, cited not restated).
Binder `[MonoidalBicategoryWeak B]`, every cell genuine, no cast.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂ w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.Pseudofunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {C : Type u₂} [Bicategory.{w₂, v₂} C] (F : A ⥤ᵖ C)

/-- The associator axiom of a pseudofunctor solved for the inverse constraint at `(u, v ⊙ w)`: the inverse constraints at
`(v, w)` (under `F u`), at `(u, v)` (over `F w`) and at `(u ⊙ v, w)`, with the associator of the target between, are the
inverse constraint at `(u, v ⊙ w)` followed by `F(a⁻¹_{u,v,w})`. -/
@[reassoc]
theorem mapComp_inv_assoc {a b c d : A} (u : a ⟶ b) (v : b ⟶ c) (w : c ⟶ d) :
    F.map u ◁ (F.mapComp v w).hom ≫ (α_ (F.map u) (F.map v) (F.map w)).inv ≫ (F.mapComp u v).inv ▷ F.map w ≫
        (F.mapComp (u ≫ v) w).inv =
      (F.mapComp u (v ≫ w)).inv ≫ F.map₂ (α_ u v w).inv := by
  rw [← cancel_mono (F.map₂ (α_ u v w).hom)]
  conv_rhs => rw [Category.assoc, ← F.map₂_comp, Iso.inv_hom_id, F.map₂_id, Category.comp_id]
  rw [F.map₂_associator]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc, whiskerLeft_hom_inv_assoc]

end Cattrace.Pseudofunctor

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `compTensorLeftId f g (h ⊙ k)` through the cells at `h` and at `g ⊙ h`: split the slot (`tensorLeftComp⁻¹`), re-associate,
`compTensorLeftId f g h` on the left, `compTensorLeftId f (g ⊙ h) k`, then `U_f ⊗ a_{g,h,k}`. -/
theorem compTensorLeftId_comp {X X' Y Y' Y'' Y''' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') (k : Y'' ⟶ Y''') :
    compTensorLeftId f g (h ≫ k) =
      whiskerLeftIso (f ⊗ₘ g) (tensorLeftComp X' h k).symm ≪≫ (α_ (f ⊗ₘ g) (𝟙 X' ⊗ₘ h) (𝟙 X' ⊗ₘ k)).symm ≪≫
        whiskerRightIso (compTensorLeftId f g h) (𝟙 X' ⊗ₘ k) ≪≫ compTensorLeftId f (g ≫ h) k ≪≫
        (tensorFun B).map₂Iso (Iso.prod (Iso.refl f) (α_ g h k)) := by
  ext
  simp only [compTensorLeftId, tensorLeftComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom,
    Iso.refl_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [(tensorFun B).map₂_whiskerRight_comp_mapComp_inv_assoc]
  erw [mapComp_inv_assoc_assoc (tensorFun B) (f ×ₘ g) (𝟙 X' ×ₘ h) (𝟙 X' ×ₘ k)]
  rw [(tensorFun B).whiskerLeft_map₂_comp_mapComp_inv_assoc]
  simp only [← PrelaxFunctor.map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- `tensorIdCompLeft f g (h ⊙ k)` through the cells at `h` and at `g ⊙ h`: split the second block (`compTensorLeftId⁻¹`),
re-associate, `tensorIdCompLeft f g h` on the left, `compTensorLeftId f (g ⊙ h) k`, then `U_f ⊗ a_{g,h,k}`. -/
theorem tensorIdCompLeft_comp {X X' Y Y' Y'' Y''' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') (k : Y'' ⟶ Y''') :
    tensorIdCompLeft f g (h ≫ k) =
      whiskerLeftIso (𝟙 X ⊗ₘ g) (compTensorLeftId f h k).symm ≪≫ (α_ (𝟙 X ⊗ₘ g) (f ⊗ₘ h) (𝟙 X' ⊗ₘ k)).symm ≪≫
        whiskerRightIso (tensorIdCompLeft f g h) (𝟙 X' ⊗ₘ k) ≪≫ compTensorLeftId f (g ≫ h) k ≪≫
        (tensorFun B).map₂Iso (Iso.prod (Iso.refl f) (α_ g h k)) := by
  ext
  simp only [compTensorLeftId, tensorIdCompLeft, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom,
    Iso.refl_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [(tensorFun B).map₂_whiskerRight_comp_mapComp_inv_assoc]
  erw [mapComp_inv_assoc_assoc (tensorFun B) (𝟙 X ×ₘ g) (f ×ₘ h) (𝟙 X' ×ₘ k)]
  rw [(tensorFun B).whiskerLeft_map₂_comp_mapComp_inv_assoc]
  simp only [← PrelaxFunctor.map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp)

end Cattrace.MonoidalBicategory
