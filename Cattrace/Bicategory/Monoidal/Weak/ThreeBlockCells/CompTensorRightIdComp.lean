import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.CompTensorLeftIdComp

/-!
# The tensorator cells `compTensorRightId`, `tensorIdCompRight` at a composite first factor

(G3 hand MF, for G2's `lem_three_block_openings_sort_top_upper_levels`, Part B3°; the right-slot twins of MS's `CompTensorLeftIdComp`.)
`compTensorRightId f g h : (g ⊗ f) ⊙ (h ⊗ U_{X'}) ≅ (g ⊙ h) ⊗ f` and `tensorIdCompRight f g h : (g ⊗ U_X) ⊙ (h ⊗ f) ≅ (g ⊙ h) ⊗ f`
(`ShadowThreeBlockOpeningCells`) at a composite `h ⊙ k` in the slot are the cells at `h` and then at `g ⊙ h`, with the slot's
tensorator `tensorRightComp h k X'` splitting `(h ⊙ k) ⊗ U_{X'}` first and the associator of `⊙` inside `(−) ⊗ f` last: the
associator axiom `Pseudofunctor.map₂_associator` of `⊗` at `((g, f), (h, U), (k, U))`, resp. `((g, U), (h, f), (k, U))`, read through
`ρ_ f`, resp. `λ_ f`, and the unit coherences of `B` — the mirror of `compTensorLeftId_comp` / `tensorIdCompLeft_comp` under the dictionary
of `def_shadow_functor_either_side` (tensor factors reversed, slot `U ⊗ (−) ↔ (−) ⊗ U`). The generic
`Cattrace.Pseudofunctor.mapComp_inv_assoc` of MS's module is cited, not restated. Binder `[MonoidalBicategoryWeak B]`, every cell genuine,
no cast.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `compTensorRightId f g (h ⊙ k)` through the cells at `h` and at `g ⊙ h`: split the slot (`tensorRightComp⁻¹`), re-associate,
`compTensorRightId f g h` on the left, `compTensorRightId f (g ⊙ h) k`, then `a_{g,h,k} ⊗ U_f`. Mirror of `compTensorLeftId_comp`. -/
theorem compTensorRightId_comp {X X' Y Y' Y'' Y''' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') (k : Y'' ⟶ Y''') :
    compTensorRightId f g (h ≫ k) =
      whiskerLeftIso (g ⊗ₘ f) (tensorRightComp h k X').symm ≪≫ (α_ (g ⊗ₘ f) (h ⊗ₘ 𝟙 X') (k ⊗ₘ 𝟙 X')).symm ≪≫
        whiskerRightIso (compTensorRightId f g h) (k ⊗ₘ 𝟙 X') ≪≫ compTensorRightId f (g ≫ h) k ≪≫
        (tensorFun B).map₂Iso (Iso.prod (α_ g h k) (Iso.refl f)) := by
  ext
  simp only [compTensorRightId, tensorRightComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom,
    Iso.refl_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [(tensorFun B).map₂_whiskerRight_comp_mapComp_inv_assoc]
  erw [mapComp_inv_assoc_assoc (tensorFun B) (g ×ₘ f) (h ×ₘ 𝟙 X') (k ×ₘ 𝟙 X')]
  rw [(tensorFun B).whiskerLeft_map₂_comp_mapComp_inv_assoc]
  simp only [← PrelaxFunctor.map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- `tensorIdCompRight f g (h ⊙ k)` through the cells at `h` and at `g ⊙ h`: split the second block (`compTensorRightId⁻¹`),
re-associate, `tensorIdCompRight f g h` on the left, `compTensorRightId f (g ⊙ h) k`, then `a_{g,h,k} ⊗ U_f`. Mirror of
`tensorIdCompLeft_comp`. -/
theorem tensorIdCompRight_comp {X X' Y Y' Y'' Y''' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') (k : Y'' ⟶ Y''') :
    tensorIdCompRight f g (h ≫ k) =
      whiskerLeftIso (g ⊗ₘ 𝟙 X) (compTensorRightId f h k).symm ≪≫ (α_ (g ⊗ₘ 𝟙 X) (h ⊗ₘ f) (k ⊗ₘ 𝟙 X')).symm ≪≫
        whiskerRightIso (tensorIdCompRight f g h) (k ⊗ₘ 𝟙 X') ≪≫ compTensorRightId f (g ≫ h) k ≪≫
        (tensorFun B).map₂Iso (Iso.prod (α_ g h k) (Iso.refl f)) := by
  ext
  simp only [compTensorRightId, tensorIdCompRight, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom,
    Iso.refl_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [(tensorFun B).map₂_whiskerRight_comp_mapComp_inv_assoc]
  erw [mapComp_inv_assoc_assoc (tensorFun B) (g ×ₘ 𝟙 X) (h ×ₘ f) (k ×ₘ 𝟙 X')]
  rw [(tensorFun B).whiskerLeft_map₂_comp_mapComp_inv_assoc]
  simp only [← PrelaxFunctor.map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp)

end Cattrace.MonoidalBicategory
