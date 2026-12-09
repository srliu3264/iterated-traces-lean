import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.StrongTransWhisker
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeComp

/-!
# S2° toolkit (6): the interchange cells `blockInterchange f (−)` as a strong transformation `X ⊗ − ⟶ X' ⊗ −`

For a 1-cell `f : X ⟶ X'`, the cells `blockInterchange f g : (𝟙 X ⊗ₘ g) ≫ (f ⊗ₘ 𝟙 Y') ≅ (f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ g)` are the
pseudonaturality squares of the transformation `tensorLeft X ⟶ tensorLeft X'` (`TensorWith`) with components `f ⊗ₘ 𝟙 Y`:
its three axioms are the landed `blockInterchange_natural_right` (TensoratorCellsNatural), the unit identity
`blockInterchange_id_right_natId` (proved here from the pseudofunctor unit axioms of `⊗`) and the toolkit's
`blockInterchange_comp_right`. Packaging them as Mathlib's `StrongTrans` makes every slot cell built on
`blockInterchange f (−)` — the upper `k10Mirror dR dS N` (`f = dS.ev`), the lower `k3 dP.coev F`, the `w10`-cells — a
`postcompNaturality` of `StrongTransWhisker`, so that its S2° decomposition at a composite box is one instance of
`postcomp_naturality_comp` (as for `R•`, `L` in `UpperCellsComp`). Binder `MonoidalBicategoryWeak` (that of
`blockInterchange` after the generalization set). Registered in lean/.sandbox/G2/residue_design/BRICKS.md.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The interchange cell at the identity `𝟙 Y` is the unit bookkeeping `StrongTrans.naturality_id` asks for: the unit
constraints `ι_{X,Y}`, `ι_{X',Y}` of `⊗` and the unitors of `⊙` (`Pseudofunctor.mapComp_id_left_inv`,
`mapComp_id_right_hom`, then `λ_ f`, `ρ_ f`, `λ_ (𝟙 Y) = ρ_ (𝟙 Y)` cancel componentwise). The library states the same unit fact
as `Cattrace.MonoidalBicategory.blockInterchange_id_right_hom` / `blockInterchange_id_right` (Iso form with `unitSwapIso`) in
`SlotRemovalSteps` l. 451/467, in a `[MonoidalBicategory B]` section NOT re-bound by the Defs set (LATER set); this is the
`StrongTrans.naturality_id`-shaped form over the weak class, hence the `_natId` name; once that section is re-bound it becomes a
two-line corollary of `blockInterchange_id_right_hom`. -/
theorem blockInterchange_id_right_natId {X X' : B} (f : X ⟶ X') (Y : B) :
    (blockInterchange f (𝟙 Y)).hom ≫ (f ⊗ₘ 𝟙 Y) ◁ ((tensorFun B).mapId (X', Y)).hom =
      ((tensorFun B).mapId (X, Y)).hom ▷ (f ⊗ₘ 𝟙 Y) ≫ (λ_ (f ⊗ₘ 𝟙 Y)).hom ≫ (ρ_ (f ⊗ₘ 𝟙 Y)).inv := by
  have h1 : ((tensorFun B).mapComp (𝟙 X ×ₘ 𝟙 Y) (f ×ₘ 𝟙 Y)).inv =
      ((tensorFun B).mapId (X, Y)).hom ▷ (f ⊗ₘ 𝟙 Y) ≫ (λ_ (f ⊗ₘ 𝟙 Y)).hom ≫
        (tensorFun B).map₂ (λ_ (f ×ₘ 𝟙 Y)).inv :=
    (tensorFun B).mapComp_id_left_inv (f ×ₘ 𝟙 Y)
  have h2 : ((tensorFun B).mapComp (f ×ₘ 𝟙 Y) (𝟙 X' ×ₘ 𝟙 Y)).hom =
      (tensorFun B).map₂ (ρ_ (f ×ₘ 𝟙 Y)).hom ≫ (ρ_ (f ⊗ₘ 𝟙 Y)).inv ≫ (f ⊗ₘ 𝟙 Y) ◁ ((tensorFun B).mapId (X', Y)).inv :=
    (tensorFun B).mapComp_id_right_hom (f ×ₘ 𝟙 Y)
  simp only [blockInterchange, unitBlockMerge, blockUnitMerge, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Category.assoc]
  rw [h1, h2]
  simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  have e : (λ_ (f ×ₘ 𝟙 Y)).inv ≫ ((λ_ f).hom ×ₘ (ρ_ (𝟙 Y)).hom) ≫ ((ρ_ f).inv ×ₘ (λ_ (𝟙 Y)).inv) ≫
      (ρ_ (f ×ₘ 𝟙 Y)).hom = 𝟙 _ := by
    apply Prod.ext <;> simp
  rw [e, PrelaxFunctor.map₂_id, Category.id_comp]

/-- `blockInterchange_comp_right` in the form of `StrongTrans.naturality_comp`: the target constraint cancelled on the left side. -/
theorem blockInterchange_comp_right_cancel {X X' Y Y₁ Y' : B} (f : X ⟶ X') (g₁ : Y ⟶ Y₁) (g₂ : Y₁ ⟶ Y') :
    (blockInterchange f (g₁ ≫ g₂)).hom ≫ (f ⊗ₘ 𝟙 Y) ◁ (tensorLeftComp X' g₁ g₂).inv =
      (tensorLeftComp X g₁ g₂).inv ▷ (f ⊗ₘ 𝟙 Y') ≫ (α_ _ _ _).hom ≫
        (𝟙 X ⊗ₘ g₁) ◁ (blockInterchange f g₂).hom ≫ (α_ _ _ _).inv ≫
        (blockInterchange f g₁).hom ▷ (𝟙 X' ⊗ₘ g₂) ≫ (α_ _ _ _).hom := by
  rw [blockInterchange_comp_right, Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, whiskerLeft_hom_inv, Category.comp_id]

/-- `blockInterchange f (−)` as a strong transformation `X ⊗ − ⟶ X' ⊗ −` with components `f ⊗ₘ 𝟙 Y`. -/
@[simps]
def blockInterchangeTrans {X X' : B} (f : X ⟶ X') : (tensorLeft X).StrongTrans (tensorLeft X') where
  app Y := f ⊗ₘ 𝟙 Y
  naturality g := blockInterchange f g
  naturality_naturality η := blockInterchange_natural_right f η
  naturality_id Y := by
    rw [tensorLeft_mapId, tensorLeft_mapId]
    exact blockInterchange_id_right_natId f Y
  naturality_comp g₁ g₂ := by
    rw [tensorLeft_mapComp_eq, tensorLeft_mapComp_eq, Iso.symm_hom, Iso.symm_hom]
    exact blockInterchange_comp_right_cancel f g₁ g₂

end Cattrace.MonoidalBicategory
