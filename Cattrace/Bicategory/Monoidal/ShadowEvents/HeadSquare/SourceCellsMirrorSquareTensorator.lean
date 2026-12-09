import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic

/-!
# The tensorator of `⊗` is associative at `(c₁, c₂) ⊙ (u, U) ⊙ (U, v)`, in the letters of the merges

One theorem, proved, no `sorry` (proved by SHEAF G2 hand fc for G4, 2026-12-02):

`compTensorRightId_compTensorLeftId_mapComp (c₁ : P ⟶ X) (c₂ : Q ⟶ Y) (u : X ⟶ X') (v : Y ⟶ Y') :
  (compTensorRightId c₂ c₁ u).hom ▷ (𝟙 X' ⊗ₘ v) ≫ (compTensorLeftId (c₁ ≫ u) c₂ v).hom ≫ ((tensorFun B).mapComp (c₁ ×ₘ c₂) (u ×ₘ v)).hom =
    (α_ (c₁ ⊗ₘ c₂) (u ⊗ₘ 𝟙 Y) (𝟙 X' ⊗ₘ v)).hom ≫ (c₁ ⊗ₘ c₂) ◁ (blockUnitMerge u v).hom`.

In words, for four arbitrary 1-cells of a weak monoidal bicategory: merging `(c₁ ⊗ c₂) ⊙ (u ⊗ U_Y)` to `(c₁ ⊙ u) ⊗ c₂`
(`compTensorRightId c₂ c₁ u`), then `((c₁ ⊙ u) ⊗ c₂) ⊙ (U_{X'} ⊗ v)` to `(c₁ ⊙ u) ⊗ (c₂ ⊙ v)` (`compTensorLeftId (c₁ ≫ u) c₂ v`), then
splitting by the tensorator of `⊗` at `(c₁, c₂)`, `(u, v)`, is the merge `blockUnitMerge u v` of `(u ⊗ U_Y) ⊙ (U_{X'} ⊗ v)` behind
`c₁ ⊗ c₂`. The three merges are those of `Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells` (`compTensorRightId`,
`compTensorLeftId`) and `Cattrace.Bicategory.Monoidal.ShadowRearrangement` (`blockUnitMerge`): each is an inverse tensorator followed
by `⊗` applied to unitors of the bicategory.

**The class.** The theorem binds `MonoidalBicategoryWeak`; only the pseudofunctor `⊗ : B × B ⟶ B` (`tensorFun B`) is used.

**Proof.** Unfold the three merges; carry the 2-cells past the tensorators (Mathlib's `Pseudofunctor.map₂_whisker_right`,
`Pseudofunctor.map₂_whisker_left`); the associativity of the tensorator (Mathlib's `Pseudofunctor.mapComp_assoc_left_inv`) at
`(c₁, c₂)`, `(u, U_Y)`, `(U_{X'}, v)`; what remains is `⊗` applied to two 2-cells of `B × B` that agree componentwise: the right unitor
of `c₁ ⊙ u` against `c₁ ◁` the right unitor of `u`, and the triangle identity of the bicategory for `c₂`, `v`.

**Use.** `headSourceCellsMirrorSquare` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.SourceCellsMirrorSquare`) uses it at
the two sources and the two boxes of the mirror opening: `c₁ = c_R`, `c₂ = c_S`, `u = U_{R'} ⊗ M`, `v = U_{S'} ⊗ N`.

**Source.** No document states it; it is a coherence statement of the pseudofunctor `⊗`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The tensorator of `⊗` is associative at `(c₁, c₂) ⊙ (u, U_Y) ⊙ (U_{X'}, v)`, in the letters of the merges: `compTensorRightId`,
`compTensorLeftId` and the tensorator `χ_{(c₁,c₂),(u,v)}` compose to `blockUnitMerge u v` behind `c₁ ⊗ c₂`. -/
theorem compTensorRightId_compTensorLeftId_mapComp {P Q X X' Y Y' : B} (c₁ : P ⟶ X) (c₂ : Q ⟶ Y) (u : X ⟶ X')
    (v : Y ⟶ Y') :
    (compTensorRightId c₂ c₁ u).hom ▷ (𝟙 X' ⊗ₘ v) ≫ (compTensorLeftId (c₁ ≫ u) c₂ v).hom ≫
        ((tensorFun B).mapComp (c₁ ×ₘ c₂) (u ×ₘ v)).hom =
      (α_ (c₁ ⊗ₘ c₂) (u ⊗ₘ 𝟙 Y) (𝟙 X' ⊗ₘ v)).hom ≫ (c₁ ⊗ₘ c₂) ◁ (blockUnitMerge u v).hom := by
  have c1 : ∀ {a b c : B × B} {x y : a ⟶ b} (η : x ⟶ y) (z : b ⟶ c),
      (tensorFun B).map₂ η ▷ (tensorFun B).map z =
        ((tensorFun B).mapComp x z).inv ≫ (tensorFun B).map₂ (η ▷ z) ≫ ((tensorFun B).mapComp y z).hom := by
    intros; rw [(tensorFun B).map₂_whisker_right]; simp
  have c2 : ∀ {a b c : B × B} (x : a ⟶ b) {y z : b ⟶ c} (η : y ⟶ z),
      (tensorFun B).map x ◁ (tensorFun B).map₂ η =
        ((tensorFun B).mapComp x y).inv ≫ (tensorFun B).map₂ (x ◁ η) ≫ ((tensorFun B).mapComp x z).hom := by
    intros; rw [(tensorFun B).map₂_whisker_left]; simp
  simp only [compTensorRightId, compTensorLeftId, blockUnitMerge, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom, Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  simp only [c1, c2, Category.assoc]
  rw [reassoc_of% ((tensorFun B).mapComp_assoc_left_inv (c₁ ×ₘ c₂) (u ×ₘ 𝟙 Y) (𝟙 X' ×ₘ v))]
  simp only [Iso.hom_inv_id_assoc]
  congr 3
  simp only [← Category.assoc, ← PrelaxFunctor.map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp)

end MonoidalBicategory

end Cattrace
