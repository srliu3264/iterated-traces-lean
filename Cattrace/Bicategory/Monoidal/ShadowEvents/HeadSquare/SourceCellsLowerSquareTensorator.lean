import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.TensorInterchange
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic

/-!
# Three facts about the tensorator of `⊗`: associativity in the letters of the merges, naturality in a passive block, conjugation

Three theorems, proved, no `sorry` (proved by SHEAF G1 hand HS for G4, 2026-12-02). Generic: no event, no datum, no braiding.
`⊗ : B × B ⟶ B` is the tensor pseudofunctor of a weak monoidal bicategory and its tensorator `χ` the constraint `mapComp`; `U_X` is the identity
1-cell, `⊙` the composition of 1-cells in diagrammatic order. The merges are the landed cells of
`Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells` and `Cattrace.Bicategory.Monoidal.ShadowRearrangement`:
`compTensorLeftId f g h : (f ⊗ g) ⊙ (U ⊗ h) ≅ f ⊗ (g ⊙ h)`, `compTensorRightId f g h : (g ⊗ f) ⊙ (h ⊗ U) ≅ (g ⊙ h) ⊗ f`,
`unitBlockMerge f g : (U ⊗ g) ⊙ (f ⊗ U) ≅ f ⊗ g`.

* `Pseudofunctor.mapComp_conj_assoc F p β` — for ANY pseudofunctor `F` between bicategories, composable 1-cells `p`, `q`, `s` and `p`, `q'`, `s'`,
  and a 2-cell `β : q ⊙ s ⟹ q' ⊙ s'`: the 2-cell `F β` between the constraints at `(q, s)` and `(q', s')`, whiskered by `F p` and placed between
  the constraints at `(p, q)` and `(p, q')`, is `F` applied to `a° ; (p ◁ β) ; a°⁻¹` between the constraints at `(p ⊙ q, s)` and `(p ⊙ q', s')`
  (`a°` the associator of the source bicategory). Proof: the associativity of the constraint (Mathlib's
  `Pseudofunctor.mapComp_assoc_left_hom`, `mapComp_assoc_right_hom`) and its naturality (`map₂_whisker_left`).
* `MonoidalBicategory.compTensorLeftId_compTensorRightId_mapComp c₁ c₂ u v` — the tensorator is associative at `(c₁, c₂) ⊙ (U, v) ⊙ (u, U)`,
  in the letters of the merges: `compTensorLeftId c₁ c₂ v` (before `u ⊗ U`), then `compTensorRightId (c₂ ⊙ v) c₁ u`, then the tensorator
  `χ_{(c₁,c₂),(u,v)}` splitting `(c₁ ⊙ u) ⊗ (c₂ ⊙ v)`, is `unitBlockMerge u v` behind `c₁ ⊗ c₂`. Proof: the merges unfolded to inverse
  tensorators followed by `⊗` applied to unitors; the 2-cells carried past the tensorators (`map₂_whisker_right`, `map₂_whisker_left`); the
  associativity of the tensorator (Mathlib's `Pseudofunctor.mapComp_assoc_left_inv`); what remains is `⊗` applied to two 2-cells of `B × B`
  that agree componentwise by coherence.
* `MonoidalBicategory.compTensorRightId_natural_passive φ g h` — `compTensorRightId f g h` is natural in its passive block `f`, at a 2-cell
  `φ : f ⟹ f'`. (The landed `compTensorRightId_natural`, `compTensorRightId_natural_left`,
  `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.CompTensorRightIdNatural`, are its naturalities in `h` and in `g`.) Proof: the landed
  `Pseudofunctor.map₂_whiskerRight_comp_mapComp_inv` (`Cattrace.Bicategory.Monoidal.TensorInterchange`) and the functoriality of `⊗` on
  2-cells.

**The class.** The first is stated for a pseudofunctor between arbitrary bicategories (namespace `Cattrace.Pseudofunctor`); the other
two are typed over and bind `MonoidalBicategoryWeak`.

**Source.** No document states them; they are formal consequences of the pseudofunctor axioms. The declaration docstring of the
second calls it the mirror of `compTensorRightId_compTensorLeftId_mapComp`: that is the same statement with the two tensor factors
exchanged, the lemma of the sister square of the mirror source cells
(`Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.SourceCellsMirrorSquareTensorator`), which this module does not import; neither
follows from the other, since a monoidal bicategory has no exchange of the two factors of `⊗`.

**The consumer.** `MonoidalBicategory.headSourceCellsLower_tensorators`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.SourceCellsLowerSquareLetters`) takes the second twice, the third once, and the
first at `F = ⊗`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace Pseudofunctor

variable {C : Type*} [Bicategory C] {D : Type*} [Bicategory D] (F : C ⥤ᵖ D)

/-- A 2-cell `β : q ⊙ s ⟹ q' ⊙ s'` between the constraints at `(q, s)` and `(q', s')`, behind `F p` and between the constraints at
`(p, q)` and `(p, q')`, is `a ; (p ◁ β) ; a⁻¹` between the constraints at `(p ⊙ q, s)` and `(p ⊙ q', s')`. -/
theorem mapComp_conj_assoc {a b c c' d : C} (p : a ⟶ b) {q : b ⟶ c} {s : c ⟶ d} {q' : b ⟶ c'} {s' : c' ⟶ d}
    (β : q ≫ s ⟶ q' ≫ s') :
    (F.mapComp p q).hom ▷ F.map s ≫ (α_ _ _ _).hom ≫ F.map p ◁ (F.mapComp q s).inv ≫ F.map p ◁ F.map₂ β ≫
        F.map p ◁ (F.mapComp q' s').hom ≫ (α_ _ _ _).inv ≫ (F.mapComp p q').inv ▷ F.map s' =
      (F.mapComp (p ≫ q) s).inv ≫ F.map₂ ((α_ p q s).hom ≫ p ◁ β ≫ (α_ p q' s').inv) ≫
        (F.mapComp (p ≫ q') s').hom := by
  rw [Iso.eq_inv_comp, F.mapComp_assoc_left_hom_assoc]
  simp only [Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, PrelaxFunctor.map₂_comp, Category.assoc]
  rw [F.map₂_whisker_left p β]
  simp only [Category.assoc]
  congr 3
  rw [Iso.eq_inv_comp, F.mapComp_assoc_right_hom_assoc]
  simp only [Iso.hom_inv_id_assoc, hom_inv_whiskerRight, Category.comp_id]

end Pseudofunctor

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The tensorator of `⊗` is associative at `(c₁, c₂) ⊙ (U_X, v) ⊙ (u, U_{Y'})`, in the letters of the merges: `compTensorLeftId`,
`compTensorRightId` and the tensorator `χ_{(c₁,c₂),(u,v)}` compose to `unitBlockMerge u v` behind `c₁ ⊗ c₂` (the mirror of
`compTensorRightId_compTensorLeftId_mapComp`). -/
theorem compTensorLeftId_compTensorRightId_mapComp {P Q X X' Y Y' : B} (c₁ : P ⟶ X) (c₂ : Q ⟶ Y) (u : X ⟶ X')
    (v : Y ⟶ Y') :
    (compTensorLeftId c₁ c₂ v).hom ▷ (u ⊗ₘ 𝟙 Y') ≫ (compTensorRightId (c₂ ≫ v) c₁ u).hom ≫
        ((tensorFun B).mapComp (c₁ ×ₘ c₂) (u ×ₘ v)).hom =
      (α_ (c₁ ⊗ₘ c₂) (𝟙 X ⊗ₘ v) (u ⊗ₘ 𝟙 Y')).hom ≫ (c₁ ⊗ₘ c₂) ◁ (unitBlockMerge u v).hom := by
  have c1 : ∀ {a b c : B × B} {x y : a ⟶ b} (η : x ⟶ y) (z : b ⟶ c),
      (tensorFun B).map₂ η ▷ (tensorFun B).map z =
        ((tensorFun B).mapComp x z).inv ≫ (tensorFun B).map₂ (η ▷ z) ≫ ((tensorFun B).mapComp y z).hom := by
    intros; rw [(tensorFun B).map₂_whisker_right]; simp
  have c2 : ∀ {a b c : B × B} (x : a ⟶ b) {y z : b ⟶ c} (η : y ⟶ z),
      (tensorFun B).map x ◁ (tensorFun B).map₂ η =
        ((tensorFun B).mapComp x y).inv ≫ (tensorFun B).map₂ (x ◁ η) ≫ ((tensorFun B).mapComp x z).hom := by
    intros; rw [(tensorFun B).map₂_whisker_left]; simp
  simp only [compTensorRightId, compTensorLeftId, unitBlockMerge, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom, Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  simp only [c1, c2, Category.assoc]
  rw [reassoc_of% ((tensorFun B).mapComp_assoc_left_inv (c₁ ×ₘ c₂) (𝟙 X ×ₘ v) (u ×ₘ 𝟙 Y'))]
  simp only [Iso.hom_inv_id_assoc]
  congr 3
  simp only [← Category.assoc, ← PrelaxFunctor.map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- `compTensorRightId f g h` is natural in the passive block `f`. -/
theorem compTensorRightId_natural_passive {X X' Y Y' Y'' : B} {f f' : X ⟶ X'} (φ : f ⟶ f') (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    (tensorFun B).map₂ (𝟙 g ×ₘ φ) ▷ (h ⊗ₘ 𝟙 X') ≫ (compTensorRightId f' g h).hom =
      (compTensorRightId f g h).hom ≫ (tensorFun B).map₂ (𝟙 (g ≫ h) ×ₘ φ) := by
  simp only [compTensorRightId, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    Category.assoc]
  rw [(tensorFun B).map₂_whiskerRight_comp_mapComp_inv_assoc, ← (tensorFun B).map₂_comp, ← (tensorFun B).map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp)

end MonoidalBicategory

end Cattrace
