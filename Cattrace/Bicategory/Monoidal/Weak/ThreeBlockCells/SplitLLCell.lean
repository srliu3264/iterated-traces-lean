import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.WordCell
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCellsFlatMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotCellsComp3

/-!
# The splits of two- and three-letter words in the slot `U_W ⊗ (U_V ⊗ (−))`, in tensorator letters

For the evaluation link (`EVAL_LINK_PLAN.md` §5e (f), step (2)): the top route's N3 merges `(U_{R'} ⊗ (U_R ⊗ a1)) ⊙ (U_{R'} ⊗ (U_R ⊗ e₂))`
(J1a, J1b) and splits `U_{R'} ⊗ (U_R ⊗ (l1 ⊙ l2 ⊙ E_ev))` (J3a, J3b) are su's `splitLL R R' w` (`BoxMoveGenericCellsFlatMirror`,
`wordSplitIso` of the composite `(tensorLeft R).comp (tensorLeft R')`) at the two- and three-letter words, written in `tensorLeftComp`
letters; with them N3's inner part reads as `wordCell` of that composite pseudofunctor. `compLL_map₂` is the composite's action on 2-cells.
Binder `MonoidalBicategoryWeak` (for `map₂_fst_id_comp`). G2 hand rightB, 2026-11-14.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor
open Cattrace.Pseudofunctor.StrongTrans (Word)

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] (V W : B)

/-- The composite `U_W ⊗ (U_V ⊗ (−))` on 2-cells. -/
theorem compLL_map₂ {X Y : B} {f g : X ⟶ Y} (θ : f ⟶ g) :
    ((tensorLeft V).comp (tensorLeft W)).map₂ θ =
      (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 V) ×ₘ θ)) := rfl

/-- The composite's tensorator at `f, g`: the outer `tensorLeftComp W`, then `U_W ⊗ (tensorLeftComp V f g)`. -/
theorem compLL_mapComp_inv {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (((tensorLeft V).comp (tensorLeft W)).mapComp f g).inv =
      (tensorLeftComp W (𝟙 V ⊗ₘ f) (𝟙 V ⊗ₘ g)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp V f g).hom) := by
  rw [Pseudofunctor.comp_mapComp]
  erw [Iso.trans_inv]
  simp only [PrelaxFunctor.map₂Iso_inv, tensorLeft_mapComp_eq, Iso.symm_inv, tensorLeft_map₂]
  rfl

theorem compLL_mapComp_hom {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (((tensorLeft V).comp (tensorLeft W)).mapComp f g).hom =
      (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp V f g).inv) ≫ (tensorLeftComp W (𝟙 V ⊗ₘ f) (𝟙 V ⊗ₘ g)).inv := by
  rw [Pseudofunctor.comp_mapComp]
  erw [Iso.trans_hom]
  simp only [PrelaxFunctor.map₂Iso_hom, tensorLeft_mapComp_eq, Iso.symm_hom, tensorLeft_map₂]
  rfl

/-- The merge of a two-letter word in the slot `U_W ⊗ (U_V ⊗ (−))`: N3's J1a then J1b. -/
theorem splitLL_two_inv {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (splitLL V W (.comp (.of f) (.of g))).inv =
      (tensorLeftComp W (𝟙 V ⊗ₘ f) (𝟙 V ⊗ₘ g)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp V f g).hom) := by
  show (wordSplitIso ((tensorLeft V).comp (tensorLeft W)) (.comp (.of f) (.of g))).inv = _
  rw [wordSplitIso_two, compLL_mapComp_inv]

theorem splitLL_two_hom {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (splitLL V W (.comp (.of f) (.of g))).hom =
      (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp V f g).inv) ≫ (tensorLeftComp W (𝟙 V ⊗ₘ f) (𝟙 V ⊗ₘ g)).inv := by
  show (wordSplitIso ((tensorLeft V).comp (tensorLeft W)) (.comp (.of f) (.of g))).hom = _
  rw [wordSplitIso_two, compLL_mapComp_hom]

/-- The split of a right-nested three-letter word in the slot `U_W ⊗ (U_V ⊗ (−))`: N3's J3a (`U_W ⊗ tensorLeftComp₃ V⁻¹`) then J3b
(`tensorLeftComp₃ W⁻¹`); the inner constraint passes the outer by the tensorator's naturality (`mapComp_naturality_right`). -/
theorem splitLL_three_hom {X Y Z T : B} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T) :
    (splitLL V W (.comp (.of f) (.comp (.of g) (.of h)))).hom =
      (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp₃ V f g h).inv) ≫
        (tensorLeftComp₃ W (𝟙 V ⊗ₘ f) (𝟙 V ⊗ₘ g) (𝟙 V ⊗ₘ h)).inv := by
  show (wordSplitIso ((tensorLeft V).comp (tensorLeft W)) (.comp (.of f) (.comp (.of g) (.of h)))).hom = _
  rw [wordSplitIso_three_hom, compLL_mapComp_hom, compLL_mapComp_hom]
  have nat : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ ((𝟙 V ⊗ₘ f) ◁ (tensorLeftComp V g h).inv)) ≫
      (tensorLeftComp W (𝟙 V ⊗ₘ f) ((𝟙 V ⊗ₘ g) ≫ (𝟙 V ⊗ₘ h))).inv =
    (tensorLeftComp W (𝟙 V ⊗ₘ f) (𝟙 V ⊗ₘ (g ≫ h))).inv ≫
      (𝟙 W ⊗ₘ (𝟙 V ⊗ₘ f)) ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp V g h).inv) := by
    have h0 := (tensorLeft W).toOplax.mapComp_naturality_right (𝟙 V ⊗ₘ f) (tensorLeftComp V g h).inv
    dsimp only [Pseudofunctor.toOplax] at h0
    rw [tensorLeft_mapComp_eq, tensorLeft_mapComp_eq] at h0
    simp only [Iso.symm_hom, tensorLeft_map₂, tensorLeft_map] at h0
    exact h0
  simp only [tensorLeftComp₃, Iso.trans_inv, whiskerLeftIso_inv]
  change ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp V f (g ≫ h)).inv) ≫
        (tensorLeftComp W (𝟙 V ⊗ₘ f) (𝟙 V ⊗ₘ (g ≫ h))).inv) ≫
      (𝟙 W ⊗ₘ (𝟙 V ⊗ₘ f)) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp V g h).inv) ≫
        (tensorLeftComp W (𝟙 V ⊗ₘ g) (𝟙 V ⊗ₘ h)).inv) =
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ ((tensorLeftComp V f (g ≫ h)).inv ≫ (𝟙 V ⊗ₘ f) ◁ (tensorLeftComp V g h).inv)) ≫
      (tensorLeftComp W (𝟙 V ⊗ₘ f) ((𝟙 V ⊗ₘ g) ≫ (𝟙 V ⊗ₘ h))).inv ≫
        (𝟙 W ⊗ₘ (𝟙 V ⊗ₘ f)) ◁ (tensorLeftComp W (𝟙 V ⊗ₘ g) (𝟙 V ⊗ₘ h)).inv
  rw [map₂_fst_id_comp]
  simp only [Category.assoc, whiskerLeft_comp]
  rw [reassoc_of% nat]

end Cattrace.MonoidalBicategory
