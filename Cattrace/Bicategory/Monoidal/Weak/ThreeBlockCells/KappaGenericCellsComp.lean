import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitNatComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocInvSlotComp
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.StrongTransWhisker
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeTrans
import Cattrace.Bicategory.StrongTransNaturalityFlat

/-!
# S2° for the generic lower κ-cells: `k2Gen`, `k8Gen` at a composite box (G3 hand MS; brick for `lem_three_block_openings_sort_top`)

The generic cells `k2Gen W f` (`L•` at `f` under `− ⊗ 𝟙 W`) and `k8Gen Z f W` (`a•` at `(U_Z, f, U_W)`) of
`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCells` at a composite box `f ≫ g`, as the pasting of the
cells at `f` and at `g`: `k2Gen W f` is the pseudonaturality cell at `f` of `L• = (lunitEquiv B).inv : 1 ⟶ (I ⊗ −)`
whiskered by the pseudofunctor `tensorRight W` (`Cattrace.Pseudofunctor.StrongTrans.postcompNaturality`,
`k2Gen_eq_postcompNaturality`), so its S2° is `postcomp_naturality_comp` with the constraints of `1` (identity), of
`I ⊗ −` (`leftUnitSource_mapComp`: `tensorLeftComp I f g`) and of `− ⊗ W` (`tensorRight_mapComp_eq`: `tensorRightComp f g W`)
read off (`k2Gen_comp_hom`, the constraints solved to the right); `k8Gen Z (f ≫ g) W` is `assocInvNat_id_comp_id_inv`
(`AssocInvSlotComp`) with the factor cells written as `k8Gen` (`k8Gen_comp_hom`). Mirror of rightB's upper corollaries
`k2Mirror_comp_hom`, `k8Mirror_comp_inv` (`Weak/ThreeBlockOpenings/UpperCellsComp`); lower side, no shadow data (generic in
the factor, as `CELL_ORDER.md` §1a asks). Every cell genuine; `[MonoidalBicategoryStruct B]`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The `hom` of `k2Gen W f` written out (the tensorator, `L•`'s cell in the slot, the inverse tensorator). -/
theorem k2Gen_hom (W : B) {X Y : B} (f : X ⟶ Y) :
    (k2Gen W f).hom =
      (tensorRightComp f (lunitInv Y) W).hom ≫
        (tensorFun B).map₂ (((lunitEquiv B).inv.naturality f).hom ×ₘ 𝟙 (𝟙 W)) ≫
        (tensorRightComp (lunitInv X) (𝟙 (unitObj B) ⊗ₘ f) W).inv := rfl

/-- `k2Gen W f` is the pseudonaturality cell at `f` of `L• = (lunitEquiv B).inv` whiskered by `tensorRight W`
(`tensorRight_mapComp_eq`). -/
theorem k2Gen_eq_postcompNaturality (W : B) {X Y : B} (f : X ⟶ Y) :
    k2Gen W f = postcompNaturality (lunitEquiv B).inv (tensorRight W) f := by
  ext
  simp only [k2Gen, postcompNaturality, Iso.trans_hom, tensorRight_mapComp_eq]
  rfl

/-- S2° for `k2Gen` at a composite box `f ≫ g`, the constraint of the target `I ⊗ −` in the slot on the left (the shape
of `StrongTrans.naturality_comp`): `postcomp_naturality_comp` of the whiskered `L•`, with `Pseudofunctor.id_mapComp`,
`leftUnitSource_mapComp` and `tensorRight_mapComp_eq` (the pattern of rightB's `k2Mirror_comp_hom`). -/
theorem k2Gen_comp_hom_left (W : B) {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (k2Gen W (f ≫ g)).hom ≫
        (lunitInv X ⊗ₘ 𝟙 W) ◁ ((tensorFun B).map₂ ((tensorLeftComp (unitObj B) f g).inv ×ₘ 𝟙 (𝟙 W)) ≫
          (tensorRightComp (𝟙 (unitObj B) ⊗ₘ f) (𝟙 (unitObj B) ⊗ₘ g) W).inv) =
      (tensorRightComp f g W).inv ▷ (lunitInv Z ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        (f ⊗ₘ 𝟙 W) ◁ (k2Gen W g).hom ≫ (α_ _ _ _).inv ≫
        (k2Gen W f).hom ▷ ((𝟙 (unitObj B) ⊗ₘ g) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom := by
  rw [k2Gen_eq_postcompNaturality, k2Gen_eq_postcompNaturality, k2Gen_eq_postcompNaturality]
  have h := postcomp_naturality_comp (lunitEquiv B).inv (tensorRight W) f g
  simp only [postcompNaturality, Iso.symm_hom, tensorRight_mapComp_eq,
    Iso.symm_inv, leftUnitSource_mapComp, Pseudofunctor.id_mapComp, Iso.refl_hom, tensorRight_map₂] at h ⊢
  erw [PrelaxFunctor.map₂_id, Category.id_comp] at h
  exact h

/-- S2° for `k2Gen` at a composite box `f ≫ g`, the constraints solved to the right: the cell at `f ≫ g` is the tensorator
`tensorRightComp f g W` splitting the box, the cell at `g`, the cell at `f`, and the merge of `((U_I ⊗ f) ⊗ 𝟙 W) ⊙ ((U_I ⊗ g) ⊗ 𝟙 W)`
into `(U_I ⊗ (f ≫ g)) ⊗ 𝟙 W` (`tensorRightComp`, then `tensorLeftComp I f g` in the slot). -/
theorem k2Gen_comp_hom (W : B) {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (k2Gen W (f ≫ g)).hom =
      (tensorRightComp f g W).inv ▷ (lunitInv Z ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        (f ⊗ₘ 𝟙 W) ◁ (k2Gen W g).hom ≫ (α_ _ _ _).inv ≫
        (k2Gen W f).hom ▷ ((𝟙 (unitObj B) ⊗ₘ g) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        (lunitInv X ⊗ₘ 𝟙 W) ◁ ((tensorRightComp (𝟙 (unitObj B) ⊗ₘ f) (𝟙 (unitObj B) ⊗ₘ g) W).hom ≫
          (tensorFun B).map₂ ((tensorLeftComp (unitObj B) f g).hom ×ₘ 𝟙 (𝟙 W))) := by
  have hK : (lunitInv X ⊗ₘ 𝟙 W) ◁ ((tensorRightComp (𝟙 (unitObj B) ⊗ₘ f) (𝟙 (unitObj B) ⊗ₘ g) W).hom ≫
        (tensorFun B).map₂ ((tensorLeftComp (unitObj B) f g).hom ×ₘ 𝟙 (𝟙 W))) =
      (whiskerLeftIso (lunitInv X ⊗ₘ 𝟙 W)
        ((tensorFun B).map₂Iso (Iso.prod (tensorLeftComp (unitObj B) f g).symm (Iso.refl (𝟙 W))) ≪≫
          (tensorRightComp (𝟙 (unitObj B) ⊗ₘ f) (𝟙 (unitObj B) ⊗ₘ g) W).symm)).inv := by
    simp
  rw [hK]
  simp only [← Category.assoc]
  rw [Iso.eq_comp_inv]
  simp only [Category.assoc, whiskerLeftIso_hom, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.symm_hom,
    Iso.refl_hom]
  exact k2Gen_comp_hom_left W f g

/-- (k2) as a family of cells with the composition law (`Cattrace.Pseudofunctor.CompCells`): between the pseudofunctors
`− ⊗ 𝟙 W` and `(U_I ⊗ −) ⊗ 𝟙 W`, components `L•_X ⊗ 𝟙 W`, cells `k2Gen W f`, law `k2Gen_comp_hom`. -/
@[reducible] def k2Cells (W : B) : Cattrace.Pseudofunctor.CompCells (tensorRight W) ((tensorLeft (unitObj B)).comp (tensorRight W)) where
  app X := lunitInv X ⊗ₘ 𝟙 W
  cell f := k2Gen W f
  cell_comp f g := by
    simp only [Pseudofunctor.comp_mapComp, tensorRight_mapComp_eq, tensorLeft_mapComp_eq, Iso.symm_hom]
    exact k2Gen_comp_hom W f g

@[simp] theorem k2Cells_app (W X : B) : (k2Cells W).app X = lunitInv X ⊗ₘ 𝟙 W := rfl

@[simp] theorem k2Cells_cell (W : B) {X Y : B} (f : X ⟶ Y) : (k2Cells W).cell f = k2Gen W f := rfl

/-- `w` mapped factor by factor by `− ⊗ 𝟙 W` (`wordSplit (tensorRight W) w`), with the objects written out: `wordSplit` types
its words at `F.obj X`, which the `≪⊗≫` coherence instances and the `bicategory` tactic cannot unify with `X ⊗ W`
(`tensorRight` is not reducible); the aliases below carry the reduced objects in their declared types. -/
abbrev wordR (W : B) {X Y : B} (w : Word X Y) : X ⊗ W ⟶ Y ⊗ W := wordSplit (tensorRight W) w

/-- `w` mapped factor by factor by `(U_Z ⊗ −) ⊗ 𝟙 W`, objects written out. -/
abbrev wordLR (Z W : B) {X Y : B} (w : Word X Y) : (Z ⊗ X) ⊗ W ⟶ (Z ⊗ Y) ⊗ W :=
  wordSplit ((tensorLeft Z).comp (tensorRight W)) w

/-- `w` mapped factor by factor by `U_Z ⊗ (− ⊗ 𝟙 W)`, objects written out. -/
abbrev wordRL (Z W : B) {X Y : B} (w : Word X Y) : Z ⊗ (X ⊗ W) ⟶ Z ⊗ (Y ⊗ W) :=
  wordSplit ((tensorRight W).comp (tensorLeft Z)) w

/-- The tensorators splitting `w.eval ⊗ 𝟙 W` along the tree (`wordSplitIso (tensorRight W) w`), 1-cells written out. -/
abbrev splitRight (W : B) {X Y : B} (w : Word X Y) : (w.eval ⊗ₘ 𝟙 W) ≅ wordR W w :=
  wordSplitIso (tensorRight W) w

/-- The tensorators splitting `(U_Z ⊗ w.eval) ⊗ 𝟙 W` along the tree, 1-cells written out. -/
abbrev splitLeftRight (Z W : B) {X Y : B} (w : Word X Y) : ((𝟙 Z ⊗ₘ w.eval) ⊗ₘ 𝟙 W) ≅ wordLR Z W w :=
  wordSplitIso ((tensorLeft Z).comp (tensorRight W)) w

/-- The tensorators splitting `U_Z ⊗ (w.eval ⊗ 𝟙 W)` along the tree, 1-cells written out. -/
abbrev splitRightLeft (Z W : B) {X Y : B} (w : Word X Y) : (𝟙 Z ⊗ₘ (w.eval ⊗ₘ 𝟙 W)) ≅ wordRL Z W w :=
  wordSplitIso ((tensorRight W).comp (tensorLeft Z)) w

/-- The cells `k2Gen W fᵢ` at the factors of `w`, pasted (`(k2Cells W).flatIso w`), 1-cells written out. -/
abbrev k2Flat (W : B) {X Y : B} (w : Word X Y) :
    wordR W w ≫ (lunitInv Y ⊗ₘ 𝟙 W) ≅ (lunitInv X ⊗ₘ 𝟙 W) ≫ wordLR (unitObj B) W w :=
  (k2Cells W).flatIso w

/-- (k2) at a bracketed composite `w`, flattened: the tensorators splitting `w.eval ⊗ 𝟙 W` in front, the cells `k2Gen W fᵢ`
at the factors (last factor first, associators of `⊙` only), the tensorators merging `((U_I ⊗ fᵢ) ⊗ 𝟙 W)` behind. -/
theorem k2Gen_eval_hom (W : B) {X Y : B} (w : Word X Y) :
    (k2Gen W w.eval).hom =
      (splitRight W w).hom ▷ (lunitInv Y ⊗ₘ 𝟙 W) ≫ (k2Flat W w).hom ≫
        (lunitInv X ⊗ₘ 𝟙 W) ◁ (splitLeftRight (unitObj B) W w).inv := by
  simp only [k2Flat, CompCells.flatIso_hom]
  exact (k2Cells W).cell_eval_hom w

end Cattrace.MonoidalBicategory

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The `hom` of `k3Gen C f W` written out. -/
theorem k3Gen_hom {A A' X Y : B} (C : unitObj B ⟶ A ⊗ A') (f : X ⟶ Y) (W : B) :
    (k3Gen C f W).hom =
      (tensorRightComp (𝟙 (unitObj B) ⊗ₘ f) (C ⊗ₘ 𝟙 Y) W).hom ≫
        (tensorFun B).map₂ ((blockInterchange C f).hom ×ₘ 𝟙 (𝟙 W)) ≫
        (tensorRightComp (C ⊗ₘ 𝟙 X) (𝟙 (A ⊗ A') ⊗ₘ f) W).inv := rfl

/-- `k3Gen C f W` is the pseudonaturality cell at `f` of the interchange transformation `blockInterchangeTrans C :
I ⊗ − ⟶ (A ⊗ A') ⊗ −` (rightB's `BlockInterchangeTrans`) whiskered by `tensorRight W`. -/
theorem k3Gen_eq_postcompNaturality {A A' X Y : B} (C : unitObj B ⟶ A ⊗ A') (f : X ⟶ Y) (W : B) :
    k3Gen C f W = postcompNaturality (blockInterchangeTrans C) (tensorRight W) f := by
  ext
  simp only [k3Gen, postcompNaturality, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, tensorRight_mapComp_eq, blockInterchangeTrans_naturality]
  rfl

/-- S2° for `k3Gen` at a composite box `g₁ ≫ g₂`, the constraint of the target `(A ⊗ A') ⊗ −` in the slot on the left
(`postcomp_naturality_comp` of the whiskered interchange transformation, `tensorLeft_mapComp_eq`, `tensorRight_mapComp_eq`). -/
theorem k3Gen_comp_hom_left {A A' X Y Z : B} (C : unitObj B ⟶ A ⊗ A') (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z) (W : B) :
    (k3Gen C (g₁ ≫ g₂) W).hom ≫
        ((C ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 W) ◁ ((tensorFun B).map₂ ((tensorLeftComp (A ⊗ A') g₁ g₂).inv ×ₘ 𝟙 (𝟙 W)) ≫
          (tensorRightComp (𝟙 (A ⊗ A') ⊗ₘ g₁) (𝟙 (A ⊗ A') ⊗ₘ g₂) W).inv) =
      ((tensorFun B).map₂ ((tensorLeftComp (unitObj B) g₁ g₂).inv ×ₘ 𝟙 (𝟙 W)) ≫
          (tensorRightComp (𝟙 (unitObj B) ⊗ₘ g₁) (𝟙 (unitObj B) ⊗ₘ g₂) W).inv) ▷ ((C ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫
        (α_ _ _ _).hom ≫ ((𝟙 (unitObj B) ⊗ₘ g₁) ⊗ₘ 𝟙 W) ◁ (k3Gen C g₂ W).hom ≫ (α_ _ _ _).inv ≫
        (k3Gen C g₁ W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ g₂) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom := by
  rw [k3Gen_eq_postcompNaturality, k3Gen_eq_postcompNaturality, k3Gen_eq_postcompNaturality]
  have h := postcomp_naturality_comp (blockInterchangeTrans C) (tensorRight W) g₁ g₂
  simp only [postcompNaturality, Iso.symm_hom, tensorRight_mapComp_eq,
    Iso.symm_inv, tensorLeft_mapComp_eq, tensorRight_map₂,
    blockInterchangeTrans_naturality] at h ⊢
  exact h

/-- S2° for `k3Gen` at a composite box `g₁ ≫ g₂`, the constraints solved to the right. -/
theorem k3Gen_comp_hom {A A' X Y Z : B} (C : unitObj B ⟶ A ⊗ A') (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z) (W : B) :
    (k3Gen C (g₁ ≫ g₂) W).hom =
      ((tensorFun B).map₂ ((tensorLeftComp (unitObj B) g₁ g₂).inv ×ₘ 𝟙 (𝟙 W)) ≫
          (tensorRightComp (𝟙 (unitObj B) ⊗ₘ g₁) (𝟙 (unitObj B) ⊗ₘ g₂) W).inv) ▷ ((C ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫
        (α_ _ _ _).hom ≫ ((𝟙 (unitObj B) ⊗ₘ g₁) ⊗ₘ 𝟙 W) ◁ (k3Gen C g₂ W).hom ≫ (α_ _ _ _).inv ≫
        (k3Gen C g₁ W).hom ▷ ((𝟙 (A ⊗ A') ⊗ₘ g₂) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        ((C ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 W) ◁ ((tensorRightComp (𝟙 (A ⊗ A') ⊗ₘ g₁) (𝟙 (A ⊗ A') ⊗ₘ g₂) W).hom ≫
          (tensorFun B).map₂ ((tensorLeftComp (A ⊗ A') g₁ g₂).hom ×ₘ 𝟙 (𝟙 W))) := by
  have hK : ((C ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 W) ◁ ((tensorRightComp (𝟙 (A ⊗ A') ⊗ₘ g₁) (𝟙 (A ⊗ A') ⊗ₘ g₂) W).hom ≫
        (tensorFun B).map₂ ((tensorLeftComp (A ⊗ A') g₁ g₂).hom ×ₘ 𝟙 (𝟙 W))) =
      (whiskerLeftIso ((C ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 W)
        ((tensorFun B).map₂Iso (Iso.prod (tensorLeftComp (A ⊗ A') g₁ g₂).symm (Iso.refl (𝟙 W))) ≪≫
          (tensorRightComp (𝟙 (A ⊗ A') ⊗ₘ g₁) (𝟙 (A ⊗ A') ⊗ₘ g₂) W).symm)).inv := by
    simp
  rw [hK]
  simp only [← Category.assoc]
  rw [Iso.eq_comp_inv]
  simp only [Category.assoc, whiskerLeftIso_hom, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.symm_hom,
    Iso.refl_hom]
  exact k3Gen_comp_hom_left C g₁ g₂ W

/-- (k3) as a family of cells with the composition law: between `(U_I ⊗ −) ⊗ 𝟙 W` and `(U_{A⊗A'} ⊗ −) ⊗ 𝟙 W`, components
`(C ⊗ U_X) ⊗ 𝟙 W`, cells `k3Gen C f W`, law `k3Gen_comp_hom`. -/
@[reducible] def k3Cells {A A' : B} (C : unitObj B ⟶ A ⊗ A') (W : B) :
    Cattrace.Pseudofunctor.CompCells ((tensorLeft (unitObj B)).comp (tensorRight W)) ((tensorLeft (A ⊗ A')).comp (tensorRight W)) where
  app X := (C ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 W
  cell f := k3Gen C f W
  cell_comp f g := by
    simp only [Pseudofunctor.comp_mapComp, tensorRight_mapComp_eq, tensorLeft_mapComp_eq]
    exact k3Gen_comp_hom C f g W

@[simp] theorem k3Cells_app {A A' : B} (C : unitObj B ⟶ A ⊗ A') (W X : B) : (k3Cells C W).app X = (C ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 W := rfl

@[simp] theorem k3Cells_cell {A A' X Y : B} (C : unitObj B ⟶ A ⊗ A') (W : B) (f : X ⟶ Y) :
    (k3Cells C W).cell f = k3Gen C f W := rfl

/-- The cells `k3Gen C fᵢ W` at the factors of `w`, pasted (`(k3Cells C W).flatIso w`), 1-cells written out. -/
abbrev k3Flat {A A' X Y : B} (C : unitObj B ⟶ A ⊗ A') (w : Word X Y) (W : B) :
    wordLR (unitObj B) W w ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≅ ((C ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 W) ≫ wordLR (A ⊗ A') W w :=
  (k3Cells C W).flatIso w

/-- (k3) at a bracketed composite `w`, flattened. -/
theorem k3Gen_eval_hom {A A' X Y : B} (C : unitObj B ⟶ A ⊗ A') (w : Word X Y) (W : B) :
    (k3Gen C w.eval W).hom =
      (splitLeftRight (unitObj B) W w).hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ (k3Flat C w W).hom ≫
        ((C ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 W) ◁ (splitLeftRight (A ⊗ A') W w).inv := by
  simp only [k3Flat, CompCells.flatIso_hom]
  exact (k3Cells C W).cell_eval_hom w

end Cattrace.MonoidalBicategory

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- S2° for `k8Gen` at a composite box `f ≫ g`: `assocInvNat_id_comp_id_inv` (`AssocInvSlotComp`) with the factor cells
`(assocInvNat (𝟙 Z) f (𝟙 W)).inv = (k8Gen Z f W).hom`. -/
theorem k8Gen_comp_hom (Z : B) {X Y V : B} (f : X ⟶ Y) (g : Y ⟶ V) (W : B) :
    (k8Gen Z (f ≫ g) W).hom =
      assocInv Z X W ◁ ((tensorFun B).map₂ ((tensorLeftComp Z f g).inv ×ₘ 𝟙 (𝟙 W)) ≫
          (tensorRightComp (𝟙 Z ⊗ₘ f) (𝟙 Z ⊗ₘ g) W).inv) ≫ (α_ _ _ _).inv ≫
        (k8Gen Z f W).hom ▷ ((𝟙 Z ⊗ₘ g) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        (𝟙 Z ⊗ₘ (f ⊗ₘ 𝟙 W)) ◁ (k8Gen Z g W).hom ≫ (α_ _ _ _).inv ≫
        ((tensorLeftComp Z (f ⊗ₘ 𝟙 W) (g ⊗ₘ 𝟙 W)).hom ≫
          (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (tensorRightComp f g W).hom)) ▷ assocInv Z V W := by
  simp only [k8Gen, Iso.symm_hom]
  exact assocInvNat_id_comp_id_inv f g

/-- The naturality of `a•` at `(U_Z, −, U_W)` as a family of cells with the composition law: between `U_Z ⊗ (− ⊗ 𝟙 W)` and
`(U_Z ⊗ −) ⊗ 𝟙 W`, components `a•_{Z,X,W}`, cells `assocInvNat (𝟙 Z) f (𝟙 W)` (so `k8Gen Z f W` is the inverse cell), law MF's
`assocInvNat_id_comp_id_hom`. -/
@[reducible] def k8Cells (Z W : B) :
    Cattrace.Pseudofunctor.CompCells ((tensorRight W).comp (tensorLeft Z)) ((tensorLeft Z).comp (tensorRight W)) where
  app X := assocInv Z X W
  cell f := assocInvNat (𝟙 Z) f (𝟙 W)
  cell_comp f g := by
    simp only [Pseudofunctor.comp_mapComp, tensorRight_mapComp_eq, tensorLeft_mapComp_eq]
    exact assocInvNat_id_comp_id_hom f g

@[simp] theorem k8Cells_app (Z W X : B) : (k8Cells Z W).app X = assocInv Z X W := rfl

@[simp] theorem k8Cells_cell (Z W : B) {X Y : B} (f : X ⟶ Y) : (k8Cells Z W).cell f = assocInvNat (𝟙 Z) f (𝟙 W) := rfl

/-- `k8Gen Z f W` is the inverse of the cell of `k8Cells`. -/
theorem k8Gen_hom_eq (Z : B) {X Y : B} (f : X ⟶ Y) (W : B) : (k8Gen Z f W).hom = ((k8Cells Z W).cell f).inv := rfl

/-- The cells `assocInvNat (𝟙 Z) fᵢ (𝟙 W)` at the factors of `w`, pasted (`(k8Cells Z W).flatIso w`; `k8Gen Z fᵢ W` are their
inverses), 1-cells written out. -/
abbrev k8Flat (Z : B) {X Y : B} (w : Word X Y) (W : B) :
    wordRL Z W w ≫ assocInv Z Y W ≅ assocInv Z X W ≫ wordLR Z W w :=
  (k8Cells Z W).flatIso w

/-- (k8) at a bracketed composite `w`, flattened (the `inv` form `CompCells.cell_eval_inv`, since `k8Gen` is the inverse of the
naturality cell): the tensorators splitting `(U_Z ⊗ w.eval) ⊗ 𝟙 W` in front, the cells `k8Gen Z fᵢ W` at the factors, the
tensorators merging `U_Z ⊗ (fᵢ ⊗ 𝟙 W)` behind. -/
theorem k8Gen_eval_hom (Z : B) {X Y : B} (w : Word X Y) (W : B) :
    (k8Gen Z w.eval W).hom =
      assocInv Z X W ◁ (splitLeftRight Z W w).hom ≫ (k8Flat Z w W).inv ≫ (splitRightLeft Z W w).inv ▷ assocInv Z Y W :=
  (k8Cells Z W).cell_eval_inv w

end Cattrace.MonoidalBicategory
