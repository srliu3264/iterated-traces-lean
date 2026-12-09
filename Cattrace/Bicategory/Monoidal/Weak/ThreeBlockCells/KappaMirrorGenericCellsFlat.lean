import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCellsComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCells2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SplitGenericCellsFlatMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocSlotComp

/-!
# S2° for the generic upper κ°-cells `k2MirrorGen`, `k3MirrorGen`, `k8MirrorGen` at a composite box, flattened along a word
(G3 hand MF; toolkit part of `lem_three_block_s2_cells`, for `lem_three_block_openings_sort_top_upper_levels`)

The MIRROR of MS's `KappaGenericCellsComp`: the generic cells `k2MirrorGen W f` (`R•` at `f` in the slot `U_W ⊗ (−)`),
`k3MirrorGen W C f` (the interchange of `f` and `C` in the slot) and `k8MirrorGen W f Z` (`a` at `(U_W, f, U_Z)` inverted) of
`KappaMirrorGenericCells(2)` at a composite box `f ≫ g`, as the pasting of the cells at `f` and at `g` — `k2MirrorGen_comp_hom`
(`postcomp_naturality_comp` of `R• = (runitEquiv B).inv` whiskered by `tensorLeft W`, the constraints `rightUnitSource_mapComp`,
`tensorLeft_mapComp_eq`; the generic form of the landed instance `UpperCellsComp.k2Mirror_comp_hom`), `k3MirrorGen_comp_hom` (the
hom form of the landed `k3MirrorGen_comp_inv`), `k8MirrorGen_comp_hom` (the inverse of `assocNat_id_comp_id_hom`, `AssocSlotComp`) —
and as families with the composition law (`Cattrace.Pseudofunctor.CompCells`): `k2MirrorCells W`, `k3MirrorCells W C`, `k8MirrorCells W Z`
(the cell of the last is `assocNat (𝟙 W) f (𝟙 Z)`, `k8MirrorGen` its inverse, as the lower `k8Cells`). Their flattenings along a word
`w` (`k2MirrorFlat`, `k3MirrorFlat`, `k8MirrorFlat`, 1-cells written out in su's left-slot alias `wordL` and MS's `wordRL`/`wordLR`)
and the ONE-REWRITE forms `k2MirrorGen_eval_hom`, `k3MirrorGen_eval_hom`, `k8MirrorGen_eval_hom` (the cell at `w.eval` is the split
of the box in front — `splitLeft`, `splitRightLeft`, `splitLeftRight` — the cells at the factors, the merge behind): sort_top_upper's
Part A° (the k2°/k3°/k8° runs at the seven factors of `F`) in three rewrites. Dictionary (UPPER_NOTES §1): `tensorRight W ↔ tensorLeft W`,
`L• ↔ R•`, `leftUnitSource ↔ rightUnitSource`, `(f ⊗ₘ 𝟙 W) ↔ (𝟙 W ⊗ₘ f)`, `tensorRightComp f g W ↔ tensorLeftComp W f g`, `a• ↔ a`.
Every cell genuine; `[MonoidalBicategoryStruct B]` except the k3° section (`[MonoidalBicategoryWeak B]`, as `k3MirrorGen`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

section K2

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- S2° for `k2MirrorGen` at a composite box `f ≫ g`, the constraint of the target `(− ⊗ I)` in the slot on the left (the shape of
`StrongTrans.naturality_comp`): `postcomp_naturality_comp` of the whiskered `R•`, with `Pseudofunctor.id_mapComp`,
`rightUnitSource_mapComp` and `tensorLeft_mapComp_eq` (the generic form of `UpperCellsComp.k2Mirror_comp_hom`). -/
theorem k2MirrorGen_comp_hom_left (W : B) {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (k2MirrorGen W (f ≫ g)).hom ≫
        (𝟙 W ⊗ₘ runitInv X) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorRightComp f g (unitObj B)).inv) ≫
          (tensorLeftComp W (f ⊗ₘ 𝟙 (unitObj B)) (g ⊗ₘ 𝟙 (unitObj B))).inv) =
      (tensorLeftComp W f g).inv ▷ (𝟙 W ⊗ₘ runitInv Z) ≫ (α_ _ _ _).hom ≫
        (𝟙 W ⊗ₘ f) ◁ (k2MirrorGen W g).hom ≫ (α_ _ _ _).inv ≫
        (k2MirrorGen W f).hom ▷ (𝟙 W ⊗ₘ (g ⊗ₘ 𝟙 (unitObj B))) ≫ (α_ _ _ _).hom := by
  have h := postcomp_naturality_comp (runitEquiv B).inv (tensorLeft W) f g
  simp only [k2MirrorGen, postcompNaturality, tensorLeft_mapComp_eq]
  simp only [tensorLeft_mapComp_eq, Iso.symm_hom, Iso.symm_inv, rightUnitSource_mapComp, Pseudofunctor.id_mapComp,
    Iso.refl_hom, tensorLeft_map₂] at h
  erw [PrelaxFunctor.map₂_id, Category.id_comp] at h
  exact h

/-- S2° for `k2MirrorGen` at a composite box `f ≫ g`, the constraints solved to the right: the cell at `f ≫ g` is the tensorator
`tensorLeftComp W f g` splitting the box, the cell at `g`, the cell at `f`, and the merge of `(U_W ⊗ (f ⊗ U_I)) ⊙ (U_W ⊗ (g ⊗ U_I))`
into `U_W ⊗ ((f ≫ g) ⊗ U_I)` (`tensorLeftComp`, then `tensorRightComp f g I` in the slot). Mirror of `k2Gen_comp_hom`. -/
theorem k2MirrorGen_comp_hom (W : B) {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (k2MirrorGen W (f ≫ g)).hom =
      (tensorLeftComp W f g).inv ▷ (𝟙 W ⊗ₘ runitInv Z) ≫ (α_ _ _ _).hom ≫
        (𝟙 W ⊗ₘ f) ◁ (k2MirrorGen W g).hom ≫ (α_ _ _ _).inv ≫
        (k2MirrorGen W f).hom ▷ (𝟙 W ⊗ₘ (g ⊗ₘ 𝟙 (unitObj B))) ≫ (α_ _ _ _).hom ≫
        (𝟙 W ⊗ₘ runitInv X) ◁ ((tensorLeftComp W (f ⊗ₘ 𝟙 (unitObj B)) (g ⊗ₘ 𝟙 (unitObj B))).hom ≫
          (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorRightComp f g (unitObj B)).hom)) := by
  have hK : (𝟙 W ⊗ₘ runitInv X) ◁ ((tensorLeftComp W (f ⊗ₘ 𝟙 (unitObj B)) (g ⊗ₘ 𝟙 (unitObj B))).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorRightComp f g (unitObj B)).hom)) =
      (whiskerLeftIso (𝟙 W ⊗ₘ runitInv X)
        ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (tensorRightComp f g (unitObj B)).symm) ≪≫
          (tensorLeftComp W (f ⊗ₘ 𝟙 (unitObj B)) (g ⊗ₘ 𝟙 (unitObj B))).symm)).inv := by
    simp
  rw [hK]
  simp only [← Category.assoc]
  rw [Iso.eq_comp_inv]
  simp only [Category.assoc, whiskerLeftIso_hom, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.symm_hom,
    Iso.refl_hom]
  exact k2MirrorGen_comp_hom_left W f g

/-- (k2°) as a family of cells with the composition law (`Cattrace.Pseudofunctor.CompCells`): between the pseudofunctors
`U_W ⊗ −` and `U_W ⊗ (− ⊗ U_I)`, components `U_W ⊗ R•_X`, cells `k2MirrorGen W f`, law `k2MirrorGen_comp_hom`. Mirror of `k2Cells`. -/
@[reducible] def k2MirrorCells (W : B) :
    Cattrace.Pseudofunctor.CompCells (tensorLeft W) ((tensorRight (unitObj B)).comp (tensorLeft W)) where
  app X := 𝟙 W ⊗ₘ runitInv X
  cell f := k2MirrorGen W f
  cell_comp f g := by
    simp only [Pseudofunctor.comp_mapComp, tensorRight_mapComp_eq, tensorLeft_mapComp_eq, Iso.symm_hom]
    exact k2MirrorGen_comp_hom W f g

@[simp] theorem k2MirrorCells_app (W X : B) : (k2MirrorCells W).app X = 𝟙 W ⊗ₘ runitInv X := rfl

@[simp] theorem k2MirrorCells_cell (W : B) {X Y : B} (f : X ⟶ Y) : (k2MirrorCells W).cell f = k2MirrorGen W f := rfl

/-- The cells `k2MirrorGen W fᵢ` at the factors of `w`, pasted (`(k2MirrorCells W).flatIso w`), 1-cells written out
(`wordL` = su's left-slot alias, `wordRL W I` = MS's). Mirror of `k2Flat`. -/
abbrev k2MirrorFlat (W : B) {X Y : B} (w : Word X Y) :
    wordL W w ≫ (𝟙 W ⊗ₘ runitInv Y) ≅ (𝟙 W ⊗ₘ runitInv X) ≫ wordRL W (unitObj B) w :=
  (k2MirrorCells W).flatIso w

/-- (k2°) at a bracketed composite `w`, flattened: the tensorators splitting `U_W ⊗ w.eval` in front (`splitLeft`), the cells
`k2MirrorGen W fᵢ` at the factors (last factor first, associators of `⊙` only), the tensorators merging `U_W ⊗ (fᵢ ⊗ U_I)` behind
(`splitRightLeft W I`). Mirror of `k2Gen_eval_hom`. -/
theorem k2MirrorGen_eval_hom (W : B) {X Y : B} (w : Word X Y) :
    (k2MirrorGen W w.eval).hom =
      (splitLeft W w).hom ▷ (𝟙 W ⊗ₘ runitInv Y) ≫ (k2MirrorFlat W w).hom ≫
        (𝟙 W ⊗ₘ runitInv X) ◁ (splitRightLeft W (unitObj B) w).inv := by
  simp only [k2MirrorFlat, CompCells.flatIso_hom]
  exact (k2MirrorCells W).cell_eval_hom w

end K2

section K3

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- S2° for `k3MirrorGen` at a composite box `f ≫ g`, the constraints solved to the right (the hom form of the landed
`k3MirrorGen_comp_inv`, `KappaMirrorGenericCells`): the box `U_W ⊗ ((f ≫ g) ⊗ U_I)` split in front (`tensorRightComp f g I` in the
slot, then `tensorLeftComp W`), the cell at `g`, the cell at `f`, the box `U_W ⊗ ((f ≫ g) ⊗ U_{A⊗A'})` merged behind. Mirror of
`k3Gen_comp_hom`. -/
theorem k3MirrorGen_comp_hom (W : B) {A A' : B} (C : unitObj B ⟶ A ⊗ A') {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (k3MirrorGen W C (f ≫ g)).hom =
      ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorRightComp f g (unitObj B)).inv) ≫
          (tensorLeftComp W (f ⊗ₘ 𝟙 (unitObj B)) (g ⊗ₘ 𝟙 (unitObj B))).inv) ▷ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ C)) ≫
        (α_ _ _ _).hom ≫ (𝟙 W ⊗ₘ (f ⊗ₘ 𝟙 (unitObj B))) ◁ (k3MirrorGen W C g).hom ≫ (α_ _ _ _).inv ≫
        (k3MirrorGen W C f).hom ▷ (𝟙 W ⊗ₘ (g ⊗ₘ 𝟙 (A ⊗ A'))) ≫ (α_ _ _ _).hom ≫
        (𝟙 W ⊗ₘ (𝟙 X ⊗ₘ C)) ◁ ((tensorLeftComp W (f ⊗ₘ 𝟙 (A ⊗ A')) (g ⊗ₘ 𝟙 (A ⊗ A'))).hom ≫
          (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorRightComp f g (A ⊗ A')).hom)) := by
  have hQ : (k3MirrorGen W C (f ≫ g)).symm =
      whiskerLeftIso (𝟙 W ⊗ₘ (𝟙 X ⊗ₘ C))
          ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (tensorRightComp f g (A ⊗ A')).symm) ≪≫
            (tensorLeftComp W (f ⊗ₘ 𝟙 (A ⊗ A')) (g ⊗ₘ 𝟙 (A ⊗ A'))).symm) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (k3MirrorGen W C f).symm (𝟙 W ⊗ₘ (g ⊗ₘ 𝟙 (A ⊗ A'))) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (𝟙 W ⊗ₘ (f ⊗ₘ 𝟙 (unitObj B))) (k3MirrorGen W C g).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (tensorLeftComp W (f ⊗ₘ 𝟙 (unitObj B)) (g ⊗ₘ 𝟙 (unitObj B)) ≪≫
          (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (tensorRightComp f g (unitObj B)))) (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ C)) := by
    ext
    rw [Iso.symm_hom, k3MirrorGen_comp_inv]
    simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
      Iso.refl_hom, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [← Iso.symm_symm_eq (k3MirrorGen W C (f ≫ g)), hQ, Iso.symm_hom]
  simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv,
    Iso.refl_inv, whiskerLeft_comp, comp_whiskerRight, Category.assoc]

/-- (k3°) as a family of cells with the composition law: between `U_W ⊗ (− ⊗ U_I)` and `U_W ⊗ (− ⊗ U_{A⊗A'})`, components
`U_W ⊗ (U_X ⊗ C)`, cells `k3MirrorGen W C f`, law `k3MirrorGen_comp_hom`. Mirror of `k3Cells`. -/
@[reducible] def k3MirrorCells (W : B) {A A' : B} (C : unitObj B ⟶ A ⊗ A') :
    Cattrace.Pseudofunctor.CompCells ((tensorRight (unitObj B)).comp (tensorLeft W)) ((tensorRight (A ⊗ A')).comp (tensorLeft W)) where
  app X := 𝟙 W ⊗ₘ (𝟙 X ⊗ₘ C)
  cell f := k3MirrorGen W C f
  cell_comp f g := by
    simp only [Pseudofunctor.comp_mapComp, tensorRight_mapComp_eq, tensorLeft_mapComp_eq]
    exact k3MirrorGen_comp_hom W C f g

@[simp] theorem k3MirrorCells_app (W : B) {A A' : B} (C : unitObj B ⟶ A ⊗ A') (X : B) :
    (k3MirrorCells W C).app X = 𝟙 W ⊗ₘ (𝟙 X ⊗ₘ C) := rfl

@[simp] theorem k3MirrorCells_cell (W : B) {A A' : B} (C : unitObj B ⟶ A ⊗ A') {X Y : B} (f : X ⟶ Y) :
    (k3MirrorCells W C).cell f = k3MirrorGen W C f := rfl

/-- The cells `k3MirrorGen W C fᵢ` at the factors of `w`, pasted (`(k3MirrorCells W C).flatIso w`), 1-cells written out. Mirror of `k3Flat`. -/
abbrev k3MirrorFlat (W : B) {A A' : B} (C : unitObj B ⟶ A ⊗ A') {X Y : B} (w : Word X Y) :
    wordRL W (unitObj B) w ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ≅ (𝟙 W ⊗ₘ (𝟙 X ⊗ₘ C)) ≫ wordRL W (A ⊗ A') w :=
  (k3MirrorCells W C).flatIso w

/-- (k3°) at a bracketed composite `w`, flattened. Mirror of `k3Gen_eval_hom`. -/
theorem k3MirrorGen_eval_hom (W : B) {A A' : B} (C : unitObj B ⟶ A ⊗ A') {X Y : B} (w : Word X Y) :
    (k3MirrorGen W C w.eval).hom =
      (splitRightLeft W (unitObj B) w).hom ▷ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ≫ (k3MirrorFlat W C w).hom ≫
        (𝟙 W ⊗ₘ (𝟙 X ⊗ₘ C)) ◁ (splitRightLeft W (A ⊗ A') w).inv := by
  simp only [k3MirrorFlat, CompCells.flatIso_hom]
  exact (k3MirrorCells W C).cell_eval_hom w

end K3

section K8

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- S2° for `k8MirrorGen` at a composite box `f ≫ g`: the inverse of `assocNat_id_comp_id_hom` (`AssocSlotComp`) with the factor cells
`(assocNat (𝟙 W) f (𝟙 Z)).inv = (k8MirrorGen W f Z).hom`. Mirror of `k8Gen_comp_hom`. -/
theorem k8MirrorGen_comp_hom (W : B) {X Y V : B} (f : X ⟶ Y) (g : Y ⟶ V) (Z : B) :
    (k8MirrorGen W (f ≫ g) Z).hom =
      assoc W X Z ◁ ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorRightComp f g Z).inv) ≫
          (tensorLeftComp W (f ⊗ₘ 𝟙 Z) (g ⊗ₘ 𝟙 Z)).inv) ≫ (α_ _ _ _).inv ≫
        (k8MirrorGen W f Z).hom ▷ (𝟙 W ⊗ₘ (g ⊗ₘ 𝟙 Z)) ≫ (α_ _ _ _).hom ≫
        ((𝟙 W ⊗ₘ f) ⊗ₘ 𝟙 Z) ◁ (k8MirrorGen W g Z).hom ≫ (α_ _ _ _).inv ≫
        ((tensorRightComp (𝟙 W ⊗ₘ f) (𝟙 W ⊗ₘ g) Z).hom ≫
          (tensorFun B).map₂ ((tensorLeftComp W f g).hom ×ₘ 𝟙 (𝟙 Z))) ▷ assoc W V Z := by
  have hI : assocNat (𝟙 W) (f ≫ g) (𝟙 Z) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (tensorLeftComp W f g).symm (Iso.refl (𝟙 Z))) ≪≫
          (tensorRightComp (𝟙 W ⊗ₘ f) (𝟙 W ⊗ₘ g) Z).symm) (assoc W V Z) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso ((𝟙 W ⊗ₘ f) ⊗ₘ 𝟙 Z) (assocNat (𝟙 W) g (𝟙 Z)) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (assocNat (𝟙 W) f (𝟙 Z)) (𝟙 W ⊗ₘ (g ⊗ₘ 𝟙 Z)) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (assoc W X Z) (tensorLeftComp W (f ⊗ₘ 𝟙 Z) (g ⊗ₘ 𝟙 Z) ≪≫
          (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (tensorRightComp f g Z))) := by
    ext
    rw [assocNat_id_comp_id_hom]
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
      Iso.prod_hom, Iso.refl_hom]
  show (assocNat (𝟙 W) (f ≫ g) (𝟙 Z)).inv = _
  rw [hI]
  simp only [k8MirrorGen, Iso.symm_hom, Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, Category.assoc]

/-- The naturality of `a` at `(U_W, −, U_Z)` as a family of cells with the composition law: between `(U_W ⊗ −) ⊗ U_Z` and
`U_W ⊗ (− ⊗ U_Z)`, components `a_{W,X,Z}`, cells `assocNat (𝟙 W) f (𝟙 Z)` (so `k8MirrorGen W f Z` is the inverse cell), law
`assocNat_id_comp_id_hom`. Mirror of `k8Cells`. -/
@[reducible] def k8MirrorCells (W Z : B) :
    Cattrace.Pseudofunctor.CompCells ((tensorLeft W).comp (tensorRight Z)) ((tensorRight Z).comp (tensorLeft W)) where
  app X := assoc W X Z
  cell f := assocNat (𝟙 W) f (𝟙 Z)
  cell_comp f g := by
    simp only [Pseudofunctor.comp_mapComp, tensorRight_mapComp_eq, tensorLeft_mapComp_eq]
    exact assocNat_id_comp_id_hom f g

@[simp] theorem k8MirrorCells_app (W Z X : B) : (k8MirrorCells W Z).app X = assoc W X Z := rfl

@[simp] theorem k8MirrorCells_cell (W Z : B) {X Y : B} (f : X ⟶ Y) : (k8MirrorCells W Z).cell f = assocNat (𝟙 W) f (𝟙 Z) := rfl

/-- `k8MirrorGen W f Z` is the inverse of the cell of `k8MirrorCells`. -/
theorem k8MirrorGen_hom_eq (W : B) {X Y : B} (f : X ⟶ Y) (Z : B) : (k8MirrorGen W f Z).hom = ((k8MirrorCells W Z).cell f).inv := rfl

/-- The cells `assocNat (𝟙 W) fᵢ (𝟙 Z)` at the factors of `w`, pasted (`(k8MirrorCells W Z).flatIso w`; `k8MirrorGen W fᵢ Z` are their
inverses), 1-cells written out. Mirror of `k8Flat`. -/
abbrev k8MirrorFlat (W : B) {X Y : B} (w : Word X Y) (Z : B) :
    wordLR W Z w ≫ assoc W Y Z ≅ assoc W X Z ≫ wordRL W Z w :=
  (k8MirrorCells W Z).flatIso w

/-- (k8°) at a bracketed composite `w`, flattened (the `inv` form `CompCells.cell_eval_inv`): the tensorators splitting
`U_W ⊗ (w.eval ⊗ U_Z)` in front, the cells `k8MirrorGen W fᵢ Z` at the factors, the tensorators merging `(U_W ⊗ fᵢ) ⊗ U_Z` behind.
Mirror of `k8Gen_eval_hom`. -/
theorem k8MirrorGen_eval_hom (W : B) {X Y : B} (w : Word X Y) (Z : B) :
    (k8MirrorGen W w.eval Z).hom =
      assoc W X Z ◁ (splitRightLeft W Z w).hom ≫ (k8MirrorFlat W w Z).inv ≫ (splitLeftRight W Z w).inv ▷ assoc W Y Z :=
  (k8MirrorCells W Z).cell_eval_inv w
end K8

end Cattrace.MonoidalBicategory
