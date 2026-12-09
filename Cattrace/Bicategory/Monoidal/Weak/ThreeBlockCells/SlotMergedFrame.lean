import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.SlotUnitForms
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.CompTensorLeftIdComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenComp

/-!
# A walk in the slot `U_{X'} ⊗ (−)` beside a block `f`, in the slot form and in the merged form

(G2 hand lv; brick for `lem_three_block_openings_sort_bot_levels_coev`, step (B2); the generic form of the "cells through `C'_R`" of
`coevSGen`.) A 2-cell `θ` on a word of 1-cells `y₁ ⊙ y₂ ⊙ …` lifts into the slot `U_{X'} ⊗ (−)` beside a block `f : X ⟶ X'` in two ways:
the **slot form** `(f ⊗ U_Y) ⊙ (U_{X'} ⊗ y₁) ⊙ (U_{X'} ⊗ y₂) ⊙ …`, where the lift is `(U_{X'} ⊗ θ)` between the tensorators
`tensorLeftComp` (`slotLift₂₂` …), and the **merged form** `(f ⊗ y₁) ⊙ (U_{X'} ⊗ y₂) ⊙ …`, where a cell at the first letter is read
through `compTensorLeftId`/`tensorIdCompLeft` (`mergedK5`, `mergedUBM`: `coevSGen`'s cells k5 and `unitBlockMerge C'_S C'_R` "through
`C'_R`"). `blockUnitMerge_tensorLeftComp_compTensorLeftId` and `unitBlockMerge_blockUnitMerge_tensorIdCompLeft` are the two tensorator
identities relating them (the associator axiom `map₂_associator` of `⊗` — `mapComp_whiskerRight_assoc_hom`, `SlotUnitForms` — with the
naturality of its composition constraint — `mapComp_hom_comp_map₂_whiskerLeft`, `EvalGenComp` —, then coherence
in `B × B` componentwise); `k5_slot_merged`, `ubm_slot_merged` read the two cells in both forms; `slotFrame_eq_merged` is the whole walk:
a cell `B₁` after `y₁`, the cell `φ : y₁ ⊙ y₂ ⟶ g ⊙ y₃`, a cell `B₂` after `y₃`, the cell `ψ : y₃ ⊙ y₄ ⟶ y₅`, cells `B₃`, `B₄` after `y₅`
and a cell `τ` on the tail, in the merged form, equal `blockUnitMerge⁻¹`, the slot form of the walk, `blockInterchange⁻¹` (moving `g` out of
the slot), `blockUnitMerge` and `τ` — the cells beside the slot carried past the walk by `whisker_exchange`.
Source: Campbell–Ponto, proof of Proposition 6.11 (the naturality of the monoidal structure maps, used tacitly).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Lifts

variable (Z : B) {a b b' c d : B}

/-- The slot lift of a cell between two-letter composites: `U_Z ⊗ θ` between the tensorators. -/
def slotLift₂₂ {x : a ⟶ b} {y : b ⟶ c} {x' : a ⟶ b'} {y' : b' ⟶ c} (θ : x ≫ y ⟶ x' ≫ y') :
    (𝟙 Z ⊗ₘ x) ≫ (𝟙 Z ⊗ₘ y) ⟶ (𝟙 Z ⊗ₘ x') ≫ (𝟙 Z ⊗ₘ y') :=
  (tensorLeftComp Z x y).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ θ) ≫ (tensorLeftComp Z x' y').inv

/-- The slot lift of a cell from one letter to two. -/
def slotLift₁₂ {x : a ⟶ c} {x' : a ⟶ b'} {y' : b' ⟶ c} (θ : x ⟶ x' ≫ y') :
    (𝟙 Z ⊗ₘ x) ⟶ (𝟙 Z ⊗ₘ x') ≫ (𝟙 Z ⊗ₘ y') :=
  (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ θ) ≫ (tensorLeftComp Z x' y').inv

/-- The slot lift of a cell from two letters to one. -/
def slotLift₂₁ {x : a ⟶ b} {y : b ⟶ c} {x' : a ⟶ c} (θ : x ≫ y ⟶ x') :
    (𝟙 Z ⊗ₘ x) ≫ (𝟙 Z ⊗ₘ y) ⟶ 𝟙 Z ⊗ₘ x' :=
  (tensorLeftComp Z x y).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ θ)

/-- The slot lift of a cell from three letters to one. -/
def slotLift₃₁ {x : a ⟶ b} {y : b ⟶ c} {z : c ⟶ d} {x' : a ⟶ d} (θ : x ≫ y ≫ z ⟶ x') :
    (𝟙 Z ⊗ₘ x) ≫ (𝟙 Z ⊗ₘ y) ≫ (𝟙 Z ⊗ₘ z) ⟶ 𝟙 Z ⊗ₘ x' :=
  (tensorLeftComp₃ Z x y z).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ θ)

/-- The slot lift of a cell from one letter to three. -/
def slotLift₁₃ {x : a ⟶ d} {x' : a ⟶ b} {y' : b ⟶ c} {z' : c ⟶ d} (θ : x ⟶ x' ≫ y' ≫ z') :
    (𝟙 Z ⊗ₘ x) ⟶ (𝟙 Z ⊗ₘ x') ≫ (𝟙 Z ⊗ₘ y') ≫ (𝟙 Z ⊗ₘ z') :=
  (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ θ) ≫ (tensorLeftComp₃ Z x' y' z').inv

end Lifts

section Merged

variable {X X' Y A₁ A₂ A₃ G : B} (f : X ⟶ X')

/-- The merged form of a cell `φ : y₁ ⊙ y₂ ⟶ g ⊙ y₃` beside the block `f` (`coevSGen`'s k5 "through `C'_R`"):
`(f ⊗ y₁) ⊙ (U ⊗ y₂) ⟶ f ⊗ (y₁ ⊙ y₂) ⟶ f ⊗ (g ⊙ y₃) ⟶ (U ⊗ g) ⊙ (f ⊗ y₃)`. -/
def mergedK5 {y₁ : Y ⟶ A₁} {y₂ : A₁ ⟶ A₂} {g : Y ⟶ G} {y₃ : G ⟶ A₂} (φ : y₁ ≫ y₂ ⟶ g ≫ y₃) :
    (f ⊗ₘ y₁) ≫ (𝟙 X' ⊗ₘ y₂) ⟶ (𝟙 X ⊗ₘ g) ≫ (f ⊗ₘ y₃) :=
  (compTensorLeftId f y₁ y₂).hom ≫ (tensorFun B).map₂ (𝟙 f ×ₘ φ) ≫ (tensorIdCompLeft f g y₃).inv

/-- The merged form of a cell `ψ : y₃ ⊙ y₄ ⟶ y₅` beside the block `f` (`coevSGen`'s `unitBlockMerge` "through `C'_R`"):
`(f ⊗ y₃) ⊙ (U ⊗ y₄) ⟶ f ⊗ (y₃ ⊙ y₄) ⟶ f ⊗ y₅`. -/
def mergedUBM {y₃ : G ⟶ A₂} {y₄ : A₂ ⟶ A₃} {y₅ : G ⟶ A₃} (ψ : y₃ ≫ y₄ ⟶ y₅) :
    (f ⊗ₘ y₃) ≫ (𝟙 X' ⊗ₘ y₄) ⟶ f ⊗ₘ y₅ :=
  (compTensorLeftId f y₃ y₄).hom ≫ (tensorFun B).map₂ (𝟙 f ×ₘ ψ)

/-- `blockUnitMerge_natural_right` solved for the slot cell: `(f ⊗ U) ◁ (U ⊗ η) = blockUnitMerge ; (f ⊗ η) ; blockUnitMerge⁻¹`. -/
theorem whiskerLeft_slot_map₂_eq {y y' : Y ⟶ A₁} (η : y ⟶ y') :
    (f ⊗ₘ 𝟙 Y) ◁ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ η) =
      (blockUnitMerge f y).hom ≫ (tensorFun B).map₂ (𝟙 f ×ₘ η) ≫ (blockUnitMerge f y').inv := by
  rw [← Category.assoc, Iso.eq_comp_inv, blockUnitMerge_natural_right]

/-- `compTensorLeftId f y₁ y₂` through the slot form: split `f ⊗ y₁` (`blockUnitMerge⁻¹`), merge `(U ⊗ y₁) ⊙ (U ⊗ y₂)` in the slot
(`tensorLeftComp`), merge `(f ⊗ U) ⊙ (U ⊗ (y₁ ⊙ y₂))` (`blockUnitMerge`). -/
theorem blockUnitMerge_tensorLeftComp_compTensorLeftId (y₁ : Y ⟶ A₁) (y₂ : A₁ ⟶ A₂) :
    (blockUnitMerge f y₁).inv ▷ (𝟙 X' ⊗ₘ y₂) ≫ (α_ _ _ _).hom ≫ (f ⊗ₘ 𝟙 Y) ◁ (tensorLeftComp X' y₁ y₂).hom ≫
        (blockUnitMerge f (y₁ ≫ y₂)).hom =
      (compTensorLeftId f y₁ y₂).hom := by
  simp only [blockUnitMerge, tensorLeftComp, compTensorLeftId, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Category.assoc,
    whiskerLeft_comp, comp_whiskerRight]
  rw [mapComp_whiskerRight_assoc_hom_assoc (tensorFun B), (tensorFun B).whiskerLeft_map₂_comp_mapComp_inv_assoc,
    Iso.hom_inv_id_assoc, (tensorFun B).map₂_whiskerRight_comp_mapComp_inv_assoc]
  simp only [← PrelaxFunctor.map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- The inverse form of `blockUnitMerge_tensorLeftComp_compTensorLeftId`. -/
theorem blockUnitMerge_tensorLeftComp_compTensorLeftId_inv (y₁ : Y ⟶ A₁) (y₂ : A₁ ⟶ A₂) :
    (blockUnitMerge f (y₁ ≫ y₂)).inv ≫ (f ⊗ₘ 𝟙 Y) ◁ (tensorLeftComp X' y₁ y₂).inv ≫ (α_ _ _ _).inv ≫
        (blockUnitMerge f y₁).hom ▷ (𝟙 X' ⊗ₘ y₂) =
      (compTensorLeftId f y₁ y₂).inv := by
  rw [← cancel_mono (compTensorLeftId f y₁ y₂).hom, Iso.inv_hom_id, ← blockUnitMerge_tensorLeftComp_compTensorLeftId]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id, hom_inv_whiskerRight_assoc]

/-- `compTensorLeftId f g y₃ ; tensorIdCompLeft⁻¹` through the slot form: `unitBlockMerge⁻¹` moves `g` out of `f ⊗ g`, then
`blockUnitMerge` merges `(f ⊗ U) ⊙ (U ⊗ y₃)` behind it. -/
theorem unitBlockMerge_blockUnitMerge_tensorIdCompLeft (g : Y ⟶ G) (y₃ : G ⟶ A₂) :
    (unitBlockMerge f g).inv ▷ (𝟙 X' ⊗ₘ y₃) ≫ (α_ _ _ _).hom ≫ (𝟙 X ⊗ₘ g) ◁ (blockUnitMerge f y₃).hom =
      (compTensorLeftId f g y₃).hom ≫ (tensorIdCompLeft f g y₃).inv := by
  simp only [blockUnitMerge, unitBlockMerge, compTensorLeftId, tensorIdCompLeft, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [mapComp_whiskerRight_assoc_hom_assoc (tensorFun B), mapComp_hom_comp_map₂_whiskerLeft (tensorFun B),
    (tensorFun B).map₂_whiskerRight_comp_mapComp_inv_assoc]
  simp only [← PrelaxFunctor.map₂_comp, ← Category.assoc]
  congr 3
  exact Prod.ext (by simp) (by simp)

/-- `coevSGen`'s k5 "through `C'_R`" in the slot form: `blockUnitMerge⁻¹`, the slot lift of `φ`, `blockInterchange⁻¹` (moving `g` out of the
slot), `blockUnitMerge` equal `mergedK5`. -/
theorem k5_slot_merged {y₁ : Y ⟶ A₁} {y₂ : A₁ ⟶ A₂} {g : Y ⟶ G} {y₃ : G ⟶ A₂} (φ : y₁ ≫ y₂ ⟶ g ≫ y₃) :
    (blockUnitMerge f y₁).inv ▷ (𝟙 X' ⊗ₘ y₂) ≫ (α_ _ _ _).hom ≫ (f ⊗ₘ 𝟙 Y) ◁ slotLift₂₂ X' φ ≫ (α_ _ _ _).inv ≫
        (blockInterchange f g).inv ▷ (𝟙 X' ⊗ₘ y₃) ≫ (α_ _ _ _).hom ≫ (𝟙 X ⊗ₘ g) ◁ (blockUnitMerge f y₃).hom =
      mergedK5 f φ := by
  simp only [slotLift₂₂, mergedK5, whiskerLeft_comp, Category.assoc, blockInterchange, Iso.trans_inv, Iso.symm_inv, comp_whiskerRight]
  rw [whiskerLeft_slot_map₂_eq]
  simp only [Category.assoc]
  rw [reassoc_of% (blockUnitMerge_tensorLeftComp_compTensorLeftId f y₁ y₂),
    reassoc_of% (blockUnitMerge_tensorLeftComp_compTensorLeftId_inv f g y₃),
    unitBlockMerge_blockUnitMerge_tensorIdCompLeft f g y₃, Iso.inv_hom_id_assoc]

/-- `coevSGen`'s `unitBlockMerge` "through `C'_R`" in the slot form: `blockUnitMerge⁻¹`, the slot lift of `ψ`, `blockUnitMerge` equal
`mergedUBM`. -/
theorem ubm_slot_merged {y₃ : G ⟶ A₂} {y₄ : A₂ ⟶ A₃} {y₅ : G ⟶ A₃} (ψ : y₃ ≫ y₄ ⟶ y₅) :
    (blockUnitMerge f y₃).inv ▷ (𝟙 X' ⊗ₘ y₄) ≫ (α_ _ _ _).hom ≫ (f ⊗ₘ 𝟙 G) ◁ slotLift₂₁ X' ψ ≫ (blockUnitMerge f y₅).hom =
      mergedUBM f ψ := by
  simp only [slotLift₂₁, mergedUBM, whiskerLeft_comp, Category.assoc]
  rw [whiskerLeft_slot_map₂_eq]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% (blockUnitMerge_tensorLeftComp_compTensorLeftId f y₃ y₄)]

end Merged

section Frame

variable {X X' Y A₁ A₂ A₃ G E V : B} (f : X ⟶ X') {y₁ : Y ⟶ A₁} {y₂ : A₁ ⟶ A₂} {g : Y ⟶ G} {y₃ : G ⟶ A₂} {y₄ : A₂ ⟶ A₃} {y₅ : G ⟶ A₃}
  (φ : y₁ ≫ y₂ ⟶ g ≫ y₃) (ψ : y₃ ≫ y₄ ⟶ y₅) {q₁ : X' ⊗ A₁ ⟶ E} {r₁ : X' ⊗ A₂ ⟶ E} {r₂ r₂' r₃ : X' ⊗ A₃ ⟶ E}
  (B₁ : q₁ ⟶ (𝟙 X' ⊗ₘ y₂) ≫ r₁) (B₂ : r₁ ⟶ (𝟙 X' ⊗ₘ y₄) ≫ r₂) (B₃ : r₂ ⟶ r₂') (B₄ : r₂' ⟶ r₃) {T T' : E ⟶ V} (τ : T ⟶ T')

/-- The walk in the slot form: `B₁` under `U ⊗ y₁`, the slot lift of `φ`, `B₂` under `(U ⊗ g) ⊙ (U ⊗ y₃)`, the slot lift of `ψ` under `U ⊗ g`,
`B₃ ⊙ B₄` under `(U ⊗ g) ⊙ (U ⊗ y₅)`. -/
def slotWalk : (𝟙 X' ⊗ₘ y₁) ≫ q₁ ⟶ (𝟙 X' ⊗ₘ g) ≫ (𝟙 X' ⊗ₘ y₅) ≫ r₃ :=
  (𝟙 X' ⊗ₘ y₁) ◁ B₁ ⊗≫ slotLift₂₂ X' φ ▷ r₁ ⊗≫ (𝟙 X' ⊗ₘ g) ◁ ((𝟙 X' ⊗ₘ y₃) ◁ B₂) ⊗≫
    (𝟙 X' ⊗ₘ g) ◁ (slotLift₂₁ X' ψ ▷ r₂) ⊗≫ (𝟙 X' ⊗ₘ g) ◁ ((𝟙 X' ⊗ₘ y₅) ◁ (B₃ ≫ B₄))

/-- **The slot frame.** The walk in the merged form beside the block `f` (`B₁` under `f ⊗ y₁`; `φ` through `compTensorLeftId`/`tensorIdCompLeft`;
`B₂` under `(U ⊗ g) ⊙ (f ⊗ y₃)`; `ψ` through `compTensorLeftId`; `B₃`, the tail cell `τ`, `B₄` under `(U ⊗ g) ⊙ (f ⊗ y₅)`) equals `blockUnitMerge⁻¹`,
the walk in the slot form under `f ⊗ U`, `blockInterchange⁻¹` (moving `g` out of the slot), `blockUnitMerge`, and `τ` at the end: the
cells beside the slot pass the walk by `whisker_exchange`, and the two cells at the first letters are `k5_slot_merged`, `ubm_slot_merged`. -/
theorem slotFrame_eq_merged :
    (f ⊗ₘ y₁) ◁ (B₁ ▷ T) ⊗≫ mergedK5 f φ ▷ (r₁ ≫ T) ⊗≫ (𝟙 X ⊗ₘ g) ◁ ((f ⊗ₘ y₃) ◁ (B₂ ▷ T)) ⊗≫
        (𝟙 X ⊗ₘ g) ◁ (mergedUBM f ψ ▷ (r₂ ≫ T)) ⊗≫ (𝟙 X ⊗ₘ g) ◁ ((f ⊗ₘ y₅) ◁ (B₃ ▷ T)) ⊗≫
        (𝟙 X ⊗ₘ g) ◁ ((f ⊗ₘ y₅) ◁ (r₂' ◁ τ)) ⊗≫ (𝟙 X ⊗ₘ g) ◁ ((f ⊗ₘ y₅) ◁ (B₄ ▷ T')) =
      (blockUnitMerge f y₁).inv ▷ (q₁ ≫ T) ⊗≫ (f ⊗ₘ 𝟙 Y) ◁ (slotWalk φ ψ B₁ B₂ B₃ B₄ ▷ T) ⊗≫
        (blockInterchange f g).inv ▷ ((𝟙 X' ⊗ₘ y₅) ≫ r₃ ≫ T) ⊗≫ (𝟙 X ⊗ₘ g) ◁ ((blockUnitMerge f y₅).hom ▷ (r₃ ≫ T)) ⊗≫
        (𝟙 X ⊗ₘ g) ◁ ((f ⊗ₘ y₅) ◁ (r₃ ◁ τ)) := by
  rw [← k5_slot_merged f φ, ← ubm_slot_merged f ψ]
  calc _ = ((f ⊗ₘ y₁) ◁ (B₁ ▷ T) ≫ (blockUnitMerge f y₁).inv ▷ (((𝟙 X' ⊗ₘ y₂) ≫ r₁) ≫ T)) ⊗≫
        (f ⊗ₘ 𝟙 Y) ◁ (slotLift₂₂ X' φ ▷ (r₁ ≫ T)) ⊗≫ (blockInterchange f g).inv ▷ ((𝟙 X' ⊗ₘ y₃) ≫ r₁ ≫ T) ⊗≫
        (𝟙 X ⊗ₘ g) ◁ (((blockUnitMerge f y₃).hom ▷ (r₁ ≫ T) ≫ (f ⊗ₘ y₃) ◁ (B₂ ▷ T)) ≫
          (blockUnitMerge f y₃).inv ▷ (((𝟙 X' ⊗ₘ y₄) ≫ r₂) ≫ T)) ⊗≫
        (𝟙 X ⊗ₘ g) ◁ ((f ⊗ₘ 𝟙 G) ◁ (slotLift₂₁ X' ψ ▷ (r₂ ≫ T))) ⊗≫ (𝟙 X ⊗ₘ g) ◁ ((blockUnitMerge f y₅).hom ▷ (r₂ ≫ T)) ⊗≫
        (𝟙 X ⊗ₘ g) ◁ ((f ⊗ₘ y₅) ◁ (B₃ ▷ T)) ⊗≫ (𝟙 X ⊗ₘ g) ◁ ((f ⊗ₘ y₅) ◁ (r₂' ◁ τ)) ⊗≫
        (𝟙 X ⊗ₘ g) ◁ ((f ⊗ₘ y₅) ◁ (B₄ ▷ T')) := by
        bicategory
    -- `blockUnitMerge⁻¹` before `B₁`; `blockUnitMerge` past `B₂` and cancelled
    _ = ((blockUnitMerge f y₁).inv ▷ (q₁ ≫ T) ≫ ((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ y₁)) ◁ (B₁ ▷ T)) ⊗≫
        (f ⊗ₘ 𝟙 Y) ◁ (slotLift₂₂ X' φ ▷ (r₁ ≫ T)) ⊗≫ (blockInterchange f g).inv ▷ ((𝟙 X' ⊗ₘ y₃) ≫ r₁ ≫ T) ⊗≫
        (𝟙 X ⊗ₘ g) ◁ (((f ⊗ₘ 𝟙 G) ≫ (𝟙 X' ⊗ₘ y₃)) ◁ (B₂ ▷ T)) ⊗≫
        (𝟙 X ⊗ₘ g) ◁ ((f ⊗ₘ 𝟙 G) ◁ (slotLift₂₁ X' ψ ▷ (r₂ ≫ T))) ⊗≫ (𝟙 X ⊗ₘ g) ◁ ((blockUnitMerge f y₅).hom ▷ (r₂ ≫ T)) ⊗≫
        (𝟙 X ⊗ₘ g) ◁ ((f ⊗ₘ y₅) ◁ (B₃ ▷ T)) ⊗≫ (𝟙 X ⊗ₘ g) ◁ ((f ⊗ₘ y₅) ◁ (r₂' ◁ τ)) ⊗≫
        (𝟙 X ⊗ₘ g) ◁ ((f ⊗ₘ y₅) ◁ (B₄ ▷ T')) := by
        rw [whisker_exchange (blockUnitMerge f y₁).inv, ← whisker_exchange (blockUnitMerge f y₃).hom, Category.assoc,
          hom_inv_whiskerRight, Category.comp_id]
    -- the tail cell past `B₄`
    _ = ((blockUnitMerge f y₁).inv ▷ (q₁ ≫ T) ≫ ((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ y₁)) ◁ (B₁ ▷ T)) ⊗≫
        (f ⊗ₘ 𝟙 Y) ◁ (slotLift₂₂ X' φ ▷ (r₁ ≫ T)) ⊗≫ (blockInterchange f g).inv ▷ ((𝟙 X' ⊗ₘ y₃) ≫ r₁ ≫ T) ⊗≫
        (𝟙 X ⊗ₘ g) ◁ (((f ⊗ₘ 𝟙 G) ≫ (𝟙 X' ⊗ₘ y₃)) ◁ (B₂ ▷ T)) ⊗≫
        (𝟙 X ⊗ₘ g) ◁ ((f ⊗ₘ 𝟙 G) ◁ (slotLift₂₁ X' ψ ▷ (r₂ ≫ T))) ⊗≫ (𝟙 X ⊗ₘ g) ◁ ((blockUnitMerge f y₅).hom ▷ (r₂ ≫ T)) ⊗≫
        (𝟙 X ⊗ₘ g) ◁ ((f ⊗ₘ y₅) ◁ (B₃ ▷ T)) ⊗≫ (𝟙 X ⊗ₘ g) ◁ ((f ⊗ₘ y₅) ◁ (r₂' ◁ τ ≫ B₄ ▷ T')) := by
        bicategory
    _ = ((blockUnitMerge f y₁).inv ▷ (q₁ ≫ T) ≫ ((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ y₁)) ◁ (B₁ ▷ T)) ⊗≫
        (f ⊗ₘ 𝟙 Y) ◁ (slotLift₂₂ X' φ ▷ (r₁ ≫ T)) ⊗≫ (blockInterchange f g).inv ▷ ((𝟙 X' ⊗ₘ y₃) ≫ r₁ ≫ T) ⊗≫
        (𝟙 X ⊗ₘ g) ◁ (((f ⊗ₘ 𝟙 G) ≫ (𝟙 X' ⊗ₘ y₃)) ◁ (B₂ ▷ T)) ⊗≫
        (𝟙 X ⊗ₘ g) ◁ ((f ⊗ₘ 𝟙 G) ◁ (slotLift₂₁ X' ψ ▷ (r₂ ≫ T))) ⊗≫ (𝟙 X ⊗ₘ g) ◁ ((blockUnitMerge f y₅).hom ▷ (r₂ ≫ T)) ⊗≫
        (𝟙 X ⊗ₘ g) ◁ ((f ⊗ₘ y₅) ◁ (B₃ ▷ T)) ⊗≫ (𝟙 X ⊗ₘ g) ◁ ((f ⊗ₘ y₅) ◁ (B₄ ▷ T ≫ r₃ ◁ τ)) := by
        rw [whisker_exchange B₄ τ]
    -- `blockUnitMerge` past `B₃ ⊙ B₄`
    _ = ((blockUnitMerge f y₁).inv ▷ (q₁ ≫ T) ≫ ((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ y₁)) ◁ (B₁ ▷ T)) ⊗≫
        (f ⊗ₘ 𝟙 Y) ◁ (slotLift₂₂ X' φ ▷ (r₁ ≫ T)) ⊗≫ (blockInterchange f g).inv ▷ ((𝟙 X' ⊗ₘ y₃) ≫ r₁ ≫ T) ⊗≫
        (𝟙 X ⊗ₘ g) ◁ (((f ⊗ₘ 𝟙 G) ≫ (𝟙 X' ⊗ₘ y₃)) ◁ (B₂ ▷ T)) ⊗≫
        (𝟙 X ⊗ₘ g) ◁ ((f ⊗ₘ 𝟙 G) ◁ (slotLift₂₁ X' ψ ▷ (r₂ ≫ T))) ⊗≫
        (𝟙 X ⊗ₘ g) ◁ ((blockUnitMerge f y₅).hom ▷ (r₂ ≫ T) ≫ (f ⊗ₘ y₅) ◁ ((B₃ ≫ B₄) ▷ T)) ⊗≫
        (𝟙 X ⊗ₘ g) ◁ ((f ⊗ₘ y₅) ◁ (r₃ ◁ τ)) := by
        bicategory
    _ = ((blockUnitMerge f y₁).inv ▷ (q₁ ≫ T) ≫ ((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ y₁)) ◁ (B₁ ▷ T)) ⊗≫
        (f ⊗ₘ 𝟙 Y) ◁ (slotLift₂₂ X' φ ▷ (r₁ ≫ T)) ⊗≫ (blockInterchange f g).inv ▷ ((𝟙 X' ⊗ₘ y₃) ≫ r₁ ≫ T) ⊗≫
        (𝟙 X ⊗ₘ g) ◁ (((f ⊗ₘ 𝟙 G) ≫ (𝟙 X' ⊗ₘ y₃)) ◁ (B₂ ▷ T)) ⊗≫
        (𝟙 X ⊗ₘ g) ◁ ((f ⊗ₘ 𝟙 G) ◁ (slotLift₂₁ X' ψ ▷ (r₂ ≫ T))) ⊗≫
        (𝟙 X ⊗ₘ g) ◁ (((f ⊗ₘ 𝟙 G) ≫ (𝟙 X' ⊗ₘ y₅)) ◁ ((B₃ ≫ B₄) ▷ T) ≫ (blockUnitMerge f y₅).hom ▷ (r₃ ≫ T)) ⊗≫
        (𝟙 X ⊗ₘ g) ◁ ((f ⊗ₘ y₅) ◁ (r₃ ◁ τ)) := by
        rw [← whisker_exchange (blockUnitMerge f y₅).hom]
    -- `blockInterchange⁻¹` past the walk after `g`
    _ = (blockUnitMerge f y₁).inv ▷ (q₁ ≫ T) ⊗≫ ((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ y₁)) ◁ (B₁ ▷ T) ⊗≫
        (f ⊗ₘ 𝟙 Y) ◁ (slotLift₂₂ X' φ ▷ (r₁ ≫ T)) ⊗≫
        ((blockInterchange f g).inv ▷ ((𝟙 X' ⊗ₘ y₃) ≫ r₁ ≫ T) ≫
          ((𝟙 X ⊗ₘ g) ≫ (f ⊗ₘ 𝟙 G)) ◁ ((𝟙 X' ⊗ₘ y₃) ◁ (B₂ ▷ T) ⊗≫ slotLift₂₁ X' ψ ▷ (r₂ ≫ T) ⊗≫
            (𝟙 X' ⊗ₘ y₅) ◁ ((B₃ ≫ B₄) ▷ T))) ⊗≫
        (𝟙 X ⊗ₘ g) ◁ ((blockUnitMerge f y₅).hom ▷ (r₃ ≫ T)) ⊗≫ (𝟙 X ⊗ₘ g) ◁ ((f ⊗ₘ y₅) ◁ (r₃ ◁ τ)) := by
        bicategory
    _ = (blockUnitMerge f y₁).inv ▷ (q₁ ≫ T) ⊗≫ ((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ y₁)) ◁ (B₁ ▷ T) ⊗≫
        (f ⊗ₘ 𝟙 Y) ◁ (slotLift₂₂ X' φ ▷ (r₁ ≫ T)) ⊗≫
        (((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ g)) ◁ ((𝟙 X' ⊗ₘ y₃) ◁ (B₂ ▷ T) ⊗≫ slotLift₂₁ X' ψ ▷ (r₂ ≫ T) ⊗≫
            (𝟙 X' ⊗ₘ y₅) ◁ ((B₃ ≫ B₄) ▷ T)) ≫
          (blockInterchange f g).inv ▷ ((𝟙 X' ⊗ₘ y₅) ≫ r₃ ≫ T)) ⊗≫
        (𝟙 X ⊗ₘ g) ◁ ((blockUnitMerge f y₅).hom ▷ (r₃ ≫ T)) ⊗≫ (𝟙 X ⊗ₘ g) ◁ ((f ⊗ₘ y₅) ◁ (r₃ ◁ τ)) := by
        rw [← whisker_exchange (blockInterchange f g).inv]
    _ = _ := by
        simp only [slotWalk]
        bicategory

end Frame

end Cattrace.MonoidalBicategory
