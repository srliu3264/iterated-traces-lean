import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.SlotUnitForms
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.CompTensorRightIdComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.CompTensorLeftIdComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotMergedFrame

/-!
# MIRROR — A walk in the slot `U_{X'} ⊗ (−)` beside a block `f`, in the slot form and in the merged form

DAG node `lem_three_block_openings_sort_bot_upper_levels_coev` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of lv's
`SlotMergedFrame` (b8123a78), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; KIT MODULE (ThreeBlockCells): a walk in the slot `(−) ⊗ U_{X'}` beside a block (`tensorLeft ↦ tensorRight`, `CompTensorLeftId ↦ CompTensorRightId`)).
The Lean text is authoritative; the paragraph below is lv's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). Prepared in su's sandbox (lean/.sandbox/G2/sort_upper) to land right behind the lower module.

(G2 hand lv; brick for `lem_three_block_openings_sort_bot_levels_coev`, step (B2); the generic form of the "cells through `C'_R`" of
`coevSGenMirror`.) A 2-cell `θ` on a word of 1-cells `y₁ ⊙ y₂ ⊙ …` lifts into the slot `U_{X'} ⊗ (−)` beside a block `f : X ⟶ X'` in two ways:
the **slot form** `(f ⊗ U_Y) ⊙ (U_{X'} ⊗ y₁) ⊙ (U_{X'} ⊗ y₂) ⊙ …`, where the lift is `(U_{X'} ⊗ θ)` between the tensorators
`tensorLeftComp` (`slotLift₂₂` …), and the **merged form** `(f ⊗ y₁) ⊙ (U_{X'} ⊗ y₂) ⊙ …`, where a cell at the first letter is read
through `compTensorLeftId`/`tensorIdCompLeft` (`mergedK5`, `mergedUBM`: `coevSGenMirror`'s cells k5Mirror and `blockUnitMerge C'_S C'_R` "through
`C'_R`"). `blockUnitMerge_tensorLeftComp_compTensorLeftId` and `unitBlockMerge_blockUnitMerge_tensorIdCompLeft` are the two tensorator
identities relating them (the associator axiom `map₂_associator` of `⊗` — `mapComp_whiskerRight_assoc_hom`, `SlotUnitForms` — with the
naturality of its composition constraint — `mapComp_hom_comp_map₂_whiskerLeft`, `EvalGenComp` —, then coherence
in `B × B` componentwise); `k5_slot_merged`, `ubm_slot_merged` read the two cells in both forms; `slotFrame_eq_merged` is the whole walk:
a cell `B₁` after `y₁`, the cell `φ : y₁ ⊙ y₂ ⟶ g ⊙ y₃`, a cell `B₂` after `y₃`, the cell `ψ : y₃ ⊙ y₄ ⟶ y₅`, cells `B₃`, `B₄` after `y₅`
and a cell `τ` on the tail, in the merged form, equal `unitBlockMerge⁻¹`, the slot form of the walk, `blockInterchange⁻¹` (moving `g` out of
the slot), `unitBlockMerge` and `τ` — the cells beside the slot carried past the walk by `whisker_exchange`.
Source: Campbell–Ponto, proof of Proposition 6.11 (the naturality of the monoidal structure maps, used tacitly).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Lifts

variable (Z : B) {a b b' c d : B}

/-- Mirror of `slotLift₂₂` (`SlotMergedFrame`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The slot lift of a cell between two-letter composites: `U_Z ⊗ θ` between the tensorators. -/
def slotLift₂₂Mirror {x : a ⟶ b} {y : b ⟶ c} {x' : a ⟶ b'} {y' : b' ⟶ c} (θ : x ≫ y ⟶ x' ≫ y') :
    (x ⊗ₘ 𝟙 Z) ≫ (y ⊗ₘ 𝟙 Z) ⟶
      (x' ⊗ₘ 𝟙 Z) ≫ (y' ⊗ₘ 𝟙 Z) :=
  (tensorRightComp x y Z).hom ≫ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 Z)) ≫ (tensorRightComp x' y' Z).inv

/-- Mirror of `slotLift₁₂` (`SlotMergedFrame`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The slot lift of a cell from one letter to two. -/
def slotLift₁₂Mirror {x : a ⟶ c} {x' : a ⟶ b'} {y' : b' ⟶ c} (θ : x ⟶ x' ≫ y') :
    (x ⊗ₘ 𝟙 Z) ⟶
      (x' ⊗ₘ 𝟙 Z) ≫ (y' ⊗ₘ 𝟙 Z) :=
  (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 Z)) ≫ (tensorRightComp x' y' Z).inv

/-- Mirror of `slotLift₂₁` (`SlotMergedFrame`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The slot lift of a cell from two letters to one. -/
def slotLift₂₁Mirror {x : a ⟶ b} {y : b ⟶ c} {x' : a ⟶ c} (θ : x ≫ y ⟶ x') :
    (x ⊗ₘ 𝟙 Z) ≫ (y ⊗ₘ 𝟙 Z) ⟶
      x' ⊗ₘ 𝟙 Z :=
  (tensorRightComp x y Z).hom ≫ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 Z))

/-- Mirror of `slotLift₃₁` (`SlotMergedFrame`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The slot lift of a cell from three letters to one. -/
def slotLift₃₁Mirror {x : a ⟶ b} {y : b ⟶ c} {z : c ⟶ d} {x' : a ⟶ d} (θ : x ≫ y ≫ z ⟶ x') :
    (x ⊗ₘ 𝟙 Z) ≫ (y ⊗ₘ 𝟙 Z) ≫ (z ⊗ₘ 𝟙 Z) ⟶
      x' ⊗ₘ 𝟙 Z :=
  (tensorRightComp₃ x y z Z).hom ≫ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 Z))

/-- Mirror of `slotLift₁₃` (`SlotMergedFrame`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The slot lift of a cell from one letter to three. -/
def slotLift₁₃Mirror {x : a ⟶ d} {x' : a ⟶ b} {y' : b ⟶ c} {z' : c ⟶ d} (θ : x ⟶ x' ≫ y' ≫ z') :
    (x ⊗ₘ 𝟙 Z) ⟶
      (x' ⊗ₘ 𝟙 Z) ≫ (y' ⊗ₘ 𝟙 Z) ≫ (z' ⊗ₘ 𝟙 Z) :=
  (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 Z)) ≫ (tensorRightComp₃ x' y' z' Z).inv

end Lifts

section Merged

variable {X X' Y A₁ A₂ A₃ G : B} (f : X ⟶ X')

/-- Mirror of `mergedK5` (`SlotMergedFrame`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The merged form of a cell `φ : y₁ ⊙ y₂ ⟶ g ⊙ y₃` beside the block `f` (`coevSGenMirror`'s k5Mirror "through `C'_R`"):
`(f ⊗ y₁) ⊙ (U ⊗ y₂) ⟶ f ⊗ (y₁ ⊙ y₂) ⟶ f ⊗ (g ⊙ y₃) ⟶ (U ⊗ g) ⊙ (f ⊗ y₃)`. -/
def mergedK5Mirror {y₁ : Y ⟶ A₁} {y₂ : A₁ ⟶ A₂} {g : Y ⟶ G} {y₃ : G ⟶ A₂} (φ : y₁ ≫ y₂ ⟶ g ≫ y₃) :
    (y₁ ⊗ₘ f) ≫ (y₂ ⊗ₘ 𝟙 X') ⟶
      (g ⊗ₘ 𝟙 X) ≫ (y₃ ⊗ₘ f) :=
  (compTensorRightId f y₁ y₂).hom ≫ (tensorFun B).map₂ (φ ×ₘ 𝟙 f) ≫ (tensorIdCompRight f g y₃).inv

/-- Mirror of `mergedUBM` (`SlotMergedFrame`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The merged form of a cell `ψ : y₃ ⊙ y₄ ⟶ y₅` beside the block `f` (`coevSGenMirror`'s `blockUnitMerge` "through `C'_R`"):
`(f ⊗ y₃) ⊙ (U ⊗ y₄) ⟶ f ⊗ (y₃ ⊙ y₄) ⟶ f ⊗ y₅`. -/
def mergedUBMMirror {y₃ : G ⟶ A₂} {y₄ : A₂ ⟶ A₃} {y₅ : G ⟶ A₃} (ψ : y₃ ≫ y₄ ⟶ y₅) :
    (y₃ ⊗ₘ f) ≫ (y₄ ⊗ₘ 𝟙 X') ⟶
      y₅ ⊗ₘ f :=
  (compTensorRightId f y₃ y₄).hom ≫ (tensorFun B).map₂ (ψ ×ₘ 𝟙 f)

/-- Mirror of `whiskerLeft_slot_map₂_eq` (`SlotMergedFrame`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `blockUnitMerge_natural_left` solved for the slot cell: `(f ⊗ U) ◁ (U ⊗ η) = blockUnitMerge ; (f ⊗ η) ; blockUnitMerge⁻¹`. -/
theorem whiskerLeftMirror_slot_map₂_eq {y y' : Y ⟶ A₁} (η : y ⟶ y') :
    (𝟙 Y ⊗ₘ f) ◁ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 X')) =
      (unitBlockMerge y f).hom ≫ (tensorFun B).map₂ (η ×ₘ 𝟙 f) ≫ (unitBlockMerge y' f).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv, unitBlockMerge_natural_left]

/-- Mirror of `blockUnitMerge_tensorLeftComp_compTensorLeftId` (`SlotMergedFrame`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `compTensorLeftId f y₁ y₂` through the slot form: split `f ⊗ y₁` (`blockUnitMerge⁻¹`), merge `(U ⊗ y₁) ⊙ (U ⊗ y₂)` in the slot
(`tensorLeftComp`), merge `(f ⊗ U) ⊙ (U ⊗ (y₁ ⊙ y₂))` (`blockUnitMerge`). -/
theorem blockUnitMergeMirror_tensorLeftComp_compTensorLeftId (y₁ : Y ⟶ A₁) (y₂ : A₁ ⟶ A₂) :
    (unitBlockMerge y₁ f).inv ▷ (y₂ ⊗ₘ 𝟙 X') ≫ (α_ _ _ _).hom ≫ (𝟙 Y ⊗ₘ f) ◁ (tensorRightComp y₁ y₂ X').hom ≫ (unitBlockMerge (y₁ ≫ y₂) f).hom =
      (compTensorRightId f y₁ y₂).hom := by
  simp only [unitBlockMerge, tensorRightComp, compTensorRightId, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [mapComp_whiskerRight_assoc_hom_assoc (tensorFun B), (tensorFun B).whiskerLeft_map₂_comp_mapComp_inv_assoc, Iso.hom_inv_id_assoc, (tensorFun B).map₂_whiskerRight_comp_mapComp_inv_assoc]
  simp only [← PrelaxFunctor.map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- Mirror of `blockUnitMerge_tensorLeftComp_compTensorLeftId_inv` (`SlotMergedFrame`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The inverse form of `blockUnitMergeMirror_tensorLeftComp_compTensorLeftId`. -/
theorem blockUnitMergeMirror_tensorLeftComp_compTensorLeftId_inv (y₁ : Y ⟶ A₁) (y₂ : A₁ ⟶ A₂) :
    (unitBlockMerge (y₁ ≫ y₂) f).inv ≫ (𝟙 Y ⊗ₘ f) ◁ (tensorRightComp y₁ y₂ X').inv ≫ (α_ _ _ _).inv ≫ (unitBlockMerge y₁ f).hom ▷ (y₂ ⊗ₘ 𝟙 X') =
      (compTensorRightId f y₁ y₂).inv := by
  rw [← cancel_mono (compTensorRightId f y₁ y₂).hom, Iso.inv_hom_id, ← blockUnitMergeMirror_tensorLeftComp_compTensorLeftId]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id, hom_inv_whiskerRight_assoc]

/-- Mirror of `blockUnitMerge_blockUnitMerge_tensorIdCompLeft` (`SlotMergedFrame`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `compTensorLeftId f g y₃ ; tensorIdCompLeft⁻¹` through the slot form: `blockUnitMerge⁻¹` moves `g` out of `f ⊗ g`, then
`blockUnitMerge` merges `(f ⊗ U) ⊙ (U ⊗ y₃)` behind it. -/
theorem unitBlockMergeMirror_blockUnitMerge_tensorIdCompLeft (g : Y ⟶ G) (y₃ : G ⟶ A₂) :
    (blockUnitMerge g f).inv ▷ (y₃ ⊗ₘ 𝟙 X') ≫ (α_ _ _ _).hom ≫ (g ⊗ₘ 𝟙 X) ◁ (unitBlockMerge y₃ f).hom =
      (compTensorRightId f g y₃).hom ≫ (tensorIdCompRight f g y₃).inv := by
  simp only [unitBlockMerge, blockUnitMerge, compTensorRightId, tensorIdCompRight, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [mapComp_whiskerRight_assoc_hom_assoc (tensorFun B), mapComp_hom_comp_map₂_whiskerLeft (tensorFun B), (tensorFun B).map₂_whiskerRight_comp_mapComp_inv_assoc]
  simp only [← PrelaxFunctor.map₂_comp, ← Category.assoc]
  congr 3
  exact Prod.ext (by simp) (by simp)

/-- Mirror of `k5_slot_merged` (`SlotMergedFrame`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `coevSGenMirror`'s k5Mirror "through `C'_R`" in the slot form: `blockUnitMerge⁻¹`, the slot lift of `φ`, `blockInterchange⁻¹` (moving `g` out of the
slot), `blockUnitMerge` equal `mergedK5Mirror`. -/
theorem k5_slot_merged_mirror {y₁ : Y ⟶ A₁} {y₂ : A₁ ⟶ A₂} {g : Y ⟶ G} {y₃ : G ⟶ A₂} (φ : y₁ ≫ y₂ ⟶ g ≫ y₃) :
    (unitBlockMerge y₁ f).inv ▷ (y₂ ⊗ₘ 𝟙 X') ≫ (α_ _ _ _).hom ≫ (𝟙 Y ⊗ₘ f) ◁ slotLift₂₂Mirror X' φ ≫ (α_ _ _ _).inv ≫ (blockInterchange g f).hom ▷ (y₃ ⊗ₘ 𝟙 X') ≫ (α_ _ _ _).hom ≫ (g ⊗ₘ 𝟙 X) ◁ (unitBlockMerge y₃ f).hom =
      mergedK5Mirror f φ := by
  simp only [slotLift₂₂Mirror, mergedK5Mirror, whiskerLeft_comp, Category.assoc, blockInterchange, comp_whiskerRight, Iso.trans_hom, Iso.symm_hom]
  rw [whiskerLeftMirror_slot_map₂_eq]
  simp only [Category.assoc]
  rw [reassoc_of% (blockUnitMergeMirror_tensorLeftComp_compTensorLeftId f y₁ y₂), reassoc_of% (blockUnitMergeMirror_tensorLeftComp_compTensorLeftId_inv f g y₃), unitBlockMergeMirror_blockUnitMerge_tensorIdCompLeft f g y₃, Iso.inv_hom_id_assoc]

/-- Mirror of `ubm_slot_merged` (`SlotMergedFrame`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `coevSGenMirror`'s `blockUnitMerge` "through `C'_R`" in the slot form: `blockUnitMerge⁻¹`, the slot lift of `ψ`, `blockUnitMerge` equal
`mergedUBMMirror`. -/
theorem ubm_slot_merged_mirror {y₃ : G ⟶ A₂} {y₄ : A₂ ⟶ A₃} {y₅ : G ⟶ A₃} (ψ : y₃ ≫ y₄ ⟶ y₅) :
    (unitBlockMerge y₃ f).inv ▷ (y₄ ⊗ₘ 𝟙 X') ≫ (α_ _ _ _).hom ≫ (𝟙 G ⊗ₘ f) ◁ slotLift₂₁Mirror X' ψ ≫ (unitBlockMerge y₅ f).hom =
      mergedUBMMirror f ψ := by
  simp only [slotLift₂₁Mirror, mergedUBMMirror, whiskerLeft_comp, Category.assoc]
  rw [whiskerLeftMirror_slot_map₂_eq]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% (blockUnitMergeMirror_tensorLeftComp_compTensorLeftId f y₃ y₄)]

end Merged

section Frame

variable {X X' Y A₁ A₂ A₃ G E V : B} (f : X ⟶ X') {y₁ : Y ⟶ A₁} {y₂ : A₁ ⟶ A₂} {g : Y ⟶ G} {y₃ : G ⟶ A₂} {y₄ : A₂ ⟶ A₃} {y₅ : G ⟶ A₃} (φ : y₁ ≫ y₂ ⟶ g ≫ y₃)
  (ψ : y₃ ≫ y₄ ⟶ y₅) {q₁ : A₁ ⊗ X' ⟶ E} {r₁ : A₂ ⊗ X' ⟶ E} {r₂ r₂' r₃ : A₃ ⊗ X' ⟶ E} (B₁ : q₁ ⟶ (y₂ ⊗ₘ 𝟙 X') ≫ r₁) (B₂ : r₁ ⟶ (y₄ ⊗ₘ 𝟙 X') ≫ r₂)
  (B₃ : r₂ ⟶ r₂') (B₄ : r₂' ⟶ r₃) {T T' : E ⟶ V} (τ : T ⟶ T')

/-- Mirror of `slotWalk` (`SlotMergedFrame`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The walk in the slot form: `B₁` under `U ⊗ y₁`, the slot lift of `φ`, `B₂` under `(U ⊗ g) ⊙ (U ⊗ y₃)`, the slot lift of `ψ` under `U ⊗ g`,
`B₃ ⊙ B₄` under `(U ⊗ g) ⊙ (U ⊗ y₅)`. -/
def slotWalkMirror :
    (y₁ ⊗ₘ 𝟙 X') ≫ q₁ ⟶
      (g ⊗ₘ 𝟙 X') ≫ (y₅ ⊗ₘ 𝟙 X') ≫ r₃ :=
  (y₁ ⊗ₘ 𝟙 X') ◁ B₁ ⊗≫ slotLift₂₂Mirror X' φ ▷ r₁ ⊗≫ (g ⊗ₘ 𝟙 X') ◁ ((y₃ ⊗ₘ 𝟙 X') ◁ B₂) ⊗≫ (g ⊗ₘ 𝟙 X') ◁ (slotLift₂₁Mirror X' ψ ▷ r₂) ⊗≫ (g ⊗ₘ 𝟙 X') ◁ ((y₅ ⊗ₘ 𝟙 X') ◁ (B₃ ≫ B₄))

/-- Mirror of `slotFrame_eq_merged` (`SlotMergedFrame`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The slot frame.** The walk in the merged form beside the block `f` (`B₁` under `f ⊗ y₁`; `φ` through `compTensorLeftId`/`tensorIdCompLeft`;
`B₂` under `(U ⊗ g) ⊙ (f ⊗ y₃)`; `ψ` through `compTensorLeftId`; `B₃`, the tail cell `τ`, `B₄` under `(U ⊗ g) ⊙ (f ⊗ y₅)`) equals `blockUnitMerge⁻¹`,
the walk in the slot form under `f ⊗ U`, `blockInterchange⁻¹` (moving `g` out of the slot), `blockUnitMerge`, and `τ` at the end: the
cells beside the slot pass the walk by `whisker_exchange`, and the two cells at the first letters are `k5_slot_merged_mirror`, `ubm_slot_merged_mirror`. -/
theorem slotFrameMirror_eq_merged :
    (y₁ ⊗ₘ f) ◁ (B₁ ▷ T) ⊗≫ mergedK5Mirror f φ ▷ (r₁ ≫ T) ⊗≫ (g ⊗ₘ 𝟙 X) ◁ ((y₃ ⊗ₘ f) ◁ (B₂ ▷ T)) ⊗≫ (g ⊗ₘ 𝟙 X) ◁ (mergedUBMMirror f ψ ▷ (r₂ ≫ T)) ⊗≫ (g ⊗ₘ 𝟙 X) ◁ ((y₅ ⊗ₘ f) ◁ (B₃ ▷ T)) ⊗≫ (g ⊗ₘ 𝟙 X) ◁ ((y₅ ⊗ₘ f) ◁ (r₂' ◁ τ)) ⊗≫ (g ⊗ₘ 𝟙 X) ◁ ((y₅ ⊗ₘ f) ◁ (B₄ ▷ T')) =
      (unitBlockMerge y₁ f).inv ▷ (q₁ ≫ T) ⊗≫
      (𝟙 Y ⊗ₘ f) ◁ (slotWalkMirror φ ψ B₁ B₂ B₃ B₄ ▷ T) ⊗≫
      (blockInterchange g f).hom ▷ ((y₅ ⊗ₘ 𝟙 X') ≫ r₃ ≫ T) ⊗≫
      (g ⊗ₘ 𝟙 X) ◁ ((unitBlockMerge y₅ f).hom ▷ (r₃ ≫ T)) ⊗≫
      (g ⊗ₘ 𝟙 X) ◁ ((y₅ ⊗ₘ f) ◁ (r₃ ◁ τ)) := by
  rw [← k5_slot_merged_mirror f φ, ← ubm_slot_merged_mirror f ψ]
  calc _ = ((y₁ ⊗ₘ f) ◁ (B₁ ▷ T) ≫ (unitBlockMerge y₁ f).inv ▷ (((y₂ ⊗ₘ 𝟙 X') ≫ r₁) ≫ T)) ⊗≫
        (𝟙 Y ⊗ₘ f) ◁ (slotLift₂₂Mirror X' φ ▷ (r₁ ≫ T)) ⊗≫
        (blockInterchange g f).hom ▷ ((y₃ ⊗ₘ 𝟙 X') ≫ r₁ ≫ T) ⊗≫
        (g ⊗ₘ 𝟙 X) ◁ (((unitBlockMerge y₃ f).hom ▷ (r₁ ≫ T) ≫ (y₃ ⊗ₘ f) ◁ (B₂ ▷ T)) ≫ (unitBlockMerge y₃ f).inv ▷ (((y₄ ⊗ₘ 𝟙 X') ≫ r₂) ≫ T)) ⊗≫
        (g ⊗ₘ 𝟙 X) ◁ ((𝟙 G ⊗ₘ f) ◁ (slotLift₂₁Mirror X' ψ ▷ (r₂ ≫ T))) ⊗≫
        (g ⊗ₘ 𝟙 X) ◁ ((unitBlockMerge y₅ f).hom ▷ (r₂ ≫ T)) ⊗≫
        (g ⊗ₘ 𝟙 X) ◁ ((y₅ ⊗ₘ f) ◁ (B₃ ▷ T)) ⊗≫
        (g ⊗ₘ 𝟙 X) ◁ ((y₅ ⊗ₘ f) ◁ (r₂' ◁ τ)) ⊗≫
        (g ⊗ₘ 𝟙 X) ◁ ((y₅ ⊗ₘ f) ◁ (B₄ ▷ T')) := by
        bicategory
    -- `unitBlockMerge⁻¹` before `B₁`; `unitBlockMerge` past `B₂` and cancelled
    _ = ((unitBlockMerge y₁ f).inv ▷ (q₁ ≫ T) ≫ ((𝟙 Y ⊗ₘ f) ≫ (y₁ ⊗ₘ 𝟙 X')) ◁ (B₁ ▷ T)) ⊗≫
          (𝟙 Y ⊗ₘ f) ◁ (slotLift₂₂Mirror X' φ ▷ (r₁ ≫ T)) ⊗≫
          (blockInterchange g f).hom ▷ ((y₃ ⊗ₘ 𝟙 X') ≫ r₁ ≫ T) ⊗≫
          (g ⊗ₘ 𝟙 X) ◁ (((𝟙 G ⊗ₘ f) ≫ (y₃ ⊗ₘ 𝟙 X')) ◁ (B₂ ▷ T)) ⊗≫
          (g ⊗ₘ 𝟙 X) ◁ ((𝟙 G ⊗ₘ f) ◁ (slotLift₂₁Mirror X' ψ ▷ (r₂ ≫ T))) ⊗≫
          (g ⊗ₘ 𝟙 X) ◁ ((unitBlockMerge y₅ f).hom ▷ (r₂ ≫ T)) ⊗≫
          (g ⊗ₘ 𝟙 X) ◁ ((y₅ ⊗ₘ f) ◁ (B₃ ▷ T)) ⊗≫
          (g ⊗ₘ 𝟙 X) ◁ ((y₅ ⊗ₘ f) ◁ (r₂' ◁ τ)) ⊗≫
          (g ⊗ₘ 𝟙 X) ◁ ((y₅ ⊗ₘ f) ◁ (B₄ ▷ T')) := by
        rw [whisker_exchange (unitBlockMerge y₁ f).inv, ← whisker_exchange (unitBlockMerge y₃ f).hom, Category.assoc, hom_inv_whiskerRight, Category.comp_id]
    -- the tail cell past `B₄`
    _ = ((unitBlockMerge y₁ f).inv ▷ (q₁ ≫ T) ≫ ((𝟙 Y ⊗ₘ f) ≫ (y₁ ⊗ₘ 𝟙 X')) ◁ (B₁ ▷ T)) ⊗≫
          (𝟙 Y ⊗ₘ f) ◁ (slotLift₂₂Mirror X' φ ▷ (r₁ ≫ T)) ⊗≫
          (blockInterchange g f).hom ▷ ((y₃ ⊗ₘ 𝟙 X') ≫ r₁ ≫ T) ⊗≫
          (g ⊗ₘ 𝟙 X) ◁ (((𝟙 G ⊗ₘ f) ≫ (y₃ ⊗ₘ 𝟙 X')) ◁ (B₂ ▷ T)) ⊗≫
          (g ⊗ₘ 𝟙 X) ◁ ((𝟙 G ⊗ₘ f) ◁ (slotLift₂₁Mirror X' ψ ▷ (r₂ ≫ T))) ⊗≫
          (g ⊗ₘ 𝟙 X) ◁ ((unitBlockMerge y₅ f).hom ▷ (r₂ ≫ T)) ⊗≫
          (g ⊗ₘ 𝟙 X) ◁ ((y₅ ⊗ₘ f) ◁ (B₃ ▷ T)) ⊗≫
          (g ⊗ₘ 𝟙 X) ◁ ((y₅ ⊗ₘ f) ◁ (r₂' ◁ τ ≫ B₄ ▷ T')) := by
        bicategory
    _ = ((unitBlockMerge y₁ f).inv ▷ (q₁ ≫ T) ≫ ((𝟙 Y ⊗ₘ f) ≫ (y₁ ⊗ₘ 𝟙 X')) ◁ (B₁ ▷ T)) ⊗≫
          (𝟙 Y ⊗ₘ f) ◁ (slotLift₂₂Mirror X' φ ▷ (r₁ ≫ T)) ⊗≫
          (blockInterchange g f).hom ▷ ((y₃ ⊗ₘ 𝟙 X') ≫ r₁ ≫ T) ⊗≫
          (g ⊗ₘ 𝟙 X) ◁ (((𝟙 G ⊗ₘ f) ≫ (y₃ ⊗ₘ 𝟙 X')) ◁ (B₂ ▷ T)) ⊗≫
          (g ⊗ₘ 𝟙 X) ◁ ((𝟙 G ⊗ₘ f) ◁ (slotLift₂₁Mirror X' ψ ▷ (r₂ ≫ T))) ⊗≫
          (g ⊗ₘ 𝟙 X) ◁ ((unitBlockMerge y₅ f).hom ▷ (r₂ ≫ T)) ⊗≫
          (g ⊗ₘ 𝟙 X) ◁ ((y₅ ⊗ₘ f) ◁ (B₃ ▷ T)) ⊗≫
          (g ⊗ₘ 𝟙 X) ◁ ((y₅ ⊗ₘ f) ◁ (B₄ ▷ T ≫ r₃ ◁ τ)) := by
        rw [whisker_exchange B₄ τ]
    -- `unitBlockMerge` past `B₃ ⊙ B₄`
    _ = ((unitBlockMerge y₁ f).inv ▷ (q₁ ≫ T) ≫ ((𝟙 Y ⊗ₘ f) ≫ (y₁ ⊗ₘ 𝟙 X')) ◁ (B₁ ▷ T)) ⊗≫
          (𝟙 Y ⊗ₘ f) ◁ (slotLift₂₂Mirror X' φ ▷ (r₁ ≫ T)) ⊗≫
          (blockInterchange g f).hom ▷ ((y₃ ⊗ₘ 𝟙 X') ≫ r₁ ≫ T) ⊗≫
          (g ⊗ₘ 𝟙 X) ◁ (((𝟙 G ⊗ₘ f) ≫ (y₃ ⊗ₘ 𝟙 X')) ◁ (B₂ ▷ T)) ⊗≫
          (g ⊗ₘ 𝟙 X) ◁ ((𝟙 G ⊗ₘ f) ◁ (slotLift₂₁Mirror X' ψ ▷ (r₂ ≫ T))) ⊗≫
          (g ⊗ₘ 𝟙 X) ◁ ((unitBlockMerge y₅ f).hom ▷ (r₂ ≫ T) ≫ (y₅ ⊗ₘ f) ◁ ((B₃ ≫ B₄) ▷ T)) ⊗≫
          (g ⊗ₘ 𝟙 X) ◁ ((y₅ ⊗ₘ f) ◁ (r₃ ◁ τ)) := by
        bicategory
    _ = ((unitBlockMerge y₁ f).inv ▷ (q₁ ≫ T) ≫ ((𝟙 Y ⊗ₘ f) ≫ (y₁ ⊗ₘ 𝟙 X')) ◁ (B₁ ▷ T)) ⊗≫
          (𝟙 Y ⊗ₘ f) ◁ (slotLift₂₂Mirror X' φ ▷ (r₁ ≫ T)) ⊗≫
          (blockInterchange g f).hom ▷ ((y₃ ⊗ₘ 𝟙 X') ≫ r₁ ≫ T) ⊗≫
          (g ⊗ₘ 𝟙 X) ◁ (((𝟙 G ⊗ₘ f) ≫ (y₃ ⊗ₘ 𝟙 X')) ◁ (B₂ ▷ T)) ⊗≫
          (g ⊗ₘ 𝟙 X) ◁ ((𝟙 G ⊗ₘ f) ◁ (slotLift₂₁Mirror X' ψ ▷ (r₂ ≫ T))) ⊗≫
          (g ⊗ₘ 𝟙 X) ◁ (((𝟙 G ⊗ₘ f) ≫ (y₅ ⊗ₘ 𝟙 X')) ◁ ((B₃ ≫ B₄) ▷ T) ≫ (unitBlockMerge y₅ f).hom ▷ (r₃ ≫ T)) ⊗≫
          (g ⊗ₘ 𝟙 X) ◁ ((y₅ ⊗ₘ f) ◁ (r₃ ◁ τ)) := by
        rw [← whisker_exchange (unitBlockMerge y₅ f).hom]
    -- `blockInterchange⁻¹` past the walk after `g`
    _ = (unitBlockMerge y₁ f).inv ▷ (q₁ ≫ T) ⊗≫
          ((𝟙 Y ⊗ₘ f) ≫ (y₁ ⊗ₘ 𝟙 X')) ◁ (B₁ ▷ T) ⊗≫
          (𝟙 Y ⊗ₘ f) ◁ (slotLift₂₂Mirror X' φ ▷ (r₁ ≫ T)) ⊗≫
          ((blockInterchange g f).hom ▷ ((y₃ ⊗ₘ 𝟙 X') ≫ r₁ ≫ T) ≫ ((g ⊗ₘ 𝟙 X) ≫ (𝟙 G ⊗ₘ f)) ◁ ((y₃ ⊗ₘ 𝟙 X') ◁ (B₂ ▷ T) ⊗≫ slotLift₂₁Mirror X' ψ ▷ (r₂ ≫ T) ⊗≫ (y₅ ⊗ₘ 𝟙 X') ◁ ((B₃ ≫ B₄) ▷ T))) ⊗≫
          (g ⊗ₘ 𝟙 X) ◁ ((unitBlockMerge y₅ f).hom ▷ (r₃ ≫ T)) ⊗≫
          (g ⊗ₘ 𝟙 X) ◁ ((y₅ ⊗ₘ f) ◁ (r₃ ◁ τ)) := by
        bicategory
    _ = (unitBlockMerge y₁ f).inv ▷ (q₁ ≫ T) ⊗≫
          ((𝟙 Y ⊗ₘ f) ≫ (y₁ ⊗ₘ 𝟙 X')) ◁ (B₁ ▷ T) ⊗≫
          (𝟙 Y ⊗ₘ f) ◁ (slotLift₂₂Mirror X' φ ▷ (r₁ ≫ T)) ⊗≫
          (((𝟙 Y ⊗ₘ f) ≫ (g ⊗ₘ 𝟙 X')) ◁ ((y₃ ⊗ₘ 𝟙 X') ◁ (B₂ ▷ T) ⊗≫ slotLift₂₁Mirror X' ψ ▷ (r₂ ≫ T) ⊗≫ (y₅ ⊗ₘ 𝟙 X') ◁ ((B₃ ≫ B₄) ▷ T)) ≫ (blockInterchange g f).hom ▷ ((y₅ ⊗ₘ 𝟙 X') ≫ r₃ ≫ T)) ⊗≫
          (g ⊗ₘ 𝟙 X) ◁ ((unitBlockMerge y₅ f).hom ▷ (r₃ ≫ T)) ⊗≫
          (g ⊗ₘ 𝟙 X) ◁ ((y₅ ⊗ₘ f) ◁ (r₃ ◁ τ)) := by
        rw [← whisker_exchange (blockInterchange g f).hom]
    _ = _ := by
        simp only [slotWalkMirror]
        bicategory

end Frame

end Cattrace.MonoidalBicategory
