import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorMapUnitorSlots
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPasting
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPastingLeft

/-!
# Composite units through the slots `(−) ⊗ U_X` and `U_X ⊗ (−)`

Toolkit bricks for `lem_pentrev_associahedron` (UE's plan, pieces P2/P3 of L2/L2'): the unit of a composite adjoint equivalence
`compUnit₂ η₁ η₂ : 𝟙 a ≅ (s₁ ⊙ s₂) ⊙ (t₂ ⊙ t₁)` (Struct, section Variations), carried through `tensorRight X` (resp. `tensorLeft X`), is the
`compUnit₂` of the carried letter units `whiskerRightEquivUnit η₁ X`, `whiskerRightEquivUnit η₂ X` (resp. `whiskerLeftEquivUnit X ·`) up to the
tensorators of the two words and the unit constraint `ι_{a,X}`:
* `tensorRight_map₂_compUnit₂_inv`: the 2-cell form, `⊗.map₂ ((compUnit₂ η₁ η₂).inv ×ₘ 𝟙 U_X)` = split of `(s₁ ⊙ s₂) ⊗ U_X`, `(t₂ ⊙ t₁) ⊗ U_X`
  and of the two letters, then `(compUnit₂ (η₁ ⊗ U_X) (η₂ ⊗ U_X))⁻¹`, then `ι⁻¹_{a,X}`;
* `whiskerRightEquivUnit_compUnit₂`: the Iso form, `whiskerRightEquivUnit (compUnit₂ η₁ η₂) X = compUnit₂ (η₁ ⊗ U_X) (η₂ ⊗ U_X) ≪≫ merges` —
  this is what turns a letter-wise unit nest of a word into the right-nested canonical nest of UE's §1 (η(s₁) η(s₂) η(s₃) of L2);
* the `tensorLeft` twins `tensorLeft_map₂_compUnit₂_inv`, `whiskerLeftEquivUnit_compUnit₂`.
PROOF IDEA (the recipe of `pentagonInvPair_tensorRight_hom`, PentagonInvPairTensorRight, and its REPORT lessons): `compUnit₂`'s inverse is
`α ≫ s₁ ◁ (α⁻¹ ≫ η₂.inv ▷ t₁ ≫ (λ_ t₁).hom) ≫ η₁.inv`; split `⊗.map₂` of this composite by `(tensorRight X).map₂_comp`, the split STATED in
direct style `(tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 X) : s ×ₘ 𝟙 X ⟶ t ×ₘ 𝟙 X)` and closed by `exact` (the `tensorRight_map₂` seam is rfl but `rw`-opaque);
push with `tensorRight_map₂_associator(_inv)`, `tensorRight_map₂_whiskerLeft_weak`, `tensorRight_map₂_whiskerRight_weak`,
`tensorRight_map₂_leftUnitor` (TensorMapUnitorSlots); unfold the two `whiskerRightEquivUnit`s on the right
(`(mapId).symm ≪≫ map₂Iso (prod η refl) ≪≫ (tensorRightComp).symm`: `Iso.trans_inv`, `PrelaxFunctor.map₂Iso_inv`, `Iso.prod_inv`, `Iso.refl_inv`)
and `compUnit₂`; `prod_id` for `mapId`'s pair identity; cancellation `simp only [← whiskerLeft_comp_assoc, Iso.hom_inv_id_assoc, …]`;
`bicategory` (a pair separated by a ⊗≫-associator needs `comp_whiskerLeft` in the unfolding simp or an explicit `rw [Iso.inv_hom_id,
whiskerLeft_id]` step). The Iso form: `rw [← Iso.inv_eq_inv]`, unfold `whiskerRightEquivUnit` on both sides, `rw [tensorRight_map₂_compUnit₂_inv]`,
`bicategory`. Binder `MonoidalBicategoryStruct`; namespace `Cattrace.MonoidalBicategory`. Statements frozen by G3 hand DS 2026-11-15 (text protocol
for G2); proofs by a G4 hand.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- **A composite unit through `(−) ⊗ U_X`** (module docstring): `⊗.map₂ ((compUnit₂ η₁ η₂).inv ×ₘ 𝟙 U_X)` is the split of the two words,
the split of the two letters on each side, `(compUnit₂ (whiskerRightEquivUnit η₁ X) (whiskerRightEquivUnit η₂ X))⁻¹`, then `ι⁻¹_{a,X}`. -/
theorem tensorRight_map₂_compUnit₂_inv {a b c : B} {s₁ : a ⟶ b} {t₁ : b ⟶ a} {s₂ : b ⟶ c} {t₂ : c ⟶ b}
    (η₁ : 𝟙 a ≅ s₁ ≫ t₁) (η₂ : 𝟙 b ≅ s₂ ≫ t₂) (X : B) :
    (tensorFun B).map₂ ((compUnit₂ η₁ η₂).inv ×ₘ 𝟙 (𝟙 X)) =
      (tensorRightComp (s₁ ≫ s₂) (t₂ ≫ t₁) X).inv ≫
        (tensorRightComp s₁ s₂ X).inv ▷ ((t₂ ≫ t₁) ⊗ₘ 𝟙 X) ≫
        ((s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X)) ◁ (tensorRightComp t₂ t₁ X).inv ≫
        (compUnit₂ (whiskerRightEquivUnit η₁ X) (whiskerRightEquivUnit η₂ X)).inv ≫
        ((tensorFun B).mapId (a, X)).inv := by
  -- the inverse of a composite unit, letter by letter
  have hcu : (compUnit₂ η₁ η₂).inv =
      (α_ s₁ s₂ (t₂ ≫ t₁)).hom ≫ s₁ ◁ ((α_ s₂ t₂ t₁).inv ≫ η₂.inv ▷ t₁ ≫ (λ_ t₁).hom) ≫ η₁.inv := by
    simp only [compUnit₂, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
  -- direct-style splits of ⊗.map₂ along the composites ((tensorRight X).map₂_comp, closed by `exact` across the rfl seam)
  have hsplit : (tensorFun B).map₂ (((α_ s₁ s₂ (t₂ ≫ t₁)).hom ≫ s₁ ◁ ((α_ s₂ t₂ t₁).inv ≫ η₂.inv ▷ t₁ ≫ (λ_ t₁).hom) ≫ η₁.inv) ×ₘ 𝟙 (𝟙 X) :
        ((s₁ ≫ s₂) ≫ (t₂ ≫ t₁)) ×ₘ 𝟙 X ⟶ 𝟙 a ×ₘ 𝟙 X) =
      (tensorFun B).map₂ ((α_ s₁ s₂ (t₂ ≫ t₁)).hom ×ₘ 𝟙 (𝟙 X) : ((s₁ ≫ s₂) ≫ (t₂ ≫ t₁)) ×ₘ 𝟙 X ⟶ (s₁ ≫ s₂ ≫ (t₂ ≫ t₁)) ×ₘ 𝟙 X) ≫
        (tensorFun B).map₂ ((s₁ ◁ ((α_ s₂ t₂ t₁).inv ≫ η₂.inv ▷ t₁ ≫ (λ_ t₁).hom)) ×ₘ 𝟙 (𝟙 X) :
          (s₁ ≫ s₂ ≫ (t₂ ≫ t₁)) ×ₘ 𝟙 X ⟶ (s₁ ≫ t₁) ×ₘ 𝟙 X) ≫
        (tensorFun B).map₂ (η₁.inv ×ₘ 𝟙 (𝟙 X) : (s₁ ≫ t₁) ×ₘ 𝟙 X ⟶ 𝟙 a ×ₘ 𝟙 X) := by
    have h : (tensorRight X).map₂ ((α_ s₁ s₂ (t₂ ≫ t₁)).hom ≫ s₁ ◁ ((α_ s₂ t₂ t₁).inv ≫ η₂.inv ▷ t₁ ≫ (λ_ t₁).hom) ≫ η₁.inv) =
        (tensorRight X).map₂ (α_ s₁ s₂ (t₂ ≫ t₁)).hom ≫
          (tensorRight X).map₂ (s₁ ◁ ((α_ s₂ t₂ t₁).inv ≫ η₂.inv ▷ t₁ ≫ (λ_ t₁).hom)) ≫ (tensorRight X).map₂ η₁.inv := by
      simp only [PrelaxFunctor.map₂_comp]
    exact h
  have hsplit2 : (tensorFun B).map₂ (((α_ s₂ t₂ t₁).inv ≫ η₂.inv ▷ t₁ ≫ (λ_ t₁).hom) ×ₘ 𝟙 (𝟙 X) :
        (s₂ ≫ (t₂ ≫ t₁)) ×ₘ 𝟙 X ⟶ t₁ ×ₘ 𝟙 X) =
      (tensorFun B).map₂ ((α_ s₂ t₂ t₁).inv ×ₘ 𝟙 (𝟙 X) : (s₂ ≫ (t₂ ≫ t₁)) ×ₘ 𝟙 X ⟶ ((s₂ ≫ t₂) ≫ t₁) ×ₘ 𝟙 X) ≫
        (tensorFun B).map₂ ((η₂.inv ▷ t₁) ×ₘ 𝟙 (𝟙 X) : ((s₂ ≫ t₂) ≫ t₁) ×ₘ 𝟙 X ⟶ (𝟙 b ≫ t₁) ×ₘ 𝟙 X) ≫
        (tensorFun B).map₂ ((λ_ t₁).hom ×ₘ 𝟙 (𝟙 X) : (𝟙 b ≫ t₁) ×ₘ 𝟙 X ⟶ t₁ ×ₘ 𝟙 X) := by
    have h : (tensorRight X).map₂ ((α_ s₂ t₂ t₁).inv ≫ η₂.inv ▷ t₁ ≫ (λ_ t₁).hom) =
        (tensorRight X).map₂ (α_ s₂ t₂ t₁).inv ≫ (tensorRight X).map₂ (η₂.inv ▷ t₁) ≫ (tensorRight X).map₂ (λ_ t₁).hom := by
      simp only [PrelaxFunctor.map₂_comp]
    exact h
  -- the letter units: ⊗.map₂ (η⁻¹ ×ₘ 𝟙) in whiskerRightEquivUnit letters
  have hη₁ : (tensorFun B).map₂ (η₁.inv ×ₘ 𝟙 (𝟙 X) : (s₁ ≫ t₁) ×ₘ 𝟙 X ⟶ 𝟙 a ×ₘ 𝟙 X) =
      (tensorRightComp s₁ t₁ X).inv ≫ (whiskerRightEquivUnit η₁ X).inv ≫ ((tensorFun B).mapId (a, X)).inv := by
    simp only [whiskerRightEquivUnit, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
      Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]
  have hη₂ : (tensorFun B).map₂ (η₂.inv ×ₘ 𝟙 (𝟙 X) : (s₂ ≫ t₂) ×ₘ 𝟙 X ⟶ 𝟙 b ×ₘ 𝟙 X) =
      (tensorRightComp s₂ t₂ X).inv ≫ (whiskerRightEquivUnit η₂ X).inv ≫ ((tensorFun B).mapId (b, X)).inv := by
    simp only [whiskerRightEquivUnit, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
      Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]
  -- push ⊗.map₂ through the letters (slot laws; P1's `tensorRight_map₂_leftUnitor` for the λ), unfold the carried compUnit₂, cancel, glue
  rw [hcu, hsplit, tensorRight_map₂_associator, tensorRight_map₂_whiskerLeft_weak, hsplit2, tensorRight_map₂_associator_inv,
    tensorRight_map₂_whiskerRight_weak, tensorRight_map₂_leftUnitor, hη₁, hη₂]
  simp only [compUnit₂, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, prod_id, Category.assoc]
  simp only [← whiskerLeft_comp_assoc, ← comp_whiskerRight_assoc, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id,
    Category.comp_id]
  bicategory

/-- **The carried unit of a composite is the composite of the carried units** (module docstring): `whiskerRightEquivUnit (compUnit₂ η₁ η₂) X`
is `compUnit₂ (whiskerRightEquivUnit η₁ X) (whiskerRightEquivUnit η₂ X)` followed by the merges `tensorRightComp s₁ s₂ X ▷ _`,
`_ ◁ tensorRightComp t₂ t₁ X` (from `tensorRight_map₂_compUnit₂_inv` by `Iso.inv_eq_inv`). -/
theorem whiskerRightEquivUnit_compUnit₂ {a b c : B} {s₁ : a ⟶ b} {t₁ : b ⟶ a} {s₂ : b ⟶ c} {t₂ : c ⟶ b}
    (η₁ : 𝟙 a ≅ s₁ ≫ t₁) (η₂ : 𝟙 b ≅ s₂ ≫ t₂) (X : B) :
    whiskerRightEquivUnit (compUnit₂ η₁ η₂) X =
      compUnit₂ (whiskerRightEquivUnit η₁ X) (whiskerRightEquivUnit η₂ X) ≪≫
        whiskerRightIso (tensorRightComp s₁ s₂ X) ((t₂ ⊗ₘ 𝟙 X) ≫ (t₁ ⊗ₘ 𝟙 X)) ≪≫
        whiskerLeftIso ((s₁ ≫ s₂) ⊗ₘ 𝟙 X) (tensorRightComp t₂ t₁ X) := by
  -- the carried composite unit, inverted and unfolded to ⊗.map₂ of the inverse (`tensorRight_map₂_compUnit₂_inv` applies), then
  -- the two tensorator pairs cancel and the two whiskered splits change places (`whisker_exchange`)
  have hL : (whiskerRightEquivUnit (compUnit₂ η₁ η₂) X).inv =
      (tensorRightComp (s₁ ≫ s₂) (t₂ ≫ t₁) X).hom ≫ (tensorFun B).map₂ ((compUnit₂ η₁ η₂).inv ×ₘ 𝟙 (𝟙 X)) ≫
        ((tensorFun B).mapId (a, X)).hom := by
    simp only [whiskerRightEquivUnit, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
      Category.assoc]
  apply Iso.ext
  rw [← Iso.inv_eq_inv, hL, tensorRight_map₂_compUnit₂_inv, Iso.trans_inv, Iso.trans_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [whisker_exchange_assoc]

/-- **A composite unit through `U_X ⊗ (−)`**: the `tensorLeft` twin of `tensorRight_map₂_compUnit₂_inv` (`tensorLeftComp`,
`whiskerLeftEquivUnit X`, `ι_{X,a}`; module docstring). -/
theorem tensorLeft_map₂_compUnit₂_inv (X : B) {a b c : B} {s₁ : a ⟶ b} {t₁ : b ⟶ a} {s₂ : b ⟶ c} {t₂ : c ⟶ b}
    (η₁ : 𝟙 a ≅ s₁ ≫ t₁) (η₂ : 𝟙 b ≅ s₂ ≫ t₂) :
    (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (compUnit₂ η₁ η₂).inv) =
      (tensorLeftComp X (s₁ ≫ s₂) (t₂ ≫ t₁)).inv ≫
        (tensorLeftComp X s₁ s₂).inv ▷ (𝟙 X ⊗ₘ (t₂ ≫ t₁)) ≫
        ((𝟙 X ⊗ₘ s₁) ≫ (𝟙 X ⊗ₘ s₂)) ◁ (tensorLeftComp X t₂ t₁).inv ≫
        (compUnit₂ (whiskerLeftEquivUnit X η₁) (whiskerLeftEquivUnit X η₂)).inv ≫
        ((tensorFun B).mapId (X, a)).inv := by
  -- the inverse of `compUnit₂` as a composite of three 2-cells, the middle one a left whiskering of three
  have hc : (compUnit₂ η₁ η₂).inv =
      (α_ s₁ s₂ (t₂ ≫ t₁)).hom ≫ s₁ ◁ ((α_ s₂ t₂ t₁).inv ≫ η₂.inv ▷ t₁ ≫ (λ_ t₁).hom) ≫ η₁.inv := by
    simp only [compUnit₂, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
  -- `⊗.map₂ (𝟙 ×ₘ −)` is `(tensorLeft X).map₂` (rfl): its composition law splits the five factors; the splits STATED in the
  -- direct form with the pair 1-cells ascribed and closed across the rfl seam by the pseudofunctor's `map₂_comp`
  have h1 : (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ ((α_ s₁ s₂ (t₂ ≫ t₁)).hom ≫ s₁ ◁ ((α_ s₂ t₂ t₁).inv ≫ η₂.inv ▷ t₁ ≫ (λ_ t₁).hom) ≫ η₁.inv) :
        (𝟙 X ×ₘ ((s₁ ≫ s₂) ≫ (t₂ ≫ t₁))) ⟶ (𝟙 X ×ₘ 𝟙 a)) =
      (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (α_ s₁ s₂ (t₂ ≫ t₁)).hom :
          (𝟙 X ×ₘ ((s₁ ≫ s₂) ≫ (t₂ ≫ t₁))) ⟶ (𝟙 X ×ₘ (s₁ ≫ s₂ ≫ (t₂ ≫ t₁)))) ≫
        (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (s₁ ◁ ((α_ s₂ t₂ t₁).inv ≫ η₂.inv ▷ t₁ ≫ (λ_ t₁).hom) ≫ η₁.inv) :
          (𝟙 X ×ₘ (s₁ ≫ s₂ ≫ (t₂ ≫ t₁))) ⟶ (𝟙 X ×ₘ 𝟙 a)) :=
    (tensorLeft X).map₂_comp _ _
  have h2 : (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (s₁ ◁ ((α_ s₂ t₂ t₁).inv ≫ η₂.inv ▷ t₁ ≫ (λ_ t₁).hom) ≫ η₁.inv) :
        (𝟙 X ×ₘ (s₁ ≫ s₂ ≫ (t₂ ≫ t₁))) ⟶ (𝟙 X ×ₘ 𝟙 a)) =
      (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (s₁ ◁ ((α_ s₂ t₂ t₁).inv ≫ η₂.inv ▷ t₁ ≫ (λ_ t₁).hom)) :
          (𝟙 X ×ₘ (s₁ ≫ s₂ ≫ (t₂ ≫ t₁))) ⟶ (𝟙 X ×ₘ (s₁ ≫ t₁))) ≫
        (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ η₁.inv : (𝟙 X ×ₘ (s₁ ≫ t₁)) ⟶ (𝟙 X ×ₘ 𝟙 a)) :=
    (tensorLeft X).map₂_comp _ _
  have h3 : (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ ((α_ s₂ t₂ t₁).inv ≫ η₂.inv ▷ t₁ ≫ (λ_ t₁).hom) :
        (𝟙 X ×ₘ (s₂ ≫ t₂ ≫ t₁)) ⟶ (𝟙 X ×ₘ t₁)) =
      (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (α_ s₂ t₂ t₁).inv : (𝟙 X ×ₘ (s₂ ≫ t₂ ≫ t₁)) ⟶ (𝟙 X ×ₘ ((s₂ ≫ t₂) ≫ t₁))) ≫
        (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (η₂.inv ▷ t₁ ≫ (λ_ t₁).hom) : (𝟙 X ×ₘ ((s₂ ≫ t₂) ≫ t₁)) ⟶ (𝟙 X ×ₘ t₁)) :=
    (tensorLeft X).map₂_comp _ _
  have h4 : (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (η₂.inv ▷ t₁ ≫ (λ_ t₁).hom) : (𝟙 X ×ₘ ((s₂ ≫ t₂) ≫ t₁)) ⟶ (𝟙 X ×ₘ t₁)) =
      (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (η₂.inv ▷ t₁) : (𝟙 X ×ₘ ((s₂ ≫ t₂) ≫ t₁)) ⟶ (𝟙 X ×ₘ (𝟙 b ≫ t₁))) ≫
        (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (λ_ t₁).hom : (𝟙 X ×ₘ (𝟙 b ≫ t₁)) ⟶ (𝟙 X ×ₘ t₁)) :=
    (tensorLeft X).map₂_comp _ _
  rw [hc, h1, h2, tensorLeft_map₂_associator, tensorLeft_map₂_whiskerLeft_weak, h3, h4, tensorLeft_map₂_associator_inv,
    tensorLeft_map₂_whiskerRight_weak, tensorLeft_map₂_leftUnitor]
  -- the right-hand side in letters: `compUnit₂` and the two carried units unfolded, the tensorators and `ι` cancelled
  simp only [compUnit₂, whiskerLeftEquivUnit, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
    whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight,
    Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id, Category.comp_id]
  bicategory

/-- **The carried unit of a composite through `U_X ⊗ (−)`**: the `tensorLeft` twin of `whiskerRightEquivUnit_compUnit₂`
(from `tensorLeft_map₂_compUnit₂_inv` by `Iso.inv_eq_inv`; module docstring). -/
theorem whiskerLeftEquivUnit_compUnit₂ (X : B) {a b c : B} {s₁ : a ⟶ b} {t₁ : b ⟶ a} {s₂ : b ⟶ c} {t₂ : c ⟶ b}
    (η₁ : 𝟙 a ≅ s₁ ≫ t₁) (η₂ : 𝟙 b ≅ s₂ ≫ t₂) :
    whiskerLeftEquivUnit X (compUnit₂ η₁ η₂) =
      compUnit₂ (whiskerLeftEquivUnit X η₁) (whiskerLeftEquivUnit X η₂) ≪≫
        whiskerRightIso (tensorLeftComp X s₁ s₂) ((𝟙 X ⊗ₘ t₂) ≫ (𝟙 X ⊗ₘ t₁)) ≪≫
        whiskerLeftIso (𝟙 X ⊗ₘ (s₁ ≫ s₂)) (tensorLeftComp X t₂ t₁) := by
  apply Iso.ext
  rw [← Iso.inv_eq_inv]
  -- the inverse of the carried composite unit, in letters (the inverse of `whiskerLeftEquivUnit`'s definition)
  have hl : (whiskerLeftEquivUnit X (compUnit₂ η₁ η₂)).inv =
      (tensorLeftComp X (s₁ ≫ s₂) (t₂ ≫ t₁)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (compUnit₂ η₁ η₂).inv) ≫
        ((tensorFun B).mapId (X, a)).hom := by
    simp only [whiskerLeftEquivUnit, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
      Category.assoc]
  rw [hl, tensorLeft_map₂_compUnit₂_inv]
  simp only [Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id,
    Category.comp_id]
  -- the two merges in the other order: one exchange
  rw [whisker_exchange_assoc]

end Cattrace.MonoidalBicategory
