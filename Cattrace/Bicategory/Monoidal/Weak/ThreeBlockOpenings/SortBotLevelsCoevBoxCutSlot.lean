import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevBoxLHS
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPastingLeft
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevBoxRHS
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPastingSndThd
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPastingThd
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevBoxTensorator
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitBlockMergeCompRight

/-!
# `SortBotLevelsCoevBoxCutSlot`: a part of the box brick's proof (G1, step (E), B345; G2 hand lv)

DAG node `lem_three_block_openings_sort_bot_levels_coev`. One module of the chain into which `SortBotLevelsCoevBoxCut`
is cut so that every module compiles under the landing limit; the statements of the public names are unchanged.
Source: Campbell–Ponto, proof of Proposition 6.11.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section SlotL

/-- The slot `U_Z ⊗ −` on 2-cells, as a function (the mirror of `slotR`): `⊗` applied to `(𝟙 (𝟙 Z), θ)`. -/
def slotL (Z : B) {X Y : B} {f g : X ⟶ Y} (θ : f ⟶ g) : 𝟙 Z ⊗ₘ f ⟶ 𝟙 Z ⊗ₘ g :=
  (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ θ)

variable (Z : B)

theorem slotL_comp {X Y : B} {f g h : X ⟶ Y} (η : f ⟶ g) (θ : g ⟶ h) : slotL Z (η ≫ θ) = slotL Z η ≫ slotL Z θ := by
  unfold slotL
  rw [← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (Category.comp_id _).symm rfl

theorem slotL_id {X Y : B} (f : X ⟶ Y) : slotL Z (𝟙 f) = 𝟙 (𝟙 Z ⊗ₘ f) := (tensorFun B).map₂_id _

theorem slotL_hom_inv_assoc {X Y : B} {f g : X ⟶ Y} (e : f ≅ g) {k : Z ⊗ X ⟶ Z ⊗ Y} (h : (𝟙 Z ⊗ₘ f) ⟶ k) :
    slotL Z e.hom ≫ slotL Z e.inv ≫ h = h := by
  rw [← Category.assoc, ← slotL_comp, Iso.hom_inv_id, slotL_id, Category.id_comp]

theorem slotL_whiskerLeft {X Y W : B} (f : X ⟶ Y) {g h : Y ⟶ W} (η : g ⟶ h) :
    slotL Z (f ◁ η) = (tensorLeftComp Z f g).inv ≫ (𝟙 Z ⊗ₘ f) ◁ slotL Z η ≫ (tensorLeftComp Z f h).hom :=
  tensorLeft_map₂_whiskerLeft_weak Z f η

theorem slotL_whiskerRight {X Y W : B} {f g : X ⟶ Y} (η : f ⟶ g) (h : Y ⟶ W) :
    slotL Z (η ▷ h) = (tensorLeftComp Z f h).inv ≫ slotL Z η ▷ (𝟙 Z ⊗ₘ h) ≫ (tensorLeftComp Z g h).hom :=
  tensorLeft_map₂_whiskerRight_weak Z η h

theorem slotL_associator {X₀ X₁ X₂ X₃ : B} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (h : X₂ ⟶ X₃) :
    slotL Z (α_ f g h).hom =
      (tensorLeftComp Z (f ≫ g) h).inv ≫ (tensorLeftComp Z f g).inv ▷ (𝟙 Z ⊗ₘ h) ≫ (α_ _ _ _).hom ≫
        (𝟙 Z ⊗ₘ f) ◁ (tensorLeftComp Z g h).hom ≫ (tensorLeftComp Z f (g ≫ h)).hom :=
  tensorLeft_map₂_associator Z f g h

theorem slotL_associator_inv {X₀ X₁ X₂ X₃ : B} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (h : X₂ ⟶ X₃) :
    slotL Z (α_ f g h).inv =
      (tensorLeftComp Z f (g ≫ h)).inv ≫ (𝟙 Z ⊗ₘ f) ◁ (tensorLeftComp Z g h).inv ≫ (α_ _ _ _).inv ≫
        (tensorLeftComp Z f g).hom ▷ (𝟙 Z ⊗ₘ h) ≫ (tensorLeftComp Z (f ≫ g) h).hom :=
  tensorLeft_map₂_associator_inv Z f g h

end SlotL


section NestedCancel

omit [MonoidalBicategoryWeak B] in
theorem whiskerLeft₂_hom_inv_assoc {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) {x y : c ⟶ d} (e : x ≅ y) {k : a ⟶ d} (h : f ≫ g ≫ x ⟶ k) :
    f ◁ (g ◁ e.hom) ≫ f ◁ (g ◁ e.inv) ≫ h = h := by
  rw [← Category.assoc, ← whiskerLeft_comp, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, whiskerLeft_id, Category.id_comp]

omit [MonoidalBicategoryWeak B] in
theorem whiskerLeft₂_inv_hom_assoc {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) {x y : c ⟶ d} (e : x ≅ y) {k : a ⟶ d} (h : f ≫ g ≫ y ⟶ k) :
    f ◁ (g ◁ e.inv) ≫ f ◁ (g ◁ e.hom) ≫ h = h := by
  rw [← Category.assoc, ← whiskerLeft_comp, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, whiskerLeft_id, Category.id_comp]

omit [MonoidalBicategoryWeak B] in
theorem whiskerLeft₃_hom_inv_assoc {a b c d e' : B} (f : a ⟶ b) (g : b ⟶ c) (g' : c ⟶ d) {x y : d ⟶ e'} (e : x ≅ y) {k : a ⟶ e'}
    (h : f ≫ g ≫ g' ≫ x ⟶ k) :
    f ◁ (g ◁ (g' ◁ e.hom)) ≫ f ◁ (g ◁ (g' ◁ e.inv)) ≫ h = h := by
  rw [← Category.assoc, ← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, whiskerLeft_id,
    whiskerLeft_id, Category.id_comp]

omit [MonoidalBicategoryWeak B] in
theorem whiskerLeft₃_inv_hom_assoc {a b c d e' : B} (f : a ⟶ b) (g : b ⟶ c) (g' : c ⟶ d) {x y : d ⟶ e'} (e : x ≅ y) {k : a ⟶ e'}
    (h : f ≫ g ≫ g' ≫ y ⟶ k) :
    f ◁ (g ◁ (g' ◁ e.inv)) ≫ f ◁ (g ◁ (g' ◁ e.hom)) ≫ h = h := by
  rw [← Category.assoc, ← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, whiskerLeft_id,
    whiskerLeft_id, Category.id_comp]

end NestedCancel


section UnitSplit

/-- `lunitInvUnitSplit⁻¹` cell by cell: the naturality of `L•` at `L•_I` inverted, then Stay's `λ_{I,I}` for `L•` inverted. -/
theorem lunitInvUnitSplit_inv :
    (@lunitInvUnitSplit B _ _).inv =
      (α_ _ _ _).inv ≫ (lunitInvNaturalityWeak (lunitInv (unitObj B))).inv ▷ assocInv (unitObj B) (unitObj B) (unitObj B) ≫
        (α_ _ _ _).hom ≫ lunitInv (unitObj B) ◁ (lunitInvTensor (unitObj B) (unitObj B)).inv := by
  simp only [lunitInvUnitSplit, bicategoricalIsoComp, Iso.trans_inv, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
    Category.id_comp, Category.assoc]
  rw [show @lunitInvNatLunitInv B _ _ = lunitInvNaturalityWeak (lunitInv (unitObj B)) from rfl]
  bicategory

end UnitSplit

section PrefixInv

variable {R R' S S' P P' : B} (cR : unitObj B ⟶ R ⊗ R') (cS : unitObj B ⟶ S ⊗ S') (M : R ⟶ S) (N : S ⟶ P)

/-- The inverse of `prefixMove`, cell by cell. -/
theorem prefixMove_inv :
    (prefixMove cR cS M N).inv =
      𝟙 _ ⊗≫ lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cR) ◁ ((tensorRightComp cS (N ⊗ₘ 𝟙 S') (R ⊗ R')).inv ▷ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')))) ⊗≫
        lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cR) ◁ ((cS ⊗ₘ 𝟙 (R ⊗ R')) ◁ (blockInterchange (N ⊗ₘ 𝟙 S') (M ⊗ₘ 𝟙 R')).inv)) ⊗≫
        lunitInv (unitObj B) ◁ ((unitBlockMerge cS cR).hom ▷ ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ ((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')))) ⊗≫
        𝟙 _ := by
  simp only [prefixMove, bicategoricalIsoComp, Iso.trans_inv, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv,
    Category.id_comp, whiskerLeft_comp, Category.assoc]
  bicategory

/-- `prefixMove⁻¹` with the associators written out. -/
theorem prefixMove_inv_explicit :
    (prefixMove cR cS M N).inv =
      (α_ _ _ _).hom ≫ (α_ _ _ _).hom ≫ lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cR) ◁ ((tensorRightComp cS (N ⊗ₘ 𝟙 S') (R ⊗ R')).inv ▷ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')))) ≫
        lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cR) ◁ (α_ _ _ _).hom) ≫ lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cR) ◁ ((cS ⊗ₘ 𝟙 (R ⊗ R')) ◁ (blockInterchange (N ⊗ₘ 𝟙 S') (M ⊗ₘ 𝟙 R')).inv)) ≫ lunitInv (unitObj B) ◁ (α_ _ _ _).inv ≫
        lunitInv (unitObj B) ◁ ((unitBlockMerge cS cR).hom ▷ ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ ((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')))) := by
  simp only [prefixMove, bicategoricalIsoComp, Iso.trans_inv, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv,
    Category.id_comp, whiskerLeft_comp, Category.assoc]
  bicategory

end PrefixInv

section LHS

variable {R R' S S' P P' V : B} (cR : unitObj B ⟶ R ⊗ R') (cS : unitObj B ⟶ S ⊗ S') (cP : unitObj B ⟶ P ⊗ P')
  (eS : S' ⊗ S ⟶ unitObj B) (eP : P' ⊗ P ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P) (tail : P ⊗ R' ⟶ V)

/-- **(R1) The slot lift of `prefixMove⁻¹`, letter by letter.** The three merges of the slot (`tensorLeftComp`), `prefixMove⁻¹` in the slot and
the split `splitLeftGen₂` equal the three cells of `prefixMove⁻¹` lifted into the slot `U_A ⊗ −` one letter at a time (the split of
`(C'_S ⊙ (N ⊗ U)) ⊗ U`, the interchange of `(N ⊗ U) ⊗ U` with `U ⊗ (M ⊗ U)` inverted, the merge `unitBlockMerge C'_S C'_R`), each between
the `tensorLeftComp`s of its two letters. -/
theorem slot_lift_prefix :
    (tensorLeftComp (P ⊗ P') (lunitInv (unitObj B)) (𝟙 (unitObj B) ⊗ₘ cR)).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')))) ≫ (α_ _ _ _).inv ≫
        (tensorLeftComp (P ⊗ P') (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))).hom ▷ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ (tensorLeftComp (P ⊗ P') ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ≫ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))).hom ≫
        slotL (P ⊗ P') (prefixMove cR cS M N).inv ≫ (splitLeftGen₂ cR cS M N (P ⊗ P')).hom =
      (𝟙 _ ⊗≫ (𝟙 (P ⊗ P') ⊗ₘ lunitInv (unitObj B)) ◁ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 (unitObj B) ⊗ₘ cR)) ◁ ((slotL (P ⊗ P') (tensorRightComp cS (N ⊗ₘ 𝟙 S') (R ⊗ R')).inv ≫ (tensorLeftComp (P ⊗ P') (cS ⊗ₘ 𝟙 (R ⊗ R')) ((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (R ⊗ R'))).inv) ▷ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))))) ⊗≫
        (𝟙 (P ⊗ P') ⊗ₘ lunitInv (unitObj B)) ◁ ((𝟙 (P ⊗ P') ⊗ₘ (𝟙 (unitObj B) ⊗ₘ cR)) ◁ ((𝟙 (P ⊗ P') ⊗ₘ (cS ⊗ₘ 𝟙 (R ⊗ R'))) ◁ ((tensorLeftComp (P ⊗ P') ((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (R ⊗ R')) (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))).hom ≫ slotL (P ⊗ P') (blockInterchange (N ⊗ₘ 𝟙 S') (M ⊗ₘ 𝟙 R')).inv))) ⊗≫
        (𝟙 (P ⊗ P') ⊗ₘ lunitInv (unitObj B)) ◁ (((tensorLeftComp (P ⊗ P') (𝟙 (unitObj B) ⊗ₘ cR) (cS ⊗ₘ 𝟙 (R ⊗ R'))).hom ≫ slotL (P ⊗ P') (unitBlockMerge cS cR).hom) ▷ (𝟙 (P ⊗ P') ⊗ₘ ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ ((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))))) ⊗≫
        (𝟙 (P ⊗ P') ⊗ₘ lunitInv (unitObj B)) ◁ ((𝟙 (P ⊗ P') ⊗ₘ (cS ⊗ₘ cR)) ◁ (tensorLeftComp (P ⊗ P') (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))).inv) ⊗≫ 𝟙 _ :
        ((𝟙 (P ⊗ P') ⊗ₘ lunitInv (unitObj B)) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (unitObj B) ⊗ₘ cR))) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((cS ≫ (N ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 (R ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ⟶ (𝟙 (P ⊗ P') ⊗ₘ lunitInv (unitObj B)) ≫ (𝟙 (P ⊗ P') ⊗ₘ (cS ⊗ₘ cR)) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')))) := by
  rw [prefixMove_inv_explicit, splitLeftGen₂_hom]
  simp only [slotL_comp, slotL_associator, slotL_associator_inv, slotL_whiskerLeft, slotL_whiskerRight, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc,
    hom_inv_whiskerRight_assoc, whiskerLeft₂_hom_inv_assoc]
  rw [whisker_exchange_assoc]
  simp only [hom_inv_whiskerRight_assoc, comp_whiskerLeft, Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft₂_hom_inv_assoc]
  bicategory


/-- The slot cells of `prefixMove⁻¹` and of the slot join at the letters `(N ⊗ U) ⊗ U`, `U ⊗ (M ⊗ U)`: the lifted `blockInterchange⁻¹`, the
split and merge of `U ⊗ (M ⊗ U)`, `(N ⊗ U) ⊗ U` and the lifted `unitBlockMerge` make the lifted `blockUnitMerge (N ⊗ U) (M ⊗ U)`. -/
theorem slot_merge_bum :
    ((tensorLeftComp (P ⊗ P') ((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (R ⊗ R')) (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))).hom ≫ slotL (P ⊗ P') (blockInterchange (N ⊗ₘ 𝟙 S') (M ⊗ₘ 𝟙 R')).inv) ≫ (tensorLeftComp (P ⊗ P') (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))).inv ≫ ((tensorLeftComp (P ⊗ P') (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (P ⊗ P')) ×ₘ (unitBlockMerge (N ⊗ₘ 𝟙 S') (M ⊗ₘ 𝟙 R')).hom)) =
      (tensorLeftComp (P ⊗ P') ((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (R ⊗ R')) (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))).hom ≫ (tensorFun B).map₂ ((𝟙 (𝟙 (P ⊗ P')) ×ₘ (blockUnitMerge (N ⊗ₘ 𝟙 S') (M ⊗ₘ 𝟙 R')).hom : (𝟙 (P ⊗ P') ×ₘ (((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (P ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')))) ⟶ (𝟙 (P ⊗ P') ×ₘ ((N ⊗ₘ 𝟙 S') ⊗ₘ (M ⊗ₘ 𝟙 R'))))) := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  unfold slotL
  rw [← PrelaxFunctor.map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp [blockInterchange])

end LHS

end Cattrace.MonoidalBicategory
