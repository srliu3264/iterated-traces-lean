import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.G1XiOpenHelpers
import Cattrace.Bicategory.Monoidal.NecklaceSlotOpen
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitCarry
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# G1 helpers for the right residue's `openF`/Ξ exchanges (`rcR_openSlot_Xi`, `rcR_openPent_Xi`)
(`lem_compare_3_shadows_rearrangement_compat_right`, G3; G1 hand B, 2026-10-31)

The right residue opens its slots by `slotSinkSrc` (pentagon side, depth 0) and by `openSlotFour` nested under three strands with
`nestSplit₄` (slot side). Both openings pass a 2-cell of the tail: `whisker_exchange` for the opening cell `σ ▷ rest`, the naturality
of the associator for the re-nesting, and the naturality of `nestSplit₄` in its last argument (`rcRg1_nestSplit₄_natural`: its
`≪⊗≫` resolves to `assoc`/`whiskerLeft` thrice, all natural). The generic chain lemmas are in
`CompareThreeShadowsRearrangementCompat.G1XiOpenHelpers`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

section Pair

variable {B : Type u} [Bicategory.{w, v} B] {x y m z : B}

/-- A slot `s` opened into two events `s₁ ≫ s₂` (`σ`, then the associator to the right-nested form) passes a 2-cell `θ` of the rest. -/
theorem rcRg1_openPair_exchange_hom {s : x ⟶ y} {s₁ : x ⟶ m} {s₂ : m ⟶ y} (σ : s ≅ s₁ ≫ s₂) {r r' : y ⟶ z} (θ : r ≅ r') :
    (whiskerRightIso σ r ≪≫ α_ s₁ s₂ r).hom ≫ (whiskerLeftIso s₁ (whiskerLeftIso s₂ θ)).hom =
      (whiskerLeftIso s θ).hom ≫ (whiskerRightIso σ r' ≪≫ α_ s₁ s₂ r').hom := by
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc, whisker_exchange_assoc,
    associator_naturality_right]

end Pair

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- `nestSplit₄ P e₁ e₂ e₃ e₄ −` is natural in its last argument. -/
theorem rcRg1_nestSplit₄_natural (P : List B) {X Y Z W V U : B} (e₁ : X ⟶ Y) (e₂ : Y ⟶ Z) (e₃ : Z ⟶ W) (e₄ : W ⟶ V)
    {rest rest' : nestObj P V ⟶ U} (θ : rest ≅ rest') :
    nestSplit₄ P e₁ e₂ e₃ e₄ rest ≪≫
        whiskerLeftIso (nestHom P e₁) (whiskerLeftIso (nestHom P e₂) (whiskerLeftIso (nestHom P e₃)
          (whiskerLeftIso (nestHom P e₄) θ))) =
      whiskerLeftIso (nestHom P (e₁ ≫ e₂ ≫ e₃ ≫ e₄)) θ ≪≫ nestSplit₄ P e₁ e₂ e₃ e₄ rest' := by
  ext
  simp only [nestSplit₄, bicategoricalIsoComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, id_whiskerRight, Category.comp_id, Category.assoc, whisker_exchange_assoc]
  bicategory

/-- The slot-side opening `nestIso P (openSlotFour …) ▷ rest ≪≫ nestSplit₄ P … rest` passes a 2-cell `θ` of the rest. -/
theorem rcRg1_openFour_exchange (P : List B) {X Y Z W V U : B} (e₁ : X ⟶ Y) (e₂ : Y ⟶ Z) (e₃ : Z ⟶ W) (e₄ : W ⟶ V)
    {s : nestObj P X ⟶ nestObj P V} (op : s ≅ nestHom P (e₁ ≫ e₂ ≫ e₃ ≫ e₄)) {rest rest' : nestObj P V ⟶ U} (θ : rest ≅ rest') :
    (whiskerRightIso op rest ≪≫ nestSplit₄ P e₁ e₂ e₃ e₄ rest) ≪≫
        whiskerLeftIso (nestHom P e₁) (whiskerLeftIso (nestHom P e₂) (whiskerLeftIso (nestHom P e₃)
          (whiskerLeftIso (nestHom P e₄) θ))) =
      whiskerLeftIso s θ ≪≫ (whiskerRightIso op rest' ≪≫ nestSplit₄ P e₁ e₂ e₃ e₄ rest') := by
  rw [Iso.trans_assoc, rcRg1_nestSplit₄_natural, ← Iso.trans_assoc, ← whiskerLeftIso_whiskerRightIso_exchange, Iso.trans_assoc]

end MonoidalBicategory

end Cattrace
