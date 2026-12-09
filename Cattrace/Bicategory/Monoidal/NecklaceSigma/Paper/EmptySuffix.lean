import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.HEqCell

/-!
# The core-instance encoding kit, layer W (module 4v): the empty suffix (W4v)

When the swapped pair ENDS the word, the cores land the step as `p ◁ brick` with no associator sandwich (the K rows carry none when nothing
follows), while the per-kind lemmas conclude with `p.eval ◁ ((α_ a b q.evalBare).inv ≫ (θ ▷ q.evalBare) ≫ (α_ a' b' q.evalBare).hom)` and
`q.evalBare = 𝟙 _` for the empty word. `heq_sandwich_nil` bridges the two (G3 LB's F3, 07:15Z). Node `lem_necklace_sigma_kit_windows`.
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma.Paper

open CategoryTheory Bicategory Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- `θ ▷ 𝟙 _` is `θ`, with the boundaries. -/
theorem HEqCell.strip_whiskerRight_id {X Y : B} {u v : X ⟶ Y} (θ : u ⟶ v) : HEqCell (θ ▷ 𝟙 Y) θ := by
  refine ⟨rfl, rfl, heq_of_eq (Bicategory.Strict.comp_id _), heq_of_eq (Bicategory.Strict.comp_id _), ?_⟩
  simp only [Bicategory.whiskerRight_id, Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv]
  exact heq_eqToHom_conj_cells _ _ θ

/-- **The empty-suffix bridge**: the landed `P ◁ θ` against the kit's `P ◁ ((α_ a b (𝟙 _)).inv ≫ (θ ▷ 𝟙 _) ≫ (α_ a' b' (𝟙 _)).hom)`
(the per-kind conclusion at `q = nil`, whose `q.evalBare` is `𝟙 _`). Use: `seg := (PWord.heq_whiskerLeft p θ).symm.trans
((heq_sandwich_nil p.eval θ).trans (<kind>_heq …))`. -/
theorem heq_sandwich_nil {X A Y Y' A' : B} (P : X ⟶ A) {a : A ⟶ Y} {b : Y ⟶ A'} {a' : A ⟶ Y'} {b' : Y' ⟶ A'} (θ : a ≫ b ⟶ a' ≫ b') :
    HEq (P ◁ θ) (P ◁ ((α_ a b (𝟙 A')).inv ≫ (θ ▷ 𝟙 A') ≫ (α_ a' b' (𝟙 A')).hom)) :=
  (HEqCell.whiskerLeft rfl HEq.rfl ((HEqCell.strip_whiskerRight_id θ).symm.trans (HEqCell.strip_assoc (θ ▷ 𝟙 A')).symm)).hθ

end Cattrace.MonoidalBicategory.NecklaceSigma.Paper
