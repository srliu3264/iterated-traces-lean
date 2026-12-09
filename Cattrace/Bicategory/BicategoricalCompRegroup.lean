import Mathlib.Tactic.CategoryTheory.BicategoricalComp
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Regrouping a `⊗≫`-chain: `η ⊗≫ θ ⊗≫ ρ = (η ⊗≫ θ ⊗≫ 𝟙) ⊗≫ ρ`

For the evaluation link (`EVAL_LINK_PLAN.md` §5e (f), step (1) of `post_link_structural`): a lemma `L : (η ⊗≫ θ ⊗≫ 𝟙 _ : f ⟶ h) = ζ`
proved for a chain closed by `𝟙` has to be used inside a longer chain `η ⊗≫ θ ⊗≫ ρ`, where `rw [L]` finds no instance; `bicategory`
proves the regrouping on small terms but fails on the whole link. `bicategoricalComp_regroup` is the regrouping for any bicategory:
`rw [bicategoricalComp_regroup η θ ρ, L]`. G2 hand rightB, 2026-11-14.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}

/-- A chain `η ⊗≫ θ ⊗≫ ρ` is the chain `η ⊗≫ θ ⊗≫ 𝟙` followed (by `⊗≫`) by `ρ`: `⊗≫` is associative and `𝟙` is its unit. -/
theorem bicategoricalComp_regroup {f g g' h h' k : a ⟶ b} [BicategoricalCoherence g g'] [BicategoricalCoherence h h']
    (η : f ⟶ g) (θ : g' ⟶ h) (ρ : h' ⟶ k) :
    η ⊗≫ θ ⊗≫ ρ = (η ⊗≫ θ ⊗≫ 𝟙 h) ⊗≫ ρ := by
  simp only [bicategoricalComp, Category.comp_id, Category.assoc]
  rw [show (BicategoricalCoherence.iso : h ≅ h) = Iso.refl h from rfl, Iso.refl_hom, Category.id_comp]

/-- The same with the first cell `𝟙`: `𝟙 ⊗≫ θ ⊗≫ ρ = (𝟙 ⊗≫ θ ⊗≫ 𝟙) ⊗≫ ρ`. -/
theorem bicategoricalComp_regroup_id {g g' h h' k : a ⟶ b} [BicategoricalCoherence g g'] [BicategoricalCoherence h h']
    (θ : g' ⟶ h) (ρ : h' ⟶ k) :
    𝟙 g ⊗≫ θ ⊗≫ ρ = (𝟙 g ⊗≫ θ ⊗≫ 𝟙 h) ⊗≫ ρ :=
  bicategoricalComp_regroup (𝟙 g) θ ρ

end Cattrace.Bicategory
