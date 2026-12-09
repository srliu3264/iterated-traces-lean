import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.SigmaNest2

/-!
# The core-instance encoding kit, layer W (module 4g): a strand below the pair joins the gap (W4g)

One step of the nest's dissolution: the strand `Z` directly below the lower letter `f` passes it (braid naturality) and joins the upper
letter's side ((D-iii)): `Σ_{𝟙 Z ⊗ f, k} ≍ (braid Z X ⊗ 𝟙 Y) ◁ ((cast ◁ (Σ_{f, 𝟙 Z ⊗ k} ▷ cast)) ▷ (braid X' Z ⊗ 𝟙 Y'))`. Iterated from the
lowest strand of the nest (`wrapIso_blockInterchange_heq`), the wrappers end up above the upper letter in reverse order. Node
`lem_necklace_sigma_kit_windows`.
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma.Paper

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod
open Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The source 1-cell of `Σ_{f ⊗ 𝟙 Z, k}` against the source of `Σ_{f, 𝟙 Z ⊗ k}` under the associator casts
(`interchanger_tensorHom_id_id_tensorHom_src_eq`). -/
theorem blockInterchange_tensorHom_id_src_eq_conj {X X' Y Y' : B} (f : X ⟶ X') (Z : B) (k : Y ⟶ Y') :
    ((f ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (𝟙 (X' ⊗ Z) ⊗ₘ k) =
      eqToHom (tensorObj_assoc X Z Y) ≫ (((f ⊗ₘ 𝟙 (Z ⊗ Y)) ≫ (𝟙 X' ⊗ₘ (𝟙 Z ⊗ₘ k))) ≫ eqToHom (tensorObj_assoc X' Z Y').symm) := by
  have e := interchanger_tensorHom_id_id_tensorHom_src_eq f Z k
  rw [comp_eqToHom_iff, eqToHom_comp_iff] at e
  exact e

/-- The target 1-cell, likewise (`interchanger_tensorHom_id_id_tensorHom_tgt_eq`). -/
theorem blockInterchange_tensorHom_id_tgt_eq_conj {X X' Y Y' : B} (f : X ⟶ X') (Z : B) (k : Y ⟶ Y') :
    (𝟙 (X ⊗ Z) ⊗ₘ k) ≫ ((f ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y') =
      eqToHom (tensorObj_assoc X Z Y) ≫ (((𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ k)) ≫ (f ⊗ₘ 𝟙 (Z ⊗ Y'))) ≫ eqToHom (tensorObj_assoc X' Z Y').symm) := by
  have e := interchanger_tensorHom_id_id_tensorHom_tgt_eq f Z k
  rw [comp_eqToHom_iff, eqToHom_comp_iff] at e
  exact e

/-- **One strand joins the gap**: `Σ_{𝟙 Z ⊗ f, k}` is `Σ_{f, 𝟙 Z ⊗ k}` (under the associator casts) between the braids of `Z` with the
lower letter's strands, whiskered by the rest. -/
theorem blockInterchange_strandBelow_gap_heq (Z : B) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') :
    HEq (blockInterchange (𝟙 Z ⊗ₘ f) k).hom
      ((braid Z X ⊗ₘ 𝟙 Y) ◁ ((eqToHom (tensorObj_assoc X Z Y) ◁
        ((blockInterchange f (𝟙 Z ⊗ₘ k)).hom ▷ eqToHom (tensorObj_assoc X' Z Y').symm)) ▷ (braid X' Z ⊗ₘ 𝟙 Y'))) := by
  have hD : HEq (blockInterchange (f ⊗ₘ 𝟙 Z) k).hom
      (eqToHom (tensorObj_assoc X Z Y) ◁ ((blockInterchange f (𝟙 Z ⊗ₘ k)).hom ▷ eqToHom (tensorObj_assoc X' Z Y').symm)) :=
    (blockInterchange_tensorHom_id_id_tensorHom_heq f Z k).trans (heq_eqToHom_whisker_cells _ _ _).symm
  have hs := heq_of_eq (blockInterchange_tensorHom_id_src_eq_conj f Z k)
  have ht := heq_of_eq (blockInterchange_tensorHom_id_tgt_eq_conj f Z k)
  refine (blockInterchange_strandBelow_heq Z f k).trans ?_
  exact heq_whiskerLeft_congr rfl rfl rfl HEq.rfl (heq_comp_congr rfl rfl rfl ht HEq.rfl) (heq_comp_congr rfl rfl rfl hs HEq.rfl)
    (heq_whiskerRight_congr rfl rfl rfl ht hs hD HEq.rfl)

end Cattrace.MonoidalBicategory.NecklaceSigma.Paper
