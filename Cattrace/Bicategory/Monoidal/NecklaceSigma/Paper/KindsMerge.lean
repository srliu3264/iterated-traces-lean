import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.KindsTopBox
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Tensorator

/-!
# The core-instance encoding kit, layer W (module 4w): the hand side's `unitBlockMerge`, the cast steps, the `tensorRightComp` layer (W4w)

G1 LC's left core (hand side, 07:45Z) has three shapes outside the family: (1) `unitBlockMerge f g : (𝟙 X ⊗ g) ≫ (f ⊗ 𝟙 Y') ≅ f ⊗ₘ g` — the
upper letter passed below and the pair written as the fused tensor: `blockInterchange f g = unitBlockMerge f g ≪≫ (blockUnitMerge f g).symm` by
definition, and `blockUnitMerge` is a cast (the library's `isCast_blockUnitMerge`, Tensorator), so it IS the Σ brick under `HEqCell`; (2) CAST steps
(`braidNat (braid a b) g`: the crossings of a braid word past a block — `isCast_braidNat_braid_fst/snd`), whose route side is a `Route.cast`
(same event order): `heq_isCast_eqToHom`; (3) the nest layer `NestLayer.tensorRightComp W` = `trComp₂₂ (·) W` (strands `W` above everything):
the Σ brick under it is the Σ brick with `W` joined to the upper cell's rest (D-i, `blockInterchange_tensorHom_id_eqToHom_conj`), the mirror of
the `tlComp₂₂` layer (D-ii, SigmaNest). Node `lem_necklace_sigma_kit_windows`.
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma.Paper

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod
open Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ### `unitBlockMerge` is the Σ brick -/

/-- `unitBlockMerge f g` is `Σ_{f,g}` under `HEqCell` (`blockInterchange f g = unitBlockMerge f g ≪≫ (blockUnitMerge f g).symm`). -/
theorem unitBlockMerge_hom_cell {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    HEqCell (unitBlockMerge f g).hom (blockInterchange f g).hom :=
  (HEqCell.strip_cast_right (unitBlockMerge f g).hom (isCast_blockUnitMerge f g).inv).symm

/-- The same for the inverses. -/
theorem unitBlockMerge_inv_cell {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    HEqCell (unitBlockMerge f g).inv (blockInterchange f g).inv :=
  HEqCell.iso_inv (σ := unitBlockMerge f g) (τ := blockInterchange f g) (unitBlockMerge_hom_cell f g)

/-! ### Cast steps: a landed cell that is a cast against the route's `Route.cast` -/

/-- A cast cell is heterogeneously equal to any cast between heterogeneously equal 1-cells (the route's `eqToHom (Spelling.eval_eq _ _)`). -/
theorem heq_isCast_eqToHom {X Y X' Y' : B} {u v : X ⟶ Y} {θ : u ⟶ v} (hθ : IsCast θ) (hX : X = X') (hY : Y = Y')
    {u' v' : X' ⟶ Y'} (hu : HEq u u') (hv : HEq v v') (h : u' = v') : HEq θ (eqToHom h) := by
  obtain ⟨p, rfl⟩ := hθ; exact heq_eqToHom_cells hX hY hu hv p h

/-! ### The `tensorRightComp` layer (D-i): `trComp₂₂ (Σ_{f,k}) W ≍ Σ_{f, k ⊗ 𝟙 W}` -/

/-- `trComp₂₂ σ W` is `trWhisk σ W` between the tensorators `tensorRightComp` (casts). -/
theorem trComp₂₂_castConj_trWhisk {Y Z Z' V : B} {a : Y ⟶ Z} {b : Z ⟶ V} {a' : Y ⟶ Z'} {b' : Z' ⟶ V} (σ : a ≫ b ≅ a' ≫ b') (W : B) :
    CastConj (trWhisk σ W).hom (trComp₂₂ σ W).hom := by
  simp only [trComp₂₂, Iso.trans_hom, Iso.symm_hom]
  exact CastConj.comp_left (isCast_tensorRightComp _ _ _) (CastConj.comp_right (CastConj.refl _) (isCast_tensorRightComp _ _ _).inv)

/-- (D-i) `Σ_{f, k ⊗ 𝟙 Z}` is `Σ_{f,k} ⊗ 𝟙 Z` (the tensor functor's `map₂`) between the associator casts
(`blockInterchange_tensorHom_id_eqToHom_conj`). -/
theorem blockInterchange_castConj_tensorRight {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') (Z : B) :
    CastConj (blockInterchange f (k ⊗ₘ 𝟙 Z)).hom
      ((eqToHom (tensorObj_assoc X Y Z).symm ◁ (tensorFun B).map₂ ((blockInterchange f k).hom ×ₘ 𝟙 (𝟙 Z))) ▷
        eqToHom (tensorObj_assoc X' Y' Z)) :=
  ⟨interchanger_tensorHom_id_tgt_eq f k Z, (interchanger_tensorHom_id_src_eq f k Z).symm,
    blockInterchange_tensorHom_id_eqToHom_conj f k Z⟩

/-- The `tensorRightComp` layer on the Σ brick, as a cast conjugate. -/
theorem trComp₂₂_blockInterchange_castConj {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') (W : B) :
    CastConj (blockInterchange f (k ⊗ₘ 𝟙 W)).hom
      ((eqToHom (tensorObj_assoc X Y W).symm ◁ (trComp₂₂ (blockInterchange f k) W).hom) ▷ eqToHom (tensorObj_assoc X' Y' W)) :=
  (((trComp₂₂_castConj_trWhisk (blockInterchange f k) W).whiskerLeft _).whiskerRight _).trans
    (blockInterchange_castConj_tensorRight f k W)

/-- **The `tensorRightComp` layer dissolves into the upper cell's rest**: `trComp₂₂ (Σ_{f,k}) W ≍ Σ_{f, k ⊗ 𝟙 W}` (homs). -/
theorem trComp₂₂_blockInterchange_cell {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') (W : B) :
    HEqCell (trComp₂₂ (blockInterchange f k) W).hom (blockInterchange f (k ⊗ₘ 𝟙 W)).hom :=
  (HEqCell.strip_whisker' _ _ _).symm.trans (HEqCell.of_castConj (trComp₂₂_blockInterchange_castConj f k W))

/-- The same for the inverses. -/
theorem trComp₂₂_blockInterchange_cell_inv {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') (W : B) :
    HEqCell (trComp₂₂ (blockInterchange f k) W).inv (blockInterchange f (k ⊗ₘ 𝟙 W)).inv :=
  HEqCell.iso_inv (σ := trComp₂₂ (blockInterchange f k) W) (τ := blockInterchange f (k ⊗ₘ 𝟙 W)) (trComp₂₂_blockInterchange_cell f k W)

end Cattrace.MonoidalBicategory.NecklaceSigma.Paper
