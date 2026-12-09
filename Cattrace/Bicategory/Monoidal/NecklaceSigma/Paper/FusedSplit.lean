import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.KindsSwap

/-!
# The core-instance encoding kit, layer W (module 4s): W6 row (i) — the Σ brick at a composite cell splits (W6-i)

A FUSED letter (the cores' `ZPC2 = braid ≫ (ev ≫ evDual) ≫ braid ≫ (P ⊗ 𝟙) ≫ coevDual`) is one cell `u ≫ v`; its Σ brick is the
composite of the Σ bricks of the factors, whiskered, between tensorators and associators (`blockInterchange_comp_left_hom`,
`blockInterchange_comp_right_hom`, NecklaceSigma/Basic). Here the tensorators and the outer associators are stripped: the brick at `u ≫ v`
IS, under `HEqCell`, `(Σ_{u,G} ▷ (v ⊗ 𝟙)) ≫ α ≫ ((u ⊗ 𝟙) ◁ Σ_{v,G})` (first argument; `u` first) and `((𝟙 ⊗ g₁) ◁ Σ_{f,g₂}) ≫ α⁻¹ ≫
(Σ_{f,g₁} ▷ (𝟙 ⊗ g₂))` (second argument; the UPPER factor `g₂` first), homs and inverses. The braid factors' bricks are casts
(`isCast_blockInterchange_braid_fst/snd`), so they fold into `Route.cast` steps. Node `lem_necklace_sigma_kit_windows`.
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma.Paper

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod
open Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ### Casts in a vertical composite, inverses of heterogeneously equal isos -/

/-- A cast in front of a 2-cell vanishes under `HEqCell`. -/
theorem HEqCell.strip_cast_left {X Y : B} {u u' v : X ⟶ Y} {κ : u' ⟶ u} (hκ : IsCast κ) (θ : u ⟶ v) : HEqCell (κ ≫ θ) θ := by
  obtain ⟨p, rfl⟩ := hκ; subst p; exact HEqCell.of_eq (by simp)

/-- A cast after a 2-cell vanishes under `HEqCell`. -/
theorem HEqCell.strip_cast_right {X Y : B} {u v v' : X ⟶ Y} (θ : u ⟶ v) {κ : v ⟶ v'} (hκ : IsCast κ) : HEqCell (θ ≫ κ) θ := by
  obtain ⟨p, rfl⟩ := hκ; subst p; exact HEqCell.of_eq (by simp)

/-- The inverses of two isos whose homs are `HEqCell` are `HEqCell`. -/
theorem HEqCell.iso_inv {A₁ B₁ A₂ B₂ : B} {u v : A₁ ⟶ B₁} {u' v' : A₂ ⟶ B₂} {σ : u ≅ v} {τ : u' ≅ v'} (h : HEqCell σ.hom τ.hom) :
    HEqCell σ.inv τ.inv := by
  obtain ⟨hA, hB, hu, hv, hθ⟩ := h
  subst hA hB; cases eq_of_heq hu; cases eq_of_heq hv
  have : σ = τ := Iso.ext (eq_of_heq hθ)
  subst this; exact HEqCell.refl _

/-! ### The splits -/

/-- **The Σ brick at a composite FIRST cell splits**: `Σ_{u ≫ v, G} ≍ (Σ_{u,G} ▷ (v ⊗ 𝟙)) ≫ α ≫ ((u ⊗ 𝟙) ◁ Σ_{v,G})`
(`blockInterchange_comp_left_hom` with the tensorators `tensorRightComp` and the outer associators stripped). -/
theorem blockInterchange_comp_fst_split_cell {X X' X'' Y Y' : B} (u : X ⟶ X') (v : X' ⟶ X'') (G : Y ⟶ Y') :
    HEqCell (blockInterchange (u ≫ v) G).hom
      (((blockInterchange u G).hom ▷ (v ⊗ₘ 𝟙 Y')) ≫
        ((α_ (u ⊗ₘ 𝟙 Y) (𝟙 X' ⊗ₘ G) (v ⊗ₘ 𝟙 Y')).hom ≫ ((u ⊗ₘ 𝟙 Y) ◁ (blockInterchange v G).hom))) :=
  (HEqCell.of_eq (blockInterchange_comp_left_hom u v G)).trans
    ((HEqCell.strip_cast_left (IsCast.whiskerLeft _ (isCast_tensorRightComp _ _ _).inv) _).trans
      ((HEqCell.strip_cast_left (IsCastIso.associator _ _ _).inv _).trans
        (HEqCell.comp (HEqCell.refl _) (HEqCell.comp (HEqCell.refl _)
          (HEqCell.strip_cast_right _ ((IsCastIso.associator _ _ _).inv.comp (IsCast.whiskerRight (isCast_tensorRightComp _ _ _) _)))))))

/-- The same for the inverses: `Σ_{u ≫ v, G}.inv ≍ (((u ⊗ 𝟙) ◁ Σ_{v,G}.inv) ≫ α⁻¹) ≫ (Σ_{u,G}.inv ▷ (v ⊗ 𝟙))`. -/
theorem blockInterchange_comp_fst_split_cell_inv {X X' X'' Y Y' : B} (u : X ⟶ X') (v : X' ⟶ X'') (G : Y ⟶ Y') :
    HEqCell (blockInterchange (u ≫ v) G).inv
      ((((u ⊗ₘ 𝟙 Y) ◁ (blockInterchange v G).inv) ≫ (α_ (u ⊗ₘ 𝟙 Y) (𝟙 X' ⊗ₘ G) (v ⊗ₘ 𝟙 Y')).inv) ≫
        ((blockInterchange u G).inv ▷ (v ⊗ₘ 𝟙 Y'))) :=
  HEqCell.iso_inv
    (τ := whiskerRightIso (blockInterchange u G) (v ⊗ₘ 𝟙 Y') ≪≫
      (α_ (u ⊗ₘ 𝟙 Y) (𝟙 X' ⊗ₘ G) (v ⊗ₘ 𝟙 Y') ≪≫ whiskerLeftIso (u ⊗ₘ 𝟙 Y) (blockInterchange v G)))
    (blockInterchange_comp_fst_split_cell u v G)

/-- **The Σ brick at a composite SECOND cell splits**: `Σ_{f, g₁ ≫ g₂} ≍ ((𝟙 ⊗ g₁) ◁ Σ_{f,g₂}) ≫ α⁻¹ ≫ (Σ_{f,g₁} ▷ (𝟙 ⊗ g₂))` — the UPPER
factor `g₂` is passed first (`blockInterchange_comp_right_hom` with the tensorators `tensorLeftComp` and the outer associators stripped). -/
theorem blockInterchange_comp_snd_split_cell {X X' Y Y' Y'' : B} (f : X ⟶ X') (g₁ : Y ⟶ Y') (g₂ : Y' ⟶ Y'') :
    HEqCell (blockInterchange f (g₁ ≫ g₂)).hom
      (((𝟙 X ⊗ₘ g₁) ◁ (blockInterchange f g₂).hom) ≫
        ((α_ (𝟙 X ⊗ₘ g₁) (f ⊗ₘ 𝟙 Y') (𝟙 X' ⊗ₘ g₂)).inv ≫ ((blockInterchange f g₁).hom ▷ (𝟙 X' ⊗ₘ g₂)))) :=
  (HEqCell.of_eq (blockInterchange_comp_right_hom f g₁ g₂)).trans
    ((HEqCell.strip_cast_left (IsCast.whiskerRight (isCast_tensorLeftComp _ _ _).inv _) _).trans
      ((HEqCell.strip_cast_left (IsCastIso.associator _ _ _) _).trans
        (HEqCell.comp (HEqCell.refl _) (HEqCell.comp (HEqCell.refl _)
          (HEqCell.strip_cast_right _ ((IsCastIso.associator _ _ _).comp (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _))))))))

/-- The same for the inverses. -/
theorem blockInterchange_comp_snd_split_cell_inv {X X' Y Y' Y'' : B} (f : X ⟶ X') (g₁ : Y ⟶ Y') (g₂ : Y' ⟶ Y'') :
    HEqCell (blockInterchange f (g₁ ≫ g₂)).inv
      ((((blockInterchange f g₁).inv ▷ (𝟙 X' ⊗ₘ g₂)) ≫ (α_ (𝟙 X ⊗ₘ g₁) (f ⊗ₘ 𝟙 Y') (𝟙 X' ⊗ₘ g₂)).hom) ≫
        ((𝟙 X ⊗ₘ g₁) ◁ (blockInterchange f g₂).inv)) :=
  HEqCell.iso_inv
    (τ := whiskerLeftIso (𝟙 X ⊗ₘ g₁) (blockInterchange f g₂) ≪≫
      ((α_ (𝟙 X ⊗ₘ g₁) (f ⊗ₘ 𝟙 Y') (𝟙 X' ⊗ₘ g₂)).symm ≪≫ whiskerRightIso (blockInterchange f g₁) (𝟙 X' ⊗ₘ g₂)))
    (blockInterchange_comp_snd_split_cell f g₁ g₂)

end Cattrace.MonoidalBicategory.NecklaceSigma.Paper
