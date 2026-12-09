import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.NestGap

/-!
# The core-instance encoding kit, layer W (module 4h): the `.inv` twins of the nest and gap rows (W4h)

The cores' rev cells are `.symm` bricks, whose `hom` is the brick's `inv`. `CastConj.inv` (NecklaceSigma/Tensorator) turns every landed
`CastConj W.hom e.hom` into `CastConj W.inv e.inv` for the isos `W`, `e` the whiskered expressions are the homs of; this module states the
`inv` twins of `tlComp₂₂_blockInterchange_heq`, `wrapIso_blockInterchange_heq` and `blockInterchange_strandBelow_gap_heq`. Node
`lem_necklace_sigma_kit_windows`.
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma.Paper

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod
open Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {m : ℕ}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- `HEq` congruence of `tlComp₂₂` in its iso argument, for the inverses. -/
theorem tlComp₂₂_heq_congr_inv (x : B) {Y Z Z' W Y₀ Z₀ Z₀' W₀ : B} (hY : Y = Y₀) (hZ : Z = Z₀) (hZ' : Z' = Z₀') (hW : W = W₀)
    {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W} {a₀ : Y₀ ⟶ Z₀} {b₀ : Z₀ ⟶ W₀} {a₀' : Y₀ ⟶ Z₀'} {b₀' : Z₀' ⟶ W₀}
    (ha : HEq a a₀) (hb : HEq b b₀) (ha' : HEq a' a₀') (hb' : HEq b' b₀') {σ : a ≫ b ≅ a' ≫ b'} {e : a₀ ≫ b₀ ≅ a₀' ≫ b₀'}
    (h : HEq σ.inv e.inv) : HEq (tlComp₂₂ x σ).inv (tlComp₂₂ x e).inv := by
  subst hY hZ hZ' hW
  cases eq_of_heq ha; cases eq_of_heq hb; cases eq_of_heq ha'; cases eq_of_heq hb'
  cases Iso.ext (Iso.inv_eq_inv σ e |>.1 (eq_of_heq h)); rfl

/-- One layer, inverses ((D-ii) by `CastConj.inv`). -/
theorem tlComp₂₂_blockInterchange_inv_heq (Z : B) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') :
    HEq (tlComp₂₂ Z (blockInterchange f k)).inv (blockInterchange (𝟙 Z ⊗ₘ f) k).inv := by
  have h := CastConj.inv (W := blockInterchange (𝟙 Z ⊗ₘ f) k)
    (e := whiskerRightIso (whiskerLeftIso (eqToHom (tensorObj_assoc Z X Y)) (tlComp₂₂ Z (blockInterchange f k)))
      (eqToHom (tensorObj_assoc Z X' Y').symm)) (tlComp₂₂_blockInterchange_castConj Z f k)
  exact (heq_eqToHom_whisker_cells' _ _ _).symm.trans (heq_of_castConj h)

/-- The nest moves into the first argument, inverses. -/
theorem wrapIso_blockInterchange_inv_heq (obj : Strand m → B) : ∀ (Wl : List (Strand m)) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y'),
    HEq (wrapIso obj Wl (blockInterchange f k)).inv (blockInterchange (wrapHom obj Wl f) k).inv
  | [], _, _, _, _, _, _ => HEq.rfl
  | w :: Wl, X, X', Y, Y', f, k => by
    show HEq (tlComp₂₂ (obj w) (wrapIso obj Wl (blockInterchange f k))).inv (blockInterchange (𝟙 (obj w) ⊗ₘ wrapHom obj Wl f) k).inv
    exact (tlComp₂₂_heq_congr_inv (obj w) (wrapObj_tensor obj Wl X Y) (wrapObj_tensor obj Wl X Y') (wrapObj_tensor obj Wl X' Y)
      (wrapObj_tensor obj Wl X' Y') (wrapHom_id_tensor_heq obj Wl X k) (wrapHom_tensor_id_heq obj Wl f Y')
      (wrapHom_tensor_id_heq obj Wl f Y) (wrapHom_id_tensor_heq obj Wl X' k) (wrapIso_blockInterchange_inv_heq obj Wl f k)).trans
      (tlComp₂₂_blockInterchange_inv_heq (obj w) (wrapHom obj Wl f) k)

/-- The strand below passes the lower letter, inverses. -/
theorem blockInterchange_strandBelow_inv_heq (Z : B) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') :
    HEq (blockInterchange (𝟙 Z ⊗ₘ f) k).inv
      ((braid Z X ⊗ₘ 𝟙 Y) ◁ ((blockInterchange (f ⊗ₘ 𝟙 Z) k).inv ▷ (braid X' Z ⊗ₘ 𝟙 Y'))) :=
  heq_of_castConj (CastConj.inv (W := whiskerLeftIso (braid Z X ⊗ₘ 𝟙 Y) (whiskerRightIso (blockInterchange (f ⊗ₘ 𝟙 Z) k) (braid X' Z ⊗ₘ 𝟙 Y')))
    (e := blockInterchange (𝟙 Z ⊗ₘ f) k) (blockInterchange_castConj_strandBelow Z f k))

/-- (D-iii), inverses. -/
theorem blockInterchange_tensorHom_id_id_tensorHom_inv_heq {X X' Y Y' : B} (f : X ⟶ X') (Z : B) (k : Y ⟶ Y') :
    HEq (blockInterchange (f ⊗ₘ 𝟙 Z) k).inv (blockInterchange f (𝟙 Z ⊗ₘ k)).inv := by
  have h := CastConj.inv (W := blockInterchange f (𝟙 Z ⊗ₘ k))
    (e := whiskerRightIso (whiskerLeftIso (eqToHom (tensorObj_assoc X Z Y).symm) (blockInterchange (f ⊗ₘ 𝟙 Z) k))
      (eqToHom (tensorObj_assoc X' Z Y'))) (blockInterchange_castConj_tensorHom_id_id_tensorHom f Z k)
  exact (heq_eqToHom_whisker_cells' _ _ _).symm.trans (heq_of_castConj h)

/-- **One strand joins the gap, inverses.** -/
theorem blockInterchange_strandBelow_gap_inv_heq (Z : B) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') :
    HEq (blockInterchange (𝟙 Z ⊗ₘ f) k).inv
      ((braid Z X ⊗ₘ 𝟙 Y) ◁ ((eqToHom (tensorObj_assoc X Z Y) ◁
        ((blockInterchange f (𝟙 Z ⊗ₘ k)).inv ▷ eqToHom (tensorObj_assoc X' Z Y').symm)) ▷ (braid X' Z ⊗ₘ 𝟙 Y'))) := by
  have hD : HEq (blockInterchange (f ⊗ₘ 𝟙 Z) k).inv
      (eqToHom (tensorObj_assoc X Z Y) ◁ ((blockInterchange f (𝟙 Z ⊗ₘ k)).inv ▷ eqToHom (tensorObj_assoc X' Z Y').symm)) :=
    (blockInterchange_tensorHom_id_id_tensorHom_inv_heq f Z k).trans (heq_eqToHom_whisker_cells _ _ _).symm
  have hs := heq_of_eq (blockInterchange_tensorHom_id_src_eq_conj f Z k)
  have ht := heq_of_eq (blockInterchange_tensorHom_id_tgt_eq_conj f Z k)
  refine (blockInterchange_strandBelow_inv_heq Z f k).trans ?_
  exact heq_whiskerLeft_congr rfl rfl rfl HEq.rfl (heq_comp_congr rfl rfl rfl hs HEq.rfl) (heq_comp_congr rfl rfl rfl ht HEq.rfl)
    (heq_whiskerRight_congr rfl rfl rfl hs ht hD HEq.rfl)

end Cattrace.MonoidalBicategory.NecklaceSigma.Paper
