import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.FusedSplit
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps

/-!
# The core-instance encoding kit, layer W (module 4t): the `tlComp₂₂Top` nest layer and the `.symm` bricks (W4t)

A top letter sits ON a strand `X`: the cores wrap the pair's brick as `tlComp₂₂Top X h = α⁻¹ ≪≫ (tlComp₂₂ X h ▷ runit X) ≪≫ α` (NecklaceSinkMoves),
the kit's nest as `tlComp₂₂ X h` (`wrapIso`). Under `HEqCell` the layers agree (`runit X` is a cast). A reversed step is landed as `kind.symm`
inside the nest: `(wrapIso Wl h.symm).hom = (wrapIso Wl h).inv` (the library's `tlComp₂₂_symm`, SlotRemovalSteps, layer by layer). Node `lem_necklace_sigma_kit_windows`.
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma.Paper

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod
open Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {m : ℕ}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ### A cast whiskered on the right of a 2-cell, a cast after a 1-cell -/

/-- `θ ▷ eqToHom h` is `θ` under `HEqCell`. -/
theorem HEqCell.strip_whiskerRight_cast {X Y Z : B} {u v : X ⟶ Y} (θ : u ⟶ v) (h : Y = Z) : HEqCell (θ ▷ eqToHom h) θ := by
  subst h
  refine ⟨rfl, rfl, heq_of_eq (by rw [eqToHom_refl, Bicategory.Strict.comp_id]),
    heq_of_eq (by rw [eqToHom_refl, Bicategory.Strict.comp_id]), ?_⟩
  simp only [eqToHom_refl, Bicategory.whiskerRight_id, Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv]
  exact heq_eqToHom_conj_cells _ _ θ

/-- `θ ▷ g` with `g` a cast given by an equation (`runit_eqToHom`, …). -/
theorem HEqCell.strip_whiskerRight_of_eq {X Y Z : B} {g : Y ⟶ Z} {q : Y = Z} (hg : g = eqToHom q) {u v : X ⟶ Y} (θ : u ⟶ v) :
    HEqCell (θ ▷ g) θ := by
  subst hg; exact HEqCell.strip_whiskerRight_cast θ q

/-- A cast after a 1-cell is invisible to `HEq` (`(𝟙 X ⊗ₘ b) ≫ runit X ≍ 𝟙 X ⊗ₘ b`, the boundary of a `tlComp₂₂Top` layer). -/
theorem heq_comp_cast_1cell {X Y Z : B} {g : Y ⟶ Z} {q : Y = Z} (hg : g = eqToHom q) (u : X ⟶ Y) : HEq (u ≫ g) u := by
  subst hg; exact (heq_comp_eqToHom_hom rfl rfl q (HEq.refl u)).symm

/-! ### The `tlComp₂₂Top` layer -/

/-- The `tlComp₂₂Top` layer is the `tlComp₂₂` layer under `HEqCell` (homs). -/
theorem tlComp₂₂Top_hom_cell (X : B) {Y Z Z' : B} {a : Y ⟶ Z} {b : Z ⟶ unitObj B} {a' : Y ⟶ Z'} {b' : Z' ⟶ unitObj B}
    (h : a ≫ b ≅ a' ≫ b') : HEqCell (tlComp₂₂Top X h).hom (tlComp₂₂ X h).hom :=
  (HEqCell.strip_assoc _).trans (HEqCell.strip_whiskerRight_of_eq (runit_eqToHom X) _)

/-- The same for the inverses. -/
theorem tlComp₂₂Top_inv_cell (X : B) {Y Z Z' : B} {a : Y ⟶ Z} {b : Z ⟶ unitObj B} {a' : Y ⟶ Z'} {b' : Z' ⟶ unitObj B}
    (h : a ≫ b ≅ a' ≫ b') : HEqCell (tlComp₂₂Top X h).inv (tlComp₂₂ X h).inv :=
  HEqCell.iso_inv (σ := tlComp₂₂Top X h) (τ := tlComp₂₂ X h) (tlComp₂₂Top_hom_cell X h)

/-! ### Reversed bricks: `.symm` inside the nest -/

/-- `wrapIso` of a reversed brick: its `hom` is the nest brick's `inv` (`tlComp₂₂_symm` layer by layer). -/
theorem wrapIso_symm_hom (obj : Strand m → B) : ∀ (Wl : List (Strand m)) {Y Z Z' W : B} {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W}
    (h : a ≫ b ≅ a' ≫ b'), (wrapIso obj Wl h.symm).hom = (wrapIso obj Wl h).inv
  | [], _, _, _, _, _, _, _, _, _ => rfl
  | w :: Wl, _, _, _, _, _, _, _, _, h => by
    show (tlComp₂₂ (obj w) (wrapIso obj Wl h.symm)).hom = (tlComp₂₂ (obj w) (wrapIso obj Wl h)).inv
    have e : wrapIso obj Wl h.symm = (wrapIso obj Wl h).symm := Iso.ext (wrapIso_symm_hom obj Wl h)
    rw [e, tlComp₂₂_symm]; rfl

end Cattrace.MonoidalBicategory.NecklaceSigma.Paper
