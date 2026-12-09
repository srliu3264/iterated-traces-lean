import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.NestTop

/-!
# The core-instance encoding kit, layer W (module 4x): the unitor nest layer and the left-cast strips (W4x)

A top source's `runitInv X` sits as a nest layer `α ≪≫ (runitInv X ◁ σ) ≪≫ α⁻¹` between two `tlComp₂₂` layers (G1 RS's rcgStep105):
`runitInv X` is a cast, so the layer is `σ` under `HEqCell` (`topUnitorLayer_cell`), and its boundary 1-cells `runitInv X ≫ a ≍ a`
(`heq_cast_comp_1cell`). Also the left-cast strips `eqToHom ◁ θ ≍ θ` and `(wrapIso Wl h.symm).inv = (wrapIso Wl h).hom`.
Node `lem_necklace_sigma_kit_windows`.
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma.Paper

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod
open Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {m : ℕ}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- `eqToHom h ◁ θ` is `θ` under `HEqCell`. -/
theorem HEqCell.strip_whiskerLeft_cast {X Y Z : B} (h : X = Y) {u v : Y ⟶ Z} (θ : u ⟶ v) : HEqCell (eqToHom h ◁ θ) θ := by
  subst h
  refine ⟨rfl, rfl, heq_of_eq (by rw [eqToHom_refl, Bicategory.Strict.id_comp]),
    heq_of_eq (by rw [eqToHom_refl, Bicategory.Strict.id_comp]), ?_⟩
  simp only [eqToHom_refl, Bicategory.id_whiskerLeft, Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv]
  exact heq_eqToHom_conj_cells _ _ θ

/-- `f ◁ θ` with `f` a cast given by an equation (`runitInv_eqToHom`, …). -/
theorem HEqCell.strip_whiskerLeft_of_eq {X Y Z : B} {f : X ⟶ Y} {p : X = Y} (hf : f = eqToHom p) {u v : Y ⟶ Z} (θ : u ⟶ v) :
    HEqCell (f ◁ θ) θ := by
  subst hf; exact HEqCell.strip_whiskerLeft_cast p θ

/-- A cast before a 1-cell is invisible to `HEq` (`runitInv X ≫ (𝟙 X ⊗ₘ S) ≍ 𝟙 X ⊗ₘ S`, the boundary of a unitor layer). -/
theorem heq_cast_comp_1cell {X Y Z : B} {f : X ⟶ Y} {p : X = Y} (hf : f = eqToHom p) (u : Y ⟶ Z) : HEq (f ≫ u) u := by
  subst hf; exact (heq_eqToHom_comp_hom rfl rfl p (HEq.refl u)).symm

/-- The unitor layer `α ≪≫ (runitInv X ◁ σ) ≪≫ α⁻¹` is `σ` under `HEqCell` (homs). -/
theorem topUnitorLayer_cell (X : B) {Z Z' V : B} {a : X ⊗ unitObj B ⟶ Z} {b : Z ⟶ V} {a' : X ⊗ unitObj B ⟶ Z'} {b' : Z' ⟶ V}
    (σ : a ≫ b ≅ a' ≫ b') :
    HEqCell (α_ (runitInv X) a b ≪≫ whiskerLeftIso (runitInv X) σ ≪≫ (α_ (runitInv X) a' b').symm).hom σ.hom :=
  (HEqCell.strip_cast_left (IsCastIso.associator _ _ _) _).trans
    ((HEqCell.strip_cast_right _ (IsCastIso.associator _ _ _).inv).trans (HEqCell.strip_whiskerLeft_of_eq (runitInv_eqToHom X) _))

/-- The same for the inverses. -/
theorem topUnitorLayer_cell_inv (X : B) {Z Z' V : B} {a : X ⊗ unitObj B ⟶ Z} {b : Z ⟶ V} {a' : X ⊗ unitObj B ⟶ Z'} {b' : Z' ⟶ V}
    (σ : a ≫ b ≅ a' ≫ b') :
    HEqCell (α_ (runitInv X) a b ≪≫ whiskerLeftIso (runitInv X) σ ≪≫ (α_ (runitInv X) a' b').symm).inv σ.inv :=
  HEqCell.iso_inv (σ := α_ (runitInv X) a b ≪≫ whiskerLeftIso (runitInv X) σ ≪≫ (α_ (runitInv X) a' b').symm) (τ := σ)
    (topUnitorLayer_cell X σ)

/-- `wrapIso` of a reversed brick: its `inv` is the nest brick's `hom`. -/
theorem wrapIso_symm_inv (obj : Strand m → B) (Wl : List (Strand m)) {Y Z Z' W : B} {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W}
    (h : a ≫ b ≅ a' ≫ b') : (wrapIso obj Wl h.symm).inv = (wrapIso obj Wl h).hom := by
  have e : wrapIso obj Wl h.symm = (wrapIso obj Wl h).symm := Iso.ext (wrapIso_symm_hom obj Wl h)
  rw [e]; rfl

end Cattrace.MonoidalBicategory.NecklaceSigma.Paper
