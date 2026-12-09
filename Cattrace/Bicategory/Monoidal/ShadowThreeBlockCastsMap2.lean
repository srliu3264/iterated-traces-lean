import Cattrace.Bicategory.Monoidal.Quasistrict

/-!
# Iso-level rows for `⊗` on a pair of 2-isos: distributing `map₂Iso (Iso.prod · ·)` and erasing casts inside the pair

G3 (worker K5B_T35's rows, 2026-10-31), for the openings-agree nodes (`lem_shadow_three_block_openings_agree_lower` and G1's twins).
The inner openings of `omegaTop`/`omegaBot` sit inside `(tensorFun B).map₂Iso (Iso.prod (innerOpen …) (Iso.refl k))` (and the mirror slot
`Iso.prod (Iso.refl a) (…)`). After `PrelaxFunctor.map₂Iso_hom`/`Iso.prod_hom` they are hom-level `map₂ ((… ≫ …) ×ₘ 𝟙 k)` terms, and no
hom-level rule about `map₂ (… ×ₘ …)` is ever retrieved by `simp` (`rw` fires, `simp only` reports the rule unused); the landed `tensorFun`
forms `map₂Iso_prod_trans` (`SlotUnitForms.Modif`), `map₂Iso_prod_trans_left/right` (`SlotRemovalSteps`), `map₂Iso_prod_refl_symm`
(`SlotUnitForms.Unnest`) are not retrieved on these cells either (checked on `innerOpen dS dP N Q`). The rows here are stated with every
category and pair NAMED (`Iso.prod (C := X ⟶ X') (D := Y ⟶ Y')`, `F.map₂Iso (a := (X, Y)) (b := (X', Y')) (f := a ×ₘ k) (g := a' ×ₘ k)`, the
form of the kit's `IsCastIso.tensor_map₂_prod`), generic in the pseudofunctor `F : Pseudofunctor (B × B) C`, and `simp` does retrieve them:
bottom-up they take the pair apart BEFORE the projection to `hom`.

Rows (prefix `xtb_`, no namesake in Mathlib or the library): `xtb_map₂Iso_prod_trans_refl`, `xtb_map₂Iso_prod_refl_trans`,
`xtb_map₂Iso_prod_symm_refl`, `xtb_map₂Iso_prod_refl_symm`, `xtb_map₂Iso_prod_refl_refl`, `xtb_map₂Iso_prod_eqToIso_eqToIso`,
`xtb_map₂Iso_prod_eqToIso_refl`, `xtb_map₂Iso_prod_refl_eqToIso` (distribution over `≪≫` and `.symm`, a pair of identities, a pair with casts);
the Iso-level erasure glue `xtb_whiskerLeftIso_eqToIso`, `xtb_whiskerRightIso_eqToIso`, `xtb_eqToIso_symm`, `xtb_whiskerLeftIso_trans`,
`xtb_whiskerRightIso_trans`, `xtb_whiskerLeftIso_refl`, `xtb_whiskerRightIso_refl`; and `IsCastIso.eq_eqToIso_choose` (a cast cell as
`eqToIso h.choose`, the Iso-level twin of `IsCast.eq_eqToHom`).
-/

universe w v u w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod
namespace Cattrace

section Map2
variable {B : Type u} [Bicategory.{w, v} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- The pair `(e₁ ≪≫ e₂, 𝟙 k)` under a pseudofunctor on `B × B`: the composite distributes (`Iso.prod`'s categories named, G4's finding). -/
theorem xtb_map₂Iso_prod_trans_refl (F : Pseudofunctor (B × B) C) {X X' Y Y' : B} {a₁ a₂ a₃ : X ⟶ X'} (e₁ : a₁ ≅ a₂) (e₂ : a₂ ≅ a₃)
    (k : Y ⟶ Y') :
    F.map₂Iso (a := (X, Y)) (b := (X', Y')) (f := a₁ ×ₘ k) (g := a₃ ×ₘ k) (Iso.prod (C := X ⟶ X') (D := Y ⟶ Y') (e₁ ≪≫ e₂) (Iso.refl k)) =
      F.map₂Iso (a := (X, Y)) (b := (X', Y')) (f := a₁ ×ₘ k) (g := a₂ ×ₘ k) (Iso.prod (C := X ⟶ X') (D := Y ⟶ Y') e₁ (Iso.refl k)) ≪≫
        F.map₂Iso (a := (X, Y)) (b := (X', Y')) (f := a₂ ×ₘ k) (g := a₃ ×ₘ k) (Iso.prod (C := X ⟶ X') (D := Y ⟶ Y') e₂ (Iso.refl k)) := by
  ext; simp only [PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.trans_hom, Iso.refl_hom]; rw [← PrelaxFunctor.map₂_comp]
  congr 1; simp [CategoryTheory.prod_comp]

theorem xtb_map₂Iso_prod_refl_trans (F : Pseudofunctor (B × B) C) {X X' Y Y' : B} (a : X ⟶ X') {k₁ k₂ k₃ : Y ⟶ Y'} (e₁ : k₁ ≅ k₂)
    (e₂ : k₂ ≅ k₃) :
    F.map₂Iso (a := (X, Y)) (b := (X', Y')) (f := a ×ₘ k₁) (g := a ×ₘ k₃) (Iso.prod (C := X ⟶ X') (D := Y ⟶ Y') (Iso.refl a) (e₁ ≪≫ e₂)) =
      F.map₂Iso (a := (X, Y)) (b := (X', Y')) (f := a ×ₘ k₁) (g := a ×ₘ k₂) (Iso.prod (C := X ⟶ X') (D := Y ⟶ Y') (Iso.refl a) e₁) ≪≫
        F.map₂Iso (a := (X, Y)) (b := (X', Y')) (f := a ×ₘ k₂) (g := a ×ₘ k₃) (Iso.prod (C := X ⟶ X') (D := Y ⟶ Y') (Iso.refl a) e₂) := by
  ext; simp only [PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.trans_hom, Iso.refl_hom]; rw [← PrelaxFunctor.map₂_comp]
  congr 1; simp [CategoryTheory.prod_comp]

theorem xtb_map₂Iso_prod_symm_refl (F : Pseudofunctor (B × B) C) {X X' Y Y' : B} {a₁ a₂ : X ⟶ X'} (e : a₁ ≅ a₂) (k : Y ⟶ Y') :
    F.map₂Iso (a := (X, Y)) (b := (X', Y')) (f := a₂ ×ₘ k) (g := a₁ ×ₘ k) (Iso.prod (C := X ⟶ X') (D := Y ⟶ Y') e.symm (Iso.refl k)) =
      (F.map₂Iso (a := (X, Y)) (b := (X', Y')) (f := a₁ ×ₘ k) (g := a₂ ×ₘ k) (Iso.prod (C := X ⟶ X') (D := Y ⟶ Y') e (Iso.refl k))).symm := by
  ext; simp only [PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv]

theorem xtb_map₂Iso_prod_refl_symm (F : Pseudofunctor (B × B) C) {X X' Y Y' : B} (a : X ⟶ X') {k₁ k₂ : Y ⟶ Y'} (e : k₁ ≅ k₂) :
    F.map₂Iso (a := (X, Y)) (b := (X', Y')) (f := a ×ₘ k₂) (g := a ×ₘ k₁) (Iso.prod (C := X ⟶ X') (D := Y ⟶ Y') (Iso.refl a) e.symm) =
      (F.map₂Iso (a := (X, Y)) (b := (X', Y')) (f := a ×ₘ k₁) (g := a ×ₘ k₂) (Iso.prod (C := X ⟶ X') (D := Y ⟶ Y') (Iso.refl a) e)).symm := by
  ext; simp only [PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv]

theorem xtb_map₂Iso_prod_refl_refl (F : Pseudofunctor (B × B) C) {X X' Y Y' : B} (a : X ⟶ X') (k : Y ⟶ Y') :
    F.map₂Iso (a := (X, Y)) (b := (X', Y')) (f := a ×ₘ k) (g := a ×ₘ k) (Iso.prod (C := X ⟶ X') (D := Y ⟶ Y') (Iso.refl a) (Iso.refl k)) =
      Iso.refl _ := by
  ext; simp only [PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]; rw [← CategoryTheory.prod_id, PrelaxFunctor.map₂_id]

/-- A pair of casts is a cast: the Iso-level form of `tensor_map₂_eqToHom_eqToHom`. -/
theorem xtb_map₂Iso_prod_eqToIso_eqToIso (F : Pseudofunctor (B × B) C) {X X' Y Y' : B} {a₁ a₂ : X ⟶ X'} (p : a₁ = a₂) {k₁ k₂ : Y ⟶ Y'}
    (q : k₁ = k₂) :
    F.map₂Iso (a := (X, Y)) (b := (X', Y')) (f := a₁ ×ₘ k₁) (g := a₂ ×ₘ k₂) (Iso.prod (C := X ⟶ X') (D := Y ⟶ Y') (eqToIso p) (eqToIso q)) =
      eqToIso (by rw [p, q]) := by
  subst p; subst q; ext; simp only [PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, eqToIso_refl, Iso.refl_hom]
  rw [← CategoryTheory.prod_id, PrelaxFunctor.map₂_id]

theorem xtb_map₂Iso_prod_eqToIso_refl (F : Pseudofunctor (B × B) C) {X X' Y Y' : B} {a₁ a₂ : X ⟶ X'} (p : a₁ = a₂) (k : Y ⟶ Y') :
    F.map₂Iso (a := (X, Y)) (b := (X', Y')) (f := a₁ ×ₘ k) (g := a₂ ×ₘ k) (Iso.prod (C := X ⟶ X') (D := Y ⟶ Y') (eqToIso p) (Iso.refl k)) =
      eqToIso (by rw [p]) := by
  subst p; ext; simp only [PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, eqToIso_refl, Iso.refl_hom]
  rw [← CategoryTheory.prod_id, PrelaxFunctor.map₂_id]

theorem xtb_map₂Iso_prod_refl_eqToIso (F : Pseudofunctor (B × B) C) {X X' Y Y' : B} (a : X ⟶ X') {k₁ k₂ : Y ⟶ Y'} (q : k₁ = k₂) :
    F.map₂Iso (a := (X, Y)) (b := (X', Y')) (f := a ×ₘ k₁) (g := a ×ₘ k₂) (Iso.prod (C := X ⟶ X') (D := Y ⟶ Y') (Iso.refl a) (eqToIso q)) =
      eqToIso (by rw [q]) := by
  subst q; ext; simp only [PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, eqToIso_refl, Iso.refl_hom]
  rw [← CategoryTheory.prod_id, PrelaxFunctor.map₂_id]

/-- Iso-level erasure glue: whiskerings of a cast, and a cast cell as an `eqToIso`. -/
theorem xtb_whiskerLeftIso_eqToIso {X Y Z : B} (f : X ⟶ Y) {g h : Y ⟶ Z} (p : g = h) : whiskerLeftIso f (eqToIso p) = eqToIso (by rw [p]) := by
  subst p; ext; simp
theorem xtb_whiskerRightIso_eqToIso {X Y Z : B} {f g : X ⟶ Y} (p : f = g) (h : Y ⟶ Z) : whiskerRightIso (eqToIso p) h = eqToIso (by rw [p]) := by
  subst p; ext; simp
theorem xtb_eqToIso_symm {D : Type u₂} [Category.{v₂} D] {X Y : D} (p : X = Y) : (eqToIso p).symm = eqToIso p.symm := by subst p; rfl
theorem xtb_whiskerLeftIso_trans {X Y Z : B} (f : X ⟶ Y) {g h k : Y ⟶ Z} (η : g ≅ h) (θ : h ≅ k) :
    whiskerLeftIso f (η ≪≫ θ) = whiskerLeftIso f η ≪≫ whiskerLeftIso f θ := by ext; simp
theorem xtb_whiskerRightIso_trans {X Y Z : B} {f g h : X ⟶ Y} (η : f ≅ g) (θ : g ≅ h) (k : Y ⟶ Z) :
    whiskerRightIso (η ≪≫ θ) k = whiskerRightIso η k ≪≫ whiskerRightIso θ k := by ext; simp
theorem xtb_whiskerLeftIso_refl {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) : whiskerLeftIso f (Iso.refl g) = Iso.refl (f ≫ g) := by ext; simp
theorem xtb_whiskerRightIso_refl {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) : whiskerRightIso (Iso.refl f) g = Iso.refl (f ≫ g) := by ext; simp
theorem IsCastIso.eq_eqToIso_choose {X Y : B} {f g : X ⟶ Y} {e : f ≅ g} (h : IsCastIso e) : e = CategoryTheory.eqToIso h.choose :=
  CategoryTheory.Iso.ext h.choose_spec
end Map2

end Cattrace
