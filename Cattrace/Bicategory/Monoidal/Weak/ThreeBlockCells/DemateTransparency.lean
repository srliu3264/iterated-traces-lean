import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3d2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif

/-!
# Transparency of a letter through a frame: demating along an adjoint equivalence

(G1 hand CR, 2026-11-18, for `lem_cyclic_shift_braiding_syllepsis_compat`, Region 6f H3; generic.) In a bicategory let `e : a ⟶ b`,
`e' : b ⟶ a` be an adjoint equivalence with unit `η : 𝟙 a ≅ e ≫ e'` and counit `ε : e' ≫ e ≅ 𝟙 b` satisfying the left triangle identity
`η ▷ e ≫ α ≫ e ◁ ε = λ ≫ ρ⁻¹`. Whiskering with `e` is fully faithful, so a 2-iso between two words that both begin (resp. end) with the
letter `e` is `e` whiskered with a unique 2-iso between the remainders, its *demate*, and the letter `e` is transparent to it. Three forms:

* `whiskerRightIso_varSrcLast_eq`: `θ : F' ≫ e ≅ G` followed by the insertion of `e' ≫ e` after `G` by the counit is `varSrcLast η θ ▷ e`;
* `demateLeft ε Θ` for `Θ : e ≫ A ≅ e ≫ B`, with `whiskerLeftIso_demateLeft : e ◁ demateLeft ε Θ = Θ`;
* `demateRight η Θ` for `Θ : A ≫ e ≅ B ≫ e`, with `whiskerRightIso_demateRight : demateRight η Θ ▷ e = Θ`.

The triangle identities of the associator equivalences and of their whiskerings are `assocUnit_assocCounit_left`,
`whiskerRightEquiv_assocUnit_assocCounit_left`, `whiskerLeftEquiv_assocUnit_assocCounit_left` (ThreeBlockCells/AssocEquivTriangles).
The four solved forms of the triangle identity (`whiskerRightIso_unit_eq_of_triangle`, …) and the two whiskered counit forms
(`whiskerLeftIso_whiskerRightIso_counit_eq_of_triangle`, `…_symm_…`) are stated separately for reuse.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

open MonoidalBicategory

variable {C : Type u} [Bicategory.{w, v} C]

section Demate

variable {a b : C} {e : a ⟶ b} {e' : b ⟶ a}

/-- The left triangle identity solved for `e ◁ ε` (hom form). -/
theorem whiskerLeft_counit_hom_eq_of_triangle (η : 𝟙 a ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 b)
    (tri : η.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom = (λ_ e).hom ≫ (ρ_ e).inv) :
    e ◁ ε.hom = (α_ e e' e).inv ≫ η.inv ▷ e ≫ (λ_ e).hom ≫ (ρ_ e).inv := by
  rw [← tri]
  simp only [Category.assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc]

/-- The left triangle identity solved for `e ◁ ε⁻¹` (hom form). -/
theorem whiskerLeft_counit_inv_eq_of_triangle (η : 𝟙 a ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 b)
    (tri : η.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom = (λ_ e).hom ≫ (ρ_ e).inv) :
    e ◁ ε.inv = (ρ_ e).hom ≫ (λ_ e).inv ≫ η.hom ▷ e ≫ (α_ e e' e).hom := by
  rw [← cancel_epi (e ◁ ε.hom), whiskerLeft_hom_inv, whiskerLeft_counit_hom_eq_of_triangle η ε tri]
  simp

/-- The left triangle identity solved for `η ▷ e` (hom form). -/
theorem whiskerRight_unit_hom_eq_of_triangle (η : 𝟙 a ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 b)
    (tri : η.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom = (λ_ e).hom ≫ (ρ_ e).inv) :
    η.hom ▷ e = (λ_ e).hom ≫ (ρ_ e).inv ≫ e ◁ ε.inv ≫ (α_ e e' e).inv := by
  rw [← reassoc_of% tri]
  simp only [Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id, Category.comp_id]

/-- The left triangle identity solved for `η⁻¹ ▷ e` (hom form). -/
theorem whiskerRight_unit_inv_eq_of_triangle (η : 𝟙 a ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 b)
    (tri : η.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom = (λ_ e).hom ≫ (ρ_ e).inv) :
    η.inv ▷ e = (α_ e e' e).hom ≫ e ◁ ε.hom ≫ (ρ_ e).hom ≫ (λ_ e).inv := by
  rw [← cancel_epi (η.hom ▷ e), hom_inv_whiskerRight, reassoc_of% tri]
  simp

/-- The left triangle identity solved for `η ▷ e`, as isos. -/
theorem whiskerRightIso_unit_eq_of_triangle (η : 𝟙 a ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 b)
    (tri : η.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom = (λ_ e).hom ≫ (ρ_ e).inv) :
    whiskerRightIso η e = λ_ e ≪≫ (ρ_ e).symm ≪≫ whiskerLeftIso e ε.symm ≪≫ (α_ e e' e).symm := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  exact whiskerRight_unit_hom_eq_of_triangle η ε tri

/-- The left triangle identity solved for `η⁻¹ ▷ e`, as isos. -/
theorem whiskerRightIso_unit_symm_eq_of_triangle (η : 𝟙 a ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 b)
    (tri : η.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom = (λ_ e).hom ≫ (ρ_ e).inv) :
    whiskerRightIso η.symm e = α_ e e' e ≪≫ whiskerLeftIso e ε ≪≫ ρ_ e ≪≫ (λ_ e).symm := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  exact whiskerRight_unit_inv_eq_of_triangle η ε tri

/-- `e ◁ (ε ▷ W)` is `η⁻¹ ▷ (e ≫ W)` up to the structural isos. -/
theorem whiskerLeftIso_whiskerRightIso_counit_eq_of_triangle (η : 𝟙 a ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 b)
    (tri : η.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom = (λ_ e).hom ≫ (ρ_ e).inv) {c : C} (W : b ⟶ c) :
    whiskerLeftIso e (whiskerRightIso ε W) =
      (Iso.refl _ ≪⊗≫ whiskerRightIso η.symm (e ≫ W) ≪⊗≫ Iso.refl _ : e ≫ (e' ≫ e) ≫ W ≅ e ≫ 𝟙 b ≫ W) := by
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [whisker_assoc_symm, whiskerLeft_counit_hom_eq_of_triangle η ε tri]
  bicategory

/-- `e ◁ (ε⁻¹ ▷ W)` is `η ▷ (e ≫ W)` up to the structural isos. -/
theorem whiskerLeftIso_whiskerRightIso_counit_symm_eq_of_triangle (η : 𝟙 a ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 b)
    (tri : η.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom = (λ_ e).hom ≫ (ρ_ e).inv) {c : C} (W : b ⟶ c) :
    whiskerLeftIso e (whiskerRightIso ε.symm W) =
      (Iso.refl _ ≪⊗≫ whiskerRightIso η (e ≫ W) ≪⊗≫ Iso.refl _ : e ≫ 𝟙 b ≫ W ≅ e ≫ (e' ≫ e) ≫ W) := by
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [whisker_assoc_symm, whiskerLeft_counit_inv_eq_of_triangle η ε tri]
  bicategory

/-- **Right transparency.** `θ : F' ≫ e ≅ G` followed by the insertion of `e' ≫ e` after `G` by the counit is `varSrcLast η θ`
whiskered by `e`: the letter `e` passes through unchanged. -/
theorem whiskerRightIso_varSrcLast_eq (η : 𝟙 a ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 b)
    (tri : η.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom = (λ_ e).hom ≫ (ρ_ e).inv)
    {c : C} {F' : c ⟶ a} {G : c ⟶ b} (θ : F' ≫ e ≅ G) :
    whiskerRightIso (varSrcLast η θ) e = θ ≪≫ (ρ_ G).symm ≪≫ whiskerLeftIso G ε.symm ≪≫ (α_ G e' e).symm := by
  have h₁ : whiskerRightIso (varSrcLast η θ) e =
      (Iso.refl _ ≪⊗≫ whiskerLeftIso F' (whiskerRightIso η e) ≪⊗≫ whiskerRightIso θ (e' ≫ e) ≪⊗≫ Iso.refl _ :
        F' ≫ e ≅ (G ≫ e') ≫ e) := by
    unfold varSrcLast
    ext
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  have h₂ : (Iso.refl _ ≪⊗≫
        whiskerLeftIso F' (λ_ e ≪≫ (ρ_ e).symm ≪≫ whiskerLeftIso e ε.symm ≪≫ (α_ e e' e).symm) ≪⊗≫
        whiskerRightIso θ (e' ≫ e) ≪⊗≫ Iso.refl _ : F' ≫ e ≅ (G ≫ e') ≫ e) =
      (Iso.refl _ ≪⊗≫ (whiskerLeftIso (F' ≫ e) ε.symm ≪≫ whiskerRightIso θ (e' ≫ e)) ≪⊗≫ Iso.refl _ :
        F' ≫ e ≅ (G ≫ e') ≫ e) := by
    ext
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  rw [h₁, whiskerRightIso_unit_eq_of_triangle η ε tri, h₂, BraidedMonoidalBicategory.whiskerIso_exchange_left_right]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The demate of `Θ : e ≫ A ≅ e ≫ B` along `e`: `A ≅ B` by inserting `e' ≫ e` with the counit, applying `e' ◁ Θ`, removing it. -/
def demateLeft (ε : e' ≫ e ≅ 𝟙 b) {c : C} {A B : b ⟶ c} (Θ : e ≫ A ≅ e ≫ B) : A ≅ B :=
  (λ_ A).symm ≪≫ whiskerRightIso ε.symm A ≪≫ α_ e' e A ≪≫ whiskerLeftIso e' Θ ≪≫ (α_ e' e B).symm ≪≫
    whiskerRightIso ε B ≪≫ λ_ B

/-- **Left transparency.** A 2-iso between words beginning with `e` is `e` whiskered with its demate. -/
theorem whiskerLeftIso_demateLeft (η : 𝟙 a ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 b)
    (tri : η.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom = (λ_ e).hom ≫ (ρ_ e).inv)
    {c : C} {A B : b ⟶ c} (Θ : e ≫ A ≅ e ≫ B) :
    whiskerLeftIso e (demateLeft ε Θ) = Θ := by
  have h₁ : whiskerLeftIso e (demateLeft ε Θ) =
      (Iso.refl _ ≪⊗≫ whiskerLeftIso e (whiskerRightIso ε.symm A) ≪⊗≫ whiskerLeftIso (e ≫ e') Θ ≪⊗≫
        whiskerLeftIso e (whiskerRightIso ε B) ≪⊗≫ Iso.refl _ : e ≫ A ≅ e ≫ B) := by
    unfold demateLeft
    ext
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  have h₂ : (Iso.refl _ ≪⊗≫
        (Iso.refl _ ≪⊗≫ whiskerRightIso η (e ≫ A) ≪⊗≫ Iso.refl _ : e ≫ 𝟙 b ≫ A ≅ e ≫ (e' ≫ e) ≫ A) ≪⊗≫
        whiskerLeftIso (e ≫ e') Θ ≪⊗≫
        (Iso.refl _ ≪⊗≫ whiskerRightIso η.symm (e ≫ B) ≪⊗≫ Iso.refl _ : e ≫ (e' ≫ e) ≫ B ≅ e ≫ 𝟙 b ≫ B) ≪⊗≫
        Iso.refl _ : e ≫ A ≅ e ≫ B) =
      (Iso.refl _ ≪⊗≫ (whiskerRightIso η (e ≫ A) ≪≫ whiskerLeftIso (e ≫ e') Θ) ≪⊗≫ whiskerRightIso η.symm (e ≫ B) ≪⊗≫
        Iso.refl _ : e ≫ A ≅ e ≫ B) := by
    ext
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  have h₃ : (Iso.refl _ ≪⊗≫ (whiskerLeftIso (𝟙 a) Θ ≪≫ whiskerRightIso η (e ≫ B)) ≪⊗≫ whiskerRightIso η.symm (e ≫ B) ≪⊗≫
        Iso.refl _ : e ≫ A ≅ e ≫ B) =
      (Iso.refl _ ≪⊗≫ whiskerLeftIso (𝟙 a) Θ ≪⊗≫ (whiskerRightIso η (e ≫ B) ≪≫ whiskerRightIso η.symm (e ≫ B)) ≪⊗≫
        Iso.refl _ : e ≫ A ≅ e ≫ B) := by
    ext
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  rw [h₁, whiskerLeftIso_whiskerRightIso_counit_symm_eq_of_triangle η ε tri,
    whiskerLeftIso_whiskerRightIso_counit_eq_of_triangle η ε tri, h₂,
    ← BraidedMonoidalBicategory.whiskerIso_exchange_left_right, h₃, whiskerRightIso_self_symm]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The demate of `Θ : A ≫ e ≅ B ≫ e` along `e`: `A ≅ B` by inserting `e ≫ e'` with the unit, applying `Θ ▷ e'`, removing it. -/
def demateRight (η : 𝟙 a ≅ e ≫ e') {c : C} {A B : c ⟶ a} (Θ : A ≫ e ≅ B ≫ e) : A ≅ B :=
  (ρ_ A).symm ≪≫ whiskerLeftIso A η ≪≫ (α_ A e e').symm ≪≫ whiskerRightIso Θ e' ≪≫ α_ B e e' ≪≫
    whiskerLeftIso B η.symm ≪≫ ρ_ B

/-- **Right transparency (demate form).** A 2-iso between words ending with `e` is its demate whiskered by `e`. -/
theorem whiskerRightIso_demateRight (η : 𝟙 a ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 b)
    (tri : η.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom = (λ_ e).hom ≫ (ρ_ e).inv)
    {c : C} {A B : c ⟶ a} (Θ : A ≫ e ≅ B ≫ e) :
    whiskerRightIso (demateRight η Θ) e = Θ := by
  have h₁ : whiskerRightIso (demateRight η Θ) e =
      (Iso.refl _ ≪⊗≫ whiskerLeftIso A (whiskerRightIso η e) ≪⊗≫ whiskerRightIso Θ (e' ≫ e) ≪⊗≫
        whiskerLeftIso B (whiskerRightIso η.symm e) ≪⊗≫ Iso.refl _ : A ≫ e ≅ B ≫ e) := by
    unfold demateRight
    ext
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  have h₂ : (Iso.refl _ ≪⊗≫
        whiskerLeftIso A (λ_ e ≪≫ (ρ_ e).symm ≪≫ whiskerLeftIso e ε.symm ≪≫ (α_ e e' e).symm) ≪⊗≫
        whiskerRightIso Θ (e' ≫ e) ≪⊗≫
        whiskerLeftIso B (α_ e e' e ≪≫ whiskerLeftIso e ε ≪≫ ρ_ e ≪≫ (λ_ e).symm) ≪⊗≫ Iso.refl _ : A ≫ e ≅ B ≫ e) =
      (Iso.refl _ ≪⊗≫ (whiskerLeftIso (A ≫ e) ε.symm ≪≫ whiskerRightIso Θ (e' ≫ e)) ≪⊗≫ whiskerLeftIso (B ≫ e) ε ≪⊗≫
        Iso.refl _ : A ≫ e ≅ B ≫ e) := by
    ext
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  have h₃ : (Iso.refl _ ≪⊗≫ (whiskerRightIso Θ (𝟙 b) ≪≫ whiskerLeftIso (B ≫ e) ε.symm) ≪⊗≫ whiskerLeftIso (B ≫ e) ε ≪⊗≫
        Iso.refl _ : A ≫ e ≅ B ≫ e) =
      (Iso.refl _ ≪⊗≫ whiskerRightIso Θ (𝟙 b) ≪⊗≫ (whiskerLeftIso (B ≫ e) ε.symm ≪≫ whiskerLeftIso (B ≫ e) ε) ≪⊗≫
        Iso.refl _ : A ≫ e ≅ B ≫ e) := by
    ext
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  rw [h₁, whiskerRightIso_unit_eq_of_triangle η ε tri, whiskerRightIso_unit_symm_eq_of_triangle η ε tri, h₂,
    BraidedMonoidalBicategory.whiskerIso_exchange_left_right, h₃, whiskerLeftIso_symm_self]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end Demate

end Cattrace
