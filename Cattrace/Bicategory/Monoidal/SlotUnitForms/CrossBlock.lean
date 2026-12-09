import Cattrace.Bicategory.Monoidal.SlotUnitForms.EnclosedPrefix
import Cattrace.Bicategory.Monoidal.SlotUnitForms.ZsOpenCoreY
import Cattrace.Bicategory.Monoidal.SlotUnitForms.ZsRenest
import Cattrace.Bicategory.Monoidal.SlotUnitForms.FuseLift

/-! # Step 28 (G4's side-B stage `g1eBStg28`), M2: the crossing conversions

FROZEN statement file (G3 worker a3502c, 2026-10-26). The taker replaces only the `sorry`s; helpers go in a section above,
names prefixed `m2_`. Nothing here may be renamed or restated. The crossing block `crossBlock` is the shape in which the
assembly consumes G4's `x5` (the box letter `P ⊗ U`) and `x6 ⊙ x7` (the opened slot letter `E*_8 ⊙ C*_7`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory

noncomputable section

section M2Helpers

section M2Paste

variable {C : Type u} [Bicategory.{w, v} C]

/-- **Pasting two conjugated bricks is the conjugate of the pasted bricks** (the generic shape of
`nestedBricks_eq_crossBlock`). -/
theorem m2_paste_conj {O₀ O₁ O₂ O₃ O₄ O₅ O₆ O₇ O₈ Z N₀ N₁ M₁ M₂ M₃ M₄ M₅ : C}
    {e : O₀ ⟶ O₁} {a₁ : O₁ ⟶ O₂} {a₂ : O₂ ⟶ O₃} {b : O₃ ⟶ O₄} {a₃ : O₄ ⟶ O₅} {a₄ : O₅ ⟶ O₆} {e' : O₆ ⟶ O₇}
    {m : O₅ ⟶ O₇} {s' : O₇ ⟶ O₈} {f' : O₈ ⟶ O₇} {g' : O₇ ⟶ O₇}
    {s : O₀ ⟶ N₀} {eN : N₀ ⟶ N₁} {s₀ : O₁ ⟶ N₁} {f₀ : N₁ ⟶ O₁} {f : N₀ ⟶ O₀}
    {q : N₁ ⟶ M₁} {qE : N₀ ⟶ M₁} {n₃ : M₁ ⟶ M₂} {n₄ : M₂ ⟶ M₃} {n₅ : M₃ ⟶ M₄} {n₆ : M₄ ⟶ M₅}
    {n₆E : M₄ ⟶ O₈} {eN' : M₅ ⟶ O₈} {s₁ : O₆ ⟶ M₅} {f₁ : M₅ ⟶ O₆} {g₁ : O₆ ⟶ O₆}
    (σ : (((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄)) ≫ s₁ ≅ s₀ ≫ (((q ≫ n₃) ≫ n₄) ≫ (n₅ ≫ n₆)))
    (τ : (((q ≫ n₃) ≫ n₄) ≫ (n₅ ≫ n₆)) ≫ f₁ ≅ f₀ ≫ (((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄)))
    (κs : e ≫ s₀ ≅ s ≫ eN) (κf : eN ≫ f₀ ≅ f ≫ e) (κ's : e' ≫ s' ≅ s₁ ≫ eN') (κ'f : eN' ≫ f' ≅ f₁ ≫ e')
    (κ₁ : s ≫ eN ≅ e ≫ s₀) (hκ₁ : κ₁ = κs.symm) (κ₂ : f ≫ e ≅ eN ≫ f₀) (hκ₂ : κ₂ = κf.symm)
    (κ₁' : s₁ ≫ eN' ≅ e' ≫ s') (hκ₁' : κ₁' = κ's.symm) (κ₂' : f₁ ≫ e' ≅ eN' ≫ f') (hκ₂' : κ₂' = κ'f.symm)
    (χ χ' : m ≅ a₄ ≫ e') (hχ : χ = χ') (φ₁ : qE ≅ eN ≫ q) (ν₇ : n₆E ≅ n₆ ≫ eN') (ψ' : g' ≅ s' ≫ f')
    (ψ₁ : s₁ ≫ f₁ ≅ g₁) (X : O₇ ⟶ Z)
    (σN : ((((e ≫ a₁) ≫ a₂) ≫ b) ≫ (a₃ ≫ m)) ≫ s' ≅ s ≫ (((qE ≫ n₃) ≫ n₄) ≫ (n₅ ≫ n₆E)))
    (τN : (((qE ≫ n₃) ≫ n₄) ≫ (n₅ ≫ n₆E)) ≫ f' ≅ f ≫ ((((e ≫ a₁) ≫ a₂) ≫ b) ≫ (a₃ ≫ m)))
    (hσN : σN.hom =
      ((((Iso.refl (e ≫ a₁)).hom ▷ a₂) ▷ b) ▷ (a₃ ≫ m)) ▷ s' ⊗≫
      (e ≫ ((a₁ ≫ a₂) ≫ b) ≫ a₃) ◁ (χ.hom ▷ s') ⊗≫
      (e ≫ (((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄))) ◁ κ₁'.inv ⊗≫
      e ◁ (σ.hom ▷ eN') ⊗≫
      κ₁.inv ▷ ((((q ≫ n₃) ≫ n₄) ≫ (n₅ ≫ n₆)) ≫ eN') ⊗≫
      s ◁ ((((φ₁.inv ▷ n₃) ▷ n₄) ▷ (n₅ ≫ n₆)) ▷ eN') ⊗≫
      s ◁ ((((qE ≫ n₃) ≫ n₄) ≫ n₅) ◁ ν₇.inv) ⊗≫
      𝟙 _)
    (hτN : τN.hom =
      (((φ₁.hom ▷ n₃) ▷ n₄) ▷ (n₅ ≫ n₆E)) ▷ f' ⊗≫
      (eN ≫ ((q ≫ n₃) ≫ n₄) ≫ n₅) ◁ (ν₇.hom ▷ f') ⊗≫
      (eN ≫ (((q ≫ n₃) ≫ n₄) ≫ (n₅ ≫ n₆))) ◁ κ₂'.inv ⊗≫
      eN ◁ (τ.hom ▷ e') ⊗≫
      κ₂.inv ▷ ((((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄)) ≫ e') ⊗≫
      f ◁ (((((Iso.refl (e ≫ a₁)).inv ▷ a₂) ▷ b) ▷ (a₃ ≫ a₄)) ▷ e') ⊗≫
      f ◁ (((((e ≫ a₁) ≫ a₂) ≫ b) ≫ a₃) ◁ χ.inv) ⊗≫
      𝟙 _) :
    whiskerLeftIso s (whiskerRightIso τN.symm X) ≪⊗≫ whiskerRightIso σN.symm (f' ≫ X) =
      Iso.refl _ ≪⊗≫
        whiskerRightIso
          (whiskerLeftIso (s ≫ f) (nestCoh e a₁ a₂ b a₃ χ') ≪≫ (α_ _ _ _).symm ≪≫
            whiskerRightIso (compNat κs κf).symm _ ≪≫ α_ _ _ _ ≪≫
            whiskerLeftIso e
              ((α_ _ _ _).symm ≪≫
                whiskerRightIso (squarePaste σ.symm τ.symm ≪≫ whiskerLeftIso (((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄)) ψ₁) _ ≪≫
                α_ _ _ _ ≪≫
                whiskerLeftIso (((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄))
                  (whiskerLeftIso e' ψ' ≪≫ compNat κ's κ'f ≪≫ whiskerRightIso ψ₁ e').symm ≪≫
                (α_ _ _ _).symm) ≪≫
            (α_ _ _ _).symm ≪≫ whiskerRightIso (nestCoh e a₁ a₂ b a₃ χ').symm g')
          X ≪⊗≫
        whiskerLeftIso ((((e ≫ a₁) ≫ a₂) ≫ b) ≫ (a₃ ≫ m)) (whiskerRightIso ψ' X) ≪⊗≫ Iso.refl _ := by
  subst hκ₁ hκ₂ hκ₁' hκ₂' hχ
  ext
  rw [← Iso.inv_eq_inv]
  simp only [bicategoricalIsoComp, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Category.assoc, Category.id_comp]
  rw [hσN, hτN]
  simp only [nestCoh, compNat, squarePaste, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom,
    Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc,
    whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
  calc
    _ = 𝟙 (((((((e ≫ a₁) ≫ a₂) ≫ b) ≫ (a₃ ≫ m)) ≫ s') ≫ (f' ≫ X))) ⊗≫
        ((((e ≫ a₁) ≫ a₂) ≫ b) ≫ a₃) ◁ χ.hom ▷ s' ▷ (f' ≫ X) ⊗≫
        (e ≫ (((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄))) ◁ κ's.hom ▷ (f' ≫ X) ⊗≫
        e ◁ σ.hom ▷ eN' ▷ (f' ≫ X) ⊗≫
        κs.hom ▷ ((((q ≫ n₃) ≫ n₄) ≫ (n₅ ≫ n₆)) ≫ eN') ▷ (f' ≫ X) ⊗≫
        s ◁ φ₁.inv ▷ n₃ ▷ n₄ ▷ (n₅ ≫ n₆) ▷ eN' ▷ (f' ≫ X) ⊗≫
        s ◁ ((((qE ≫ n₃) ≫ n₄) ≫ n₅) ◁ ν₇.inv ≫ (φ₁.hom ▷ n₃ ▷ n₄ ▷ n₅) ▷ n₆E) ▷ (f' ≫ X) ⊗≫
        s ◁ ((((eN ≫ q) ≫ n₃) ≫ n₄) ≫ n₅) ◁ ν₇.hom ▷ (f' ≫ X) ⊗≫
        s ◁ (eN ≫ (((q ≫ n₃) ≫ n₄) ≫ (n₅ ≫ n₆))) ◁ κ'f.hom ▷ X ⊗≫
        s ◁ eN ◁ τ.hom ▷ e' ▷ X ⊗≫
        s ◁ κf.hom ▷ ((((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄)) ≫ e') ▷ X ⊗≫
        s ◁ f ◁ ((((e ≫ a₁) ≫ a₂) ≫ b) ≫ a₃) ◁ χ.inv ▷ X ⊗≫
        𝟙 (s ≫ ((f ≫ ((((e ≫ a₁) ≫ a₂) ≫ b) ≫ (a₃ ≫ m))) ≫ X)) := by
      bicategory
    _ = 𝟙 (((((((e ≫ a₁) ≫ a₂) ≫ b) ≫ (a₃ ≫ m)) ≫ s') ≫ (f' ≫ X))) ⊗≫
        ((((e ≫ a₁) ≫ a₂) ≫ b) ≫ a₃) ◁ χ.hom ▷ s' ▷ (f' ≫ X) ⊗≫
        (e ≫ (((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄))) ◁ κ's.hom ▷ (f' ≫ X) ⊗≫
        e ◁ σ.hom ▷ eN' ▷ (f' ≫ X) ⊗≫
        κs.hom ▷ ((((q ≫ n₃) ≫ n₄) ≫ (n₅ ≫ n₆)) ≫ eN') ▷ (f' ≫ X) ⊗≫
        s ◁ φ₁.inv ▷ n₃ ▷ n₄ ▷ (n₅ ≫ n₆) ▷ eN' ▷ (f' ≫ X) ⊗≫
        s ◁ ((φ₁.hom ▷ n₃ ▷ n₄ ▷ n₅) ▷ (n₆ ≫ eN') ≫ ((((eN ≫ q) ≫ n₃) ≫ n₄) ≫ n₅) ◁ ν₇.inv) ▷ (f' ≫ X) ⊗≫
        s ◁ ((((eN ≫ q) ≫ n₃) ≫ n₄) ≫ n₅) ◁ ν₇.hom ▷ (f' ≫ X) ⊗≫
        s ◁ (eN ≫ (((q ≫ n₃) ≫ n₄) ≫ (n₅ ≫ n₆))) ◁ κ'f.hom ▷ X ⊗≫
        s ◁ eN ◁ τ.hom ▷ e' ▷ X ⊗≫
        s ◁ κf.hom ▷ ((((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄)) ≫ e') ▷ X ⊗≫
        s ◁ f ◁ ((((e ≫ a₁) ≫ a₂) ≫ b) ≫ a₃) ◁ χ.inv ▷ X ⊗≫
        𝟙 (s ≫ ((f ≫ ((((e ≫ a₁) ≫ a₂) ≫ b) ≫ (a₃ ≫ m))) ≫ X)) := by
      rw [whisker_exchange (φ₁.hom ▷ n₃ ▷ n₄ ▷ n₅) ν₇.inv]
    _ = 𝟙 (((((((e ≫ a₁) ≫ a₂) ≫ b) ≫ (a₃ ≫ m)) ≫ s') ≫ (f' ≫ X))) ⊗≫
        ((((e ≫ a₁) ≫ a₂) ≫ b) ≫ a₃) ◁ χ.hom ▷ s' ▷ (f' ≫ X) ⊗≫
        (e ≫ (((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄))) ◁ κ's.hom ▷ (f' ≫ X) ⊗≫
        e ◁ σ.hom ▷ eN' ▷ (f' ≫ X) ⊗≫
        κs.hom ▷ ((((q ≫ n₃) ≫ n₄) ≫ (n₅ ≫ n₆)) ≫ eN') ▷ (f' ≫ X) ⊗≫
        s ◁ (φ₁.inv ≫ φ₁.hom) ▷ n₃ ▷ n₄ ▷ n₅ ▷ (n₆ ≫ eN') ▷ (f' ≫ X) ⊗≫
        s ◁ ((((eN ≫ q) ≫ n₃) ≫ n₄) ≫ n₅) ◁ (ν₇.inv ≫ ν₇.hom) ▷ (f' ≫ X) ⊗≫
        s ◁ (eN ≫ (((q ≫ n₃) ≫ n₄) ≫ (n₅ ≫ n₆))) ◁ κ'f.hom ▷ X ⊗≫
        s ◁ eN ◁ τ.hom ▷ e' ▷ X ⊗≫
        s ◁ κf.hom ▷ ((((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄)) ≫ e') ▷ X ⊗≫
        s ◁ f ◁ ((((e ≫ a₁) ≫ a₂) ≫ b) ≫ a₃) ◁ χ.inv ▷ X ⊗≫
        𝟙 (s ≫ ((f ≫ ((((e ≫ a₁) ≫ a₂) ≫ b) ≫ (a₃ ≫ m))) ≫ X)) := by
      bicategory
    _ = 𝟙 (((((((e ≫ a₁) ≫ a₂) ≫ b) ≫ (a₃ ≫ m)) ≫ s') ≫ (f' ≫ X))) ⊗≫
        ((((e ≫ a₁) ≫ a₂) ≫ b) ≫ a₃) ◁ χ.hom ▷ s' ▷ (f' ≫ X) ⊗≫
        (e ≫ (((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄))) ◁ κ's.hom ▷ (f' ≫ X) ⊗≫
        e ◁ σ.hom ▷ eN' ▷ (f' ≫ X) ⊗≫
        ((κs.hom ▷ (((q ≫ n₃) ≫ n₄) ≫ (n₅ ≫ n₆))) ▷ (eN' ≫ f') ≫
          ((s ≫ eN) ≫ (((q ≫ n₃) ≫ n₄) ≫ (n₅ ≫ n₆))) ◁ κ'f.hom) ▷ X ⊗≫
        s ◁ eN ◁ τ.hom ▷ e' ▷ X ⊗≫
        s ◁ κf.hom ▷ ((((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄)) ≫ e') ▷ X ⊗≫
        s ◁ f ◁ ((((e ≫ a₁) ≫ a₂) ≫ b) ≫ a₃) ◁ χ.inv ▷ X ⊗≫
        𝟙 (s ≫ ((f ≫ ((((e ≫ a₁) ≫ a₂) ≫ b) ≫ (a₃ ≫ m))) ≫ X)) := by
      rw [Iso.inv_hom_id φ₁, Iso.inv_hom_id ν₇]
      bicategory
    _ = 𝟙 (((((((e ≫ a₁) ≫ a₂) ≫ b) ≫ (a₃ ≫ m)) ≫ s') ≫ (f' ≫ X))) ⊗≫
        ((((e ≫ a₁) ≫ a₂) ≫ b) ≫ a₃) ◁ χ.hom ▷ s' ▷ (f' ≫ X) ⊗≫
        (e ≫ (((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄))) ◁ κ's.hom ▷ (f' ≫ X) ⊗≫
        e ◁ σ.hom ▷ eN' ▷ (f' ≫ X) ⊗≫
        (((e ≫ s₀) ≫ (((q ≫ n₃) ≫ n₄) ≫ (n₅ ≫ n₆))) ◁ κ'f.hom ≫
          (κs.hom ▷ (((q ≫ n₃) ≫ n₄) ≫ (n₅ ≫ n₆))) ▷ (f₁ ≫ e')) ▷ X ⊗≫
        s ◁ eN ◁ τ.hom ▷ e' ▷ X ⊗≫
        s ◁ κf.hom ▷ ((((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄)) ≫ e') ▷ X ⊗≫
        s ◁ f ◁ ((((e ≫ a₁) ≫ a₂) ≫ b) ≫ a₃) ◁ χ.inv ▷ X ⊗≫
        𝟙 (s ≫ ((f ≫ ((((e ≫ a₁) ≫ a₂) ≫ b) ≫ (a₃ ≫ m))) ≫ X)) := by
      rw [← whisker_exchange (κs.hom ▷ (((q ≫ n₃) ≫ n₄) ≫ (n₅ ≫ n₆))) κ'f.hom]
    _ = 𝟙 (((((((e ≫ a₁) ≫ a₂) ≫ b) ≫ (a₃ ≫ m)) ≫ s') ≫ (f' ≫ X))) ⊗≫
        ((((e ≫ a₁) ≫ a₂) ≫ b) ≫ a₃) ◁ χ.hom ▷ s' ▷ (f' ≫ X) ⊗≫
        (e ≫ (((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄))) ◁ κ's.hom ▷ (f' ≫ X) ⊗≫
        e ◁ (σ.hom ▷ (eN' ≫ f') ≫ (s₀ ≫ (((q ≫ n₃) ≫ n₄) ≫ (n₅ ≫ n₆))) ◁ κ'f.hom) ▷ X ⊗≫
        (κs.hom ▷ (((q ≫ n₃) ≫ n₄) ≫ (n₅ ≫ n₆))) ▷ (f₁ ≫ e') ▷ X ⊗≫
        s ◁ eN ◁ τ.hom ▷ e' ▷ X ⊗≫
        s ◁ κf.hom ▷ ((((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄)) ≫ e') ▷ X ⊗≫
        s ◁ f ◁ ((((e ≫ a₁) ≫ a₂) ≫ b) ≫ a₃) ◁ χ.inv ▷ X ⊗≫
        𝟙 (s ≫ ((f ≫ ((((e ≫ a₁) ≫ a₂) ≫ b) ≫ (a₃ ≫ m))) ≫ X)) := by
      bicategory
    _ = 𝟙 (((((((e ≫ a₁) ≫ a₂) ≫ b) ≫ (a₃ ≫ m)) ≫ s') ≫ (f' ≫ X))) ⊗≫
        ((((e ≫ a₁) ≫ a₂) ≫ b) ≫ a₃) ◁ χ.hom ▷ s' ▷ (f' ≫ X) ⊗≫
        (e ≫ (((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄))) ◁ κ's.hom ▷ (f' ≫ X) ⊗≫
        e ◁ (((((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄)) ≫ s₁) ◁ κ'f.hom ≫ σ.hom ▷ (f₁ ≫ e')) ▷ X ⊗≫
        (κs.hom ▷ (((q ≫ n₃) ≫ n₄) ≫ (n₅ ≫ n₆))) ▷ (f₁ ≫ e') ▷ X ⊗≫
        s ◁ eN ◁ τ.hom ▷ e' ▷ X ⊗≫
        s ◁ κf.hom ▷ ((((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄)) ≫ e') ▷ X ⊗≫
        s ◁ f ◁ ((((e ≫ a₁) ≫ a₂) ≫ b) ≫ a₃) ◁ χ.inv ▷ X ⊗≫
        𝟙 (s ≫ ((f ≫ ((((e ≫ a₁) ≫ a₂) ≫ b) ≫ (a₃ ≫ m))) ≫ X)) := by
      rw [← whisker_exchange σ.hom κ'f.hom]
    _ = 𝟙 (((((((e ≫ a₁) ≫ a₂) ≫ b) ≫ (a₃ ≫ m)) ≫ s') ≫ (f' ≫ X))) ⊗≫
        ((((e ≫ a₁) ≫ a₂) ≫ b) ≫ a₃) ◁ χ.hom ▷ s' ▷ (f' ≫ X) ⊗≫
        (e ≫ (((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄))) ◁ κ's.hom ▷ (f' ≫ X) ⊗≫
        e ◁ ((((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄)) ≫ s₁) ◁ κ'f.hom ▷ X ⊗≫
        e ◁ σ.hom ▷ (f₁ ≫ e') ▷ X ⊗≫
        (κs.hom ▷ ((((q ≫ n₃) ≫ n₄) ≫ (n₅ ≫ n₆)) ≫ f₁) ≫ (s ≫ eN) ◁ τ.hom) ▷ e' ▷ X ⊗≫
        s ◁ κf.hom ▷ ((((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄)) ≫ e') ▷ X ⊗≫
        s ◁ f ◁ ((((e ≫ a₁) ≫ a₂) ≫ b) ≫ a₃) ◁ χ.inv ▷ X ⊗≫
        𝟙 (s ≫ ((f ≫ ((((e ≫ a₁) ≫ a₂) ≫ b) ≫ (a₃ ≫ m))) ≫ X)) := by
      bicategory
    _ = 𝟙 (((((((e ≫ a₁) ≫ a₂) ≫ b) ≫ (a₃ ≫ m)) ≫ s') ≫ (f' ≫ X))) ⊗≫
        ((((e ≫ a₁) ≫ a₂) ≫ b) ≫ a₃) ◁ χ.hom ▷ s' ▷ (f' ≫ X) ⊗≫
        (e ≫ (((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄))) ◁ κ's.hom ▷ (f' ≫ X) ⊗≫
        e ◁ ((((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄)) ≫ s₁) ◁ κ'f.hom ▷ X ⊗≫
        e ◁ σ.hom ▷ (f₁ ≫ e') ▷ X ⊗≫
        ((e ≫ s₀) ◁ τ.hom ≫ κs.hom ▷ (f₀ ≫ (((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄)))) ▷ e' ▷ X ⊗≫
        s ◁ κf.hom ▷ ((((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄)) ≫ e') ▷ X ⊗≫
        s ◁ f ◁ ((((e ≫ a₁) ≫ a₂) ≫ b) ≫ a₃) ◁ χ.inv ▷ X ⊗≫
        𝟙 (s ≫ ((f ≫ ((((e ≫ a₁) ≫ a₂) ≫ b) ≫ (a₃ ≫ m))) ≫ X)) := by
      rw [← whisker_exchange κs.hom τ.hom]
    _ = 𝟙 (((((((e ≫ a₁) ≫ a₂) ≫ b) ≫ (a₃ ≫ m)) ≫ s') ≫ (f' ≫ X))) ⊗≫
        ((((e ≫ a₁) ≫ a₂) ≫ b) ≫ a₃) ◁ χ.hom ▷ (s' ≫ f') ▷ X ⊗≫
        (e ≫ ((((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄)) ≫ e')) ◁ (ψ'.inv ≫ ψ'.hom) ▷ X ⊗≫
        e ◁ (((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄)) ◁ κ's.hom ▷ f' ▷ X ⊗≫
        e ◁ (((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄)) ◁ s₁ ◁ κ'f.hom ▷ X ⊗≫
        e ◁ (((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄)) ◁ 𝟙 (s₁ ≫ f₁) ▷ e' ▷ X ⊗≫
        e ◁ σ.hom ▷ f₁ ▷ e' ▷ X ⊗≫
        e ◁ s₀ ◁ τ.hom ▷ e' ▷ X ⊗≫
        κs.hom ▷ f₀ ▷ ((((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄)) ≫ e') ▷ X ⊗≫
        s ◁ κf.hom ▷ ((((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄)) ≫ e') ▷ X ⊗≫
        (s ≫ f) ◁ ((((e ≫ a₁) ≫ a₂) ≫ b) ≫ a₃) ◁ χ.inv ▷ X ⊗≫
        𝟙 (s ≫ ((f ≫ ((((e ≫ a₁) ≫ a₂) ≫ b) ≫ (a₃ ≫ m))) ≫ X)) := by
      rw [Iso.inv_hom_id ψ']
      bicategory
    _ = 𝟙 (((((((e ≫ a₁) ≫ a₂) ≫ b) ≫ (a₃ ≫ m)) ≫ s') ≫ (f' ≫ X))) ⊗≫
        ((((((e ≫ a₁) ≫ a₂) ≫ b) ≫ a₃) ◁ χ.hom) ▷ (s' ≫ f') ≫
          (((((e ≫ a₁) ≫ a₂) ≫ b) ≫ a₃) ≫ (a₄ ≫ e')) ◁ ψ'.inv) ▷ X ⊗≫
        e ◁ (((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄)) ◁ e' ◁ ψ'.hom ▷ X ⊗≫
        e ◁ (((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄)) ◁ κ's.hom ▷ f' ▷ X ⊗≫
        e ◁ (((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄)) ◁ s₁ ◁ κ'f.hom ▷ X ⊗≫
        e ◁ (((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄)) ◁ 𝟙 (s₁ ≫ f₁) ▷ e' ▷ X ⊗≫
        e ◁ σ.hom ▷ f₁ ▷ e' ▷ X ⊗≫
        e ◁ s₀ ◁ τ.hom ▷ e' ▷ X ⊗≫
        κs.hom ▷ f₀ ▷ ((((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄)) ≫ e') ▷ X ⊗≫
        s ◁ κf.hom ▷ ((((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄)) ≫ e') ▷ X ⊗≫
        (s ≫ f) ◁ ((((e ≫ a₁) ≫ a₂) ≫ b) ≫ a₃) ◁ χ.inv ▷ X ⊗≫
        𝟙 (s ≫ ((f ≫ ((((e ≫ a₁) ≫ a₂) ≫ b) ≫ (a₃ ≫ m))) ≫ X)) := by
      bicategory
    _ = 𝟙 (((((((e ≫ a₁) ≫ a₂) ≫ b) ≫ (a₃ ≫ m)) ≫ s') ≫ (f' ≫ X))) ⊗≫
        ((((((e ≫ a₁) ≫ a₂) ≫ b) ≫ a₃) ≫ m) ◁ ψ'.inv ≫
          (((((e ≫ a₁) ≫ a₂) ≫ b) ≫ a₃) ◁ χ.hom) ▷ g') ▷ X ⊗≫
        e ◁ (((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄)) ◁ e' ◁ ψ'.hom ▷ X ⊗≫
        e ◁ (((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄)) ◁ κ's.hom ▷ f' ▷ X ⊗≫
        e ◁ (((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄)) ◁ s₁ ◁ κ'f.hom ▷ X ⊗≫
        e ◁ (((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄)) ◁ (ψ₁.hom ≫ ψ₁.inv) ▷ e' ▷ X ⊗≫
        e ◁ σ.hom ▷ f₁ ▷ e' ▷ X ⊗≫
        e ◁ s₀ ◁ τ.hom ▷ e' ▷ X ⊗≫
        κs.hom ▷ f₀ ▷ ((((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄)) ≫ e') ▷ X ⊗≫
        s ◁ κf.hom ▷ ((((a₁ ≫ a₂) ≫ b) ≫ (a₃ ≫ a₄)) ≫ e') ▷ X ⊗≫
        (s ≫ f) ◁ ((((e ≫ a₁) ≫ a₂) ≫ b) ≫ a₃) ◁ χ.inv ▷ X ⊗≫
        𝟙 (s ≫ ((f ≫ ((((e ≫ a₁) ≫ a₂) ≫ b) ≫ (a₃ ≫ m))) ≫ X)) := by
      rw [← whisker_exchange (((((e ≫ a₁) ≫ a₂) ≫ b) ≫ a₃) ◁ χ.hom) ψ'.inv, ← Iso.hom_inv_id ψ₁]
    _ = _ := by
      bicategory

end M2Paste

section M2Inst

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- The nested source brick's letter-1 split is the sink brick's letter-1 split at the same nesting (by definition). -/
theorem m2_srcNest1Split_eq {x z : B} (Y W T : B) {Zrn : B} (E_r : Zrn ⟶ Y ⊗ (W ⊗ T)) :
    srcNest1Split (z₁ := z) (z₂ := x) x Y W T E_r =
      sinkNest1Split x z (x ⊗ Y) W T (𝟙 x ⊗ₘ E_r) (assocInv x Y (W ⊗ T)) := rfl

/-- The nested source brick's letter-7 split is the sink brick's letter-7 split at the same nesting (by definition). -/
theorem m2_srcNest7Split_eq {x z : B} (Y T : B) {Zrn' : B} (E'_r : Y ⊗ T ⟶ Zrn') :
    srcNest7Split z x x Y T E'_r = sinkNest7Split x z (x ⊗ Y) T (assoc x Y T) (𝟙 x ⊗ₘ E'_r) := rfl

/-- The generic form of `nestedBricks_eq_crossBlock`. -/
theorem m2_nestedBricks_generic {x z : B} (F : x ⊗ z ⟶ unitObj B) (S : unitObj B ⟶ z ⊗ x)
    (Y W T : B) {Zrn Zrn' : B} (E_r : Zrn ⟶ Y ⊗ (W ⊗ T)) (E'_r : Y ⊗ T ⟶ Zrn') {Q : B} (X : W ⊗ (x ⊗ Zrn') ⟶ Q)
    (υ : assocInv x Y (W ⊗ T) ≫ (((𝟙 x ⊗ₘ srcAt S Y) ≫ sinkAtF F (x ⊗ Y)) ⊗ₘ 𝟙 (W ⊗ T)) ≫ assoc x Y (W ⊗ T) ≅
      (𝟙 x ⊗ₘ srcAt S (Y ⊗ (W ⊗ T))) ≫ sinkAtF F (x ⊗ (Y ⊗ (W ⊗ T))))
    (υ' : assocInv x Y T ≫ (((𝟙 x ⊗ₘ srcAt S Y) ≫ sinkAtF F (x ⊗ Y)) ⊗ₘ 𝟙 T) ≫ assoc x Y T ≅
      (𝟙 x ⊗ₘ srcAt S (Y ⊗ T)) ≫ sinkAtF F (x ⊗ (Y ⊗ T)))
    (hB : squarePaste (srcAcrossZF S x Y W T).symm
        (sinkAcrossZF F (x ⊗ Y) W T (assocInv x Y (W ⊗ T)) (assoc x Y T)).symm =
      whiskerRightIso υ.symm (crossOverT x Y W T) ≪≫
        slotOverT ((𝟙 x ⊗ₘ srcAt S Y) ≫ sinkAtF F (x ⊗ Y)) W T ≪≫
        whiskerLeftIso (crossOverT x Y W T) (tlComp₁₂ W υ')) :
    whiskerLeftIso (𝟙 x ⊗ₘ srcAt S Zrn)
        (whiskerRightIso (sinkAcrossZF F (x ⊗ Y) W T ((𝟙 x ⊗ₘ E_r) ≫ assocInv x Y (W ⊗ T)) (assoc x Y T ≫ (𝟙 x ⊗ₘ E'_r))).symm
          X) ≪⊗≫
      whiskerRightIso (srcAcrossZNestF S x Y W T E_r E'_r).symm ((𝟙 W ⊗ₘ sinkAtF F (x ⊗ Zrn')) ≫ X) =
    Iso.refl _ ≪⊗≫
      whiskerRightIso
        (whiskerLeftIso ((𝟙 x ⊗ₘ srcAt S Zrn) ≫ sinkAtF F (x ⊗ Zrn)) (crossNestEq W T E_r E'_r) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (compNat (tlComp₂₂ x (srcBottomPast S E_r)) (sinkBottomPast F (𝟙 x ⊗ₘ E_r))).symm _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso (𝟙 x ⊗ₘ E_r)
            ((α_ _ _ _).symm ≪≫
              whiskerRightIso (whiskerRightIso υ.symm (crossOverT x Y W T) ≪≫
                slotOverT ((𝟙 x ⊗ₘ srcAt S Y) ≫ sinkAtF F (x ⊗ Y)) W T ≪≫
                whiskerLeftIso (crossOverT x Y W T) (tlWhisk W υ')) _ ≪≫ α_ _ _ _ ≪≫
              whiskerLeftIso (crossOverT x Y W T)
                (tlComp₂₂ W (compNat (tlComp₂₂ x (srcBottomPast S E'_r)) (sinkBottomPast F (𝟙 x ⊗ₘ E'_r))).symm) ≪≫
              (α_ _ _ _).symm) ≪≫
          (α_ _ _ _).symm ≪≫
          whiskerRightIso (crossNestEq W T E_r E'_r).symm (𝟙 W ⊗ₘ ((𝟙 x ⊗ₘ srcAt S Zrn') ≫ sinkAtF F (x ⊗ Zrn'))))
        X ≪⊗≫
      whiskerLeftIso
        (((((𝟙 x ⊗ₘ E_r) ≫ assocInv x Y (W ⊗ T)) ≫ assocInv (x ⊗ Y) W T) ≫ (braid (x ⊗ Y) W ⊗ₘ 𝟙 T)) ≫
          (assoc W (x ⊗ Y) T ≫ (𝟙 W ⊗ₘ (assoc x Y T ≫ (𝟙 x ⊗ₘ E'_r)))))
        (whiskerRightIso (tensorLeftComp W (𝟙 x ⊗ₘ srcAt S Zrn') (sinkAtF F (x ⊗ Zrn'))).symm X) ≪⊗≫
      Iso.refl _ := by
  have hB' : whiskerRightIso υ.symm (crossOverT x Y W T) ≪≫
      slotOverT ((𝟙 x ⊗ₘ srcAt S Y) ≫ sinkAtF F (x ⊗ Y)) W T ≪≫
      whiskerLeftIso (crossOverT x Y W T) (tlWhisk W υ') =
      squarePaste (srcAcrossZF S x Y W T).symm
          (sinkAcrossZF F (x ⊗ Y) W T (assocInv x Y (W ⊗ T)) (assoc x Y T)).symm ≪≫
        whiskerLeftIso (crossOverT x Y W T)
          (tensorLeftComp W (𝟙 x ⊗ₘ srcAt S (Y ⊗ T)) (sinkAtF F (x ⊗ (Y ⊗ T)))) := by
    have h := congrArg Iso.hom hB
    simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, tlComp₁₂, Iso.symm_hom, whiskerLeft_comp] at h
    ext
    simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    rw [h]
    simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
  rw [hB', tlComp₂₂_symm, tlComp₂₂_compNat, crossNestEq_eq_nestCoh]
  have h := m2_paste_conj (srcAcrossZF S x Y W T)
    (sinkAcrossZF F (x ⊗ Y) W T (assocInv x Y (W ⊗ T)) (assoc x Y T))
    (tlComp₂₂ x (srcBottomPast S E_r)) (sinkBottomPast F (𝟙 x ⊗ₘ E_r))
    (tlComp₂₂ W (tlComp₂₂ x (srcBottomPast S E'_r))) (tlComp₂₂ W (sinkBottomPast F (𝟙 x ⊗ₘ E'_r)))
    (tlComp₂₂ x (srcBottomPast S E_r).symm) (by rw [tlComp₂₂_symm])
    (sinkBottomPast F (𝟙 x ⊗ₘ E_r)).symm rfl
    (tlComp₂₂ W (tlComp₂₂ x (srcBottomPast S E'_r).symm)) (by rw [tlComp₂₂_symm, tlComp₂₂_symm])
    (tlComp₂₂ W (sinkBottomPast F (𝟙 x ⊗ₘ E'_r)).symm) (by rw [tlComp₂₂_symm])
    (tlWhisk W (Iso.refl (assoc x Y T ≫ (𝟙 x ⊗ₘ E'_r))) ≪≫ (tensorLeftComp W (assoc x Y T) (𝟙 x ⊗ₘ E'_r)).symm)
    (tensorLeftComp W (assoc x Y T) (𝟙 x ⊗ₘ E'_r)).symm (by rw [tlWhisk_refl, Iso.refl_trans])
    (srcNest1Split x Y W T E_r)
    (tlWhisk W (srcNest7Split z x x Y T E'_r) ≪≫
      (tensorLeftComp W (assoc x (z ⊗ (x ⊗ Y)) T ≫ (𝟙 x ⊗ₘ srcNest z x Y T)) (𝟙 x ⊗ₘ (𝟙 z ⊗ₘ (𝟙 x ⊗ₘ E'_r)))).symm)
    (tensorLeftComp W (𝟙 x ⊗ₘ srcAt S Zrn') (sinkAtF F (x ⊗ Zrn'))).symm
    (tensorLeftComp W (𝟙 x ⊗ₘ srcAt S (Y ⊗ T)) (sinkAtF F (x ⊗ (Y ⊗ T)))) X
    (srcAcrossZNestF S x Y W T E_r E'_r)
    (sinkAcrossZF F (x ⊗ Y) W T ((𝟙 x ⊗ₘ E_r) ≫ assocInv x Y (W ⊗ T)) (assoc x Y T ≫ (𝟙 x ⊗ₘ E'_r)))
    (by rw [srcAcrossZNestF_eq_conj, srcAcrossCore_conj, ← srcAcrossZF])
    (by
      rw [sinkAcrossZF_comp, srcAcrossCore_conj, ← sinkAcrossZF_eq_core, ← m2_srcNest1Split_eq, ← m2_srcNest7Split_eq]
      simp only [bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
        BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
        Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom,
        whiskerRightIso_hom, Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_comp, comp_whiskerRight,
        whiskerLeft_id, id_whiskerRight]
      bicategory)
  ext
  have h' := congrArg Iso.hom h
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Category.assoc, Category.id_comp,
    Category.comp_id] at h' ⊢
  refine Eq.trans ?_ (Eq.trans h' ?_)
  · bicategory
  · bicategory

end M2Inst

end M2Helpers

section CrossBlock

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- **The crossing block of a letter at the pair `(x, Y)`** in G4's shape (`boxOverTNest` with `boxOverT` opened): the
nested letter `Ln` passes the nesting `U_x ⊗ E_r` (`κ`, the inverse carry), the `Y`-unnest `υ` backwards, `slotOverT` of the
letter `LY` of the pair, the `Y`-unnest `υ'` under `U_z`, the pass of `U_x ⊗ E'_r` (`κ'`), with the regrouping `crossNestEq`
of the 4-strand crossing at both ends. For the box letter `P ⊗ U` with `κ = (blockInterchange P E_r).symm`,
`υ = slotBoxLower P (z ⊗ T)`, `υ' = slotBoxLower P T`, `κ' = (blockInterchange P E'_r).symm` it is `boxOverTNest P z T E_r E'_r`
(`boxOverTNest_eq_crossBlock`). -/
def crossBlock {x Y z T Zrn Zrn' : B} (E_r : Zrn ⟶ Y ⊗ (z ⊗ T)) (E'_r : Y ⊗ T ⟶ Zrn')
    {Ln : x ⊗ Zrn ⟶ x ⊗ Zrn} {LYR : x ⊗ (Y ⊗ (z ⊗ T)) ⟶ x ⊗ (Y ⊗ (z ⊗ T))} {LY : x ⊗ Y ⟶ x ⊗ Y}
    {LYT : x ⊗ (Y ⊗ T) ⟶ x ⊗ (Y ⊗ T)} {Ln' : x ⊗ Zrn' ⟶ x ⊗ Zrn'}
    (κ : Ln ≫ (𝟙 x ⊗ₘ E_r) ≅ (𝟙 x ⊗ₘ E_r) ≫ LYR)
    (υ : assocInv x Y (z ⊗ T) ≫ (LY ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc x Y (z ⊗ T) ≅ LYR)
    (υ' : assocInv x Y T ≫ (LY ⊗ₘ 𝟙 T) ≫ assoc x Y T ≅ LYT)
    (κ' : LYT ≫ (𝟙 x ⊗ₘ E'_r) ≅ (𝟙 x ⊗ₘ E'_r) ≫ Ln') :
    Ln ≫ (((((𝟙 x ⊗ₘ E_r) ≫ assocInv x Y (z ⊗ T)) ≫ assocInv (x ⊗ Y) z T) ≫ (braid (x ⊗ Y) z ⊗ₘ 𝟙 T)) ≫
        (assoc z (x ⊗ Y) T ≫ (𝟙 z ⊗ₘ (assoc x Y T ≫ (𝟙 x ⊗ₘ E'_r))))) ≅
      (((((𝟙 x ⊗ₘ E_r) ≫ assocInv x Y (z ⊗ T)) ≫ assocInv (x ⊗ Y) z T) ≫ (braid (x ⊗ Y) z ⊗ₘ 𝟙 T)) ≫
        (assoc z (x ⊗ Y) T ≫ (𝟙 z ⊗ₘ (assoc x Y T ≫ (𝟙 x ⊗ₘ E'_r))))) ≫ (𝟙 z ⊗ₘ Ln') :=
  whiskerLeftIso Ln (crossNestEq z T E_r E'_r) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso κ _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (𝟙 x ⊗ₘ E_r)
      ((α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerRightIso υ.symm (crossOverT x Y z T) ≪≫ slotOverT LY z T ≪≫
          whiskerLeftIso (crossOverT x Y z T) (tlWhisk z υ')) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (crossOverT x Y z T) (tlComp₂₂ z κ') ≪≫ (α_ _ _ _).symm) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (crossNestEq z T E_r E'_r).symm (𝟙 z ⊗ₘ Ln')

/-- G4's `x5` core (`boxOverTNest`) is the crossing block of the box letter. -/
theorem boxOverTNest_eq_crossBlock {y₁ y₂ : B} (P : y₁ ⟶ y₁) (z T : B) {Zrn Zrn' : B} (E_r : Zrn ⟶ y₂ ⊗ (z ⊗ T))
    (E'_r : y₂ ⊗ T ⟶ Zrn') :
    boxOverTNest P z T E_r E'_r =
      crossBlock E_r E'_r (blockInterchange P E_r).symm (slotBoxLower P (z ⊗ T)) (slotBoxLower P T)
        (blockInterchange P E'_r).symm := by
  simp only [boxOverTNest, crossBlock, boxOverT]

end CrossBlock

namespace TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

/-- **The nested bricks of the opened slot are the core crossing of the letter `E*_8 ⊙ C*_7`** (G4's `x6 ⊙ x7` without
the nest passes): the pair bricks at `(A, Y)` equal the `Y`-unnest backwards, `slotOverT` of the opened letter, the
`Y`-unnest under `U_z`. Proof: `zsOpen_coreY d Y z T` with the opening `slotIso (upperTriangleOpen d Y)` at both rests
moved through `slotOverT_natural (upperTriangleOpen d Y) z T`; `tlComp₁₂ z (a ≪≫ b) = tlWhisk z a ≪≫ tlComp₁₂ z b`
(`tlComp₁₂`, `tlWhisk_trans`). -/
theorem bricks_eq_slotOverT (d : TwoDualizableData A) (Y z T : B) :
    squarePaste (srcAcrossZF d.evDual A Y z T).symm
        (sinkAcrossZF d.coevDual (A ⊗ Y) z T (assocInv A Y (z ⊗ T)) (assoc A Y T)).symm =
      whiskerRightIso (d.slotEventsUnnestY Y (z ⊗ T)).symm (crossOverT A Y z T) ≪≫
        slotOverT ((𝟙 A ⊗ₘ srcAt d.evDual Y) ≫ sinkAtF d.coevDual (A ⊗ Y)) z T ≪≫
        whiskerLeftIso (crossOverT A Y z T) (tlComp₁₂ z (d.slotEventsUnnestY Y T)) := by
  have h := congrArg Iso.hom (d.zsOpen_coreY Y z T)
  have hn := congrArg Iso.hom (slotOverT_natural (d.upperTriangleOpen Y) z T)
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, tlComp₁₂, tlWhisk, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, comp_whiskerRight, whiskerLeft_comp, Category.assoc] at h hn
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, tlComp₁₂, tlWhisk, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [← cancel_epi ((slotIso (d.upperTriangleOpen Y) (z ⊗ T)).hom ▷ crossOverT A Y z T ≫
    (d.slotEventsUnnestY Y (z ⊗ T)).hom ▷ crossOverT A Y z T)]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc]
  rw [h]
  erw [reassoc_of% hn]
  rw [map₂_id_prod_comp]
  simp only [Category.assoc, whiskerLeft_comp]

/-- **G4's `x6 ⊙ x7` is the crossing block of the opened slot letter** (`lem_gamma1_slot_eq_block_28`, `EqStepsB28`
cells `g1eBD28x6`, `g1eBD28x7`, pasted as in the core statement `step28_core`): the nested sink brick (sink `C*` on
`(A, A*)`, bundle `A ⊗ Y` with `Y = A* ⊗ (A ⊗ A*)`, over `A*`, rest `A* ⊗ A`, nesting letters `U_A ⊗ e_r ⊙ a•` and
`a ⊙ U_A ⊗ e'_r`) under the source `E*_8` at the rest `R₁ = A* ⊗ (A ⊗ R₀)`, then the nested source brick, both whiskered by
the box `U_{A*} ⊗ (P ⊗ U)` at the rest `Y ⊗ T`, the sink `E_6` and the sink `C_2` under `U_{A*}`, equal the crossing block
with `κ = (compNat (U_A ⊗ srcBottomPast E* e_r) (sinkBottomPast C* (U_A ⊗ e_r))).symm` (the nest passes of `x6`, `x7`),
`υ = slotEventsUnnestY d Y (A* ⊗ (A* ⊗ A))`, `υ' = slotEventsUnnestY d Y (A* ⊗ A)`, `κ'` the same at `e'_r`, followed by the
tensorator splitting `U_{A*} ⊗ (E*_8 ⊙ C*_7)` at the rest `Y ⊗ T`; the `Iso.refl` ends carry the rebracketing of the whiskers
(`≪⊗≫`). Proof: `sinkAcrossZF_comp` and `srcAcrossZNestF_eq_conj`
split the nest passes off (`conjFront`, `conjBack`, `srcAcrossCore_conj`), `bricks_eq_slotOverT` for the cores, the glue
is coherence (`bicategory`). -/
theorem nestedBricks_eq_crossBlock (d : TwoDualizableData A) (P : A ⟶ A) :
    whiskerLeftIso (𝟙 A ⊗ₘ srcAt d.evDual (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))))
        (whiskerRightIso (sinkAcrossZF d.coevDual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual (d.dual ⊗ A)
            ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫
                assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A)))) ≫
              assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (d.dual ⊗ A)))
            (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫
              (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)))))).symm
          ((𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫
            ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ sinkAtF d.ev (d.dual ⊗ (d.dual ⊗ A)))) ≫
              (𝟙 d.dual ⊗ₘ sinkAtF d.coevDual (d.dual ⊗ A))))) ≪⊗≫
      whiskerRightIso (srcAcrossZNestF d.evDual A (d.dual ⊗ (A ⊗ d.dual)) d.dual (d.dual ⊗ A)
          ((𝟙 d.dual ⊗ₘ assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫
            assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A)))
          (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)))).symm
        ((𝟙 d.dual ⊗ₘ sinkAtF d.coevDual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫
          ((𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫
            ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ sinkAtF d.ev (d.dual ⊗ (d.dual ⊗ A)))) ≫
              (𝟙 d.dual ⊗ₘ sinkAtF d.coevDual (d.dual ⊗ A))))) =
    Iso.refl _ ≪⊗≫
      whiskerRightIso
        (crossBlock
          ((𝟙 d.dual ⊗ₘ assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫
            assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A)))
          (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)))
          (compNat
            (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫
              assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A)))))
            (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫
              assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A)))))).symm
          (d.slotEventsUnnestY (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (d.dual ⊗ A)))
          (d.slotEventsUnnestY (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))
          (compNat
            (tlComp₂₂ A (srcBottomPast d.evDual (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫
              (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)))))
            (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫
              (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)))))).symm)
        ((𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫
          ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ sinkAtF d.ev (d.dual ⊗ (d.dual ⊗ A)))) ≫
            (𝟙 d.dual ⊗ₘ sinkAtF d.coevDual (d.dual ⊗ A)))) ≪⊗≫
      whiskerLeftIso
        (((((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫
                  assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A)))) ≫
                assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (d.dual ⊗ A))) ≫
              assocInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual (d.dual ⊗ A)) ≫
            (braid (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫
          (assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A) ≫
            (𝟙 d.dual ⊗ₘ (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫
              (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))))))))
        (whiskerRightIso
          (tensorLeftComp d.dual (𝟙 A ⊗ₘ srcAt d.evDual (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))
            (sinkAtF d.coevDual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))).symm
          ((𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫
            ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ sinkAtF d.ev (d.dual ⊗ (d.dual ⊗ A)))) ≫
              (𝟙 d.dual ⊗ₘ sinkAtF d.coevDual (d.dual ⊗ A))))) ≪⊗≫
      Iso.refl _ := by
  simp only [crossBlock]
  exact m2_nestedBricks_generic d.coevDual d.evDual (d.dual ⊗ (A ⊗ d.dual)) d.dual (d.dual ⊗ A)
    ((𝟙 d.dual ⊗ₘ assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A)))
    (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)))
    ((𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫
      ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ sinkAtF d.ev (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ sinkAtF d.coevDual (d.dual ⊗ A))))
    (d.slotEventsUnnestY (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (d.dual ⊗ A))) (d.slotEventsUnnestY (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))
    (d.bricks_eq_slotOverT (d.dual ⊗ (A ⊗ d.dual)) d.dual (d.dual ⊗ A))

end TwoDualizableData

end

end Cattrace
