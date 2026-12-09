import Cattrace.Bicategory.VerticalMate
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitLayer

/-!
# De-mating the full mate and the `.symm` forms of the whiskered units and counits (Cells-level bricks)

Five public lemmas moved byte-identical out of `ThreeBlockOpenings.SortBotLevelsCoevUnitTensorPentMirrorAxiom` (G1 hand EE) so that the Cells
modules citing them (AssocInvNatSymmVmateWeak, AssocNatLastDemateWeak, PentRevDemate, AssocNatFirstDemateWeakDm, and through them PentRevAssocDemate,
PentRevAssociahedron) no longer import an Openings module (in-place layering set, G2 hand et for G1's set, 2026-11-15): `fullMate_whiskerLeft_demate`,
`compCounit₂_symm_symm_eq` (generic), `whiskerLeftEquivCounit_symm_eq`, `whiskerRightEquivCounit_symm_eq`, `whiskerRightEquivUnit_symm_eq`.
The Axiom module keeps its private part and the mirror theorem `unit_XYZI_assocInv_form` (whose proof uses the private helpers) and imports this module.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The full reversal de-mated on the left along `G`: `G ◁ Γ^• ≫ ηG⁻¹` is `Γ⁻¹ ▷ F'` closed by the unit of `F` (generic; the left
triangle of `F ⊣ F'`). The companion of Syllepsis' `fullMate_whiskerRight_demate`. -/
theorem fullMate_whiskerLeft_demate {C : Type*} [Bicategory C] {X Y : C} {F G : X ⟶ Y} {F' G' : Y ⟶ X}
    (εF : F' ≫ F ≅ 𝟙 Y) (ηF : 𝟙 X ≅ F ≫ F') (ηG : 𝟙 X ≅ G ≫ G')
    (triF : ηF.hom ▷ F ≫ (α_ F F' F).hom ≫ F ◁ εF.hom = (λ_ F).hom ≫ (ρ_ F).inv) (Γ : F ≅ G) :
    G ◁ (fullMate εF ηG Γ).hom ≫ ηG.inv = Γ.inv ▷ F' ≫ ηF.inv := by
  have h1 : ηF.inv ▷ F ≫ (λ_ F).hom = (α_ F F' F).hom ≫ F ◁ εF.hom ≫ (ρ_ F).hom := by
    have h := reassoc_of% triF
    rw [← cancel_epi (ηF.hom ▷ F), h, ← Category.assoc, hom_inv_whiskerRight, Category.id_comp]
    simp
  rw [← cancel_epi (Γ.hom ▷ F'), hom_inv_whiskerRight_assoc, ← whisker_exchange_assoc]
  calc F ◁ (fullMate εF ηG Γ).hom ≫ Γ.hom ▷ G' ≫ ηG.inv
      = 𝟙 _ ⊗≫ (F ≫ F') ◁ (ηG.hom ≫ Γ.inv ▷ G') ⊗≫ F ◁ (εF.hom ▷ G') ⊗≫ Γ.hom ▷ G' ⊗≫ ηG.inv := by
        simp only [fullMate, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (F ≫ F') ◁ (ηG.hom ≫ Γ.inv ▷ G') ⊗≫ (ηF.inv ▷ F ≫ (λ_ F).hom) ▷ G' ⊗≫ Γ.hom ▷ G' ⊗≫ ηG.inv := by
        rw [h1]; bicategory
    _ = 𝟙 _ ⊗≫ ((F ≫ F') ◁ (ηG.hom ≫ Γ.inv ▷ G') ≫ ηF.inv ▷ (F ≫ G')) ⊗≫ Γ.hom ▷ G' ⊗≫ ηG.inv := by
        bicategory
    _ = 𝟙 _ ⊗≫ (ηF.inv ▷ 𝟙 X ≫ 𝟙 X ◁ (ηG.hom ≫ Γ.inv ▷ G')) ⊗≫ Γ.hom ▷ G' ⊗≫ ηG.inv := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ ηF.inv ⊗≫ ηG.hom ⊗≫ (Γ.inv ▷ G' ≫ Γ.hom ▷ G') ⊗≫ ηG.inv := by
        bicategory
    _ = 𝟙 _ ⊗≫ ηF.inv ⊗≫ (ηG.hom ≫ ηG.inv) ⊗≫ 𝟙 _ := by
        rw [inv_hom_whiskerRight]; bicategory
    _ = _ := by
        rw [Iso.hom_inv_id]; bicategory

/-- The counit of a composite built from the inverted units is the inverted unit of the composite (generic). -/
theorem compCounit₂_symm_symm_eq {C : Type*} [Bicategory C] {a b c : C} {s₁ : a ⟶ b} {t₁ : b ⟶ a} {s₂ : b ⟶ c}
    {t₂ : c ⟶ b} (η₁ : 𝟙 a ≅ s₁ ≫ t₁) (η₂ : 𝟙 b ≅ s₂ ≫ t₂) :
    compCounit₂ η₂.symm η₁.symm = (compUnit₂ η₁ η₂).symm := by
  ext
  simp only [compCounit₂, compUnit₂, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]

/-- `whiskerLeftEquivCounit X η.symm = (whiskerLeftEquivUnit X η).symm`. -/
theorem whiskerLeftEquivCounit_symm_eq (X : B) {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (η : 𝟙 Y ≅ s ≫ s') :
    whiskerLeftEquivCounit X η.symm = (whiskerLeftEquivUnit X η).symm := by
  ext
  simp [whiskerLeftEquivCounit, whiskerLeftEquivUnit]

/-- `whiskerRightEquivCounit η.symm W = (whiskerRightEquivUnit η W).symm`. -/
theorem whiskerRightEquivCounit_symm_eq {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (η : 𝟙 Y ≅ s ≫ s') (W : B) :
    whiskerRightEquivCounit η.symm W = (whiskerRightEquivUnit η W).symm := by
  ext
  simp [whiskerRightEquivCounit, whiskerRightEquivUnit]

/-- `whiskerRightEquivUnit ε.symm W = (whiskerRightEquivCounit ε W).symm`. -/
theorem whiskerRightEquivUnit_symm_eq {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (ε : s' ≫ s ≅ 𝟙 Z) (W : B) :
    whiskerRightEquivUnit ε.symm W = (whiskerRightEquivCounit ε W).symm := by
  ext
  simp [whiskerRightEquivCounit, whiskerRightEquivUnit]

end Cattrace.MonoidalBicategory
