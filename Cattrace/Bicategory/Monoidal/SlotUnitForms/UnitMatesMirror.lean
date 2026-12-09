import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitMates
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.CoherentDualPair

/-!
# The right-unitor twins of four lemmas of `SlotUnitForms/UnitMates`

G3 hand PX, 2026-12-02, for Prefix° of the upper swaps residue (Σ°) (instance of DAG node `lem_three_block_cyclic_shift_compat_weak`): the lower proof
of `lunitInvUnitSplit_eq_stock` (`SwapsResidue.PrefixUnitSplit`) cites four lemmas of `Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitMates` about the
left unitor; its mirror needs them for the right unitor.

* `runitAssoc_hom_comp`: `Swallowtail.runitAssoc X Y : R_{X⊗Y} ⊙ (U_X ⊗ R•_Y) ≅ a_{X,Y,I}` on `hom`, cell by cell (`rfl`) — twin of
  `lunitAssocInv_hom_comp`; `runitAssoc` is built with Stay's `ρ_{X,Y}` directly, so it has no counit of `a`;
* `runitInvTensor_hom_comp`: `runitInvTensor X Y : U_X ⊗ R•_Y ≅ R•_{X⊗Y} ⊙ a_{X,Y,I}` on `hom` (`rfl`) — twin of `lunitInvTensor_hom_comp`;
* `runit_whiskerLeft_counit_inv`: `R_X ◁ ε⁻¹` through the left triangle of `R_X` — twin of `lunit_whiskerLeft_counit_inv`;
* `runitInvNaturality_hom_eq`: the naturality of `R•` is the mate of the naturality of `R` (`runitUnit_isModif`) — twin of
  `lunitInvNaturality_hom_eq`, the same proof read for `R`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `Swallowtail.runitAssoc` on `hom`, its cells typed on the component 1-cells (`rfl`); twin of `lunitAssocInv_hom_comp`. -/
theorem runitAssoc_hom_comp (X Y : B) :
    (Swallowtail.runitAssoc X Y).hom =
      (rightTwoUnitor X Y).hom ▷ (𝟙 X ⊗ₘ runitInv Y) ≫
        (α_ (assoc X Y (unitObj B)) (𝟙 X ⊗ₘ runit Y) (𝟙 X ⊗ₘ runitInv Y)).hom ≫
        assoc X Y (unitObj B) ◁ (tensorLeftComp X (runit Y) (runitInv Y)).hom ≫
        assoc X Y (unitObj B) ◁ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (runitUnit Y).inv) ≫
        assoc X Y (unitObj B) ◁ ((tensorFun B).mapId (X, Y ⊗ unitObj B)).hom ≫
        (ρ_ (assoc X Y (unitObj B))).hom := rfl

/-- `runitInvTensor` on `hom`, its cells typed on the component 1-cells (`rfl`); twin of `lunitInvTensor_hom_comp`. -/
theorem runitInvTensor_hom_comp (X Y : B) :
    (runitInvTensor X Y).hom =
      (λ_ (𝟙 X ⊗ₘ runitInv Y)).inv ≫ (runitCounit (X ⊗ Y)).inv ▷ (𝟙 X ⊗ₘ runitInv Y) ≫
        (α_ (runitInv (X ⊗ Y)) (runit (X ⊗ Y)) (𝟙 X ⊗ₘ runitInv Y)).hom ≫
        runitInv (X ⊗ Y) ◁ (Swallowtail.runitAssoc X Y).hom := rfl

/-- `R_X ◁ ε⁻¹` through the left triangle identity of `R_X`; twin of `lunit_whiskerLeft_counit_inv`. -/
theorem runit_whiskerLeft_counit_inv (X : B) :
    runit X ◁ (runitCounit X).inv =
      (ρ_ (runit X)).hom ≫ (λ_ (runit X)).inv ≫ (runitUnit X).hom ▷ runit X ≫ (α_ _ _ _).hom := by
  rw [← cancel_mono (runit X ◁ (runitCounit X).hom), whiskerLeft_inv_hom]
  have h := runit_left_triangle X
  calc 𝟙 (runit X ≫ 𝟙 X) = (ρ_ (runit X)).hom ≫ (λ_ (runit X)).inv ≫ ((λ_ (runit X)).hom ≫ (ρ_ (runit X)).inv) := by
        simp
    _ = (ρ_ (runit X)).hom ≫ (λ_ (runit X)).inv ≫
          ((runitUnit X).hom ▷ runit X ≫ (α_ _ _ _).hom ≫ runit X ◁ (runitCounit X).hom) := by rw [h]
    _ = _ := by simp

/-- The naturality of `R•` is the mate of the naturality of `R` (`runitUnit_isModif`, the left triangle identity of `R_R`); twin of
`lunitInvNaturality_hom_eq`. -/
theorem runitInvNaturality_hom_eq {R R' : B} (E : R ⟶ R') :
    (runitInvNaturality E).hom =
      (λ_ _).inv ≫ (runitCounit R).inv ▷ (E ≫ runitInv R') ≫ (α_ _ _ _).hom ≫
        runitInv R ◁ ((α_ _ _ _).inv ≫ (runitNat E).inv ▷ runitInv R' ≫ (α_ _ _ _).hom ≫
          (E ⊗ₘ 𝟙 (unitObj B)) ◁ (runitUnit R').inv ≫ (ρ_ _).hom) := by
  have M : (E ⊗ₘ 𝟙 (unitObj B)) ◁ (runitUnit R').hom ≫ ((α_ _ _ _).inv ≫ (runitNat E).hom ▷ runitInv R' ≫
      (α_ _ _ _).hom ≫ runit R ◁ (runitInvNaturality E).hom ≫ (α_ _ _ _).inv) =
      ((ρ_ _).hom ≫ (λ_ _).inv) ≫ (runitUnit R).hom ▷ (E ⊗ₘ 𝟙 (unitObj B)) := (runitUnit_isModif E).eq
  simp only [Category.assoc] at M
  -- `R_R ◁ (R•)_E`, solved from the modification axiom
  have hX : runit R ◁ (runitInvNaturality E).hom =
      (α_ _ _ _).inv ≫ (runitNat E).inv ▷ runitInv R' ≫ (α_ _ _ _).hom ≫
        (E ⊗ₘ 𝟙 (unitObj B)) ◁ (runitUnit R').inv ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫
        (runitUnit R).hom ▷ (E ⊗ₘ 𝟙 (unitObj B)) ≫ (α_ _ _ _).hom := by
    rw [← cancel_epi ((E ⊗ₘ 𝟙 (unitObj B)) ◁ (runitUnit R').hom ≫ (α_ _ _ _).inv ≫
      (runitNat E).hom ▷ runitInv R' ≫ (α_ _ _ _).hom), ← cancel_mono (α_ _ _ _).inv]
    simp only [Category.assoc]
    rw [M]
    simp only [Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, hom_inv_whiskerRight_assoc,
      whiskerLeft_hom_inv_assoc, Iso.hom_inv_id, Category.comp_id]
  -- `R_R ◁ RHS`
  have hR : runit R ◁ ((λ_ _).inv ≫ (runitCounit R).inv ▷ (E ≫ runitInv R') ≫ (α_ _ _ _).hom ≫
        runitInv R ◁ ((α_ _ _ _).inv ≫ (runitNat E).inv ▷ runitInv R' ≫ (α_ _ _ _).hom ≫
          (E ⊗ₘ 𝟙 (unitObj B)) ◁ (runitUnit R').inv ≫ (ρ_ _).hom)) =
      (α_ _ _ _).inv ≫ (runitNat E).inv ▷ runitInv R' ≫ (α_ _ _ _).hom ≫
        (E ⊗ₘ 𝟙 (unitObj B)) ◁ (runitUnit R').inv ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫
        (runitUnit R).hom ▷ (E ⊗ₘ 𝟙 (unitObj B)) ≫ (α_ _ _ _).hom := by
    calc _ = 𝟙 _ ⊗≫ (runit R ◁ (runitCounit R).inv) ▷ (E ≫ runitInv R') ⊗≫
            (runit R ≫ runitInv R) ◁ ((α_ _ _ _).inv ≫ (runitNat E).inv ▷ runitInv R' ≫ (α_ _ _ _).hom ≫
              (E ⊗ₘ 𝟙 (unitObj B)) ◁ (runitUnit R').inv ≫ (ρ_ _).hom) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ ((ρ_ (runit R)).hom ≫ (λ_ (runit R)).inv ≫ (runitUnit R).hom ▷ runit R ≫ (α_ _ _ _).hom) ▷
              (E ≫ runitInv R') ⊗≫
            (runit R ≫ runitInv R) ◁ ((α_ _ _ _).inv ≫ (runitNat E).inv ▷ runitInv R' ≫ (α_ _ _ _).hom ≫
              (E ⊗ₘ 𝟙 (unitObj B)) ◁ (runitUnit R').inv ≫ (ρ_ _).hom) ⊗≫ 𝟙 _ := by
          rw [runit_whiskerLeft_counit_inv]
      _ = 𝟙 _ ⊗≫ ((runitUnit R).hom ▷ (runit R ≫ E ≫ runitInv R') ≫
            (runit R ≫ runitInv R) ◁ ((α_ _ _ _).inv ≫ (runitNat E).inv ▷ runitInv R' ≫ (α_ _ _ _).hom ≫
              (E ⊗ₘ 𝟙 (unitObj B)) ◁ (runitUnit R').inv ≫ (ρ_ _).hom)) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ ((α_ _ _ _).inv ≫ (runitNat E).inv ▷ runitInv R' ≫ (α_ _ _ _).hom ≫
              (E ⊗ₘ 𝟙 (unitObj B)) ◁ (runitUnit R').inv ≫ (ρ_ _).hom) ≫
            (runitUnit R).hom ▷ (E ⊗ₘ 𝟙 (unitObj B))) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
      _ = _ := by bicategory
  calc (runitInvNaturality E).hom = leftCancel (runitCounit R) (runit R ◁ (runitInvNaturality E).hom) :=
        (leftCancel_whiskerLeft _ _).symm
    _ = leftCancel (runitCounit R) (runit R ◁ _) := by rw [hX, ← hR]
    _ = _ := leftCancel_whiskerLeft _ _

end Cattrace.MonoidalBicategory
