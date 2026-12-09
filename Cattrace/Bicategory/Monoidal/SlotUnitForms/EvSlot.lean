import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif

/-!
# The generic unit slot and `C_E` in events (`SlotUnitForms.EvSlot`)

The unit `C_E = d.evUnit : U_{A*⊗A} ⇒ E ⊙ E*` of the dual pair `E ⊣ E*` placed in a slot with an arbitrary rest `R`
(`evUnitSlotGen`), and `C_E` in events with the rest `R` (`evCEGen : U ⟶ E_x ⊙ E*_8`, the slot split into the sink and
the source by `slotSinkSrc`); at `R = A*` they are the shared `dtbEvUnitSlot`, `dtbCE` of `Cattrace.Paper.DualTriangleEvents`
(definitionally). Their naturality in the rest: `evCEGen_slide` — the generic `C_E` is a modification in its rest — from
the modification axioms of the unit slot (`evUnitSlotGen_isModif`: `assocCounit_isModif`, `IsModif.mapId` of `⊗`, the
slot cell's naturality `slotCell_isModif`) and of `slotSinkSrc` (`slotSinkSrc_isModif`: `tensorRightComp_inv_isModif`,
the unit of `L ⊣ L•`), assembled by `IsModif.comp` and solved for the slide as `lowerTriangleOpen_slide`. Generic
helpers: `IsModif.unitSq`, `slotCell_isModif`, `idNat_id`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

section Generic

variable {C : Type u} [Bicategory.{w, v} C]

/-- A 2-cell between two endo-1-cells satisfies the modification axiom between their trivial squares
`l ; r⁻¹` (the naturality of the unitors). -/
theorem IsModif.unitSq {X : C} {Z Z' : X ⟶ X} (θ : Z ⟶ Z') :
    IsModif (λ_ Z ≪≫ (ρ_ Z).symm) (λ_ Z' ≪≫ (ρ_ Z').symm) θ θ := by
  unfold IsModif
  simp

/-- The trivial square of an identity 1-cell, with the unitors in the order of `blockInterchange_eq_postNat`
(`unitors_equal`). -/
theorem idNat_id (X : C) : idNat (𝟙 X) = λ_ (𝟙 X) ≪≫ (ρ_ (𝟙 X)).symm := by
  ext
  simp only [idNat, Iso.trans_hom, Iso.symm_hom, unitors_equal, unitors_inv_equal]

end Generic

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- **The slot cell is natural in the rest**: along `G : R ⟶ R'` the slot blocks `slotCell θ R` of a 2-cell `θ : Z ⟶ Z'`
on the pair satisfy the modification axiom from `slotPast Z G` to `slotPast Z' G` (`IsModif.unitSq` carried through `⊗`
between the two associator squares). -/
theorem slotCell_isModif {y₁ y₂ : B} {Z Z' : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂} (θ : Z ⟶ Z') {R R' : B} (G : R ⟶ R') :
    IsModif (slotPast Z G) (slotPast Z' G) (slotCell θ R') (slotCell θ R) := by
  rw [slotPast_eq_compNat, slotPast_eq_compNat, blockInterchange_eq_postNat, blockInterchange_eq_postNat]
  exact IsModif.whiskerLeft _
    ((IsModif.map₂ (tensorFun B) ((IsModif.unitSq θ).prod (IsModif.id (ρ_ G ≪≫ (λ_ G).symm)))).whiskerRight _)

end MonoidalBicategory

namespace TwoDualizableData

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] {A : B} (d : TwoDualizableData A)

/-- The unit of `E ⊣ E*` on the pair `(A*, A)` in a slot with the rest `R`: the unit slot (`assocCounit⁻¹`,
`tensorIdIso⁻¹`), then `d.evUnit` (G4's `dtbEvUnitSlot` with the rest `R` in place of `A*`). -/
def evUnitSlotGen (R : B) :
    𝟙 (d.dual ⊗ (A ⊗ R)) ⟶ assocInv d.dual A R ≫ ((d.ev ≫ d.evDual) ⊗ₘ 𝟙 R) ≫ assoc d.dual A R :=
  (assocCounit d.dual A R).inv ≫
    assocInv d.dual A R ◁ ((λ_ (assoc d.dual A R)).inv ≫ (tensorIdIso (d.dual ⊗ A) R).inv ▷ assoc d.dual A R) ≫
    assocInv d.dual A R ◁
      ((tensorFun B).map₂ (a := (d.dual ⊗ A, R)) (b := (d.dual ⊗ A, R)) (d.evUnit ×ₘ 𝟙 (𝟙 R)) ▷ assoc d.dual A R)

/-- `C_E` in events with the rest `R`: `U ⟶ E_x ⊙ E*_8` — the unit box split off (`tensorIdIso⁻¹`), the unit slot and
`d.evUnit` under `U_A ⊗ −`, the slot split into the sink and the source (`slotSinkSrc` under `tlComp₁₂ A`) (G4's `dtbCE`
with the rest `R`). -/
def evCEGen (R : B) :
    𝟙 (A ⊗ (d.dual ⊗ (A ⊗ R))) ⟶
      (𝟙 A ⊗ₘ (assocInv d.dual A R ≫ (d.ev ⊗ₘ 𝟙 R) ≫ lunit R)) ≫
        (𝟙 A ⊗ₘ (lunitInv R ≫ (d.evDual ⊗ₘ 𝟙 R) ≫ assoc d.dual A R)) :=
  (tensorIdIso A (d.dual ⊗ (A ⊗ R))).inv ≫
    (tensorFun B).map₂ (a := (A, d.dual ⊗ (A ⊗ R))) (b := (A, d.dual ⊗ (A ⊗ R))) (𝟙 (𝟙 A) ×ₘ evUnitSlotGen d R) ≫
    (tlComp₁₂ A (slotSinkSrc d.ev d.evDual R)).hom

/-- **The unit slot is a modification in its rest**: along `G : R ⟶ R'` the unit slots satisfy the modification axiom
from the trivial square of `U ⊗ (U ⊗ G)` to `slotPast (E ⊙ E*) G` (the counit of `a`, the unit constraint of `⊗` at the
identity box, the slot cell of `d.evUnit`). -/
theorem evUnitSlotGen_isModif {R R' : B} (G : R ⟶ R') :
    IsModif (idNat (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ G))) (slotPast (d.ev ≫ d.evDual) G)
      (evUnitSlotGen d R') (evUnitSlotGen d R) := by
  have ha := (assocCounit_isModif (𝟙 d.dual) (𝟙 A) G).symm
  rw [← slotKappaInv_kappa] at ha
  have hm := (IsModif.mapId (tensorFun B) (𝟙 (d.dual ⊗ A) ×ₘ G)).symm
  rw [idNat_prod, idNat_id, show idNat G = ρ_ G ≪≫ (λ_ G).symm from rfl, ← blockInterchange_eq_postNat] at hm
  have hb := IsModif.whiskerLeft (slotKappaInv d.dual A G)
    ((IsModif.leftUnitor_inv (slotKappa d.dual A G)).comp (hm.whiskerRight (slotKappa d.dual A G)))
  rw [← slotPast_eq_compNat] at hb
  exact ha.comp (hb.comp (slotCell_isModif d.evUnit G))

end TwoDualizableData

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- **The sink-source split of a slot is a modification in the rest**: along `G : R ⟶ R'` the splittings `slotSinkSrc F S R`
satisfy the modification axiom from `slotPast (F ⊙ S) G` to the pasting of the sink carry `sinkBottomPast F G` and the
source carry `srcBottomPast S G` (the tensorator `tensorRightComp_inv_isModif`, the unit of `L ⊣ L•`
(`AdjEquiv.unitApp_isModif`); the `≪⊗≫` glue is structural). -/
theorem slotSinkSrc_isModif {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ y₁ ⊗ y₂) {R R' : B}
    (G : R ⟶ R') :
    IsModif (slotPast (F ≫ S) G) (compNat (sinkBottomPast F G) (srcBottomPast S G))
      (slotSinkSrc F S R').hom (slotSinkSrc F S R).hom := by
  rw [slotPast_eq_compNat, sinkBottomPast_eq_compNat, srcBottomPast_eq_compNat]
  unfold slotSinkSrc
  have hL : IsModif (idNat (𝟙 (unitObj B) ⊗ₘ G)) (compNat (lunitNat G) (lunitInvNaturality G))
      (lunitUnitIso' R').hom (lunitUnitIso' R).hom :=
    Pseudofunctor.AdjEquiv.unitApp_isModif (lunitEquiv B) G
  refine IsModif.bicategoricalIsoComp
    (IsModif.whiskerLeft (slotKappaInv y₁ y₂ G)
      ((tensorRightComp_inv_isModif F S G).whiskerRight (slotKappa y₁ y₂ G))) ?_
    (IsModif.bicategoricalIsoComp
    (IsModif.whiskerLeft (slotKappaInv y₁ y₂ G) (IsModif.whiskerLeft (blockInterchange F G)
      (hL.whiskerRight (compNat (blockInterchange S G) (slotKappa y₁ y₂ G))))) ?_
    (IsModif.id _))
  all_goals
    unfold IsModif
    simp only [compNat_hom, idNat_hom, slotKappa, slotKappaInv, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
      whiskerRightIso_hom, whiskerLeftIso_hom, BicategoricalCoherence.whiskerRight_iso,
      BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
      BicategoricalCoherence.assoc'_iso, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
    bicategory

end MonoidalBicategory

namespace TwoDualizableData

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] {A : B} (d : TwoDualizableData A)

/-- **`C_E` in events is a modification in its rest**: along `G : R₁ ⟶ R₂` the cells `evCEGen d R₁`, `evCEGen d R₂`
satisfy the modification axiom from the trivial square of `U_A ⊗ (U_{A*} ⊗ (U_A ⊗ G))` to the pasting of the sink
carry `U_A ⊗ sinkBottomPast E G` and the source carry `U_A ⊗ srcBottomPast E* G` (`IsModif.mapId` of `⊗`,
`evUnitSlotGen_isModif` and `slotSinkSrc_isModif` under `U_A ⊗ −`, the tensorator `tensorLeftComp_isModif`). -/
theorem evCEGen_isModif {R₁ R₂ : B} (G : R₁ ⟶ R₂) :
    IsModif (idNat (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ G))))
      (compNat (tlComp₂₂ A (sinkBottomPast d.ev G)) (tlComp₂₂ A (srcBottomPast d.evDual G)))
      (evCEGen d R₂) (evCEGen d R₁) := by
  have h1 := (IsModif.mapId (tensorFun B) (𝟙 A ×ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ G)))).symm
  rw [idNat_prod] at h1
  rw [tlComp₂₂_eq_whiskerNatLeft, tlComp₂₂_eq_whiskerNatLeft]
  unfold evCEGen
  exact h1.comp
    ((IsModif.map₂ (tensorFun B)
      ((IsModif.id (ρ_ (𝟙 A) ≪≫ (λ_ (𝟙 A)).symm)).prod (evUnitSlotGen_isModif d G))).comp
    ((IsModif.map₂ (tensorFun B)
      ((IsModif.id (ρ_ (𝟙 A) ≪≫ (λ_ (𝟙 A)).symm)).prod (slotSinkSrc_isModif d.ev d.evDual G))).comp
    (tensorLeftComp_isModif A (sinkBottomPast d.ev G) (srcBottomPast d.evDual G)).symm))

/-- **The generic `C_E` slides past an event on its rest**: `C_E` at `R₁`, then `E*_8` down past
`U_A ⊗ (U_{A*} ⊗ (U_A ⊗ G))` and `E_x` down past it, is that 1-cell then `C_E` at `R₂` (`evCEGen_isModif` solved for the
slide, as `lowerTriangleOpen_slide`). -/
theorem evCEGen_slide {R₁ R₂ : B} (G : R₁ ⟶ R₂) :
    evCEGen d R₁ ▷ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ G))) ≫ (α_ _ _ _).hom ≫
        (𝟙 A ⊗ₘ (assocInv d.dual A R₁ ≫ (d.ev ⊗ₘ 𝟙 R₁) ≫ lunit R₁)) ◁ (tlComp₂₂ A (srcBottomPast d.evDual G)).inv ≫
        (α_ _ _ _).inv ≫
        (tlComp₂₂ A (sinkBottomPast d.ev G)).inv ▷ (𝟙 A ⊗ₘ (lunitInv R₂ ≫ (d.evDual ⊗ₘ 𝟙 R₂) ≫ assoc d.dual A R₂)) ≫
        (α_ _ _ _).hom =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ G))) ◁ evCEGen d R₂ := by
  have h := (evCEGen_isModif d G).eq
  rw [(Iso.eq_inv_comp _).mpr h.symm, compNat_hom]
  simp only [idNat, Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
    whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id, Category.comp_id]

end TwoDualizableData

end Cattrace
