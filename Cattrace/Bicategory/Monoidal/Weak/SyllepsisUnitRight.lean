import Cattrace.Bicategory.Monoidal.ZigzagBraided.SnkRegions
import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeak
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitMates
import Cattrace.Bicategory.Monoidal.BraidingLeftUnitor
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.PseudonaturalAdjointEquivalence

/-!
# The syllepsis at the unit in the second slot, over the symmetric weak class: `syllepsisUnitRight`

One theorem, proved, no `sorry` (proved by SHEAF G4 hand UC, 2026-12-02), in the namespace `Cattrace.ZigzagBraided`:

`syllepsisUnitRight (Y : B) : SyllepsisUnitRight Y`.

**The letter (UR).** It is the name that the statement module (`Cattrace.Bicategory.Monoidal.ZigzagBraided.SnkRegions`) gives the
proposition `SyllepsisUnitRight Y`, and the declaration docstring below uses it. The proposition says: the comparison
`runitInv_iso_lunitInv_braidUnit Y : R•_Y ≅ L•_Y ⊙ b_{I,Y}` of the two inverse unitors (`Cattrace.Bicategory.Monoidal.BraidingUnit`) is `ν_{Y,I}⁻¹`
behind `R•_Y` followed by `braidUnitInvZeta Y : R•_Y ⊙ b_{Y,I} ≅ L•_Y` (`Cattrace.Bicategory.Monoidal.NecklaceMoves`) in front of `b_{I,Y}`. One
0-cell, no event. Notation: `I` is the unit 0-cell, `U_Y` the identity 1-cell of `Y`, `b` the braiding and `b_{(f,g)} = braidNat f g` its
pseudonaturality cell, `ν` the syllepsis, `a`, `a•` the associator and its adjoint inverse, `L`, `R` the unitors and `L•`, `R•` their adjoint
inverses, `⊙` composition in diagrammatic order.

**Proof.** The inverse of the left side is composed with the right side and the composite is shown to be an identity. Its cells, written out: the
inverse of the comparison by `runitInv_iso_lunitInv_braidUnit_hom` (`Cattrace.Bicategory.Monoidal.BraidingUnit`) — the unit of the equivalence `R_Y`
(`runitUnit Y`), the cell `u_Y = braidUnitUIso Y`, the counit of `L_Y` (`lunitCounit Y`; both of
`Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitMates`) —, where `u_Y` is replaced by `ζ_Y⁻¹` and `ν_{I,Y}` through the landed
`syllepsis_unit_left_weak Y` (`Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeak`; `ζ_Y = braidUnitZetaIso Y`,
`Cattrace.Bicategory.Monoidal.BraidingLeftUnitor`); then `ν_{Y,I}⁻¹`; then the cells of `braidUnitInvZeta Y` (by its definition: the unit of `L_Y`,
`ζ_Y`, the counit of `R_Y`). Three interchanges (`whisker_exchange`) reorder them. Then the unit and the counit of `R_Y` cancel by
`runit_left_triangle Y` (`Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitMates`), `ζ_Y` cancels `ζ_Y⁻¹`, the pair
`(b_{I,Y} ◁ ν_{Y,I}⁻¹) ; (ν_{I,Y} ▷ b_{I,Y})` is a composite of unitors by the symmetry axiom `syllepsis_symmetry I Y`, and the unit and the counit of
`L_Y` cancel by the right triangle identity of the equivalence `(lunitEquiv B).app Y` (`Cattrace.Bicategory.Monoidal.Struct`); the rest is coherence.

**The class.** The theorem binds `SymmetricMonoidalBicategoryWeak B`; the axiom of that class, `syllepsis_symmetry`, is used once. Nothing else of the
classes is used beyond the landed fact named above.

**Source.** No document states it. It is the twin, at the unit in the second slot, of the landed `syllepsis_unit_left_weak` (the unit in the first
slot), and is derived from it.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ZigzagBraided

open Cattrace Cattrace.MonoidalBicategory Cattrace.BraidedMonoidalBicategory Cattrace.SyllepticMonoidalBicategory

section

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] (Y : B)

local notation "RINV" => runitInv Y
local notation "LINV" => lunitInv Y
local notation "RUN" => runit Y
local notation "LUN" => lunit Y
local notation "BIY" => braid (unitObj B) Y
local notation "BYI" => braid Y (unitObj B)

set_option quotPrecheck false

local notation "ETAR" => (runitUnit Y).hom
local notation "EPSR" => (runitCounit Y).hom
local notation "ETAL" => (lunitUnit Y).hom
local notation "EPSL" => (lunitCounit Y).hom
local notation "ZETAH" => (braidUnitZetaIso Y).hom
local notation "ZETAI" => (braidUnitZetaIso Y).inv
local notation "NUIY" => (syllepsis (unitObj B) Y).hom
local notation "NUYIINV" => (syllepsis Y (unitObj B)).inv

/-- **(UR)**: the syllepsis at the unit in the second slot. -/
theorem syllepsisUnitRight : SyllepsisUnitRight Y := by
  unfold SyllepsisUnitRight
  apply Iso.ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [← cancel_epi (runitInv_iso_lunitInv_braidUnit Y).inv, Iso.inv_hom_id]
  symm
  -- the inverse of `R• ≅ L• ⊙ b_{I,Y}` written out
  have F1 : (runitInv_iso_lunitInv_braidUnit Y).inv =
      LINV ◁ ((ρ_ BIY).inv ≫ BIY ◁ ETAR ≫ (α_ BIY RUN RINV).inv ≫ (braidUnitUIso Y).hom ▷ RINV) ≫
        (α_ LINV LUN RINV).inv ≫ EPSL ▷ RINV ≫ (λ_ RINV).hom := by
    refine Iso.inv_ext ?_
    rw [runitInv_iso_lunitInv_braidUnit_hom]
    have inner : ((braidUnitUIso Y).inv ▷ RINV ≫ (α_ BIY RUN RINV).hom ≫ BIY ◁ (runitUnit Y).inv ≫ (ρ_ BIY).hom) ≫
        ((ρ_ BIY).inv ≫ BIY ◁ ETAR ≫ (α_ BIY RUN RINV).inv ≫ (braidUnitUIso Y).hom ▷ RINV) = 𝟙 _ := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_inv_hom_assoc, inv_hom_whiskerRight]
    calc _ = 𝟙 RINV ⊗≫ (lunitCounit Y).inv ▷ RINV ⊗≫
            LINV ◁ (((braidUnitUIso Y).inv ▷ RINV ≫ (α_ BIY RUN RINV).hom ≫ BIY ◁ (runitUnit Y).inv ≫ (ρ_ BIY).hom) ≫
              ((ρ_ BIY).inv ≫ BIY ◁ ETAR ≫ (α_ BIY RUN RINV).inv ≫ (braidUnitUIso Y).hom ▷ RINV)) ⊗≫
            EPSL ▷ RINV ⊗≫ 𝟙 RINV := by
          bicategory
      _ = 𝟙 RINV ⊗≫ (lunitCounit Y).inv ▷ RINV ⊗≫ LINV ◁ 𝟙 (LUN ≫ RINV) ⊗≫ EPSL ▷ RINV ⊗≫ 𝟙 RINV := by
          rw [inner]
      _ = 𝟙 RINV ⊗≫ ((lunitCounit Y).inv ≫ EPSL) ▷ RINV ⊗≫ 𝟙 RINV := by
          bicategory
      _ = 𝟙 RINV := by
          rw [Iso.inv_hom_id]
          bicategory
  -- `u_Y` through `ζ_Y⁻¹` and `ν_{I,Y}` (`syllepsis_unit_left_weak`)
  have F2 : (braidUnitUIso Y).hom =
      BIY ◁ ZETAI ≫ (α_ BIY BYI LUN).inv ≫ NUIY ▷ LUN ≫ (λ_ LUN).hom := by
    have h : (α_ BIY BYI LUN).hom ≫ BIY ◁ ZETAH ≫ (braidUnitUIso Y).hom = NUIY ▷ LUN ≫ (λ_ LUN).hom :=
      syllepsis_unit_left_weak Y
    rw [← h]
    simp
  -- `ζ•_Y` written out (the definition)
  have F3 : (braidUnitInvZeta Y).hom =
      RINV ◁ ((ρ_ BYI).inv ≫ BYI ◁ ETAL ≫ (α_ BYI LUN LINV).inv ≫ ZETAH ▷ LINV) ≫
        (α_ RINV RUN LINV).inv ≫ EPSR ▷ LINV ≫ (λ_ LINV).hom := rfl
  -- Stay's symmetry axiom as a zigzag identity
  have F4 : BIY ◁ NUYIINV ≫ (α_ BIY BYI BIY).inv ≫ NUIY ▷ BIY = (ρ_ BIY).hom ≫ (λ_ BIY).inv := by
    have h := SymmetricMonoidalBicategoryWeak.syllepsis_symmetry (unitObj B) Y
    have h' : NUIY ▷ BIY =
        (α_ BIY BYI BIY).hom ≫ BIY ◁ (syllepsis Y (unitObj B)).hom ≫ (ρ_ BIY).hom ≫ (λ_ BIY).inv := by
      rw [← cancel_mono (λ_ BIY).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact h
    rw [h']
    simp
  have F5 := runit_left_triangle Y
  have F6 : LINV ◁ ETAL ⊗≫ EPSL ▷ LINV = (ρ_ LINV).hom ≫ (λ_ LINV).inv :=
    ((lunitEquiv B).app Y).right_triangle_hom
  rw [F1, F2, F3]
  -- the three composite cells of the interchanges
  obtain ⟨Wc, hWc⟩ : ∃ t : LINV ≫ BIY ≫ RUN ⟶ 𝟙 Y,
      t = 𝟙 (LINV ≫ BIY ≫ RUN) ⊗≫ LINV ◁ BIY ◁ ZETAI ⊗≫ LINV ◁ NUIY ▷ LUN ⊗≫ EPSL ⊗≫ 𝟙 (𝟙 Y) := ⟨_, rfl⟩
  obtain ⟨Xl, hXl⟩ : ∃ t : LINV ≫ BIY ⟶ RINV,
      t = 𝟙 (LINV ≫ BIY) ⊗≫ (LINV ≫ BIY) ◁ ETAR ⊗≫ Wc ▷ RINV ⊗≫ 𝟙 RINV := ⟨_, rfl⟩
  obtain ⟨Yr, hYr⟩ : ∃ t : 𝟙 (Y ⊗ unitObj B) ⟶ RUN ≫ LINV ≫ BIY,
      t = 𝟙 (𝟙 (Y ⊗ unitObj B)) ⊗≫ NUYIINV ⊗≫ BYI ◁ ETAL ▷ BIY ⊗≫ ZETAH ▷ (LINV ≫ BIY) ⊗≫
        𝟙 (RUN ≫ LINV ≫ BIY) := ⟨_, rfl⟩
  obtain ⟨Ec, hEc⟩ : ∃ t : RINV ≫ RUN ≫ LINV ≫ BIY ⟶ LINV ≫ BIY,
      t = 𝟙 (RINV ≫ RUN ≫ LINV ≫ BIY) ⊗≫ EPSR ▷ (LINV ≫ BIY) ⊗≫ 𝟙 (LINV ≫ BIY) := ⟨_, rfl⟩
  calc _ = 𝟙 (LINV ≫ BIY) ⊗≫ (Xl ▷ 𝟙 (Y ⊗ unitObj B) ≫ RINV ◁ Yr) ⊗≫ Ec ⊗≫ 𝟙 (LINV ≫ BIY) := by
        rw [hXl, hWc, hYr, hEc]
        bicategory
    _ = 𝟙 (LINV ≫ BIY) ⊗≫ ((LINV ≫ BIY) ◁ Yr ≫ Xl ▷ (RUN ≫ LINV ≫ BIY)) ⊗≫ Ec ⊗≫ 𝟙 (LINV ≫ BIY) := by
        rw [whisker_exchange Xl Yr]
    _ = 𝟙 (LINV ≫ BIY) ⊗≫ (LINV ≫ BIY) ◁ Yr ⊗≫ (LINV ≫ BIY) ◁ ETAR ▷ (RUN ≫ LINV ≫ BIY) ⊗≫
          (Wc ▷ (RINV ≫ RUN ≫ LINV ≫ BIY) ≫ 𝟙 Y ◁ Ec) ⊗≫ 𝟙 (LINV ≫ BIY) := by
        rw [hXl]
        bicategory
    _ = 𝟙 (LINV ≫ BIY) ⊗≫ (LINV ≫ BIY) ◁ Yr ⊗≫ (LINV ≫ BIY) ◁ ETAR ▷ (RUN ≫ LINV ≫ BIY) ⊗≫
          ((LINV ≫ BIY ≫ RUN) ◁ Ec ≫ Wc ▷ (LINV ≫ BIY)) ⊗≫ 𝟙 (LINV ≫ BIY) := by
        rw [whisker_exchange Wc Ec]
    _ = 𝟙 (LINV ≫ BIY) ⊗≫ (LINV ≫ BIY) ◁ Yr ⊗≫
          (LINV ≫ BIY) ◁ (ETAR ▷ RUN ≫ (α_ RUN RINV RUN).hom ≫ RUN ◁ EPSR) ▷ (LINV ≫ BIY) ⊗≫
          Wc ▷ (LINV ≫ BIY) ⊗≫ 𝟙 (LINV ≫ BIY) := by
        rw [hEc]
        bicategory
    _ = 𝟙 (LINV ≫ BIY) ⊗≫ (LINV ≫ BIY) ◁ Yr ⊗≫
          (LINV ≫ BIY) ◁ ((λ_ RUN).hom ≫ (ρ_ RUN).inv) ▷ (LINV ≫ BIY) ⊗≫
          Wc ▷ (LINV ≫ BIY) ⊗≫ 𝟙 (LINV ≫ BIY) := by
        rw [F5]
    _ = 𝟙 (LINV ≫ BIY) ⊗≫ (LINV ≫ BIY) ◁ NUYIINV ⊗≫ (LINV ≫ BIY ≫ BYI) ◁ ETAL ▷ BIY ⊗≫
          (LINV ≫ BIY) ◁ (ZETAH ≫ ZETAI) ▷ (LINV ≫ BIY) ⊗≫ LINV ◁ NUIY ▷ (LUN ≫ LINV ≫ BIY) ⊗≫
          EPSL ▷ (LINV ≫ BIY) ⊗≫ 𝟙 (LINV ≫ BIY) := by
        rw [hYr, hWc]
        bicategory
    _ = 𝟙 (LINV ≫ BIY) ⊗≫ (LINV ≫ BIY) ◁ NUYIINV ⊗≫ (LINV ≫ BIY ≫ BYI) ◁ ETAL ▷ BIY ⊗≫
          (LINV ≫ BIY) ◁ 𝟙 (BYI ≫ LUN) ▷ (LINV ≫ BIY) ⊗≫ LINV ◁ NUIY ▷ (LUN ≫ LINV ≫ BIY) ⊗≫
          EPSL ▷ (LINV ≫ BIY) ⊗≫ 𝟙 (LINV ≫ BIY) := by
        rw [Iso.hom_inv_id]
    _ = 𝟙 (LINV ≫ BIY) ⊗≫ (LINV ≫ BIY) ◁ NUYIINV ⊗≫
          LINV ◁ ((BIY ≫ BYI) ◁ (ETAL ▷ BIY) ≫ NUIY ▷ ((LUN ≫ LINV) ≫ BIY)) ⊗≫
          EPSL ▷ (LINV ≫ BIY) ⊗≫ 𝟙 (LINV ≫ BIY) := by
        bicategory
    _ = 𝟙 (LINV ≫ BIY) ⊗≫ (LINV ≫ BIY) ◁ NUYIINV ⊗≫
          LINV ◁ (NUIY ▷ (𝟙 (unitObj B ⊗ Y) ≫ BIY) ≫ 𝟙 (unitObj B ⊗ Y) ◁ (ETAL ▷ BIY)) ⊗≫
          EPSL ▷ (LINV ≫ BIY) ⊗≫ 𝟙 (LINV ≫ BIY) := by
        rw [whisker_exchange NUIY (ETAL ▷ BIY)]
    _ = 𝟙 (LINV ≫ BIY) ⊗≫ LINV ◁ (BIY ◁ NUYIINV ≫ (α_ BIY BYI BIY).inv ≫ NUIY ▷ BIY) ⊗≫
          (LINV ◁ ETAL ⊗≫ EPSL ▷ LINV) ▷ BIY ⊗≫ 𝟙 (LINV ≫ BIY) := by
        bicategory
    _ = 𝟙 (LINV ≫ BIY) ⊗≫ LINV ◁ ((ρ_ BIY).hom ≫ (λ_ BIY).inv) ⊗≫
          ((ρ_ LINV).hom ≫ (λ_ LINV).inv) ▷ BIY ⊗≫ 𝟙 (LINV ≫ BIY) := by
        rw [F4, F6]
    _ = _ := by bicategory

end

end Cattrace.ZigzagBraided
