import Cattrace.Bicategory.Monoidal.ZigzagBraided.SnkRegions
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Gen
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk

/-!
# The source pass of the comparison of the two forms of ζ, from the unit fact: `zbSrcGenEqSnk_of_unitRight`

Two theorems, proved, no `sorry` (proved by SHEAF G4 hand UC, 2026-12-02), in the namespace `Cattrace.ZigzagBraided`, over a symmetric weak monoidal bicategory: a 0-cell
`Y` and a raw source `c : I ⟶ Z` (an arbitrary 1-cell; no triangle 2-cell enters). Notation: `I` is the unit 0-cell, `U_Y` the identity 1-cell of `Y`,
`b` the braiding and `b_{(f,g)} = braidNat f g` its pseudonaturality cell, `ν` the syllepsis, `a`, `a•` the associator and its adjoint inverse, `L`,
`R` the unitors and `L•`, `R•` their adjoint inverses, `⊙` composition in diagrammatic order.

**The letters (ZA), (UR).** They are the names that the statement module (`Cattrace.Bicategory.Monoidal.ZigzagBraided.SnkRegions`) gives
the propositions `ZbSrcGenEqSnk Y c` — the source pass of the comparison (ζ-snk) of ζ built through the source with ζ built through the sink — and
`SyllepsisUnitRight Y` — the syllepsis at the unit in the second slot: `R•_Y ≅ L•_Y ⊙ b_{I,Y}` is `ν_{Y,I}⁻¹` followed by `R•_Y ⊙ b_{Y,I} ≅ L•_Y`. The
declaration docstring below uses them.

* `syllepsis_unit_inv_whiskerRight_eq Y c` — the modification axiom of the syllepsis at the 1-cell `(U_Y, c)` (`syllepsis_naturality (𝟙 Y) c`, with
  `syllepsisSrcNat` of `Cattrace.Bicategory.Monoidal.Weak.Sylleptic` and `compNat` of `Cattrace.Bicategory.Monoidal.Struct` unfolded) solved for
  `ν_{Y,I}⁻¹ ▷ (U_Y ⊗ c)`: it is `(U_Y ⊗ c) ◁ ν_{Y,Z}⁻¹` followed by the two pseudonaturality cells `b_{(U_Y, c)}` and `b_{(c, U_Y)}`, with unitors
  and associators between.
* `zbSrcGenEqSnk_of_unitRight Y c h : ZbSrcGenEqSnk Y c`, for `h : SyllepsisUnitRight Y` — (ZA) from (UR): `zbSrcGen Y c`
  (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Gen`) is `ν_{Y,Z}⁻¹` behind `R•_Y ⊙ (U_Y ⊗ c)` followed by `zbSrcSnk Y c`
  (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk`) in front of `b_{Z,Y}`. Proof: both cells are unfolded and `h` is rewritten into the
  left side; `ν_{Y,I}⁻¹ ▷ (U_Y ⊗ c)` is rewritten by the first theorem; one interchange (`whisker_exchange`) moves `braidUnitInvZeta Y`
  (`Cattrace.Bicategory.Monoidal.NecklaceMoves`) past `b_{(c, U_Y)}⁻¹`; the pair `b_{(c, U_Y)} ; b_{(c, U_Y)}⁻¹` cancels; coherence.

The module is the mirror of the sink pass, `Cattrace.Bicategory.Monoidal.ZigzagBraided.SnkSink`. The hypothesis (UR) is proved in
`Cattrace.Bicategory.Monoidal.Weak.SyllepsisUnitRight` (`syllepsisUnitRight`).

**The class.** The two theorems bind `SymmetricMonoidalBicategoryWeak B`. The proofs use the modification axiom of the syllepsis and the hypothesis,
and nothing else of the classes.

**Source.** No document states them; the propositions are those of the statement module, unchanged.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ZigzagBraided

open Cattrace Cattrace.MonoidalBicategory Cattrace.BraidedMonoidalBicategory Cattrace.SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The modification axiom of the syllepsis at the 1-cell `(U_Y, c)`, `c : I ⟶ Z`, solved for `ν_{Y,I}⁻¹ ▷ (U_Y ⊗ c)`: it is
`(U_Y ⊗ c) ◁ ν_{Y,Z}⁻¹` followed by the two pseudonaturality cells of the braiding. -/
theorem syllepsis_unit_inv_whiskerRight_eq {Z : B} (Y : B) (c : unitObj B ⟶ Z) :
    (syllepsis Y (unitObj B)).inv ▷ (𝟙 Y ⊗ₘ c) =
      (λ_ (𝟙 Y ⊗ₘ c)).hom ≫ (ρ_ (𝟙 Y ⊗ₘ c)).inv ≫ (𝟙 Y ⊗ₘ c) ◁ (syllepsis Y Z).inv ≫
        (α_ (𝟙 Y ⊗ₘ c) (braid Y Z) (braid Z Y)).inv ≫ (braidNat (𝟙 Y) c).hom ▷ braid Z Y ≫
        (α_ (braid Y (unitObj B)) (c ⊗ₘ 𝟙 Y) (braid Z Y)).hom ≫ braid Y (unitObj B) ◁ (braidNat c (𝟙 Y)).hom ≫
        (α_ (braid Y (unitObj B)) (braid (unitObj B) Y) (𝟙 Y ⊗ₘ c)).inv := by
  have hN := SyllepticMonoidalBicategoryStructWeak.syllepsis_naturality (𝟙 Y) c
  simp only [syllepsisSrcNat, compNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc] at hN
  rw [← cancel_mono ((syllepsis Y (unitObj B)).hom ▷ (𝟙 Y ⊗ₘ c)), inv_hom_whiskerRight]
  simp only [Category.assoc]
  rw [← hN]
  simp only [whiskerLeft_inv_hom_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]

/-- **(ZA), the source pass, from (UR)**: `zbSrcGen Y c` is `ν_{Y,Z}⁻¹` behind the source followed by `zbSrcSnk Y c`. -/
theorem zbSrcGenEqSnk_of_unitRight {Z : B} (Y : B) (c : unitObj B ⟶ Z) (h : SyllepsisUnitRight Y) :
    ZbSrcGenEqSnk Y c := by
  unfold ZbSrcGenEqSnk zbSrcGen zbSrcSnk
  unfold SyllepsisUnitRight at h
  rw [h]
  apply Iso.ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 (runitInv Y ≫ (𝟙 Y ⊗ₘ c)) ⊗≫ runitInv Y ◁ ((syllepsis Y (unitObj B)).inv ▷ (𝟙 Y ⊗ₘ c)) ⊗≫
            ((braidUnitInvZeta Y).hom ▷ (braid (unitObj B) Y ≫ (𝟙 Y ⊗ₘ c)) ≫
              lunitInv Y ◁ (braidNat c (𝟙 Y)).inv) ⊗≫ 𝟙 (lunitInv Y ≫ (c ⊗ₘ 𝟙 Y) ≫ braid Z Y) := by
        bicategory
    _ = 𝟙 (runitInv Y ≫ (𝟙 Y ⊗ₘ c)) ⊗≫
            runitInv Y ◁ ((λ_ (𝟙 Y ⊗ₘ c)).hom ≫ (ρ_ (𝟙 Y ⊗ₘ c)).inv ≫ (𝟙 Y ⊗ₘ c) ◁ (syllepsis Y Z).inv ≫
              (α_ (𝟙 Y ⊗ₘ c) (braid Y Z) (braid Z Y)).inv ≫ (braidNat (𝟙 Y) c).hom ▷ braid Z Y ≫
              (α_ (braid Y (unitObj B)) (c ⊗ₘ 𝟙 Y) (braid Z Y)).hom ≫ braid Y (unitObj B) ◁ (braidNat c (𝟙 Y)).hom ≫
              (α_ (braid Y (unitObj B)) (braid (unitObj B) Y) (𝟙 Y ⊗ₘ c)).inv) ⊗≫
            ((runitInv Y ≫ braid Y (unitObj B)) ◁ (braidNat c (𝟙 Y)).inv ≫
              (braidUnitInvZeta Y).hom ▷ ((c ⊗ₘ 𝟙 Y) ≫ braid Z Y)) ⊗≫ 𝟙 (lunitInv Y ≫ (c ⊗ₘ 𝟙 Y) ≫ braid Z Y) := by
        rw [syllepsis_unit_inv_whiskerRight_eq, ← whisker_exchange (braidUnitInvZeta Y).hom (braidNat c (𝟙 Y)).inv]
    _ = 𝟙 (runitInv Y ≫ (𝟙 Y ⊗ₘ c)) ⊗≫ (runitInv Y ≫ (𝟙 Y ⊗ₘ c)) ◁ (syllepsis Y Z).inv ⊗≫
            runitInv Y ◁ (braidNat (𝟙 Y) c).hom ▷ braid Z Y ⊗≫
            (runitInv Y ≫ braid Y (unitObj B)) ◁ ((braidNat c (𝟙 Y)).hom ≫ (braidNat c (𝟙 Y)).inv) ⊗≫
            (braidUnitInvZeta Y).hom ▷ ((c ⊗ₘ 𝟙 Y) ≫ braid Z Y) ⊗≫ 𝟙 (lunitInv Y ≫ (c ⊗ₘ 𝟙 Y) ≫ braid Z Y) := by
        bicategory
    _ = 𝟙 (runitInv Y ≫ (𝟙 Y ⊗ₘ c)) ⊗≫ (runitInv Y ≫ (𝟙 Y ⊗ₘ c)) ◁ (syllepsis Y Z).inv ⊗≫
            runitInv Y ◁ (braidNat (𝟙 Y) c).hom ▷ braid Z Y ⊗≫
            (runitInv Y ≫ braid Y (unitObj B)) ◁ 𝟙 ((c ⊗ₘ 𝟙 Y) ≫ braid Z Y) ⊗≫
            (braidUnitInvZeta Y).hom ▷ ((c ⊗ₘ 𝟙 Y) ≫ braid Z Y) ⊗≫ 𝟙 (lunitInv Y ≫ (c ⊗ₘ 𝟙 Y) ≫ braid Z Y) := by
        rw [Iso.hom_inv_id]
    _ = _ := by bicategory

end Cattrace.ZigzagBraided
