import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ScalarBoxUnitCells
import Cattrace.Bicategory.Monoidal.ModificationAxioms
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.PseudonaturalAdjointEquivalence

/-!
# The unit squares of the scalar box: a bare scalar block next to `R` read as a box behind it

The module `Cattrace.Bicategory.Monoidal.ScalarBox` carries a scalar `s : I ⟶ I` at a 0-cell `X` as the BOX
`[s] = scalarBox s = R•_X ≫ ((U_X ⊗ s) ≫ R_X)` (`R_X = runit X`, `R•_X = runitInv X`, `U_X = 𝟙 X`); a word that already holds `R_X`
carries the BARE block `U_X ⊗ s` in front of it. This module defines the 2-isomorphism between the two readings and proves its two
squares with the cells `scalarBoxNat`, `scalarBoxUnit` of that module. Typed over `[MonoidalBicategoryWeak B]`, in the namespace
`Cattrace.MonoidalBicategory` (typed and proved by SHEAF G4 hand N3, 2026-12-02).

* `boxOfRunit X s : (U_X ⊗ s) ≫ R_X ≅ R_X ≫ [s]` — the unit `rUnit X : 𝟙 ≅ R_X ≫ R•_X` of the adjoint equivalence `R ⊣ R•` at `X`
  (the cell `rUnit` of `Cattrace.Bicategory.Monoidal.ScalarBox`), whiskered by `(U_X ⊗ s) ≫ R_X`, between a left unitor and an
  associator.
* `rUnit_whiskerRight_runitInvNaturality f` — the modification axiom of the unit of `R` at a 1-cell `f : X ⟶ Y`, solved for the passage
  of `rUnit X` past `f ⊗ U_I`; from the landed `runitUnit_isModif` (`Cattrace.Bicategory.Monoidal.ModificationAxioms`).
* `boxOfRunit_scalarBoxNat f s` — the unit square of the scalar box at a 1-cell (called (U1) in the docstrings of this family of
  modules): reading the bare block as a box behind `R_X` and passing `f` as a box (`scalarBoxNat f s`) equals passing `f` as a bare
  block — the inverse of `runitNat f`, the interchange `blockInterchange f s` (`Cattrace.Bicategory.Monoidal.ShadowRearrangement`), the
  box behind `R_Y`, `runitNat f`. Proof: the lemma above and one interchange.
* `boxOfRunit_scalarBoxUnit s` — the unit square of the scalar box at the unit 0-cell (called (U3)): `boxOfRunit I s` followed by
  `scalarBoxUnit s : [s] ≅ s` under `R_I` is `scalarRunitSnd s : (U_I ⊗ s) ≫ R_I ≅ R_I ≫ s` (the cell of
  `Cattrace.Bicategory.Monoidal.ScalarBoxUnitCells`). Proof: the left triangle identity of the adjoint equivalence `R_I ⊣ R•_I` and one
  interchange.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.ScalarBox

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The bare scalar block next to `R_X` read as a scalar box behind it: `(U_X ⊗ s) ≫ R_X ≅ R_X ≫ [s]`, by the unit of `R ⊣ R•` at `X`. -/
def boxOfRunit (X : B) (s : unitObj B ⟶ unitObj B) :
    (𝟙 X ⊗ₘ s) ≫ runit X ≅ runit X ≫ scalarBox s :=
  (λ_ _).symm ≪≫ whiskerRightIso (rUnit X) ((𝟙 X ⊗ₘ s) ≫ runit X) ≪≫ α_ _ _ _

/-- The modification axiom of the unit of `R` at `f`, solved for the passage of `η_X` past `f ⊗ U`. -/
theorem rUnit_whiskerRight_runitInvNaturality {X Y : B} (f : X ⟶ Y) :
    (rUnit X).hom ▷ (f ⊗ₘ 𝟙 (unitObj B)) ≫ (α_ _ _ _).hom ≫ runit X ◁ (runitInvNaturality f).inv =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ (f ⊗ₘ 𝟙 (unitObj B)) ◁ (rUnit Y).hom ≫ (α_ _ _ _).inv ≫
        (runitNat f).hom ▷ runitInv Y ≫ (α_ _ _ _).hom := by
  have h : (f ⊗ₘ 𝟙 (unitObj B)) ◁ (rUnit Y).hom ≫ (α_ _ _ _).inv ≫ (runitNat f).hom ▷ runitInv Y ≫ (α_ _ _ _).hom ≫
        runit X ◁ (runitInvNaturality f).hom ≫ (α_ _ _ _).inv =
      ((ρ_ _).hom ≫ (λ_ _).inv) ≫ (rUnit X).hom ▷ (f ⊗ₘ 𝟙 (unitObj B)) := runitUnit_isModif f
  have h' : (rUnit X).hom ▷ (f ⊗ₘ 𝟙 (unitObj B)) =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ (f ⊗ₘ 𝟙 (unitObj B)) ◁ (rUnit Y).hom ≫ (α_ _ _ _).inv ≫
        (runitNat f).hom ▷ runitInv Y ≫ (α_ _ _ _).hom ≫ runit X ◁ (runitInvNaturality f).hom ≫
        (α_ _ _ _).inv := by
    rw [h]; simp
  rw [h']
  simp

/-- **(U1), the unit square of the scalar box at a 1-cell**: reading the bare block as a box behind `R_X` and passing `f` as a box
(`Cattrace.ScalarBox.scalarBoxNat f s`) is passing `f` as a bare block — `R_f⁻¹`, the interchange of `f` and `s`, the box behind `R_Y`, `R_f`. -/
theorem boxOfRunit_scalarBoxNat {X Y : B} (f : X ⟶ Y) (s : unitObj B ⟶ unitObj B) :
    (boxOfRunit X s).hom ▷ f ≫ (α_ (runit X) (scalarBox s) f).hom ≫ runit X ◁ (scalarBoxNat f s).hom =
      (α_ (𝟙 X ⊗ₘ s) (runit X) f).hom ≫ (𝟙 X ⊗ₘ s) ◁ (runitNat f).inv ≫ (α_ _ _ _).inv ≫
        (blockInterchange f s).hom ▷ runit Y ≫ (α_ _ _ _).hom ≫ (f ⊗ₘ 𝟙 (unitObj B)) ◁ (boxOfRunit Y s).hom ≫
        (α_ _ _ _).inv ≫ (runitNat f).hom ▷ scalarBox s ≫ (α_ _ _ _).hom := by
  have hmod := rUnit_whiskerRight_runitInvNaturality f
  have hex : (rUnit X).hom ▷ ((𝟙 X ⊗ₘ s) ≫ (runit X ≫ f)) ≫ (runit X ≫ runitInv X) ◁
        ((𝟙 X ⊗ₘ s) ◁ (runitNat f).inv ≫ (α_ (𝟙 X ⊗ₘ s) (f ⊗ₘ 𝟙 (unitObj B)) (runit Y)).inv ≫
          (blockInterchange f s).hom ▷ runit Y ≫ (α_ (f ⊗ₘ 𝟙 (unitObj B)) (𝟙 Y ⊗ₘ s) (runit Y)).hom) =
      𝟙 (X ⊗ unitObj B) ◁ ((𝟙 X ⊗ₘ s) ◁ (runitNat f).inv ≫ (α_ (𝟙 X ⊗ₘ s) (f ⊗ₘ 𝟙 (unitObj B)) (runit Y)).inv ≫
          (blockInterchange f s).hom ▷ runit Y ≫ (α_ (f ⊗ₘ 𝟙 (unitObj B)) (𝟙 Y ⊗ₘ s) (runit Y)).hom) ≫
        (rUnit X).hom ▷ ((f ⊗ₘ 𝟙 (unitObj B)) ≫ ((𝟙 Y ⊗ₘ s) ≫ runit Y)) := by
    rw [← whisker_exchange]
  simp only [boxOfRunit, scalarBoxNat, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.assoc, Category.id_comp, Category.comp_id]
  calc _ = 𝟙 _ ⊗≫ ((rUnit X).hom ▷ ((𝟙 X ⊗ₘ s) ≫ (runit X ≫ f)) ≫ (runit X ≫ runitInv X) ◁
            ((𝟙 X ⊗ₘ s) ◁ (runitNat f).inv ≫ (α_ (𝟙 X ⊗ₘ s) (f ⊗ₘ 𝟙 (unitObj B)) (runit Y)).inv ≫
              (blockInterchange f s).hom ▷ runit Y ≫ (α_ (f ⊗ₘ 𝟙 (unitObj B)) (𝟙 Y ⊗ₘ s) (runit Y)).hom)) ⊗≫
          runit X ◁ (runitInvNaturality f).inv ▷ ((𝟙 Y ⊗ₘ s) ≫ runit Y) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((𝟙 X ⊗ₘ s) ◁ (runitNat f).inv ≫ (α_ (𝟙 X ⊗ₘ s) (f ⊗ₘ 𝟙 (unitObj B)) (runit Y)).inv ≫
            (blockInterchange f s).hom ▷ runit Y ≫ (α_ (f ⊗ₘ 𝟙 (unitObj B)) (𝟙 Y ⊗ₘ s) (runit Y)).hom) ⊗≫
          ((rUnit X).hom ▷ (f ⊗ₘ 𝟙 (unitObj B)) ≫ (α_ _ _ _).hom ≫ runit X ◁ (runitInvNaturality f).inv) ▷
            ((𝟙 Y ⊗ₘ s) ≫ runit Y) ⊗≫ 𝟙 _ := by
        rw [hex]
        bicategory
    _ = _ := by
        rw [hmod]
        bicategory

/-- **(U3), the unit square of the scalar box at the unit 0-cell**: reading the bare block as a box behind `R_I` and ending the box by
`Cattrace.ScalarBox.scalarBoxUnit` is `scalarRunitSnd s : (U_I ⊗ s) ≫ R_I ≅ R_I ≫ s` — the left triangle identity of `R_I ⊣ R•_I`. -/
theorem boxOfRunit_scalarBoxUnit (s : unitObj B ⟶ unitObj B) :
    (boxOfRunit (unitObj B) s).hom ≫ runit (unitObj B) ◁ (scalarBoxUnit s).hom = (scalarRunitSnd s).hom := by
  have htri : (rUnit (unitObj B)).hom ▷ runit (unitObj B) ⊗≫ runit (unitObj B) ◁ (rCounit (unitObj B)).hom =
      (λ_ (runit (unitObj B))).hom ≫ (ρ_ (runit (unitObj B))).inv :=
    ((runitEquiv B).app (unitObj B)).left_triangle_hom
  have hex : (rUnit (unitObj B)).hom ▷ ((𝟙 (unitObj B) ⊗ₘ s) ≫ runit (unitObj B)) ≫
        (runit (unitObj B) ≫ runitInv (unitObj B)) ◁ (scalarRunitSnd s).hom =
      𝟙 (unitObj B ⊗ unitObj B) ◁ (scalarRunitSnd s).hom ≫
        (rUnit (unitObj B)).hom ▷ (runit (unitObj B) ≫ s) := by
    rw [← whisker_exchange]
  calc _ = 𝟙 _ ⊗≫ ((rUnit (unitObj B)).hom ▷ ((𝟙 (unitObj B) ⊗ₘ s) ≫ runit (unitObj B)) ≫
            (runit (unitObj B) ≫ runitInv (unitObj B)) ◁ (scalarRunitSnd s).hom) ⊗≫
          runit (unitObj B) ◁ (rCounit (unitObj B)).hom ▷ s ⊗≫ 𝟙 _ := by
        simp only [boxOfRunit, scalarBoxUnit, scalarRunitSnd, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
          whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc, Category.id_comp, Category.comp_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (scalarRunitSnd s).hom ⊗≫
          ((rUnit (unitObj B)).hom ▷ runit (unitObj B) ⊗≫ runit (unitObj B) ◁ (rCounit (unitObj B)).hom) ▷ s ⊗≫ 𝟙 _ := by
        rw [hex]
        bicategory
    _ = _ := by
        rw [htri]
        bicategory

end Cattrace.MonoidalBicategory
