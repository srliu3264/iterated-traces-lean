import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.Cells
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BraidCells
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxUnit
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ScalarBoxUnitCells
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotComp
import Cattrace.Bicategory.PseudonaturalAdjointEquivalence

/-!
# The swap of two sources behind `R•_I` at a scalar head: the Eckmann–Hilton cell of a scalar and the local square of the upper swap

Two definitions and five theorems, proved (by SHEAF G4 hand N3C, 2026-12-02). Generic cells: `I` is the unit 0-cell, `U_I` its identity
1-cell, `s : I ⟶ I` a scalar, `c : I ⟶ X` and `g : I ⟶ Y` two sources, `b` the braiding (`braid`), `b_{(f, g)}` its pseudonaturality cell
(`braidNat f g`), `R•_I` the inverse right unitor; no shadow datum, no event, no triangle 2-cell of a dual pair. In the declaration
docstrings (s1°) is the first cell of the swap `σ°` of the upper necklaces — insert `b_{I,I}` behind `R•_I` and carry it past the two
sources —, (U°) the unit square `braidUnitRunitInvIso_scalar`, and (B°) the square of `σ°` at a scalar-headed source, proved in
`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.SigmaHead` from `sourceSwap_scalarHead`. At a source `s ⊙ c` the scalar stands in the
FIRST tensor factor before the braiding and in the SECOND behind it.

* `scalarSwapIso s : s ⊗ U_I ≅ U_I ⊗ s` — the Eckmann–Hilton cell of a scalar: the inverse of `braidUnitBetaIso : b_{I,I} ≅ U_{I⊗I}` in
  front, the inverse of `braidNat U_I s`, then `braidUnitBetaIso` behind.
* `scalarSwapIso_lunitNat s` — through `L_I`: `scalarSwapIso s ▷ L_I` followed by `lunitNat s` is `scalarLunitFst s`. Proof: the unit
  square `braidNat_inv_braidUnitLunitIso_scalar` of the braiding at a scalar, one interchange, a cancellation of `braidUnitBetaIso`.
* `scalarSwapIso_scalarRunitSnd s` — through `R_I`: `scalarSwapIso s ▷ R_I` followed by `scalarRunitSnd s` is `runitNat s`. Proof:
  `scalarSwapIso_lunitNat`, one interchange, the unitor comparison `unitorsAgreeIso` cancelling twice.
* `scalarSwapIso_scalarRunitInvSnd s` — the mate, behind `R•_I`: `R•_I ◁ scalarSwapIso s` followed by `scalarRunitInvSnd s` (the bare
  block read as a scalar box in front of `R•_I`, then `Cattrace.ScalarBox.scalarBoxUnit`) is `scalarRunitInvFst s` (the pseudonaturality of `R•` at
  `s`). Proof: `scalarSwapIso_scalarRunitSnd`, the solved modification axiom `rUnit_whiskerRight_runitInvNaturality` of the unit of
  `R ⊣ R•` at `s`, the right triangle identity of `R_I ⊣ R•_I`, two interchanges.
* `braidUnitRunitInvIso_scalar s` — (U°): inserting `b_{I,I}` behind `R•_I` (the inverse of `braidUnitRunitInvIso`), passing it through
  the scalar in the first factor (the inverse of `braidNat U_I s`) and taking the scalar out of the second factor (`scalarRunitInvSnd s`)
  is taking it out of the first factor (`scalarRunitInvFst s`) and then inserting `b_{I,I}`. Proof: `scalarSwapIso_scalarRunitInvSnd`
  and one interchange.
* `sourceSwap c g : R•_I ⊙ (c ⊗ g) ≅ R•_I ⊙ (g ⊗ c) ⊙ b_{Y,X}` — the swap of two sources: the inverse of `braidUnitRunitInvIso`, then the
  inverse of `braidNat g c`.
* **`sourceSwap_scalarHead c g s`** — the local square: `sourceSwap (s ⊙ c) g` followed by the extraction of the scalar from the second
  factor (`sourceHeadSnd g c s`) is the extraction from the first factor (`sourceHeadFst c g s`) followed by `s ◁ sourceSwap c g`.
  Proof: the landed `braidNat_tensorIdCompLeft_hom` (the pseudonaturality of the braiding at a composite in its second slot), two
  interchanges, and `braidUnitRunitInvIso_scalar`.

**The class.** `scalarSwapIso` and the three theorems on it are typed over `BraidedMonoidalBicategoryHexStructWeak`; the unit square,
`sourceSwap` and the local square over `SymmetricMonoidalBicategoryWeak`, the class of `braidUnitRunitInvIso`.

**The landed facts used.** `braidUnitBetaIso` and `braidUnitLunitIso` (`Cattrace.Bicategory.Monoidal.BraidingUnit`);
`braidUnitRunitInvIso` (`Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper`); `braidNat_tensorIdCompLeft_hom`
(`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotComp`); `unitorsAgreeIso_hom` and `unitorsAgreeIso_inv`
(`Cattrace.Bicategory.Monoidal.UnitorsAgree`); `runitInvNaturality` (`Cattrace.Bicategory.Monoidal.NecklaceMoves`); `braidNat`
(`Cattrace.Bicategory.Monoidal.Weak.Braided`). The cells and facts of the route: `braidNat_inv_braidUnitLunitIso_scalar`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BraidCells`); `rUnit_whiskerRight_runitInvNaturality`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxUnit`); `scalarLunitFst` and `scalarRunitSnd`
(`Cattrace.Bicategory.Monoidal.ScalarBoxUnitCells`); `boxOfRunitInv`, `scalarRunitInvFst`, `scalarRunitInvSnd`, `sourceHeadFst` and
`sourceHeadSnd` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.Cells`); `Cattrace.ScalarBox.rUnit`, `Cattrace.ScalarBox.rCounit` and `Cattrace.ScalarBox.scalarBoxUnit`
(`Cattrace.Bicategory.Monoidal.ScalarBox`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory Cattrace.ScalarBox

section Braided

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- The Eckmann–Hilton cell of a scalar: `s ⊗ U_I ≅ U_I ⊗ s` — insert `b_{I,I}` in front (`β_I⁻¹`), pass it through the scalar
(`b_{(U_I, s)}⁻¹`), remove it behind (`β_I`). -/
def scalarSwapIso (s : unitObj B ⟶ unitObj B) :
    s ⊗ₘ 𝟙 (unitObj B) ≅ 𝟙 (unitObj B) ⊗ₘ s :=
  (λ_ (s ⊗ₘ 𝟙 (unitObj B))).symm ≪≫ whiskerRightIso braidUnitBetaIso.symm (s ⊗ₘ 𝟙 (unitObj B)) ≪≫
    (braidNat (𝟙 (unitObj B)) s).symm ≪≫ whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ s) braidUnitBetaIso ≪≫
    ρ_ (𝟙 (unitObj B) ⊗ₘ s)

/-- **The Eckmann–Hilton cell through `L_I`**: `scalarSwapIso s` turns the pseudonaturality of `L` at `s` into
`scalarLunitFst s` (`υ_I`, the pseudonaturality of `R` at `s`, `υ_I⁻¹`). The unit square of `b_{I,I}` at a scalar
(`braidNat_inv_braidUnitLunitIso_scalar`, i.e. `braidUnitU_naturality` at `s`), one interchange, `β_I⁻¹ ≫ β_I = 1`. -/
theorem scalarSwapIso_lunitNat (s : unitObj B ⟶ unitObj B) :
    (scalarSwapIso s).hom ▷ lunit (unitObj B) ≫ (lunitNat s).hom = (scalarLunitFst s).hom := by
  have hU := braidNat_inv_braidUnitLunitIso_scalar (B := B) s
  have hb : (braidUnitLunitIso (B := B)).hom =
      braidUnitBetaIso.hom ▷ lunit (unitObj B) ≫ (λ_ (lunit (unitObj B))).hom := rfl
  have hχ : (scalarSwapIso s).hom =
      (λ_ (s ⊗ₘ 𝟙 (unitObj B))).inv ≫ braidUnitBetaIso.inv ▷ (s ⊗ₘ 𝟙 (unitObj B)) ≫
        (braidNat (𝟙 (unitObj B)) s).inv ≫ (𝟙 (unitObj B) ⊗ₘ s) ◁ braidUnitBetaIso.hom ≫
        (ρ_ (𝟙 (unitObj B) ⊗ₘ s)).hom := rfl
  have hex : braidUnitBetaIso.inv ▷ ((s ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B)) ≫
        braid (unitObj B) (unitObj B) ◁ (scalarLunitFst s).hom =
      𝟙 (unitObj B ⊗ unitObj B) ◁ (scalarLunitFst s).hom ≫
        braidUnitBetaIso.inv ▷ (lunit (unitObj B) ≫ s) := by
    rw [whisker_exchange]
  calc _ = 𝟙 _ ⊗≫ braidUnitBetaIso.inv ▷ (s ⊗ₘ 𝟙 (unitObj B)) ▷ lunit (unitObj B) ⊗≫
          ((braidNat (𝟙 (unitObj B)) s).inv ▷ lunit (unitObj B) ≫ (α_ _ _ _).hom ≫
            (𝟙 (unitObj B) ⊗ₘ s) ◁ braidUnitLunitIso.hom ≫ (lunitNat s).hom) := by
        rw [hχ, hb]
        bicategory
    _ = 𝟙 _ ⊗≫ (braidUnitBetaIso.inv ▷ ((s ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B)) ≫
            braid (unitObj B) (unitObj B) ◁ (scalarLunitFst s).hom) ⊗≫
          braidUnitBetaIso.hom ▷ lunit (unitObj B) ▷ s ⊗≫ 𝟙 _ := by
        rw [hU, hb]
        bicategory
    _ = 𝟙 _ ⊗≫ (scalarLunitFst s).hom ⊗≫
          (braidUnitBetaIso.inv ≫ braidUnitBetaIso.hom) ▷ lunit (unitObj B) ▷ s ⊗≫ 𝟙 _ := by
        rw [hex]
        bicategory
    _ = _ := by
        rw [Iso.inv_hom_id]
        bicategory

/-- **The Eckmann–Hilton cell through `R_I`**: `scalarSwapIso s` turns `scalarRunitSnd s` (`υ_I⁻¹`, the pseudonaturality of `L` at `s`,
`υ_I`) into the pseudonaturality of `R` at `s`. `scalarSwapIso_lunitNat`, one interchange, the two pairs `υ_I⁻¹ ≫ υ_I` cancel. -/
theorem scalarSwapIso_scalarRunitSnd (s : unitObj B ⟶ unitObj B) :
    (scalarSwapIso s).hom ▷ runit (unitObj B) ≫ (scalarRunitSnd s).hom = (runitNat s).hom := by
  have hA := scalarSwapIso_lunitNat (B := B) s
  have hex : (scalarSwapIso s).hom ▷ runit (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ s) ◁ unitorsAgreeIso.inv =
      (s ⊗ₘ 𝟙 (unitObj B)) ◁ unitorsAgreeIso.inv ≫ (scalarSwapIso s).hom ▷ lunit (unitObj B) := by
    rw [whisker_exchange]
  simp only [scalarRunitSnd, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [reassoc_of% hex, reassoc_of% hA]
  simp [scalarLunitFst, -unitorsAgreeIso_hom, -unitorsAgreeIso_inv]

/-- **The Eckmann–Hilton cell behind `R•_I` (the mate)**: `scalarSwapIso s` turns `scalarRunitInvSnd s` — the bare block read as a box
in front of `R•_I` (the unit of `R_I ⊣ R•_I`), then `Cattrace.ScalarBox.scalarBoxUnit` (`scalarRunitSnd s` and the counit) — into
`scalarRunitInvFst s`, the pseudonaturality of `R•` at `s`. One interchange with the unit, `scalarSwapIso_scalarRunitSnd`, the
modification axiom of the unit of `R` at `s` (`rUnit_whiskerRight_runitInvNaturality`), one interchange with the counit, the right
triangle identity of `R_I ⊣ R•_I`. -/
theorem scalarSwapIso_scalarRunitInvSnd (s : unitObj B ⟶ unitObj B) :
    runitInv (unitObj B) ◁ (scalarSwapIso s).hom ≫ (scalarRunitInvSnd s).hom = (scalarRunitInvFst s).hom := by
  have hS : (scalarRunitInvSnd s).hom =
      𝟙 _ ⊗≫ (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ s)) ◁ (rUnit (unitObj B)).hom ⊗≫
        runitInv (unitObj B) ◁ (scalarRunitSnd s).hom ▷ runitInv (unitObj B) ⊗≫
        (rCounit (unitObj B)).hom ▷ (s ≫ runitInv (unitObj B)) ⊗≫ 𝟙 _ := by
    simp only [scalarRunitInvSnd, boxOfRunitInv, scalarBoxUnit, scalarRunitSnd, bicategoricalIsoComp, Iso.trans_hom,
      Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc, Category.id_comp,
      Category.comp_id]
    bicategory
  have hA := scalarSwapIso_scalarRunitSnd (B := B) s
  have hmod := rUnit_whiskerRight_runitInvNaturality (B := B) s
  have hmod' : (s ⊗ₘ 𝟙 (unitObj B)) ◁ (rUnit (unitObj B)).hom ≫ (α_ _ _ _).inv ≫
        (runitNat s).hom ▷ runitInv (unitObj B) =
      (ρ_ _).hom ≫ (λ_ _).inv ≫ ((rUnit (unitObj B)).hom ▷ (s ⊗ₘ 𝟙 (unitObj B)) ≫ (α_ _ _ _).hom ≫
        runit (unitObj B) ◁ (runitInvNaturality s).inv) ≫ (α_ _ _ _).inv := by
    rw [hmod]
    simp
  have htri : runitInv (unitObj B) ◁ (rUnit (unitObj B)).hom ⊗≫ (rCounit (unitObj B)).hom ▷ runitInv (unitObj B) =
      (ρ_ (runitInv (unitObj B))).hom ≫ (λ_ (runitInv (unitObj B))).inv :=
    ((runitEquiv B).app (unitObj B)).right_triangle_hom
  have hex1 : (scalarSwapIso s).hom ▷ 𝟙 (unitObj B ⊗ unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ s) ◁ (rUnit (unitObj B)).hom =
      (s ⊗ₘ 𝟙 (unitObj B)) ◁ (rUnit (unitObj B)).hom ≫
        (scalarSwapIso s).hom ▷ (runit (unitObj B) ≫ runitInv (unitObj B)) := by
    rw [whisker_exchange]
  have hex2 : (runitInv (unitObj B) ≫ runit (unitObj B)) ◁ (runitInvNaturality s).inv ≫
        (rCounit (unitObj B)).hom ▷ (s ≫ runitInv (unitObj B)) =
      (rCounit (unitObj B)).hom ▷ (runitInv (unitObj B) ≫ (s ⊗ₘ 𝟙 (unitObj B))) ≫
        𝟙 (unitObj B) ◁ (runitInvNaturality s).inv := by
    rw [whisker_exchange]
  calc _ = 𝟙 _ ⊗≫ runitInv (unitObj B) ◁ ((scalarSwapIso s).hom ▷ 𝟙 (unitObj B ⊗ unitObj B) ≫
            (𝟙 (unitObj B) ⊗ₘ s) ◁ (rUnit (unitObj B)).hom) ⊗≫
          runitInv (unitObj B) ◁ (scalarRunitSnd s).hom ▷ runitInv (unitObj B) ⊗≫
          (rCounit (unitObj B)).hom ▷ (s ≫ runitInv (unitObj B)) ⊗≫ 𝟙 _ := by
        rw [hS]
        bicategory
    _ = 𝟙 _ ⊗≫ runitInv (unitObj B) ◁ (s ⊗ₘ 𝟙 (unitObj B)) ◁ (rUnit (unitObj B)).hom ⊗≫
          runitInv (unitObj B) ◁ ((scalarSwapIso s).hom ▷ runit (unitObj B) ≫ (scalarRunitSnd s).hom) ▷
            runitInv (unitObj B) ⊗≫
          (rCounit (unitObj B)).hom ▷ (s ≫ runitInv (unitObj B)) ⊗≫ 𝟙 _ := by
        rw [hex1]
        bicategory
    _ = 𝟙 _ ⊗≫ runitInv (unitObj B) ◁ ((s ⊗ₘ 𝟙 (unitObj B)) ◁ (rUnit (unitObj B)).hom ≫ (α_ _ _ _).inv ≫
            (runitNat s).hom ▷ runitInv (unitObj B)) ⊗≫
          (rCounit (unitObj B)).hom ▷ (s ≫ runitInv (unitObj B)) ⊗≫ 𝟙 _ := by
        rw [hA]
        bicategory
    _ = 𝟙 _ ⊗≫ runitInv (unitObj B) ◁ (rUnit (unitObj B)).hom ▷ (s ⊗ₘ 𝟙 (unitObj B)) ⊗≫
          ((runitInv (unitObj B) ≫ runit (unitObj B)) ◁ (runitInvNaturality s).inv ≫
            (rCounit (unitObj B)).hom ▷ (s ≫ runitInv (unitObj B))) ⊗≫ 𝟙 _ := by
        rw [hmod']
        bicategory
    _ = 𝟙 _ ⊗≫ (runitInv (unitObj B) ◁ (rUnit (unitObj B)).hom ⊗≫
            (rCounit (unitObj B)).hom ▷ runitInv (unitObj B)) ▷ (s ⊗ₘ 𝟙 (unitObj B)) ⊗≫
          (runitInvNaturality s).inv := by
        rw [hex2]
        bicategory
    _ = _ := by
        rw [htri]
        simp only [scalarRunitInvFst, Iso.symm_hom]
        bicategory

end Braided

section Symmetric

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(U°), the unit square of `braidUnitRunitInvIso` at a scalar**: inserting `b_{I,I}` behind `R•_I` (`braidUnitRunitInvIso⁻¹`),
passing it through the scalar in the first factor (`b_{(U_I, s)}⁻¹`) and taking the scalar, now in the second factor, out to the left
(`scalarRunitInvSnd s`) is taking it out of the first factor (`scalarRunitInvFst s`) and then inserting `b_{I,I}`. No triangle 2-cell
of a dual pair; `scalarSwapIso_scalarRunitInvSnd` and one interchange. -/
theorem braidUnitRunitInvIso_scalar (s : unitObj B ⟶ unitObj B) :
    braidUnitRunitInvIso.inv ▷ (s ⊗ₘ 𝟙 (unitObj B)) ≫ (α_ _ _ _).hom ≫
        runitInv (unitObj B) ◁ (braidNat (𝟙 (unitObj B)) s).inv ≫ (α_ _ _ _).inv ≫
        (scalarRunitInvSnd s).hom ▷ braid (unitObj B) (unitObj B) =
      (scalarRunitInvFst s).hom ≫ s ◁ braidUnitRunitInvIso.inv ≫ (α_ _ _ _).inv := by
  have hM := scalarSwapIso_scalarRunitInvSnd (B := B) s
  have hb : (braidUnitRunitInvIso (B := B)).inv =
      (ρ_ (runitInv (unitObj B))).inv ≫ runitInv (unitObj B) ◁ braidUnitBetaIso.inv := rfl
  have hχ : (λ_ (s ⊗ₘ 𝟙 (unitObj B))).inv ≫ braidUnitBetaIso.inv ▷ (s ⊗ₘ 𝟙 (unitObj B)) ≫
        (braidNat (𝟙 (unitObj B)) s).inv =
      (scalarSwapIso s).hom ≫ (ρ_ (𝟙 (unitObj B) ⊗ₘ s)).inv ≫ (𝟙 (unitObj B) ⊗ₘ s) ◁ braidUnitBetaIso.inv := by
    simp only [scalarSwapIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc,
      Iso.hom_inv_id_assoc, whiskerLeft_hom_inv, Category.comp_id]
  have hex : (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ s)) ◁ braidUnitBetaIso.inv ≫
        (scalarRunitInvSnd s).hom ▷ braid (unitObj B) (unitObj B) =
      (scalarRunitInvSnd s).hom ▷ 𝟙 (unitObj B ⊗ unitObj B) ≫
        (s ≫ runitInv (unitObj B)) ◁ braidUnitBetaIso.inv := by
    rw [whisker_exchange]
  calc _ = 𝟙 _ ⊗≫ runitInv (unitObj B) ◁ ((λ_ (s ⊗ₘ 𝟙 (unitObj B))).inv ≫
            braidUnitBetaIso.inv ▷ (s ⊗ₘ 𝟙 (unitObj B)) ≫ (braidNat (𝟙 (unitObj B)) s).inv) ⊗≫
          (scalarRunitInvSnd s).hom ▷ braid (unitObj B) (unitObj B) := by
        rw [hb]
        bicategory
    _ = 𝟙 _ ⊗≫ runitInv (unitObj B) ◁ (scalarSwapIso s).hom ⊗≫
          ((runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ s)) ◁ braidUnitBetaIso.inv ≫
            (scalarRunitInvSnd s).hom ▷ braid (unitObj B) (unitObj B)) := by
        rw [hχ]
        bicategory
    _ = 𝟙 _ ⊗≫ (runitInv (unitObj B) ◁ (scalarSwapIso s).hom ≫ (scalarRunitInvSnd s).hom) ⊗≫
          (s ≫ runitInv (unitObj B)) ◁ braidUnitBetaIso.inv := by
        rw [hex]
        bicategory
    _ = _ := by
        rw [hM, hb]
        bicategory

variable {X Y : B}

/-- The swap of two sources behind `R•_I`: `R•_I ≫ (c ⊗ g) ≅ R•_I ≫ (g ⊗ c) ≫ b_{Y,X}` — insert `b_{I,I}` behind `R•_I`
(`braidUnitRunitInvIso⁻¹`) and carry it past the sources (`b_{(g, c)}⁻¹`); the cell `(s1°)` of the swap `σ°`, for arbitrary sources. -/
def sourceSwap (c : unitObj B ⟶ X) (g : unitObj B ⟶ Y) :
    runitInv (unitObj B) ≫ (c ⊗ₘ g) ≅ runitInv (unitObj B) ≫ (g ⊗ₘ c) ≫ braid Y X :=
  whiskerRightIso braidUnitRunitInvIso.symm (c ⊗ₘ g) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (runitInv (unitObj B)) (braidNat g c).symm

/-- **The local square of block (B°)**: the swap of the sources at the source `s ≫ c`, followed by the extraction of the scalar from
the second factor (`sourceHeadSnd`), is the extraction from the first factor (`sourceHeadFst`) followed by the swap at `c`, whiskered by
`s`. The landed `braidNat_tensorIdCompLeft_hom` (its tensorators are those of the two carriers), two interchanges, and the unit square
`braidUnitRunitInvIso_scalar`. -/
theorem sourceSwap_scalarHead (c : unitObj B ⟶ X) (g : unitObj B ⟶ Y) (s : unitObj B ⟶ unitObj B) :
    (sourceSwap (s ≫ c) g).hom ≫ (α_ _ _ _).inv ≫ (sourceHeadSnd g c s).hom ▷ braid Y X =
      (sourceHeadFst c g s).hom ≫ s ◁ (sourceSwap c g).hom ≫ s ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv := by
  have hBN : (braidNat g (s ≫ c)).inv =
      braid (unitObj B) (unitObj B) ◁ (tensorIdCompRight g s c).inv ≫
        (squarePaste (braidNat (𝟙 (unitObj B)) s) (braidNat g c)).inv ≫
        (tensorIdCompLeft g s c).hom ▷ braid Y X := by
    rw [← cancel_epi (braidNat g (s ≫ c)).hom, Iso.hom_inv_id, braidNat_tensorIdCompLeft_hom]
    simp
  have hU := braidUnitRunitInvIso_scalar (B := B) s
  have hx1 : braidUnitRunitInvIso.inv ▷ ((s ≫ c) ⊗ₘ g) ≫
        (runitInv (unitObj B) ≫ braid (unitObj B) (unitObj B)) ◁ (tensorIdCompRight g s c).inv =
      runitInv (unitObj B) ◁ (tensorIdCompRight g s c).inv ≫
        braidUnitRunitInvIso.inv ▷ ((s ⊗ₘ 𝟙 (unitObj B)) ≫ (c ⊗ₘ g)) := by
    rw [whisker_exchange]
  have hx2 : (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ s)) ◁ (braidNat g c).inv ≫
        (scalarRunitInvSnd s).hom ▷ ((g ⊗ₘ c) ≫ braid Y X) =
      (scalarRunitInvSnd s).hom ▷ (braid (unitObj B) (unitObj B) ≫ (c ⊗ₘ g)) ≫
        (s ≫ runitInv (unitObj B)) ◁ (braidNat g c).inv := by
    rw [whisker_exchange]
  simp only [sourceSwap, sourceHeadSnd, sourceHeadFst, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [hBN]
  simp only [squarePaste, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc,
    whiskerLeft_comp]
  calc _ = 𝟙 _ ⊗≫ (braidUnitRunitInvIso.inv ▷ ((s ≫ c) ⊗ₘ g) ≫
            (runitInv (unitObj B) ≫ braid (unitObj B) (unitObj B)) ◁ (tensorIdCompRight g s c).inv) ⊗≫
          runitInv (unitObj B) ◁ (braidNat (𝟙 (unitObj B)) s).inv ▷ (c ⊗ₘ g) ⊗≫
          runitInv (unitObj B) ◁ (𝟙 (unitObj B) ⊗ₘ s) ◁ (braidNat g c).inv ⊗≫
          runitInv (unitObj B) ◁ ((tensorIdCompLeft g s c).hom ≫ (tensorIdCompLeft g s c).inv) ▷ braid Y X ⊗≫
          (scalarRunitInvSnd s).hom ▷ (g ⊗ₘ c) ▷ braid Y X ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ runitInv (unitObj B) ◁ (tensorIdCompRight g s c).inv ⊗≫
          braidUnitRunitInvIso.inv ▷ (s ⊗ₘ 𝟙 (unitObj B)) ▷ (c ⊗ₘ g) ⊗≫
          runitInv (unitObj B) ◁ (braidNat (𝟙 (unitObj B)) s).inv ▷ (c ⊗ₘ g) ⊗≫
          ((runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ s)) ◁ (braidNat g c).inv ≫
            (scalarRunitInvSnd s).hom ▷ ((g ⊗ₘ c) ≫ braid Y X)) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id (tensorIdCompLeft g s c), hx1]
        bicategory
    _ = 𝟙 _ ⊗≫ runitInv (unitObj B) ◁ (tensorIdCompRight g s c).inv ⊗≫
          (braidUnitRunitInvIso.inv ▷ (s ⊗ₘ 𝟙 (unitObj B)) ≫ (α_ _ _ _).hom ≫
            runitInv (unitObj B) ◁ (braidNat (𝟙 (unitObj B)) s).inv ≫ (α_ _ _ _).inv ≫
            (scalarRunitInvSnd s).hom ▷ braid (unitObj B) (unitObj B)) ▷ (c ⊗ₘ g) ⊗≫
          (s ≫ runitInv (unitObj B)) ◁ (braidNat g c).inv ⊗≫ 𝟙 _ := by
        rw [hx2]
        bicategory
    _ = 𝟙 _ ⊗≫ runitInv (unitObj B) ◁ (tensorIdCompRight g s c).inv ⊗≫
          ((scalarRunitInvFst s).hom ≫ s ◁ braidUnitRunitInvIso.inv ≫ (α_ _ _ _).inv) ▷ (c ⊗ₘ g) ⊗≫
          (s ≫ runitInv (unitObj B)) ◁ (braidNat g c).inv ⊗≫ 𝟙 _ := by
        rw [hU]
    _ = _ := by
        bicategory

end Symmetric

end Cattrace.BraidedMonoidalBicategory
