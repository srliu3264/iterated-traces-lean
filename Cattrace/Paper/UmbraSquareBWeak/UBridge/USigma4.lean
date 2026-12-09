import Cattrace.Paper.UmbraSquareBWeak.UBridge.Necklace
import Cattrace.Paper.UmbraSquareBWeak.UBridge.USigmaAbstract
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e5a
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockCastsMap2
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement

/-!
# (σ4): the tail square of the swap square (A-σ) — the last mirror swap cell against the last lower swap cell, through the merged sinks

One theorem, proved, no `sorry` (proved by SHEAF G4 hand UD, 2026-12-02): `ShadowEventsUpper.sigma4Square dR dS`. Raw sink events
`e_R = dR.ev`, `e_S = dS.ev` (arbitrary 1-cells): no datum, no triangle 2-cell.

## In words

`I` is the unit 0-cell, `b` the braiding, `L_I`, `R_I` the unitors at `I`; `R' = dR.dual`, `S' = dS.dual`; `ê_R = b_{R',R} ⊙ e_R`,
`ê_S = b_{S',S} ⊙ e_S` are the braided sinks (the sinks of `dR.braided`, `dS.braided`). (A-σ) is the proposition
`ShadowEventsUpper.SigmaSquare` of `Cattrace.Paper.UmbraSquareBWeak.UBridge.Necklace`: the mirror swap is the lower swap at the
braided events with the data exchanged, between two necklace bridges; (σ4) is its local square at the last swap cells, the mirror
of (σ1) at the sinks. The theorem is an equation between two 2-isomorphisms

`b_{R'⊗R,S'⊗S} ⊙ (b_{S',S} ⊗ b_{R',R}) ⊙ (e_S ⊗ e_R) ⊙ R_I  ≅  (ê_R ⊗ ê_S) ⊙ L_I`:

* the mirror side: the inverse of the pseudonaturality square of `b` at `(b_{R',R}, b_{S',S})` before the sinks; `s4Mirror dR dS`
  behind the pair braidings; the merge `neckSnk dS dR` of the pair braidings into the sinks; then `R_I ≅ L_I` (the inverse of
  `unitorsAgreeIso`);
* the lower side: the merge `neckSnk dR dS` behind the block braiding; `R_I ≅ L_I`; then `ŝ4 = ShadowEvents.s4 dS.braided dR.braided`.

## The class and the proof

The theorem binds `SymmetricMonoidalBicategoryWeak`, the class its cells are typed over. The landed composition axiom of the
braiding `braidNat_comp_conj_weak` (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e5a`), at the identities of
the braided sinks (with `xtb_map₂Iso_prod_refl_refl`, `Cattrace.Bicategory.Monoidal.ShadowThreeBlockCastsMap2`), splits the square of
`b` at `(ê_R, ê_S)` into the square at `(b_{R',R}, b_{S',S})` and the square at `(e_R, e_S)`, between the two tensorators `neckSnk`.
`s4Mirror dR dS` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Upper`) and `ShadowEvents.s4` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`)
are unfolded, with `braidUnitRunitIso` (`Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper`) and `braidUnitLunitIso`
(`Cattrace.Bicategory.Monoidal.BraidingUnit`), into the inverse of a square of `b` at a pair of sinks and the cell
`braidUnitBetaIso : b_{I,I} ≅ 𝟙` (`Cattrace.Bicategory.Monoidal.BraidingUnit`) removed, whiskered; so `R_I ≅ L_I` passes them by the
interchange law. The pasting is `Cattrace.USigmaAbstract.sigma4_abs` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.USigmaAbstract`: any
bicategory). `neckSnk` is of `Cattrace.Paper.UmbraSquareBWeak.UBridge.Necklace`, `unitorsAgreeIso` of
`Cattrace.Bicategory.Monoidal.UnitorsAgree`, `squarePaste` of `Cattrace.Bicategory.Monoidal.SlotRemovalSteps`.

## Where it stands

One of the three local squares (σ1), (σ2), (σ4) from which `Cattrace.Paper.UmbraSquareBWeak.UBridge.USigmaSquare` assembles (A-σ)
in the bridge (U) of G4's direct route for the weak big square.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S)

/-- **(σ4)**: the tail square — the connecting slide, `s4Mirror`, the merge `neckSnk dS dR` and `R_I ≅ L_I` against the merge
`neckSnk dR dS`, `R_I ≅ L_I` and `ŝ4`. Raw events, no triangle 2-cell. -/
theorem sigma4Square :
    (Iso.refl _ ≪⊗≫
        whiskerRightIso (braidNat (braid dR.dual R) (braid dS.dual S)).symm ((dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≪⊗≫
        whiskerLeftIso (braid dR.dual R ⊗ₘ braid dS.dual S) (s4Mirror dR dS) ≪⊗≫
        whiskerRightIso (neckSnk dS dR) (runit (unitObj B)) ≪⊗≫
        whiskerLeftIso (dR.braided.ev ⊗ₘ dS.braided.ev) (unitorsAgreeIso (B := B)).symm ≪⊗≫ Iso.refl _ :
      braid (dR.dual ⊗ R) (dS.dual ⊗ S) ≫ (braid dS.dual S ⊗ₘ braid dR.dual R) ≫ (dS.ev ⊗ₘ dR.ev) ≫
          runit (unitObj B) ≅
        (dR.braided.ev ⊗ₘ dS.braided.ev) ≫ lunit (unitObj B)) =
      Iso.refl _ ≪⊗≫
        whiskerLeftIso (braid (dR.dual ⊗ R) (dS.dual ⊗ S)) (whiskerRightIso (neckSnk dR dS) (runit (unitObj B))) ≪⊗≫
        whiskerLeftIso (braid (dR.dual ⊗ R) (dS.dual ⊗ S) ≫ (dS.braided.ev ⊗ₘ dR.braided.ev))
          (unitorsAgreeIso (B := B)).symm ≪⊗≫
        ShadowEvents.s4 dS.braided dR.braided ≪⊗≫ Iso.refl _ := by
  have key := Cattrace.USigmaAbstract.sigma4_abs (braidUnitBetaIso (B := B)) (unitorsAgreeIso (B := B))
    (braidNat (braid dR.dual R) (braid dS.dual S)) (braidNat dR.ev dS.ev) (braidNat dR.braided.ev dS.braided.ev)
    (neckSnk dR dS) (neckSnk dS dR) (s4Mirror dR dS) (ShadowEvents.s4 dS.braided dR.braided)
    (by
      simp only [s4Mirror, braidUnitRunitIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
      bicategory)
    (by
      simp only [ShadowEvents.s4, braidUnitLunitIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
        whiskerRightIso_hom]
      bicategory)
    (by
      have h : braidNat dR.braided.ev dS.braided.ev = _ :=
        braidNat_comp_conj_weak (Iso.refl (braid dR.dual R ≫ dR.ev)) (Iso.refl (braid dS.dual S ≫ dS.ev))
      rw [h, xtb_map₂Iso_prod_refl_refl, xtb_map₂Iso_prod_refl_refl]
      simp only [neckSnk, squarePaste, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, Iso.refl_inv,
        Iso.refl_hom, whiskerRightIso_inv, whiskerLeftIso_inv]
      bicategory)
  apply Iso.ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine Eq.trans ?_ (key.trans ?_) <;> bicategory

end ShadowEventsUpper

end Cattrace
