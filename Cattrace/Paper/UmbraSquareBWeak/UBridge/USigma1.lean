import Cattrace.Paper.UmbraSquareBWeak.UBridge.Necklace
import Cattrace.Paper.UmbraSquareBWeak.UBridge.USigmaAbstract
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e5a
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockCastsMap2
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.CoherentDualPair
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement

/-!
# (σ1): the head square of the swap square (A-σ) — the first mirror swap cell against the first lower swap cell, through the merged sources

One theorem, proved, no `sorry` (proved by SHEAF G4 hand UD, 2026-12-02): `ShadowEventsUpper.sigma1Square dR dS`. Raw source events
`c_R = dR.coev`, `c_S = dS.coev` (arbitrary 1-cells): no datum, no triangle 2-cell.

## In words

`I` is the unit 0-cell, `b` the braiding, `L•_I`, `R•_I` the adjoint inverses of the unitors at `I`; `R' = dR.dual`, `S' = dS.dual`;
`ĉ_R = c_R ⊙ b_{R',R}`, `ĉ_S = c_S ⊙ b_{S',S}` are the braided sources (the sources of `dR.braided`, `dS.braided`). (A-σ) is the
proposition `ShadowEventsUpper.SigmaSquare` of `Cattrace.Paper.UmbraSquareBWeak.UBridge.Necklace`: the mirror swap is the lower
swap at the braided events with the data exchanged, between two necklace bridges; (σ1) is its local square at the first swap cells.
The theorem is an equation between two 2-isomorphisms

`R•_I ⊙ (c_R ⊗ c_S) ⊙ (b_{R',R} ⊗ b_{S',S})  ≅  L•_I ⊙ (ĉ_S ⊗ ĉ_R) ⊙ b_{S⊗S',R⊗R'}`:

* the mirror side: `s1Mirror dR dS` before the pair braidings; the inverse of the pseudonaturality square of `b` at
  `(b_{S',S}, b_{R',R})` behind `R•_I ⊙ (c_S ⊗ c_R)`; the merge `neckSrc dS dR` of the pair braidings into the sources; then
  `R•_I ≅ L•_I` (the inverse of `Swallowtail.lunitInvIsoRunitInv`);
* the lower side: the merge `neckSrc dR dS` behind `R•_I`; `R•_I ≅ L•_I`; then `ŝ1 = ShadowEvents.s1 dS.braided dR.braided`.

## The class and the proof

The theorem binds `SymmetricMonoidalBicategoryWeak`, the class its cells are typed over. The landed composition axiom of the
braiding `braidNat_comp_conj_weak` (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e5a`), at the identities of
the braided sources (with `xtb_map₂Iso_prod_refl_refl`, `Cattrace.Bicategory.Monoidal.ShadowThreeBlockCastsMap2`), splits the square
of `b` at `(ĉ_S, ĉ_R)` into the square at `(c_S, c_R)` and the square at `(b_{S',S}, b_{R',R})`, between the two tensorators `neckSrc`.
`s1Mirror dR dS` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Upper`) and `ShadowEvents.s1` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`),
unfolded, are the cell `braidUnitBetaIso : b_{I,I} ≅ 𝟙` (`Cattrace.Bicategory.Monoidal.BraidingUnit`) inserted, whiskered, and the
inverse of a square of `b` at a pair of sources; so `R•_I ≅ L•_I` passes them by the interchange law, and no fact about the unit cells
is used. The pasting is `Cattrace.USigmaAbstract.sigma1_abs` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.USigmaAbstract`: any
bicategory). `neckSrc` is of `Cattrace.Paper.UmbraSquareBWeak.UBridge.Necklace`, `Swallowtail.lunitInvIsoRunitInv` of
`Cattrace.Bicategory.Monoidal.CoherentDualPair`, `squarePaste` of `Cattrace.Bicategory.Monoidal.SlotRemovalSteps`.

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

/-- **(σ1)**: the head square — `s1Mirror`, the connecting slide, the merge `neckSrc dS dR` and `R•_I ≅ L•_I` against the merge
`neckSrc dR dS`, `R•_I ≅ L•_I` and `ŝ1`. Raw events, no triangle 2-cell. -/
theorem sigma1Square :
    (Iso.refl _ ≪⊗≫ whiskerRightIso (s1Mirror dR dS) (braid dR.dual R ⊗ₘ braid dS.dual S) ≪⊗≫
        whiskerLeftIso (runitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev)) (braidNat (braid dS.dual S) (braid dR.dual R)).symm ≪⊗≫
        whiskerLeftIso (runitInv (unitObj B))
          (whiskerRightIso (neckSrc dS dR) (braid (S ⊗ dS.dual) (R ⊗ dR.dual))) ≪⊗≫
        whiskerRightIso (Swallowtail.lunitInvIsoRunitInv (B := B)).symm
          ((dS.braided.coev ⊗ₘ dR.braided.coev) ≫ braid (S ⊗ dS.dual) (R ⊗ dR.dual)) ≪⊗≫ Iso.refl _ :
      runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ (braid dR.dual R ⊗ₘ braid dS.dual S) ≅
        lunitInv (unitObj B) ≫ (dS.braided.coev ⊗ₘ dR.braided.coev) ≫ braid (S ⊗ dS.dual) (R ⊗ dR.dual)) =
      Iso.refl _ ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (neckSrc dR dS) ≪⊗≫
        whiskerRightIso (Swallowtail.lunitInvIsoRunitInv (B := B)).symm (dR.braided.coev ⊗ₘ dS.braided.coev) ≪⊗≫
        ShadowEvents.s1 dS.braided dR.braided ≪⊗≫ Iso.refl _ := by
  have key := Cattrace.USigmaAbstract.sigma1_abs (braidUnitBetaIso (B := B))
    (Swallowtail.lunitInvIsoRunitInv (B := B)).symm (braidNat dS.coev dR.coev)
    (braidNat dS.braided.coev dR.braided.coev) (braidNat (braid dS.dual S) (braid dR.dual R)) (neckSrc dR dS)
    (neckSrc dS dR) (s1Mirror dR dS) (ShadowEvents.s1 dS.braided dR.braided)
    (by
      simp only [s1Mirror, braidUnitRunitInvIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_hom,
        whiskerLeftIso_inv, whiskerRightIso_hom]
      bicategory)
    (by
      simp only [ShadowEvents.s1, braidUnitLunitInvIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
        whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom]
      bicategory)
    (by
      have h : braidNat dS.braided.coev dR.braided.coev = _ :=
        braidNat_comp_conj_weak (Iso.refl (dS.coev ≫ braid dS.dual S)) (Iso.refl (dR.coev ≫ braid dR.dual R))
      rw [h, xtb_map₂Iso_prod_refl_refl, xtb_map₂Iso_prod_refl_refl]
      simp only [neckSrc, squarePaste, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, Iso.refl_inv,
        Iso.refl_hom, whiskerRightIso_inv, whiskerLeftIso_inv]
      bicategory)
  apply Iso.ext
  simp only [Iso.symm_hom] at key
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine Eq.trans ?_ (key.trans ?_) <;> bicategory

end ShadowEventsUpper

end Cattrace
