import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaHalfOpen
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The sink phases of the two openings, on the tails alone

Two definitions, no theorem, no `sorry` (typed by SHEAF G4 hand UC, 2026-12-02; the two bodies are cut out of the texts of
`ShadowEvents.kappaLower` and `ShadowEventsUpper.kappaMirror` by the script `lean/.sandbox/G4/u_bridge_UC/tools/gen_sinkphase.py`).
Everything is on raw events: the only data are the events `dR`, `dS` (a 0-cell `dR.dual = R'` and two 1-cells each); no box, no source
event and no 2-cell datum occurs.

## In words

`I` is the unit 0-cell, `U_W` the identity 1-cell, `b` the braiding, `a`, `a•` the associator and its adjoint inverse, `L`, `R` the unitors.
The lower opening `ShadowEvents.kappaLower` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`) and the mirror opening
`ShadowEventsUpper.kappaMirror` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Upper`) are chains of twenty cells, k1–k20 and k1°–k20°.
Here the last seven of each, in the same order and with the same inner whiskerings, are composed on the tail of the half-open word
alone (`Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaHalfOpen`), without the whiskerings by the head (the unitor at `I`, the two
sources, the two boxes):

* `ShadowEvents.sinkPhase dR dS : ShadowEvents.halfOpenTail dR dS ≅ cyclicShift R R' S S' ⊙ (e_R ⊗ e_S) ⊙ L_I`, for lower events
  `dR = (c_R, e_R)`, `dS = (c_S, e_S)` with `e_R : R' ⊗ R ⟶ I`. Its seven cells: k14 `ShadowEvents.k14 dR dS`; k15
  `pentagonInvPair R' R S' S`; k16 `ShadowEvents.k16 dR dS`; k17 the inverse of the 2-unitor `rightTwoUnitor R' R`; k18
  `ShadowEvents.k18 dR : R_{R'⊗R} ⊙ e_R ≅ (e_R ⊗ U_I) ⊙ R_I`; k19 `unitBlockMerge e_R e_S`; k20 the inverse of
  `unitorsAgreeIso : L_I ≅ R_I`.
* `ShadowEventsUpper.sinkPhaseMirror dR dS : halfOpenTailMirror dR dS ≅ cyclicShiftMirror R R' S S' ⊙ (e_S ⊗ e_R) ⊙ R_I`, for upper events
  with `e_R : R ⊗ R' ⟶ I`. Its seven cells: k14° `ShadowEventsUpper.k14Mirror dR dS`; k15° `pentagonInvPairMirror S S' R R'`; k16°
  `ShadowEventsUpper.k16Mirror dR dS`; k17° `leftTwoUnitorAssocInv R R'`; k18°
  `ShadowEventsUpper.k18Mirror dR : L_{R⊗R'} ⊙ e_R ≅ (U_I ⊗ e_R) ⊙ L_I`; k19° `blockUnitMerge e_S e_R`; k20° `unitorsAgreeIso`.

## The class and the landed cells

Both definitions are typed over `SymmetricMonoidalBicategoryWeak`; no axiom is used (definitions only). The cells are landed:
`k14`, `k16`, `k18` in `Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`; `k14Mirror`, `k16Mirror`, `k18Mirror` in
`Cattrace.Bicategory.Monoidal.ShadowEvents.Upper`; `pentagonInvPair`, `unitBlockMerge`, `blockUnitMerge` in
`Cattrace.Bicategory.Monoidal.ShadowRearrangement`; `pentagonInvPairMirror`, `leftTwoUnitorAssocInv` in
`Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper`; `unitorsAgreeIso` in `Cattrace.Bicategory.Monoidal.UnitorsAgree`;
`cyclicShift` in `Cattrace.Bicategory.Monoidal.CyclicShiftBraiding`, `cyclicShiftMirror` in
`Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror`.

## Where it stands

The two cells are the sink phases in the cut of the square (A-κ) — the proposition `ShadowEventsUpper.KappaSquare` of
`Cattrace.Paper.UmbraSquareBWeak.UBridge.Necklace`, which compares the mirror opening with the lower opening at the braided
events — at the half-open words: they are the frame of the junction of the two tails in
`Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowEvents

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}

/-- **The lower sink phase on the tail alone**: the cells k14–k20 of `kappaLower dR dS M N` without their three head whiskerings —
from the tail of the half-open lower word to `P_{R,S} ⊙ (E'_R ⊗ E'_S) ⊙ L_I`. No box, no source, no syllepsis, no triangle 2-cell. -/
def sinkPhase (dR : ShadowEvents R) (dS : ShadowEvents S) :
    halfOpenTail dR dS ≅ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    -- k14
    whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
          (whiskerRightIso (k14 dR dS) dR.ev) ≪⊗≫
    -- k15
    whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
          (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual)
            (whiskerRightIso (pentagonInvPair dR.dual R dS.dual S)
              ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev))) ≪⊗≫
    -- k16
    whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
          (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual)
            (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S)
              (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S)
                (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S)
                  (whiskerRightIso (k16 dR dS)
                    ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)))))) ≪⊗≫
    -- k17
    whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
          (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual)
            (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S)
              (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S)
                (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S)
                  (whiskerLeftIso (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev)
                    (whiskerRightIso (rightTwoUnitor dR.dual R).symm dR.ev)))))) ≪⊗≫
    -- k18
    whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
          (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual)
            (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S)
              (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S)
                (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S)
                  (whiskerLeftIso (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) (k18 dR)))))) ≪⊗≫
    -- k19
    whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
          (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual)
            (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S)
              (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S)
                (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S)
                  (whiskerRightIso (unitBlockMerge dR.ev dS.ev) (runit (unitObj B))))))) ≪⊗≫
    -- k20
    whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
          (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual)
            (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S)
              (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S)
                (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S)
                  (whiskerLeftIso (dR.ev ⊗ₘ dS.ev) unitorsAgreeIso.symm))))) ≪⊗≫
    Iso.refl _

end ShadowEvents

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}

/-- **The mirror sink phase on the tail alone**: the cells k14°–k20° of `kappaMirror dR dS M N` without their three head whiskerings —
from the tail of the half-open mirror word to `P^{mir}_{R,S} ⊙ (E'_S ⊗ E'_R) ⊙ R_I`. No box, no source, no syllepsis, no triangle 2-cell. -/
def sinkPhaseMirror (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S) :
    halfOpenTailMirror dR dS ≅ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    -- k14°
    whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
          (whiskerRightIso (k14Mirror dR dS) dR.ev) ≪⊗≫
    -- k15°
    whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
          (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R)))
            (whiskerRightIso (pentagonInvPairMirror S dS.dual R dR.dual)
              (((dS.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev))) ≪⊗≫
    -- k16°
    whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
          (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R)))
            (whiskerLeftIso (assoc S (dS.dual ⊗ R) dR.dual)
              (whiskerLeftIso (𝟙 S ⊗ₘ assoc dS.dual R dR.dual)
                (whiskerLeftIso (assocInv S dS.dual (R ⊗ dR.dual))
                  (whiskerRightIso (k16Mirror dR dS)
                    ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)))))) ≪⊗≫
    -- k17°
    whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
          (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R)))
            (whiskerLeftIso (assoc S (dS.dual ⊗ R) dR.dual)
              (whiskerLeftIso (𝟙 S ⊗ₘ assoc dS.dual R dR.dual)
                (whiskerLeftIso (assocInv S dS.dual (R ⊗ dR.dual))
                  (whiskerLeftIso (dS.ev ⊗ₘ 𝟙 (R ⊗ dR.dual))
                    (whiskerRightIso (leftTwoUnitorAssocInv R dR.dual) dR.ev)))))) ≪⊗≫
    -- k18°
    whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
          (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R)))
            (whiskerLeftIso (assoc S (dS.dual ⊗ R) dR.dual)
              (whiskerLeftIso (𝟙 S ⊗ₘ assoc dS.dual R dR.dual)
                (whiskerLeftIso (assocInv S dS.dual (R ⊗ dR.dual))
                  (whiskerLeftIso (dS.ev ⊗ₘ 𝟙 (R ⊗ dR.dual)) (k18Mirror dR)))))) ≪⊗≫
    -- k19°
    whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
          (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R)))
            (whiskerLeftIso (assoc S (dS.dual ⊗ R) dR.dual)
              (whiskerLeftIso (𝟙 S ⊗ₘ assoc dS.dual R dR.dual)
                (whiskerLeftIso (assocInv S dS.dual (R ⊗ dR.dual))
                  (whiskerRightIso (blockUnitMerge dS.ev dR.ev) (lunit (unitObj B))))))) ≪⊗≫
    -- k20°
    whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
          (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R)))
            (whiskerLeftIso (assoc S (dS.dual ⊗ R) dR.dual)
              (whiskerLeftIso (𝟙 S ⊗ₘ assoc dS.dual R dR.dual)
                (whiskerLeftIso (assocInv S dS.dual (R ⊗ dR.dual))
                  (whiskerLeftIso (dS.ev ⊗ₘ dR.ev) unitorsAgreeIso))))) ≪⊗≫
    Iso.refl _

end ShadowEventsUpper

end Cattrace
