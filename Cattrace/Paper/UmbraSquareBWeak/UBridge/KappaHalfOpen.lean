import Cattrace.Paper.UmbraSquareBWeak.UBridge.Necklace
import Cattrace.Bicategory.Monoidal.CoherentDualPair
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement

/-!
# The half-open words of the two openings, and the bridge between them from a cell on the tails

Definitions only — four words, one type of cells and two 2-isomorphisms; no theorem, no `sorry` (typed by SHEAF G4 hand UB,
2026-12-02). Everything is on raw events: no datum, no triangle 2-cell.

## The letters

`I` is the unit 0-cell, `U_W` the identity 1-cell, `b` the braiding, `a`, `a•` the associator and its adjoint inverse, `L`, `R` the unitors,
`L•`, `R•` their adjoint inverses. Upper events `dR = (c_R, e_R)`, `c_R : I ⟶ R' ⊗ R`, `e_R : R ⊗ R' ⟶ I` with `R' = dR.dual`
(`ShadowEventsUpper`), and `dS = (c_S, e_S)`; `dR.braided = (ĉ_R, ê_R)` are the braided lower events of
`Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement` (`ShadowEvents`: `ĉ_R : I ⟶ R ⊗ R'`, `ê_R : R' ⊗ R ⟶ I`); `M : R ⟶ S`, `N : S ⟶ R`
are the two boxes. In the declaration docstrings k14 and k14° are the fourteenth of the twenty cells of the lower opening
`ShadowEvents.kappaLower` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`) and of the mirror opening
`ShadowEventsUpper.kappaMirror` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Upper`), and `ŝ1`, `ŝ2` are the first two cells of the
lower swap at the braided events.

## The words

* `halfOpenHeadMirror dR dS M N = R•_I ⊙ (c_R ⊗ c_S) ⊙ ((U_{R'} ⊗ M) ⊗ (U_{S'} ⊗ N)) : I ⟶ (R' ⊗ S) ⊗ (S' ⊗ R)` — the two sources and the two
  boxes of the mirror word;
* `halfOpenTailMirror dR dS = a_{R',S,S'⊗R} ⊙ (U_{R'} ⊗ a•_{S,S',R}) ⊙ (U_{R'} ⊗ (e_S ⊗ U_R)) ⊙ (U_{R'} ⊗ L_R) ⊙ b_{R',R} ⊙ e_R :
  (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ I` — the two sinks of the mirror word, the sink of `S` still inside the frame;
* `ShadowEvents.halfOpenTail dR dS = a•_{R⊗S',S,R'} ⊙ (a_{R,S',S} ⊗ U_{R'}) ⊙ ((U_R ⊗ e_S) ⊗ U_{R'}) ⊙ (R_R ⊗ U_{R'}) ⊙ b_{R,R'} ⊙ e_R :
  (R ⊗ S') ⊗ (S ⊗ R') ⟶ I`, for LOWER events `dR`, `dS` — the two sinks of the lower word;
* `halfOpenHeadLower dR dS M N = L•_I ⊙ (ĉ_R ⊗ ĉ_S) ⊙ ((M ⊗ U_{R'}) ⊗ (N ⊗ U_{S'})) : I ⟶ (S ⊗ R') ⊗ (R ⊗ S')` — the two sources and the two
  boxes of the lower word at the braided events.

## The cells

* `neckBridgeHead dR dS M N : halfOpenHeadMirror dR dS M N ⊙ (b_{R',S} ⊗ b_{S',R}) ≅ halfOpenHeadLower dR dS M N` — three cells: the
  boxes through the pair braidings (`neckBoxes`), the pair braidings merged into the sources (`neckSrc`; both of
  `Cattrace.Paper.UmbraSquareBWeak.UBridge.Necklace`: tensorators and the pseudonaturality squares of `b` at `(U_{R'}, M)`,
  `(U_{S'}, N)`), and `R•_I ≅ L•_I` (the inverse of `Swallowtail.lunitInvIsoRunitInv`, `Cattrace.Bicategory.Monoidal.CoherentDualPair`).
  No syllepsis cell.
* `TailBridge dR dS` — the TYPE of the 2-isomorphisms
  `halfOpenTailMirror dR dS ≅ (b_{R',S} ⊗ b_{S',R}) ⊙ b_{S⊗R',R⊗S'} ⊙ ShadowEvents.halfOpenTail dR.braided dS.braided`: the mirror tail
  against the lower tail at the braided events behind the two pair braidings and the block braiding. Sinks only: no box, no source.
* `halfOpenBridge dR dS M N τ`, for `τ : TailBridge dR dS` — the 2-isomorphism
  `halfOpenHeadMirror dR dS M N ⊙ halfOpenTailMirror dR dS ≅ halfOpenHeadLower dR dS M N ⊙ b_{S⊗R',R⊗S'} ⊙ ShadowEvents.halfOpenTail dR.braided dS.braided`:
  `τ` behind the head, then `neckBridgeHead` before the block braiding and the tail.

The module defines no cell of the type `TailBridge dR dS`; it shows that a bridge between the two half-open words can be written as
`neckBridgeHead` on the heads and a cell on the tails alone.

## The class

Everything is typed over `SymmetricMonoidalBicategoryWeak`. No axiom is used: the module holds definitions only.

## Where it stands

The words and the bridge serve the comparison of the mirror opening with the lower opening at the braided events — the square (A-κ),
the proposition `ShadowEventsUpper.KappaSquare` of `Cattrace.Paper.UmbraSquareBWeak.UBridge.Necklace` — in the bridge (U) of G4's
direct route for the weak big square: (U), the proposition `ShadowEventsUpper.USquare` of
`Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement`, says that the upper rearrangement is the lower rearrangement at the braided
events. The sink phases of the two openings on these tails are in `Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaSinkPhase`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowEvents

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}

/-- The tail of the half-open lower word (the source word of k14 after the boxes): the sink of `S` still inside the frame. -/
abbrev halfOpenTail (dR : ShadowEvents R) (dS : ShadowEvents S) : (R ⊗ dS.dual) ⊗ (S ⊗ dR.dual) ⟶ unitObj B :=
  assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
    (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev

end ShadowEvents

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S) (M : R ⟶ S) (N : S ⟶ R)

/-- The head of the half-open mirror word: the two sources and the two boxes. -/
abbrev halfOpenHeadMirror : unitObj B ⟶ (dR.dual ⊗ S) ⊗ (dS.dual ⊗ R) :=
  runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))

/-- The tail of the half-open mirror word (the source word of k14° after the boxes): the sink of `S` still inside the frame. -/
abbrev halfOpenTailMirror : (dR.dual ⊗ S) ⊗ (dS.dual ⊗ R) ⟶ unitObj B :=
  assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫
    (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev

/-- The head of the half-open lower word at the braided events AFTER the swap cells `ŝ1`, `ŝ2`: the sources and the boxes in the
order of the mirror necklace. -/
abbrev halfOpenHeadLower : unitObj B ⟶ (S ⊗ dR.dual) ⊗ (R ⊗ dS.dual) :=
  lunitInv (unitObj B) ≫ (dR.braided.coev ⊗ₘ dS.braided.coev) ≫ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual))

/-- The head part of the necklace bridge: `R•_I ⊙ (c_R ⊗ c_S) ⊙ boxes ⊙ (b_{R',S} ⊗ b_{S',R}) ≅ L•_I ⊙ (ĉ_R ⊗ ĉ_S) ⊙ boxes` — `neckBoxes`, `neckSrc`,
`Swallowtail.lunitInvIsoRunitInv⁻¹`. No syllepsis. -/
def neckBridgeHead :
    halfOpenHeadMirror dR dS M N ≫ (braid dR.dual S ⊗ₘ braid dS.dual R) ≅ halfOpenHeadLower dR dS M N :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev) (neckBoxes dR.dual dS.dual M N)) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B))
      (whiskerRightIso (neckSrc dR dS) ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual))) ≪⊗≫
    whiskerRightIso (Swallowtail.lunitInvIsoRunitInv (B := B)).symm
      ((dR.braided.coev ⊗ₘ dS.braided.coev) ≫ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual))) ≪⊗≫
    Iso.refl _

/-- The TYPE of the tail cell `τ`: the mirror tail against the lower tail at the braided events behind the two pair braidings and
the block braiding. Sinks only. -/
abbrev TailBridge : Type w :=
  halfOpenTailMirror dR dS ≅
    (braid dR.dual S ⊗ₘ braid dS.dual R) ≫ braid (S ⊗ dR.dual) (R ⊗ dS.dual) ≫
      ShadowEvents.halfOpenTail dR.braided dS.braided

/-- The bridge `η` of the half-open words from a tail cell `τ`: `τ` on the tail, then `neckBridgeHead` on the head. -/
def halfOpenBridge (τ : TailBridge dR dS) :
    halfOpenHeadMirror dR dS M N ≫ halfOpenTailMirror dR dS ≅
      halfOpenHeadLower dR dS M N ≫ braid (S ⊗ dR.dual) (R ⊗ dS.dual) ≫
        ShadowEvents.halfOpenTail dR.braided dS.braided :=
  whiskerLeftIso (halfOpenHeadMirror dR dS M N) τ ≪⊗≫
    whiskerRightIso (neckBridgeHead dR dS M N)
      (braid (S ⊗ dR.dual) (R ⊗ dS.dual) ≫ ShadowEvents.halfOpenTail dR.braided dS.braided) ≪⊗≫
    Iso.refl _

end ShadowEventsUpper

end Cattrace
