import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaSinkPhase
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Exchanged
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f1a
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Basic
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaHalfOpen
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Necklace
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement

/-!
# The tails of the two openings: the tail cell through the frames and by slides, the junction (J), and its reduction to (J′)

Six words, fifteen 2-isomorphisms, four propositions and four theorems, proved, no `sorry` (typed by SHEAF G4 hand UC, 2026-12-02).
Everything is on raw events: upper events `dR`, `dS` are arbitrary 1-cells; no datum, no triangle 2-cell.

## The letters

`I` is the unit 0-cell, `U_W` the identity 1-cell, `b` the braiding, `a`, `a•` the associator and its adjoint inverse, `L`, `R` the unitors,
`ν_{X,Y} : b_{X,Y} ⊙ b_{Y,X} ≅ 𝟙` the syllepsis. `R' = dR.dual`, `S' = dS.dual`; sinks `e_R : R ⊗ R' ⟶ I`, `e_S : S ⊗ S' ⟶ I`; braided sinks
`ê_R = b_{R',R} ⊙ e_R`, `ê_S = b_{S',S} ⊙ e_S` (the sinks of `dR.braided`, `dS.braided`). `P_{R,S} = cyclicShift R R' S S'`,
`P^{mir}_{R,S} = cyclicShiftMirror R R' S S'`, `Θ_{R,S} = cyclicShiftBraid R R' S S'`, `Θ^{mir}_{S,R} = cyclicShiftMirrorBraid S S' R R'`,
`π_{R,S} = cyclicShiftMirrorAsBraided R R' S S'`. A tail cell `τ` is a 2-isomorphism of the type `TailBridge dR dS`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaHalfOpen`): from the mirror tail `halfOpenTailMirror dR dS` to the lower tail at the
braided events behind the two pair braidings and the block braiding. (A-κ) is the square that compares the mirror opening with the
lower opening at the braided events, the proposition `ShadowEventsUpper.KappaSquare` of
`Cattrace.Paper.UmbraSquareBWeak.UBridge.Necklace`; k14°–k20° and k14–k20 are the last seven cells of the two openings (the sink
phases of `Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaSinkPhase`), `ŝ4` is the last cell of the lower swap at the braided events.
The declaration docstrings call the tail cell through the frames "definition (ii)" and number the three slide steps (τ1)–(τ3).

## The tail cell through the frames

* `neckTail dR dS : P^{mir}_{R,S} ⊙ (e_S ⊗ e_R) ⊙ R_I ≅ (b_{R',S} ⊗ b_{S',R}) ⊙ P_{S,R} ⊙ (ê_S ⊗ ê_R) ⊙ L_I` — the tail part of the necklace bridge:
  `π_{R,S}` before the sinks, the tensorator `neckSnk dR dS`, the inverse of `unitorsAgreeIso`;
* `sigmaTail dR dS` — behind the two pair braidings, `Θ_{R,S}` and then `ŝ4` (`ShadowEvents.s4 dR.braided dS.braided`): from
  `b_{S⊗R',R⊗S'} ⊙ P_{R,S} ⊙ (ê_R ⊗ ê_S) ⊙ L_I` to `P_{S,R} ⊙ (ê_S ⊗ ê_R) ⊙ L_I`;
* `sinkPhaseBraided dR dS` — the lower sink phase `ShadowEvents.sinkPhase dR.braided dS.braided` behind the two pair braidings and the
  block braiding;
* `tailBridgeFrames dR dS : TailBridge dR dS` — `sinkPhaseMirror dR dS`, `neckTail dR dS`, the inverse of `sigmaTail dR dS`, the inverse
  of `sinkPhaseBraided dR dS`;
* `TailSquare dR dS τ` (a proposition): `sinkPhaseMirror dR dS ≪≫ neckTail dR dS = τ ≪≫ sinkPhaseBraided dR dS ≪≫ sigmaTail dR dS` — the
  tail square of (A-κ) for a tail cell `τ`. `tailSquare_frames`: it holds for `τ = tailBridgeFrames dR dS` (algebra of isomorphisms).

## The four-strand cell `δ₄` (namespace `Cattrace.BraidedMonoidalBicategory`)

Three words `(R' ⊗ S) ⊗ (S' ⊗ R) ⟶ ((R ⊗ S') ⊗ S) ⊗ R'`: `delta4Src R R' S S' = a_{R',S,S'⊗R} ⊙ b_{R',S⊗(S'⊗R)} ⊙ (b_{S,S'⊗R} ⊗ U_{R'}) ⊙ ((b_{S',R} ⊗ U_S) ⊗ U_{R'})`,
`delta4Mid R R' S S' = b_{R'⊗S,S'⊗R} ⊙ (b_{S',R} ⊗ b_{R',S}) ⊙ a•_{R⊗S',S,R'}`, `delta4Tgt R R' S S' = (b_{R',S} ⊗ b_{S',R}) ⊙ b_{S⊗R',R⊗S'} ⊙ a•_{R⊗S',S,R'}`.

* `delta4BHead R R' S S' : delta4Src ≅ delta4Mid` — five steps (B1)–(B5): the inverse of the pseudonaturality square of `b` at
  `(U_{R'}, b_{S,S'⊗R})`; `hexRVar₁ R' (S' ⊗ R) S`; the inverse of `hexSVar₁ R' S (S' ⊗ R)`; the inverse of
  `assocInvNat (braid S' R) (𝟙 S) (𝟙 R')` with `tensorIdRight`; `unitBlockMerge (braid S' R) (braid R' S)`. No syllepsis cell.
* `delta4B R R' S S' : delta4Src ≅ delta4Tgt` — the head, then the inverse of the pseudonaturality square of `b` at the two pair
  crossings, `braidNat (braid R' S) (braid S' R)`, as one cell. The declaration docstrings call this form of `δ₄` "form B".

## The tail cell by slides

* `Cattrace.ZigzagBraided.zbMidSnkGen X e : a•_{Y,A',X} ⊙ (e ⊗ U_X) ⊙ L_X ≅ b_{Y,A'⊗X} ⊙ (b_{A',X} ⊗ U_Y) ⊙ a_{X,A',Y} ⊙ (U_X ⊗ (b_{A',Y} ⊙ e)) ⊙ R_X`, for `e : Y ⊗ A' ⟶ I` —
  the middle cells of `Cattrace.ZigzagBraided.zigzagBraidedSnkGen` (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk`), isolated:
  `sinkSlideUp e X`, `zbThetaSnk Y A' X`, the tensorator `tensorLeftComp X (braid A' Y) e`;
* `tailSlideStep₁ dR dS` (τ1): `ShadowEventsUpper.k14Mirror dR dS`; `tailSlideStep₂ dR dS` (τ2): `Cattrace.ZigzagBraided.zbMidSnkGen R e_S` under
  `− ⊗ U_{R'}`, between tensorators; `tailSlideStep₃ dR dS` (τ3): `ν_{R,R'}⁻¹ : 𝟙 ≅ b_{R,R'} ⊙ b_{R',R}` before the sink `e_R`; the words
  between them are `tailSlideWord₁ dR dS`, `tailSlideWord₂ dR dS`, and `tailRest dR dS` is the rest of the lower tail behind
  `a•_{R⊗S',S,R'}`;
* `tailBridgeSlidesB dR dS : TailBridge dR dS` — (τ1), (τ2), (τ3), then `delta4B R R' S S'` before `tailRest dR dS`. It holds the syllepsis
  cells `ν_{S,S'}⁻¹` (in `zbThetaSnk S S' R`) and `ν_{R,R'}⁻¹`;
* `tailSlidePrime dR dS : halfOpenTailMirror dR dS ≅ b_{R'⊗S,S'⊗R} ⊙ (b_{S',R} ⊗ b_{R',S}) ⊙ ShadowEvents.halfOpenTail dR.braided dS.braided` —
  (τ1), (τ2), (τ3), then only the head `delta4BHead R R' S S'`.

## The frames against the mirror cell

* `sinksPastBlock dR dS : P^{mir}_{R,S} ⊙ (e_S ⊗ e_R) ⊙ R_I ≅ P^{mir}_{R,S} ⊙ b_{S⊗S',R⊗R'} ⊙ (e_R ⊗ e_S) ⊙ L_I` — the two sinks carried past the
  block crossing: the inverse of `unitorsAgreeIso`, the inverse of `braidUnitLunitIso`, the pseudonaturality square of `b` at
  `(e_S, e_R)`;
* `tailFramesPrime dR dS`, of the type of `tailSlidePrime dR dS` — `sinkPhaseMirror dR dS`, `sinksPastBlock dR dS`, the inverse of
  `Θ^{mir}_{S,R}`, `π_{S,R} = cyclicShiftMirrorAsBraided S S' R R'`, the tensorator `neckSnk dS dR`, the inverse of the lower sink phase at
  the braided events;
* `tailLastCell dR dS` — the inverse of `braidNat (braid R' S) (braid S' R)` before the lower tail: from the target of
  `tailSlidePrime dR dS` to the target of a tail cell.

## The statements and the theorems

* **(J)** `TailJunction dR dS : tailBridgeSlidesB dR dS = tailBridgeFrames dR dS` — the tail cell by slides is the tail cell through
  the frames.
* **(J′)** `TailJunctionPrime dR dS : tailSlidePrime dR dS = tailFramesPrime dR dS` — the junction against the mirror cell `Θ^{mir}_{S,R}`
  and `π_{S,R}`; neither `Θ_{R,S}` nor `π_{R,S}` nor the pseudonaturality square at the two pair crossings occurs in it. A proposition,
  no proof here.
* **(P)** `SinksPastBlockSquare dR dS` — the passenger square: `neckTail dR dS` followed by the inverse of `sigmaTail dR dS` is
  `sinksPastBlock dR dS`, then `thetaMirrorViaLowerPhiFrames R R' S S'` before the sinks, then the tensorator `neckSnk dS dR`. A
  proposition, no proof here; it is proved in `Cattrace.Paper.UmbraSquareBWeak.UBridge.SinksPastBlockProof`
  (`sinksPastBlockSquare`).
* `tailBridgeSlidesB_eq_prime`: `tailBridgeSlidesB dR dS = tailSlidePrime dR dS ≪≫ tailLastCell dR dS` (coherence).
* `tailBridgeFrames_eq_prime`: given (P), `tailBridgeFrames dR dS = tailFramesPrime dR dS ≪≫ tailLastCell dR dS` — by the landed
  `thetaMirrorViaLowerPhiFrames_eq_phiMirror R R' S S'`, one interchange and coherence.
* `tailJunction_of_prime`: (P) and (J′) give (J).

## The class and the landed facts

Everything is typed over `SymmetricMonoidalBicategoryWeak`, and the theorems bind it. Landed: the theorem
`thetaMirrorViaLowerPhiFrames_eq_phiMirror` with the cells `thetaMirrorViaLowerPhiFrames`, `thetaMirrorViaLowerPhiMirror`
(`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Exchanged`); `cyclicShiftMirrorAsBraided`
(`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Basic`); `cyclicShiftBraid`
(`Cattrace.Bicategory.Monoidal.CyclicShiftBraiding`); `cyclicShiftMirrorBraid` (`Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror`);
`s4` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`); `k14Mirror` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Upper`);
`sinkSlideUp` (`Cattrace.Bicategory.Monoidal.NecklaceMoves`); `braidUnitLunitIso` (`Cattrace.Bicategory.Monoidal.BraidingUnit`);
`unitorsAgreeIso` (`Cattrace.Bicategory.Monoidal.UnitorsAgree`); `unitBlockMerge` (`Cattrace.Bicategory.Monoidal.ShadowRearrangement`);
`hexRVar₁`, `hexSVar₁` (`Cattrace.Bicategory.Monoidal.Weak.Braided`); `syllepsis` (`Cattrace.Bicategory.Monoidal.Weak.Sylleptic`).

## Where it stands

The bridge (U) of G4's direct route for the weak big square — the proposition `ShadowEventsUpper.USquare` of
`Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement`: the upper rearrangement is the lower rearrangement at the braided events —
is cut into squares; this module holds the tail part of the square (A-κ) and reduces what it needs of the tail cell, (J), to (J′)
and (P).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The slide word of `δ₄`: `a_{R',S,S'⊗R} ⊙ b_{R',S⊗(S'⊗R)} ⊙ (b_{S,S'⊗R} ⊗ U_{R'}) ⊙ ((b_{S',R} ⊗ U_S) ⊗ U_{R'})`. Crossings `R'×S · R'×S' · R'×R · S×S' · S×R · S'×R`. -/
abbrev delta4Src (R R' S S' : B) : (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ ((R ⊗ S') ⊗ S) ⊗ R' :=
  assoc R' S (S' ⊗ R) ≫ braid R' (S ⊗ (S' ⊗ R)) ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')

/-- The necklace word of `δ₄`: `(b_{R',S} ⊗ b_{S',R}) ⊙ b_{S⊗R',R⊗S'} ⊙ a•_{R⊗S',S,R'}`. -/
abbrev delta4Tgt (R R' S S' : B) : (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ ((R ⊗ S') ⊗ S) ⊗ R' :=
  (braid R' S ⊗ₘ braid S' R) ≫ braid (S ⊗ R') (R ⊗ S') ≫ assocInv (R ⊗ S') S R'

/-- The word between the head of `δ₄` and its last cell: `b_{R'⊗S,S'⊗R} ⊙ (b_{S',R} ⊗ b_{R',S}) ⊙ a•_{R⊗S',S,R'}`. -/
abbrev delta4Mid (R R' S S' : B) : (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ ((R ⊗ S') ⊗ S) ⊗ R' :=
  braid (R' ⊗ S) (S' ⊗ R) ≫ (braid S' R ⊗ₘ braid R' S) ≫ assocInv (R ⊗ S') S R'

/-- **The head of `δ₄` in form B** (five steps, seven cells, every 0-cell explicit): (B1) `(braidNat (𝟙 R') (braid S (S' ⊗ R)))⁻¹`;
(B2) `hexRVar₁ R' (S' ⊗ R) S`; (B3) `(hexSVar₁ R' S (S' ⊗ R))⁻¹`; (B4) `(assocInvNat (braid S' R) (𝟙 S) (𝟙 R'))⁻¹`, `tensorIdRight`;
(B5) `unitBlockMerge (braid S' R) (braid R' S)`. No syllepsis, no `braidNat` at two pair crossings. -/
def delta4BHead (R R' S S' : B) : delta4Src R R' S S' ≅ delta4Mid R R' S S' :=
  Iso.refl _ ≪⊗≫
    -- B1
    whiskerLeftIso (assoc R' S (S' ⊗ R))
      (whiskerRightIso (braidNat (𝟙 R') (braid S (S' ⊗ R))).symm ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ≪⊗≫
    -- B2
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R)))
      (whiskerRightIso (hexRVar₁ R' (S' ⊗ R) S) ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ≪⊗≫
    -- B3
    whiskerRightIso (hexSVar₁ R' S (S' ⊗ R)).symm
      ((𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ≪⊗≫
    -- B4
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R) ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S))
      ((assocInvNat (braid S' R) (𝟙 S) (𝟙 R')).symm ≪≫
        whiskerRightIso (tensorIdRight (braid S' R) S R') (assocInv (R ⊗ S') S R')) ≪⊗≫
    -- B5
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R))
      (whiskerRightIso (unitBlockMerge (braid S' R) (braid R' S)) (assocInv (R ⊗ S') S R')) ≪⊗≫
    Iso.refl _

/-- **`δ₄` in form B**: the head, then the pseudonaturality cell of the braiding at the two pair crossings, WHOLE:
`(braidNat (braid R' S) (braid S' R))⁻¹ : b_{R'⊗S,S'⊗R} ⊙ (b_{S',R} ⊗ b_{R',S}) ≅ (b_{R',S} ⊗ b_{S',R}) ⊙ b_{S⊗R',R⊗S'}`. -/
def delta4B (R R' S S' : B) : delta4Src R R' S S' ≅ delta4Tgt R R' S S' :=
  delta4BHead R R' S S' ≪⊗≫
    whiskerRightIso (braidNat (braid R' S) (braid S' R)).symm (assocInv (R ⊗ S') S R') ≪⊗≫ Iso.refl _

end BraidedMonoidalBicategory

end Cattrace

namespace Cattrace.ZigzagBraided

open Cattrace Cattrace.MonoidalBicategory Cattrace.BraidedMonoidalBicategory Cattrace.SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The sink half of ζ in sink form at three 0-cells (the middle cells of `zigzagBraidedSnkGen`, isolated):
`a•_{Y,A',X} ⊙ (e ⊗ U_X) ⊙ L_X ≅ b_{Y,A'⊗X} ⊙ (b_{A',X} ⊗ U_Y) ⊙ a_{X,A',Y} ⊙ (U_X ⊗ (b_{A',Y} ⊙ e)) ⊙ R_X` — `sinkSlideUp e X`, `zbThetaSnk Y A' X` (it holds `ν_{Y,A'}⁻¹`),
the tensorator at `(b_{A',Y}, e)`. -/
def zbMidSnkGen {A' Y : B} (X : B) (e : Y ⊗ A' ⟶ unitObj B) :
    assocInv Y A' X ≫ (e ⊗ₘ 𝟙 X) ≫ lunit X ≅
      braid Y (A' ⊗ X) ≫ (braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ (braid A' Y ≫ e)) ≫ runit X :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv Y A' X) (sinkSlideUp e X) ≪⊗≫
    whiskerRightIso (zbThetaSnk Y A' X) ((𝟙 X ⊗ₘ e) ≫ runit X) ≪⊗≫
    whiskerLeftIso (braid Y (A' ⊗ X) ≫ (braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y)
      (whiskerRightIso (tensorLeftComp X (braid A' Y) e) (runit X)) ≪⊗≫
    Iso.refl _

end Cattrace.ZigzagBraided

namespace Cattrace

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S)

/-! ### `τ` through the frames (definition (ii)) -/

/-- The tail part of the necklace bridge `neckBridge`: `π_{R,S}` in place, `neckSnk`, `R_I ≅ L_I`. -/
def neckTail : cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) ≅
    (braid dR.dual S ⊗ₘ braid dS.dual R) ≫ cyclicShift S dS.dual R dR.dual ≫ (dS.braided.ev ⊗ₘ dR.braided.ev) ≫
      lunit (unitObj B) :=
  whiskerRightIso (cyclicShiftMirrorAsBraided R dR.dual S dS.dual) ((dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≪⊗≫
    whiskerLeftIso ((braid dR.dual S ⊗ₘ braid dS.dual R) ≫ cyclicShift S dS.dual R dR.dual)
      (whiskerRightIso (neckSnk dR dS) (runit (unitObj B))) ≪⊗≫
    whiskerLeftIso ((braid dR.dual S ⊗ₘ braid dS.dual R) ≫ cyclicShift S dS.dual R dR.dual ≫
        (dS.braided.ev ⊗ₘ dR.braided.ev)) (unitorsAgreeIso (B := B)).symm ≪⊗≫
    Iso.refl _

/-- The tail part of the lower swap `σ̂_{R,S}` at the braided events behind the two pair braidings: `Θ_{R,S}`, then `ŝ4`. -/
def sigmaTail : (braid dR.dual S ⊗ₘ braid dS.dual R) ≫ braid (S ⊗ dR.dual) (R ⊗ dS.dual) ≫
      cyclicShift R dR.dual S dS.dual ≫ (dR.braided.ev ⊗ₘ dS.braided.ev) ≫ lunit (unitObj B) ≅
    (braid dR.dual S ⊗ₘ braid dS.dual R) ≫ cyclicShift S dS.dual R dR.dual ≫ (dS.braided.ev ⊗ₘ dR.braided.ev) ≫
      lunit (unitObj B) :=
  whiskerLeftIso (braid dR.dual S ⊗ₘ braid dS.dual R)
    (Iso.refl _ ≪⊗≫
      whiskerRightIso (cyclicShiftBraid R dR.dual S dS.dual) ((dR.braided.ev ⊗ₘ dS.braided.ev) ≫ lunit (unitObj B)) ≪⊗≫
      whiskerLeftIso (cyclicShift S dS.dual R dR.dual) (ShadowEvents.s4 dR.braided dS.braided) ≪⊗≫
      Iso.refl _)

/-- The lower sink phase at the braided events behind the two pair braidings and the block braiding. -/
def sinkPhaseBraided : (braid dR.dual S ⊗ₘ braid dS.dual R) ≫ braid (S ⊗ dR.dual) (R ⊗ dS.dual) ≫
      ShadowEvents.halfOpenTail dR.braided dS.braided ≅
    (braid dR.dual S ⊗ₘ braid dS.dual R) ≫ braid (S ⊗ dR.dual) (R ⊗ dS.dual) ≫
      cyclicShift R dR.dual S dS.dual ≫ (dR.braided.ev ⊗ₘ dS.braided.ev) ≫ lunit (unitObj B) :=
  whiskerLeftIso (braid dR.dual S ⊗ₘ braid dS.dual R)
    (whiskerLeftIso (braid (S ⊗ dR.dual) (R ⊗ dS.dual)) (ShadowEvents.sinkPhase dR.braided dS.braided))

/-- **`τ` through the frames** (definition (ii)). -/
def tailBridgeFrames : TailBridge dR dS :=
  sinkPhaseMirror dR dS ≪≫ neckTail dR dS ≪≫ (sigmaTail dR dS).symm ≪≫ (sinkPhaseBraided dR dS).symm

/-- **The tail square of (A-κ)** for a tail cell `τ`: `k14°…k20° ; (π, neckSnk, υ) = τ ; k14…k20 ; Θ_{R,S} ; ŝ4`. -/
def TailSquare (τ : TailBridge dR dS) : Prop :=
  sinkPhaseMirror dR dS ≪≫ neckTail dR dS = τ ≪≫ sinkPhaseBraided dR dS ≪≫ sigmaTail dR dS

/-- For `τ` through the frames the tail square is algebra of isomorphisms. -/
theorem tailSquare_frames : TailSquare dR dS (tailBridgeFrames dR dS) := by
  unfold TailSquare tailBridgeFrames
  simp only [Iso.trans_assoc, Iso.symm_self_id_assoc, Iso.symm_self_id, Iso.trans_refl]

/-! ### `τ` by slides, with `δ₄ = B` -/

/-- The rest of the lower tail behind `a•_{R⊗S',S,R'}`, with `ν_{R,R'}⁻¹` already inserted before the sink `e_R`. -/
abbrev tailRest : ((R ⊗ dS.dual) ⊗ S) ⊗ dR.dual ⟶ unitObj B :=
  (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ (braid dS.dual S ≫ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫
    braid R dR.dual ≫ (braid dR.dual R ≫ dR.ev)

/-- After (τ1) = k14°. -/
abbrev tailSlideWord₁ : (dR.dual ⊗ S) ⊗ (dS.dual ⊗ R) ⟶ unitObj B :=
  assoc dR.dual S (dS.dual ⊗ R) ≫ braid dR.dual (S ⊗ (dS.dual ⊗ R)) ≫ (assocInv S dS.dual R ⊗ₘ 𝟙 dR.dual) ≫
    ((dS.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev

/-- After (τ2). -/
abbrev tailSlideWord₂ : (dR.dual ⊗ S) ⊗ (dS.dual ⊗ R) ⟶ unitObj B :=
  delta4Src R dR.dual S dS.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ (braid dS.dual S ≫ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫
    (runit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev

/-- (τ1): `k14Mirror dR dS`. -/
def tailSlideStep₁ : halfOpenTailMirror dR dS ≅ tailSlideWord₁ dR dS :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R)) (whiskerRightIso (k14Mirror dR dS) dR.ev) ≪⊗≫ Iso.refl _

/-- (τ2): `Cattrace.ZigzagBraided.zbMidSnkGen R e_S` under `− ⊗ U_{R'}` (two tensorators before it, three after it). -/
def tailSlideStep₂ : tailSlideWord₁ dR dS ≅ tailSlideWord₂ dR dS :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R) ≫ braid dR.dual (S ⊗ (dS.dual ⊗ R)))
      (whiskerRightIso
        (tensorRightComp₃ (assocInv S dS.dual R) (dS.ev ⊗ₘ 𝟙 R) (lunit R) dR.dual ≪≫
          (tensorFun B).map₂Iso (Iso.prod (Cattrace.ZigzagBraided.zbMidSnkGen R dS.ev) (Iso.refl (𝟙 dR.dual))) ≪≫
          (tensorRightComp (braid S (dS.dual ⊗ R))
            ((braid dS.dual R ⊗ₘ 𝟙 S) ≫ assoc R dS.dual S ≫ (𝟙 R ⊗ₘ (braid dS.dual S ≫ dS.ev)) ≫ runit R) dR.dual).symm ≪≫
          whiskerLeftIso (braid S (dS.dual ⊗ R) ⊗ₘ 𝟙 dR.dual)
            ((tensorRightComp (braid dS.dual R ⊗ₘ 𝟙 S)
                (assoc R dS.dual S ≫ (𝟙 R ⊗ₘ (braid dS.dual S ≫ dS.ev)) ≫ runit R) dR.dual).symm ≪≫
              whiskerLeftIso ((braid dS.dual R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)
                (tensorRightComp₃ (assoc R dS.dual S) (𝟙 R ⊗ₘ (braid dS.dual S ≫ dS.ev)) (runit R) dR.dual).symm))
        dR.ev) ≪⊗≫
    Iso.refl _

/-- (τ3): `ν_{R,R'}⁻¹ : 𝟙 ≅ b_{R,R'} ⊙ b_{R',R}` before the sink `e_R`. -/
def tailSlideStep₃ : tailSlideWord₂ dR dS ≅ delta4Src R dR.dual S dS.dual ≫ tailRest dR dS :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (delta4Src R dR.dual S dS.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
        ((𝟙 R ⊗ₘ (braid dS.dual S ≫ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual))
      ((λ_ dR.ev).symm ≪≫ whiskerRightIso (syllepsis R dR.dual).symm dR.ev ≪≫
        α_ (braid R dR.dual) (braid dR.dual R) dR.ev) ≪⊗≫
    Iso.refl _

/-- The slide chain of (J′): (τ1), (τ2), (τ3), the head of `δ₄ = B`. -/
def tailSlidePrime : halfOpenTailMirror dR dS ≅
    braid (dR.dual ⊗ S) (dS.dual ⊗ R) ≫ (braid dS.dual R ⊗ₘ braid dR.dual S) ≫
      ShadowEvents.halfOpenTail dR.braided dS.braided :=
  tailSlideStep₁ dR dS ≪≫ tailSlideStep₂ dR dS ≪≫ tailSlideStep₃ dR dS ≪≫
    whiskerRightIso (delta4BHead R dR.dual S dS.dual) (tailRest dR dS) ≪⊗≫ Iso.refl _

/-- **`τ` by slides, with `δ₄ = B`**. Syllepsis count: `ν_{S,S'}⁻¹` (in `zbThetaSnk S S' R`), `ν_{R,R'}⁻¹`. -/
def tailBridgeSlidesB : TailBridge dR dS :=
  tailSlideStep₁ dR dS ≪≫ tailSlideStep₂ dR dS ≪≫ tailSlideStep₃ dR dS ≪≫
    whiskerRightIso (delta4B R dR.dual S dS.dual) (tailRest dR dS) ≪⊗≫ Iso.refl _

/-! ### The frames chain of (J′) -/

/-- The two sinks carried past the block crossing `b_{S⊗S',R⊗R'}`: `R_I ≅ L_I ≅ b_{I,I} ⊙ L_I` and `b_{(e_S, e_R)}`. -/
def sinksPastBlock : cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) ≅
    cyclicShiftMirror R dR.dual S dS.dual ≫ braid (S ⊗ dS.dual) (R ⊗ dR.dual) ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) :=
  whiskerLeftIso (cyclicShiftMirror R dR.dual S dS.dual)
    (whiskerLeftIso (dS.ev ⊗ₘ dR.ev) ((unitorsAgreeIso (B := B)).symm ≪≫ (braidUnitLunitIso (B := B)).symm) ≪⊗≫
      whiskerRightIso (braidNat dS.ev dR.ev) (lunit (unitObj B)) ≪⊗≫ Iso.refl _)

/-- The frames chain of (J′): the mirror sink phase, the sinks past the block crossing, `(Θ^{mir}_{S,R})⁻¹`, `π_{S,R}`, the tensorator
merging the pair braidings into the braided sinks, the lower sink phase at the braided events inverted. -/
def tailFramesPrime : halfOpenTailMirror dR dS ≅
    braid (dR.dual ⊗ S) (dS.dual ⊗ R) ≫ (braid dS.dual R ⊗ₘ braid dR.dual S) ≫
      ShadowEvents.halfOpenTail dR.braided dS.braided :=
  sinkPhaseMirror dR dS ≪≫ sinksPastBlock dR dS ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorBraid S dS.dual R dR.dual).symm ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≪⊗≫
    whiskerLeftIso (braid (dR.dual ⊗ S) (dS.dual ⊗ R))
      (whiskerRightIso (cyclicShiftMirrorAsBraided S dS.dual R dR.dual) ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ≪⊗≫
    whiskerLeftIso (braid (dR.dual ⊗ S) (dS.dual ⊗ R) ≫ (braid dS.dual R ⊗ₘ braid dR.dual S) ≫
        cyclicShift R dR.dual S dS.dual) (whiskerRightIso (neckSnk dS dR) (lunit (unitObj B))) ≪⊗≫
    whiskerLeftIso (braid (dR.dual ⊗ S) (dS.dual ⊗ R) ≫ (braid dS.dual R ⊗ₘ braid dR.dual S))
      (ShadowEvents.sinkPhase dR.braided dS.braided).symm ≪⊗≫
    Iso.refl _

/-! ### The statements -/

/-- **(J)** (a proposition): the tail bridge by slides (with `δ₄ = B`) is the tail bridge through the frames. -/
def TailJunction : Prop :=
  tailBridgeSlidesB dR dS = tailBridgeFrames dR dS

/-- **(J′)** (a proposition; no proof here): the junction against the mirror cell `Θ^{mir}_{S,R}` and `π_{S,R}`. -/
def TailJunctionPrime : Prop :=
  tailSlidePrime dR dS = tailFramesPrime dR dS

/-- **(P)** (a proposition; NOT proved here): the passenger square — `neckTail ; sigmaTail⁻¹` is the sinks carried past the block
crossing, G1's `thetaMirrorViaLowerPhiFrames R R' S S'` in place, and the tensorator merging the pair braidings into the braided sinks. -/
def SinksPastBlockSquare : Prop :=
  neckTail dR dS ≪≫ (sigmaTail dR dS).symm =
    sinksPastBlock dR dS ≪⊗≫
      whiskerRightIso (thetaMirrorViaLowerPhiFrames R dR.dual S dS.dual) ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≪⊗≫
      whiskerLeftIso ((braid dR.dual S ⊗ₘ braid dS.dual R) ≫ braid (S ⊗ dR.dual) (R ⊗ dS.dual) ≫
          cyclicShift R dR.dual S dS.dual) (whiskerRightIso (neckSnk dS dR) (lunit (unitObj B))) ≪⊗≫
      Iso.refl _

/-- The last cell of both chains of (J): `(braidNat (braid R' S) (braid S' R))⁻¹` before the lower tail. -/
def tailLastCell :
    braid (dR.dual ⊗ S) (dS.dual ⊗ R) ≫ (braid dS.dual R ⊗ₘ braid dR.dual S) ≫
        ShadowEvents.halfOpenTail dR.braided dS.braided ≅
      (braid dR.dual S ⊗ₘ braid dS.dual R) ≫ braid (S ⊗ dR.dual) (R ⊗ dS.dual) ≫
        ShadowEvents.halfOpenTail dR.braided dS.braided :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (braidNat (braid dR.dual S) (braid dS.dual R)).symm
      (ShadowEvents.halfOpenTail dR.braided dS.braided) ≪⊗≫ Iso.refl _

/-- The slide chain with `δ₄ = B` is the slide chain of (J′) followed by the last cell (coherence of `⊙`). -/
theorem tailBridgeSlidesB_eq_prime : tailBridgeSlidesB dR dS = tailSlidePrime dR dS ≪≫ tailLastCell dR dS := by
  apply Iso.ext
  unfold tailBridgeSlidesB tailSlidePrime tailLastCell delta4B
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerRightIso_hom]
  bicategory

/-- The frames chain is the frames chain of (J′) followed by the last cell, given the passenger square (P): G1's landed
`thetaMirrorViaLowerPhiFrames_eq_phiMirror`, one interchange, coherence of `⊙`. -/
theorem tailBridgeFrames_eq_prime (hP : SinksPastBlockSquare dR dS) :
    tailBridgeFrames dR dS = tailFramesPrime dR dS ≪≫ tailLastCell dR dS := by
  have h1 : tailBridgeFrames dR dS =
      sinkPhaseMirror dR dS ≪≫ (neckTail dR dS ≪≫ (sigmaTail dR dS).symm) ≪≫ (sinkPhaseBraided dR dS).symm := by
    unfold tailBridgeFrames
    simp only [Iso.trans_assoc]
  unfold SinksPastBlockSquare at hP
  rw [h1, hP, thetaMirrorViaLowerPhiFrames_eq_phiMirror]
  apply Iso.ext
  unfold thetaMirrorViaLowerPhiMirror tailFramesPrime tailLastCell sinkPhaseBraided
  have ex := whisker_exchange (braidNat (braid dR.dual S) (braid dS.dual R)).inv
    (𝟙 (cyclicShift R dR.dual S dS.dual ≫ (braid dR.dual R ⊗ₘ braid dS.dual S) ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⊗≫
      cyclicShift R dR.dual S dS.dual ◁ (neckSnk dS dR).hom ▷ lunit (unitObj B) ⊗≫
      (ShadowEvents.sinkPhase dR.braided dS.braided).inv ⊗≫
      𝟙 (ShadowEvents.halfOpenTail dR.braided dS.braided))
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv]
  calc _ = 𝟙 (halfOpenTailMirror dR dS) ⊗≫ (sinkPhaseMirror dR dS).hom ⊗≫ (sinksPastBlock dR dS).hom ⊗≫
          (cyclicShiftMirrorBraid S dS.dual R dR.dual).inv ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⊗≫
          braid (dR.dual ⊗ S) (dS.dual ⊗ R) ◁ (cyclicShiftMirrorAsBraided S dS.dual R dR.dual).hom ▷
            ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⊗≫
          ((braidNat (braid dR.dual S) (braid dS.dual R)).inv ▷
              (cyclicShift R dR.dual S dS.dual ≫ (braid dR.dual R ⊗ₘ braid dS.dual S) ≫ (dR.ev ⊗ₘ dS.ev) ≫
                lunit (unitObj B)) ≫
            ((braid dR.dual S ⊗ₘ braid dS.dual R) ≫ braid (S ⊗ dR.dual) (R ⊗ dS.dual)) ◁
              (𝟙 (cyclicShift R dR.dual S dS.dual ≫ (braid dR.dual R ⊗ₘ braid dS.dual S) ≫ (dR.ev ⊗ₘ dS.ev) ≫
                  lunit (unitObj B)) ⊗≫
                cyclicShift R dR.dual S dS.dual ◁ (neckSnk dS dR).hom ▷ lunit (unitObj B) ⊗≫
                (ShadowEvents.sinkPhase dR.braided dS.braided).inv ⊗≫
                𝟙 (ShadowEvents.halfOpenTail dR.braided dS.braided))) ⊗≫
          𝟙 ((braid dR.dual S ⊗ₘ braid dS.dual R) ≫ braid (S ⊗ dR.dual) (R ⊗ dS.dual) ≫
            ShadowEvents.halfOpenTail dR.braided dS.braided) := by
        bicategory
    _ = 𝟙 (halfOpenTailMirror dR dS) ⊗≫ (sinkPhaseMirror dR dS).hom ⊗≫ (sinksPastBlock dR dS).hom ⊗≫
          (cyclicShiftMirrorBraid S dS.dual R dR.dual).inv ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⊗≫
          braid (dR.dual ⊗ S) (dS.dual ⊗ R) ◁ (cyclicShiftMirrorAsBraided S dS.dual R dR.dual).hom ▷
            ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⊗≫
          ((braid (dR.dual ⊗ S) (dS.dual ⊗ R) ≫ (braid dS.dual R ⊗ₘ braid dR.dual S)) ◁
              (𝟙 (cyclicShift R dR.dual S dS.dual ≫ (braid dR.dual R ⊗ₘ braid dS.dual S) ≫ (dR.ev ⊗ₘ dS.ev) ≫
                  lunit (unitObj B)) ⊗≫
                cyclicShift R dR.dual S dS.dual ◁ (neckSnk dS dR).hom ▷ lunit (unitObj B) ⊗≫
                (ShadowEvents.sinkPhase dR.braided dS.braided).inv ⊗≫
                𝟙 (ShadowEvents.halfOpenTail dR.braided dS.braided)) ≫
            (braidNat (braid dR.dual S) (braid dS.dual R)).inv ▷ ShadowEvents.halfOpenTail dR.braided dS.braided) ⊗≫
          𝟙 ((braid dR.dual S ⊗ₘ braid dS.dual R) ≫ braid (S ⊗ dR.dual) (R ⊗ dS.dual) ≫
            ShadowEvents.halfOpenTail dR.braided dS.braided) := by
        rw [ex]
    _ = _ := by bicategory

/-- **(J) from (J′) and the passenger square (P)**. -/
theorem tailJunction_of_prime (hP : SinksPastBlockSquare dR dS) (hJ : TailJunctionPrime dR dS) :
    TailJunction dR dS := by
  unfold TailJunction
  unfold TailJunctionPrime at hJ
  rw [tailBridgeSlidesB_eq_prime, tailBridgeFrames_eq_prime dR dS hP, hJ]

end ShadowEventsUpper

end Cattrace
