import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic

/-!
# The sink square at `χ`: a sink carried over a tensor `R ⊗ R'` against the sink carried over `R` and back over `R'`

A statement module (typed by SHEAF G4 hand UF, 2026-12-02): definitions and one proposition, no theorem. Three 0-cells `V, R, R'` and
two arbitrary 1-cells `e : V ⟶ I`, `f : R ⊗ R' ⟶ I` of a weak symmetric monoidal bicategory; the module is typed over
`[SymmetricMonoidalBicategoryWeak B]`. No event, no datum, no triangle 2-cell. Letters: `W = R ⊗ R'`; `I` is the unit 0-cell, `U_X` the
identity 1-cell, `b` the braiding, `a`, `a•` the associator and its adjoint inverse, `L_X`, `R_X` the left and the right unitor at a
0-cell `X` (so `R_R` is the right unitor at the 0-cell `R`), `ν` the syllepsis, `⊙` the composition of 1-cells in diagrammatic order.

`χ(V,R,R')` is the cell `chiBlock V R R'` of `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore`: the block `V` carried
over `R ⊗ R'` is `V` over `R`, then `R ⊗ V` over `R'`, with the crossing of `R'` and `R` undone. It is the second step of the slide core
of the junction square of the tail of the half-open necklace; there the letters are `V = S ⊗ S'`, `e = e_S`, `f = e_R`, the sinks of
two raw upper events (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideSinkAssembly`). The square of this module carries
the two sinks through that step.

## Definitions

* `chiTail V R R' = b_{R⊗V,R'} ⊙ a•_{R',R,V} ⊙ (b_{R',R} ⊗ U_V)`, and
  `chiStep V R R' : a_{V,R,R'} ⊙ b_{V,W} ≅ (b_{V,R} ⊗ U_{R'}) ⊙ chiTail V R R'` — `chiBlock V R R'` behind `a_{V,R,R'}`, then the unit of
  `a_{V,R,R'}` inverted (`a_{V,R,R'} ⊙ a•_{V,R,R'}` cancelled). One syllepsis, `ν_{R,R'}⁻¹`.
* `sinkOverTensor e f : ((e ⊗ U_R) ⊗ U_{R'}) ⊙ (L_R ⊗ U_{R'}) ⊙ f ≅ (a_{V,R,R'} ⊙ b_{V,W}) ⊙ (f ⊗ e) ⊙ L_I` — the sink `e` carried over the block
  `W`, the sink `f` a passenger. Seven steps: the unit of `a_{V,R,R'}`; the naturality of `a•` at `(e, U_R, U_{R'})` inverted, with the
  unit constraint `tensorIdRight e R R'`; `leftTwoUnitorAssocInv R R'`; `(lunitNat f)⁻¹`; `blockUnitMerge e f`; `(braidUnitLunitIso)⁻¹`,
  which puts `b_{I,I}` before `L_I`; the pseudonaturality square `braidNat e f` of the braiding. No syllepsis.
* `sinkSlideRight e R' : ((e ⊗ U_R) ⊗ U_{R'}) ⊙ (L_R ⊗ U_{R'}) ≅ (b_{V,R} ⊗ U_{R'}) ⊙ ((U_R ⊗ e) ⊗ U_{R'}) ⊙ (R_R ⊗ U_{R'})` — the sink slide
  `sinkSlideUp e R` (`Cattrace.Bicategory.Monoidal.NecklaceMoves`) under `− ⊗ U_{R'}`, a tensorator before it and two after it.
* `nuStep f : f ≅ b_{R,R'} ⊙ b_{R',R} ⊙ f` — `ν_{R,R'}⁻¹` before the sink `f`.
* `sinkBackTail e f : (U_{R'} ⊗ (U_R ⊗ e)) ⊙ (U_{R'} ⊗ R_R) ⊙ b_{R',R} ⊙ f ≅ a•_{R',R,V} ⊙ (b_{R',R} ⊗ U_V) ⊙ (f ⊗ e) ⊙ L_I` — eight steps,
  structure only: the counit of `a_{R',R,V}` inverted; `k16Gen R' R e`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells`); `(rightTwoUnitor R' R)⁻¹`; `(runitNat (braid R' R))⁻¹`; the
  interchange of `e` and `b_{R',R}` (`unitBlockMerge (braid R' R) e`, then `blockUnitMerge (braid R' R) e` inverted;
  `Cattrace.Bicategory.Monoidal.ShadowRearrangement`); `(runitNat f)⁻¹`; `unitBlockMerge f e`; `unitorsAgreeIso` inverted, from `R_I`
  to `L_I`.
* `sinkBack e f : ((U_R ⊗ e) ⊗ U_{R'}) ⊙ (R_R ⊗ U_{R'}) ⊙ b_{R,R'} ⊙ b_{R',R} ⊙ f ≅ chiTail V R R' ⊙ (f ⊗ e) ⊙ L_I` — `R ⊗ sink` carried back
  over `R'`: the pseudonaturality square of the braiding at `((U_R ⊗ e) ⊙ R_R, U_{R'})` between two tensorators, then
  `sinkBackTail e f` behind `b_{R⊗V,R'}`. No syllepsis.
* `sinkChiRhs e f` — from the source of `sinkOverTensor e f` to `((b_{V,R} ⊗ U_{R'}) ⊙ chiTail V R R') ⊙ (f ⊗ e) ⊙ L_I`: `sinkSlideRight e R'`
  before `f`, then `nuStep f`, then `sinkBack e f` behind `b_{V,R} ⊗ U_{R'}`.

## The statement

`SinkChiSquare e f : Prop := sinkOverTensor e f ≪≫ whiskerRightIso (chiStep V R R') ((f ⊗ e) ⊙ L_I) = sinkChiRhs e f` — the sink carried
over the block `R ⊗ R'` and then `χ(V,R,R')` is the sink carried over `R`, `ν_{R,R'}⁻¹`, and `R ⊗ sink` carried back over `R'`. Each side
holds one syllepsis, `ν_{R,R'}⁻¹`: on the left in `chiBlock`, on the right in `nuStep`. The unit cells of the braiding are
`braidUnitBetaIso` on the left (in `braidUnitLunitIso`) and `braidUnitUIso R` on the right (in `sinkSlideUp`).

The module proves nothing. The proposition is proved as `sinkChiSquare` in
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.Closed` from ONE hypothesis, `BraidNatRunitTensorWeak R R'`
(`Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorTensor`: the pseudonaturality square of the braiding at the right unitor of its
first variable, against the unit cell `u` at a tensor); without that hypothesis it holds up to one automorphism of the letter
`L_R ⊗ U_{R'}`, the theorem `sinkChiSquare_defect` of
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.Defect.SinkChiSquareDefect`.

**Source.** No document states it. It is one of the four squares into which
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideSinkAssembly` cuts the sink square of the junction, a step of the direct
route for the weak big square.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The tail of `χ(V,R,R')` behind `b_{V,R} ⊗ U_{R'}`: `b_{R⊗V,R'} ⊙ a•_{R',R,V} ⊙ (b_{R',R} ⊗ U_V)`. -/
abbrev chiTail (V R R' : B) : (R ⊗ V) ⊗ R' ⟶ (R ⊗ R') ⊗ V :=
  braid (R ⊗ V) R' ≫ assocInv R' R V ≫ (braid R' R ⊗ₘ 𝟙 V)

/-- `χ(V,R,R')` behind `a_{V,R,R'}`, with `a_{V,R,R'} ⊙ a•_{V,R,R'}` cancelled. Syllepsis `ν_{R,R'}⁻¹`. -/
def chiStep (V R R' : B) :
    assoc V R R' ≫ braid V (R ⊗ R') ≅ (braid V R ⊗ₘ 𝟙 R') ≫ chiTail V R R' :=
  whiskerLeftIso (assoc V R R') (chiBlock V R R') ≪⊗≫
    whiskerRightIso (assocUnit V R R').symm ((braid V R ⊗ₘ 𝟙 R') ≫ chiTail V R R') ≪⊗≫
    Iso.refl _

variable {V R R' : B} (e : V ⟶ unitObj B) (f : R ⊗ R' ⟶ unitObj B)

/-- **The sink `e` carried over the block `R ⊗ R'`**, the sink `f` a passenger (module docstring). No syllepsis; no triangle 2-cell. -/
def sinkOverTensor :
    ((e ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (lunit R ⊗ₘ 𝟙 R') ≫ f ≅
      (assoc V R R' ≫ braid V (R ⊗ R')) ≫ (f ⊗ₘ e) ≫ lunit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocUnit V R R') (((e ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (lunit R ⊗ₘ 𝟙 R') ≫ f) ≪⊗≫
    whiskerLeftIso (assoc V R R')
      (whiskerRightIso
        ((assocInvNat e (𝟙 R) (𝟙 R')).symm ≪≫ whiskerRightIso (tensorIdRight e R R') (assocInv (unitObj B) R R'))
        ((lunit R ⊗ₘ 𝟙 R') ≫ f)) ≪⊗≫
    whiskerLeftIso (assoc V R R' ≫ (e ⊗ₘ 𝟙 (R ⊗ R'))) (whiskerRightIso (leftTwoUnitorAssocInv R R') f) ≪⊗≫
    whiskerLeftIso (assoc V R R' ≫ (e ⊗ₘ 𝟙 (R ⊗ R'))) (lunitNat f).symm ≪⊗≫
    whiskerLeftIso (assoc V R R') (whiskerRightIso (blockUnitMerge e f) (lunit (unitObj B))) ≪⊗≫
    whiskerLeftIso (assoc V R R' ≫ (e ⊗ₘ f)) (braidUnitLunitIso (B := B)).symm ≪⊗≫
    whiskerLeftIso (assoc V R R') (whiskerRightIso (braidNat e f) (lunit (unitObj B))) ≪⊗≫
    Iso.refl _

/-- `sinkSlideUp e R` under `− ⊗ U_{R'}` (a tensorator before it, two after it). -/
def sinkSlideRight (R' : B) :
    ((e ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (lunit R ⊗ₘ 𝟙 R') ≅
      (braid V R ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ e) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') :=
  tensorRightComp (e ⊗ₘ 𝟙 R) (lunit R) R' ≪≫
    (tensorFun B).map₂Iso (Iso.prod (sinkSlideUp e R) (Iso.refl (𝟙 R'))) ≪≫
    (tensorRightComp (braid V R) ((𝟙 R ⊗ₘ e) ≫ runit R) R').symm ≪≫
    whiskerLeftIso (braid V R ⊗ₘ 𝟙 R') (tensorRightComp (𝟙 R ⊗ₘ e) (runit R) R').symm

/-- `ν_{R,R'}⁻¹ : f ≅ b_{R,R'} ⊙ b_{R',R} ⊙ f` before the sink `f`. -/
def nuStep : f ≅ braid R R' ≫ braid R' R ≫ f :=
  (λ_ f).symm ≪≫ whiskerRightIso (syllepsis R R').symm f ≪≫ α_ (braid R R') (braid R' R) f

/-- The evaluator cells of the pair `(b_{R',R} ⊙ f, e)` behind `b_{R⊗V,R'}` (module docstring). Structure only. -/
def sinkBackTail :
    (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ e)) ≫ (𝟙 R' ⊗ₘ runit R) ≫ braid R' R ≫ f ≅
      assocInv R' R V ≫ (braid R' R ⊗ₘ 𝟙 V) ≫ (f ⊗ₘ e) ≫ lunit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocCounit R' R V).symm
      ((𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ e)) ≫ (𝟙 R' ⊗ₘ runit R) ≫ braid R' R ≫ f) ≪⊗≫
    whiskerLeftIso (assocInv R' R V)
      (whiskerRightIso (k16Gen R' R e) ((𝟙 R' ⊗ₘ runit R) ≫ braid R' R ≫ f)) ≪⊗≫
    whiskerLeftIso (assocInv R' R V ≫ (𝟙 (R' ⊗ R) ⊗ₘ e))
      (whiskerRightIso (rightTwoUnitor R' R).symm (braid R' R ≫ f)) ≪⊗≫
    whiskerLeftIso (assocInv R' R V ≫ (𝟙 (R' ⊗ R) ⊗ₘ e))
      (whiskerRightIso (runitNat (braid R' R)).symm f) ≪⊗≫
    whiskerLeftIso (assocInv R' R V)
      (whiskerRightIso (unitBlockMerge (braid R' R) e ≪≫ (blockUnitMerge (braid R' R) e).symm)
        (runit (R ⊗ R') ≫ f)) ≪⊗≫
    whiskerLeftIso (assocInv R' R V ≫ (braid R' R ⊗ₘ 𝟙 V) ≫ (𝟙 (R ⊗ R') ⊗ₘ e)) (runitNat f).symm ≪⊗≫
    whiskerLeftIso (assocInv R' R V ≫ (braid R' R ⊗ₘ 𝟙 V))
      (whiskerRightIso (unitBlockMerge f e) (runit (unitObj B))) ≪⊗≫
    whiskerLeftIso (assocInv R' R V ≫ (braid R' R ⊗ₘ 𝟙 V) ≫ (f ⊗ₘ e)) (unitorsAgreeIso (B := B)).symm ≪⊗≫
    Iso.refl _

/-- **`R ⊗ sink` carried back over `R'`**: `b_{((U_R ⊗ e) ≫ R_R, U_{R'})}` between two tensorators, then `sinkBackTail`. No syllepsis. -/
def sinkBack :
    ((𝟙 R ⊗ₘ e) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R') ≫ braid R R' ≫ braid R' R ≫ f ≅
      chiTail V R R' ≫ (f ⊗ₘ e) ≫ lunit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorRightComp (𝟙 R ⊗ₘ e) (runit R) R') (braid R R' ≫ braid R' R ≫ f) ≪⊗≫
    whiskerRightIso (braidNat ((𝟙 R ⊗ₘ e) ≫ runit R) (𝟙 R')) (braid R' R ≫ f) ≪⊗≫
    whiskerLeftIso (braid (R ⊗ V) R')
      (whiskerRightIso (tensorLeftComp R' (𝟙 R ⊗ₘ e) (runit R)).symm (braid R' R ≫ f)) ≪⊗≫
    whiskerLeftIso (braid (R ⊗ V) R') (sinkBackTail e f) ≪⊗≫
    Iso.refl _

/-- The slide side of the sink square at `χ`: the sink over `R` (`sinkSlideRight`), `ν_{R,R'}⁻¹` (`nuStep`), `R ⊗ sink` back over `R'`
(`sinkBack`). -/
def sinkChiRhs :
    ((e ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (lunit R ⊗ₘ 𝟙 R') ≫ f ≅
      ((braid V R ⊗ₘ 𝟙 R') ≫ chiTail V R R') ≫ (f ⊗ₘ e) ≫ lunit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (sinkSlideRight e R') f ≪⊗≫
    whiskerLeftIso ((braid V R ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ e) ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R')) (nuStep f) ≪⊗≫
    whiskerLeftIso (braid V R ⊗ₘ 𝟙 R') (sinkBack e f) ≪⊗≫
    Iso.refl _

/-- **The sink square at `χ`** (a proposition; NOT proved here): the sink carried over the block `R ⊗ R'` and
then `χ(V,R,R')` is the sink carried over `R`, `ν_{R,R'}⁻¹`, and `R ⊗ sink` carried back over `R'`. Arbitrary 1-cells `e`, `f`;
one syllepsis on each side; no triangle 2-cell. -/
def SinkChiSquare : Prop :=
  sinkOverTensor e f ≪≫ whiskerRightIso (chiStep V R R') ((f ⊗ₘ e) ≫ lunit (unitObj B)) = sinkChiRhs e f

end BraidedMonoidalBicategory

end Cattrace
