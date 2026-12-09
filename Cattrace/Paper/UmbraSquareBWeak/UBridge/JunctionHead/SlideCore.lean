import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk
import Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Basic
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic

/-!
# The event-free core of the junction square: `JPrimeCore R R' S S'`

A statement module (typed by SHEAF G4 hand UF, 2026-12-02): definitions and one proposition, no theorem. Four free 0-cells
`R R' S S'` of a weak symmetric monoidal bicategory, `[SymmetricMonoidalBicategoryWeak B]`: no 1-cell parameter, no event, no datum,
no unit object, no triangle 2-cell. Letters: `V = S ⊗ S'`, `W = R ⊗ R'`, `Z = R' ⊗ S`; `U` is the identity 1-cell, `b` the braiding,
`a`, `a•` the associator and its adjoint inverse, `ν` the syllepsis; `P_{R,S} = cyclicShift R R' S S'` and
`P^{mir}_{R,S} = cyclicShiftMirror R R' S S'` are the two cyclic-shift words.

The junction square of the tail of the half-open necklace (`TailJunctionPrime`,
`Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction`) compares a slide chain with a frames chain; both carry the sinks of the
two events. This module states what is left of that square when the sinks are removed.

## Definitions

* `chiBlock V Z X : b_{V,Z⊗X} ≅ a•_{V,Z,X} ⊙ (b_{V,Z} ⊗ U_X) ⊙ b_{Z⊗V,X} ⊙ a•_{X,Z,V} ⊙ (b_{X,Z} ⊗ U_V)` — the three-object cell `χ`: a block
  `V` carried over `Z ⊗ X` is `V` over `Z`, then `Z ⊗ V` over `X`, with the crossing of `X` and `Z` undone: `hexRVar₁ V Z X`,
  `ν_{Z,X}⁻¹ ⊗ U_V`, the unit of `a_{X,Z,V}`, `(hexSVar₁ Z V X)⁻¹`. One syllepsis, `ν_{Z,X}⁻¹`. Every cell sees `V` as ONE block.
* `slideHead`, `slideRest`, `slideJoin` — the letters of the slide words in front of and behind the crossings that the steps act on.
* `slideCore R R' S S' : P^{mir}_{R,S} ⊙ b_{V,W} ≅ b_{Z,S'⊗R} ⊙ (b_{S',R} ⊗ b_{R',S}) ⊙ P_{R,S} ⊙ (b_{R',R} ⊗ b_{S',S})` — the slide chain of the
  junction square with its sinks removed, six steps `slideCoreStep₁`, …, `slideCoreStep₆`:
  (1) `(pentagonInvPairMirror S S' R R')⁻¹` and the counit of `a_{V,R,R'}` inverted (structure only);
  (2) `chiBlock V R R'`, then `a_{V,R,R'} ⊙ a•_{V,R,R'}` cancelled;
  (3) `zbThetaSnkRight S S' R R'`: the cell `Cattrace.ZigzagBraided.zbThetaSnk S S' R`
  (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk`) under `− ⊗ U_{R'}` — the block `V` is split behind `R`;
  (4) `delta4BHead R R' S S'`, the head of the four-strand structural cell;
  (5) `braidUnsplit R R' S S'`: the pseudonaturality square of `b` at `(a_{R,S',S} ≫ (U_R ⊗ b_{S',S}), U_{R'})` between two tensorators;
  (6) `slideTail R R' S S'`: `pentagonInvPair R' R S' S`, the naturality of `a` at `(U_{R'}, U_R, b_{S',S})`, the unit of `a_{R',R,V}`
  inverted, the tensorator (structure only).
  Two syllepses: `ν_{R,R'}⁻¹` (in `χ`), `ν_{S,S'}⁻¹` (in `zbThetaSnk`).
* `jPrimeFrames R R' S S'` — the frames side, with the same source and target: the inverse of the mirror cyclic-shift braid
  `cyclicShiftMirrorBraid S S' R R'` (`Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror`), then
  `cyclicShiftMirrorAsBraided S S' R R'` (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Basic`) behind `b_{Z,S'⊗R}`. Four
  syllepses: `ν_{R',V}`, `ν_{Z,S'}⁻¹`, `ν_{R',S}⁻¹`, `ν_{R,R'}⁻¹`.

## The statement

`JPrimeCore R R' S S' : Prop := jPrimeFrames R R' S S' = slideCore R R' S S'` — the event-free core of the junction. It is cut into a
block square and a head core in `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JPrimeCoreParts` and proved as `jPrimeCore`
in `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JPrimeCoreClosed`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **χ**, three 0-cells: a block `V` carried over `Z ⊗ X` is `V` over `Z`, then `Z ⊗ V` over `X`, then the crossing `X×Z` undone —
`hexRVar₁ V Z X`, `ν_{Z,X}⁻¹ ⊗ U_V`, the unit of `a_{X,Z,V}`, `(hexSVar₁ Z V X)⁻¹`. Syllepsis `ν_{Z,X}⁻¹`; no triangle 2-cell. -/
def chiBlock (V Z X : B) :
    braid V (Z ⊗ X) ≅
      assocInv V Z X ≫ (braid V Z ⊗ₘ 𝟙 X) ≫ braid (Z ⊗ V) X ≫ assocInv X Z V ≫ (braid X Z ⊗ₘ 𝟙 V) :=
  hexRVar₁ V Z X ≪⊗≫
    whiskerLeftIso (assocInv V Z X ≫ (braid V Z ⊗ₘ 𝟙 X) ≫ assoc Z V X ≫ (𝟙 Z ⊗ₘ braid V X) ≫ assocInv Z X V)
      (whiskerRightEquivCounit (syllepsis Z X) V).symm ≪⊗≫
    whiskerLeftIso (assocInv V Z X ≫ (braid V Z ⊗ₘ 𝟙 X) ≫ assoc Z V X ≫ (𝟙 Z ⊗ₘ braid V X) ≫ assocInv Z X V ≫
        (braid Z X ⊗ₘ 𝟙 V))
      (whiskerRightIso (assocUnit X Z V) (braid X Z ⊗ₘ 𝟙 V)) ≪⊗≫
    whiskerLeftIso (assocInv V Z X ≫ (braid V Z ⊗ₘ 𝟙 X))
      (whiskerRightIso (hexSVar₁ Z V X).symm (assocInv X Z V ≫ (braid X Z ⊗ₘ 𝟙 V))) ≪⊗≫
    Iso.refl _

/-- The head of the slide words: `a_{R',S,S'⊗R} ⊙ b_{R',S⊗(S'⊗R)} ⊙ (a•_{S,S',R} ⊗ U_{R'})` (the head of `tailSlideWord₁`). -/
abbrev slideHead (R R' S S' : B) : (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ ((S ⊗ S') ⊗ R) ⊗ R' :=
  assoc R' S (S' ⊗ R) ≫ braid R' (S ⊗ (S' ⊗ R)) ≫ (assocInv S S' R ⊗ₘ 𝟙 R')

/-- The rest of the slide words behind the block crossing of `R ⊗ V` and `R'`: `b_{R⊗V,R'} ⊙ a•_{R',R,V} ⊙ (b_{R',R} ⊗ U_V)`. -/
abbrev slideRest (R R' S S' : B) : (R ⊗ (S ⊗ S')) ⊗ R' ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  braid (R ⊗ (S ⊗ S')) R' ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))

/-- The two letters that carry `(R ⊗ S') ⊗ S` to `R ⊗ V`: `(a_{R,S',S} ⊗ U_{R'}) ⊙ ((U_R ⊗ b_{S',S}) ⊗ U_{R'})`. -/
abbrev slideJoin (R R' S S' : B) : ((R ⊗ S') ⊗ S) ⊗ R' ⟶ (R ⊗ (S ⊗ S')) ⊗ R' :=
  (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')

/-- Step 1 of the slide core: `P^{mir}_{R,S} ⊙ b_{V,W} ≅ slideHead ⊙ a_{V,R,R'} ⊙ b_{V,W}` — the counit of `a_{V,R,R'}` inverted and
`(pentagonInvPairMirror S S' R R')⁻¹`. Structure only. -/
def slideCoreStep₁ (R R' S S' : B) :
    cyclicShiftMirror R R' S S' ≫ braid (S ⊗ S') (R ⊗ R') ≅
      slideHead R R' S S' ≫ assoc (S ⊗ S') R R' ≫ braid (S ⊗ S') (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫
        assocInv S S' (R ⊗ R'))
      (whiskerRightIso (assocCounit (S ⊗ S') R R').symm (braid (S ⊗ S') (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ braid R' (S ⊗ (S' ⊗ R)))
      (whiskerRightIso (pentagonInvPairMirror S S' R R').symm (assoc (S ⊗ S') R R' ≫ braid (S ⊗ S') (R ⊗ R'))) ≪⊗≫
    Iso.refl _

/-- Step 2 of the slide core: `χ(V,R,R')` behind `slideHead ⊙ a_{V,R,R'}`, then `a_{V,R,R'} ⊙ a•_{V,R,R'}` cancelled. -/
def slideCoreStep₂ (R R' S S' : B) :
    slideHead R R' S S' ≫ assoc (S ⊗ S') R R' ≫ braid (S ⊗ S') (R ⊗ R') ≅
      slideHead R R' S S' ≫ (braid (S ⊗ S') R ⊗ₘ 𝟙 R') ≫ slideRest R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (slideHead R R' S S' ≫ assoc (S ⊗ S') R R') (chiBlock (S ⊗ S') R R') ≪⊗≫
    whiskerLeftIso (slideHead R R' S S')
      (whiskerRightIso (assocUnit (S ⊗ S') R R').symm ((braid (S ⊗ S') R ⊗ₘ 𝟙 R') ≫ slideRest R R' S S')) ≪⊗≫
    Iso.refl _

/-- `Cattrace.ZigzagBraided.zbThetaSnk S S' R` under `− ⊗ U_{R'}` (two tensorators before it, three after it). -/
def zbThetaSnkRight (S S' R R' : B) :
    (assocInv S S' R ⊗ₘ 𝟙 R') ≫ (braid (S ⊗ S') R ⊗ₘ 𝟙 R') ≅
      (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫
        ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') :=
  tensorRightComp (assocInv S S' R) (braid (S ⊗ S') R) R' ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Cattrace.ZigzagBraided.zbThetaSnk S S' R) (Iso.refl (𝟙 R'))) ≪≫
    (tensorRightComp (braid S (S' ⊗ R)) ((braid S' R ⊗ₘ 𝟙 S) ≫ assoc R S' S ≫ (𝟙 R ⊗ₘ braid S' S)) R').symm ≪≫
    whiskerLeftIso (braid S (S' ⊗ R) ⊗ₘ 𝟙 R')
      ((tensorRightComp (braid S' R ⊗ₘ 𝟙 S) (assoc R S' S ≫ (𝟙 R ⊗ₘ braid S' S)) R').symm ≪≫
        whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') (tensorRightComp (assoc R S' S) (𝟙 R ⊗ₘ braid S' S) R').symm)

/-- Step 3 of the slide core: `zbThetaSnk S S' R ⊗ U_{R'}` — the block `V` is split behind `R` (it holds `ν_{S,S'}⁻¹`). -/
def slideCoreStep₃ (R R' S S' : B) :
    slideHead R R' S S' ≫ (braid (S ⊗ S') R ⊗ₘ 𝟙 R') ≫ slideRest R R' S S' ≅
      delta4Src R R' S S' ≫ slideJoin R R' S S' ≫ slideRest R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ braid R' (S ⊗ (S' ⊗ R)))
      (whiskerRightIso (zbThetaSnkRight S S' R R') (slideRest R R' S S')) ≪⊗≫
    Iso.refl _

/-- Step 4 of the slide core: `delta4BHead R R' S S'`, the head of the four-strand structural cell `δ₄`. -/
def slideCoreStep₄ (R R' S S' : B) :
    delta4Src R R' S S' ≫ slideJoin R R' S S' ≫ slideRest R R' S S' ≅
      delta4Mid R R' S S' ≫ slideJoin R R' S S' ≫ slideRest R R' S S' :=
  whiskerRightIso (delta4BHead R R' S S') (slideJoin R R' S S' ≫ slideRest R R' S S')

/-- The pseudonaturality square of `b` at `(a_{R,S',S} ≫ (R ⊗ b_{S',S}), U_{R'})` between two tensorators. -/
def braidUnsplit (R R' S S' : B) :
    slideJoin R R' S S' ≫ braid (R ⊗ (S ⊗ S')) R' ≅
      braid ((R ⊗ S') ⊗ S) R' ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorRightComp (assoc R S' S) (𝟙 R ⊗ₘ braid S' S) R') (braid (R ⊗ (S ⊗ S')) R') ≪⊗≫
    braidNat (assoc R S' S ≫ (𝟙 R ⊗ₘ braid S' S)) (𝟙 R') ≪⊗≫
    whiskerLeftIso (braid ((R ⊗ S') ⊗ S) R') (tensorLeftComp R' (assoc R S' S) (𝟙 R ⊗ₘ braid S' S)).symm ≪⊗≫
    Iso.refl _

/-- Step 5 of the slide core: `braidUnsplit` behind `delta4Mid`. -/
def slideCoreStep₅ (R R' S S' : B) :
    delta4Mid R R' S S' ≫ slideJoin R R' S S' ≫ slideRest R R' S S' ≅
      delta4Mid R R' S S' ≫ braid ((R ⊗ S') ⊗ S) R' ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫
        assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (delta4Mid R R' S S')
      (whiskerRightIso (braidUnsplit R R' S S') (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

/-- The tail of the slide core: `(U_{R'} ⊗ a_{R,S',S}) ⊙ (U_{R'} ⊗ (U_R ⊗ b_{S',S})) ⊙ a•_{R',R,V} ⊙ (b_{R',R} ⊗ U_V) ≅ a•_{R',R⊗S',S} ⊙
(a•_{R',R,S'} ⊗ U_S) ⊙ a_{R'⊗R,S',S} ⊙ (b_{R',R} ⊗ b_{S',S})` — `pentagonInvPair R' R S' S`, the naturality of `a` at `(U_{R'}, U_R, b_{S',S})`
with the unit constraint, the unit of `a_{R',R,V}` inverted, the tensorator. Structure only. -/
def slideTail (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (pentagonInvPair R' R S' S)
      ((𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)
      (whiskerRightIso
        ((assocNat (𝟙 R') (𝟙 R) (braid S' S)).symm ≪≫
          whiskerRightIso (tensorIdLeft R' R (braid S' S)) (assoc R' R (S ⊗ S')))
        (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫
        (𝟙 (R' ⊗ R) ⊗ₘ braid S' S))
      (whiskerRightIso (assocUnit R' R (S ⊗ S')).symm (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)
      (unitBlockMerge (braid R' R) (braid S' S)) ≪⊗≫
    Iso.refl _

/-- Step 6 of the slide core: `slideTail` behind `delta4Mid ⊙ b_{(R⊗S')⊗S,R'}`; the target is the necklace word
`b_{Z,S'⊗R} ⊙ (b_{S',R} ⊗ b_{R',S}) ⊙ P_{R,S} ⊙ (b_{R',R} ⊗ b_{S',S})`. -/
def slideCoreStep₆ (R R' S S' : B) :
    delta4Mid R R' S S' ≫ braid ((R ⊗ S') ⊗ S) R' ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫
        assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      braid (R' ⊗ S) (S' ⊗ R) ≫ (braid S' R ⊗ₘ braid R' S) ≫ cyclicShift R R' S S' ≫ (braid R' R ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (delta4Mid R R' S S' ≫ braid ((R ⊗ S') ⊗ S) R') (slideTail R R' S S') ≪⊗≫
    Iso.refl _

/-- **The slide core**: the slide chain of the junction square with its sinks removed (module docstring). Event-free; syllepsis
`ν_{R,R'}⁻¹`, `ν_{S,S'}⁻¹`; no triangle 2-cell. -/
def slideCore (R R' S S' : B) :
    cyclicShiftMirror R R' S S' ≫ braid (S ⊗ S') (R ⊗ R') ≅
      braid (R' ⊗ S) (S' ⊗ R) ≫ (braid S' R ⊗ₘ braid R' S) ≫ cyclicShift R R' S S' ≫ (braid R' R ⊗ₘ braid S' S) :=
  slideCoreStep₁ R R' S S' ≪≫ slideCoreStep₂ R R' S S' ≪≫ slideCoreStep₃ R R' S S' ≪≫ slideCoreStep₄ R R' S S' ≪≫
    slideCoreStep₅ R R' S S' ≪≫ slideCoreStep₆ R R' S S'

/-- **The frames side of the core**: `(Θ^{mir}_{S,R})⁻¹`, then `π_{S,R}` behind `b_{Z,S'⊗R}`. Syllepsis `ν_{R',V}`, `ν_{Z,S'}⁻¹`,
`ν_{R',S}⁻¹`, `ν_{R,R'}⁻¹`; no triangle 2-cell. -/
def jPrimeFrames (R R' S S' : B) :
    cyclicShiftMirror R R' S S' ≫ braid (S ⊗ S') (R ⊗ R') ≅
      braid (R' ⊗ S) (S' ⊗ R) ≫ (braid S' R ⊗ₘ braid R' S) ≫ cyclicShift R R' S S' ≫ (braid R' R ⊗ₘ braid S' S) :=
  (cyclicShiftMirrorBraid S S' R R').symm ≪≫
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R)) (cyclicShiftMirrorAsBraided S S' R R')

/-- **The event-free core of the junction square** (a proposition; proved in another module): the mirror cyclic-shift braid inverted
and `π_{S,R} = cyclicShiftMirrorAsBraided S S' R R'` compose to the slide core. Four 0-cells, no 1-cell parameter; four syllepses on
the left, two on the right; no triangle 2-cell. -/
def JPrimeCore (R R' S S' : B) : Prop :=
  jPrimeFrames R R' S S' = slideCore R R' S S'

end BraidedMonoidalBicategory

end Cattrace
