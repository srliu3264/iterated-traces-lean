import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaSinkPhase
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Necklace
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JPrimeOfCore
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaHalfOpen
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement

/-!
# The sink square of the junction from four squares

A statement module with proved reductions (typed by SHEAF G4 hand UF, 2026-12-02): eleven definitions, three propositions, seven
theorems, no `sorry`. A pair of raw upper events `dR : ShadowEventsUpper R`, `dS : ShadowEventsUpper S` (arbitrary 1-cells: no datum,
no triangle 2-cell) in a weak symmetric monoidal bicategory; the module is typed over `[SymmetricMonoidalBicategoryWeak B]`, the
class its theorems bind. Letters: `R' = dR.dual`, `S' = dS.dual`, `V = S ⊗ S'`, `W = R ⊗ R'`; `e_S = dS.ev`, `e_R = dR.ev` the sinks,
`ê_S = b_{S',S} ⊙ e_S` the braided sink; `I` is the unit 0-cell, `U_X` the identity 1-cell, `b` the braiding, `a` the associator, `L_I`
the left unitor at `I`, `⊙` the composition of 1-cells in diagrammatic order.

The sink square of the junction, `SlideSinkSquare dR dS : tailSlidePrime dR dS = tailFramesSlide dR dS`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JPrimeOfCore`), compares the slide chain of the junction square
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction`) with its frames chain in which the slide core
`slideCore R R' S S'` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore`) stands whiskered by the two sinks. Here the
frames chain is cut along the six steps of the slide core, the slide chain along its four steps, and the square is reduced to four
squares, one of them the sink square at `χ` (`SinkChiSquare`, `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi`).

## Definitions

* `slideSinks dR dS = (e_R ⊗ e_S) ⊙ L_I`, the two sinks side by side;
  `slideTarget dR dS = b_{R'⊗S,S'⊗R} ⊙ (b_{S',R} ⊗ b_{R',S}) ⊙ ShadowEvents.halfOpenTail dR.braided dS.braided`, the target word of both chains.
* `topHead dR dS : halfOpenTailMirror dR dS ≅ (slideHead ⊙ a_{V,R,R'} ⊙ b_{V,W}) ⊙ slideSinks` — the head of the frames chain: the mirror
  sink phase `sinkPhaseMirror dR dS`, the sinks past the block crossing (`sinksPastBlock dR dS`), step 1 of the slide core.
* `topTail dR dS : (delta4Mid ⊙ slideJoin ⊙ slideRest) ⊙ slideSinks ≅ slideTarget` — the tail of the frames chain: steps 5 and 6 of the
  slide core, the tensorator `neckSnk dS dR` merging the pair braidings into the braided sinks, the lower sink phase
  `ShadowEvents.sinkPhase dR.braided dS.braided` inverted.
* `slideGamma dR dS : tailSlideWord₁ dR dS ≅ (slideHead ⊙ a_{V,R,R'} ⊙ b_{V,W}) ⊙ slideSinks` — the sink `e_S` carried over the block `W`,
  `sinkOverTensor e_S e_R`, behind `slideHead`; `slideChiRhs dR dS` — the right side `sinkChiRhs e_S e_R` of the sink square at `χ`
  behind `slideHead`.
* `tailRestIso dR dS : tailRest dR dS ≅ slideJoin ⊙ slideRest ⊙ slideSinks` (the cell `ρ` of the declaration docstrings) — the braided
  sink `ê_S` split into `b_{S',S}` and `e_S` by two tensorators, then `sinkBack e_S e_R` behind `slideJoin`. No syllepsis.
  `rhoSrc dR dS`, `rhoMid dR dS` — `ρ` behind the words `delta4Src R R' S S'`, `delta4Mid R R' S S'` of the four-strand structural cell
  `δ₄` (`delta4BHead`, `Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction`).
* `slideLast dR dS` — the last step of the slide chain, `delta4BHead R R' S S'` before `tailRest dR dS`; `slideKappa dR dS` — the
  coherence isomorphism from `delta4Mid ⊙ tailRest` to `slideTarget`.

## The three squares stated here (propositions)

* `SinkPentagonSquare dR dS : topHead dR dS = tailSlideStep₁ dR dS ≪≫ slideGamma dR dS` — the head of the frames chain is the first step
  of the slide chain (the cell `k14Mirror dR dS`) followed by the sink carried over the block. Proved as `sinkPentagonSquare` in
  `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkPentagon`.
* `SlideThetaSquare dR dS : tailSlideStep₂ dR dS ≪≫ tailSlideStep₃ dR dS ≪≫ rhoSrc dR dS = slideChiRhs dR dS ≪≫ (step 3 of the core,
  whiskered by the sinks)` — the second and the third step of the slide chain, followed by `ρ`, are the right side of the sink square
  at `χ` followed by step 3 of the slide core (`zbThetaSnk S S' R` under `− ⊗ U_{R'}`). Proved as `slideThetaSquare` in
  `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideTheta`.
* `SinkBackSquare dR dS : rhoMid dR dS ≪≫ topTail dR dS = slideKappa dR dS` — `ρ` followed by the tail of the frames chain is the
  coherence isomorphism. Proved as `sinkBackSquare` in `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkBack`.

## Theorems (all proved here)

* `tailFramesSlide_eq` — the frames chain with the slide core is `topHead`, the steps 2, 3, 4 of the core whiskered by the sinks,
  `topTail`; `tailSlidePrime_eq` — the slide chain is its three steps `tailSlideStep₁`, `tailSlideStep₂`, `tailSlideStep₃`, then
  `slideLast` and `slideKappa`. Both by unfolding and the tactic `bicategory`.
* `slideCoreStep₂_eq_chiStep R R' S S'` — step 2 of the slide core is `chiStep V R R'` behind `slideHead` (coherence);
  `slideGamma_trans_step₂ : SinkChiSquare e_S e_R → slideGamma ≪≫ (step 2, whiskered by the sinks) = slideChiRhs` — the sink square at
  `χ` whiskered by `slideHead`.
* `delta4_exchange : slideLast dR dS ≪≫ rhoMid dR dS = rhoSrc dR dS ≪≫ (step 4 of the core, whiskered by the sinks)` — the head of `δ₄`
  against `ρ`: the interchange law (`whisker_exchange`), nothing else.
* `slideSinkSquare_of_squares : SinkPentagonSquare dR dS → SinkChiSquare e_S e_R → SlideThetaSquare dR dS → SinkBackSquare dR dS →
  SlideSinkSquare dR dS` — algebra of isomorphisms on the two cut chains, with the two lemmas above.
* `tailJunctionPrime_of_squares : JPrimeCore R R' S S' → (the four squares) → TailJunctionPrime dR dS` — the junction square from its
  event-free core and the four squares, by `tailJunctionPrime_of_core` of
  `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JPrimeOfCore`.

No axiom of the monoidal structure is used in this module: the proofs are coherence of `⊙`, the interchange law and algebra of
isomorphisms.

**Source.** No document states it; it is the cut of the sink square of the junction, a step of the direct route for the weak big
square.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S)

/-- The two sinks side by side behind the necklace words: `(e_R ⊗ e_S) ⊙ L_I`. -/
abbrev slideSinks : (R ⊗ dR.dual) ⊗ (S ⊗ dS.dual) ⟶ unitObj B :=
  (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)

/-- The target word of the junction square: `b_{R'⊗S,S'⊗R} ⊙ (b_{S',R} ⊗ b_{R',S}) ⊙ T̂`, `T̂` the tail of the half-open lower word at the
braided events. -/
abbrev slideTarget : (dR.dual ⊗ S) ⊗ (dS.dual ⊗ R) ⟶ unitObj B :=
  braid (dR.dual ⊗ S) (dS.dual ⊗ R) ≫ (braid dS.dual R ⊗ₘ braid dR.dual S) ≫
    ShadowEvents.halfOpenTail dR.braided dS.braided

/-! ### The frames chain, cut along the slide core -/

/-- The head of the frames chain: the mirror sink phase, the sinks past the block crossing, step 1 of the slide core. -/
def topHead : halfOpenTailMirror dR dS ≅
    (slideHead R dR.dual S dS.dual ≫ assoc (S ⊗ dS.dual) R dR.dual ≫ braid (S ⊗ dS.dual) (R ⊗ dR.dual)) ≫
      slideSinks dR dS :=
  sinkPhaseMirror dR dS ≪≫ sinksPastBlock dR dS ≪⊗≫
    whiskerRightIso (slideCoreStep₁ R dR.dual S dS.dual) (slideSinks dR dS) ≪⊗≫ Iso.refl _

/-- The tail of the frames chain: steps 5, 6 of the slide core, the tensorator merging the pair braidings into the braided sinks,
the lower sink phase at the braided events inverted. -/
def topTail :
    (delta4Mid R dR.dual S dS.dual ≫ slideJoin R dR.dual S dS.dual ≫ slideRest R dR.dual S dS.dual) ≫ slideSinks dR dS ≅
      slideTarget dR dS :=
  whiskerRightIso (slideCoreStep₅ R dR.dual S dS.dual) (slideSinks dR dS) ≪≫
    whiskerRightIso (slideCoreStep₆ R dR.dual S dS.dual) (slideSinks dR dS) ≪⊗≫
    whiskerLeftIso (braid (dR.dual ⊗ S) (dS.dual ⊗ R) ≫ (braid dS.dual R ⊗ₘ braid dR.dual S) ≫
        cyclicShift R dR.dual S dS.dual) (whiskerRightIso (neckSnk dS dR) (lunit (unitObj B))) ≪⊗≫
    whiskerLeftIso (braid (dR.dual ⊗ S) (dS.dual ⊗ R) ≫ (braid dS.dual R ⊗ₘ braid dR.dual S))
      (ShadowEvents.sinkPhase dR.braided dS.braided).symm ≪⊗≫
    Iso.refl _

/-- The frames chain with the slide core, cut into head, steps 2–4 of the core, tail (coherence of `⊙`). -/
theorem tailFramesSlide_eq :
    tailFramesSlide dR dS =
      topHead dR dS ≪≫ whiskerRightIso (slideCoreStep₂ R dR.dual S dS.dual) (slideSinks dR dS) ≪≫
        whiskerRightIso (slideCoreStep₃ R dR.dual S dS.dual) (slideSinks dR dS) ≪≫
        whiskerRightIso (slideCoreStep₄ R dR.dual S dS.dual) (slideSinks dR dS) ≪≫ topTail dR dS := by
  apply Iso.ext
  simp only [tailFramesSlide, topHead, topTail, slideCore, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-! ### The connecting cells -/

/-- The sink `e_S` carried over the block `R ⊗ R'` behind the head of the slide words (`sinkOverTensor`). -/
def slideGamma : tailSlideWord₁ dR dS ≅
    (slideHead R dR.dual S dS.dual ≫ assoc (S ⊗ dS.dual) R dR.dual ≫ braid (S ⊗ dS.dual) (R ⊗ dR.dual)) ≫
      slideSinks dR dS :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (slideHead R dR.dual S dS.dual) (sinkOverTensor dS.ev dR.ev) ≪⊗≫ Iso.refl _

/-- The slide side of the sink square at `χ` behind the head of the slide words. -/
def slideChiRhs : tailSlideWord₁ dR dS ≅
    (slideHead R dR.dual S dS.dual ≫ (braid (S ⊗ dS.dual) R ⊗ₘ 𝟙 dR.dual) ≫ slideRest R dR.dual S dS.dual) ≫
      slideSinks dR dS :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (slideHead R dR.dual S dS.dual) (sinkChiRhs dS.ev dR.ev) ≪⊗≫ Iso.refl _

/-- **`ρ`**: the rest of the lower tail against the rest of the slide core with the sinks — the braided sink `ê_S = b_{S',S} ⊙ e_S`
split by two tensorators, then `sinkBack e_S e_R`. No syllepsis. -/
def tailRestIso : tailRest dR dS ≅
    slideJoin R dR.dual S dS.dual ≫ slideRest R dR.dual S dS.dual ≫ slideSinks dR dS :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual)
      (whiskerRightIso
        ((tensorFun B).map₂Iso (Iso.prod (tensorLeftComp R (braid dS.dual S) dS.ev).symm (Iso.refl (𝟙 dR.dual))) ≪≫
          (tensorRightComp (𝟙 R ⊗ₘ braid dS.dual S) (𝟙 R ⊗ₘ dS.ev) dR.dual).symm)
        ((runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ (braid dR.dual R ≫ dR.ev))) ≪⊗≫
    whiskerLeftIso (slideJoin R dR.dual S dS.dual) (sinkBack dS.ev dR.ev) ≪⊗≫
    Iso.refl _

/-- `ρ` behind the slide word of `δ₄`. -/
def rhoSrc : delta4Src R dR.dual S dS.dual ≫ tailRest dR dS ≅
    (delta4Src R dR.dual S dS.dual ≫ slideJoin R dR.dual S dS.dual ≫ slideRest R dR.dual S dS.dual) ≫
      slideSinks dR dS :=
  whiskerLeftIso (delta4Src R dR.dual S dS.dual) (tailRestIso dR dS) ≪⊗≫ Iso.refl _

/-- `ρ` behind the middle word of `δ₄`. -/
def rhoMid : delta4Mid R dR.dual S dS.dual ≫ tailRest dR dS ≅
    (delta4Mid R dR.dual S dS.dual ≫ slideJoin R dR.dual S dS.dual ≫ slideRest R dR.dual S dS.dual) ≫
      slideSinks dR dS :=
  whiskerLeftIso (delta4Mid R dR.dual S dS.dual) (tailRestIso dR dS) ≪⊗≫ Iso.refl _

/-- The last step of the slide chain: the head of `δ₄` before the rest of the lower tail. -/
def slideLast : delta4Src R dR.dual S dS.dual ≫ tailRest dR dS ≅ delta4Mid R dR.dual S dS.dual ≫ tailRest dR dS :=
  whiskerRightIso (delta4BHead R dR.dual S dS.dual) (tailRest dR dS)

/-- The coherence isomorphism from `delta4Mid ⊙ tailRest` to the target word of the junction square. -/
def slideKappa : delta4Mid R dR.dual S dS.dual ≫ tailRest dR dS ≅ slideTarget dR dS :=
  Iso.refl _ ≪⊗≫ Iso.refl _

/-- The slide chain of the junction square, cut into its four steps and the final coherence. -/
theorem tailSlidePrime_eq :
    tailSlidePrime dR dS =
      tailSlideStep₁ dR dS ≪≫ tailSlideStep₂ dR dS ≪≫ tailSlideStep₃ dR dS ≪≫ slideLast dR dS ≪≫ slideKappa dR dS := by
  apply Iso.ext
  simp only [tailSlidePrime, slideLast, slideKappa, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom]
  bicategory

/-! ### The squares -/

/-- **The sink pentagon square** (a proposition; structure only): the head of the frames chain is the first step of the slide chain
(`tailSlideStep₁`, the cell `k14Mirror dR dS`) followed by the sink over the block. -/
def SinkPentagonSquare : Prop :=
  topHead dR dS = tailSlideStep₁ dR dS ≪≫ slideGamma dR dS

/-- **The slide square at step 3 of the core** (a proposition): the second and the third step of the slide chain and `ρ` are the
slide side of the sink square at `χ` and step 3 of the core. -/
def SlideThetaSquare : Prop :=
  tailSlideStep₂ dR dS ≪≫ tailSlideStep₃ dR dS ≪≫ rhoSrc dR dS =
    slideChiRhs dR dS ≪≫ whiskerRightIso (slideCoreStep₃ R dR.dual S dS.dual) (slideSinks dR dS)

/-- **The sink-back square** (a proposition): `ρ`, the tail of the frames chain — coherence. -/
def SinkBackSquare : Prop :=
  rhoMid dR dS ≪≫ topTail dR dS = slideKappa dR dS

/-- Step 2 of the slide core is `chiStep V R R'` behind `slideHead` (coherence of `⊙`). -/
theorem slideCoreStep₂_eq_chiStep (R R' S S' : B) :
    slideCoreStep₂ R R' S S' =
      (Iso.refl _ ≪⊗≫ whiskerLeftIso (slideHead R R' S S') (chiStep (S ⊗ S') R R') ≪⊗≫ Iso.refl _ :
        slideHead R R' S S' ≫ assoc (S ⊗ S') R R' ≫ braid (S ⊗ S') (R ⊗ R') ≅
          slideHead R R' S S' ≫ (braid (S ⊗ S') R ⊗ₘ 𝟙 R') ≫ slideRest R R' S S') := by
  apply Iso.ext
  simp only [slideCoreStep₂, chiStep, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

/-- The sink square at `χ` behind the head of the slide words: `slideGamma` followed by step 2 of the core is `slideChiRhs`. -/
theorem slideGamma_trans_step₂ (hχ : SinkChiSquare dS.ev dR.ev) :
    slideGamma dR dS ≪≫ whiskerRightIso (slideCoreStep₂ R dR.dual S dS.dual) (slideSinks dR dS) = slideChiRhs dR dS := by
  have h := congrArg Iso.hom hχ
  simp only [Iso.trans_hom, whiskerRightIso_hom] at h
  rw [slideCoreStep₂_eq_chiStep]
  apply Iso.ext
  simp only [slideGamma, slideChiRhs, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 (tailSlideWord₁ dR dS) ⊗≫
          slideHead R dR.dual S dS.dual ◁
            ((sinkOverTensor dS.ev dR.ev).hom ≫
              (chiStep (S ⊗ dS.dual) R dR.dual).hom ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
          𝟙 ((slideHead R dR.dual S dS.dual ≫ (braid (S ⊗ dS.dual) R ⊗ₘ 𝟙 dR.dual) ≫ slideRest R dR.dual S dS.dual) ≫
            slideSinks dR dS) := by
        bicategory
    _ = 𝟙 (tailSlideWord₁ dR dS) ⊗≫
          slideHead R dR.dual S dS.dual ◁ (sinkChiRhs dS.ev dR.ev).hom ⊗≫
          𝟙 ((slideHead R dR.dual S dS.dual ≫ (braid (S ⊗ dS.dual) R ⊗ₘ 𝟙 dR.dual) ≫ slideRest R dR.dual S dS.dual) ≫
            slideSinks dR dS) := by
        rw [h]
    _ = _ := by bicategory

/-- The head of `δ₄` against `ρ`: the interchange law. -/
theorem delta4_exchange :
    slideLast dR dS ≪≫ rhoMid dR dS =
      rhoSrc dR dS ≪≫ whiskerRightIso (slideCoreStep₄ R dR.dual S dS.dual) (slideSinks dR dS) := by
  have ex := whisker_exchange (delta4BHead R dR.dual S dS.dual).hom (tailRestIso dR dS).hom
  apply Iso.ext
  simp only [slideLast, rhoMid, rhoSrc, slideCoreStep₄, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  calc _ = ((delta4BHead R dR.dual S dS.dual).hom ▷ tailRest dR dS ≫
            delta4Mid R dR.dual S dS.dual ◁ (tailRestIso dR dS).hom) ⊗≫
          𝟙 ((delta4Mid R dR.dual S dS.dual ≫ slideJoin R dR.dual S dS.dual ≫ slideRest R dR.dual S dS.dual) ≫
            slideSinks dR dS) := by
        bicategory
    _ = (delta4Src R dR.dual S dS.dual ◁ (tailRestIso dR dS).hom ≫
            (delta4BHead R dR.dual S dS.dual).hom ▷
              (slideJoin R dR.dual S dS.dual ≫ slideRest R dR.dual S dS.dual ≫ slideSinks dR dS)) ⊗≫
          𝟙 ((delta4Mid R dR.dual S dS.dual ≫ slideJoin R dR.dual S dS.dual ≫ slideRest R dR.dual S dS.dual) ≫
            slideSinks dR dS) := by
        rw [ex]
    _ = _ := by bicategory

/-- **The sink square of the junction from the four squares**: algebra of isomorphisms. -/
theorem slideSinkSquare_of_squares (h6 : SinkPentagonSquare dR dS) (hχ : SinkChiSquare dS.ev dR.ev)
    (hθ : SlideThetaSquare dR dS) (hρ : SinkBackSquare dR dS) : SlideSinkSquare dR dS := by
  unfold SlideSinkSquare
  unfold SinkPentagonSquare at h6
  unfold SlideThetaSquare at hθ
  unfold SinkBackSquare at hρ
  have e1 := slideGamma_trans_step₂ dR dS hχ
  have e3 := delta4_exchange dR dS
  rw [tailFramesSlide_eq, h6, tailSlidePrime_eq, ← hρ]
  calc tailSlideStep₁ dR dS ≪≫ tailSlideStep₂ dR dS ≪≫ tailSlideStep₃ dR dS ≪≫ slideLast dR dS ≪≫
          rhoMid dR dS ≪≫ topTail dR dS
      = tailSlideStep₁ dR dS ≪≫ tailSlideStep₂ dR dS ≪≫ tailSlideStep₃ dR dS ≪≫
          (slideLast dR dS ≪≫ rhoMid dR dS) ≪≫ topTail dR dS := by
        simp only [Iso.trans_assoc]
    _ = tailSlideStep₁ dR dS ≪≫ (tailSlideStep₂ dR dS ≪≫ tailSlideStep₃ dR dS ≪≫ rhoSrc dR dS) ≪≫
          whiskerRightIso (slideCoreStep₄ R dR.dual S dS.dual) (slideSinks dR dS) ≪≫ topTail dR dS := by
        rw [e3]
        simp only [Iso.trans_assoc]
    _ = tailSlideStep₁ dR dS ≪≫
          ((slideGamma dR dS ≪≫ whiskerRightIso (slideCoreStep₂ R dR.dual S dS.dual) (slideSinks dR dS)) ≪≫
            whiskerRightIso (slideCoreStep₃ R dR.dual S dS.dual) (slideSinks dR dS)) ≪≫
          whiskerRightIso (slideCoreStep₄ R dR.dual S dS.dual) (slideSinks dR dS) ≪≫ topTail dR dS := by
        rw [hθ, e1]
    _ = _ := by
        simp only [Iso.trans_assoc]

/-- **The junction square from its event-free core and the four squares.** -/
theorem tailJunctionPrime_of_squares (hC : JPrimeCore R dR.dual S dS.dual) (h6 : SinkPentagonSquare dR dS)
    (hχ : SinkChiSquare dS.ev dR.ev) (hθ : SlideThetaSquare dR dS) (hρ : SinkBackSquare dR dS) :
    TailJunctionPrime dR dS :=
  tailJunctionPrime_of_core dR dS hC (slideSinkSquare_of_squares dR dS h6 hχ hθ hρ)

end ShadowEventsUpper

end Cattrace
