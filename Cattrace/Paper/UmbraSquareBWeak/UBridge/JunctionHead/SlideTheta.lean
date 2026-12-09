import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideThetaAbstract
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideSinkAssembly
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The slide square at step 3 of the slide core: the second and third slide steps against the sink square at `χ`

Two definitions and five theorems, proved, no `sorry` (proved by SHEAF G4 hand PS3, 2026-12-02; the statement is hand UF's).
One theorem is on three 0-cells and an arbitrary 1-cell; the rest is about a pair of raw upper events `dR : ShadowEventsUpper R`,
`dS : ShadowEventsUpper S` (arbitrary 1-cells: no datum, no triangle 2-cell). Weak symmetric monoidal bicategory, typed over
`[SymmetricMonoidalBicategoryWeak B]`, the class the theorems bind. Letters: `R' = dR.dual`, `S' = dS.dual`, `e_R = dR.ev`,
`e_S = dS.ev`, `ê_S = b_{S',S} ⊙ e_S` the braided sink; `I` the unit 0-cell, `U_X` the identity 1-cell, `b` the braiding, `a`, `a•` the
associator and its adjoint inverse, `L`, `R` the unitors, `⊙` the composition of 1-cells in diagrammatic order.

The main theorem:

`slideThetaSquare dR dS : SlideThetaSquare dR dS`

The proposition is that of its statement module, unchanged
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideSinkAssembly`):
`tailSlideStep₂ dR dS ≪≫ tailSlideStep₃ dR dS ≪≫ rhoSrc dR dS = slideChiRhs dR dS ≪≫ (step 3 of the slide core, whiskered by the sinks)`.
In words: the second and the third step of the slide chain of the junction square
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction`), followed by the cell `ρ = tailRestIso dR dS` behind the word
`delta4Src R R' S S'`, are the right side `sinkChiRhs e_S e_R` of the sink square at `χ`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi`) behind `slideHead`, followed by step 3 of the slide core, the cell
`zbThetaSnkRight S S' R R'` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore`). It is one of the four squares from
which `slideSinkSquare_of_squares` gives the sink square of the junction.

## The named cells

* `thetaT₂ dR dS` — the cell of the second step of the slide chain: `Cattrace.ZigzagBraided.zbMidSnkGen R e_S` under `− ⊗ U_{R'}`, between the tensorators
  that merge and split the letters, from `(a•_{S,S',R} ⊗ U_{R'}) ⊙ ((e_S ⊗ U_R) ⊗ U_{R'}) ⊙ (L_R ⊗ U_{R'})` to
  `(b_{S,S'⊗R} ⊗ U_{R'}) ⊙ ((b_{S',R} ⊗ U_S) ⊗ U_{R'}) ⊙ (a_{R,S',S} ⊗ U_{R'}) ⊙ ((U_R ⊗ ê_S) ⊗ U_{R'}) ⊙ (R_R ⊗ U_{R'})`.
* `thetaSplit dR dS : (U_R ⊗ ê_S) ⊗ U_{R'} ≅ ((U_R ⊗ b_{S',S}) ⊗ U_{R'}) ⊙ ((U_R ⊗ e_S) ⊗ U_{R'})` — the first cell of `ρ`: the braided sink
  split by two tensorators.
* `tailSlideStep₂_eq`, `tailSlideStep₃_eq`, `tailRestIso_eq` — the second step, the third step and `ρ` written with the named cells
  `thetaT₂`, `nuStep e_R` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi`), `thetaSplit` and `sinkBack e_S e_R`; each
  holds by `rfl`.

## The proof

* `zbMidSnkGen_hom_eq X e`, for 0-cells `X, Y, A'` and `e : Y ⊗ A' ⟶ I`: the cell `Cattrace.ZigzagBraided.zbMidSnkGen X e` is the pasting of
  `sinkSlideUp e X` (`Cattrace.Bicategory.Monoidal.NecklaceMoves`) behind `a•_{Y,A',X}`, `Cattrace.ZigzagBraided.zbThetaSnk Y A' X`
  (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk`) before `(U_X ⊗ e) ⊙ R_X`, and the tensorator
  `tensorLeftComp X (braid A' Y) e` between the three letters of the head and `R_X`, with the associators written out
  (`SlideThetaAbstract.tailAssoc₃`). The definition unfolded, then the tactic `bicategory`.
* `SlideThetaAbstract.slot_pasting₃` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideThetaAbstract`; any pseudofunctor)
  at the pseudofunctor `− ⊗ U_{R'}` (`tensorRight`, `Cattrace.Bicategory.Monoidal.TensorWith`), with `s = sinkSlideUp e_S R`,
  `θ = Cattrace.ZigzagBraided.zbThetaSnk S S' R`, `τ = tensorLeftComp R (braid S' S) e_S`, `m = Cattrace.ZigzagBraided.zbMidSnkGen R e_S` and `zbMidSnkGen_hom_eq R e_S`. Its
  four cells of the target bicategory are `thetaT₂`, `sinkSlideRight e_S R'`, `zbThetaSnkRight S S' R R'`, `thetaSplit`; the four
  hypotheses on their texts hold by `rfl`. It gives the identity of the left letters: `thetaT₂` followed by the split of the braided
  sink is `sinkSlideRight e_S R'` behind `a•_{S,S',R} ⊗ U_{R'}` followed by `zbThetaSnkRight S S' R R'`.
* `SlideThetaAbstract.slideTheta_abs` at `p = a_{R',S,S'⊗R} ⊙ b_{R',S⊗(S'⊗R)}`, `ν = nuStep e_R`, `SB = sinkBack e_S e_R`: two
  interchanges carry `nuStep` and `sinkBack` past the other cells.
* The abstract equality, between two coherence isomorphisms, is the square: the definitions unfolded (with the three `rfl` lemmas
  above), then the tactic `bicategory` on both sides.

No axiom of the braiding and none of the syllepsis is cited: the proof is the pseudofunctoriality of `− ⊗ U_{R'}`, the interchange
law and coherence.

**Source.** No document states it; it is one of the four sink squares of the junction, a step of the direct route for the weak big
square.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **`Cattrace.ZigzagBraided.zbMidSnkGen X e` as a pasting with its associators written out**: `sinkSlideUp e X` behind `a•`, `Cattrace.ZigzagBraided.zbThetaSnk Y A' X`
before `(U_X ⊗ e) ⊙ R_X`, the tensorator at `(b_{A',Y}, e)` between the three letters of the head and `R_X`. -/
theorem zbMidSnkGen_hom_eq {A' Y : B} (X : B) (e : Y ⊗ A' ⟶ unitObj B) :
    (Cattrace.ZigzagBraided.zbMidSnkGen X e).hom =
      assocInv Y A' X ◁ (sinkSlideUp e X).hom ≫
        (α_ (assocInv Y A' X) (braid (Y ⊗ A') X) ((𝟙 X ⊗ₘ e) ≫ runit X)).inv ≫
        (Cattrace.ZigzagBraided.zbThetaSnk Y A' X).hom ▷ ((𝟙 X ⊗ₘ e) ≫ runit X) ≫
        (SlideThetaAbstract.tailAssoc₃ (braid Y (A' ⊗ X)) (braid A' X ⊗ₘ 𝟙 Y) (assoc X A' Y) (𝟙 X ⊗ₘ braid A' Y)
          ((𝟙 X ⊗ₘ e) ≫ runit X)).hom ≫
        braid Y (A' ⊗ X) ◁ (braid A' X ⊗ₘ 𝟙 Y) ◁ assoc X A' Y ◁
          ((α_ (𝟙 X ⊗ₘ braid A' Y) (𝟙 X ⊗ₘ e) (runit X)).inv ≫ (tensorLeftComp X (braid A' Y) e).hom ▷ runit X) := by
  simp only [Cattrace.ZigzagBraided.zbMidSnkGen, SlideThetaAbstract.tailAssoc₃, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

variable {R S : B} (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S)

/-- The cell of the second step of the slide chain: `Cattrace.ZigzagBraided.zbMidSnkGen R e_S` under `− ⊗ U_{R'}`, between tensorators. -/
def thetaT₂ :
    (assocInv S dS.dual R ⊗ₘ 𝟙 dR.dual) ≫ ((dS.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≅
      (braid S (dS.dual ⊗ R) ⊗ₘ 𝟙 dR.dual) ≫ ((braid dS.dual R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
        ((𝟙 R ⊗ₘ (braid dS.dual S ≫ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) :=
  tensorRightComp₃ (assocInv S dS.dual R) (dS.ev ⊗ₘ 𝟙 R) (lunit R) dR.dual ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Cattrace.ZigzagBraided.zbMidSnkGen R dS.ev) (Iso.refl (𝟙 dR.dual))) ≪≫
    (tensorRightComp (braid S (dS.dual ⊗ R))
      ((braid dS.dual R ⊗ₘ 𝟙 S) ≫ assoc R dS.dual S ≫ (𝟙 R ⊗ₘ (braid dS.dual S ≫ dS.ev)) ≫ runit R) dR.dual).symm ≪≫
    whiskerLeftIso (braid S (dS.dual ⊗ R) ⊗ₘ 𝟙 dR.dual)
      ((tensorRightComp (braid dS.dual R ⊗ₘ 𝟙 S)
          (assoc R dS.dual S ≫ (𝟙 R ⊗ₘ (braid dS.dual S ≫ dS.ev)) ≫ runit R) dR.dual).symm ≪≫
        whiskerLeftIso ((braid dS.dual R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)
          (tensorRightComp₃ (assoc R dS.dual S) (𝟙 R ⊗ₘ (braid dS.dual S ≫ dS.ev)) (runit R) dR.dual).symm)

/-- The first cell of `ρ`: the braided sink `ê_S = b_{S',S} ⊙ e_S` split by two tensorators. -/
def thetaSplit :
    (𝟙 R ⊗ₘ (braid dS.dual S ≫ dS.ev)) ⊗ₘ 𝟙 dR.dual ≅
      ((𝟙 R ⊗ₘ braid dS.dual S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) :=
  (tensorFun B).map₂Iso (Iso.prod (tensorLeftComp R (braid dS.dual S) dS.ev).symm (Iso.refl (𝟙 dR.dual))) ≪≫
    (tensorRightComp (𝟙 R ⊗ₘ braid dS.dual S) (𝟙 R ⊗ₘ dS.ev) dR.dual).symm

/-- The second step of the slide chain with its cell named: by definition. -/
theorem tailSlideStep₂_eq :
    tailSlideStep₂ dR dS =
      (Iso.refl _ ≪⊗≫
        whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R) ≫ braid dR.dual (S ⊗ (dS.dual ⊗ R)))
          (whiskerRightIso (thetaT₂ dR dS) dR.ev) ≪⊗≫
        Iso.refl _ : tailSlideWord₁ dR dS ≅ tailSlideWord₂ dR dS) :=
  rfl

/-- The third step of the slide chain with its cell named `nuStep`: by definition. -/
theorem tailSlideStep₃_eq :
    tailSlideStep₃ dR dS =
      (Iso.refl _ ≪⊗≫
        whiskerLeftIso (delta4Src R dR.dual S dS.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
            ((𝟙 R ⊗ₘ (braid dS.dual S ≫ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual))
          (nuStep dR.ev) ≪⊗≫
        Iso.refl _ : tailSlideWord₂ dR dS ≅ delta4Src R dR.dual S dS.dual ≫ tailRest dR dS) :=
  rfl

/-- `ρ` with its first cell named: by definition. -/
theorem tailRestIso_eq :
    tailRestIso dR dS =
      (Iso.refl _ ≪⊗≫
        whiskerLeftIso (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual)
          (whiskerRightIso (thetaSplit dR dS)
            ((runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ (braid dR.dual R ≫ dR.ev))) ≪⊗≫
        whiskerLeftIso (slideJoin R dR.dual S dS.dual) (sinkBack dS.ev dR.ev) ≪⊗≫
        Iso.refl _ : tailRest dR dS ≅ slideJoin R dR.dual S dS.dual ≫ slideRest R dR.dual S dS.dual ≫ slideSinks dR dS) :=
  rfl

/-- **The slide square at step 3 of the core**: the second and the third step of the slide chain, followed by `ρ`, are the slide side
of the sink square at `χ` followed by step 3 of the slide core. The identity of the left letters (`hstar`: the cell of the second
step followed by the split of the braided sink is `sinkSlideRight` behind `a•_{S,S',R} ⊗ U_{R'}` followed by `zbThetaSnkRight`) is
`SlideThetaAbstract.slot_pasting₃` at `− ⊗ U_{R'}`; the four cells are the split images of `Cattrace.ZigzagBraided.zbMidSnkGen`, `sinkSlideUp`,
`Cattrace.ZigzagBraided.zbThetaSnk` and the tensorator by definition. -/
theorem slideThetaSquare : SlideThetaSquare dR dS := by
  unfold SlideThetaSquare
  have hstar := SlideThetaAbstract.slot_pasting₃ (tensorRight dR.dual) (sinkSlideUp dS.ev R) (Cattrace.ZigzagBraided.zbThetaSnk S dS.dual R)
    (tensorLeftComp R (braid dS.dual S) dS.ev) (Cattrace.ZigzagBraided.zbMidSnkGen R dS.ev) (zbMidSnkGen_hom_eq R dS.ev)
    (thetaT₂ dR dS) rfl (sinkSlideRight dS.ev dR.dual) rfl (zbThetaSnkRight S dS.dual R dR.dual) rfl (thetaSplit dR dS) rfl
  have key := SlideThetaAbstract.slideTheta_abs (p := assoc dR.dual S (dS.dual ⊗ R) ≫ braid dR.dual (S ⊗ (dS.dual ⊗ R)))
    (thetaT₂ dR dS) (nuStep dR.ev) (thetaSplit dR dS) (sinkBack dS.ev dR.ev) (sinkSlideRight dS.ev dR.dual)
    (zbThetaSnkRight S dS.dual R dR.dual) hstar
  have key' := congrArg (fun θ =>
    𝟙 (tailSlideWord₁ dR dS) ⊗≫ θ ⊗≫
      𝟙 ((delta4Src R dR.dual S dS.dual ≫ slideJoin R dR.dual S dS.dual ≫ slideRest R dR.dual S dS.dual) ≫
        slideSinks dR dS)) key
  beta_reduce at key'
  apply Iso.ext
  simp only [tailSlideStep₂_eq, tailSlideStep₃_eq, rhoSrc, tailRestIso_eq, slideChiRhs, sinkChiRhs, slideCoreStep₃,
    bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine Eq.trans ?_ (key'.trans ?_) <;> bicategory

end ShadowEventsUpper

end Cattrace
