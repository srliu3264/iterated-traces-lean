import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideSinkAssembly
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkPentagonAbstract
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaSinkPhase
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaHalfOpen

/-!
# The sink pentagon square: the head of the frames chain is the first slide step followed by the sink carried over the block

One theorem about a pair of raw upper events `dR : ShadowEventsUpper R`, `dS : ShadowEventsUpper S` (arbitrary 1-cells: no datum, no
triangle 2-cell) in a weak symmetric monoidal bicategory, `[SymmetricMonoidalBicategoryWeak B]`; proved, no `sorry` (proved by SHEAF
G4 hand UF, 2026-12-02). Write `R' = dR.dual`, `S' = dS.dual`, `V = S ⊗ S'`, `e_S = dS.ev`, `e_R = dR.ev`; `a`, `a•` are the associator
and its adjoint inverse, `b` the braiding, `L` the left unitor, `I` the unit 0-cell, `U_X` the identity 1-cell.

`sinkPentagonSquare dR dS : SinkPentagonSquare dR dS`

The proposition is that of its statement module, unchanged
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideSinkAssembly`): `topHead dR dS = tailSlideStep₁ dR dS ≪≫ slideGamma dR dS`.
In words: the mirror sink phase `sinkPhaseMirror dR dS` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaSinkPhase`), the two sinks
carried past the block crossing (`sinksPastBlock dR dS`, `Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction`) and step 1 of
the slide core (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore`) compose to the first step of the slide chain (the
cell `k14Mirror dR dS`) followed by the sink `e_S` carried over the block `R ⊗ R'` behind the head of the slide words
(`sinkOverTensor e_S e_R`, `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi`). It is one of the four squares from which
`slideSinkSquare_of_squares` gives the sink square of the junction.

**The class.** Typed over and binds `SymmetricMonoidalBicategoryWeak`, the class of the proposition. No syllepsis and no axiom of the
braiding is used: the cells of the braiding (`k14Mirror dR dS`, the unit cell inside `braidUnitLunitIso`, the pseudonaturality square
`braidNat e_S e_R`) are the same on both sides.

**Proof.** `SinkPentagonAbstract.sinkPentagon_abs` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkPentagonAbstract`; any
bicategory) at the pentagon pair `π = pentagonInvPairMirror S S' R R'` (`Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper`), the
unit `assocUnit V R R'` and the counit `assocCounit V R R'` of `a_{V,R,R'}` with the landed right triangle identity
`assocUnit_assocCounit_right V R R'` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles`), `υ = unitorsAgreeIso`
(`Cattrace.Bicategory.Monoidal.UnitorsAgree`), and the two cells
* `X₁`: the naturality of `a•` at `(e_S, U_R, U_{R'})` inverted with the unit constraint `tensorIdRight e_S R R'`,
  `leftTwoUnitorAssocInv R R'`, `(lunitNat e_R)⁻¹`, `blockUnitMerge e_S e_R`;
* `X₂`: `(braidUnitLunitIso)⁻¹`, `braidNat e_S e_R`.
On the left of the abstract equality the pentagon pair is opened by the second cell of the mirror sink phase, `X₁` and `υ` are its
third to seventh cells, `υ⁻¹` and `X₂` are `sinksPastBlock`, and step 1 of the slide core inserts `a•_{V,R,R'} ⊙ a_{V,R,R'}` by the counit
of `a_{V,R,R'}` inverted and closes the pentagon pair again; on the right stand the unit of `a_{V,R,R'}`, `X₁`, `X₂`: the cells of
`sinkOverTensor e_S e_R`.
The abstract equality is whiskered behind `a_{R',S,S'⊗R} ⊙ b_{R',S⊗(S'⊗R)}` and preceded by `k14Mirror dR dS`; the two re-bracketings
are proved by the tactic `bicategory` after unfolding `topHead`, `slideGamma`, `sinkPhaseMirror`, `sinksPastBlock`, `slideCoreStep₁`,
`sinkOverTensor`, `tailSlideStep₁`, `k16Mirror`, `k18Mirror`. The triangle identity used is that of the adjoint equivalence `a`, a
structure cell of the monoidal bicategory, not a triangle 2-cell of a duality.

**Source.** No document states it; it is one of the four sink squares of the junction, a step of the direct route for the weak big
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

/-- **The sink pentagon square**: the mirror sink phase, the sinks past the block crossing and step 1 of the slide core are the first
step of the slide chain (the cell `k14Mirror dR dS`) followed by the sink `e_S` carried over the block `R ⊗ R'` behind the head of the
slide words. -/
theorem sinkPentagonSquare : SinkPentagonSquare dR dS := by
  unfold SinkPentagonSquare
  have key := SinkPentagonAbstract.sinkPentagon_abs
    (pentagonInvPairMirror S dS.dual R dR.dual) (assocUnit (S ⊗ dS.dual) R dR.dual)
    (assocCounit (S ⊗ dS.dual) R dR.dual) (unitorsAgreeIso (B := B))
    (show assocInv (S ⊗ dS.dual) R dR.dual ≫ ((dS.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev ⟶
        (dS.ev ⊗ₘ dR.ev) ≫ lunit (unitObj B) from
      𝟙 _ ⊗≫
        ((assocInvNat dS.ev (𝟙 R) (𝟙 dR.dual)).inv ≫
            (tensorIdRight dS.ev R dR.dual).hom ▷ assocInv (unitObj B) R dR.dual) ▷
          ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev) ⊗≫
        (dS.ev ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((leftTwoUnitorAssocInv R dR.dual).hom ▷ dR.ev) ⊗≫
        (dS.ev ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ (lunitNat dR.ev).inv ⊗≫
        (blockUnitMerge dS.ev dR.ev).hom ▷ lunit (unitObj B) ⊗≫ 𝟙 _)
    (show (dS.ev ⊗ₘ dR.ev) ≫ lunit (unitObj B) ⟶
        braid (S ⊗ dS.dual) (R ⊗ dR.dual) ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) from
      𝟙 _ ⊗≫ (dS.ev ⊗ₘ dR.ev) ◁ (braidUnitLunitIso (B := B)).inv ⊗≫
        (braidNat dS.ev dR.ev).hom ▷ lunit (unitObj B) ⊗≫ 𝟙 _)
    (assocUnit_assocCounit_right (S ⊗ dS.dual) R dR.dual)
  have key' := congrArg (fun θ =>
    𝟙 (halfOpenTailMirror dR dS) ⊗≫
      assoc dR.dual S (dS.dual ⊗ R) ◁ ((k14Mirror dR dS).hom ▷ dR.ev) ⊗≫
      (assoc dR.dual S (dS.dual ⊗ R) ≫ braid dR.dual (S ⊗ (dS.dual ⊗ R))) ◁ θ ⊗≫
      𝟙 ((slideHead R dR.dual S dS.dual ≫ assoc (S ⊗ dS.dual) R dR.dual ≫ braid (S ⊗ dS.dual) (R ⊗ dR.dual)) ≫
        slideSinks dR dS)) key
  beta_reduce at key'
  apply Iso.ext
  simp only [topHead, slideGamma, sinkPhaseMirror, sinksPastBlock, slideCoreStep₁, sinkOverTensor, tailSlideStep₁, k16Mirror,
    k18Mirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine Eq.trans ?_ (key'.trans ?_) <;> bicategory

end ShadowEventsUpper

end Cattrace
