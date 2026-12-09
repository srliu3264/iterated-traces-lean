import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JPrimeCoreParts
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JPrimePentagonUnit
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JPrimePentagonUnitProof
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JPrimeBlockAbstract
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi
import Cattrace.Paper.UmbraSquareBWeak.UBridge.PsiSplit
import Cattrace.Paper.UmbraSquareBWeak.UBridge.PsiUnitCore
import Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles

/-!
# The block square of the junction: the right half of the mirror cyclic-shift braid inverted, then two steps of the slide core, is the block head

One theorem, proved, no `sorry` (proved by SHEAF G1 hand JP for G4, 2026-12-02):

`jPrimeBlockSquare (R R' S S' : B) : JPrimeBlockSquare R R' S S'`.

The proposition is that of its statement module, unchanged (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JPrimeCoreParts`, where it
is labelled (C4-I): the first of the two parts of the event-free core `JPrimeCore`, which is labelled (C4)):

`(cyclicShiftMirrorBraidR S S' R R')⁻¹ ; slideCoreStep₁ R R' S S' ; slideCoreStep₂ R R' S S' = headKappa R R' S S'`,

2-isomorphisms from `cyclicShiftMirrorMid S S' R R'` to `slideHead R R' S S' ⊙ (b_{V,R} ⊗ U_{R'}) ⊙ slideRest R R' S S'`. Four 0-cells, no 1-cell
parameter. Letters: `V = S ⊗ S'`, `W = R ⊗ R'`; `b` the braiding, `a`, `a•` the associator and its adjoint inverse, `U_X` the identity 1-cell,
`⊙` the composition of 1-cells in diagrammatic order.

* `cyclicShiftMirrorBraidR S S' R R'` (`Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror`): the right half of the mirror cyclic-shift
  braid, from `cyclicShiftMirror R R' S S' ⊙ b_{V,W}` to the middle word `cyclicShiftMirrorMid S S' R R'`.
* `slideCoreStep₁`, `slideCoreStep₂` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore`): step 1 is the counit of `a_{V,R,R'}`
  inverted and `(pentagonInvPairMirror S S' R R')⁻¹`; step 2 is `chiBlock V R R'` behind `slideHead ⊙ a_{V,R,R'}` and the unit of `a_{V,R,R'}`
  inverted — that is, behind `slideHead`, the cell
  `chiStep V R R' : a_{V,R,R'} ⊙ b_{V,W} ≅ (b_{V,R} ⊗ U_{R'}) ⊙ b_{R⊗V,R'} ⊙ a•_{R',R,V} ⊙ (b_{R',R} ⊗ U_V)`
  (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi`).
* `headKappa R R' S S'` (the statement module), four cells: `(braidNat (assoc R' S S') (𝟙 R))⁻¹`; `(cyclicShiftMirrorPentR3 S S' R R')⁻¹`;
  `kappaBlock R' V R`, which is `(psiCell R' V R)⁻¹` followed by `chiStep V R R'` behind `b_{R',V⊗R}`; `braidNat (𝟙 R') (assocInv S S' R)`.
  (`psiCell`: `Cattrace.Paper.UmbraSquareBWeak.UBridge.PsiUnitCore`.)

The declaration docstring writes `R8`, `R3`, `Ψ` for the cells `braidNat (assoc R' S S') (𝟙 R)`, `cyclicShiftMirrorPentR3 S S' R R'`,
`psiCell R' V R` (the step numbers of `cyclicShiftMirrorBraidR`).

**The class.** Typed over and binds `SymmetricMonoidalBicategoryWeak`, the class of the proposition and of its cells. The proof uses
no axiom of the braiding, of the syllepsis or of the symmetry: the cells `psiCell R' V R` and `chiStep V R R'` (each holds one syllepsis)
are the same cells on both sides and stay closed.

**Proof.** (1) `cyclicShiftMirrorBraidR_eq_psi S S' R R'` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.PsiSplit`): the right half is the five
cells `(cyclicShiftMirrorPentR0 S S' R R')⁻¹`, `(braidNat (𝟙 R') (assocInv S S' R))⁻¹`, `psiCell R' V R`, `cyclicShiftMirrorPentR3 S S' R R'`,
`braidNat (assoc R' S S') (𝟙 R)`. Inverted, the chain begins with `(braidNat (assoc R' S S') (𝟙 R))⁻¹`, `(cyclicShiftMirrorPentR3 S S' R R')⁻¹`,
`(psiCell R' V R)⁻¹`: the first two cells of `headKappa` and the first half of its third.
(2) What remains, behind `a_{R',S,S'⊗R}`, is `JPrimeBlockAbstract.blockSquare_abs`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JPrimeBlockAbstract`; any bicategory). On the left: `braidNat (𝟙 R') (assocInv S S' R)`;
then `cyclicShiftMirrorPentR0 S S' R R'`, the counit of `a_{V,R,R'}` inverted and `(pentagonInvPairMirror S S' R R')⁻¹`; then `chiStep V R R'`. On
the right: `chiStep V R R'`, then `braidNat (𝟙 R') (assocInv S S' R)`. The three middle cells of the left cancel, by the pentagon identity
`jPrimePentagonUnit S S' R R'` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JPrimePentagonUnitProof`) and the landed zigzag identity
of `a• ⊣ a`, `assocCounit_inv_assocUnit_inv_right V R R'` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles`); the two
remaining cells act on different letters and pass each other (interchange).
(3) Both sides of the proposition are unfolded (`slideCoreStep₁`, `slideCoreStep₂`, `headKappa`, `kappaBlock`, `chiStep`) and compared
with the two sides of (2) by the tactic `bicategory` (re-bracketing only).

**Source.** No document states it. It is a step of the junction of the bridge between the mirror necklace and the lower necklace in
the direct route for the weak big square: `jPrimeCore_of_parts` (the statement module) gives the event-free core `JPrimeCore R R' S S'`
from this square and the second part, `JPrimeHeadCore R R' S S'`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(C4-I), the block square**: `(Θ^m_R)⁻¹` followed by the pentagon step and the `χ` step of the slide core is the block head
`headKappa R R' S S'`. `cyclicShiftMirrorBraidR_eq_psi`, then `JPrimeBlockAbstract.blockSquare_abs` behind `a_{R',S,S'⊗R}` and the
cells `R8⁻¹`, `R3⁻¹`, `Ψ⁻¹`. -/
theorem jPrimeBlockSquare (R R' S S' : B) : JPrimeBlockSquare R R' S S' := by
  unfold JPrimeBlockSquare
  have hπ : JPrimePentagonUnit S S' R R' := jPrimePentagonUnit S S' R R'
  have key := JPrimeBlockAbstract.blockSquare_abs
    (braidNat (𝟙 R') (assocInv S S' R)).hom (cyclicShiftMirrorPentR0 S S' R R') (pentagonInvPairMirror S S' R R')
    (assocUnit (S ⊗ S') R R') (assocCounit (S ⊗ S') R R') (chiStep (S ⊗ S') R R').hom
    hπ (assocCounit_inv_assocUnit_inv_right (S ⊗ S') R R')
  have key' := congrArg (fun θ =>
    𝟙 (cyclicShiftMirrorMid S S' R R') ⊗≫
      assocInv (R' ⊗ S) S' R ◁ ((braidNat (assoc R' S S') (𝟙 R)).inv ▷ assocInv R R' (S ⊗ S')) ⊗≫
      (cyclicShiftMirrorPentR3 S S' R R').inv ▷ (braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S')) ⊗≫
      (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) ◁ (psiCell R' (S ⊗ S') R).inv ⊗≫
      assoc R' S (S' ⊗ R) ◁ θ ⊗≫
      𝟙 (slideHead R R' S S' ≫ (braid (S ⊗ S') R ⊗ₘ 𝟙 R') ≫ slideRest R R' S S')) key
  beta_reduce at key'
  simp only [chiStep, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom] at key'
  rw [cyclicShiftMirrorBraidR_eq_psi]
  apply Iso.ext
  simp only [slideCoreStep₁, slideCoreStep₂, headKappa, kappaBlock, chiStep, bicategoricalIsoComp, Iso.trans_hom,
    Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv]
  refine Eq.trans ?_ (key'.trans ?_) <;> bicategory

end BraidedMonoidalBicategory

end Cattrace
