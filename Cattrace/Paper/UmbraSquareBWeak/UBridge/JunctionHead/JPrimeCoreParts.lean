import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi
import Cattrace.Paper.UmbraSquareBWeak.UBridge.PsiUnitCore
import Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Basic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The event-free core of the junction square, cut into a block square and a head core

A statement module with one proved reduction (typed by SHEAF G4 hand UF, 2026-12-02). Four free 0-cells `R R' S S'` of a weak symmetric
monoidal bicategory, `[SymmetricMonoidalBicategoryWeak B]`: no 1-cell parameter, no event, no datum, no unit object, no triangle
2-cell. Letters: `V = S ⊗ S'`, `Z = R' ⊗ S`; `U` is the identity 1-cell, `b` the braiding, `a`, `a•` the associator and its adjoint
inverse, `ν` the syllepsis.

The event-free core of the junction is the proposition `JPrimeCore R R' S S'`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore`). Its frames side, `jPrimeFrames R R' S S'`, is
`cyclicShiftMirrorBraidR S S' R R'`, then `(cyclicShiftMirrorBraidL S S' R R')⁻¹`, then `cyclicShiftMirrorAsBraided S S' R R'` behind the
block crossing (the mirror cyclic-shift braid at `(S, S', R, R')` is its left half followed by the inverse of its right half,
`Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror`); its slide side, the slide core, begins with two steps that see `V` as ONE
block (the pentagon step and the step at `χ`, `chiBlock V R R'`). So the core is cut at the middle word
`cyclicShiftMirrorMid S S' R R'`.

## Definitions

* `kappaBlock X V Z : psiTgt X V Z ≅ b_{X,V⊗Z} ⊙ (b_{V,Z} ⊗ U_X) ⊙ chiTail V Z X` — a cell on three 0-cells: `(psiCell X V Z)⁻¹`
  (`Cattrace.Paper.UmbraSquareBWeak.UBridge.PsiUnitCore`) followed by `chiStep V Z X`
  (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi`) behind `b_{X,V⊗Z}`: one strand `Z` over the block `X ⊗ V` is `X` over
  `V ⊗ Z`, `V` over `Z`, `Z ⊗ V` back over `X`, `X` over `Z`. Every cell sees `V` as one block. Syllepses `ν_{X,V}⁻¹`, `ν_{Z,X}⁻¹`.
* `headKappa R R' S S' : cyclicShiftMirrorMid S S' R R' ≅ slideHead ⊙ (b_{V,R} ⊗ U_{R'}) ⊙ slideRest` — the block head of the slide
  side, `kappaBlock R' V R` between its frames: the pseudonaturality square of `b` at `(a_{R',S,S'}, U_R)` inverted,
  `cyclicShiftMirrorPentR3 S S' R R'` inverted, `kappaBlock R' V R`, the pseudonaturality square of `b` at `(U_{R'}, a•_{S,S',R})`.

## Statements

* `JPrimeBlockSquare R R' S S'` (a proposition, the block square; structure and interchange):
  `(cyclicShiftMirrorBraidR S S' R R')⁻¹` followed by the steps 1 and 2 of the slide core is `headKappa`. The same two syllepses on both
  sides (`ν_{R',V}⁻¹`, `ν_{R,R'}⁻¹`). Proved as `jPrimeBlockSquare` in
  `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JPrimeBlockSquareProof`.
* `JPrimeHeadCore R R' S S'` (a proposition, the head core, which holds the content):
  `(cyclicShiftMirrorBraidL S S' R R')⁻¹` and `cyclicShiftMirrorAsBraided S S' R R'` behind `b_{Z,S'⊗R}` compose to `headKappa` followed by
  the steps 3–6 of the slide core (the steps that split the block). Three syllepses on each side: left `ν_{Z,S'}⁻¹`, `ν_{R',S}⁻¹`,
  `ν_{R,R'}⁻¹`; right `ν_{R',V}⁻¹`, `ν_{R,R'}⁻¹`, `ν_{S,S'}⁻¹`. Its cut along the associativity of the three-block braiding cell is in
  `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ThreeBlockXiAssocCut`; it is proved as `jPrimeHeadCore` in
  `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JPrimeCoreClosed`.
* `jPrimeCore_of_parts : JPrimeBlockSquare R R' S S' → JPrimeHeadCore R R' S S' → JPrimeCore R R' S S'` (proved here): algebra of
  isomorphisms.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **κ**, three 0-cells: `Ψ(X,V,Z)⁻¹` (`psiCell X V Z`, the block cell of the right half of the mirror cyclic-shift braid, inverted),
then `χ(V,Z,X) = chiStep V Z X` behind `b_{X,V⊗Z}`. Every cell sees `V` as one block. Syllepsis `ν_{X,V}⁻¹`, `ν_{Z,X}⁻¹`; no triangle
2-cell. -/
def kappaBlock (X V Z : B) :
    psiTgt X V Z ≅ braid X (V ⊗ Z) ≫ (braid V Z ⊗ₘ 𝟙 X) ≫ chiTail V Z X :=
  (psiCell X V Z).symm ≪≫ whiskerLeftIso (braid X (V ⊗ Z)) (chiStep V Z X)

/-- **The block head of the slide side**: `κ(R', S ⊗ S', R)` between its frames — `braidNat (a_{R',S,S'}) (𝟙 R)` inverted,
`cyclicShiftMirrorPentR3 S S' R R'` inverted, `kappaBlock`, `braidNat (𝟙 R') (a•_{S,S',R})`. -/
def headKappa (R R' S S' : B) :
    cyclicShiftMirrorMid S S' R R' ≅
      slideHead R R' S S' ≫ (braid (S ⊗ S') R ⊗ₘ 𝟙 R') ≫ slideRest R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R)
      (whiskerRightIso (braidNat (assoc R' S S') (𝟙 R)).symm (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorPentR3 S S' R R').symm (braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) (kappaBlock R' (S ⊗ S') R) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R))
      (whiskerRightIso (braidNat (𝟙 R') (assocInv S S' R)) ((braid (S ⊗ S') R ⊗ₘ 𝟙 R') ≫ slideRest R R' S S')) ≪⊗≫
    Iso.refl _

/-- **The block square** (a proposition; proved in another module; structure and interchange): `(Θ^m_R)⁻¹`, the inverse of the right
half `cyclicShiftMirrorBraidR S S' R R'` of the mirror cyclic-shift braid, followed by the pentagon step and the `χ` step of the slide
core is the block head `headKappa`. -/
def JPrimeBlockSquare (R R' S S' : B) : Prop :=
  (cyclicShiftMirrorBraidR S S' R R').symm ≪≫ slideCoreStep₁ R R' S S' ≪≫ slideCoreStep₂ R R' S S' = headKappa R R' S S'

/-- **The head core** (a proposition; proved in another module): `(Θ^m_L)⁻¹`, the inverse of the left half
`cyclicShiftMirrorBraidL S S' R R'` of the mirror cyclic-shift braid, and `π_{S,R} = cyclicShiftMirrorAsBraided S S' R R'` compose to
the block head followed by the steps of the slide core that split the block (`zbThetaSnk`, the head of `δ₄`, the unsplit, the tail). -/
def JPrimeHeadCore (R R' S S' : B) : Prop :=
  (cyclicShiftMirrorBraidL S S' R R').symm ≪≫
      whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R)) (cyclicShiftMirrorAsBraided S S' R R') =
    headKappa R R' S S' ≪≫ slideCoreStep₃ R R' S S' ≪≫ slideCoreStep₄ R R' S S' ≪≫ slideCoreStep₅ R R' S S' ≪≫
      slideCoreStep₆ R R' S S'

/-- **The event-free core of the junction square from its two parts**: algebra of isomorphisms
(`cyclicShiftMirrorBraid S S' R R' = Θ^m_L ≪≫ (Θ^m_R)⁻¹`, its left half followed by the inverse of its right half). -/
theorem jPrimeCore_of_parts {R R' S S' : B} (hI : JPrimeBlockSquare R R' S S') (hII : JPrimeHeadCore R R' S S') :
    JPrimeCore R R' S S' := by
  unfold JPrimeBlockSquare at hI
  unfold JPrimeHeadCore at hII
  rw [← hI] at hII
  unfold JPrimeCore jPrimeFrames slideCore cyclicShiftMirrorBraid
  rw [Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc, hII]
  simp only [Iso.trans_assoc, Iso.self_symm_id_assoc]

end BraidedMonoidalBicategory

end Cattrace
