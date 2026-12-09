import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JPrimeCoreParts
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi
import Cattrace.Paper.UmbraSquareBWeak.UBridge.PsiUnitCore
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.Defs
import Cattrace.Bicategory.Monoidal.ThreeBlockBraiding
import Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Basic
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The head core of the junction square, cut along the associativity of the three-block braiding cell

A statement module with one proved reduction (typed by SHEAF G4 hand UI, 2026-12-02). Four free 0-cells `R R' S S'` of a weak symmetric
monoidal bicategory, `[SymmetricMonoidalBicategoryWeak B]`: no 1-cell parameter, no event, no datum, no unit object, no triangle
2-cell. Letters: `V = S ⊗ S'`, `W = R ⊗ R'`, `Z = R' ⊗ S`, `Y = S' ⊗ R`; `U` is the identity 1-cell, `b` the braiding, `a`, `a•` the
associator and its adjoint inverse with unit `η_a` and counit `ε_a`, `ν` the syllepsis.

The head core of the junction is the proposition `JPrimeHeadCore R R' S S'`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JPrimeCoreParts`). Both of its sides begin with a three-block cell at a block:
the left with `Ψ(Z, S', R)⁻¹` (it is the inverse of the left half `cyclicShiftMirrorBraidL S S' R R'` of the mirror cyclic-shift braid,
between frames), the right with `Ψ(R', V, R)⁻¹` (inside `kappaBlock R' V R`), where `Ψ(X, V, Z) = psiCell X V Z`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.PsiUnitCore`) has the source and the target of the three-block braiding cell
`threeBlockXiIso Z X V` (`Cattrace.Bicategory.Monoidal.ThreeBlockBraiding`). The associativity of that cell,
`threeBlockXi_assoc A B₁ C D : xiAssocTop A B₁ C D = xiAssocBot A B₁ C D` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc`; the two
routes are defined in `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.Defs`), at `(A, B₁, C, D) = (R', S, S', R)` compares exactly
these two: the upper route `xiAssocTop R' S S' R` is `Ξ_{R,R',V}`, a re-bracketing, `Ξ⁻¹_{R,Z,S'}` (the two syllepses at a block); the
lower route `xiAssocBot R' S S' R` is `Ξ⁻¹_{W,S,S'}`, a re-bracketing, `Ξ_{Y,R',S}`, a re-bracketing (syllepses of single strands only).
The module cuts the head core into a top square, that associativity, and a bottom square.

## Definitions

* `headLetters R R' S S' = a_{R',S,Y} ⊙ (U_{R'} ⊗ a•_{S,S',R})` — the letters in front of `kappaBlock` in `headKappa`.
* `headFrame R R' S S' : cyclicShiftMirrorMid S S' R R' ≅ headLetters ⊙ psiTgt R' V R` — the first two cells of `headKappa`: the
  pseudonaturality square of `b` at `(a_{R',S,S'}, U_R)` inverted and `cyclicShiftMirrorPentR3 S S' R R'` inverted.
* `headChi R R' S S' : headLetters ⊙ psiSrc R' V R ≅ slideHead ⊙ (b_{V,R} ⊗ U_{R'}) ⊙ slideRest` — the half of `kappaBlock R' V R` that
  opens the block crossing (`chiStep V R R'`) and the last cell of `headKappa` (the pseudonaturality square of `b` at
  `(U_{R'}, a•_{S,S',R})`). One syllepsis, `ν_{R,R'}⁻¹`.
* `xiTgtFrame R R' S S' : headLetters ⊙ xiAssocTgt R' S S' R ≅ b_{Z,Y} ⊙ cyclicShiftMirror S S' R R'` — structure only:
  `pentagonCell R' S S' R`, `U_{R'} ⊗ ε_a(S,S',R)`, `η_a(R',S,Y)⁻¹` in front, `cyclicShiftMirrorPentR0 R R' S S'` behind.
* `leftXi R R' S S' : headLetters ⊙ psiSrc R' V R ≅ b_{Z,Y} ⊙ cyclicShiftMirror S S' R R'` — the left side of the head core seen from the
  common source of the two block cells: `headLetters ◁ Ψ(R', V, R)`, `headFrame⁻¹`, `(cyclicShiftMirrorBraidL S S' R R')⁻¹`. Syllepses
  `ν_{R',V}`, `ν_{Z,S'}⁻¹`.

## Statements

* `headKappa_eq_frame_psi_chi` (proved; the definition re-bracketed):
  `headKappa = headFrame ≪≫ (headLetters ◁ Ψ(R', V, R))⁻¹ ≪≫ headChi`.
* `JHeadTopSquare R R' S S'` (a proposition, the top square): `leftXi` is the upper route of the associativity square followed by
  `xiTgtFrame`. Structure and one naturality of `b` at the 2-cell `ν`; two syllepses on each side (`ν_{R',V}`, `ν_{Z,S'}⁻¹`). Proved
  as `jHeadTopSquare` in `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.TopSquare`.
* `JHeadBottomSquare R R' S S'` (a proposition, the bottom square, which holds the rest of the content): the lower route of the
  associativity square, `xiTgtFrame`, then `cyclicShiftMirrorAsBraided S S' R R'` behind `b_{Z,Y}`, compose to `headChi` followed by the
  steps 3–6 of the slide core (`slideCoreStep₃`, …, `slideCoreStep₆` of
  `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore`). Four syllepses on the left (`ν_{S,S'}⁻¹`, `ν_{R',S}`, `ν_{R',S}⁻¹`,
  `ν_{R,R'}⁻¹`), two on the right (`ν_{R,R'}⁻¹`, `ν_{S,S'}⁻¹`). Proved as `jHeadBottomSquare` in
  `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.HeadCoreClosed`.
* `jPrimeHeadCore_of_squares : JHeadTopSquare R R' S S' → xiAssocTop R' S S' R = xiAssocBot R' S S' R → JHeadBottomSquare R R' S S' →
  JPrimeHeadCore R R' S S'` (proved here): algebra of isomorphisms. The associativity is taken as a hypothesis in the form of its
  statement, so that this module needs only the definitions module of the two routes.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letters in front of the block cell of `headKappa`: `a_{R',S,S'⊗R} ⊙ (U_{R'} ⊗ a•_{S,S',R})`. -/
abbrev headLetters (R R' S S' : B) : (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ R' ⊗ ((S ⊗ S') ⊗ R) :=
  assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)

/-- The first two cells of `headKappa`: `braidNat (a_{R',S,S'}) (𝟙 R)` inverted, `cyclicShiftMirrorPentR3 S S' R R'` inverted. Structure
and one pseudonaturality cell of `b` at an associator. -/
def headFrame (R R' S S' : B) :
    cyclicShiftMirrorMid S S' R R' ≅ headLetters R R' S S' ≫ psiTgt R' (S ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R)
      (whiskerRightIso (braidNat (assoc R' S S') (𝟙 R)).symm (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorPentR3 S S' R R').symm (braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    Iso.refl _

/-- The `χ` half of `kappaBlock R' (S ⊗ S') R` behind `headLetters`, then the last cell of `headKappa`
(`braidNat (𝟙 R') (a•_{S,S',R})`). Syllepsis `ν_{R,R'}⁻¹`. -/
def headChi (R R' S S' : B) :
    headLetters R R' S S' ≫ psiSrc R' (S ⊗ S') R ≅
      slideHead R R' S S' ≫ (braid (S ⊗ S') R ⊗ₘ 𝟙 R') ≫ slideRest R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (headLetters R R' S S')
      (whiskerLeftIso (braid R' ((S ⊗ S') ⊗ R)) (chiStep (S ⊗ S') R R')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R))
      (whiskerRightIso (braidNat (𝟙 R') (assocInv S S' R)) ((braid (S ⊗ S') R ⊗ₘ 𝟙 R') ≫ slideRest R R' S S')) ≪⊗≫
    Iso.refl _

/-- `headKappa` is its frame, the block cell `Ψ(R', V, R)` inverted, and `headChi` (the definition re-bracketed). -/
theorem headKappa_eq_frame_psi_chi (R R' S S' : B) :
    headKappa R R' S S' =
      headFrame R R' S S' ≪≫ (whiskerLeftIso (headLetters R R' S S') (psiCell R' (S ⊗ S') R)).symm ≪≫ headChi R R' S S' := by
  apply Iso.ext
  simp only [headKappa, headFrame, headChi, kappaBlock, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv]
  bicategory

/-- The frame between the target word `xiAssocTgt R' S S' R` of the associativity square of the three-block braiding cell and
`b_{Z,Y} ⊙ P^{mir}_{S,R}`: in front `pentagonCell R' S S' R`, `U_{R'} ⊗ ε_a(S,S',R)`, `η_a(R',S,Y)⁻¹` (the five associators before
`b_{Z,Y}` cancel); behind `cyclicShiftMirrorPentR0 R R' S S'`. Structure only. -/
def xiTgtFrame (R R' S S' : B) :
    headLetters R R' S S' ≫ xiAssocTgt R' S S' R ≅ braid (R' ⊗ S) (S' ⊗ R) ≫ cyclicShiftMirror S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (headLetters R R' S S')
      (whiskerRightIso (pentagonCell R' S S' R)
        (threeBlockSrc R (R' ⊗ S) S' ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R))
      (whiskerRightIso (whiskerLeftEquivCounit R' (assocCounit S S' R))
        (assocInv R' S (S' ⊗ R) ≫ threeBlockSrc R (R' ⊗ S) S' ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso (assocUnit R' S (S' ⊗ R)).symm
      (threeBlockSrc R (R' ⊗ S) S' ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ≪⊗≫
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R) ≫ assoc S' R (R' ⊗ S) ≫ braid S' (R ⊗ (R' ⊗ S)))
      (cyclicShiftMirrorPentR0 R R' S S') ≪⊗≫
    Iso.refl _

/-- The left side of the head core `JPrimeHeadCore R R' S S'` seen from the common source of the two block cells:
`headLetters ◁ Ψ(R', V, R)`, `headFrame⁻¹`, `(cyclicShiftMirrorBraidL S S' R R')⁻¹`. Syllepsis `ν_{R',V}`, `ν_{Z,S'}⁻¹`. -/
def leftXi (R R' S S' : B) :
    headLetters R R' S S' ≫ psiSrc R' (S ⊗ S') R ≅ braid (R' ⊗ S) (S' ⊗ R) ≫ cyclicShiftMirror S S' R R' :=
  whiskerLeftIso (headLetters R R' S S') (psiCell R' (S ⊗ S') R) ≪≫ (headFrame R R' S S').symm ≪≫
    (cyclicShiftMirrorBraidL S S' R R').symm

/-- **The top square of the head core** (a proposition; proved in another module; structure and the naturality of `b` at the 2-cell
`ν`): the left side seen from the common source is the upper route `xiAssocTop R' S S' R` of the associativity square of the
three-block braiding cell followed by `xiTgtFrame`. -/
def JHeadTopSquare (R R' S S' : B) : Prop :=
  leftXi R R' S S' =
    whiskerLeftIso (headLetters R R' S S') (xiAssocTop R' S S' R) ≪≫ xiTgtFrame R R' S S'

/-- **The bottom square of the head core** (a proposition; proved in another module): the lower route `xiAssocBot R' S S' R` of the
associativity square of the three-block braiding cell, `xiTgtFrame`, and `π_{S,R} = cyclicShiftMirrorAsBraided S S' R R'` behind
`b_{Z,Y}` compose to `headChi` followed by the steps of the slide core that split the block. -/
def JHeadBottomSquare (R R' S S' : B) : Prop :=
  whiskerLeftIso (headLetters R R' S S') (xiAssocBot R' S S' R) ≪≫ xiTgtFrame R R' S S' ≪≫
      whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R)) (cyclicShiftMirrorAsBraided S S' R R') =
    headChi R R' S S' ≪≫ slideCoreStep₃ R R' S S' ≪≫ slideCoreStep₄ R R' S S' ≪≫ slideCoreStep₅ R R' S S' ≪≫
      slideCoreStep₆ R R' S S'

/-- **The head core of the junction square from its two squares and the associativity of the three-block braiding cell** at
`(A, B₁, C, D) = (R', S, S', R)`: algebra of isomorphisms. The associativity is taken as a hypothesis `hΞ` in the form of its statement,
`xiAssocTop R' S S' R = xiAssocBot R' S S' R`; it is the theorem `threeBlockXi_assoc R' S S' R` of
`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc`, which this module does not import (it needs the definitions module of the two
routes only). The lower form is the one used; the mirror `threeBlockXi_assoc_mirror` is not needed. -/
theorem jPrimeHeadCore_of_squares {R R' S S' : B} (hT : JHeadTopSquare R R' S S')
    (hΞ : xiAssocTop R' S S' R = xiAssocBot R' S S' R) (hB : JHeadBottomSquare R R' S S') :
    JPrimeHeadCore R R' S S' := by
  unfold JHeadTopSquare leftXi at hT
  unfold JHeadBottomSquare at hB
  rw [← hΞ] at hB
  have hL : (cyclicShiftMirrorBraidL S S' R R').symm =
      headFrame R R' S S' ≪≫ (whiskerLeftIso (headLetters R R' S S') (psiCell R' (S ⊗ S') R)).symm ≪≫
        (whiskerLeftIso (headLetters R R' S S') (xiAssocTop R' S S' R) ≪≫ xiTgtFrame R R' S S') := by
    rw [← hT]
    simp only [Iso.symm_self_id_assoc, Iso.self_symm_id_assoc]
  unfold JPrimeHeadCore
  rw [hL, headKappa_eq_frame_psi_chi]
  simp only [Iso.trans_assoc] at hB ⊢
  rw [hB]

end BraidedMonoidalBicategory

end Cattrace
