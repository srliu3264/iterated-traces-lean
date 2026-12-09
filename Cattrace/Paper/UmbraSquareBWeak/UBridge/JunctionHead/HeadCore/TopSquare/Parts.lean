import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ThreeBlockXiAssocCut
import Cattrace.Paper.UmbraSquareBWeak.UBridge.PsiUnitCore
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.Defs
import Cattrace.Bicategory.Monoidal.ThreeBlockBraiding
import Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The top square of the junction's head core in three parts

A statement module with two proved reductions (typed by SHEAF G4 hand UI, 2026-12-02): three definitions, three propositions, two
theorems, no `sorry`. Free 0-cells of a weak symmetric monoidal bicategory, typed over `[SymmetricMonoidalBicategoryWeak B]`, the
class its theorems bind: no event, no unit object, no triangle 2-cell. Letters: `V = S ⊗ S'`, `W = R ⊗ R'`, `Z = R' ⊗ S`, `Y = S' ⊗ R`; `U`
is the identity 1-cell, `b` the braiding, `a`, `a•` the associator and its adjoint inverse, `ν` the syllepsis;
`Ψ(X, V, Z) = psiCell X V Z : psiSrc X V Z ≅ psiTgt X V Z` is the block cell of
`Cattrace.Paper.UmbraSquareBWeak.UBridge.PsiUnitCore`, `Ξ_{Z,X,V} = threeBlockXiIso Z X V` the three-block braiding cell
(`Cattrace.Bicategory.Monoidal.ThreeBlockBraiding`), `Θ^m_L = cyclicShiftMirrorBraidL S S' R R'` the left half of the mirror cyclic-shift
braid and `P^{mir}_{S,R} = cyclicShiftMirror S S' R R'` (`Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror`).

The top square of the head core, `JHeadTopSquare R R' S S'`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ThreeBlockXiAssocCut`), says that the left side of the head core, seen from the
common source of its two block cells, is the upper route `xiAssocTop R' S S' R` of the associativity square of the three-block
braiding cell (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.Defs`) followed by the frame `xiTgtFrame`. This module cuts it
into three parts.

## Definitions and statements

* `PsiEqXi X V Z : Prop := psiCell X V Z = threeBlockXiIso Z X V` (three 0-cells) — the block cell is the three-block braiding cell;
  the two have the same source and the same target. Proved as `psiEqXi` in
  `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.PsiEqXi`.
* `thetaLTail R R' S S' = a_{R,Z,S'} ⊙ (U_R ⊗ a_{R',S,S'}) ⊙ a•_{R,R',V}`, the tail of `P^{mir}_{S,R}` behind the source word of `Ψ(Z, S', R)`;
  `thetaLOf R R' S S' P : b_{Z,Y} ⊙ P^{mir}_{S,R} ≅ cyclicShiftMirrorMid S S' R R'`, for a cell `P : psiSrc Z S' R ≅ psiTgt Z S' R` — the
  shape of `Θ^m_L` around `P`: `P` whiskered by `thetaLTail`, then the counit of `a_{R,Z,S'}`.
* `ThetaLEqPsi R R' S S' : Prop := cyclicShiftMirrorBraidL S S' R R' = thetaLOf R R' S S' (psiCell Z S' R)` — the left half of the
  mirror cyclic-shift braid is the block cell `Ψ(Z, S', R)` between its frames. Proved as `thetaL_eq_psi` in
  `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ThetaLPsi`.
* `topGlueOf R R' S S' P : psiTgt R' V R ≅ xiAssocTgt R' S S' R` — the associator cells of the upper route `xiAssocTop R' S S' R` after
  its first cell (the "a-glue" of the declaration docstrings), with `P⁻¹` in the place of `Ξ⁻¹_{R,Z,S'}`: the counit of `a_{W,S,S'}`
  inverted, `(pentRev R R' S S')⁻¹`, the pseudonaturality square of `b` at `(a•_{R',S,S'}, U_R)` inverted, the unit of `a_{Z,S',R}`, `P⁻¹`.
* `xiAssocTop_eq_glue R R' S S'` (proved here; the definition re-bracketed):
  `xiAssocTop R' S S' R = threeBlockXiIso R R' V ≪≫ topGlueOf R R' S S' (threeBlockXiIso R Z S')`.
* `JHeadFrameSquare R R' S S' : Prop` — the frame junction: for EVERY cell `P : psiSrc Z S' R ≅ psiTgt Z S' R`,
  `(headFrame R R' S S')⁻¹ ≪≫ (thetaLOf R R' S S' P)⁻¹ = (headLetters R R' S S' ◁ topGlueOf R R' S S' P) ≪≫ xiTgtFrame R R' S S'`. Both sides
  hold `P⁻¹` once, as a letter. Proved as `jHeadFrameSquare` in
  `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.JHeadFrameSquare`.
* `jHeadTopSquare_of_parts : PsiEqXi R' V R → PsiEqXi Z S' R → ThetaLEqPsi R R' S S' → JHeadFrameSquare R R' S S' →
  JHeadTopSquare R R' S S'` (proved here): the four hypotheses and `xiAssocTop_eq_glue` rewrite the two sides into each other; algebra
  of isomorphisms.

The top square itself is the theorem `jHeadTopSquare` of
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.TopSquare`.

**Source.** No document states it; it is a cut of the top square of the junction's head core, a step of the direct route for the weak
big square.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **The block cell is the three-block braiding cell** (a proposition; NOT proved here): the block cell `Ψ(X, V, Z)` is the three-block
cell `Ξ_{Z,X,V}`. -/
def PsiEqXi (X V Z : B) : Prop :=
  psiCell X V Z = threeBlockXiIso Z X V

/-- The tail of `P^{mir}_{S,R}` behind the source word of `Ψ(Z, S', R)`: `a_{R,Z,S'} ⊙ (U_R ⊗ a_{R',S,S'}) ⊙ a•_{R,R',V}`. -/
abbrev thetaLTail (R R' S S' : B) : (R ⊗ (R' ⊗ S)) ⊗ S' ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')

/-- The shape of `Θ^m_L` at `(S, S', R, R')` around a cell `P` on the words of `Ψ(Z, S', R)`: `P` whiskered by `thetaLTail`, then the
counit of `a_{R,Z,S'}`. -/
def thetaLOf (R R' S S' : B) (P : psiSrc (R' ⊗ S) S' R ≅ psiTgt (R' ⊗ S) S' R) :
    braid (R' ⊗ S) (S' ⊗ R) ≫ cyclicShiftMirror S S' R R' ≅ cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso P (thetaLTail R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ braid ((R' ⊗ S) ⊗ S') R)
      (whiskerRightIso (assocCounit R (R' ⊗ S) S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- **The left half of the mirror cyclic-shift braid as a block cell** (a proposition; NOT proved here): `Θ^m_L` at `(S, S', R, R')` is
`Ψ(Z, S', R)` between its frames. -/
def ThetaLEqPsi (R R' S S' : B) : Prop :=
  cyclicShiftMirrorBraidL S S' R R' = thetaLOf R R' S S' (psiCell (R' ⊗ S) S' R)

/-- The a-glue of the upper route of the associativity square of the three-block cell at `(R', S, S', R)` — `xiAssocTop R' S S' R` after
its first cell — with `P⁻¹` in the place of `Ξ⁻¹_{R,Z,S'}`: the counit of `a_{W,S,S'}` inverted, `(pentRev R R' S S')⁻¹`,
`(braidNat (a•_{R',S,S'}) (𝟙 R))⁻¹`, the unit of `a_{Z,S',R}`, `P⁻¹`. -/
def topGlueOf (R R' S S' : B) (P : psiSrc (R' ⊗ S) S' R ≅ psiTgt (R' ⊗ S) S' R) :
    psiTgt R' (S ⊗ S') R ≅ xiAssocTgt R' S S' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S'))
      (assocCounit (R ⊗ R') S S').symm ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R)
      (whiskerRightIso (pentRev R R' S S').symm (assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ S') R)
      (whiskerRightIso (braidNat (assocInv R' S S') (𝟙 R)).symm
        (assocInv R (R' ⊗ S) S' ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R))
      (whiskerRightIso (assocUnit (R' ⊗ S) S' R)
        (braid ((R' ⊗ S) ⊗ S') R ≫ assocInv R (R' ⊗ S) S' ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R)
      (whiskerRightIso P.symm ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    Iso.refl _

/-- The upper route `xiAssocTop R' S S' R` of the associativity square of the three-block cell is its first cell `Ξ_{R,R',V}` followed by
the a-glue around `Ξ⁻¹_{R,Z,S'}` (the definition re-bracketed). -/
theorem xiAssocTop_eq_glue (R R' S S' : B) :
    xiAssocTop R' S S' R =
      threeBlockXiIso R R' (S ⊗ S') ≪≫ topGlueOf R R' S S' (threeBlockXiIso R (R' ⊗ S) S') := by
  apply Iso.ext
  simp only [xiAssocTop, topGlueOf, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

/-- **The frame junction** (a proposition; NOT proved here): for every cell `P` on the words of `Ψ(Z, S', R)`,
the frame of `headKappa` inverted and the shape of `(Θ^m_L)⁻¹` around `P` are the a-glue of the upper route `xiAssocTop R' S S' R` around
`P` followed by `xiTgtFrame`. -/
def JHeadFrameSquare (R R' S S' : B) : Prop :=
  ∀ P : psiSrc (R' ⊗ S) S' R ≅ psiTgt (R' ⊗ S) S' R,
    (headFrame R R' S S').symm ≪≫ (thetaLOf R R' S S' P).symm =
      whiskerLeftIso (headLetters R R' S S') (topGlueOf R R' S S' P) ≪≫ xiTgtFrame R R' S S'

/-- **The top square of the head core from its three parts**: algebra of isomorphisms. -/
theorem jHeadTopSquare_of_parts {R R' S S' : B} (h₁ : PsiEqXi R' (S ⊗ S') R) (h₂ : PsiEqXi (R' ⊗ S) S' R)
    (hL : ThetaLEqPsi R R' S S') (hF : JHeadFrameSquare R R' S S') : JHeadTopSquare R R' S S' := by
  unfold JHeadTopSquare leftXi
  unfold ThetaLEqPsi at hL
  unfold PsiEqXi at h₁ h₂
  rw [hL, hF (psiCell (R' ⊗ S) S' R), xiAssocTop_eq_glue, h₁, h₂]
  apply Iso.ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Bicategory.whiskerLeft_comp, Category.assoc]

end BraidedMonoidalBicategory

end Cattrace
