import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.TopSquare.Parts
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ThetaLPsiAbstract
import Cattrace.Paper.UmbraSquareBWeak.UBridge.PsiUnitCore
import Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Jump
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The left mirror cyclic-shift braid is the three-object block cell `Ψ` between its frames

One theorem, proved, no `sorry` (proved by SHEAF G2 hand pb for G4, 2026-12-02; the text is generated, by the script
`lean/.sandbox/G2/peelback_pb/g4loan/gen/gen_thetaL.py`):

`thetaL_eq_psi (R R' S S' : B) : ThetaLEqPsi R R' S S'`.

The proposition is that of its statement module, unchanged
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.TopSquare.Parts`): with `Z = R' ⊗ S`,

`cyclicShiftMirrorBraidL S S' R R' = thetaLOf R R' S S' (psiCell Z S' R)`.

The statement module lists it as (Q1b), the second of the three parts from which its theorem `jHeadTopSquare_of_parts` assembles the
square `JHeadTopSquare R R' S S'`; the label (Q1b) of the declaration docstring below is that one.

## In words

`b` is the braiding, `a`, `a•` the associator and its adjoint inverse, `U_W` the identity 1-cell, `ν` the syllepsis.

* `cyclicShiftMirrorBraidL S S' R R'` (`Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror`) is the cell `Θ^m_L` of the mirror
  cyclic shift at `(S, S', R, R')`, a 2-isomorphism `b_{Z,S'⊗R} ⊙ cyclicShiftMirror S S' R R' ≅ cyclicShiftMirrorMid S S' R R'` in five
  steps.
* `psiCell X V Z'` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.PsiUnitCore`) is the block cell
  `Ψ(X, V, Z') : b_{X,V⊗Z'} ⊙ a_{V,Z',X} ⊙ b_{V,Z'⊗X} ≅ a•_{X,V,Z'} ⊙ b_{X⊗V,Z'} ⊙ a•_{Z',X,V}`.
* `thetaLOf R R' S S' P` (the statement module) is a cell `P` on the two words of `Ψ(Z, S', R)`, whiskered by the tail
  `thetaLTail R R' S S' = a_{R,Z,S'} ⊙ (U_R ⊗ a_{R',S,S'}) ⊙ a•_{R,R',S⊗S'}` and followed by the counit of `a_{R,Z,S'}`.

At `(X, V, Z') = (Z, S', R)` the cells of the two sides correspond one by one:

* the first cell of both is the hexagon modification `R` at `(Z, S', R)` with its first letter carried to the target
  (`varSrcFirst (assocCounit Z S' R) (hexR Z S' R)`);
* the inverse of the hexagon modification `S` at `(S', Z, R)` with its two cancellations (the unit of `a_{S',Z,R}` inverted, the counit
  of `a_{R,S',Z}`), the inverse of the pseudonaturality square of `b` at `(b_{S',Z}, U_R)` and the syllepsis `ν_{Z,S'}` under `− ⊗ U_R`
  (`whiskerRightEquivCounit (syllepsis Z S') R`) occur in both — on the side of `Ψ` with `a•_{R,Z,S'} ⊙ a_{R,Z,S'}` behind them;
* the second cell of `cyclicShiftMirrorBraidL` is `θ = varSrcFirst (assocCounit S' R Z) (hexR S' R Z)`, on `b_{S',R⊗Z} ⊙ a_{R,Z,S'}`; the
  corresponding cell of `Ψ` is `varSrcLast (assocUnit R Z S') θ`, on `b_{S',R⊗Z}` alone — the same cell with the letter `a_{R,Z,S'}` carried to
  the target as `a•_{R,Z,S'}` — and `thetaLOf` ends with the counit `assocCounit R Z S'`, which closes that pair.

So the equation says: opening `θ` by the unit of `a_{R,Z,S'}` and closing by its counit behind the remaining cells changes nothing.

## The class

The theorem binds `SymmetricMonoidalBicategoryWeak`, the class over which its statement module is typed; `psiCell` is typed over
`SyllepticMonoidalBicategoryStructWeak`. No event, no unit 0-cell, no triangle 2-cell of a dual pair occurs.

## Proof

Both sides unfold to chains of whiskered cells. `ThetaLPsiAbstract.thetaLPsi_abs` (any bicategory, one letter per 1-cell and per
cell; `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ThetaLPsiAbstract`) carries the counit in front of the cells
behind the opened cell (one interchange: they act on other letters) and closes by its hypothesis `hV`: the cell
`varSrcLast (assocUnit R Z S') θ`, whiskered by `a_{R,Z,S'}` and followed by the counit, is `θ`. That hypothesis is the landed
`varSrcLast_whiskerRight_cancel` (`Cattrace.Bicategory.Monoidal.SlotUnitForms.Jump`) with the left triangle identity
`assocUnit_assocCounit_left R Z S'` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles`). The tactic `bicategory`
proves the two re-bracketings. Nothing else of the classes is used.

**Source.** No document states it. The consumer is `jHeadTopSquare_of_parts` of the statement module, which takes `ThetaLEqPsi R R' S S'`
as one of its hypotheses.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(Q1b)**: `Θ^m_L` at `(S, S', R, R')` is `Ψ(R' ⊗ S, S', R)` between its frames — `cyclicShiftMirrorBraidL S S' R R' =
thetaLOf R R' S S' (psiCell (R' ⊗ S) S' R)`. One interchange and one triangle identity of `a` (`ThetaLPsiAbstract.thetaLPsi_abs`,
`varSrcLast_whiskerRight_cancel`, `assocUnit_assocCounit_left`); coherence of `⊙`. -/
theorem thetaL_eq_psi (R R' S S' : B) : ThetaLEqPsi R R' S S' := by
  unfold ThetaLEqPsi
  apply Iso.ext
  have hC := varSrcLast_whiskerRight_cancel (assocUnit R (R' ⊗ S) S') (assocCounit R (R' ⊗ S) S')
    (assocUnit_assocCounit_left R (R' ⊗ S) S') (varSrcFirst (assocCounit S' R (R' ⊗ S)) (hexR S' R (R' ⊗ S)))
  have hV : (𝟙 (braid S' (R ⊗ (R' ⊗ S)) ≫ assoc R (R' ⊗ S) S') ⊗≫ (varSrcLast (assocUnit R (R' ⊗ S) S') (varSrcFirst (assocCounit S' R (R' ⊗ S)) (hexR S' R (R' ⊗ S))) ≪⊗≫ Iso.refl _ : braid S' (R ⊗ (R' ⊗ S)) ≅ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ braid S' (R' ⊗ S)) ≫ assocInv R (R' ⊗ S) S').hom ▷ (assoc R (R' ⊗ S) S') ⊗≫
        (assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ braid S' (R' ⊗ S))) ◁ (assocCounit R (R' ⊗ S) S').hom ⊗≫
        𝟙 (assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ braid S' (R' ⊗ S))) :
        braid S' (R ⊗ (R' ⊗ S)) ≫ assoc R (R' ⊗ S) S' ⟶ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ braid S' (R' ⊗ S))) =
      𝟙 (braid S' (R ⊗ (R' ⊗ S)) ≫ assoc R (R' ⊗ S) S') ⊗≫ (varSrcFirst (assocCounit S' R (R' ⊗ S)) (hexR S' R (R' ⊗ S))).hom ⊗≫
        𝟙 (assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ braid S' (R' ⊗ S))) := by
    refine Eq.trans ?_ (hC.trans ?_)
    · simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom]
      bicategory
    · bicategory
  have key := ThetaLPsiAbstract.thetaLPsi_abs (t := (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))
    (varSrcFirst (assocCounit (R' ⊗ S) S' R) (hexR (R' ⊗ S) S' R))
    (varSrcFirst (assocCounit S' R (R' ⊗ S)) (hexR S' R (R' ⊗ S)))
    (varSrcLast (assocUnit R (R' ⊗ S) S') (varSrcFirst (assocCounit S' R (R' ⊗ S)) (hexR S' R (R' ⊗ S))) ≪⊗≫ Iso.refl _ : braid S' (R ⊗ (R' ⊗ S)) ≅ assocInv S' R (R' ⊗ S) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ braid S' (R' ⊗ S)) ≫ assocInv R (R' ⊗ S) S')
    (hexS S' (R' ⊗ S) R).symm
    (assocUnit S' (R' ⊗ S) R).symm
    (assocCounit R S' (R' ⊗ S))
    (braidNat (braid S' (R' ⊗ S)) (𝟙 R)).symm
    (whiskerRightEquivCounit (syllepsis (R' ⊗ S) S') R)
    (assocCounit R (R' ⊗ S) S')
    hV
  refine Eq.trans ?_ (key.symm.trans ?_)
  · simp only [cyclicShiftMirrorBraidL, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  · simp only [thetaLOf, thetaLTail, psiCell, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory

end BraidedMonoidalBicategory

end Cattrace
