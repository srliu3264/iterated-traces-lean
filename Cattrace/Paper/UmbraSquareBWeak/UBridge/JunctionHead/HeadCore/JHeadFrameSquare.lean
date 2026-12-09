import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.TopSquare.Parts
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.JHeadFrameSquareAbstract
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6eB5
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonCellPentRev
import Cattrace.Bicategory.AdjunctionTransport
import Cattrace.Bicategory.AdjunctionTriangle
import Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TriangleAdjunction
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ThreeBlockXiAssocCut
import Cattrace.Paper.UmbraSquareBWeak.UBridge.PsiUnitCore

/-!
# The frame junction of the top square of the junction head core

One theorem, proved, no `sorry` (proved by SHEAF G2 hand fc for G4, 2026-12-02):

`jHeadFrameSquare (R R' S S' : B) : JHeadFrameSquare R R' S S'`.

The proposition is that of its statement module, unchanged (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.TopSquare.Parts`):
for EVERY isomorphism `P` from the source word to the target word of `Ψ(R' ⊗ S, S', R)`,

`(headFrame R R' S S')⁻¹ ; (thetaLOf R R' S S' P)⁻¹ = (headLetters R R' S S' ◁ topGlueOf R R' S S' P) ; xiTgtFrame R R' S S'`.

It is the third of the three parts into which that module cuts the top square of the junction head core. In words: the frame
`headFrame` of `headKappa`, inverted, followed by `thetaLOf P` inverted (the shape of `cyclicShiftMirrorBraidL S S' R R'` with `P` in
the place of `Ψ(R' ⊗ S, S', R)`), is `topGlueOf P` behind `headLetters` (the associator glue of `xiAssocTop R' S S' R`, the upper route
of the three-block rotation cocycle, after its first cell, with `P⁻¹` in the place of its second three-block cell), followed by the
frame `xiTgtFrame` (`headFrame`, `headLetters`, `xiTgtFrame`: `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ThreeBlockXiAssocCut`;
`thetaLOf`, `topGlueOf`: the statement module). `P⁻¹` occurs once on each side; everything else is structure of the associator and one
pseudonaturality cell of the braiding on each side.

**The class.** The theorem binds `SymmetricMonoidalBicategoryWeak`, the class of the statement module. No syllepsis and no hexagon
occur; the facts used are those named below.

**Proof.** Both sides unfold to chains on the word `a_{R',S,S'⊗R} ⊙ (U_{R'} ⊗ a•_{S,S',R}) ⊙ a•_{R',S⊗S',R} ⊙ b_{R'⊗(S⊗S'),R} ⊙ a•_{R,R',S⊗S'}`;
they compose to the same 2-cell by `JHeadFrameSquareAbstract.jHeadFrameSquare_abs` (any bicategory, one letter per 1-cell and per
cell; `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.JHeadFrameSquareAbstract`), whose hypotheses are closed by:

* `hR3`, `hR0`: the two pentagon cells `cyclicShiftMirrorPentR3 S S' R R'` and `cyclicShiftMirrorPentR0 R R' S S'` unfolded into units and
  counits of the associator around the reversed pentagons `pentRev R' S S' R` and `pentRev R R' S S'` — definitions and coherence;
* `hπ2`: `pentRev_hom_eq_pentagonCell R' S S' R` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonCellPentRev`) — the
  pentagon cell of `xiTgtFrame` against the reversed pentagon;
* `triE`, `triR`: the right triangle identities `assocUnit_assocCounit_right_id R (R' ⊗ S) S'` and
  `whiskerLeftEquiv_assocUnit_assocCounit_right_id R R' S S'` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles`);
* `hLand`: `braidNat_symm_braidNat_inv_symm R` (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6eB5`) at the
  equivalence `a•_{R',S,S'} ⊣ a_{R',S,S'}` — unit the counit of `a` inverted, counit the unit of `a` inverted, triangle identity
  `(assocInvAdj R' S S').left_triangle_explicit` (`Cattrace.Bicategory.AdjunctionTransport`, `Cattrace.Bicategory.AdjunctionTriangle`):
  the pseudonaturality cell of the braiding at `(a•_{R',S,S'}, U_R)` against the one at `(a_{R',S,S'}, U_R)`; the unit forms of that
  landed statement are the inverses of the counit forms by `whiskerRightEquivUnit_symm_eq` and `whiskerLeftEquivCounit_symm_eq`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate`).

The words of the statement and the right-nested words of the abstract theorem differ by re-bracketing only; the tactic `bicategory`
proves the two comparisons.

**Source.** No document states it; the proposition is a comparison of two pastings of this formalization.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **The frame junction**: for every cell `P` on the words of `Ψ(R' ⊗ S, S', R)`, the frame of `headKappa` inverted and the shape of
`(Θ^m_L)⁻¹` around `P` are the associator glue of the upper route `xiAssocTop R' S S' R` around `P` followed by `xiTgtFrame`. -/
theorem jHeadFrameSquare (R R' S S' : B) : JHeadFrameSquare R R' S S' := by
  unfold JHeadFrameSquare
  intro P
  have hL : whiskerLeftEquivUnit R (assocCounit R' S S').symm = (whiskerLeftEquivCounit R (assocCounit R' S S')).symm :=
    (congrArg Iso.symm (whiskerLeftEquivCounit_symm_eq R (assocCounit R' S S').symm)).symm
  have hLand := congrArg Iso.hom (braidNat_symm_braidNat_inv_symm R (assocCounit R' S S').symm (assocUnit R' S S').symm
    (assocInvAdj R' S S').left_triangle_explicit)
  rw [whiskerRightEquivUnit_symm_eq (assocCounit R' S S') R, hL] at hLand
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom] at hLand
  have key := JHeadFrameSquareAbstract.jHeadFrameSquare_abs
    (R3 := cyclicShiftMirrorPentR3 S S' R R') (na := braidNat (assoc R' S S') (𝟙 R)) (Ce := assocCounit R (R' ⊗ S) S')
    (P := P) (Cf := assocCounit (R ⊗ R') S S') (π := pentRev R R' S S') (na' := braidNat (assocInv R' S S') (𝟙 R))
    (um := assocUnit (R' ⊗ S) S' R) (pc := pentagonCell R' S S' R) (Lb := whiskerLeftEquivCounit R' (assocCounit S S' R))
    (ua := assocUnit R' S (S' ⊗ R)) (R0 := cyclicShiftMirrorPentR0 R R' S S')
    (Cq := whiskerRightEquivCounit (assocCounit R' S S') R) (π2 := pentRev R' S S' R)
    (Cr := whiskerLeftEquivCounit R (assocCounit R' S S')) (ue := assocUnit R (R' ⊗ S) S')
    (Ur := whiskerLeftEquivUnit R (assocUnit R' S S'))
    (hR3 := by
      simp only [cyclicShiftMirrorPentR3, varSrcLast, varTgtFirst, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
        Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
      bicategory)
    (hπ2 := by
      rw [pentRev_hom_eq_pentagonCell R' S S' R]
      bicategory)
    (hR0 := by
      simp only [cyclicShiftMirrorPentR0, varTgtLast, varSrcFirst, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
        Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom]
      bicategory)
    (triE := by
      refine Eq.trans ?_ (assocUnit_assocCounit_right_id R (R' ⊗ S) S')
      bicategory)
    (triR := by
      refine Eq.trans ?_ (whiskerLeftEquiv_assocUnit_assocCounit_right_id R R' S S')
      bicategory)
    (hLand := by refine Eq.trans ?_ (hLand.trans ?_) <;> bicategory)
  -- the abstract words are right-nested; the words of the statement are `headLetters ≫ psiTgt` and `b ≫ cyclicShiftMirror`
  have key' := congrArg (fun θ =>
    𝟙 (headLetters R R' S S' ≫ psiTgt R' (S ⊗ S') R) ⊗≫ θ ⊗≫
      𝟙 (braid (R' ⊗ S) (S' ⊗ R) ≫ cyclicShiftMirror S S' R R')) key
  beta_reduce at key'
  apply Iso.ext
  simp only [headFrame, thetaLOf, topGlueOf, xiTgtFrame, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom,
    Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  refine Eq.trans ?_ (key'.trans ?_) <;> bicategory

end BraidedMonoidalBicategory

end Cattrace
