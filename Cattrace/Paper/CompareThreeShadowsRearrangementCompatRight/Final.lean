import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.Reduction
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.Xi
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.SideA
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.SideB
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.Leaves
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rA
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjPentRnA
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rB
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjPentRnB

/-!
# The right residue: the conjugations in the squares' form

The four conjugation theorems (ConjG1rA, ConjPentRnA, ConjG1rB, ConjPentRnB: equalities of isos) restated as the hom-level equalities `hg`, `hp`
that the proved squares `rcR_sideA_of_routes`, `rcR_sideB_of_routes` (SideA, SideB) take. The node module
`Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight` imports this module (together with Reduction, Xi, SideA, SideB, Leaves) and proves
`compareThreeShadows_rearrangement_compat_right` by `compareThreeShadows_rearrangement_compat_right_of_bridges` at the bridges `rcR_RA`, `rcR_RB`
opened at both ends, the three squares, these four lemmas and the three leaves (its statement is the public one; it is not restated here).
The only `sorry`s below the node module are the named ones of `residues/PIECES.md`: `rcR_conjG1rA`, `rcR_conjPentRnA`, `rcR_conjG1rB`, `rcR_conjPentRnB`,
`rcR_xi_leaf`, `rcR_sideA_leaf`, `rcR_sideB_leaf` (Route E instances), `rcR_betaSwap`, `rcR_FComp_opened`, `rcR_pre_frame_opened`, `rcR_RhoB_opened`,
`rcR_openSlot_Xi`, `rcR_openPent_Xi` (the openings' exchanges), and the bookkeeping nodes the generated cells cite (`rebr`). Mirror of the left
residue's `CompareThreeShadowsRearrangementCompat.Final`. G3, right residue worker, 2026-10-30.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory Cattrace.EndMonoidal CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false

noncomputable section

/-- The conjugation `rcR_conjG1rA` in the form SideA's `hg` takes. -/
theorem rcR_hgA (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1rA d M N P (pentRZ0 d)).hom ≫ (rcR_openASlot d M N P).hom = (rcR_openA0 d M N P).hom ≫ (rcR_g1rAOp d M N P).hom := by
  have h := congrArg Iso.hom (rcR_conjG1rA d M N P); simpa only [Iso.trans_hom] using h

/-- The conjugation `rcR_conjPentRnA` in the form SideA's `hp` takes. -/
theorem rcR_hpA (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnA d M N P (d.coevDual ≫ d.coev)).hom ≫ (rcR_openAPent d M N P).hom =
      (rcR_openPentA0 d M N P).hom ≫ (rcR_pentRnAOp d M N P).hom := by
  have h := congrArg Iso.hom (rcR_conjPentRnA d M N P); simpa only [Iso.trans_hom] using h

/-- The conjugation `rcR_conjG1rB` in the form SideB's `hg` takes. -/
theorem rcR_hgB (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1rB d M N P (pentRZ0 d)).hom ≫ (rcR_openBSlot d M N P).hom = (rcR_openB0 d M N P).hom ≫ (rcR_g1rBOp d M N P).hom := by
  have h := congrArg Iso.hom (rcR_conjG1rB d M N P); simpa only [Iso.trans_hom] using h

/-- The conjugation `rcR_conjPentRnB` in the form SideB's `hp` takes. -/
theorem rcR_hpB (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnB d M N P (d.coevDual ≫ d.coev)).hom ≫ (rcR_openBPent d M N P).hom =
      (rcR_openPentB0 d M N P).hom ≫ (rcR_pentRnBOp d M N P).hom := by
  have h := congrArg Iso.hom (rcR_conjPentRnB d M N P); simpa only [Iso.trans_hom] using h

end

end TwoDualizableData

end Cattrace
