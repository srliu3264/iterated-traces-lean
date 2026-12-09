import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.Reduction
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.Xi
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.SideA
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.SideB
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.Leaves
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sA
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjPentLnA
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sB
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjPentLnB

/-!
# The left residue's last helpers

The four conjugations (ConjG1sA, ConjPentLnA, ConjG1sB, ConjPentLnB) in the `.hom` forms the squares SideA and SideB take (`hg`, `hp`). With them,
the node module `Cattrace.Paper.CompareThreeShadowsRearrangementCompat` proves `compareThreeShadows_rearrangement_compat` (the left pentagon
residue of Figure 7.2, Theorem 6.18) from the proved reduction `compareThreeShadows_rearrangement_compat_of_bridges` (Reduction) with the bridges
`rcL_RA`, `rcL_RB` opened at both ends, the three squares (Xi, SideA, SideB), these helpers and the three leaves (Leaves) — see the node module's
proof. The only `sorry`s below the node theorem are the named ones of PIECES.md: `rcL_conjG1sA`, `rcL_conjPentLnA`, `rcL_conjG1sB`, `rcL_conjPentLnB`,
`rcL_xi_leaf`, `rcL_sideA_leaf`, `rcL_sideB_leaf` (Route E instances), `rcL_betaSwap`, `rcL_pairCancel`, `rcL_FComp_opened`, `rcL_rhoB_open`,
`rcL_xiSlot_exchange`, `rcL_xiPent_exchange` (the openings' exchanges), and the generic slot-move statements the kit rows cite.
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

/-- The conjugation `rcL_conjG1sA` in the form SideA's `hg` takes. -/
theorem rcL_hgA (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1sA d M N P (pentLZ0 d)).hom ≫ (rcL_openASlot d M N P).hom = (rcL_open0ASlot d M N P).hom ≫ (rcL_g1sAOp d M N P).hom := by
  have h := congrArg Iso.hom (rcL_conjG1sA d M N P); simpa only [Iso.trans_hom] using h

/-- The conjugation `rcL_conjPentLnA` in the form SideA's `hp` takes. -/
theorem rcL_hpA (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentLnA d M N P (d.coevDual ≫ d.coev)).hom ≫ (rcL_openAPent d M N P).hom = (rcL_open0APent d M N P).hom ≫ (rcL_pentLnAOp d M N P).hom := by
  have h := congrArg Iso.hom (rcL_conjPentLnA d M N P); simpa only [Iso.trans_hom] using h

/-- The conjugation `rcL_conjG1sB` in the form SideB's `hg` takes. -/
theorem rcL_hgB (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1sB d M N P (pentLZ0 d)).hom ≫ (rcL_openBSlot d M N P).hom = (rcL_open0BSlot d M N P).hom ≫ (rcL_g1sBOp d M N P).hom := by
  have h := congrArg Iso.hom (rcL_conjG1sB d M N P); simpa only [Iso.trans_hom] using h

/-- The conjugation `rcL_conjPentLnB` in the form SideB's `hp` takes, at `pentLnBop = rcL_B3open⁻¹ ≪≫ rcL_pentLnBOp`. -/
theorem rcL_hpB (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentLnB d M N P (d.coevDual ≫ d.coev)).hom ≫ (rcL_openBPent d M N P).hom =
      (rcL_open0BPentB3 d M N P).hom ≫ ((rcL_B3open d M N P).symm ≪≫ rcL_pentLnBOp d M N P).hom := by
  have h := congrArg Iso.hom (rcL_conjPentLnB d M N P); simp only [Iso.trans_hom] at h
  simp only [rcL_open0BPentB3, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]; exact h

end

end TwoDualizableData

end Cattrace
