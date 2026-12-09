import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rBSq2
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rBSq3
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rBSq4
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rBSq5

/-!
# `ConjG1rBLadder`: the conjugation `rcR_conjG1rB` from its 22 squares (G3 RESIDUE_R, 2026-10-31)

`rcR_cjB_chain`: the landed route and the replayed route are conjugate by casts (`CastConj.comp` of the 22 squares, the replay's 31 steps
grouped by the slotted steps). The conjugation itself (`rcR_conjG1rB`, module `ConjG1rB`) is `rcR_cj_to_conj` of this chain with the two end
openings' cast rows (`rcR_cjB_isCast_openB0`, `rcR_cjB_isCast_openBSlot`); it is not restated here (landing rule: no word-for-word duplicate).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The two routes are conjugate by casts: the 22 squares composed. -/
theorem rcR_cjB_chain (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rB d M N P (pentRZ0 d)).hom (rcR_g1rBOp d M N P).hom := by
  have h := CastConj.comp (rcR_cjB_sq1 d M N P) (CastConj.comp (rcR_cjB_sq2 d M N P) (CastConj.comp (rcR_cjB_sq3 d M N P)
    (CastConj.comp (rcR_cjB_sq4 d M N P) (CastConj.comp (rcR_cjB_sq5 d M N P) (CastConj.comp (rcR_cjB_sq6 d M N P)
    (CastConj.comp (rcR_cjB_sq7 d M N P) (CastConj.comp (rcR_cjB_sq8 d M N P) (CastConj.comp (rcR_cjB_sq9 d M N P)
    (CastConj.comp (rcR_cjB_sq10 d M N P) (CastConj.comp (rcR_cjB_sq11 d M N P) (CastConj.comp (rcR_cjB_sq12 d M N P)
    (CastConj.comp (rcR_cjB_sq13 d M N P) (CastConj.comp (rcR_cjB_sq14 d M N P) (CastConj.comp (rcR_cjB_sq15 d M N P)
    (CastConj.comp (rcR_cjB_sq16 d M N P) (CastConj.comp (rcR_cjB_sq17 d M N P) (CastConj.comp (rcR_cjB_sq18 d M N P)
    (CastConj.comp (rcR_cjB_sq19 d M N P) (CastConj.comp (rcR_cjB_sq20 d M N P) (CastConj.comp (rcR_cjB_sq21 d M N P)
    (rcR_cjB_sq22 d M N P)))))))))))))))))))))
  unfold g1rB rcR_g1rBOp
  simp only [Iso.trans_hom]
  exact CastConj.of_eq h (by simp only [Category.assoc])

end TwoDualizableData

end Cattrace
