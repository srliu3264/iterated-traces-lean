import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjPentRnBSq1
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegAShapes

/-!
# `rcR_conjPentRnB`, the ladder (G1 hand CRB for G3 RESIDUE_R, 2026-10-31; SCOPE_CONJ.md §2–3)

The fifteen squares of `ConjPentRnBSq1` glued along the slotted route (`xlc_glue`, the last square closing): the slotted route followed by the
last rung cast equals the first rung cast followed by the opened route, the two slot-pass steps of the slotted route against the opened
pairs `(8, 9)` and `(11, 12)`. The first and last rung casts are the landed openings (`rcR_conjPentRnB_h0`, `_hN`), which is how
`ConjPentRnB` reads it.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

variable (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- The opened route with the two slot-pass pairs grouped. -/
theorem rcR_conjPentRnB_opGrouped : rcR_pentRnBOp d M N P =
    rcRpentRnBOpStep1 d M N P ≪≫
      rcRpentRnBOpStep2 d M N P ≪≫
      rcRpentRnBOpStep3 d M N P ≪≫
      rcRpentRnBOpStep4 d M N P ≪≫
      rcRpentRnBOpStep5 d M N P ≪≫
      rcRpentRnBOpStep6 d M N P ≪≫
      rcRpentRnBOpStep7 d M N P ≪≫
      (rcRpentRnBOpStep8 d M N P ≪≫ rcRpentRnBOpStep9 d M N P) ≪≫
      rcRpentRnBOpStep10 d M N P ≪≫
      (rcRpentRnBOpStep11 d M N P ≪≫ rcRpentRnBOpStep12 d M N P) ≪≫
      rcRpentRnBOpStep13 d M N P ≪≫
      rcRpentRnBOpStep14 d M N P ≪≫
      rcRpentRnBOpStep15 d M N P ≪≫
      rcRpentRnBOpStep16 d M N P ≪≫
      rcRpentRnBOpStep17 d M N P := by
  simp only [rcR_pentRnBOp, Iso.trans_assoc]

/-- **The ladder**: the slotted route then the last rung cast is the first rung cast then the opened route. -/
theorem rcR_conjPentRnB_ladder :
    pentRnB d M N P (d.coevDual ≫ d.coev) ≪≫ rcR_conjPentRnBOpen_15 d M N P =
      rcR_conjPentRnBOpen_0 d M N P ≪≫ rcR_pentRnBOp d M N P := by
  simp only [pentRnB, Iso.trans_assoc]
  rw [rcR_conjPentRnB_opGrouped]
  exact xlc_glue (rcR_conjPentRnBSq_1 d M N P)
      (xlc_glue (rcR_conjPentRnBSq_2 d M N P)
      (xlc_glue (rcR_conjPentRnBSq_3 d M N P)
      (xlc_glue (rcR_conjPentRnBSq_4 d M N P)
      (xlc_glue (rcR_conjPentRnBSq_5 d M N P)
      (xlc_glue (rcR_conjPentRnBSq_6 d M N P)
      (xlc_glue (rcR_conjPentRnBSq_7 d M N P)
      (xlc_glue (rcR_conjPentRnBSq_8 d M N P)
      (xlc_glue (rcR_conjPentRnBSq_9 d M N P)
      (xlc_glue (rcR_conjPentRnBSq_10 d M N P)
      (xlc_glue (rcR_conjPentRnBSq_11 d M N P)
      (xlc_glue (rcR_conjPentRnBSq_12 d M N P)
      (xlc_glue (rcR_conjPentRnBSq_13 d M N P)
      (xlc_glue (rcR_conjPentRnBSq_14 d M N P)
      (rcR_conjPentRnBSq_15 d M N P))))))))))))))

end

end TwoDualizableData

end Cattrace
