import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rBSq1

/-!
# `ConjG1rBSq3`: the slot-pass square of step 10 of `rcR_conjG1rB` (G3 RESIDUE_R, 2026-10-31)

Step 10: the sink `C7` passes the content `Zs` (one `sinkBottomPast` brick, backwards) against its four events passing in turn — the
composite law `rcR_cj_sinkBottomPast_two_inv` three times, the letter `𝟙 A ⊗ₘ Zl₀` read as its four events (`rcR_cjB_Zeq1`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

set_option maxHeartbeats 4000000 in
/-- Step 10 of `g1rB` (C7 passes the content) against steps 10–13 of the replay (C7 passes `b`, `E_6`, `E*_y`, `b'`). -/
theorem rcR_cjB_sq10 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rBStep10 d M N P (pentRZ0 d)).hom
      ((rcRg1rBOpStep10 d M N P).hom ≫ ((rcRg1rBOpStep11 d M N P).hom ≫ ((rcRg1rBOpStep12 d M N P).hom ≫ (rcRg1rBOpStep13 d M N P).hom))) := by
  unfold g1rBStep10 rcRg1rBOpStep10 rcRg1rBOpStep11 rcRg1rBOpStep12 rcRg1rBOpStep13
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 10 (rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp]; refine CastConj.whiskerLeft _ ?_)
  refine CastConj.trans ?_ (rcR_cj_sinkBottomPast_congr_inv d.coevDual (rcR_cjB_Zeq1 d) _)
  refine CastConj.trans ?_ (rcR_cj_sinkBottomPast_two_inv d.coevDual _ _ _).symm
  refine CastConj.comp (rcR_cj_splice _ (by simp only [Category.assoc])) ?_
  rw [← whiskerLeft_comp, ← whiskerLeft_comp]
  refine CastConj.whiskerLeft _ ?_
  refine CastConj.trans ?_ (rcR_cj_sinkBottomPast_two_inv d.coevDual _ _ _).symm
  refine CastConj.comp (rcR_cj_splice _ (by simp only [Category.assoc])) ?_
  rw [← whiskerLeft_comp]
  refine CastConj.whiskerLeft _ ?_
  refine CastConj.trans ?_ (rcR_cj_sinkBottomPast_two_inv d.coevDual _ _ _).symm
  exact CastConj.comp (rcR_cj_splice _ rfl) (CastConj.whiskerLeft _ (rcR_cj_splice _ rfl))

end TwoDualizableData

end Cattrace
