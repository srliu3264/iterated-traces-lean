import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rBSq1

/-!
# `ConjG1rBSq4`: the slot-pass square of step 15 of `rcR_conjG1rB` (G3 RESIDUE_R, 2026-10-31)

Step 15: the box `P` passes the content `Zs` (one `blockInterchange` brick under the nest `A, d*`) against its four events passed in turn —
the composite law `rcR_cj_bI_two` three times, the bare letter read as its four events (`rcR_cjB_Zeq0`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The content's F-form letter (bare: as the box kind passes it) equals its four opened events (`openSlotFour`'s 1-cell equation). -/
theorem rcR_cjB_Zeq0 (d : TwoDualizableData A) :
    (assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A)) ≫ (pentRZ0 d ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ assoc A d.dual (d.dual ⊗ (d.dual ⊗ A))) =
    (((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫
    ((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A))) ≫
    ((lunitInv (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫
    (((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A)))))) := by
  simp only [pentRZ0]
  exact (rcR_cj_isCast_openSlotFour (braid A d.dual) d.ev d.evDual (braid d.dual A) (d.dual ⊗ (d.dual ⊗ A))).choose

set_option maxHeartbeats 4000000 in
/-- Step 15 of `g1rB` (P passes the content) against steps 18–21 of the replay (P passes `b'`, `E*_y`, `E_6`, `b`). -/
theorem rcR_cjB_sq15 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rBStep15 d M N P (pentRZ0 d)).hom
      ((rcRg1rBOpStep18 d M N P).hom ≫ ((rcRg1rBOpStep19 d M N P).hom ≫ ((rcRg1rBOpStep20 d M N P).hom ≫ (rcRg1rBOpStep21 d M N P).hom))) := by
  rw [← Category.assoc, ← Category.assoc]
  unfold g1rBStep15 rcRg1rBOpStep18 rcRg1rBOpStep19 rcRg1rBOpStep20 rcRg1rBOpStep21
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 10 (rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp]; refine CastConj.whiskerLeft _ ?_)
  refine CastConj.trans ?_ (rcR_cj_bI_congr A d.dual P (rcR_cjB_Zeq0 d) _)
  refine CastConj.trans ?_ (rcR_cj_bI_two A d.dual P _ _ _).symm
  refine CastConj.comp ?_ (rcR_cj_splice _ (by simp only [id_tensorHom_comp, Category.assoc]))
  rw [← whiskerLeft_comp, ← whiskerLeft_comp]
  refine CastConj.whiskerLeft _ ?_
  refine CastConj.trans ?_ (rcR_cj_bI_two A d.dual P _ _ _).symm
  refine CastConj.comp ?_ (rcR_cj_splice _ (by simp only [id_tensorHom_comp, Category.assoc]))
  rw [← whiskerLeft_comp]
  refine CastConj.whiskerLeft _ ?_
  refine CastConj.trans ?_ (rcR_cj_bI_two A d.dual P _ _ _).symm
  exact CastConj.comp (CastConj.whiskerLeft _ (rcR_cj_splice _ rfl)) (rcR_cj_splice _ (by simp only [id_tensorHom_comp, Category.assoc]))

end TwoDualizableData

end Cattrace
