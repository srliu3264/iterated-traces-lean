import Cattrace.Paper.ThreeFoldTwistingGamma1SlotR.StageA3
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rASteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjShapesR2
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRF1SigmaBricks
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# `ConjG1rASq3`: the carry squares of `rcR_conjG1rA` (G3 RESIDUE_R, 2026-10-31; SCOPE_CONJ.md §3–4)

The three squares in which a carried kind passes the content `pentRZ0 d = b ≫ E_6 ≫ E*_y ≫ b'` as ONE letter on the left and as FOUR
letters on the right: step 4 (the source `Cc` past the bare content; the replay's unit-form bricks `srcEmptyPast`, `sinkSrcSwapAbove`
are the source carry with the same `blockInterchange d.coev _` core — `xrs_castConj_*`, `sinkSrcSwapAbove_eq`), step 11 (the source
`E8` under the strand `A` past the content under `d*`; `rcR_cj_srcBottomPast_two_tl` three times) and step 34 (the box `P` under the
strands `A, d*` past the F-form content under `d*`; `rcR_cj_bI_two` three times). Each is the composite law of its kind iterated.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The bare content as its four events (the composite is right-nested). -/
theorem rcR_cjA_Zeq0b (d : TwoDualizableData A) :
    pentRZ0 d = braid A d.dual ≫ (d.ev ≫ (d.evDual ≫ braid d.dual A)) := rfl

/-- The content under the strand `d*` (word 10's letter) equals its four opened events (the unit forms of the sink and the source cancel). -/
theorem rcR_cjA_Zeq1n (d : TwoDualizableData A) :
    (𝟙 d.dual ⊗ₘ pentRZ0 d) =
    (𝟙 d.dual ⊗ₘ (braid A d.dual)) ≫ (((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual) ≫ ((runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)) ≫ (𝟙 d.dual ⊗ₘ (braid d.dual A)))) := by
  simp only [pentRZ0, id_tensorHom_comp, Category.assoc, runit_eqToHom, runitInv_eqToHom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The F-form content under the strand `d*` (word 33's letter, rest `d* ⊗ A`) equals its four opened events. -/
theorem rcR_cjA_ZeqF1 (d : TwoDualizableData A) :
    (𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A) ≫ (pentRZ0 d ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A))) =
    (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫
    ((𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A))) ≫
    ((𝟙 d.dual ⊗ₘ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A))) ≫
    (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A)))))) := by
  have h := (rcR_cj_isCast_openSlotFour (braid A d.dual) d.ev d.evDual (braid d.dual A) (d.dual ⊗ A)).choose
  simp only [pentRZ0]; refine (congrArg (fun x => 𝟙 d.dual ⊗ₘ x) h).trans ?_; simp only [id_tensorHom_comp, Category.assoc]

/-- The source `Cc` past the inserted source `E*_y`: the replay's `srcEmptyPast` is the source carry (the same `blockInterchange d.coev d.evDual` core). -/
theorem rcR_cjA_src_evDual (d : TwoDualizableData A) :
    CastConj (srcBottomPast d.coev d.evDual).hom (srcEmptyPast d.evDual d.coev).hom :=
  (xrs_castConj_srcEmptyPast d.evDual d.coev).trans (xrs_castConj_srcBottomPast d.coev d.evDual).symm

/-- Step 4 of `g1rA` (`Cc` past the bare content) against steps 4–7 of the replay (`Cc` past `b'`, `E*_y`, `E_6`, `b`). -/
theorem rcR_cjA_sq4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep4 d M N P (pentRZ0 d)).hom
      ((((rcRg1rAOpStep4 d M N P).hom ≫ (rcRg1rAOpStep5 d M N P).hom) ≫ (rcRg1rAOpStep6 d M N P).hom) ≫ (rcRg1rAOpStep7 d M N P).hom) := by
  unfold g1rAStep4 rcRg1rAOpStep4 rcRg1rAOpStep5 rcRg1rAOpStep6 rcRg1rAOpStep7
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 2 (rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp]; refine CastConj.whiskerLeft _ ?_)
  refine CastConj.trans ?_ (rcR_cj_srcBottomPast_congr d.coev (rcR_cjA_Zeq0b d) _)
  refine CastConj.trans ?_ (rcR_cj_srcBottomPast_two_hom d.coev _ _ _).symm
  refine CastConj.comp ?_ (rcR_cj_splice _ (by simp only [id_tensorHom_comp, Category.assoc, runit_eqToHom, runitInv_eqToHom, id_tensorHom_eqToHom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]))
  rw [← whiskerLeft_comp, ← whiskerLeft_comp]
  refine CastConj.whiskerLeft _ ?_
  refine CastConj.trans ?_ (rcR_cj_srcBottomPast_two_hom d.coev _ _ _).symm
  refine CastConj.comp ?_ (rcR_cj_splice_recast (rcR_cj_sinkSrcSwapAbove d.ev d.coev) (by simp only [id_tensorHom_comp, Category.assoc, runit_eqToHom, runitInv_eqToHom, id_tensorHom_eqToHom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]))
  rw [← whiskerLeft_comp]
  refine CastConj.whiskerLeft _ ?_
  refine CastConj.trans ?_ (rcR_cj_srcBottomPast_two_hom d.coev _ _ _).symm
  exact CastConj.comp (CastConj.whiskerLeft _ (rcR_cj_splice _ rfl)) (rcR_cj_splice_cj (rcR_cjA_src_evDual d) _)

/-- Step 11 of `g1rA` (`E8` under `A` past the content under `d*`) against steps 14–17 of the replay. -/
theorem rcR_cjA_sq11 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep11 d M N P (pentRZ0 d)).hom
      ((((rcRg1rAOpStep14 d M N P).hom ≫ (rcRg1rAOpStep15 d M N P).hom) ≫ (rcRg1rAOpStep16 d M N P).hom) ≫ (rcRg1rAOpStep17 d M N P).hom) := by
  unfold g1rAStep11 rcRg1rAOpStep14 rcRg1rAOpStep15 rcRg1rAOpStep16 rcRg1rAOpStep17
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 3 (rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp]; refine CastConj.whiskerLeft _ ?_)
  refine CastConj.trans ?_ (rcR_cj_srcBottomPast_tl_congr A d.evDual (rcR_cjA_Zeq1n d) _)
  refine CastConj.trans ?_ (rcR_cj_srcBottomPast_two_tl A d.evDual _ _ _).symm
  refine CastConj.comp ?_ (rcR_cj_splice _ (by simp only [id_tensorHom_comp, Category.assoc]))
  rw [← whiskerLeft_comp, ← whiskerLeft_comp]
  refine CastConj.whiskerLeft _ ?_
  refine CastConj.trans ?_ (rcR_cj_srcBottomPast_two_tl A d.evDual _ _ _).symm
  refine CastConj.comp ?_ (rcR_cj_splice _ (by simp only [id_tensorHom_comp, Category.assoc]))
  rw [← whiskerLeft_comp]
  refine CastConj.whiskerLeft _ ?_
  refine CastConj.trans ?_ (rcR_cj_srcBottomPast_two_tl A d.evDual _ _ _).symm
  exact CastConj.comp (CastConj.whiskerLeft _ (rcR_cj_splice _ rfl)) (rcR_cj_splice _ (by simp only [id_tensorHom_comp, Category.assoc]))

set_option maxHeartbeats 4000000 in
/-- Step 34 of `g1rA` (`P` under `A, d*` past the F-form content under `d*`) against steps 46–49 of the replay. -/
theorem rcR_cjA_sq34 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep34 d M N P (pentRZ0 d)).hom
      ((((rcRg1rAOpStep46 d M N P).hom ≫ (rcRg1rAOpStep47 d M N P).hom) ≫ (rcRg1rAOpStep48 d M N P).hom) ≫ (rcRg1rAOpStep49 d M N P).hom) := by
  unfold g1rAStep34 rcRg1rAOpStep46 rcRg1rAOpStep47 rcRg1rAOpStep48 rcRg1rAOpStep49
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 7 (rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp]; refine CastConj.whiskerLeft _ ?_)
  refine CastConj.trans ?_ (rcR_cj_bI_congr A d.dual P (rcR_cjA_ZeqF1 d) _)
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
