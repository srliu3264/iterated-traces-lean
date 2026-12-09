import Cattrace.Paper.ThreeFoldTwistingGamma1SlotR.StageA3
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rASteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjShapesR2
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rBSq1
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafNest

/-!
# `ConjG1rASq6`: the re-nest blocks of `rcR_conjG1rA` (G3 RESIDUE_R, 2026-10-31; SCOPE_CONJ.md §3–4)

Steps 36–38 of `g1rA` act on the F-form content as one letter; the replay closes the four events back into that letter (step 51, a cast),
replays steps 36 and 37 verbatim (steps 52, 53), re-opens (step 54, a cast) and replays step 38 verbatim (step 55).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The replay's closing of the four events under `[A, d*, A, d*]` (step 51) is a cast (`openSlotFour`, `nestIso`, `nestSplit₄`). -/
theorem rcR_cjA_isCast_step51 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCast (rcRg1rAOpStep51 d M N P).hom := by
  unfold rcRg1rAOpStep51
  refine IsCastIso.inv ?_
  iterate 8 (refine IsCastIso.whiskerLeftIso _ ?_)
  exact IsCastIso.trans (IsCastIso.whiskerRightIso (isCast_nestIso_of _ _ (rcR_cj_isCast_openSlotFour _ _ _ _ _)) _) (by kit_closure)

/-- The replay's re-opening of the content under `[A, d*, A]` (step 54) is a cast. -/
theorem rcR_cjA_isCast_step54 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCast (rcRg1rAOpStep54 d M N P).hom := by
  unfold rcRg1rAOpStep54
  iterate 9 (refine IsCastIso.whiskerLeftIso _ ?_)
  exact IsCastIso.trans (IsCastIso.whiskerRightIso (isCast_nestIso_of _ _ (rcR_cj_isCast_openSlotFour _ _ _ _ _)) _) (by kit_closure)

/-- Step 36 against the block 51–52 (close, then the step verbatim). -/
theorem rcR_cjA_sq36 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep36 d M N P (pentRZ0 d)).hom ((rcRg1rAOpStep51 d M N P).hom ≫ (rcRg1rAOpStep52 d M N P).hom) :=
  CastConj.comp_left (rcR_cjA_isCast_step51 d M N P) (CastConj.refl _)

/-- Step 37 against step 53 (verbatim). -/
theorem rcR_cjA_sq37 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep37 d M N P (pentRZ0 d)).hom (rcRg1rAOpStep53 d M N P).hom :=
  CastConj.refl _

/-- Step 38 against step 55 (passive: the same brick `slideUnderT`; the content in the prefix at position 10, as one letter on the left and
as four on the right under the strands `A, d*, A` — `rcR_cjB_Zeq3`). -/
theorem rcR_cjA_sq38p (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep38 d M N P (pentRZ0 d)).hom (rcRg1rAOpStep55 d M N P).hom := by
  unfold g1rAStep38 rcRg1rAOpStep55
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 9 (refine CastConj.whiskerLeft _ ?_)
  refine (rcR_cj_nest₄ _ _ _ _ _).trans (CastConj.whiskerLeft_congr (rcR_cjB_Zeq3 d) ?_)
  iterate 2 (refine CastConj.whiskerLeft _ ?_)
  exact rcR_cj_splice12 _ rfl

/-- Step 38 against the block 54–55 (re-open, then the step on the opened words). -/
theorem rcR_cjA_sq38 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep38 d M N P (pentRZ0 d)).hom ((rcRg1rAOpStep54 d M N P).hom ≫ (rcRg1rAOpStep55 d M N P).hom) :=
  CastConj.comp_left (rcR_cjA_isCast_step54 d M N P) (rcR_cjA_sq38p d M N P)

end TwoDualizableData

end Cattrace
