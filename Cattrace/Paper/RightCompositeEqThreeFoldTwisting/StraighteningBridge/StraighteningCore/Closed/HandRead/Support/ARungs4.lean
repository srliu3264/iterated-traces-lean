import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.AGlue
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.ASteps

/-!
# The two halves of the rungs of the right block A', part 4 (`lem_right_composite_closed_core`, part HandRead.Support.ARungs4)

For each row: the hand step whiskered into the word is the segment cell in the frame (`hsRAr<row>_hand`), the engine step whiskered into the
engine word is the crossing cell in the frame (`hsRAr<row>_eng`); both by `bicategory`. Rows R6i, R5bi, R5ai. G4 worker, gen_right_coreA.py.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

/-- The hand half of rung hsR_AR6: the hand step whiskered into the word is `hsRAcR6i_eta` in the frame. -/
theorem hsRArR6i_hand (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep15 d M N P).hom ≫ (hsRAGlueH15 d M N P).hom =
      (hsRAGlueH14 d M N P).hom ≫ hsRAHandPre d M N P ◁ (hsRAcR6i_eta d ▷ hsRAHandSuf d M N P) := by
  simp only [hsRAHandStep15, hsRAGlueH15, hsRAGlueH14, hsRAcR6i_eta, hsRAcR6i_r1_eq, hsRAcR6i_r2_eq, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- The engine half of rung hsR_AR6: the engine step whiskered into the word is `hsRAcR6i_kappa` in the frame. -/
theorem hsRArR6i_eng (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAGlueE11 d M N P).hom ≫ (hsRAStep12 d M N P).hom =
      hsRAPreE d M N P ◁ (hsRAcR6i_kappa d M N P ▷ hsRASufE d M N P) ≫ (hsRAGlueE12 d M N P).hom := by
  simp only [hsRAStep12, hsRAcR6i_kappa, hsRAGlueE11, hsRAGlueE12, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- The hand half of rung hsR_AR5b: the hand step whiskered into the word is `hsRAcR5bi_eta` in the frame. -/
theorem hsRArR5bi_hand (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep16 d M N P).hom ≫ (hsRAGlueH16 d M N P).hom =
      (hsRAGlueH15 d M N P).hom ≫ hsRAHandPre d M N P ◁ (hsRAcR5bi_eta d ▷ hsRAHandSuf d M N P) := by
  simp only [hsRAHandStep16, hsRAGlueH16, hsRAGlueH15, hsRAcR5bi_eta, hsRAcR5bi_r1_eq, hsRAcR5bi_r2_eq, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- The hand half of rung hsR_AR5a: the hand step whiskered into the word is `hsRAcR5ai_eta` in the frame. -/
theorem hsRArR5ai_hand (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep17 d M N P).hom ≫ (hsRAGlueH17 d M N P).hom =
      (hsRAGlueH16 d M N P).hom ≫ hsRAHandPre d M N P ◁ (hsRAcR5ai_eta d ▷ hsRAHandSuf d M N P) := by
  simp only [hsRAHandStep17, hsRAGlueH17, hsRAGlueH16, hsRAcR5ai_eta, hsRAcR5ai_r1_eq, hsRAcR5ai_r2_eq, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

end

end TwoDualizableData

end Cattrace
