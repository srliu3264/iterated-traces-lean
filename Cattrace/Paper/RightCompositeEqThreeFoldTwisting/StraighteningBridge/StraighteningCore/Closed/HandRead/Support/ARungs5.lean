import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.AGlue
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.ASteps

/-!
# The two halves of the rungs of the right block A', part 5 (`lem_right_composite_closed_core`, part HandRead.Support.ARungs5)

For each row: the hand step whiskered into the word is the segment cell in the frame (`hsRAr<row>_hand`), the engine step whiskered into the
engine word is the crossing cell in the frame (`hsRAr<row>_eng`); both by `bicategory`. Rows R5i, R4i, R3i. G4 worker, gen_right_coreA.py.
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

/-- The hand half of rung hsR_AR5: the hand step whiskered into the word is `hsRAcR5i_eta` in the frame. -/
theorem hsRArR5i_hand (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep18 d M N P).hom ≫ (hsRAGlueH18 d M N P).hom =
      (hsRAGlueH17 d M N P).hom ≫ hsRAHandPre d M N P ◁ (hsRAcR5i_eta d ▷ hsRAHandSuf d M N P) := by
  simp only [hsRAHandStep18, hsRAGlueH18, hsRAGlueH17, hsRAcR5i_eta, hsRAcR5i_r1_eq, hsRAcR5i_r2_eq, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- The engine half of rung hsR_AR5: the engine step whiskered into the word is `hsRAcR5i_kappa` in the frame. -/
theorem hsRArR5i_eng (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAGlueE12 d M N P).hom ≫ (hsRAStep13 d M N P).hom =
      hsRAPreE d M N P ◁ (hsRAcR5i_kappa d M N P ▷ hsRASufE d M N P) ≫ (hsRAGlueE13 d M N P).hom := by
  simp only [hsRAStep13, hsRAcR5i_kappa, hsRAcR5i_k2_eq, hsRAGlueE12, hsRAGlueE13, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- The hand half of rung hsR_AR4: the hand step whiskered into the word is `hsRAcR4i_eta` in the frame. -/
theorem hsRArR4i_hand (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep19 d M N P).hom ≫ (hsRAGlueH19 d M N P).hom =
      (hsRAGlueH18 d M N P).hom ≫ hsRAHandPre d M N P ◁ (hsRAcR4i_eta d ▷ hsRAHandSuf d M N P) := by
  simp only [hsRAHandStep19, hsRAGlueH19, hsRAGlueH18, hsRAcR4i_eta, hsRAcR4i_r1_eq, hsRAcR4i_r2_eq, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- The engine half of rung hsR_AR4: the engine step whiskered into the word is `hsRAcR4i_kappa` in the frame. -/
theorem hsRArR4i_eng (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAGlueE13 d M N P).hom ≫ (hsRAStep14 d M N P).hom =
      hsRAPreE d M N P ◁ (hsRAcR4i_kappa d M N P ▷ hsRASufE d M N P) ≫ (hsRAGlueE14 d M N P).hom := by
  simp only [hsRAStep14, hsRAcR4i_kappa, hsRAGlueE13, hsRAGlueE14, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- The hand half of rung hsR_AR3: the hand step whiskered into the word is `hsRAcR3i_eta` in the frame. -/
theorem hsRArR3i_hand (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep20 d M N P).hom ≫ (hsRAGlueH20 d M N P).hom =
      (hsRAGlueH19 d M N P).hom ≫ hsRAHandPre d M N P ◁ (hsRAcR3i_eta d ▷ hsRAHandSuf d M N P) := by
  simp only [hsRAHandStep20, hsRAGlueH20, hsRAGlueH19, hsRAcR3i_eta, hsRAcR3i_r1_eq, hsRAcR3i_r2_eq, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

end

end TwoDualizableData

end Cattrace
