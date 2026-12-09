import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.AGlue
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.ASteps

/-!
# The two halves of the rungs of the right block A', part 3 (`lem_right_composite_closed_core`, part HandRead.Support.ARungs3)

For each row: the hand step whiskered into the word is the segment cell in the frame (`hsRAr<row>_hand`), the engine step whiskered into the
engine word is the crossing cell in the frame (`hsRAr<row>_eng`); both by `bicategory`. Rows L5, R8i, R7i. G4 worker, gen_right_coreA.py.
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

/-- The hand half of rung hsR_AL5: the hand step whiskered into the word is `hsRAcL5_eta` in the frame. -/
theorem hsRArL5_hand (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep12 d M N P).hom ≫ (hsRAGlueH12 d M N P).hom =
      (hsRAGlueH11 d M N P).hom ≫ hsRAHandPre d M N P ◁ (hsRAcL5_eta d ▷ hsRAHandSuf d M N P) := by
  simp only [hsRAHandStep12, hsRAGlueH12, hsRAGlueH11, hsRAcL5_eta, hsRAcL5_r1_eq, hsRAcL5_r2_eq, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- The engine half of rung hsR_AL5: the engine step whiskered into the word is `hsRAcL5_kappa` in the frame. -/
theorem hsRArL5_eng (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAGlueE9 d M N P).hom ≫ (hsRAStep10 d M N P).hom =
      hsRAPreE d M N P ◁ (hsRAcL5_kappa d M N P ▷ hsRASufE d M N P) ≫ (hsRAGlueE10 d M N P).hom := by
  simp only [hsRAStep10, hsRAcL5_kappa, hsRAcL5_k1_eq, hsRAcL5_k2_eq, hsRAGlueE9, hsRAGlueE10, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- The hand half of rung hsR_AR8: the hand step whiskered into the word is `hsRAcR8i_eta` in the frame. -/
theorem hsRArR8i_hand (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep13 d M N P).hom ≫ (hsRAGlueH13 d M N P).hom =
      (hsRAGlueH12 d M N P).hom ≫ hsRAHandPre d M N P ◁ (hsRAcR8i_eta d ▷ hsRAHandSuf d M N P) := by
  simp only [hsRAHandStep13, hsRAGlueH13, hsRAGlueH12, hsRAcR8i_eta, hsRAcR8i_r1_eq, hsRAcR8i_r2_eq, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- The hand half of rung hsR_AR7: the hand step whiskered into the word is `hsRAcR7i_eta` in the frame. -/
theorem hsRArR7i_hand (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep14 d M N P).hom ≫ (hsRAGlueH14 d M N P).hom =
      (hsRAGlueH13 d M N P).hom ≫ hsRAHandPre d M N P ◁ (hsRAcR7i_eta d ▷ hsRAHandSuf d M N P) := by
  simp only [hsRAHandStep14, hsRAGlueH14, hsRAGlueH13, hsRAcR7i_eta, hsRAcR7i_r1_eq, hsRAcR7i_r2_eq, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- The engine half of rung hsR_AR7: the engine step whiskered into the word is `hsRAcR7i_kappa` in the frame. -/
theorem hsRArR7i_eng (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAGlueE10 d M N P).hom ≫ (hsRAStep11 d M N P).hom =
      hsRAPreE d M N P ◁ (hsRAcR7i_kappa d M N P ▷ hsRASufE d M N P) ≫ (hsRAGlueE11 d M N P).hom := by
  simp only [hsRAStep11, hsRAcR7i_kappa, hsRAcR7i_k1_eq, hsRAcR7i_k2_eq, hsRAGlueE10, hsRAGlueE11, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

end

end TwoDualizableData

end Cattrace
