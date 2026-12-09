import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.AGlue
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.ASteps

/-!
# The two halves of the rungs of the right block A', part 1 (`lem_right_composite_closed_core`, part HandRead.Support.ARungs1)

For each row: the hand step whiskered into the word is the segment cell in the frame (`hsRAr<row>_hand`), the engine step whiskered into the
engine word is the crossing cell in the frame (`hsRAr<row>_eng`); both by `bicategory`. Rows L1, L2, L3. G4 worker, gen_right_coreA.py.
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

/-- The hand half of rung hsR_AL1: the hand step whiskered into the word is `hsRAcL1_eta` in the frame. -/
theorem hsRArL1_hand (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep6 d M N P).hom ≫ (hsRAGlueH6 d M N P).hom =
      (hsRAGlueH5 d M N P).hom ≫ hsRAHandPre d M N P ◁ (hsRAcL1_eta d ▷ hsRAHandSuf d M N P) := by
  simp only [hsRAHandStep6, hsRAGlueH6, hsRAGlueH5, hsRAcL1_eta, hsRAcL1_r1_eq, hsRAcL1_r2_eq, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- The engine half of rung hsR_AL1: the engine step whiskered into the word is `hsRAcL1_kappa` in the frame. -/
theorem hsRArL1_eng (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAGlueE5 d M N P).hom ≫ (hsRAStep6 d M N P).hom =
      hsRAPreE d M N P ◁ (hsRAcL1_kappa d M N P ▷ hsRASufE d M N P) ≫ (hsRAGlueE6 d M N P).hom := by
  simp only [hsRAStep6, hsRAcL1_kappa, hsRAcL1_k2_eq, hsRAGlueE5, hsRAGlueE6, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- The hand half of rung hsR_AL2: the hand step whiskered into the word is `hsRAcL2_eta` in the frame. -/
theorem hsRArL2_hand (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep7 d M N P).hom ≫ (hsRAGlueH7 d M N P).hom =
      (hsRAGlueH6 d M N P).hom ≫ hsRAHandPre d M N P ◁ (hsRAcL2_eta d ▷ hsRAHandSuf d M N P) := by
  simp only [hsRAHandStep7, hsRAGlueH7, hsRAGlueH6, hsRAcL2_eta, hsRAcL2_r1_eq, hsRAcL2_r2_eq, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- The engine half of rung hsR_AL2: the engine step whiskered into the word is `hsRAcL2_kappa` in the frame. -/
theorem hsRArL2_eng (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAGlueE6 d M N P).hom ≫ (hsRAStep7 d M N P).hom =
      hsRAPreE d M N P ◁ (hsRAcL2_kappa d M N P ▷ hsRASufE d M N P) ≫ (hsRAGlueE7 d M N P).hom := by
  simp only [hsRAStep7, hsRAcL2_kappa, hsRAGlueE6, hsRAGlueE7, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- The hand half of rung hsR_AL3: the hand step whiskered into the word is `hsRAcL3_eta` in the frame. -/
theorem hsRArL3_hand (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep8 d M N P).hom ≫ (hsRAGlueH8 d M N P).hom =
      (hsRAGlueH7 d M N P).hom ≫ hsRAHandPre d M N P ◁ (hsRAcL3_eta d ▷ hsRAHandSuf d M N P) := by
  simp only [hsRAHandStep8, hsRAGlueH8, hsRAGlueH7, hsRAcL3_eta, hsRAcL3_r1_eq, hsRAcL3_r2_eq, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- The engine half of rung hsR_AL3: the engine step whiskered into the word is `hsRAcL3_kappa` in the frame. -/
theorem hsRArL3_eng (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAGlueE7 d M N P).hom ≫ (hsRAStep8 d M N P).hom =
      hsRAPreE d M N P ◁ (hsRAcL3_kappa d M N P ▷ hsRASufE d M N P) ≫ (hsRAGlueE8 d M N P).hom := by
  simp only [hsRAStep8, hsRAcL3_kappa, hsRAcL3_k1_eq, hsRAGlueE7, hsRAGlueE8, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

end

end TwoDualizableData

end Cattrace
