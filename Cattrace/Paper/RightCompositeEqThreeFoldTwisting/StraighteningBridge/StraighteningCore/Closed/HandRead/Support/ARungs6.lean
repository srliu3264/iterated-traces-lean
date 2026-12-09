import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.AGlue
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.ASteps

/-!
# The two halves of the rungs of the right block A', part 6 (`lem_right_composite_closed_core`, part HandRead.Support.ARungs6)

For each row: the hand step whiskered into the word is the segment cell in the frame (`hsRAr<row>_hand`), the engine step whiskered into the
engine word is the crossing cell in the frame (`hsRAr<row>_eng`); both by `bicategory`. Rows R2i, R1i, R0i. G4 worker, gen_right_coreA.py.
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

/-- The hand half of rung hsR_AR2: the hand step whiskered into the word is `hsRAcR2i_eta` in the frame. -/
theorem hsRArR2i_hand (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep21 d M N P).hom ≫ (hsRAGlueH21 d M N P).hom =
      (hsRAGlueH20 d M N P).hom ≫ hsRAHandPre d M N P ◁ (hsRAcR2i_eta d ▷ hsRAHandSuf d M N P) := by
  simp only [hsRAHandStep21, hsRAGlueH21, hsRAGlueH20, hsRAcR2i_eta, hsRAcR2i_r1_eq, hsRAcR2i_r2_eq, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- The engine half of rung hsR_AR2: the engine step whiskered into the word is `hsRAcR2i_kappa` in the frame. -/
theorem hsRArR2i_eng (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAGlueE14 d M N P).hom ≫ (hsRAStep15 d M N P).hom =
      hsRAPreE d M N P ◁ (hsRAcR2i_kappa d M N P ▷ hsRASufE d M N P) ≫ (hsRAGlueE15 d M N P).hom := by
  simp only [hsRAStep15, hsRAcR2i_kappa, hsRAcR2i_k1_eq, hsRAGlueE14, hsRAGlueE15, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- The hand half of rung hsR_AR1: the hand step whiskered into the word is `hsRAcR1i_eta` in the frame. -/
theorem hsRArR1i_hand (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep22 d M N P).hom ≫ (hsRAGlueH22 d M N P).hom =
      (hsRAGlueH21 d M N P).hom ≫ hsRAHandPre d M N P ◁ (hsRAcR1i_eta d ▷ hsRAHandSuf d M N P) := by
  simp only [hsRAHandStep22, hsRAGlueH22, hsRAGlueH21, hsRAcR1i_eta, hsRAcR1i_r1_eq, hsRAcR1i_r2_eq, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- The hand half of rung hsR_AR0: the hand step whiskered into the word is `hsRAcR0i_eta` in the frame. -/
theorem hsRArR0i_hand (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep23 d M N P).hom ≫ (hsRAGlueH23 d M N P).hom =
      (hsRAGlueH22 d M N P).hom ≫ hsRAHandPre d M N P ◁ (hsRAcR0i_eta d ▷ hsRAHandSuf d M N P) := by
  simp only [hsRAHandStep23, hsRAGlueH23, hsRAGlueH22, hsRAcR0i_eta, hsRAcR0i_r1_eq, hsRAcR0i_r2_eq, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

end

end TwoDualizableData

end Cattrace
