import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.AGlue
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.ASteps

/-!
# The two halves of the rungs of the right block A', part 2 (`lem_right_composite_closed_core`, part HandRead.Support.ARungs2)

For each row: the hand step whiskered into the word is the segment cell in the frame (`hsRAr<row>_hand`), the engine step whiskered into the
engine word is the crossing cell in the frame (`hsRAr<row>_eng`); both by `bicategory`. Rows L3a, L3b, L4. G4 worker, gen_right_coreA.py.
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

/-- The hand half of rung hsR_AL3a: the hand step whiskered into the word is `hsRAcL3a_eta` in the frame. -/
theorem hsRArL3a_hand (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep9 d M N P).hom ≫ (hsRAGlueH9 d M N P).hom =
      (hsRAGlueH8 d M N P).hom ≫ hsRAHandPre d M N P ◁ (hsRAcL3a_eta d ▷ hsRAHandSuf d M N P) := by
  simp only [hsRAHandStep9, hsRAGlueH9, hsRAGlueH8, hsRAcL3a_eta, hsRAcL3a_r1_eq, hsRAcL3a_r2_eq, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- The hand half of rung hsR_AL3b: the hand step whiskered into the word is `hsRAcL3b_eta` in the frame. -/
theorem hsRArL3b_hand (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep10 d M N P).hom ≫ (hsRAGlueH10 d M N P).hom =
      (hsRAGlueH9 d M N P).hom ≫ hsRAHandPre d M N P ◁ (hsRAcL3b_eta d ▷ hsRAHandSuf d M N P) := by
  simp only [hsRAHandStep10, hsRAGlueH10, hsRAGlueH9, hsRAcL3b_eta, hsRAcL3b_r1_eq, hsRAcL3b_r2_eq, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- The hand half of rung hsR_AL4: the hand step whiskered into the word is `hsRAcL4_eta` in the frame. -/
theorem hsRArL4_hand (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep11 d M N P).hom ≫ (hsRAGlueH11 d M N P).hom =
      (hsRAGlueH10 d M N P).hom ≫ hsRAHandPre d M N P ◁ (hsRAcL4_eta d ▷ hsRAHandSuf d M N P) := by
  simp only [hsRAHandStep11, hsRAGlueH11, hsRAGlueH10, hsRAcL4_eta, hsRAcL4_r1_eq, hsRAcL4_r2_eq, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- The engine half of rung hsR_AL4: the engine step whiskered into the word is `hsRAcL4_kappa` in the frame. -/
theorem hsRArL4_eng (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAGlueE8 d M N P).hom ≫ (hsRAStep9 d M N P).hom =
      hsRAPreE d M N P ◁ (hsRAcL4_kappa d M N P ▷ hsRASufE d M N P) ≫ (hsRAGlueE9 d M N P).hom := by
  simp only [hsRAStep9, hsRAcL4_kappa, hsRAGlueE8, hsRAGlueE9, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

end

end TwoDualizableData

end Cattrace
