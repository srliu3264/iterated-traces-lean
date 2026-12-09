import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.B2.Frame

/-!
# Row B2: `hsBDict3` in the frame (preliminaries)
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false

noncomputable section

set_option linter.unusedSimpArgs false

/-- `hsBDict3` through the pieces of row B2: the block's move (`hsB2MateL`), the sinks (`hsBSufIso`), `hsBRebr3`. -/
theorem hsBDict3_eqM (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsBDict3 d M N P =
      (⊗𝟙 : hsBHand3 d M N P ≅ hsB2HandPre d M N P ≫ (hsB2bl d M N ≫ (hsB2br d ≫ hsB2HandSuf d))) ≪≫
        whiskerLeftIso (hsB2HandPre d M N P) (whiskerRightIso (hsB2MateL d M N) (hsB2br d ≫ hsB2HandSuf d)) ≪≫
        (⊗𝟙 : _ ≅ (hsB2HandPre d M N P ≫ hsBaX d ≫ hsB2W2h d M N ≫ hsBaIX d ≫ hsB2br d ≫ hsB2T d) ≫ hsBHandSuf d) ≪≫
        whiskerLeftIso (hsB2HandPre d M N P ≫ hsBaX d ≫ hsB2W2h d M N ≫ hsBaIX d ≫ hsB2br d ≫ hsB2T d) (hsBSufIso d) ≪≫
        (⊗𝟙 : _ ≅ _) ≪≫
        whiskerLeftIso (hsB2HandPre d M N P ≫ hsBaX d ≫ hsB2W2h d M N) (whiskerRightIso (hsBRebr3 d M N P) (hsBSufE d)) ≪≫
        (⊗𝟙 : _ ≅ hsBWord5 d M N P) := by
  ext
  simp only [hsBDict3, hsB2MateL, hsBSufIso, Iso.trans_hom, Iso.symm_hom, bicategoricalIsoComp, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

end

end TwoDualizableData

end Cattrace
