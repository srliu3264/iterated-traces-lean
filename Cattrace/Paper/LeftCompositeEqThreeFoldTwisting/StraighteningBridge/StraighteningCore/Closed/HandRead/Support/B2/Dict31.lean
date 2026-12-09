import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.B2.Dict30

/-!
# Row B2: `hsBDict3` in the frame (piece 1)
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

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 10000 in
/-- `hsBDict3_homB2`, piece 1 of its calc. -/
theorem hsBDict3_homB2_p1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsBDict3 d M N P).hom =
      𝟙 (hsBHand3 d M N P) ⊗≫ hsB2HandPre d M N P ◁ ((assocUnit A d.dual (A ⊗ d.dual)).hom ▷ (hsB2bl d M N ≫ hsB2br d ≫ hsB2T d ≫ hsBHandSuf d)) ⊗≫ (hsB2HandPre d M N P ≫ hsBaX d) ◁ (hsB2Zeta d M N ▷ (hsB2br d ≫ hsB2T d ≫ hsBHandSuf d)) ⊗≫
          (hsB2HandPre d M N P ≫ hsBaX d ≫ hsB2W2h d M N ≫ hsBaIX d ≫ hsB2br d) ◁ ((assocUnit A d.dual (A ⊗ d.dual)).hom ▷ (hsB2T d ≫ hsBHandSuf d) ≫ (hsBaX d ≫ hsBaIX d) ◁ (hsB2T d ◁ (hsBSufIso d).hom)) ⊗≫
          (hsB2HandPre d M N P ≫ hsBaX d ≫ hsB2W2h d M N ≫ hsBaIX d ≫ hsB2br d ≫ hsBaX d) ◁ ((hsBRebr2b d M N P).hom ▷ hsBSufE d) ⊗≫ 𝟙 (hsBWord5 d M N P) := by
  rw [hsBDict3_eqM, hsB2Mate, hsBRebr3_eq]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, hsB2MateR_hom, hsB2Ins, Iso.symm_hom]
  calc _ = 𝟙 _ ⊗≫ hsB2HandPre d M N P ◁ ((assocUnit A d.dual (A ⊗ d.dual)).hom ▷ (hsB2bl d M N ≫ hsB2br d ≫ hsB2T d ≫ hsBHandSuf d)) ⊗≫ (hsB2HandPre d M N P ≫ hsBaX d) ◁ (hsB2Zeta d M N ▷ (hsB2br d ≫ hsB2T d ≫ hsBHandSuf d)) ⊗≫
          (hsB2HandPre d M N P ≫ hsBaX d ≫ hsB2W2h d M N ≫ hsBaIX d ≫ hsB2br d) ◁ ((𝟙 _ ◁ (hsB2T d ◁ (hsBSufIso d).hom)) ≫ (assocUnit A d.dual (A ⊗ d.dual)).hom ▷ (hsB2T d ≫ hsBaW d ≫ hsBSufE d)) ⊗≫
          (hsB2HandPre d M N P ≫ hsBaX d ≫ hsB2W2h d M N ≫ hsBaIX d ≫ hsB2br d ≫ hsBaX d) ◁ ((hsBRebr2b d M N P).hom ▷ hsBSufE d) ⊗≫ 𝟙 _ := by
        simp only [bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = 𝟙 _ ⊗≫ hsB2HandPre d M N P ◁ ((assocUnit A d.dual (A ⊗ d.dual)).hom ▷ (hsB2bl d M N ≫ hsB2br d ≫ hsB2T d ≫ hsBHandSuf d)) ⊗≫ (hsB2HandPre d M N P ≫ hsBaX d) ◁ (hsB2Zeta d M N ▷ (hsB2br d ≫ hsB2T d ≫ hsBHandSuf d)) ⊗≫
          (hsB2HandPre d M N P ≫ hsBaX d ≫ hsB2W2h d M N ≫ hsBaIX d ≫ hsB2br d) ◁ ((assocUnit A d.dual (A ⊗ d.dual)).hom ▷ (hsB2T d ≫ hsBHandSuf d) ≫ (hsBaX d ≫ hsBaIX d) ◁ (hsB2T d ◁ (hsBSufIso d).hom)) ⊗≫
          (hsB2HandPre d M N P ≫ hsBaX d ≫ hsB2W2h d M N ≫ hsBaIX d ≫ hsB2br d ≫ hsBaX d) ◁ ((hsBRebr2b d M N P).hom ▷ hsBSufE d) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (assocUnit A d.dual (A ⊗ d.dual)).hom (hsB2T d ◁ (hsBSufIso d).hom)]

end

end TwoDualizableData

end Cattrace
