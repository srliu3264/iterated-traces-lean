import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.B2.Dict31

/-!
# Row B2: `hsBDict3` in the frame (piece 2)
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
/-- `hsBDict3_homB2`, piece 2 of its calc. -/
theorem hsBDict3_homB2_r1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    𝟙 (hsBHand3 d M N P) ⊗≫ hsB2HandPre d M N P ◁ ((assocUnit A d.dual (A ⊗ d.dual)).hom ▷ (hsB2bl d M N ≫ hsB2br d ≫ hsB2T d ≫ hsBHandSuf d)) ⊗≫ (hsB2HandPre d M N P ≫ hsBaX d) ◁ (hsB2Zeta d M N ▷ (hsB2br d ≫ hsB2T d ≫ hsBHandSuf d)) ⊗≫
          (hsB2HandPre d M N P ≫ hsBaX d ≫ hsB2W2h d M N ≫ hsBaIX d ≫ hsB2br d) ◁ ((assocUnit A d.dual (A ⊗ d.dual)).hom ▷ (hsB2T d ≫ hsBHandSuf d) ≫ (hsBaX d ≫ hsBaIX d) ◁ (hsB2T d ◁ (hsBSufIso d).hom)) ⊗≫
          (hsB2HandPre d M N P ≫ hsBaX d ≫ hsB2W2h d M N ≫ hsBaIX d ≫ hsB2br d ≫ hsBaX d) ◁ ((hsBRebr2b d M N P).hom ▷ hsBSufE d) ⊗≫ 𝟙 (hsBWord5 d M N P) =
      𝟙 (hsBHand3 d M N P) ⊗≫ (hsB2Frame d M N P (hsB2bl d M N ≫ hsB2br d)).hom ⊗≫ hsB2PreE d M N P ◁ ((hsGenBoxesDict1 A d.dual A d.dual M N).hom ▷ hsB2SufE d) ⊗≫ 𝟙 (hsBWord5 d M N P) := by
  rw [hsGenBoxesDict1_hom]
  calc _ = 𝟙 _ ⊗≫ hsB2HandPre d M N P ◁ ((assocUnit A d.dual (A ⊗ d.dual)).hom ▷ (hsB2bl d M N ≫ hsB2br d ≫ hsB2T d ≫ hsBHandSuf d)) ⊗≫
          (hsB2HandPre d M N P ≫ hsBaX d) ◁ (hsB2Zeta d M N ▷ (hsB2br d ≫ hsB2HandSuf d) ≫ (hsB2W2h d M N ≫ hsBaIX d) ◁ (hsB2br d ◁ (hsB2SufIso d M N P).hom)) ⊗≫ 𝟙 _ := by
        simp only [bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight, hsB2SufIso]
        bicategory
    _ = 𝟙 _ ⊗≫ hsB2HandPre d M N P ◁ ((assocUnit A d.dual (A ⊗ d.dual)).hom ▷ (hsB2bl d M N ≫ hsB2br d ≫ hsB2T d ≫ hsBHandSuf d)) ⊗≫
          (hsB2HandPre d M N P ≫ hsBaX d) ◁ ((hsBaIX d ≫ hsB2bl d M N) ◁ (hsB2br d ◁ (hsB2SufIso d M N P).hom) ≫ hsB2Zeta d M N ▷ (hsB2br d ≫ (hsBaX d ≫ hsB2SufE d))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (hsB2Zeta d M N) (hsB2br d ◁ (hsB2SufIso d M N P).hom)]
    _ = _ := by
        simp only [bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight, hsB2Frame_hom, hsB2PreIso]
        bicategory

end

end TwoDualizableData

end Cattrace
