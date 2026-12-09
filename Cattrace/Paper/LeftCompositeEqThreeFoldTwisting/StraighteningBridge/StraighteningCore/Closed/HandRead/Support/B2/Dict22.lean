import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.B2.Dict21

/-!
# Row B2: `hsBDict2` in the frame (piece 2)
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
/-- `hsBDict2_homB2`, piece 2 of its calc. -/
theorem hsBDict2_homB2_p2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    𝟙 (hsBHand2 d M N P) ⊗≫ (hsB2HandPre d M N P ≫ hsB2br d) ◁ ((unitBlockMerge (N ⊗ₘ 𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).inv ▷ hsB2HandSuf d ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ ((N ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ◁ ((λ_ (hsB2HandSuf d)).inv ≫ (assocUnit A d.dual (A ⊗ d.dual)).hom ▷ hsB2HandSuf d)) ⊗≫
          (hsB2HandPre d M N P ≫ hsB2br d ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ (((assocNat N (𝟙 d.dual) (𝟙 (A ⊗ d.dual))).hom ≫ hsBaX d ◁ (tensorIdRight N d.dual (A ⊗ d.dual)).hom) ▷ (hsBaIX d ≫ hsB2HandSuf d)) ⊗≫
          (hsB2HandPre d M N P ≫ hsB2br d) ◁ (((tensorIdLeft A d.dual (M ⊗ₘ 𝟙 d.dual)).inv ▷ hsBaX d ≫ (assocNat (𝟙 A) (𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).hom) ▷ ((N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ hsBaIX d ≫ hsB2HandSuf d)) ⊗≫
          hsB2HandPre d M N P ◁ ((assocUnit A d.dual (A ⊗ d.dual)).hom ▷ (hsB2br d ≫ hsBaX d ≫ hsB2W0t d M N ≫ hsBaIX d ≫ hsB2HandSuf d)) ⊗≫ (hsB2HandPre d M N P ≫ hsBaX d ≫ hsBaIX d ≫ hsB2br d ≫ hsBaX d ≫ hsB2W0t d M N ≫ hsBaIX d ≫ hsB2T d) ◁ (hsBSufIso d).hom ⊗≫ (hsB2HandPre d M N P ≫ hsBaX d ≫ hsBaIX d ≫ hsB2br d ≫ hsBaX d ≫ hsB2W0t d M N) ◁ ((hsBRebr2b d M N P).hom ▷ hsBSufE d) ⊗≫ 𝟙 (hsBWord3 d M N P) =
      𝟙 (hsBHand2 d M N P) ⊗≫ (hsB2HandPre d M N P ≫ hsB2br d) ◁ (hsB2bl' d M N ◁ ((assocUnit A d.dual (A ⊗ d.dual)).hom ▷ hsB2HandSuf d)) ⊗≫ (hsB2HandPre d M N P ≫ hsB2br d) ◁ (hsB2SplitL d M N ▷ (hsBaIX d ≫ hsB2HandSuf d)) ⊗≫
          hsB2HandPre d M N P ◁ ((assocUnit A d.dual (A ⊗ d.dual)).hom ▷ (hsB2br d ≫ hsBaX d ≫ hsB2W0t d M N ≫ hsBaIX d ≫ hsB2HandSuf d)) ⊗≫ (hsB2HandPre d M N P ≫ hsBaX d ≫ hsBaIX d ≫ hsB2br d ≫ hsBaX d ≫ hsB2W0t d M N ≫ hsBaIX d ≫ hsB2T d) ◁ (hsBSufIso d).hom ⊗≫ (hsB2HandPre d M N P ≫ hsBaX d ≫ hsBaIX d ≫ hsB2br d ≫ hsBaX d ≫ hsB2W0t d M N) ◁ ((hsBRebr2b d M N P).hom ▷ hsBSufE d) ⊗≫ 𝟙 (hsBWord3 d M N P) := by
  calc _ = 𝟙 _ ⊗≫ (hsB2HandPre d M N P ≫ hsB2br d) ◁ (hsB2bl' d M N ◁ ((λ_ (hsB2HandSuf d)).inv ≫ (assocUnit A d.dual (A ⊗ d.dual)).hom ▷ hsB2HandSuf d) ≫ (unitBlockMerge (N ⊗ₘ 𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).inv ▷ ((hsBaX d ≫ hsBaIX d) ≫ hsB2HandSuf d)) ⊗≫
          (hsB2HandPre d M N P ≫ hsB2br d ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ (((assocNat N (𝟙 d.dual) (𝟙 (A ⊗ d.dual))).hom ≫ hsBaX d ◁ (tensorIdRight N d.dual (A ⊗ d.dual)).hom) ▷ (hsBaIX d ≫ hsB2HandSuf d)) ⊗≫
          (hsB2HandPre d M N P ≫ hsB2br d) ◁ (((tensorIdLeft A d.dual (M ⊗ₘ 𝟙 d.dual)).inv ▷ hsBaX d ≫ (assocNat (𝟙 A) (𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).hom) ▷ ((N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ hsBaIX d ≫ hsB2HandSuf d)) ⊗≫
          hsB2HandPre d M N P ◁ ((assocUnit A d.dual (A ⊗ d.dual)).hom ▷ (hsB2br d ≫ hsBaX d ≫ hsB2W0t d M N ≫ hsBaIX d ≫ hsB2HandSuf d)) ⊗≫ (hsB2HandPre d M N P ≫ hsBaX d ≫ hsBaIX d ≫ hsB2br d ≫ hsBaX d ≫ hsB2W0t d M N ≫ hsBaIX d ≫ hsB2T d) ◁ (hsBSufIso d).hom ⊗≫ (hsB2HandPre d M N P ≫ hsBaX d ≫ hsBaIX d ≫ hsB2br d ≫ hsBaX d ≫ hsB2W0t d M N) ◁ ((hsBRebr2b d M N P).hom ▷ hsBSufE d) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (unitBlockMerge (N ⊗ₘ 𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).inv ((λ_ (hsB2HandSuf d)).inv ≫ (assocUnit A d.dual (A ⊗ d.dual)).hom ▷ hsB2HandSuf d)]
    _ = 𝟙 _ ⊗≫ (hsB2HandPre d M N P ≫ hsB2br d) ◁ (hsB2bl' d M N ◁ ((assocUnit A d.dual (A ⊗ d.dual)).hom ▷ hsB2HandSuf d)) ⊗≫ (hsB2HandPre d M N P ≫ hsB2br d) ◁ (hsB2SplitL d M N ▷ (hsBaIX d ≫ hsB2HandSuf d)) ⊗≫
          hsB2HandPre d M N P ◁ ((assocUnit A d.dual (A ⊗ d.dual)).hom ▷ (hsB2br d ≫ hsBaX d ≫ hsB2W0t d M N ≫ hsBaIX d ≫ hsB2HandSuf d)) ⊗≫ (hsB2HandPre d M N P ≫ hsBaX d ≫ hsBaIX d ≫ hsB2br d ≫ hsBaX d ≫ hsB2W0t d M N ≫ hsBaIX d ≫ hsB2T d) ◁ (hsBSufIso d).hom ⊗≫ (hsB2HandPre d M N P ≫ hsBaX d ≫ hsBaIX d ≫ hsB2br d ≫ hsBaX d ≫ hsB2W0t d M N) ◁ ((hsBRebr2b d M N P).hom ▷ hsBSufE d) ⊗≫ 𝟙 _ := by
        simp only [bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight, hsBSufIso, hsB2SplitL]
        bicategory

end

end TwoDualizableData

end Cattrace
