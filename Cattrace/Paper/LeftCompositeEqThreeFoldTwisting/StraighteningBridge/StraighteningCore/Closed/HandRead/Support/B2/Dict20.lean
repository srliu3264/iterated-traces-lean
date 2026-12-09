import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.B2.Frame

/-!
# Row B2: `hsBDict2` in the frame (preliminaries)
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

/-- `hsBDict2`'s split-then-move of the braided block (the LHS of `b2_split`). -/
abbrev hsB2SplitL (d : TwoDualizableData A) (M N : A ⟶ A) : hsB2bl' d M N ≫ hsBaX d ⟶ hsBaX d ≫ hsB2W0t d M N :=
  (unitBlockMerge (N ⊗ₘ 𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).inv ▷ hsBaX d ≫ (α_ _ _ _).hom ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ◁ ((assocNat N (𝟙 d.dual) (𝟙 (A ⊗ d.dual))).hom ≫ hsBaX d ◁ (tensorIdRight N d.dual (A ⊗ d.dual)).hom) ≫ (α_ _ _ _).inv ≫ ((tensorIdLeft A d.dual (M ⊗ₘ 𝟙 d.dual)).inv ▷ hsBaX d ≫ (assocNat (𝟙 A) (𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).hom) ▷ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (α_ _ _ _).hom

theorem hsB2Split (d : TwoDualizableData A) (M N : A ⟶ A) : hsB2SplitL d M N = hsB2Zeta0 d M N := b2_split d M N

theorem hsBRebr2a_hom (d : TwoDualizableData A) (M N P : A ⟶ A) : (hsBRebr2a d M N P).hom = 𝟙 _ := by
  unfold hsBRebr2a; exact rebr_hom_self _ _

/-- The suffix pieces after `a•`: the sinks and `hsBRebr2b`, as one cell on `a• ⊙ T ⊙ sinks`. -/
noncomputable def hsB2SigSuf (d : TwoDualizableData A) (M N P : A ⟶ A) : hsBaIX d ≫ hsB2HandSuf d ≅ hsB2SufE d :=
  whiskerLeftIso (hsBaIX d) (whiskerLeftIso (hsB2T d) (hsBSufIso d)) ≪⊗≫ whiskerRightIso (hsBRebr2b d M N P) (hsBSufE d) ≪⊗≫ Iso.refl _

end

end TwoDualizableData

end Cattrace
