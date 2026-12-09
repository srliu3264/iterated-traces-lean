import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.B2.Dict32

/-!
# Row B2: `hsBDict3` in the frame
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

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 10000 in
/-- **`hsBDict3` in the frame of row B2**: the frame at the segment `bl ⊙ b` followed by the generic (4)'s `hsGenBoxesDict1`. -/
theorem hsBDict3_homB2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsBDict3 d M N P).hom =
      𝟙 _ ⊗≫ (hsB2Frame d M N P (hsB2bl d M N ≫ hsB2br d)).hom ⊗≫ hsB2PreE d M N P ◁ ((hsGenBoxesDict1 A d.dual A d.dual M N).hom ▷ hsB2SufE d) ⊗≫ 𝟙 _ :=
  ((hsBDict3_homB2_p1 d M N P).trans (hsBDict3_homB2_r1 d M N P))

end

end TwoDualizableData

end Cattrace
