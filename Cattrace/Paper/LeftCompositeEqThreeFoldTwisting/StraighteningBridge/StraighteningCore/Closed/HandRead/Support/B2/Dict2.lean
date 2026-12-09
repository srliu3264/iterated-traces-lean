import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.B2.Dict25

/-!
# Row B2: `hsBDict2` in the frame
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

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 10000 in
/-- **`hsBDict2` in the frame of row B2**: the frame at the segment `b ⊙ bl'` followed by the generic (4)'s `hsGenBoxesDict0`. -/
theorem hsBDict2_homB2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsBDict2 d M N P).hom =
      𝟙 _ ⊗≫ (hsB2Frame d M N P (hsB2br d ≫ hsB2bl' d M N)).hom ⊗≫ hsB2PreE d M N P ◁ ((hsGenBoxesDict0 A d.dual A d.dual M N).hom ▷ hsB2SufE d) ⊗≫ 𝟙 _ :=
  (((((hsBDict2_homB2_p1 d M N P).trans (hsBDict2_homB2_p2 d M N P)).trans (hsBDict2_homB2_p3 d M N P)).trans (hsBDict2_homB2_p4 d M N P)).trans (hsBDict2_homB2_r4 d M N P))

end

end TwoDualizableData

end Cattrace
