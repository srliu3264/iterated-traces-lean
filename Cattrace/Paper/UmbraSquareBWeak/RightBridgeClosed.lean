import Cattrace.Paper.UmbraSquareBWeak.LeftBridgeClosed
import Cattrace.Paper.UmbraSquareBWeak.RightBridgeOfScalarHead
import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Upper.Main
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.TwoDualizableWeak
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.PenumbraFunctorsB
import Cattrace.Paper.PenumbraMapsB
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgree
import Cattrace.Paper.UmbraSquareBWeak.RightHalf
import Cattrace.Paper.UmbraSquareBWeak.Theta

/-!
# The right bridge without hypothesis, and the square of `big_square_weak` from the agreement of the two normal forms

Two theorems (proved by SHEAF G4 hand N3D, 2026-12-02), binding `SymmetricMonoidalBicategoryWeak`.

* `TwoDualizableData.rightBridge d M N P : RightBridge d M N P` — for `d : TwoDualizableData A`
  (`Cattrace.Bicategory.Monoidal.TwoDualizable`) and `M N P : A ⟶ A`, with NO hypothesis. `RightBridge` is the proposition of `Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgree` that writes the right column
  of the square of `big_square_weak` through the right normal form. Proof: `rightBridge_of_scalarHead`
  (`Cattrace.Paper.UmbraSquareBWeak.RightBridgeOfScalarHead`), whose one hypothesis is the scalar-head square of the upper rotation
  at the events `upperEvents d`, `upperEvents d` and the scalar `shWord d M` (`Cattrace.Paper.UmbraSquareBWeak.RightHalf`); that
  square is `ShadowEventsUpper.scalarHeadSquare` (`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Upper.Main`), which holds for arbitrary
  raw upper events.
* `UmbraOfSymmetricMonoidal.bigSquare_weak_of_normalFormsAgree data M N P hRR` — for `data : ∀ A, TwoDualizableDataWeak A`
  (`Cattrace.Bicategory.Monoidal.TwoDualizableWeak`): the equation of
  `UmbraOfSymmetricMonoidal.big_square_weak` (`Cattrace.Paper.UmbraSquareBWeak`), with the same text, from ONE hypothesis
  `hRR : NormalFormsAgree (data A) M N P`. `NormalFormsAgree` (`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgree`; (R) in the declaration docstrings) is the
  proposition that the right normal form, between its re-bracketings, equals the left normal form. Proof:
  `bigSquare_weak_of_rightBridge_normalFormsAgree` (`Cattrace.Paper.UmbraSquareBWeak.LeftBridgeClosed`) with `rightBridge`; the left bridge
  `TwoDualizableData.leftBridge` is a theorem of that module.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- **THE RIGHT BRIDGE, closed**: no hypothesis (`rightBridge_of_scalarHead` and the mirror ladder
`ShadowEventsUpper.scalarHeadSquare`). -/
theorem rightBridge : RightBridge d M N P :=
  d.rightBridge_of_scalarHead M N P
    (ShadowEventsUpper.scalarHeadSquare (upperEvents d) (upperEvents d) (shWord d M) N P)

end TwoDualizableData

namespace UmbraOfSymmetricMonoidal

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]
  (data : ∀ A : B, TwoDualizableDataWeak A)

/-- **`big_square_weak`, word for word, from (R) alone** at `d = data A`: the left bridge and the right bridge are theorems
(`TwoDualizableData.leftBridge`, `TwoDualizableData.rightBridge`). The statement is the text of
`UmbraOfSymmetricMonoidal.big_square_weak`. -/
theorem bigSquare_weak_of_normalFormsAgree {A : B} (M N P : A ⟶ A) (hRR : NormalFormsAgree (data A) M N P) :
    PenumbraMapsB.kappa_csh data (M ≫ N) P ≫
        MonoidalCategoryStruct.whiskerRight (theta_weak data M N).hom ((PenumbraFunctorsB.dsh data A).obj P) ≫
        (β_ ((PenumbraFunctorsB.sh data A).obj (N ≫ M)) ((PenumbraFunctorsB.dsh data A).obj P)).hom ≫
        PenumbraMapsB.lambda_esh data P (N ≫ M) =
      (PenumbraFunctorsB.csh data A).map (Bicategory.associator M N P).hom ≫
        PenumbraMapsB.kappa_csh data M (N ≫ P) ≫
        MonoidalCategoryStruct.whiskerLeft ((PenumbraFunctorsB.sh data A).obj M) (thetaDsh_weak data N P).hom ≫
        (β_ ((PenumbraFunctorsB.sh data A).obj M) ((PenumbraFunctorsB.dsh data A).obj (P ≫ N))).hom ≫
        PenumbraMapsB.lambda_esh data (P ≫ N) M ≫
        (PenumbraFunctorsB.esh data A).map (Bicategory.associator P N M).hom :=
  bigSquare_weak_of_rightBridge_normalFormsAgree data M N P (TwoDualizableData.rightBridge (data A) M N P) hRR

end UmbraOfSymmetricMonoidal

end Cattrace
