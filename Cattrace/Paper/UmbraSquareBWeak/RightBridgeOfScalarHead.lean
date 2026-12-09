import Cattrace.Paper.UmbraSquareBWeak.RightBridgeParts
import Cattrace.Paper.UmbraSquareBWeak.RightMergerSquare
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgree
import Cattrace.Paper.UmbraSquareBWeak.RightHalf
import Cattrace.Paper.UmbraSquareBWeak.RightHalfScalar

/-!
# The right bridge, given the scalar-head square alone

One theorem, proved, no `sorry` (proved by SHEAF G4 hand TR2, 2026-12-02).

`B` is a weak symmetric monoidal bicategory, `d : TwoDualizableData A` (`Cattrace.Bicategory.Monoidal.TwoDualizable`) and
`M N P : A ⟶ A`. `RightBridge d M N P` is the proposition of `Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgree`: the right column
`⟨⟨a⟩ ; κ_csh(M, N ⊙ P) ; (⟨M⟩ ◁ θ'_{N,P}) ; γ_T ; λ_esh(P ⊙ N, M) ; ⟨a⟩⟩` of `big_square_weak` (`Cattrace.Paper.UmbraSquareBWeak`) equals
`⟨⟨(bigSqIns d M N ▷ P) ; bigSqSrcCompare d M N P⟩ ; rightNormalForm d M N P ; ⟨a_{P,N,M}⟩⟩` — the insertion of the two triangles `△_A`,
`△*_A` around `N` (`bigSqIns`, `Cattrace.Paper.UmbraSquareBWeak.LeftNormalForm`), a re-bracketing (`bigSqSrcCompare`, the statement
module), and the right normal form (`Cattrace.Paper.UmbraSquareBWeak.RightNormalForm`). `ShadowEventsUpper.ScalarHeadSquare` is the
proposition of `Cattrace.Paper.UmbraSquareBWeak.RightHalfScalar` about the raw upper rotation `ShadowEventsUpper.gammaUpper`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.Upper`) at a source with a scalar head; `upperEvents d` (the raw upper events `(A*, E*, C*)` of
the datum) and `shWord d M` (the scalar `⟨M⟩` as a word) are of `Cattrace.Paper.UmbraSquareBWeak.RightHalf`.

* `TwoDualizableData.rightBridge_of_scalarHead` — if
  `hN3 : ShadowEventsUpper.ScalarHeadSquare (upperEvents d) (upperEvents d) (shWord d M) N P` holds, then `RightBridge d M N P` holds.

**Proof.** `rightBridge_of_squares` (`Cattrace.Paper.UmbraSquareBWeak.RightBridgeParts`) has two hypotheses, the scalar-head
square and the merger square `RightMergerSquare d M N P`; the second is the theorem `rightMergerSquare` of
`Cattrace.Paper.UmbraSquareBWeak.RightMergerSquare`.

**The class, the source, the consumer.** The theorem binds `SymmetricMonoidalBicategoryWeak`. No document states the bridge; it is
one of the three hypotheses of `bigSquare_of_bridges` (the statement module), which concludes the equation of `big_square_weak` at
the datum `d`. Consumer: `Cattrace.Paper.UmbraSquareBWeak.RightBridgeClosed`, where `rightBridge : RightBridge d M N P` has
no hypothesis: the scalar-head square is `ShadowEventsUpper.scalarHeadSquare` of
`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Upper.Main`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- **The right bridge, given the scalar-head square alone**: if the scalar-head square of the raw upper rearrangement holds at the genuine upper events and
the scalar `⟨M⟩`, the right column of `big_square_weak` is `⟨⟨(ins(△, △*) ▷ P) ; re-bracketing⟩ ; rightNormalForm ; ⟨a⟩⟩`
(the proposition `RightBridge`). `rightBridge_of_squares` with `rightMergerSquare`. -/
theorem rightBridge_of_scalarHead
    (hN3 : ShadowEventsUpper.ScalarHeadSquare (upperEvents d) (upperEvents d) (shWord d M) N P) :
    RightBridge d M N P :=
  d.rightBridge_of_squares M N P hN3 (d.rightMergerSquare M N P)

end TwoDualizableData

end Cattrace
