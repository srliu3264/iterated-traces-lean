import Cattrace.Paper.UmbraSquareBWeak.RightHalfScalar
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.ShadowEvents.UpperInnerSource
import Cattrace.Bicategory.Monoidal.ShadowEvents.UpperSource
import Cattrace.Bicategory.Monoidal.ShadowIsomorphismUpper
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.TwoDualizableWeak
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.PenumbraFunctorsB
import Cattrace.Paper.PenumbraMapsB
import Cattrace.Paper.ShadowEitherSide
import Cattrace.Paper.UmbraSquareBWeak.RightHalf
import Cattrace.Paper.UmbraSquareBWeak.Theta

/-!
# The right column of `big_square_weak` at the raw upper rotation, given the scalar-head square alone

Two theorems, proved, no `sorry` (proved by SHEAF G4 hand TR2, 2026-12-02). The module removes one of the two hypotheses of
`rightColumn_eq_rawRotation_sc` (`Cattrace.Paper.UmbraSquareBWeak.RightHalfScalar`): the naturality of the raw upper rotation in
the source of its first pair is the landed theorem `ShadowEventsUpper.gammaUpper_natural_source`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.UpperInnerSource`).

## Notation

`B` is a weak symmetric monoidal bicategory; `d : TwoDualizableData A` (`Cattrace.Bicategory.Monoidal.TwoDualizable`) with the events
`E* = d.evDual`, `C* = d.coevDual`, and `M N P : A ⟶ A`. `⟨−⟩`, `⟨⟨−⟩⟩`, `⟨⟨−⟩`, `⟨−⟩⟩` are `d.sh`, `d.dsh`, `d.csh`, `d.esh`
(`Cattrace.Paper.PenumbraFunctorsB`), `κ_csh = d.kappaCsh`, `λ_esh = d.lambdaEsh` (`Cattrace.Paper.PenumbraMapsB`), `θ'` the shadow
isomorphism `ShadowDatum.thetaUpper` (`Cattrace.Bicategory.Monoidal.ShadowIsomorphismUpper`) at the upper datum `d.upperShadowDatum`
(`Cattrace.Paper.ShadowEitherSide`), whose triangle is `△°`, and `γ_T` the symmetry `β_` of `B(I, I)`. From
`Cattrace.Paper.UmbraSquareBWeak.RightHalf`: the raw upper events `upperEvents d = (A*, E*, C*)`, the generalized
source `G = genSource d M`, the events `genSourceEvents d M = (A*, G, C*)`, the scalar `⟨M⟩ = shWord d M`, the 2-cell
`C_E = genSourceUnit d M : G ⟹ ⟨M⟩ ⊙ E*` and the cell `pre° = kappaCshHeadUp`. `Γ° = ShadowEventsUpper.gammaUpper`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.Upper`) is the raw upper rotation, `Z°(c, e)` the upper zigzag of the events `(c, e)`, and
`scUp` (`Cattrace.Bicategory.Monoidal.ScalarBox`) the extraction of the scalar head of a source out of an upper zigzag to the left end
of the upper word.

## The theorems

* `TwoDualizableData.rightColumn_eq_rawRotation_of_scalarHead` — if
  `hN3 : ShadowEventsUpper.ScalarHeadSquare (upperEvents d) (upperEvents d) (shWord d M) N P` holds (the scalar-head square of `Γ°` at the upper
  events of the datum and the scalar `⟨M⟩`; the proposition is of `Cattrace.Paper.UmbraSquareBWeak.RightHalfScalar`), then the right
  column `⟨⟨a⟩ ; κ_csh(M, N ⊙ P) ; (⟨M⟩ ◁ θ'_{N,P}) ; γ_T ; λ_esh(P ⊙ N, M) ; ⟨a⟩⟩` of `big_square_weak` equals
  `⟨⟨a⟩ ; ⟨⟨M ◁ ins △°⟩ ; pre° ; Γ°(G, C*; E*, C*; N, P) ; ⟨⟨P ◁ Z°(C_E, C*) ▷ N⟩⟩ ; scUp ; (⟨M⟩ ◁ ⟨⟨rem △°⟩⟩) ; γ_T ; λ_esh(P ⊙ N, M) ; ⟨a⟩⟩`,
  where `ins △°` inserts the triangle of the upper datum in front of `P`, `rem △°` removes it in front of `N`, and `Z°(C_E, C*)` is
  `C_E` at the source inside the zigzag (`ShadowEventsUpper.shSourceMapTgt`, `Cattrace.Bicategory.Monoidal.ShadowEvents.UpperSource`).
  Proof: `rightColumn_eq_rawRotation_sc` with its hypothesis `hN2` filled by
  `ShadowEventsUpper.gammaUpper_natural_source (genSourceEvents d M) (upperEvents d) (genSourceUnit d M) N P`.
* `UmbraOfSymmetricMonoidal.bigSquare_right_eq_rawRotation_of_scalarHead` — the same at `d = data A` for
  `data : ∀ A, TwoDualizableDataWeak A` (`Cattrace.Bicategory.Monoidal.TwoDualizableWeak`), the left side written as the right side of
  `big_square_weak` (`Cattrace.Paper.UmbraSquareBWeak`) letter for letter.

## The class, the source, the consumers

Both theorems bind `SymmetricMonoidalBicategoryWeak`. No document states the form; it is a step of the proof of `big_square_weak` that
compares the two columns directly. The left column has the same step in
`Cattrace.Paper.UmbraSquareBWeak.LeftHalfOfScalarTail` (`leftColumn_eq_rawRotation_of_scalarTail`). Consumer:
`Cattrace.Paper.UmbraSquareBWeak.RightMergerFirst` (`rightColumn_eq_mergerFirst`). The scalar-head square itself is proved in
a later module of the scalar-tail ladders.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- **The right column of `big_square_weak` in the form of the right half, given the scalar-head square alone.** If the scalar-head square of the raw upper
rearrangement holds at the genuine upper events `(E*, C*)` and the scalar `⟨M⟩` (`hN3 : ShadowEventsUpper.ScalarHeadSquare`), then
`⟨⟨a⟩ ; κ_csh(M, N ⊙ P) ; (⟨M⟩ ◁ θ'_{N,P}) ; γ_T ; λ_esh(P ⊙ N, M) ; ⟨a⟩⟩ =
⟨⟨a⟩ ; ⟨⟨M ◁ ins △°⟩ ; pre° ; Γ°(G, C*; E*, C*; N, P) ; ⟨⟨P ◁ Z°(C_E, C*) ▷ N⟩⟩ ; sc° ; (⟨M⟩ ◁ ⟨⟨rem △°⟩⟩) ; γ_T ; λ_esh(P ⊙ N, M) ; ⟨a⟩⟩`
(`G = C₁ ⊙ X_M ⊙ b`, `C_E : G ⟹ ⟨M⟩ ⊙ E*`, `Γ° = ShadowEventsUpper.gammaUpper`, `sc° = Cattrace.ScalarBox.scUp`). The naturality of `Γ°` in the source of its first pair is the theorem
`ShadowEventsUpper.gammaUpper_natural_source`. -/
theorem rightColumn_eq_rawRotation_of_scalarHead
    (hN3 : ShadowEventsUpper.ScalarHeadSquare (upperEvents d) (upperEvents d) (shWord d M) N P) :
    d.csh.map (α_ M N P).hom ≫ d.kappaCsh M (N ≫ P) ≫
        d.sh.obj M ◁ (ShadowDatum.thetaUpper d.upperShadowDatum d.upperShadowDatum N P).hom ≫
        (β_ (d.sh.obj M) (d.dsh.obj (P ≫ N))).hom ≫ d.lambdaEsh (P ≫ N) M ≫ d.esh.map (α_ P N M).hom =
      d.csh.map (α_ M N P).hom ≫
        d.csh.map (M ◁ (N ◁ ((λ_ P).inv ≫ d.upperShadowDatum.triangle.hom ▷ P))) ≫
        kappaCshHeadUp d M (N ≫ ((upperEvents d).T ≫ P)) ≫
        (ShadowEventsUpper.gammaUpper (genSourceEvents d M) (upperEvents d) N P).hom ≫
        ShadowEventsUpper.shSourceMapTgt (genSourceEvents d M) (upperEvents d) (genSourceUnit d M) N P ≫
        (Cattrace.ScalarBox.scUp d.evDual d.coevDual d.evDual d.coevDual (shWord d M) P N).hom ≫
        d.sh.obj M ◁ d.dsh.map (P ◁ (d.upperShadowDatum.triangle.inv ▷ N ≫ (λ_ N).hom)) ≫
        (β_ (d.sh.obj M) (d.dsh.obj (P ≫ N))).hom ≫ d.lambdaEsh (P ≫ N) M ≫ d.esh.map (α_ P N M).hom :=
  d.rightColumn_eq_rawRotation_sc M N P
    (ShadowEventsUpper.gammaUpper_natural_source (genSourceEvents d M) (upperEvents d) (genSourceUnit d M) N P) hN3

end TwoDualizableData

namespace UmbraOfSymmetricMonoidal

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]
  (data : ∀ A : B, TwoDualizableDataWeak A)

/-- The same in the text of `big_square_weak`: its right column in the form of the right half, given the scalar-head square alone. -/
theorem bigSquare_right_eq_rawRotation_of_scalarHead {A : B} (M N P : A ⟶ A)
    (hN3 : ShadowEventsUpper.ScalarHeadSquare (upperEvents (data A)) (upperEvents (data A)) (shWord (data A) M) N P) :
    (PenumbraFunctorsB.csh data A).map (Bicategory.associator M N P).hom ≫
        PenumbraMapsB.kappa_csh data M (N ≫ P) ≫
        MonoidalCategoryStruct.whiskerLeft ((PenumbraFunctorsB.sh data A).obj M) (thetaDsh_weak data N P).hom ≫
        (β_ ((PenumbraFunctorsB.sh data A).obj M) ((PenumbraFunctorsB.dsh data A).obj (P ≫ N))).hom ≫
        PenumbraMapsB.lambda_esh data (P ≫ N) M ≫
        (PenumbraFunctorsB.esh data A).map (Bicategory.associator P N M).hom =
      (PenumbraFunctorsB.csh data A).map (Bicategory.associator M N P).hom ≫
        (PenumbraFunctorsB.csh data A).map (M ◁ (N ◁ ((λ_ P).inv ≫ (data A).upperShadowDatum.triangle.hom ▷ P))) ≫
        kappaCshHeadUp (data A) M (N ≫ ((upperEvents (data A)).T ≫ P)) ≫
        (ShadowEventsUpper.gammaUpper (genSourceEvents (data A) M) (upperEvents (data A)) N P).hom ≫
        ShadowEventsUpper.shSourceMapTgt (genSourceEvents (data A) M) (upperEvents (data A)) (genSourceUnit (data A) M) N P ≫
        (Cattrace.ScalarBox.scUp (data A).evDual (data A).coevDual (data A).evDual (data A).coevDual (shWord (data A) M) P N).hom ≫
        MonoidalCategoryStruct.whiskerLeft ((PenumbraFunctorsB.sh data A).obj M)
          ((PenumbraFunctorsB.dsh data A).map (P ◁ ((data A).upperShadowDatum.triangle.inv ▷ N ≫ (λ_ N).hom))) ≫
        (β_ ((PenumbraFunctorsB.sh data A).obj M) ((PenumbraFunctorsB.dsh data A).obj (P ≫ N))).hom ≫
        PenumbraMapsB.lambda_esh data (P ≫ N) M ≫
        (PenumbraFunctorsB.esh data A).map (Bicategory.associator P N M).hom :=
  (data A).rightColumn_eq_rawRotation_of_scalarHead M N P hN3

end UmbraOfSymmetricMonoidal

end Cattrace
