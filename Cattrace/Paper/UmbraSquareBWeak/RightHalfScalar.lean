import Cattrace.Paper.UmbraSquareBWeak.RightHalf
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.ShadowEvents.UpperSource
import Cattrace.Bicategory.Monoidal.ShadowIsomorphismUpper
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.TwoDualizableWeak
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.PenumbraFunctorsB
import Cattrace.Paper.PenumbraMapsB
import Cattrace.Paper.ShadowEitherSide
import Cattrace.Paper.UmbraSquareBWeak.Theta

/-!
# The right column of `big_square_weak` at the defined scalar extraction: the scalar-head square as a proposition

One definition (a proposition, no proof here) and two theorems, proved, no `sorry` (typed and proved by SHEAF G4 hand TR2, 2026-12-02).

## Notation

`B` is a weak symmetric monoidal bicategory, `I` its unit 0-cell; `d : TwoDualizableData A`
(`Cattrace.Bicategory.Monoidal.TwoDualizable`) with the events `E* = d.evDual`, `C* = d.coevDual`, and `M N P : A ⟶ A`. For raw upper
events `dR : ShadowEventsUpper R` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Upper`): `sh°_{dR}(X) = dR.sh X` the closed word,
`Z°(dR) = dR.T` the upper zigzag, `dR.withSource c'` the events with the source replaced, and
`Γ°(dR; dS; M, N) = ShadowEventsUpper.gammaUpper dR dS M N : sh°_{dR}(M ⊙ Z°(dS) ⊙ N) ≅ sh°_{dS}(N ⊙ Z°(dR) ⊙ M)` the raw upper rotation.
`scUp` (`Cattrace.Bicategory.Monoidal.ScalarBox`) is the isomorphism that carries the scalar head `s` of a source `s ⊙ c'` out of the
upper zigzag `Z°(s ⊙ c', e')` standing in an upper word, to the left end of the word. From
`Cattrace.Paper.UmbraSquareBWeak.RightHalf`: the events `upperEvents d = (A*, E*, C*)`, the generalized source `G = genSource d M`, the
events `genSourceEvents d M = (A*, G, C*)`, the scalar `⟨M⟩ = shWord d M`, the 2-cell `C_E = genSourceUnit d M : G ⟹ ⟨M⟩ ⊙ E*`, the cell
`pre° = kappaCshHeadUp`, the re-bracketing `ShadowEventsUpper.shHeadIso`, and the theorem `rightColumn_eq_rawRotation`, which is stated
for a variable 2-cell in the place of the scalar extraction.

## The proposition

`ShadowEventsUpper.ScalarHeadSquare dR dS s M N`, for raw upper events `dR`, `dS` with sources `c_R`, `c_S` and sinks `e_R`, `e_S`, a
scalar `s : I ⟶ I` and `M : R ⟶ S`, `N : S ⟶ R`:

`Γ°(dR.withSource (s ⊙ c_R); dS; M, N) ; scUp c_S e_S c_R e_R s N M = shHeadIso dR s (M ⊙ Z°(dS) ⊙ N) ; (s ◁ Γ°(dR; dS; M, N))`

as 2-cells `sh°_{(s ⊙ c_R, e_R)}(M ⊙ Z°(dS) ⊙ N) ⟹ s ⊙ sh°_{dS}(N ⊙ Z°(dR) ⊙ M)`: rotating the upper word whose source carries the scalar
and then extracting the scalar from the zigzag is splitting the scalar off first and rotating the rest. The module states it and does
not prove it; it is proved in a later module of the scalar-tail ladders.

## The theorems

* `TwoDualizableData.rightColumn_eq_rawRotation_sc` — if `hN2 : ShadowEventsUpper.GammaUpperSourceSquare (genSourceEvents d M) (upperEvents d)
  (genSourceUnit d M) N P` (the naturality of `Γ°` in the source of its first pair along `C_E`; the proposition is of
  `Cattrace.Bicategory.Monoidal.ShadowEvents.UpperSource`) and `hN3 : ScalarHeadSquare (upperEvents d) (upperEvents d) (shWord d M) N P` hold, the
  right column `⟨⟨a⟩ ; κ_csh(M, N ⊙ P) ; (⟨M⟩ ◁ θ'_{N,P}) ; γ_T ; λ_esh(P ⊙ N, M) ; ⟨a⟩⟩` of `big_square_weak` equals
  `⟨⟨a⟩ ; ⟨⟨M ◁ ins △°⟩ ; pre° ; Γ°(G, C*; E*, C*; N, P) ; ⟨⟨P ◁ Z°(C_E, C*) ▷ N⟩⟩ ; scUp ; (⟨M⟩ ◁ ⟨⟨rem △°⟩⟩) ; γ_T ; λ_esh(P ⊙ N, M) ; ⟨a⟩⟩`
  (the letters as in `Cattrace.Paper.UmbraSquareBWeak.RightHalf`: `△°` is the triangle of the upper datum
  `d.upperShadowDatum` of `Cattrace.Paper.ShadowEitherSide`, `ins`, `rem` its insertion in front of `P` and its removal in front of
  `N`). Two hypotheses, no variable cell. Proof: `rightColumn_eq_rawRotation` at `scUp E* C* E* C* ⟨M⟩ P N`; `hN3` is its third
  hypothesis after the proposition is unfolded.
* `UmbraOfSymmetricMonoidal.bigSquare_right_eq_rawRotation_sc` — the same at `d = data A` for `data : ∀ A, TwoDualizableDataWeak A`
  (`Cattrace.Bicategory.Monoidal.TwoDualizableWeak`), the left side written as the right side of `big_square_weak`
  (`Cattrace.Paper.UmbraSquareBWeak`) letter for letter.

## The class, the source, the consumers

The proposition and both theorems bind `SymmetricMonoidalBicategoryWeak`. No document states the scalar-head square; it is the property
of the rotation that the chase of `Cattrace.Paper.UmbraSquareBWeak.RightHalf` needs at the scalar `⟨M⟩`. The left column has
the same treatment with the scalar at the tail of a sink (`ShadowEvents.ScalarTailSquare`,
`Cattrace.Paper.UmbraSquareBWeak.LeftHalfScalar`). Consumer: `Cattrace.Paper.UmbraSquareBWeak.RightHalfOfScalarHead`, where `hN2` is
discharged.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}

/-- **The scalar-head square of the raw upper rearrangement** (a proposition; no proof here):
for raw upper events `dR = (C'_R, E'_R)`, `dS = (C'_S, E'_S)`, a scalar `s : I ⟶ I` and boxes `M : R ⟶ S`, `N : S ⟶ R`,
`Γ°(s ⊙ C'_R, E'_R; C'_S, E'_S; M, N) ; sc° = (re-bracketing) ; (s ◁ Γ°(C'_R, E'_R; C'_S, E'_S; M, N))`
as 2-cells `sh°_{(s ⊙ C'_R, E'_R)}(M ⊙ T°_S ⊙ N) ⟶ s ⊙ sh°_S(N ⊙ T°_R ⊙ M)`, where `sc° = Cattrace.ScalarBox.scUp` carries the scalar out of the upper zigzag
`Z°(s ⊙ C'_R, E'_R)` of the target word to its left end, and the re-bracketing is `ShadowEventsUpper.shHeadIso` (one associator). In words:
rotating the one-loop upper word whose source carries the scalar and then extracting the scalar is the same as splitting the scalar off
first and rotating the rest. The mirror of `ShadowEvents.ScalarTailSquare`. -/
def ScalarHeadSquare (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S) (s : unitObj B ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ R) :
    Prop :=
  (gammaUpper (dR.withSource (s ≫ dR.coev)) dS M N).hom ≫ (Cattrace.ScalarBox.scUp dS.coev dS.ev dR.coev dR.ev s N M).hom =
    (dR.shHeadIso s (M ≫ (dS.T ≫ N))).hom ≫ s ◁ (gammaUpper dR dS M N).hom

end ShadowEventsUpper

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- **The right column of `big_square_weak` in the form of the right half.** With
`G := C₁ ⊙ X_M ⊙ b` (`genSource d M`), `s := ⟨M⟩` (`shWord d M`), `C_E : G ⟹ s ⊙ E*` (`genSourceUnit d M`), `Γ° = ShadowEventsUpper.gammaUpper` and
`sc° = Cattrace.ScalarBox.scUp`: if

* `hN2` — `Γ°` is natural in the source of its first pair along `C_E` (`ShadowEventsUpper.GammaUpperSourceSquare`), and
* `hN3` — the scalar-head square of `Γ°` at the genuine upper events `(E*, C*)` and the scalar `⟨M⟩` (`ShadowEventsUpper.ScalarHeadSquare`),

then `⟨⟨a⟩ ; κ_csh(M, N ⊙ P) ; (⟨M⟩ ◁ θ'_{N,P}) ; γ_T ; λ_esh(P ⊙ N, M) ; ⟨a⟩⟩ =
⟨⟨a⟩ ; ⟨⟨M ◁ ins △°⟩ ; pre° ; Γ°(G, C*; E*, C*; N, P) ; ⟨⟨P ◁ Z°(C_E, C*) ▷ N⟩⟩ ; sc° ; (⟨M⟩ ◁ ⟨⟨rem △°⟩⟩) ; γ_T ; λ_esh(P ⊙ N, M) ; ⟨a⟩⟩`. -/
theorem rightColumn_eq_rawRotation_sc
    (hN2 : ShadowEventsUpper.GammaUpperSourceSquare (genSourceEvents d M) (upperEvents d) (genSourceUnit d M) N P)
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
  d.rightColumn_eq_rawRotation M N P (Cattrace.ScalarBox.scUp d.evDual d.coevDual d.evDual d.coevDual (shWord d M) P N).hom hN2 hN3

end TwoDualizableData

namespace UmbraOfSymmetricMonoidal

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]
  (data : ∀ A : B, TwoDualizableDataWeak A)

/-- The same in the text of `big_square_weak` (`TwoDualizableData.rightColumn_eq_rawRotation_sc` at `d = data A`). -/
theorem bigSquare_right_eq_rawRotation_sc {A : B} (M N P : A ⟶ A)
    (hN2 : ShadowEventsUpper.GammaUpperSourceSquare (genSourceEvents (data A) M) (upperEvents (data A)) (genSourceUnit (data A) M) N P)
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
  (data A).rightColumn_eq_rawRotation_sc M N P hN2 hN3

end UmbraOfSymmetricMonoidal

end Cattrace
