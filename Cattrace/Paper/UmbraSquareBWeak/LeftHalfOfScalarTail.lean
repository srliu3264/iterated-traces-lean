import Cattrace.Paper.UmbraSquareBWeak.LeftHalfScalar
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerInnerSink
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSinkSquare
import Cattrace.Bicategory.Monoidal.ShadowIsomorphism
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.TwoDualizableWeak
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.LeftCompositeEqThreeFoldTwistingWeak.Words
import Cattrace.Paper.PenumbraFunctorsB
import Cattrace.Paper.PenumbraMapsB
import Cattrace.Paper.ShadowEitherSide
import Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink
import Cattrace.Paper.UmbraSquareBWeak.Theta

/-!
# The left column of `big_square_weak` from the scalar-tail square alone

Two theorems, both proved, no `sorry` (typed and proved by SHEAF G4 hand IN, 2026-12-02). The module is typed over
`[SymmetricMonoidalBicategoryWeak B]`, the class its theorems bind. The second theorem is stated in the words of the target
`Cattrace.UmbraOfSymmetricMonoidal.big_square_weak`: its left side is the left side of that theorem, with
`Cattrace.UmbraOfSymmetricMonoidal.theta_weak`; the target itself is not described here.

`leftColumn_eq_rawRotation_sc` of `Cattrace.Paper.UmbraSquareBWeak.LeftHalfScalar` has two hypotheses. The first, the inner-sink
square of `κ⁻¹` (`ShadowEvents.KappaInvInnerSinkSquare`), is a theorem for all raw events: `ShadowEvents.kappaInvInnerSinkSquare`
of `Cattrace.Bicategory.Monoidal.ShadowEvents.LowerInnerSink`. This module puts it in, so that ONE hypothesis is left.

* `leftColumn_eq_rawRotation_of_scalarTail` — for `d : TwoDualizableData A`, `M N P : A ⟶ A`, with `F = genSink d P`, `s = E* ⊙ F`,
  `C_E = genSinkUnit d P`: from `hN3 : ShadowEvents.ScalarTailSquare (lowerEvents d) (lowerEvents d) s M N` alone, the left column
  `κ_csh(M ⊙ N, P) ≫ θ_{M,N} ▷ ⟨⟨P⟩⟩ ≫ γ_T ≫ λ_esh(P, N ⊙ M)` equals
  `⟨⟨(M ◁ (l_N⁻¹ ≫ △ ▷ N)) ▷ P⟩ ≫ pre ≫ Γ ≫ shSinkMapTgt … C_E … ≫ sc ≫ ⟨N ◁ (△⁻¹ ▷ M ≫ l_M)⟩ ▷ ⟨⟨P⟩⟩ ≫ γ_T ≫ λ_esh(P, N ⊙ M)`,
  where `pre = kappaCshHead d (M ⊙ T ⊙ N) P`, `Γ = (ShadowEvents.gammaLower (genSinkEvents d P) (lowerEvents d) M N).hom` is the raw
  rearrangement at the generalized sink and `sc = (Cattrace.ScalarBox.sc d.coev d.ev d.coev d.ev s N M).hom` the scalar extraction
  (`Cattrace.Bicategory.Monoidal.ScalarBox`). Proof: `leftColumn_eq_rawRotation_sc` at `ShadowEvents.kappaInvInnerSinkSquare
  (genSinkEvents d P) (lowerEvents d) C_E M N`.
* `UmbraOfSymmetricMonoidal.bigSquare_left_eq_rawRotation_of_scalarTail` — for `data : ∀ A : B, TwoDualizableDataWeak A`, the same
  at `d = data A` with the left side written as in the target.

The cells `genSink`, `lowerEvents`, `genSinkEvents`, `genSinkUnit`, `kappaCshHead` are those of
`Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink`; `ShadowEvents.shSinkMapTgt` is the 2-cell of sinks inside
the zigzag box of the target word (`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSinkSquare`).

**Source.** No document states it. It is a step of the direct route for the weak big square.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- **The left normal form of `big_square_weak`, given the scalar-tail square alone.**
If the scalar-tail square of the raw rearrangement holds at the genuine
events `(C, E)` and the scalar `⟨⟨P⟩⟩` (`hN3 : ShadowEvents.ScalarTailSquare`), then
`κ_csh(M ⊙ N, P) ; (θ_{M,N} ▷ ⟨⟨P⟩⟩) ; γ_T ; λ_esh(P, N ⊙ M) =
⟨⟨ins △ ▷ P⟩ ; pre ; Γ(C₁, F; C₁, E; M, N) ; ⟨N ◁ Z(C₁, C_E) ▷ M⟩ ; sc ; (⟨rem △⟩ ▷ ⟨⟨P⟩⟩) ; γ_T ; λ_esh(P, N ⊙ M)`
(`F = b′ ⊙ X_P ⊙ C*₂`, `C_E : F ⟹ E ⊙ ⟨⟨P⟩⟩`, `Γ = ShadowEvents.gammaLower`, `sc = Cattrace.ScalarBox.sc`). The inner-sink square of `κ⁻¹` is the theorem
`ShadowEvents.kappaInvInnerSinkSquare`. -/
theorem leftColumn_eq_rawRotation_of_scalarTail
    (hN3 : ShadowEvents.ScalarTailSquare (lowerEvents d) (lowerEvents d) (d.evDual ≫ genSink d P) M N) :
    d.kappaCsh (M ≫ N) P ≫
        (ShadowDatum.thetaLower (lcwLowerDatum d) (lcwLowerDatum d) M N).hom ▷ d.dsh.obj P ≫
        (β_ (d.sh.obj (N ≫ M)) (d.dsh.obj P)).hom ≫ d.lambdaEsh P (N ≫ M) =
      d.csh.map ((M ◁ ((λ_ N).inv ≫ d.triangle.hom ▷ N)) ▷ P) ≫
        kappaCshHead d (M ≫ ((lowerEvents d).T ≫ N)) P ≫
        (ShadowEvents.gammaLower (genSinkEvents d P) (lowerEvents d) M N).hom ≫
        ShadowEvents.shSinkMapTgt (genSinkEvents d P) (lowerEvents d) (genSinkUnit d P) M N ≫
        (Cattrace.ScalarBox.sc d.coev d.ev d.coev d.ev (d.evDual ≫ genSink d P) N M).hom ≫
        d.sh.map (N ◁ (d.triangle.inv ▷ M ≫ (λ_ M).hom)) ▷ d.dsh.obj P ≫
        (β_ (d.sh.obj (N ≫ M)) (d.dsh.obj P)).hom ≫ d.lambdaEsh P (N ≫ M) :=
  d.leftColumn_eq_rawRotation_sc M N P
    (ShadowEvents.kappaInvInnerSinkSquare (genSinkEvents d P) (lowerEvents d) (genSinkUnit d P) M N) hN3

end TwoDualizableData

namespace UmbraOfSymmetricMonoidal

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]
  (data : ∀ A : B, TwoDualizableDataWeak A)

/-- The same in the text of `big_square_weak`: its left column in the left normal form, given the scalar-tail square alone. -/
theorem bigSquare_left_eq_rawRotation_of_scalarTail {A : B} (M N P : A ⟶ A)
    (hN3 : ShadowEvents.ScalarTailSquare (lowerEvents (data A)) (lowerEvents (data A)) ((data A).evDual ≫ genSink (data A) P) M N) :
    PenumbraMapsB.kappa_csh data (M ≫ N) P ≫
        MonoidalCategoryStruct.whiskerRight (theta_weak data M N).hom ((PenumbraFunctorsB.dsh data A).obj P) ≫
        (β_ ((PenumbraFunctorsB.sh data A).obj (N ≫ M)) ((PenumbraFunctorsB.dsh data A).obj P)).hom ≫
        PenumbraMapsB.lambda_esh data P (N ≫ M) =
      (PenumbraFunctorsB.csh data A).map ((M ◁ ((λ_ N).inv ≫ (data A).triangle.hom ▷ N)) ▷ P) ≫
        kappaCshHead (data A) (M ≫ ((lowerEvents (data A)).T ≫ N)) P ≫
        (ShadowEvents.gammaLower (genSinkEvents (data A) P) (lowerEvents (data A)) M N).hom ≫
        ShadowEvents.shSinkMapTgt (genSinkEvents (data A) P) (lowerEvents (data A)) (genSinkUnit (data A) P) M N ≫
        (Cattrace.ScalarBox.sc (data A).coev (data A).ev (data A).coev (data A).ev ((data A).evDual ≫ genSink (data A) P) N M).hom ≫
        MonoidalCategoryStruct.whiskerRight
          ((PenumbraFunctorsB.sh data A).map (N ◁ ((data A).triangle.inv ▷ M ≫ (λ_ M).hom)))
          ((PenumbraFunctorsB.dsh data A).obj P) ≫
        (β_ ((PenumbraFunctorsB.sh data A).obj (N ≫ M)) ((PenumbraFunctorsB.dsh data A).obj P)).hom ≫
        PenumbraMapsB.lambda_esh data P (N ≫ M) :=
  (data A).leftColumn_eq_rawRotation_of_scalarTail M N P hN3

end UmbraOfSymmetricMonoidal

end Cattrace
