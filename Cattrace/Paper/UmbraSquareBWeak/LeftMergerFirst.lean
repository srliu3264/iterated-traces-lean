import Cattrace.Paper.UmbraSquareBWeak.LeftMergerSquare
import Cattrace.Paper.UmbraSquareBWeak.LeftBridgeParts
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowIsomorphism
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.LeftCompositeEqThreeFoldTwistingWeak.Words
import Cattrace.Paper.PenumbraFunctorsB
import Cattrace.Paper.PenumbraMapsB
import Cattrace.Paper.ShadowEitherSide
import Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink
import Cattrace.Paper.UmbraSquareBWeak.LeftHalfScalar
import Cattrace.Paper.UmbraSquareBWeak.LeftNormalForm

/-!
# The left column of `big_square_weak`, merger first, from the scalar-tail square alone

One theorem, proved, no `sorry` (typed and proved by SHEAF G4 hand IN, 2026-12-02). A 0-cell `A` of a weak symmetric monoidal bicategory
with data `d : TwoDualizableData A` and 1-cells `M N P : A ⟶ A`; the module is typed over `[SymmetricMonoidalBicategoryWeak B]`, the
class its theorem binds. The left column is the left side of the target `Cattrace.UmbraOfSymmetricMonoidal.big_square_weak`, written
on the data `d` as in `Cattrace.Paper.UmbraSquareBWeak.LeftHalf`; the target itself is not described here.

`leftColumn_eq_mergerFirst` of `Cattrace.Paper.UmbraSquareBWeak.LeftNormalForm` has two hypotheses, the scalar-tail square and
the merger square `LeftMergerSquare d M N P`. The second is a theorem with no hypothesis, `leftMergerSquare` of
`Cattrace.Paper.UmbraSquareBWeak.LeftMergerSquare`. This module puts it in:

`leftColumn_eq_mergerFirst_of_scalarTail` — from `hN3 : ShadowEvents.ScalarTailSquare (lowerEvents d) (lowerEvents d) (E* ⊙ F) M N`
(`F = genSink d P`, `E* = d.evDual`) alone, the left column `κ_csh(M ⊙ N, P) ≫ θ_{M,N} ▷ ⟨⟨P⟩⟩ ≫ γ_T ≫ λ_esh(P, N ⊙ M)` equals
`⟨⟨(M ◁ (l_N⁻¹ ≫ △ ▷ N)) ▷ P⟩ ≫ pre ≫ Γ ≫ ⟨N ◁ (bigSqMerge d F ▷ M)⟩ ≫ (Cattrace.ScalarBox.scBox d.coev d.ev (E* ⊙ F) N M).hom ≫ γ_T ≫ λ_esh(P, N ⊙ M)`,
with `pre = kappaCshHead d (M ⊙ T ⊙ N) P` and `Γ = (ShadowEvents.gammaLower (genSinkEvents d P) (lowerEvents d) M N).hom`: after the raw
rotation the merger `bigSqMerge d F` acts inside the zigzag box, and the scalar box it leaves is carried out of the word.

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

/-- **The left column of `big_square_weak`, merger first, given the scalar-tail square alone**:
if the scalar-tail square of the raw rearrangement holds at the
genuine events and the scalar `⟨⟨P⟩⟩` (`hN3 : ShadowEvents.ScalarTailSquare`), then
`κ_csh(M ⊙ N, P) ; (θ_{M,N} ▷ ⟨⟨P⟩⟩) ; γ_T ; λ_esh(P, N ⊙ M) =
⟨⟨ins △ ▷ P⟩ ; pre ; Γ(C₁, F; C₁, E; M, N) ; ⟨N ◁ (△* ; ε_P) ▷ M⟩ ; scBox ; γ_T ; λ_esh(P, N ⊙ M)`
(`leftColumn_eq_mergerFirst` with `leftMergerSquare`). -/
theorem leftColumn_eq_mergerFirst_of_scalarTail
    (hN3 : ShadowEvents.ScalarTailSquare (lowerEvents d) (lowerEvents d) (d.evDual ≫ genSink d P) M N) :
    d.kappaCsh (M ≫ N) P ≫
        (ShadowDatum.thetaLower (lcwLowerDatum d) (lcwLowerDatum d) M N).hom ▷ d.dsh.obj P ≫
        (β_ (d.sh.obj (N ≫ M)) (d.dsh.obj P)).hom ≫ d.lambdaEsh P (N ≫ M) =
      d.csh.map ((M ◁ ((λ_ N).inv ≫ d.triangle.hom ▷ N)) ▷ P) ≫
        kappaCshHead d (M ≫ ((lowerEvents d).T ≫ N)) P ≫
        (ShadowEvents.gammaLower (genSinkEvents d P) (lowerEvents d) M N).hom ≫
        d.sh.map (N ◁ (bigSqMerge d (genSink d P) ▷ M)) ≫
        (Cattrace.ScalarBox.scBox d.coev d.ev (d.evDual ≫ genSink d P) N M).hom ≫
        (β_ (d.sh.obj (N ≫ M)) (d.dsh.obj P)).hom ≫ d.lambdaEsh P (N ≫ M) :=
  d.leftColumn_eq_mergerFirst M N P hN3 (d.leftMergerSquare M N P)

end TwoDualizableData

end Cattrace
