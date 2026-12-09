import Cattrace.Paper.UmbraSquareBWeak.LeftHalf
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSinkSquare
import Cattrace.Bicategory.Monoidal.ShadowIsomorphism
import Cattrace.Bicategory.Monoidal.Struct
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
# The left column of `big_square_weak` at the defined scalar extraction, and the scalar-tail square

One proposition and two theorems, both proved, no `sorry` (typed and proved by SHEAF G4 hand IN, 2026-12-02). The module is typed over
`[SymmetricMonoidalBicategoryWeak B]`, the class its theorems bind. The second theorem is stated in the words of the target
`Cattrace.UmbraOfSymmetricMonoidal.big_square_weak`: its left side is the left side of that theorem, with
`Cattrace.UmbraOfSymmetricMonoidal.theta_weak`; the target itself is not described here.

`Cattrace.Paper.UmbraSquareBWeak.LeftHalf` rewrites the left column for a VARIABLE 2-cell `sc`. Here `sc` is the scalar
extraction `Cattrace.ScalarBox.sc` (`Cattrace.Bicategory.Monoidal.ScalarBox`; raw event 1-cells, no triangle 2-cell): for raw events `(c_S, e_S)`,
`(c_R, e_R)`, a scalar `s : I ⟶ I` and boxes `N`, `M`, the isomorphism that carries the scalar tail of the sink `e_R ⊙ s`, inside
the zigzag box of the lower word of `(c_S, e_S)`, out to the right end of the word.

* `ShadowEvents.ScalarTailSquare dR dS s M N : Prop` — the scalar-tail square of the raw rearrangement, for raw events
  `dR : ShadowEvents R`, `dS : ShadowEvents S`, a scalar `s` and boxes `M : R ⟶ S`, `N : S ⟶ R`:
  `(gammaLower (dR.withSink (dR.ev ≫ s)) dS M N).hom ≫ (Cattrace.ScalarBox.sc dS.coev dS.ev dR.coev dR.ev s N M).hom =
  (dR.shTailIso s (M ≫ (dS.T ≫ N))).hom ≫ (gammaLower dR dS M N).hom ▷ s`.
  In words: rotating the one-loop word whose sink carries the scalar and then extracting the scalar is splitting the scalar off first
  (`ShadowEvents.shTailIso`, three associators) and rotating the rest. `gammaLower` is the raw rearrangement
  `ShadowEvents.gammaLower` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`). The proposition mentions no triangle 2-cell. It is
  not proved in this module; the route proves it for all raw events in a later module.
* `leftColumn_eq_rawRotation_sc` — for `d : TwoDualizableData A`, `M N P : A ⟶ A`, with `F = genSink d P`, `s = E* ⊙ F`,
  `C_E = genSinkUnit d P` (`Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink`): from
  `hN2 : ShadowEvents.KappaInvInnerSinkSquare (genSinkEvents d P) (lowerEvents d) C_E M N`
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSinkSquare`) and
  `hN3 : ShadowEvents.ScalarTailSquare (lowerEvents d) (lowerEvents d) s M N`, the left column
  `κ_csh(M ⊙ N, P) ≫ θ_{M,N} ▷ ⟨⟨P⟩⟩ ≫ γ_T ≫ λ_esh(P, N ⊙ M)` equals the word of `leftColumn_eq_rawRotation` with
  `sc = (Cattrace.ScalarBox.sc d.coev d.ev d.coev d.ev s N M).hom`. Proof: `leftColumn_eq_rawRotation` of
  `Cattrace.Paper.UmbraSquareBWeak.LeftHalf` at that cell; the two hypotheses are accepted as its `hN2`, `hN3` as they stand.
* `UmbraOfSymmetricMonoidal.bigSquare_left_eq_rawRotation_sc` — for `data : ∀ A : B, TwoDualizableDataWeak A`, the same at
  `d = data A` with the left side written as in the target.

**Source.** No document states it. It is a step of the direct route for the weak big square: the left half now rests on two named
propositions about defined cells and on no variable cell.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace ShadowEvents

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}

/-- **The scalar-tail square of the raw rearrangement** (a proposition; NOT proved here): for raw
events `dR = (C'_R, E'_R)`, `dS = (C'_S, E'_S)`, a scalar `s : I ⟶ I` and boxes `M : R ⟶ S`, `N : S ⟶ R`,
`Γ(C'_R, E'_R ⊙ s; C'_S, E'_S; M, N) ; sc = (re-bracketing) ; (Γ(C'_R, E'_R; C'_S, E'_S; M, N) ▷ s)`
as 2-cells `sh_{(C'_R, E'_R ⊙ s)}(M ⊙ T_S ⊙ N) ⟶ sh_S(N ⊙ T_R ⊙ M) ⊙ s`, where `sc = Cattrace.ScalarBox.sc` carries the scalar out of the zigzag
`Z(C'_R, E'_R ⊙ s)` of the target word to its right end, and the re-bracketing is `ShadowEvents.shTailIso` (three associators). In words:
rotating the one-loop word whose sink carries the scalar and then extracting the scalar is the same as splitting the scalar off first
and rotating the rest. -/
def ScalarTailSquare (dR : ShadowEvents R) (dS : ShadowEvents S) (s : unitObj B ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ R) : Prop :=
  (gammaLower (dR.withSink (dR.ev ≫ s)) dS M N).hom ≫ (Cattrace.ScalarBox.sc dS.coev dS.ev dR.coev dR.ev s N M).hom =
    (dR.shTailIso s (M ≫ (dS.T ≫ N))).hom ≫ (gammaLower dR dS M N).hom ▷ s

end ShadowEvents

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- **The left column of `big_square_weak` in its left normal form, at the defined scalar extraction.** With
`F := b′ ⊙ X_P ⊙ C*₂` (`genSink d P`), `s := ⟨⟨P⟩⟩ = E* ⊙ F`, `C_E : F ⟹ E ⊙ s` (`genSinkUnit d P`), `Γ = ShadowEvents.gammaLower` and
`sc = Cattrace.ScalarBox.sc`: if

* `hN2` — `κ_{S,R}(N, M)⁻¹` is natural in the inner sink of its zigzag box along `C_E` (`ShadowEvents.KappaInvInnerSinkSquare`), and
* `hN3` — the scalar-tail square of `Γ` at the genuine events and the scalar `⟨⟨P⟩⟩` (`ShadowEvents.ScalarTailSquare`),

then `κ_csh(M ⊙ N, P) ; (θ_{M,N} ▷ ⟨⟨P⟩⟩) ; γ_T ; λ_esh(P, N ⊙ M) =
⟨⟨ins △ ▷ P⟩ ; pre ; Γ(C₁, F; C₁, E; M, N) ; ⟨N ◁ Z(C₁, C_E) ▷ M⟩ ; sc ; (⟨rem △⟩ ▷ ⟨⟨P⟩⟩) ; γ_T ; λ_esh(P, N ⊙ M)`. -/
theorem leftColumn_eq_rawRotation_sc
    (hN2 : ShadowEvents.KappaInvInnerSinkSquare (genSinkEvents d P) (lowerEvents d) (genSinkUnit d P) M N)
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
  d.leftColumn_eq_rawRotation M N P (Cattrace.ScalarBox.sc d.coev d.ev d.coev d.ev (d.evDual ≫ genSink d P) N M).hom hN2 hN3

end TwoDualizableData

namespace UmbraOfSymmetricMonoidal

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]
  (data : ∀ A : B, TwoDualizableDataWeak A)

/-- The same in the text of `big_square_weak` (`TwoDualizableData.leftColumn_eq_rawRotation_sc` at `d = data A`). -/
theorem bigSquare_left_eq_rawRotation_sc {A : B} (M N P : A ⟶ A)
    (hN2 : ShadowEvents.KappaInvInnerSinkSquare (genSinkEvents (data A) P) (lowerEvents (data A)) (genSinkUnit (data A) P) M N)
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
  (data A).leftColumn_eq_rawRotation_sc M N P hN2 hN3

end UmbraOfSymmetricMonoidal

end Cattrace
