import Cattrace.Paper.UmbraSquareBWeak.LeftNormalForm
import Cattrace.Paper.UmbraSquareBWeak.RightNormalForm
import Cattrace.Bicategory.Monoidal.ShadowIsomorphism
import Cattrace.Bicategory.Monoidal.ShadowIsomorphismUpper
import Cattrace.Bicategory.Monoidal.TriangleAdjunction
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.TwoDualizableWeak
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.LeftCompositeEqThreeFoldTwistingWeak.Words
import Cattrace.Paper.PenumbraFunctorsB
import Cattrace.Paper.PenumbraMapsB
import Cattrace.Paper.ShadowEitherSide
import Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink
import Cattrace.Paper.UmbraSquareBWeak.RightHalf
import Cattrace.Paper.UmbraSquareBWeak.Theta

/-!
# The two normal forms agree: the statement, the right bridge, and `big_square_weak` from the three propositions

One definition, two propositions and three theorems, all proved, no `sorry` (typed and proved by SHEAF G4 hand IN, 2026-12-02). A 0-cell
`A` of a weak symmetric monoidal bicategory with data `d : TwoDualizableData A` and 1-cells `M N P : A ⟶ A`; the module is typed over
`[SymmetricMonoidalBicategoryWeak B]`, the class its theorems bind (`bigSq_assemble` holds in any category). The last theorem has the
statement of the target `Cattrace.UmbraOfSymmetricMonoidal.big_square_weak`, word for word, with
`Cattrace.UmbraOfSymmetricMonoidal.theta_weak` and `Cattrace.UmbraOfSymmetricMonoidal.thetaDsh_weak`: the bridges of the route are
stated in the target's words; the target itself is not described here.

The two normal forms are 2-cells out of the loop of nine letters `C₁ M [C₅ E₆] N [E*₈ C*₇] P C*₂` — the closed word
`⟨⟨(M ⊙ T ⊙ N ⊙ T*) ⊙ P⟩` with its events indexed: `C₁ = d.coev` and `C*₂ = d.coevDual` close it, `T = [C₅ E₆]`, `T* = [E*₈ C*₇]`. They are
`leftNormalForm d M N P` (`Cattrace.Paper.UmbraSquareBWeak.LeftNormalForm`), with the lower raw rotation at the generalized sink,
and `rightNormalForm d M N P` (`Cattrace.Paper.UmbraSquareBWeak.RightNormalForm`), with the upper raw rotation at the generalized
source. `T = d.T`, `T* = d.TStar`, and `T° = (upperEvents d).T` is the zigzag 1-cell of the raw upper events `upperEvents d`
(`Cattrace.Paper.UmbraSquareBWeak.RightHalf`).

* `bigSq_assemble` — formal, in any category: `L = i ≫ ℓ`, `Rt = ic ≫ r`, `c ≫ r = ℓ` and `ic = i ≫ c` give `L = Rt`.
* `bigSqSrcCompare d M N P : (M ⊙ (T ⊙ (N ⊙ T*))) ⊙ P ⟶ M ⊙ ((T ⊙ N) ⊙ (T° ⊙ P))` — the re-bracketing between the sources of the two normal
  forms: associators of `B` and `bigSqTStarIso d : T* ≅ T°` (a `bicategoricalIso`).
* `NormalFormsAgree d M N P : Prop := ⟨⟨bigSqSrcCompare d M N P⟩ ≫ rightNormalForm d M N P ≫ ⟨a_{P,N,M}⟩⟩ = leftNormalForm d M N P` — the
  two normal forms agree, as 2-cells `⟨⟨(M ⊙ T ⊙ N ⊙ T*) ⊙ P⟩ ⟶ ⟨P ⊙ (N ⊙ M)⟩⟩`. The two sides hold the inverse syllepsis at different
  gaps, inside their first cells `kappaCshHead` and `kappaCshHeadUp`: between `N ⊙ T*` and `P` on the left, between `M` and `T ⊙ N`
  on the right. Not proved in this module.
* `RightBridge d M N P : Prop` — the right column
  `⟨⟨a_{M,N,P}⟩ ≫ κ_csh(M, N ⊙ P) ≫ ⟨M⟩ ◁ θ′_{N,P} ≫ γ_T ≫ λ_esh(P ⊙ N, M) ≫ ⟨a_{P,N,M}⟩⟩`
  (`θ′ = ShadowDatum.thetaUpper` at `d.upperShadowDatum`) equals
  `⟨⟨bigSqIns d M N ▷ P ≫ bigSqSrcCompare d M N P⟩ ≫ rightNormalForm d M N P ≫ ⟨a_{P,N,M}⟩⟩`: the insertion of the two triangles
  (`bigSqIns`, in the left reading), the re-bracketing, the right normal form. The mirror of `LeftBridge`. Not proved in this module.
* `bigSquare_of_bridges : LeftBridge d M N P → RightBridge d M N P → NormalFormsAgree d M N P →` (the left column on `d`) `=` (the right
  column on `d`). Proof: `bigSq_assemble` and the functoriality of `d.csh` at `bigSqIns d M N ▷ P` and `bigSqSrcCompare d M N P`.
* `UmbraOfSymmetricMonoidal.bigSquare_weak_of_bridges` — for `data : ∀ A : B, TwoDualizableDataWeak A` and the three propositions at
  `d = data A`: the equation of the target. The term of `bigSquare_of_bridges` is accepted for it without a rewriting step.

**Source.** No document states it. It is the frame of the direct route for the weak big square: the target follows from three named
propositions between defined cells; the two bridges are theorems of later modules of the route.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

noncomputable section

omit [SymmetricMonoidalBicategoryWeak B] in
/-- The assembly, in any category: `L = i ≫ ℓ`, `Rt = ic ≫ r`, `c ≫ r = ℓ` and `ic = i ≫ c` give `L = Rt`. -/
theorem bigSq_assemble {C : Type*} [Category C] {x y y' z : C} {L Rt : x ⟶ z} {i : x ⟶ y} {ℓ : y ⟶ z} {c : y ⟶ y'}
    {r : y' ⟶ z} {ic : x ⟶ y'} (hL : L = i ≫ ℓ) (hR : Rt = ic ≫ r) (hRR : c ≫ r = ℓ) (hic : ic = i ≫ c) : L = Rt := by
  subst hic hL hR
  rw [← hRR, Category.assoc]

/-- The re-bracketing of the nine-event loop from the left reading to the right reading:
`(M ⊙ (T ⊙ (N ⊙ T*))) ⊙ P ⟹ M ⊙ ((T ⊙ N) ⊙ (T° ⊙ P))` — associators of `B`, and the re-bracketing `T*_A ≅ T° = Z°(E*, C*)` of the
upper zigzag (`bigSqTStarIso`, a `bicategoricalIso`). -/
def bigSqSrcCompare :
    (M ≫ ((lowerEvents d).T ≫ (N ≫ d.TStar))) ≫ P ⟶ M ≫ ((d.T ≫ N) ≫ ((upperEvents d).T ≫ P)) :=
  (α_ M ((lowerEvents d).T ≫ (N ≫ d.TStar)) P).hom ≫
    M ◁ ((α_ (lowerEvents d).T N d.TStar).inv ▷ P ≫ (α_ ((lowerEvents d).T ≫ N) d.TStar P).hom ≫
      ((lowerEvents d).T ≫ N) ◁
        ((bigSqTStarIso d).hom ▷ P))

/-- **The two normal forms agree** (a proposition; NOT proved here). On the nine-event loop, the right normal form (upper
rotation `Γ°(G, C*₂; E*, C*; T ⊙ N, P)`, then `ε[C*₂ C₅]`, the scalar `⟨M⟩`, `γ_T`, `ε[C*₇ C₁]` inside `λ_esh`) equals the left normal form
(lower rotation `Γ(C₁, F; C₁, E; M, N ⊙ T*)`, then `ε[C*₇ C₁]`, the scalar `⟨⟨P⟩⟩`, `γ_T`, `ε[C*₂ C₅]` inside `λ_esh`):
`⟨⟨re-bracketing⟩ ; rightNormalForm ; ⟨a⟩⟩ = leftNormalForm` as 2-cells `⟨⟨(M ⊙ T ⊙ N ⊙ T*) ⊙ P⟩ ⟶ ⟨P ⊙ (N ⊙ M)⟩⟩`.
The two sides hold `ν⁻¹` at different gaps (`N T* | P` on the left, `M | T N` on the right, inside the two `pre`). -/
def NormalFormsAgree : Prop :=
  d.csh.map (bigSqSrcCompare d M N P) ≫ rightNormalForm d M N P ≫ d.esh.map (α_ P N M).hom = leftNormalForm d M N P

/-- **The right bridge** (a proposition; NOT proved here; the mirror of `LeftBridge`): the right column of `big_square_weak`,
`⟨⟨a⟩ ; κ_csh(M, N ⊙ P) ; (⟨M⟩ ◁ θ′_{N,P}) ; γ_T ; λ_esh(P ⊙ N, M) ; ⟨a⟩⟩`, is the insertion of the two triangles into the loop (in the left
reading, `bigSqIns`), the re-bracketing, and the right normal form. -/
def RightBridge : Prop :=
  d.csh.map (α_ M N P).hom ≫ d.kappaCsh M (N ≫ P) ≫
      d.sh.obj M ◁ (ShadowDatum.thetaUpper d.upperShadowDatum d.upperShadowDatum N P).hom ≫
      (β_ (d.sh.obj M) (d.dsh.obj (P ≫ N))).hom ≫ d.lambdaEsh (P ≫ N) M ≫ d.esh.map (α_ P N M).hom =
    d.csh.map (bigSqIns d M N ▷ P ≫ bigSqSrcCompare d M N P) ≫ rightNormalForm d M N P ≫ d.esh.map (α_ P N M).hom

/-- **The skeleton closes: the two columns of `big_square_weak` agree, given the two bridges and `NormalFormsAgree`.** From `LeftBridge` (left column
`= ⟨⟨ins ▷ P⟩ ; leftNormalForm`), `RightBridge` (right column `= ⟨⟨(ins ▷ P) ; re-bracketing⟩ ; rightNormalForm`) and `NormalFormsAgree`
(`⟨⟨re-bracketing⟩ ; rightNormalForm ; ⟨a⟩⟩ = leftNormalForm`), by the functoriality of `⟨⟨−⟩` and the associativity of `≫`. -/
theorem bigSquare_of_bridges (hL : LeftBridge d M N P) (hR : RightBridge d M N P) (hRR : NormalFormsAgree d M N P) :
    d.kappaCsh (M ≫ N) P ≫
        (ShadowDatum.thetaLower (lcwLowerDatum d) (lcwLowerDatum d) M N).hom ▷ d.dsh.obj P ≫
        (β_ (d.sh.obj (N ≫ M)) (d.dsh.obj P)).hom ≫ d.lambdaEsh P (N ≫ M) =
      d.csh.map (α_ M N P).hom ≫ d.kappaCsh M (N ≫ P) ≫
        d.sh.obj M ◁ (ShadowDatum.thetaUpper d.upperShadowDatum d.upperShadowDatum N P).hom ≫
        (β_ (d.sh.obj M) (d.dsh.obj (P ≫ N))).hom ≫ d.lambdaEsh (P ≫ N) M ≫ d.esh.map (α_ P N M).hom :=
  bigSq_assemble hL hR hRR (CategoryTheory.Functor.map_comp d.csh (bigSqIns d M N ▷ P) (bigSqSrcCompare d M N P))

end

end TwoDualizableData

namespace UmbraOfSymmetricMonoidal

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]
  (data : ∀ A : B, TwoDualizableDataWeak A)

/-- **`big_square_weak`, word for word, from the two bridges and `NormalFormsAgree`** at `d = data A` (the statement is the text of
`UmbraOfSymmetricMonoidal.big_square_weak`). -/
theorem bigSquare_weak_of_bridges {A : B} (M N P : A ⟶ A)
    (hL : LeftBridge (data A) M N P) (hR : RightBridge (data A) M N P) (hRR : NormalFormsAgree (data A) M N P) :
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
  (data A).bigSquare_of_bridges M N P hL hR hRR

end UmbraOfSymmetricMonoidal

end Cattrace
