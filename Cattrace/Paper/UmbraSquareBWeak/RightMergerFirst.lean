import Cattrace.Paper.UmbraSquareBWeak.RightHalfOfScalarHead
import Cattrace.Paper.UmbraSquareBWeak.RightNormalForm
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.ShadowEvents.UpperSource
import Cattrace.Bicategory.Monoidal.ShadowIsomorphismUpper
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TriangleAdjunction
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.PenumbraFunctorsB
import Cattrace.Paper.PenumbraMapsB
import Cattrace.Paper.ShadowEitherSide
import Cattrace.Paper.UmbraSquareBWeak.DualTriangleFrames
import Cattrace.Paper.UmbraSquareBWeak.RightHalf
import Cattrace.Paper.UmbraSquareBWeak.RightHalfScalar

/-!
# The right column of `big_square_weak`, merger first: the merger square as a proposition

Two definitions (one of them a proposition, no proof here) and three theorems, proved, no `sorry` (typed and proved
by SHEAF G4 hand TR2, 2026-12-02).

## Notation

`B` is a weak symmetric monoidal bicategory, `I` its unit 0-cell; `d : TwoDualizableData A`
(`Cattrace.Bicategory.Monoidal.TwoDualizable`) with the events `E* = d.evDual`, `C* = d.coevDual`, the triangle `△_A = d.triangle` into
the zigzag 1-cell `T = d.T` (`Cattrace.Bicategory.Monoidal.Dualizable`), and `M N P : A ⟶ A`. `⟨−⟩`, `⟨⟨−⟩⟩`, `⟨⟨−⟩`, `⟨−⟩⟩` are `d.sh`,
`d.dsh`, `d.csh`, `d.esh` (`Cattrace.Paper.PenumbraFunctorsB`); `θ'` is `ShadowDatum.thetaUpper`
(`Cattrace.Bicategory.Monoidal.ShadowIsomorphismUpper`) at the upper datum `d.upperShadowDatum` (`Cattrace.Paper.ShadowEitherSide`),
whose triangle is `△°`.
`𝖯 = d.splitP`, `𝖯* = d.splitPStar`, `𝖰 = d.splitQ` (`Cattrace.Bicategory.Monoidal.DualTriangleCompare`), `ε_P` the counit of
`d.adjP : 𝖯 ⊣ 𝖯*` (`Cattrace.Bicategory.Monoidal.TriangleAdjunction`). From `Cattrace.Paper.UmbraSquareBWeak.RightHalf`: the
raw upper events `upperEvents d = (A*, E*, C*)`, the generalized source `G = genSource d f`, the events `genSourceEvents d f = (A*, G, C*)` with their
upper zigzag `Z°(G, C*)`, the scalar `⟨f⟩ = shWord d f`, `C_E = genSourceUnit d f : G ⟹ ⟨f⟩ ⊙ E*`, `pre° = kappaCshHeadUp`. From
`Cattrace.Paper.UmbraSquareBWeak.RightNormalForm`: `bigSqZigUpSplit`, `bigSqFrameScalarUp`, `bigSqMergeFrameUp`. From
`Cattrace.Bicategory.Monoidal.ScalarBox`: the scalar box `scalarBox s`, the extraction `scUp` of the scalar head of a source out of an
upper zigzag, and `scBoxUp`, which carries a scalar box between two boxes of an upper word out to the left end. `Γ°` is the raw upper
rotation `ShadowEventsUpper.gammaUpper` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Upper`).

## The cells and the proposition

* `bigSqMergeUp d f : Z°(G, C*) ⟹ scalarBox ⟨f⟩` — **the merger inside the upper zigzag box**: `bigSqZigUpSplit`, then `sourceFrameSquarePC d G`
  (`Cattrace.Paper.UmbraSquareBWeak.DualTriangleFrames`: behind the source frame, `△_A` is inserted after `𝖯*` and read as `𝖯 ⊙ 𝖰`, then
  `ε_P` is applied to `𝖯* ⊙ 𝖯`), then `bigSqFrameScalarUp`, which reads what is left as the scalar box of `⟨f⟩`.
* `RightMergerSquare d M N P` — the proposition
  `⟨⟨P ◁ Z°(C_E, C*) ▷ N⟩⟩ ; scUp ; (⟨M⟩ ◁ ⟨⟨P ◁ ((△°)⁻¹ ▷ N ; l_N)⟩⟩) = ⟨⟨P ◁ (bigSqMergeUp d M ▷ N)⟩⟩ ; scBoxUp E* C* ⟨M⟩ P N`
  between 2-cells out of `⟨⟨P ⊙ Z°(G, C*) ⊙ N⟩⟩`, `G = genSource d M`: carrying `C_E` into the zigzag box
  (`ShadowEventsUpper.shSourceMapTgt`, `Cattrace.Bicategory.Monoidal.ShadowEvents.UpperSource`), extracting the scalar and removing the
  triangle of the upper datum equals the merger inside the box followed by the extraction of the scalar box. The module states it and
  does not prove it; it is proved in a later module.

## The theorems

* `rightColumn_eq_mergerFirst` — given `hN3 : ShadowEventsUpper.ScalarHeadSquare (upperEvents d) (upperEvents d) (shWord d M) N P`
  (`Cattrace.Paper.UmbraSquareBWeak.RightHalfScalar`) and `hMerge : RightMergerSquare d M N P`, the right column
  `⟨⟨a⟩ ; κ_csh(M, N ⊙ P) ; (⟨M⟩ ◁ θ'_{N,P}) ; γ_T ; λ_esh(P ⊙ N, M) ; ⟨a⟩⟩` of `big_square_weak` equals
  `⟨⟨a⟩ ; ⟨⟨M ◁ ins △°⟩ ; pre° ; Γ°(G, C*; E*, C*; N, P) ; ⟨⟨P ◁ (bigSqMergeUp d M ▷ N)⟩⟩ ; scBoxUp ; γ_T ; λ_esh(P ⊙ N, M) ; ⟨a⟩⟩`:
  after the rotation the merger is made inside the zigzag box and the scalar box of `⟨M⟩` is carried out to the head. Proof:
  `rightColumn_eq_rawRotation_of_scalarHead` (`Cattrace.Paper.UmbraSquareBWeak.RightHalfOfScalarHead`), then `hMerge` under four
  prefixes and one suffix (`bigSq_replace_tail₄`).
* `bigSqMergeUp_eq_insert_mergeFrameUp` — `bigSqMergeUp d f = r⁻¹ ; (Z°(G, C*) ◁ △_A) ; bigSqMergeFrameUp d f`: the merger inside the box is
  the insertion of `△_A` behind the zigzag followed by the merger in the frame. Proof: the definitions unfolded, then bicategorical
  coherence (the tactic `bicategory`).
* `bigSq_replace_tail₄` (any category) — three composable arrows are replaced by two under four prefixes and one suffix; the
  associativity of `≫`.

## The class, the source, the consumers

Every statement binds `SymmetricMonoidalBicategoryWeak` except `bigSq_replace_tail₄`. No document states the square in this form. Its
content is the mirror of Figure 6.25 of Campbell–Ponto (`fig:dual_triangle_compare`): `sourceFrameOwn_eq_squarePC` of
`Cattrace.Paper.UmbraSquareBWeak.DualTriangleFrames`, which the proof of the square uses, rests on the landed
`TwoDualizableData.dualTriangleCompareMirror` (`Cattrace.Bicategory.Monoidal.DualTriangleCompareMirror`) whiskered by the source
frame. The left column has the same treatment (`LeftMergerSquare`, `leftColumn_eq_mergerFirst`,
`Cattrace.Paper.UmbraSquareBWeak.LeftNormalForm`). Consumer: `Cattrace.Paper.UmbraSquareBWeak.RightBridgeParts`
(`rightBridge_of_squares`).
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
/-- A formal step, in any category: three composable arrows replaced by two under four prefixes and one suffix
(`bigSq_replace_tail` with one more prefix, for the head cell `⟨⟨a⟩` of the right column). -/
theorem bigSq_replace_tail₄ {C : Type*} [Category C] {x₀ x₁ x₂ x₃ x₄ y₁ y₂ y₃ y' z : C}
    {a₀ : x₀ ⟶ x₁} {a₁ : x₁ ⟶ x₂} {a₂ : x₂ ⟶ x₃} {a₃ : x₃ ⟶ x₄} {p : x₄ ⟶ y₁} {q : y₁ ⟶ y₂} {r : y₂ ⟶ y₃}
    {u : x₄ ⟶ y'} {v : y' ⟶ y₃} {t : y₃ ⟶ z} (h : p ≫ q ≫ r = u ≫ v) :
    a₀ ≫ a₁ ≫ a₂ ≫ a₃ ≫ p ≫ q ≫ r ≫ t = a₀ ≫ a₁ ≫ a₂ ≫ a₃ ≫ u ≫ v ≫ t := by
  calc a₀ ≫ a₁ ≫ a₂ ≫ a₃ ≫ p ≫ q ≫ r ≫ t = a₀ ≫ a₁ ≫ a₂ ≫ a₃ ≫ (p ≫ q ≫ r) ≫ t := by simp only [Category.assoc]
    _ = a₀ ≫ a₁ ≫ a₂ ≫ a₃ ≫ (u ≫ v) ≫ t := by rw [h]
    _ = _ := by simp only [Category.assoc]

/-- **The merger inside the upper zigzag box**: `Z°(G, C*) ⟹ scalarBox ⟨f⟩`, `G = C₁ ⊙ X_f ⊙ b` — `△_A` inserted behind `P*`, then the
counit `ε_P` of `adj_P` on `P* ⊙ P` (`P_C` on `C* ⊙ C` with its through-strand; side (ii) of the mirror of Figure 6.25 in the source frame,
`sourceFrameSquarePC`), then the remaining frame read as the scalar box of `⟨f⟩`. The mirror of `bigSqMerge`. -/
def bigSqMergeUp (f : A ⟶ A) : (genSourceEvents d f).T ⟶ Cattrace.ScalarBox.scalarBox (X := A) (shWord d f) :=
  (bigSqZigUpSplit d (genSource d f)).hom ≫ sourceFrameSquarePC d (genSource d f) ≫ (bigSqFrameScalarUp d f).hom

/-- **The merger square of the right half** (a proposition; no proof here). In the upper shadow word `⟨⟨P ⊙ Z°(G, C*) ⊙ N⟩⟩`,
`G = C₁ ⊙ X_M ⊙ b`, `s = ⟨M⟩ = G ⊙ E`: carrying the column's `C_E : G ⟹ s ⊙ E*` into the zigzag box, extracting the scalar by `sc°` and
removing the triangle of the upper datum by `(△°)⁻¹ = (△*_A)⁻¹` equals the merger `△ ; ε_P` inside the zigzag box followed by the
extraction `scBoxUp` of the scalar box:
`⟨⟨P ◁ Z°(C_E, C*) ▷ N⟩⟩ ; sc° ; (s ◁ ⟨⟨P ◁ ((△°)⁻¹ ▷ N ; l_N)⟩⟩) = ⟨⟨P ◁ (bigSqMergeUp ▷ N)⟩⟩ ; scBoxUp`.
Proof in words (the mirror of the proof of `LeftMergerSquare`): (1) `sc° = ⟨⟨P ◁ (zigScalarUp ▷ N)⟩⟩ ; scBoxUp(P, T° ⊙ N)` up to associators,
by definition (`Cattrace.ScalarBox.scUp`); (2) `scBoxUp` is natural in the 2-cells of its second box (it is built from structure cells and
pseudonaturality cells at the scalar box), so the removal `T° ⊙ N ⟹ N` passes it and becomes `scalarBox s ◁ (△°)⁻¹` inside;
(3) the 2-cell `Z°(G, C*) ⟹ scalarBox s` so obtained — `U_A ⊗ C_E`, the tensorator at `(s, E*)`, the unit of `R ⊣ R•`, `(△*)⁻¹` on
`Q* ⊙ P* ≅ T*` — is `sourceFrameOwn d G` followed by `bigSqFrameScalarUp`: the two differ by splitting and re-merging
`U_A ⊗ (G ⊙ E)` with the tensorator (naturality and associativity of `tensorLeftComp`, the interchange law) and by the re-bracketing
`shWordIso` of the scalar and `bigSqTStarIso` of the upper zigzag (`△° = △*` followed by the associators of `B`); (4) `sourceFrameOwn d G` is
side (ii) "`△` then `ε_P`" by the mirror of Figure 6.25 in the source frame (`sourceFrameOwn_eq_squarePC`, proved). -/
def RightMergerSquare : Prop :=
  ShadowEventsUpper.shSourceMapTgt (genSourceEvents d M) (upperEvents d) (genSourceUnit d M) N P ≫
      (Cattrace.ScalarBox.scUp d.evDual d.coevDual d.evDual d.coevDual (shWord d M) P N).hom ≫
      d.sh.obj M ◁ d.dsh.map (P ◁ (d.upperShadowDatum.triangle.inv ▷ N ≫ (λ_ N).hom)) =
    d.dsh.map (P ◁ (bigSqMergeUp d M ▷ N)) ≫
      (Cattrace.ScalarBox.scBoxUp d.evDual d.coevDual (shWord d M) P N).hom

/-- **The right column of `big_square_weak`, merger first.** Given the scalar-head square (`ShadowEventsUpper.ScalarHeadSquare` at the genuine upper events
and the scalar `⟨M⟩`) and the merger square (`RightMergerSquare`):
`⟨⟨a⟩ ; κ_csh(M, N ⊙ P) ; (⟨M⟩ ◁ θ'_{N,P}) ; γ_T ; λ_esh(P ⊙ N, M) ; ⟨a⟩⟩ =
⟨⟨a⟩ ; ⟨⟨M ◁ ins △°⟩ ; pre° ; Γ°(G, C*; E*, C*; N, P) ; ⟨⟨P ◁ (△ ; ε_P) ▷ N⟩⟩ ; scBoxUp ; γ_T ; λ_esh(P ⊙ N, M) ; ⟨a⟩⟩`:
after the rotation the two events `C*₂ ; C₅` are merged inside the zigzag box, and the scalar `⟨M⟩` left in the gap is carried out to the
head. -/
theorem rightColumn_eq_mergerFirst
    (hN3 : ShadowEventsUpper.ScalarHeadSquare (upperEvents d) (upperEvents d) (shWord d M) N P)
    (hMerge : RightMergerSquare d M N P) :
    d.csh.map (α_ M N P).hom ≫ d.kappaCsh M (N ≫ P) ≫
        d.sh.obj M ◁ (ShadowDatum.thetaUpper d.upperShadowDatum d.upperShadowDatum N P).hom ≫
        (β_ (d.sh.obj M) (d.dsh.obj (P ≫ N))).hom ≫ d.lambdaEsh (P ≫ N) M ≫ d.esh.map (α_ P N M).hom =
      d.csh.map (α_ M N P).hom ≫
        d.csh.map (M ◁ (N ◁ ((λ_ P).inv ≫ d.upperShadowDatum.triangle.hom ▷ P))) ≫
        kappaCshHeadUp d M (N ≫ ((upperEvents d).T ≫ P)) ≫
        (ShadowEventsUpper.gammaUpper (genSourceEvents d M) (upperEvents d) N P).hom ≫
        d.dsh.map (P ◁ (bigSqMergeUp d M ▷ N)) ≫
        (Cattrace.ScalarBox.scBoxUp d.evDual d.coevDual (shWord d M) P N).hom ≫
        (β_ (d.sh.obj M) (d.dsh.obj (P ≫ N))).hom ≫ d.lambdaEsh (P ≫ N) M ≫ d.esh.map (α_ P N M).hom :=
  (d.rightColumn_eq_rawRotation_of_scalarHead M N P hN3).trans
    (bigSq_replace_tail₄
      (t := (β_ (d.sh.obj M) (d.dsh.obj (P ≫ N))).hom ≫ d.lambdaEsh (P ≫ N) M ≫ d.esh.map (α_ P N M).hom) hMerge)

/-- **The merger inside the box is the insertion of `△` followed by the merger in the frame**: for `G = C₁ ⊙ X_f ⊙ b`,
`bigSqMergeUp d f = r⁻¹ ; (Z°(G, C*) ◁ △_A) ; bigSqMergeFrameUp d f` as 2-cells `Z°(G, C*) ⟹ scalarBox ⟨f⟩` — the associators and unitors of
`B` only. The mirror of the same statement for the merger of the left column (a later module). -/
theorem bigSqMergeUp_eq_insert_mergeFrameUp (f : A ⟶ A) :
    bigSqMergeUp d f =
      (ρ_ ((genSourceEvents d f).T)).inv ≫ (genSourceEvents d f).T ◁ d.triangle.hom ≫ bigSqMergeFrameUp d f := by
  dsimp only [bigSqMergeUp, bigSqMergeFrameUp, sourceFrameSquarePC, bigSqZigUpSplit, sourceFrame, zigUpSourceFrame, ShadowEventsUpper.T,
    MonoidalBicategory.triangleOneCellDual]
  simp only [splitLeftIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeft_comp]
  bicategory

end

end TwoDualizableData

end Cattrace
