import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.TriangleAdjunction
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.PenumbraFunctorsB
import Cattrace.Paper.PenumbraMapsB
import Cattrace.Paper.UmbraSquareBWeak.DualTriangleFrames
import Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgree
import Cattrace.Paper.UmbraSquareBWeak.RightHalf
import Cattrace.Paper.UmbraSquareBWeak.RightNormalForm
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement

/-!
# The propositions of the chase that proves the two normal forms equal

A statement module (typed by SHEAF G4 hand IN2, 2026-12-02): one definition and five propositions, nothing proved, no `sorry`. A 0-cell
`A` of a weak symmetric monoidal bicategory with data `d : TwoDualizableData A` and 1-cells `M N P : A ⟶ A`; the module is typed over
`[SymmetricMonoidalBicategoryWeak B]`. Each proposition is an equation between cells of
`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells` (whose notation is used here) and the cells of the two normal forms
`leftNormalForm` (`Cattrace.Paper.UmbraSquareBWeak.LeftNormalForm`) and `rightNormalForm`
(`Cattrace.Paper.UmbraSquareBWeak.RightNormalForm`). From the five propositions a later module of the route derives
`NormalFormsAgree` (`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgree`), the equality of the two normal forms of the two sides of
`big_square_weak`.

* `LeftSecondMerger d M N P : Prop` — the last three cells of the left normal form are the scalar box carried past `M`, re-opened as
  a zigzag box behind `N ⊙ M`, and the cell `Ω_L`:
  `(Cattrace.ScalarBox.scBox C E (E* ⊙ F_P) N M).hom ≫ γ_T ≫ λ_esh(P, N ⊙ M) =
  ⟨N ◁ (Cattrace.ScalarBox.scalarBoxNat M (E* ⊙ F_P)).hom⟩ ≫ ⟨N ◁ (M ◁ bigSqOpenLo d P)⟩ ≫ bigSqOmegaL d M N P`,
  2-cells `⟨N ⊙ ([E* ⊙ F_P] ⊙ M)⟩ ⟶ ⟨P ⊙ (N ⊙ M)⟩⟩`.
* `SaddleExchange d M P : Prop := bigSqXiAB d P M ≫ (bigSqCurl' d P M).hom = (bigSqCurl d P M).hom ≫ bigSqXiBA d P M` — an identity of
  2-cells `Z(C, F_P) ⊙ M ⟶ Z°(E*, X_M ⊙ b ⊙ E) ⊙ P` in the boxes `P`, `M` only (no `N`, no rotation): closing the loop of `P`, carrying its
  scalar past `M`, re-opening it behind `M` and converting the curl is converting the curl, closing the loop of `M`, carrying its
  scalar back past `P` and re-opening it in front of `P`. The scalar box crosses the strand once on each side: through `u_A` on the
  left (`bigSqBoxSwap` in `bigSqOpenLo`), through `ζ_A` on the right (`bigSqBoxSwapZeta` in `bigSqOpenUp`).
* `bigSqMidBox d M N P : (N ⊙ T*) ⊙ (Z(C, F_P) ⊙ M) ⟶ N ⊙ (Z(E* ⊙ b′, b′ ⊙ C*) ⊙ (P ⊙ Z°(G_M, C*)))` — a definition: an associator,
  `bigSqTStarIso d` and `ζ(E*, C*)` on `T*`, and `bigSqCurl d P M` behind them.
* `FramesAgreeSrc d M N P : Prop` — the frames agree at the source:
  `pre ≫ (ShadowEvents.gammaLower (genSinkEvents d P) (lowerEvents d) M (N ⊙ T*)).hom ≫ ⟨bigSqMidBox d M N P⟩ ≫
  (bigSqTransfer d N C* (P ⊙ Z°(G_M, C*))).hom =
  ⟨⟨bigSqSrcCompare d M N P⟩ ≫ pre° ≫ (ShadowEventsUpper.gammaUpper (genSourceEvents d M) (upperEvents d) (T ⊙ N) P).hom ≫ (bigSqNuTgt d M N P).hom`,
  with `pre = kappaCshHead d (M ⊙ T ⊙ N ⊙ T*) P` and `pre° = kappaCshHeadUp d M ((T ⊙ N) ⊙ (T° ⊙ P))`: the head and the lower rotation
  of the left normal form, the box 2-cell and the transfer, against the re-bracketing, the head and the upper rotation of the right
  normal form and the target conversion. No triangle 2-cell occurs on either side.
* `RightPullback d M N P : Prop` — the right column pulled back to the left frame: the last four cells of the right normal form
  (`bigSqMergeFrameUp d M` inside the word, `Cattrace.ScalarBox.scBoxUp`, `γ_T`, `λ_esh(P ⊙ N, M)`) behind
  `(bigSqTransfer d N C* (P ⊙ Z°(G_M, C*))).hom ≫ (bigSqNuTgt d M N P).inv` equal
  `⟨N ◁ bigSqRho d M P⟩ ≫ (bigSqTransfer d N (lambdaEshRest d M) P).hom ≫ bigSqRemTail d M N P`.
* `TargetPassengers d M N P : Prop :=
  ⟨N ◁ (bigSqCurlBr d P M).hom⟩ ≫ (bigSqTransfer d N (lambdaEshRest d M) P).hom ≫ bigSqRemTail d M N P ≫ ⟨a_{P,N,M}⟩⟩ = bigSqOmegaL d M N P`,
  2-cells `⟨N ⊙ (M ⊙ Z(bigSqSrcLo d P, E))⟩ ⟶ ⟨P ⊙ (N ⊙ M)⟩⟩`.

The rotations are the raw rearrangements on events, `ShadowEvents.gammaLower` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`) and
`ShadowEventsUpper.gammaUpper` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Upper`); `bigSqSrcCompare` is the re-bracketing of
`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgree`.

**Source.** No document states it. The five equations are the steps of the chase of the direct route for the weak big
square that proves the two normal forms equal.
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

/-- **The left second merger as a 2-cell of boxes** (a proposition, NOT proved here). After the
merger A the left normal form ends with three cells: the scalar box of `⟨⟨P⟩⟩` leaves the word (`scBox`), the symmetry `γ_T`,
`λ_esh(P, N ⊙ M)`. The statement: this is the scalar box carried past `M` (`cross_M`), re-opened as the zigzag box `Z(E* b′ X_P, E)`
behind `N ⊙ M` (`openLo`: the second merger `P_C` on `C*₂ C₅` as a 2-cell of BOXES), followed by the isomorphism `Ω_L`:
`scBox ; γ_T ; λ_esh(P, N ⊙ M) = ⟨N ◁ cross_M⟩ ; ⟨N ◁ (M ◁ openLo(P))⟩ ; Ω_L`,
2-cells `⟨N ⊙ ([⟨⟨P⟩⟩] ⊙ M)⟩ ⟶ ⟨P ⊙ (N ⊙ M)⟩⟩`. -/
def LeftSecondMerger : Prop :=
  (Cattrace.ScalarBox.scBox d.coev d.ev (d.evDual ≫ genSink d P) N M).hom ≫
      (β_ (d.sh.obj (N ≫ M)) (d.dsh.obj P)).hom ≫ d.lambdaEsh P (N ≫ M) =
    d.sh.map (N ◁ (Cattrace.ScalarBox.scalarBoxNat M (d.evDual ≫ genSink d P)).hom) ≫
      d.sh.map (N ◁ (M ◁ bigSqOpenLo d P)) ≫ bigSqOmegaL d M N P

/-- **The saddle exchange** (a proposition, NOT proved here). An
identity of 2-cells of `B(A, A)` in the boxes `P`, `M` only (no `N`, no rotation):
`xiAB ; curl′ = curl ; xiBA : Z(C, F_P) ⊙ M ⟹ Z°(E*, X_M b E) ⊙ P` —
"close the loop of `P`, carry its scalar past `M`, re-open it behind `M`, then convert the curl" equals "convert the curl, close the loop
of `M`, carry its scalar back past `P`, re-open it in front of `P`".
The scalar box crosses the strand once on each side:
on the left through `u_A` (`bigSqBoxSwap` in `bigSqOpenLo`), on the right through `ζ_A` (`bigSqBoxSwapZeta` in `bigSqOpenUp`). -/
def SaddleExchange : Prop :=
  bigSqXiAB d P M ≫ (bigSqCurl' d P M).hom = (bigSqCurl d P M).hom ≫ bigSqXiBA d P M

/-- The 2-cell of boxes of the proposition `FramesAgreeSrc`:
`(N ⊙ T*) ⊙ (Z(C, F_P) ⊙ M) ⟹ N ⊙ (Z(E* b′, b′ C*) ⊙ (P ⊙ Z°(G_M, C*)))` — the re-bracketing, the
upper zigzag `T*` read braided (`T* ≅ Z°(E*, C*)`, then `ζ(E*, C*)`), and `curl` behind it. Triangle-free. -/
def bigSqMidBox :
    (N ≫ d.TStar) ≫ ((genSinkEvents d P).T ≫ M) ⟶ N ≫ ((upperEvents d).braided.T ≫ (P ≫ (genSourceEvents d M).T)) :=
  (α_ N d.TStar ((genSinkEvents d P).T ≫ M)).hom ≫
    N ◁ (((bigSqTStarIso d).hom ≫ (upperEvents d).zigzagIso.hom) ▷ ((genSinkEvents d P).T ≫ M) ≫
      (upperEvents d).braided.T ◁ (bigSqCurl d P M).hom)

/-- **The frames agree at the source** (a proposition, NOT proved here). On the nine-event loop:
`pre ; Γ(C, F_P; C, E; M, N ⊙ T*) ; ⟨N ◁ (ζ(E*, C*) ▷ 𝕪 ; Z(E* b′, b′ C*) ◁ curl)⟩ ; 𝒳(C*; 𝕪°)`
`  = ⟨⟨re-bracketing⟩ ; pre° ; Γ°(G_M, C*; E*, C*; T ⊙ N, P) ; nuOpen`,
2-cells `⟨⟨(M ⊙ (T ⊙ (N ⊙ T*))) ⊙ P⟩ ⟶ Sh_{(E* b′, b′ C*)}((P ⊙ Z°(G_M, C*)) ⊙ (T ⊙ N))`, with `𝕪 = Z(C, F_P) ⊙ M`, `𝕪° = P ⊙ Z°(G_M, C*)`,
`𝒳(C*; 𝕪°) = Γ(C, E; E* b′, b′ C*; N, 𝕪°)`. The left side: the left column's `pre` and lower rotation, the box 2-cell `bigSqMidBox`,
the transfer. The right side: the right column's `pre°` and upper rotation, then the target conversion `bigSqNuTgt` (re-bracketing and
`nuOpen` ALONE). No triangle 2-cell occurs on either side. -/
def FramesAgreeSrc : Prop :=
  kappaCshHead d (M ≫ ((lowerEvents d).T ≫ (N ≫ d.TStar))) P ≫
      (ShadowEvents.gammaLower (genSinkEvents d P) (lowerEvents d) M (N ≫ d.TStar)).hom ≫
      d.sh.map (bigSqMidBox d M N P) ≫
      (bigSqTransfer d N d.coevDual (P ≫ (genSourceEvents d M).T)).hom =
    d.csh.map (bigSqSrcCompare d M N P) ≫ kappaCshHeadUp d M ((d.T ≫ N) ≫ ((upperEvents d).T ≫ P)) ≫
      (ShadowEventsUpper.gammaUpper (genSourceEvents d M) (upperEvents d) (d.T ≫ N) P).hom ≫ (bigSqNuTgt d M N P).hom

/-- **The right column pulled back to the left frame** (a proposition, NOT proved here).
The tail `[R3] ; [R4] ; [R5] ; [R6]` of the right normal form (merger B in the frame, `scBoxUp`, `γ_T`,
`λ_esh(P ⊙ N, M)`), read behind the transfer at the sink `C*` and the box `𝕪° = P ⊙ Z°(G_M, C*)`, is the 2-cell of boxes `ρ` in front of
the transfer at the sink `X_M b E` and the box `P`:
`𝒳(C*; 𝕪°) ; nuOpen⁻¹ ; [R3] ; [R4] ; [R5] ; [R6] = ⟨N ◁ ρ⟩ ; 𝒳(X_M b E; P) ; rem △ ; nuClose ; seam`,
2-cells `⟨N ⊙ (Z(E* b′, b′ C*) ⊙ (P ⊙ Z°(G_M, C*)))⟩ ⟶ ⟨(P ⊙ N) ⊙ M⟩⟩`. -/
def RightPullback : Prop :=
  (bigSqTransfer d N d.coevDual (P ≫ (genSourceEvents d M).T)).hom ≫ (bigSqNuTgt d M N P).inv ≫
      d.dsh.map (P ◁ ((α_ (genSourceEvents d M).T d.T N).inv ≫ bigSqMergeFrameUp d M ▷ N)) ≫
      (Cattrace.ScalarBox.scBoxUp d.evDual d.coevDual (shWord d M) P N).hom ≫
      (β_ (d.sh.obj M) (d.dsh.obj (P ≫ N))).hom ≫ d.lambdaEsh (P ≫ N) M =
    d.sh.map (N ◁ bigSqRho d M P) ≫ (bigSqTransfer d N (lambdaEshRest d M) P).hom ≫ bigSqRemTail d M N P

/-- **The target passengers** (a proposition, NOT proved here). Both sides are the closure
change `(C, E) → (E* b′, E)` of the two-pair necklace:
`⟨N ◁ curl′_br⟩ ; 𝒳(X_M b E; P) ; rem △ ; nuClose ; seam ; ⟨a_{P,N,M}⟩⟩ = Ω_L`,
2-cells `⟨N ⊙ (M ⊙ Z(E* b′ X_P, E))⟩ ⟶ ⟨P ⊙ (N ⊙ M)⟩⟩`. -/
def TargetPassengers : Prop :=
  d.sh.map (N ◁ (bigSqCurlBr d P M).hom) ≫ (bigSqTransfer d N (lambdaEshRest d M) P).hom ≫ bigSqRemTail d M N P ≫
      d.esh.map (α_ P N M).hom =
    bigSqOmegaL d M N P

end

end TwoDualizableData

end Cattrace
