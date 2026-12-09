import Cattrace.Paper.UmbraSquareBWeak.RightHalf
import Cattrace.Paper.UmbraSquareBWeak.DualTriangleFrames
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.DualTriangleCompare
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TriangleAdjunction
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.PenumbraFunctorsB
import Cattrace.Paper.PenumbraMapsB

/-!
# The right normal form: the merger in the frame of the upper rotation

Seven definitions, no theorem, no hypothesis, no `sorry` (typed by SHEAF G4 hand TR2, 2026-12-02). Every cell is a composite of
defined cells; the triangle 2-cells `d.triangle` and `d.triangleStar` (`Cattrace.Bicategory.Monoidal.TriangleStar`) of the datum are
named in none of the seven.

## Notation

`B` is a weak symmetric monoidal bicategory, `I` its unit 0-cell, `U_X` an identity 1-cell, `R_A`, `R•_A` the right unitor and its
adjoint inverse; `d : TwoDualizableData A` (`Cattrace.Bicategory.Monoidal.TwoDualizable`) with the events `C`, `E`, `E* = d.evDual`,
`C* = d.coevDual`, and `M N P : A ⟶ A`. `⟨−⟩`, `⟨⟨−⟩⟩`, `⟨⟨−⟩`, `⟨−⟩⟩` are `d.sh`, `d.dsh`, `d.csh`, `d.esh`
(`Cattrace.Paper.PenumbraFunctorsB`). `T = d.T` is the zigzag 1-cell of the datum (`Cattrace.Bicategory.Monoidal.Dualizable`) and
`T* = d.TStar` its right dual (`Cattrace.Bicategory.Monoidal.TriangleAdjunction`); `𝖯 = d.splitP`, `𝖯* = d.splitPStar`,
`𝖰 = d.splitQ = (U_A ⊗ E) ⊙ R_A` (`Cattrace.Bicategory.Monoidal.DualTriangleCompare`) with `d.splitLeftIso : 𝖯 ⊙ 𝖰 ≅ T` and the
adjunction `d.adjP : 𝖯 ⊣ 𝖯*`, counit
`ε_P` (`Cattrace.Bicategory.Monoidal.TriangleAdjunction`). From `Cattrace.Paper.UmbraSquareBWeak.RightHalf`: the raw upper events
`upperEvents d = (A*, E*, C*)` with their zigzag `Z° = (upperEvents d).T`, the generalized source `G = genSource d f : I ⟶ A* ⊗ A`, the events
`genSourceEvents d f = (A*, G, C*)`, the scalar `⟨f⟩ = shWord d f`, the cell `pre° = kappaCshHeadUp`; `Γ° = ShadowEventsUpper.gammaUpper`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.Upper`) is the raw upper rotation. From
`Cattrace.Paper.UmbraSquareBWeak.DualTriangleFrames`: the source frame `sourceFrame d G = R•_A ⊙ (U_A ⊗ G)` and `zigUpSourceFrame d G`, the frame
followed by `𝖯*`. From `Cattrace.Bicategory.Monoidal.ScalarBox`: the scalar box `scalarBox s = R•_X ⊙ (U_X ⊗ s) ⊙ R_X` of a scalar
`s : I ⟶ I` and `scBoxUp`, which carries a scalar box standing between two boxes of an upper word out to the left end of the word.

## The cells

* `bigSqZigUpSplit d G : Z°(G, C*) ≅ zigUpSourceFrame d G` — the upper zigzag at a generalized source in the frame `(R•_A ⊙ (U_A ⊗ G)) ⊙ 𝖯*`; one
  associator.
* `bigSqFrameScalarUpG d G : (R•_A ⊙ (U_A ⊗ G)) ⊙ 𝖰 ≅ scalarBox (G ⊙ E)` — two associators and the tensorator `tensorLeftComp A G E`
  of `U_A ⊗ −`.
* `shWordIso d f : (genSource d f) ⊙ E ≅ ⟨f⟩` — two associators.
* `bigSqFrameScalarUp d f : (R•_A ⊙ (U_A ⊗ G)) ⊙ 𝖰 ≅ scalarBox ⟨f⟩` at `G = genSource d f` — `bigSqFrameScalarUpG`, then `shWordIso` under
  `U_A ⊗ −`.
* `bigSqMergeFrameUp d f : Z°(G, C*) ⊙ T ⟹ scalarBox ⟨f⟩` — **the merger in the frame**: the box is re-bracketed to
  `(R•_A ⊙ (U_A ⊗ G)) ⊙ ((𝖯* ⊙ 𝖯) ⊙ 𝖰)` by `bigSqZigUpSplit`, the inverse of `d.splitLeftIso` and two associators; the counit `ε_P` is
  applied to `𝖯* ⊙ 𝖯`; a left unitor; then `bigSqFrameScalarUp`.
* `bigSqTStarIso d : T* ≅ Z°` — the two bracketings of the upper zigzag of the datum (Mathlib's `bicategoricalIso`: associators only).
* `rightNormalForm d M N P : ⟨⟨M ⊙ ((T ⊙ N) ⊙ (Z° ⊙ P))⟩ ⟹ ⟨(P ⊙ N) ⊙ M⟩⟩` — **the right normal form**, six cells in this order:
  1. `pre°` at `(M, (T ⊙ N) ⊙ (Z° ⊙ P))`, into the upper word with the source `G = genSource d M`;
  2. the raw upper rotation `Γ°(G, C*; E*, C*; T ⊙ N, P)`, into `⟨⟨P ⊙ (Z°(G, C*) ⊙ (T ⊙ N))⟩⟩`;
  3. `⟨⟨P ◁ (a⁻¹ ; bigSqMergeFrameUp d M ▷ N)⟩⟩`: the merger in the frame, inside the word;
  4. `scBoxUp E* C* ⟨M⟩ P N`: the scalar box of `⟨M⟩` leaves the word to the left, into `⟨M⟩ ⊙ ⟨⟨P ⊙ N⟩⟩`;
  5. the symmetry `β_` of `B(I, I)`;
  6. `λ_esh(P ⊙ N, M) = d.lambdaEsh (P ≫ N) M` (`Cattrace.Paper.PenumbraMapsB`).
  The closing associator `⟨a_{P,N,M}⟩⟩` of the right column of `big_square_weak` is not part of it.

## The class, the source, the consumers

Every definition is typed over `SymmetricMonoidalBicategoryWeak`. No document states the normal form. It is one side of the
proposition `NormalFormsAgree` of `Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgree`, which compares it with `leftNormalForm`
(`Cattrace.Paper.UmbraSquareBWeak.LeftNormalForm`), and it is the form to which the proposition `RightBridge` of the same module
brings the right column of `big_square_weak`. Consumers: `Cattrace.Paper.UmbraSquareBWeak.RightMergerFirst`
(`bigSqMergeUp_eq_insert_mergeFrameUp`: the merger inside the zigzag box is the insertion of the triangle followed by the merger in the
frame) and `Cattrace.Paper.UmbraSquareBWeak.RightBridgeParts` (`rightBridge_of_squares`).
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

/-- The upper zigzag 1-cell at a generalized source `G : I ⟶ A* ⊗ A`, in the frame of the mirror of Figure 6.25:
`Z°(G, C*) ≅ (R•_A ⊙ (U_A ⊗ G)) ⊙ P*` with `P* = d.splitPStar` (`zigUpSourceFrame d G`). One associator of `B`. -/
def bigSqZigUpSplit (G : unitObj B ⟶ d.dual ⊗ A) :
    MonoidalBicategory.triangleOneCellDual (A := d.dual) (A' := A) G d.coevDual ≅ zigUpSourceFrame d G :=
  (α_ (runitInv A) (𝟙 A ⊗ₘ G) (assocInv A d.dual A ≫ ((d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A))).symm

/-- What the merger leaves of the frame is a scalar box: `(R•_A ⊙ (U_A ⊗ G)) ⊙ Q ≅ R•_A ⊙ (U_A ⊗ (G ⊙ E)) ⊙ R_A`
(`Q = d.splitQ = (U_A ⊗ E) ⊙ R_A`): two associators of `B` and the tensorator of `U_A ⊗ −` at `(G, E)`. The mirror of
`bigSqFrameScalar`. -/
def bigSqFrameScalarUpG (G : unitObj B ⟶ d.dual ⊗ A) :
    sourceFrame d G ≫ d.splitQ ≅ Cattrace.ScalarBox.scalarBox (X := A) (G ≫ d.ev) :=
  α_ (runitInv A) (𝟙 A ⊗ₘ G) ((𝟙 A ⊗ₘ d.ev) ≫ runit A) ≪≫
    whiskerLeftIso (runitInv A)
      ((α_ (𝟙 A ⊗ₘ G) (𝟙 A ⊗ₘ d.ev) (runit A)).symm ≪≫ whiskerRightIso (tensorLeftComp A G d.ev) (runit A))

/-- The scalar `⟨f⟩` read from the generalized source: `G ⊙ E = (C₁ ⊙ X_f ⊙ b) ⊙ E ≅ C₁ ⊙ X_f ⊙ b ⊙ E = ⟨f⟩` (two associators of `B`). -/
def shWordIso (f : A ⟶ A) : genSource d f ≫ d.ev ≅ shWord d f :=
  α_ d.coev ((f ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual) d.ev ≪≫
    whiskerLeftIso d.coev (α_ (f ⊗ₘ 𝟙 d.dual) (braid A d.dual) d.ev)

/-- The frame left by the merger at the generalized source `G = C₁ ⊙ X_f ⊙ b`, as the scalar box of `⟨f⟩`:
`(R•_A ⊙ (U_A ⊗ G)) ⊙ Q ≅ scalarBox ⟨f⟩` (`bigSqFrameScalarUpG`, then the re-bracketing `shWordIso` under `U_A ⊗ −`). -/
def bigSqFrameScalarUp (f : A ⟶ A) :
    sourceFrame d (genSource d f) ≫ d.splitQ ≅ Cattrace.ScalarBox.scalarBox (X := A) (shWord d f) :=
  bigSqFrameScalarUpG d (genSource d f) ≪≫
    whiskerLeftIso (runitInv A)
      (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A)) (shWordIso d f))) (runit A))

/-- **The merger in the frame of the upper rotation at `(T ⊙ N, P)`**: `Z°(G, C*₂) ⊙ T_A ⟹ scalarBox ⟨f⟩`, `G = C₁ ⊙ X_f ⊙ b`. The box
`Z°(G, C*₂) ⊙ T_A` is `(R• ⊙ (U_A ⊗ G)) ⊙ (P* ⊙ P) ⊙ Q` by `bigSqZigUpSplit`, `d.splitLeftIso` and associators (the frame of
`dualTriangleCompareMirror` holds `P* ⊙ P` literally); the counit `ε_P` of `adj_P` (`C*₂ ; C₅` with the through-strand) is applied, and
the rest is the scalar box (`bigSqFrameScalarUp`). The mirror of `bigSqMergeFrame`. -/
def bigSqMergeFrameUp (f : A ⟶ A) :
    (genSourceEvents d f).T ≫ d.T ⟶ Cattrace.ScalarBox.scalarBox (X := A) (shWord d f) :=
  (whiskerRightIso (bigSqZigUpSplit d (genSource d f)) d.T ≪≫
      whiskerLeftIso (zigUpSourceFrame d (genSource d f)) d.splitLeftIso.symm ≪≫
      α_ (sourceFrame d (genSource d f)) d.splitPStar (d.splitP ≫ d.splitQ) ≪≫
      whiskerLeftIso (sourceFrame d (genSource d f)) (α_ d.splitPStar d.splitP d.splitQ).symm).hom ≫
    sourceFrame d (genSource d f) ◁ (d.adjP.counit ▷ d.splitQ) ≫
    sourceFrame d (genSource d f) ◁ (λ_ d.splitQ).hom ≫
    (bigSqFrameScalarUp d f).hom

/-- The upper zigzag of the datum in its two bracketings: `d.TStar` (bracketed from the left, the target of `△*_A = d.triangleStar`) and
`(upperEvents d).T = Z°(E*, C*)` (bracketed from the right, the inner zigzag of the upper rotation) — the associators of `B` (the cell inside
`d.upperShadowDatum.triangle = d.triangleStarIso ≪≫ bicategoricalIso …`). For the re-bracketing between the sources of the two normal forms. -/
def bigSqTStarIso : d.TStar ≅ (upperEvents d).T :=
  bicategoricalIso d.TStar (MonoidalBicategory.triangleOneCellDual d.evDual d.coevDual)

/-- **THE RIGHT NORMAL FORM** (one side of the proposition `NormalFormsAgree`), a 2-cell
`⟨⟨M ⊙ ((T ⊙ N) ⊙ (T° ⊙ P))⟩ ⟶ ⟨(P ⊙ N) ⊙ M⟩⟩` out of the nine-event loop `C₁ M [C₅ E₆] N [E*₈ C*₇] P C*₂`:
`pre°` (`[H1] ; [H3]` of `κ_csh`: the tensorator and `ν⁻¹` at the gap `M | T N`, into the upper word `sh°_{(G, C*₂)}((T ⊙ N) ⊙ T° ⊙ P)`,
`G = C₁ ⊙ X_M ⊙ b`); the raw upper rotation `Γ°(G, C*₂; E*₈, C*₇; T ⊙ N, P)`; the merger `ε[C*₂ C₅]` in the frame `Z°(G, C*₂) ⊙ T`
(`bigSqMergeFrameUp`); the extraction of the scalar box of `⟨M⟩` to the head (`Cattrace.ScalarBox.scBoxUp`); the symmetry `γ_T` of `T = B(I, I)`;
`λ_esh(P ⊙ N, M)` (which merges `C*₇ ; C₁` and closes the seam). The closing `⟨a_{P,N,M}⟩⟩` of the right column is not included. -/
def rightNormalForm : d.csh.obj (M ≫ ((d.T ≫ N) ≫ ((upperEvents d).T ≫ P))) ⟶ d.esh.obj ((P ≫ N) ≫ M) :=
  kappaCshHeadUp d M ((d.T ≫ N) ≫ ((upperEvents d).T ≫ P)) ≫
    (ShadowEventsUpper.gammaUpper (genSourceEvents d M) (upperEvents d) (d.T ≫ N) P).hom ≫
    d.dsh.map (P ◁ ((α_ (genSourceEvents d M).T d.T N).inv ≫ bigSqMergeFrameUp d M ▷ N)) ≫
    (Cattrace.ScalarBox.scBoxUp d.evDual d.coevDual (shWord d M) P N).hom ≫
    (β_ (d.sh.obj M) (d.dsh.obj (P ≫ N))).hom ≫ d.lambdaEsh (P ≫ N) M

end

end TwoDualizableData

end Cattrace
