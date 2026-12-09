import Cattrace.Bicategory.Monoidal.DualTriangleCompare
import Cattrace.Bicategory.Monoidal.DualTriangleCompareMirror
import Cattrace.Paper.PenumbraMapsB
import Cattrace.Paper.UmbraSquareBWeak.Theta
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TriangleAdjunction
import Cattrace.Bicategory.Monoidal.TriangleStar
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The saddle exchange: the two dual-triangle cells, their interchange, and the exchange as a proposition over given cells

Definitions, one theorem, one structure and one proposition (typed and proved by SHEAF G4 hand RD, 2026-12-02), binding
`SymmetricMonoidalBicategoryWeak`, for `d : TwoDualizableData A` (`Cattrace.Bicategory.Monoidal.TwoDualizable`). Notation:
`A* = d.dual`, `C = d.coev`, `E = d.ev`, `E* = d.evDual`, `C* = d.coevDual`, `b`, `b′` the braidings of `A` and `A*`,
`X_f = f ⊗ U_{A*}`; `𝖯 = d.splitP`, `𝖯* = d.splitPStar`, `𝖰 = d.splitQ`, `𝖰* = d.splitQStar` are the 1-cells of
`Cattrace.Bicategory.Monoidal.DualTriangleCompare`; `△_A` is the triangle 2-isomorphism of `d`, `△*_A = d.triangleStar`
(`Cattrace.Bicategory.Monoidal.TriangleStar`), `ε_P = d.adjP.counit` (`Cattrace.Bicategory.Monoidal.TriangleAdjunction`). The
declaration docstrings write (SX) for the saddle exchange, the proposition `SaddleExchange` below.

* `delta d : 𝖯 ⟶ 𝖰*` — `△*_A` (through `d.splitRightIso`), then `ε_P`; `deltaO d : 𝖯* ⟶ 𝖰` — `△_A` (through `d.splitLeftIso`), then
  `ε_P`. The first is the composite on the left side of `dualTriangleCompare`
  (`Cattrace.Bicategory.Monoidal.DualTriangleCompare`), the second the one on the right side of `dualTriangleCompareMirror`
  (`Cattrace.Bicategory.Monoidal.DualTriangleCompareMirror`).
* `delta_deltaO_interchange 𝔟` — **the interchange**: for every 1-cell `𝔟` of `A ⊗ (A* ⊗ A)`, on `𝖯 ≫ (𝔟 ≫ 𝖯*)` the cell `delta d` at the head and
  the cell `deltaO d` at the tail commute (`whisker_exchange`).
* `sBox s : A ⟶ A` — the scalar box `R•_A ≫ ((U_A ⊗ s) ≫ R_A)` of a scalar `s : I ⟶ I`.
* `Fsink g = b′ ≫ (X_g ≫ C*)`, `Gsrc f = C ≫ (X_f ≫ b)`, `GsrcLo g = E* ≫ (b′ ≫ X_g)`, `FsinkUp f = X_f ≫ (b ≫ E)` — generalized
  sinks and sources; `zigLo F = 𝖯 ≫ ((U_A ⊗ F) ≫ R_A)`, `zigUp G = (R•_A ≫ (U_A ⊗ G)) ≫ 𝖯*` — the lower zigzag at a sink `F` and the
  upper zigzag at a source `G`.
* `closeLoFr F : zigLo F ⟶ 𝖰* ≫ ((U_A ⊗ F) ≫ R_A)` — `delta d` whiskered by the sink tail; `closeUpFr G : zigUp G ⟶
  (R•_A ≫ (U_A ⊗ G)) ≫ 𝖰` — `deltaO d` whiskered by the source head. The declaration docstrings call them the mergers A and B in
  frame form.
* `Cells d P M` — a structure of eight fields, 2-cells and 2-isomorphisms, as DATA, for 1-cells `P M : A ⟶ A`: `closeLo`, `closeUp` (from
  the two zigzags into scalar boxes), `crossM`, `crossP` (a scalar box passes `M`, resp. `P`), `openLo`, `openUp` (from the scalar
  boxes into zigzag 1-cells), `curl`, `curl'` (the two zigzags past `M` and `P`). No cell of the structure is constructed here.
* `SaddleExchange k : Prop` — for given cells `k : Cells d P M`:
  `(k.closeLo ▷ M ≫ k.crossM.hom ≫ M ◁ k.openLo) ≫ k.curl'.hom = k.curl.hom ≫ (P ◁ k.closeUp ≫ k.crossP.inv ≫ k.openUp ▷ P)`.
  A proposition; no proof here.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

namespace TwoDualizableData

namespace SaddleFrame

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B} (d : TwoDualizableData A)

/-- `δ : 𝖯 ⟹ 𝖰*`, "`△*_A` then `ε_P`" (the left side of `dualTriangleCompare`; equal to "`C_E` then `△_A⁻¹`" by that theorem). -/
def delta : d.splitP ⟶ d.splitQStar :=
  (λ_ d.splitP).inv ≫ (d.triangleStar ≫ d.splitRightIso.inv) ▷ d.splitP ≫
    (α_ d.splitQStar d.splitPStar d.splitP).hom ≫ d.splitQStar ◁ d.adjP.counit ≫ (ρ_ d.splitQStar).hom

/-- `δ° : 𝖯* ⟹ 𝖰`, "`△_A` then `ε_P`" (the right side of `dualTriangleCompareMirror`; equal to "`C_E` then `(△*_A)⁻¹`" by that theorem). -/
def deltaO : d.splitPStar ⟶ d.splitQ :=
  (ρ_ d.splitPStar).inv ≫ d.splitPStar ◁ (d.triangle.hom ≫ d.splitLeftIso.inv) ≫
    (α_ d.splitPStar d.splitP d.splitQ).inv ≫ d.adjP.counit ▷ d.splitQ ≫ (λ_ d.splitQ).hom

/-- **The interchange frame of (SX)**: for every `𝔟`, on `𝖯 ⊙ (𝔟 ⊙ 𝖯*)` the merger at the cup half and the merger at the cap half commute. -/
theorem delta_deltaO_interchange (𝔟 : A ⊗ (d.dual ⊗ A) ⟶ A ⊗ (d.dual ⊗ A)) :
    delta d ▷ (𝔟 ≫ d.splitPStar) ≫ d.splitQStar ◁ (𝔟 ◁ deltaO d) =
      d.splitP ◁ (𝔟 ◁ deltaO d) ≫ delta d ▷ (𝔟 ≫ d.splitQ) :=
  (whisker_exchange (delta d) (𝔟 ◁ deltaO d)).symm

/-- The scalar box `[s] = R• ⊙ (U_A ⊗ s) ⊙ R` (the text of `Cattrace.ScalarBox.scalarBox`). -/
abbrev sBox (s : unitObj B ⟶ unitObj B) : A ⟶ A := runitInv A ≫ ((𝟙 A ⊗ₘ s) ≫ runit A)

/-- `F_g = b′ ⊙ X_g ⊙ C*` (the text of `kappaCshSink` and of `genSink`). -/
abbrev Fsink (g : A ⟶ A) : d.dual ⊗ A ⟶ unitObj B := braid d.dual A ≫ ((g ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)

/-- `G_f = C ⊙ X_f ⊙ b` (the text of `genSource`). -/
abbrev Gsrc (f : A ⟶ A) : unitObj B ⟶ d.dual ⊗ A := d.coev ≫ ((f ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual)

/-- `E* ⊙ b′ ⊙ X_g`. -/
abbrev GsrcLo (g : A ⟶ A) : unitObj B ⟶ A ⊗ d.dual := d.evDual ≫ (braid d.dual A ≫ (g ⊗ₘ 𝟙 d.dual))

/-- `X_f ⊙ b ⊙ E` (the text of `lambdaEshRest`). -/
abbrev FsinkUp (f : A ⟶ A) : A ⊗ d.dual ⟶ unitObj B := (f ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)

/-- `Z(C, F) = 𝖯 ⊙ ((U_A ⊗ F) ⊙ R)` (`zigSinkFrame`, unfolded). -/
abbrev zigLo (F : d.dual ⊗ A ⟶ unitObj B) : A ⟶ A := d.splitP ≫ ((𝟙 A ⊗ₘ F) ≫ runit A)

/-- `Z°(G, C*) = (R• ⊙ (U_A ⊗ G)) ⊙ 𝖯*` (`zigUpSourceFrame`, unfolded). -/
abbrev zigUp (G : unitObj B ⟶ d.dual ⊗ A) : A ⟶ A := (runitInv A ≫ (𝟙 A ⊗ₘ G)) ≫ d.splitPStar

/-- Merger A in frame form, DEFINED: `Z(C, F) ⟹ 𝖰* ⊙ ((U_A ⊗ F) ⊙ R)` (`= sinkFrameSquarePC d F`, by unfolding). -/
def closeLoFr (F : d.dual ⊗ A ⟶ unitObj B) : zigLo d F ⟶ d.splitQStar ≫ ((𝟙 A ⊗ₘ F) ≫ runit A) :=
  delta d ▷ ((𝟙 A ⊗ₘ F) ≫ runit A)

/-- Merger B in frame form, DEFINED: `Z°(G, C*) ⟹ (R• ⊙ (U_A ⊗ G)) ⊙ 𝖰` (`= sourceFrameSquarePC d G`, by unfolding). -/
def closeUpFr (G : unitObj B ⟶ d.dual ⊗ A) : zigUp d G ⟶ (runitInv A ≫ (𝟙 A ⊗ₘ G)) ≫ d.splitQ :=
  (runitInv A ≫ (𝟙 A ⊗ₘ G)) ◁ deltaO d

/-- The cells of (SX) on the closure curl with passengers `P`, `M`, as data (variable cells). -/
structure Cells (P M : A ⟶ A) where
  /-- The cell in the place of merger A: `Z(C, F_P) ⟹ [E* ⊙ F_P]`, from the lower zigzag into a scalar box. -/
  closeLo : zigLo d (Fsink d P) ⟶ sBox (d.evDual ≫ Fsink d P)
  /-- The cell in the place of merger B: `Z°(G_M, C*) ⟹ [G_M ⊙ E]`, from the upper zigzag into a scalar box. -/
  closeUp : zigUp d (Gsrc d M) ⟶ sBox (Gsrc d M ≫ d.ev)
  /-- The scalar box `[E* ⊙ F_P]` past `M`. -/
  crossM : sBox (d.evDual ≫ Fsink d P) ≫ M ≅ M ≫ sBox (d.evDual ≫ Fsink d P)
  /-- The scalar box `[G_M ⊙ E]` past `P`. -/
  crossP : sBox (Gsrc d M ≫ d.ev) ≫ P ≅ P ≫ sBox (Gsrc d M ≫ d.ev)
  /-- The opening of the scalar box `[E* ⊙ F_P]` into the zigzag 1-cell `triangleOneCell (GsrcLo d P) d.ev`. -/
  openLo : sBox (d.evDual ≫ Fsink d P) ⟶ MonoidalBicategory.triangleOneCell (GsrcLo d P) d.ev
  /-- The opening of the scalar box `[G_M ⊙ E]` into the zigzag 1-cell `triangleOneCellStar (FsinkUp d M) d.evDual`. -/
  openUp : sBox (Gsrc d M ≫ d.ev) ⟶ MonoidalBicategory.triangleOneCellStar (FsinkUp d M) d.evDual
  /-- The curl: `Z(C, F_P) ⊙ M ≅ P ⊙ Z°(G_M, C*)`. -/
  curl : zigLo d (Fsink d P) ≫ M ≅ P ≫ zigUp d (Gsrc d M)
  /-- The curl between the two zigzag 1-cells of `openLo` and `openUp`, past `M` and `P`. -/
  curl' : M ≫ MonoidalBicategory.triangleOneCell (GsrcLo d P) d.ev ≅
    MonoidalBicategory.triangleOneCellStar (FsinkUp d M) d.evDual ≫ P

/-- **(SX), the saddle exchange**, for given cells: merger A, the scalar past `M`, opening — against — merger B, the scalar past `P`, opening. -/
def SaddleExchange {P M : A ⟶ A} (k : Cells d P M) : Prop :=
  (k.closeLo ▷ M ≫ k.crossM.hom ≫ M ◁ k.openLo) ≫ k.curl'.hom =
    k.curl.hom ≫ (P ◁ k.closeUp ≫ k.crossP.inv ≫ k.openUp ▷ P)

end SaddleFrame

end TwoDualizableData

end Cattrace
