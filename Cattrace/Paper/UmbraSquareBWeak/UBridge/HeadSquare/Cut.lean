import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Frame
import Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.CutAbstract
import Cattrace.Bicategory.Monoidal.Weak.SourcePass.Cells
import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Reduction
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaHalfOpen
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaSinkCut
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Necklace
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The cut of the head square into seven block squares, and the head square from them and the source pass

Words, isomorphisms, seven propositions and three theorems (typed and proved by SHEAF G4 hand UM, 2026-12-02). The head square —
marked (HEAD′) in the declaration docstrings — is the proposition `ShadowEventsUpper.KappaHeadSquarePrime dR dS M N` of
`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Reduction`, for raw upper events `dR`, `dS` (duals `R'`, `S'`) and boxes `M : R ⟶ S`,
`N : S ⟶ R`. `Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Frame` reduces it to two side squares and the source pass
`SourcePassSquare`, marked (H5); this module cuts each side square into block squares. `c_M = headSrc dR M` and `c″ = headSrc dS N` are
the sources with the boxes read in.

The blocks (words and isomorphisms):

* For arbitrary LOWER events, in the namespace `ShadowEvents`: the words `headLowerFactors`, `headLowerSink`; `headBoxChain` — the box
  cells `k1`, `k9`, `k10`, `k11` of the lower opening `ShadowEvents.kappaLower`; `headSourceChain` — its source cells `k2`, `k3`,
  `lunitInvTensor` (k4), `k5`, `k6`, `unitBlockMerge` (k7), `k8`, `k12`, `unitBlockMerge` (k13). The numbers k1…k13 are those of the
  cells in the order of the lower opening.
* For upper events, in the namespace `ShadowEventsUpper`: the word `headMirrorFactors`; `headTransportChain` — the pseudonaturality
  cell `braidNat (𝟙 R') (M ⊙ (dS.T ⊙ N))` inverted, written `β⁻¹`, then `k1Mirror`, `k9Mirror`, `k10Mirror`, `k11Mirror`, `k14Mirror`
  of the mirror opening `ShadowEventsUpper.kappaMirror`; `headSourceChain` — its source cells `k2Mirror`, `k3Mirror`, `runitInvTensor`
  (k4°), `k5Mirror`, `k6Mirror`, `blockUnitMerge` (k7°), `k8Mirror`, `k12Mirror`, `blockUnitMerge` (k13°); `headMergeN` — two
  tensorators reading the box `N` into the source of `S`. The numbers k1°…k14° are those of the cells of the mirror opening.
* At the braided events `dR.braided`, `dS.braided`: `headLowerFactors`; `headZigzagChain` — the isomorphism `dS.zigzagIso`, written
  `ζ_S`, in the box, then `ShadowEvents.headBoxChain`; `headSourceChainLower` — `ShadowEvents.headSourceChain` on the word that starts
  with `c_R ⊙ b_{R',R}`; `headBoxCross` — `braidNat (𝟙 S') N`, the box `N` through the pair crossing at the source of `S`; `headThetaN` —
  the same on the box word, between four tensorators; `headLowerCells` — `sourcePassSourceCellsLower` at `(c_M ⊙ b_{R',S}, c″)`.

The seven block squares (propositions; none is proved in this module), with the letters of the declaration docstrings:

* **(L0)** `HeadLeftRegroup dR dS M N` — the left side `kappaHeadPrimeLeft` is the pasting of its blocks: `headTransportChain`,
  `headSourceChain`, the slides `sinkHalfSnkUnder` and `headNu` (marked (τ2), (τ3): the cells of the second and the third step of the
  slide chain `tailSlidePrime`), `sourcePassHex` and `headFrameB` (the steps B1–B3 and B4, B5 of `delta4BHead`, the head of the
  four-strand structural cell written `δ₄`, of `Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction`), the inverse mirror head
  swap `headSwapMirror dS dR N M` of the exchanged data and `neckBridgeHead dS dR N M`.
* **(LA)** `HeadTransportSquare dR dS M N`, the transport square — `headTransportChain` followed by `headMergeN` equals `headInBox`
  followed by the back-carry `sourcePassBack R' c″`, the cell (m1) of the mirror route of the source pass.
* **(LB)** `HeadSourceCellsMirrorSquare dR dS M N` — `headSourceChain` equals `headMergeN`, the source cells
  `sourcePassSourceCells c_M c″` (the cells (m2)–(m5) of the mirror route) and the tensorator `headSrcSplit dS dR N M`.
* **(LC)** `HeadAbsorbSquare dR dS M N`, the absorption square — the inverse mirror head swap of the exchanged data equals
  `headSrcSplit dS dR N M` inverted, the absorption `sourcePassAbsorb c_M c″` (the cells (m9), (m10) of the mirror route) and
  `headSrcSplit dR dS M N`.
* **(R0)** `ShadowEvents.KappaLowerRegroup dR dS M N`, for arbitrary lower events — `kappaLower` followed by `kappaTail₁₄` inverted is
  `headBoxChain` followed by `headSourceChain`.
* **(RA)** `HeadZigzagSquare dR dS M N`, the zigzag square — `headZigzagChain` equals `headBoxN`, `sinkHalfSnkUnder`, the source slide
  `sourcePassSrcSnk R' c″` (the cell (ℓ1) of the lower route of the source pass) and `headThetaN`.
* **(RB)** `HeadSourceCellsLowerSquare dR dS M N` — `headSourceChainLower` equals `braidNat (𝟙 R') M` inverted, `headThetaN` inverted,
  `headLowerCells` (the cells (ℓ2)–(ℓ5) of the lower route), `sourcePassLowerFin c_M c″` (the cell (ℓ6)), `headFrameB`,
  `headSrcSplit dR dS M N` and `neckBridgeHead dS dR N M`.

The theorems (PROVED):

* `kappaHeadLeftSide_of_blocks` — (L0), (LA), (LB), (LC) give `KappaHeadLeftSide dR dS M N`;
* `kappaHeadRightSide_of_blocks` — (R0) at the braided events, (RA), (RB) give `KappaHeadRightSide dR dS M N`;
* `kappaHeadSquarePrime_of_squares` — the seven block squares and the source pass `SourcePassSquare c_M c″` give
  `KappaHeadSquarePrime dR dS M N`.

**The class.** Everything is typed over `SymmetricMonoidalBicategoryWeak`, and the theorems bind it. The events are raw, lower events
`ShadowEvents` and upper events `ShadowEventsUpper`: no relation between source and sink.

**Proof.** Each side theorem rewrites by its regrouping, (L0) or (R0), and applies an abstract pasting of
`Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.CutAbstract` to the cells above — `Cattrace.KappaHeadCutAbstract.leftSide_abs` with
(LA), (LB), (LC) as its three hypotheses, `Cattrace.KappaHeadCutAbstract.rightSide_abs` with (RA), (RB) as its two; the goals that
remain are closed by the tactic `bicategory`. The third theorem is `kappaHeadSquarePrime_of_sides` of
`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Frame` applied to the two.

**Where the block squares are proved.** (L0) in `Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.LeftRegroup`, (LA) in
`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.TransportSquare`, (LB) in
`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.SourceCellsMirrorSquare`, (LC) in
`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.AbsorbSquare`, (R0) in
`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.KappaLowerRegroup`, (RA) in
`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.ZigzagSquare`, (RB) in
`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.SourceCellsLowerSquare`.

**Source.** No document states them; the block squares are a cut of the head square made in this formalization.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowEvents

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S) (M : R ⟶ S) (N : S ⟶ R)

/-- The source half of the lower box word behind `M`, with `N` carried to the source of `S`:
`(L•_S ⊗ U_{R'}) ⊙ ((c_S ⊗ U_S) ⊗ U_{R'}) ⊙ (((N ⊗ U_{S'}) ⊗ U_S) ⊗ U_{R'})`. -/
abbrev headLowerFactors : S ⊗ dR.dual ⟶ ((R ⊗ dS.dual) ⊗ S) ⊗ dR.dual :=
  (lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)

/-- The sink half of the lower zigzag at the third object `R`, under `− ⊗ U_{R'}`. -/
abbrev headLowerSink : ((R ⊗ dS.dual) ⊗ S) ⊗ dR.dual ⟶ R ⊗ dR.dual :=
  (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual)

/-- The box cells of the lower opening: k1 (the split), k9, k10, k11 (`N` through the sink half). -/
def headBoxChain :
    (M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual ≅ (M ⊗ₘ 𝟙 dR.dual) ≫ headLowerFactors dR dS N ≫ headLowerSink dR dS :=
  k1 dR dS M N ≪⊗≫
    whiskerLeftIso ((M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫
        (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) (k9 dR N) ≪⊗≫
    whiskerLeftIso ((M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫
        (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)) (whiskerRightIso (k10 dR dS N) (runit R ⊗ₘ 𝟙 dR.dual)) ≪⊗≫
    whiskerLeftIso ((M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual))
      (whiskerRightIso (k11 dR dS N) (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual))) ≪⊗≫
    Iso.refl _

/-- The source cells of the lower opening with the box cells that end at the head: k2, k3, k4–k7, k8, k12, k13. -/
def headSourceChain :
    dR.coev ≫ (M ⊗ₘ 𝟙 dR.dual) ≫ headLowerFactors dR dS N ≅
      halfOpenHead dR dS M N ≫ assocInv (R ⊗ dS.dual) S dR.dual :=
  Iso.refl _ ≪⊗≫
    -- k2
    whiskerLeftIso dR.coev (whiskerRightIso (k2 dR M)
      (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual))) ≪⊗≫
    -- k3
    whiskerLeftIso dR.coev (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (k3 dR dS M)
      (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual))) ≪⊗≫
    -- k4
    whiskerLeftIso dR.coev (whiskerRightIso (lunitInvTensor R dR.dual)
      (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫
        (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual))) ≪⊗≫
    -- k5
    whiskerRightIso (k5 dR)
      (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫
        (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≪⊗≫
    -- k6
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ dR.coev) (whiskerRightIso (k6 dR dS)
      (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)))) ≪⊗≫
    -- k7
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (unitBlockMerge dS.coev dR.coev)
      (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫
        (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual))) ≪⊗≫
    -- k8
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerRightIso (k8 dR dS M)
      (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual))) ≪⊗≫
    -- k12
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (k12 dR dS N))) ≪⊗≫
    -- k13
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerRightIso (unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)) (assocInv (R ⊗ dS.dual) S dR.dual))) ≪⊗≫
    Iso.refl _

/-- **(R0), for arbitrary lower events** (a proposition; NOT proved here; interchange and coherence of `⊙` only): the cells k1…k13 of
the lower opening regrouped into the box cells `headBoxChain` (k1, k9, k10, k11) and the source cells `headSourceChain` (k2–k8, k12,
k13). -/
def KappaLowerRegroup : Prop :=
  kappaLower dR dS M N ≪≫ (kappaTail₁₄ dR dS M N).symm =
    Iso.refl _ ≪⊗≫
      whiskerLeftIso dR.coev (whiskerRightIso (headBoxChain dR dS M N) (braid R dR.dual ≫ dR.ev)) ≪⊗≫
      whiskerRightIso (headSourceChain dR dS M N) (headLowerSink dR dS ≫ braid R dR.dual ≫ dR.ev) ≪⊗≫
      Iso.refl _

end ShadowEvents

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S) (M : R ⟶ S) (N : S ⟶ R)

/-! ### The blocks of the mirror chain -/

/-- The factors of the mirror box word in front of the sink half, after k9°–k11°:
`(U_{R'} ⊗ M) ⊙ (U_{R'} ⊗ R•_S) ⊙ (U_{R'} ⊗ (U_S ⊗ c_S)) ⊙ (U_{R'} ⊗ (U_S ⊗ (U_{S'} ⊗ N)))`. -/
abbrev headMirrorFactors : dR.dual ⊗ R ⟶ dR.dual ⊗ (S ⊗ (dS.dual ⊗ R)) :=
  (𝟙 dR.dual ⊗ₘ M) ≫ (𝟙 dR.dual ⊗ₘ runitInv S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ≫
    (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ N)))

/-- The transport cells of the mirror chain on the word `b_{R',R} ⊙ (X ⊗ U_{R'})`: `β⁻¹`, k1°, k9°, k10°, k11°, k14°. -/
def headTransportChain :
    braid dR.dual R ≫ ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) ≅
      headMirrorFactors dR dS M N ≫ braid dR.dual (S ⊗ (dS.dual ⊗ R)) ≫ headSinkUp dR dS :=
  (braidNat (𝟙 dR.dual) (M ≫ (dS.T ≫ N))).symm ≪≫
    (whiskerRightIso (k1Mirror dR dS M N) (braid dR.dual R) ≪⊗≫
      whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ≫ (𝟙 dR.dual ⊗ₘ runitInv S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ≫
          (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)))
        (whiskerRightIso (k9Mirror dR N) (braid dR.dual R)) ≪⊗≫
      whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ≫ (𝟙 dR.dual ⊗ₘ runitInv S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ≫
          (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S))
        (whiskerRightIso (k10Mirror dR dS N) ((𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R)) ≪⊗≫
      whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ≫ (𝟙 dR.dual ⊗ₘ runitInv S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)))
        (whiskerRightIso (k11Mirror dR dS N)
          ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R)) ≪⊗≫
      whiskerLeftIso (headMirrorFactors dR dS M N) (k14Mirror dR dS) ≪⊗≫
      Iso.refl (headMirrorFactors dR dS M N ≫ braid dR.dual (S ⊗ (dS.dual ⊗ R)) ≫ headSinkUp dR dS))

/-- The source cells of the mirror chain with the box cells that end at the head: k2°, k3°, k4°–k7°, k8°, k12°, k13°. -/
def headSourceChain :
    dR.coev ≫ headMirrorFactors dR dS M N ≅ halfOpenHeadMirror dR dS M N ≫ assoc dR.dual S (dS.dual ⊗ R) :=
  Iso.refl _ ≪⊗≫
    -- k2°
    whiskerLeftIso dR.coev (whiskerRightIso (k2Mirror dR M)
      ((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ N))))) ≪⊗≫
    -- k3°
    whiskerLeftIso dR.coev (whiskerLeftIso (𝟙 dR.dual ⊗ₘ runitInv R) (whiskerRightIso (k3Mirror dR dS M)
      (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ N))))) ≪⊗≫
    -- k4°
    whiskerLeftIso dR.coev (whiskerRightIso (runitInvTensor dR.dual R)
      ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev)) ≫ (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫
        (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ N))))) ≪⊗≫
    -- k5°
    whiskerRightIso (k5Mirror dR)
      (assoc dR.dual R (unitObj B) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev)) ≫ (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫
        (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ N)))) ≪⊗≫
    -- k6°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ 𝟙 (unitObj B)) (whiskerRightIso (k6Mirror dR dS)
      ((𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ N)))))) ≪⊗≫
    -- k7°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockUnitMerge dR.coev dS.coev)
      (assoc dR.dual R (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫
        (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ N))))) ≪⊗≫
    -- k8°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev) (whiskerRightIso (k8Mirror dR dS M)
      (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ N))))) ≪⊗≫
    -- k12°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) (k12Mirror dR dS N))) ≪⊗≫
    -- k13°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerRightIso (blockUnitMerge (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N)) (assoc dR.dual S (dS.dual ⊗ R)))) ≪⊗≫
    Iso.refl _

/-- The tensorator reading the box `N` into the source of `S` on the mirror box word:
`(U_{R'} ⊗ (U_S ⊗ c_S)) ⊙ (U_{R'} ⊗ (U_S ⊗ (U_{S'} ⊗ N))) ≅ U_{R'} ⊗ (U_S ⊗ c″)`, behind `(U_{R'} ⊗ M) ⊙ (U_{R'} ⊗ R•_S)`. -/
def headMergeN :
    headMirrorFactors dR dS M N ≅
      (𝟙 dR.dual ⊗ₘ M) ≫ ((𝟙 dR.dual ⊗ₘ runitInv S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ headSrc dS N))) :=
  whiskerLeftIso (𝟙 dR.dual ⊗ₘ M) (whiskerLeftIso (𝟙 dR.dual ⊗ₘ runitInv S)
    (tensorLeftComp dR.dual (𝟙 S ⊗ₘ dS.coev) (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≪≫
      (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 dR.dual)) (tensorLeftComp S dS.coev (𝟙 dS.dual ⊗ₘ N)))))

/-! ### The block squares of the left side -/

/-- **(L0)** (a proposition; NOT proved here; interchange and coherence of `⊙` only): the left side of (HEAD′) regrouped into the
transport cells, the source cells, the two slides `sinkHalfSnkUnder` (τ2), `headNu` (τ3), the cells B1–B3 (`sourcePassHex`), B4, B5
(`headFrameB`) of `δ₄`, the inverse mirror head swap and `neckBridgeHead dS dR N M`. -/
def HeadLeftRegroup : Prop :=
  kappaHeadPrimeLeft dR dS M N =
    Iso.refl _ ≪⊗≫
      whiskerLeftIso dR.coev (whiskerRightIso (headTransportChain dR dS M N) dR.ev) ≪⊗≫
      whiskerRightIso (headSourceChain dR dS M N)
        (braid dR.dual (S ⊗ (dS.dual ⊗ R)) ≫ headSinkUp dR dS ≫ dR.ev) ≪⊗≫
      whiskerLeftIso (halfOpenHeadMirror dR dS M N ≫ assoc dR.dual S (dS.dual ⊗ R) ≫ braid dR.dual (S ⊗ (dS.dual ⊗ R)))
        (whiskerRightIso (sinkHalfSnkUnder dR dS) dR.ev) ≪⊗≫
      whiskerLeftIso (halfOpenHeadMirror dR dS M N ≫ assoc dR.dual S (dS.dual ⊗ R) ≫ braid dR.dual (S ⊗ (dS.dual ⊗ R)) ≫
          (braid S (dS.dual ⊗ R) ⊗ₘ 𝟙 dR.dual) ≫ ((braid dS.dual R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ headSinkLow dR dS)
        (headNu dR) ≪⊗≫
      whiskerLeftIso (halfOpenHeadMirror dR dS M N)
        (whiskerRightIso (sourcePassHex dR.dual S (dS.dual ⊗ R))
          (((braid dS.dual R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ headSinkLow dR dS ≫ braid R dR.dual ≫ (braid dR.dual R ≫ dR.ev))) ≪⊗≫
      whiskerLeftIso (halfOpenHeadMirror dR dS M N ≫ braid (dR.dual ⊗ S) (dS.dual ⊗ R))
        (whiskerRightIso (headFrameB dR dS) (headSinkLow dR dS ≫ braid R dR.dual ≫ (braid dR.dual R ≫ dR.ev))) ≪⊗≫
      whiskerRightIso (headSwapMirror dS dR N M).symm
        ((braid dS.dual R ⊗ₘ braid dR.dual S) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ headSinkLow dR dS ≫
          braid R dR.dual ≫ (braid dR.dual R ≫ dR.ev)) ≪⊗≫
      whiskerRightIso (neckBridgeHead dS dR N M)
        (assocInv (R ⊗ dS.dual) S dR.dual ≫ headSinkLow dR dS ≫ braid R dR.dual ≫ (braid dR.dual R ≫ dR.ev)) ≪⊗≫
      Iso.refl (ShadowEvents.halfOpenHead dR.braided dS.braided M N ≫ ShadowEvents.halfOpenTail dR.braided dS.braided)

/-- **(LA), the transport square** (a proposition; NOT proved here): `β⁻¹`, k1°, k9°–k11°, k14° and the tensorator reading `N` into
the source equal `headInBox` followed by the back-carry of `R'` across the creation (`sourcePassBack`, (m1) of the mirror route).
No syllepsis, no unit trivialization. -/
def HeadTransportSquare : Prop :=
  headTransportChain dR dS M N ≪≫
      whiskerRightIso (headMergeN dR dS M N) (braid dR.dual (S ⊗ (dS.dual ⊗ R)) ≫ headSinkUp dR dS) ≪≫
      α_ (𝟙 dR.dual ⊗ₘ M) ((𝟙 dR.dual ⊗ₘ runitInv S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ headSrc dS N)))
        (braid dR.dual (S ⊗ (dS.dual ⊗ R)) ≫ headSinkUp dR dS) =
    headInBox dR dS M N ≪⊗≫
      whiskerLeftIso (𝟙 dR.dual ⊗ₘ M) (whiskerRightIso (sourcePassBack dR.dual (headSrc dS N)) (headSinkUp dR dS)) ≪⊗≫
      Iso.refl ((𝟙 dR.dual ⊗ₘ M) ≫ ((𝟙 dR.dual ⊗ₘ runitInv S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ headSrc dS N))) ≫
        braid dR.dual (S ⊗ (dS.dual ⊗ R)) ≫ headSinkUp dR dS)

/-- **(LB), the source cells of the mirror opening** (a proposition; NOT proved here): k2°, k3°, k4°–k8°, k12°, k13° equal the source
cells (m2)–(m5) at the sources with the boxes read in, between the tensorators `headMergeN` and `headSrcSplit dS dR N M`. Structure
cells of `⊗` at arbitrary 1-cells; no braiding, no syllepsis, no unit trivialization of the braiding. -/
def HeadSourceCellsMirrorSquare : Prop :=
  headSourceChain dR dS M N =
    Iso.refl _ ≪⊗≫
      whiskerLeftIso dR.coev (headMergeN dR dS M N) ≪⊗≫
      sourcePassSourceCells (headSrc dR M) (headSrc dS N) ≪⊗≫
      whiskerRightIso (whiskerLeftIso (runitInv (unitObj B)) (headSrcSplit dS dR N M)) (assoc dR.dual S (dS.dual ⊗ R)) ≪⊗≫
      Iso.refl (halfOpenHeadMirror dR dS M N ≫ assoc dR.dual S (dS.dual ⊗ R))

/-- **(LC), the absorption square** (a proposition; NOT proved here): the inverse mirror head swap of the exchanged data equals the
absorption (m9), (m10) of the block crossing at the sources with the boxes read in, between the tensorators. `β_I` is the same cell on
both sides. -/
def HeadAbsorbSquare : Prop :=
  (headSwapMirror dS dR N M).symm =
    Iso.refl _ ≪⊗≫
      whiskerRightIso (whiskerLeftIso (runitInv (unitObj B)) (headSrcSplit dS dR N M)).symm
        (braid (dR.dual ⊗ S) (dS.dual ⊗ R)) ≪⊗≫
      sourcePassAbsorb (headSrc dR M) (headSrc dS N) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (headSrcSplit dR dS M N) ≪⊗≫
      Iso.refl (halfOpenHeadMirror dS dR N M)

/-! ### The blocks of the lower chain at the braided events -/

/-- `ShadowEvents.headLowerFactors` at the braided events. -/
abbrev headLowerFactors : S ⊗ dR.dual ⟶ ((R ⊗ dS.dual) ⊗ S) ⊗ dR.dual :=
  ShadowEvents.headLowerFactors dR.braided dS.braided N

/-- The box cells of the right side: `ζ_S` in the box under `− ⊗ U_{R'}`, then k1, k9, k10, k11 at the braided events. -/
def headZigzagChain :
    (M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual ≅ (M ⊗ₘ 𝟙 dR.dual) ≫ headLowerFactors dR dS N ≫ headSinkLow dR dS :=
  (tensorFun B).map₂Iso (Iso.prod (whiskerLeftIso M (whiskerRightIso dS.zigzagIso N)) (Iso.refl (𝟙 dR.dual))) ≪≫
    ShadowEvents.headBoxChain dR.braided dS.braided M N

/-- The source cells of the right side on the word that starts with `c_R ⊙ b_{R',R}`. -/
def headSourceChainLower :
    dR.coev ≫ braid dR.dual R ≫ (M ⊗ₘ 𝟙 dR.dual) ≫ headLowerFactors dR dS N ≅
      ShadowEvents.halfOpenHead dR.braided dS.braided M N ≫ assocInv (R ⊗ dS.dual) S dR.dual :=
  (α_ dR.coev (braid dR.dual R) ((M ⊗ₘ 𝟙 dR.dual) ≫ headLowerFactors dR dS N)).symm ≪≫
    ShadowEvents.headSourceChain dR.braided dS.braided M N

/-- The box `N` through the pair crossing at the source of `S`: `c″ ⊙ b_{S',R} ≅ ĉ_S ⊙ (N ⊗ U_{S'})` (`braidNat (𝟙 S') N`). -/
def headBoxCross : headSrc dS N ≫ braid dS.dual R ≅ dS.braided.coev ≫ (N ⊗ₘ 𝟙 dS.dual) :=
  α_ dS.coev (𝟙 dS.dual ⊗ₘ N) (braid dS.dual R) ≪≫ whiskerLeftIso dS.coev (braidNat (𝟙 dS.dual) N) ≪≫
    (α_ dS.coev (braid dS.dual S) (N ⊗ₘ 𝟙 dS.dual)).symm

/-- `headBoxCross` on the box word: `(L•_S ⊗ U_{R'}) ⊙ ((c″ ⊗ U_S) ⊗ U_{R'}) ⊙ ((b_{S',R} ⊗ U_S) ⊗ U_{R'}) ≅ headLowerFactors` (four tensorators). -/
def headThetaN :
    ((lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ ((headSrc dS N ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((braid dS.dual R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≅
      headLowerFactors dR dS N :=
  α_ _ _ _ ≪≫ whiskerLeftIso (lunitInv S ⊗ₘ 𝟙 dR.dual)
    (tensorRightComp (headSrc dS N ⊗ₘ 𝟙 S) (braid dS.dual R ⊗ₘ 𝟙 S) dR.dual ≪≫
      (tensorFun B).map₂Iso (Iso.prod
        (tensorRightComp (headSrc dS N) (braid dS.dual R) S ≪≫
          (tensorFun B).map₂Iso (Iso.prod (headBoxCross dS N) (Iso.refl (𝟙 S))) ≪≫
          (tensorRightComp dS.braided.coev (N ⊗ₘ 𝟙 dS.dual) S).symm)
        (Iso.refl (𝟙 dR.dual))) ≪≫
      (tensorRightComp (dS.braided.coev ⊗ₘ 𝟙 S) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) dR.dual).symm)

/-- The source cells (ℓ2)–(ℓ5) of the lower route at the sources with the boxes read in, on the word that starts with
`c_R ⊙ (U_{R'} ⊗ M) ⊙ b_{R',S}`. -/
def headLowerCells :
    (dR.coev ≫ (𝟙 dR.dual ⊗ₘ M) ≫ braid dR.dual S) ≫ ((lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ ((headSrc dS N ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≅
      (lunitInv (unitObj B) ≫ (headSrc dS N ⊗ₘ (headSrc dR M ≫ braid dR.dual S))) ≫ assocInv (dS.dual ⊗ R) S dR.dual :=
  Iso.refl _ ≪⊗≫ sourcePassSourceCellsLower (headSrc dR M ≫ braid dR.dual S) (headSrc dS N) ≪⊗≫ Iso.refl _

/-! ### The block squares of the right side -/

/-- **(RA), the zigzag square** (a proposition; NOT proved here): `ζ_S` in the box, the split k1 and `N` carried through the sink half
of the lower zigzag (k9–k11) equal `N` carried through the sink half of the upper zigzag (`headBoxN`), the sink half in sink form at
the third object `R` (`sinkHalfSnkUnder`), the source slide (`sourcePassSrcSnk`, (ℓ1) of the lower route) and the box `N` through the
pair crossing (`headThetaN`). One syllepsis cell on each side. -/
def HeadZigzagSquare : Prop :=
  headZigzagChain dR dS M N =
    headBoxN dR dS M N ≪⊗≫
      whiskerLeftIso ((M ⊗ₘ 𝟙 dR.dual) ≫ headBoxSrc dR dS N) (sinkHalfSnkUnder dR dS) ≪⊗≫
      whiskerLeftIso (M ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (sourcePassSrcSnk dR.dual (headSrc dS N))
        (((braid dS.dual R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ headSinkLow dR dS)) ≪⊗≫
      whiskerLeftIso (M ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (headThetaN dR dS N) (headSinkLow dR dS)) ≪⊗≫
      Iso.refl ((M ⊗ₘ 𝟙 dR.dual) ≫ headLowerFactors dR dS N ≫ headSinkLow dR dS)

/-- **(RB), the source cells of the lower opening** (a proposition; NOT proved here): k2–k8, k12, k13 at the braided events equal `M`
carried back across `b_{R',·}`, the box `N` back through the pair crossing, the source cells (ℓ2)–(ℓ5) at the sources with the boxes
read in, (ℓ6) `sourcePassLowerFin`, the frame cells B4, B5, the tensorator and `neckBridgeHead dS dR N M`. No syllepsis. -/
def HeadSourceCellsLowerSquare : Prop :=
  headSourceChainLower dR dS M N =
    Iso.refl _ ≪⊗≫
      whiskerLeftIso dR.coev (whiskerRightIso (braidNat (𝟙 dR.dual) M).symm (headLowerFactors dR dS N)) ≪⊗≫
      whiskerLeftIso (dR.coev ≫ (𝟙 dR.dual ⊗ₘ M) ≫ braid dR.dual S) (headThetaN dR dS N).symm ≪⊗≫
      whiskerRightIso (headLowerCells dR dS M N) ((braid dS.dual R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≪⊗≫
      whiskerRightIso (sourcePassLowerFin (headSrc dR M) (headSrc dS N))
        (assocInv (dS.dual ⊗ R) S dR.dual ≫ ((braid dS.dual R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B) ≫ (headSrc dS N ⊗ₘ headSrc dR M)) (headFrameB dR dS) ≪⊗≫
      whiskerRightIso (whiskerLeftIso (runitInv (unitObj B)) (headSrcSplit dR dS M N))
        ((braid dS.dual R ⊗ₘ braid dR.dual S) ≫ assocInv (R ⊗ dS.dual) S dR.dual) ≪⊗≫
      whiskerRightIso (neckBridgeHead dS dR N M) (assocInv (R ⊗ dS.dual) S dR.dual) ≪⊗≫
      Iso.refl (ShadowEvents.halfOpenHead dR.braided dS.braided M N ≫ assocInv (R ⊗ dS.dual) S dR.dual)

/-! ### The two side squares from the block squares -/

/-- **The left side square from its blocks**: (L0), (LA), (LB), (LC) give `KappaHeadLeftSide`. -/
theorem kappaHeadLeftSide_of_blocks (h0 : HeadLeftRegroup dR dS M N) (hA : HeadTransportSquare dR dS M N)
    (hB : HeadSourceCellsMirrorSquare dR dS M N) (hC : HeadAbsorbSquare dR dS M N) :
    KappaHeadLeftSide dR dS M N := by
  unfold KappaHeadLeftSide
  unfold HeadLeftRegroup at h0
  rw [h0]
  have hA' := congrArg Iso.hom hA
  have hB' := congrArg Iso.hom hB
  have hC' := congrArg Iso.hom hC
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv] at hA' hB' hC'
  have key := Cattrace.KappaHeadCutAbstract.leftSide_abs (c := dR.coev) (e := dR.ev)
    (headTransportChain dR dS M N).hom (headInBox dR dS M N).hom
    (sourcePassBack dR.dual (headSrc dS N)).hom (headMergeN dR dS M N).hom
    (headSourceChain dR dS M N).hom (sourcePassSourceCells (headSrc dR M) (headSrc dS N)).hom
    (whiskerLeftIso (runitInv (unitObj B)) (headSrcSplit dS dR N M))
    (sinkHalfSnkUnder dR dS).hom (headNu dR).hom (sourcePassHex dR.dual S (dS.dual ⊗ R)).hom (headFrameB dR dS).hom
    (headSwapMirror dS dR N M).inv (sourcePassAbsorb (headSrc dR M) (headSrc dS N)).hom
    (runitInv (unitObj B) ◁ (headSrcSplit dR dS M N).hom) (neckBridgeHead dS dR N M).hom
    (by refine Eq.trans ?_ (hA'.trans ?_) <;> bicategory)
    (by
      simp only [whiskerLeftIso_hom]
      refine Eq.trans ?_ (hB'.trans ?_) <;> bicategory)
    (by
      simp only [whiskerLeftIso_inv]
      refine Eq.trans ?_ (hC'.trans ?_) <;> bicategory)
  have key' := congrArg
    (fun t : dR.sh (M ≫ (dS.T ≫ N)) ⟶ halfOpenHeadLower dS dR N M ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫
        headSinkLow dR dS ≫ braid R dR.dual ≫ (braid dR.dual R ≫ dR.ev) =>
      t ⊗≫ 𝟙 (ShadowEvents.halfOpenHead dR.braided dS.braided M N ≫ ShadowEvents.halfOpenTail dR.braided dS.braided)) key
  beta_reduce at key'
  apply Iso.ext
  simp only [headIn, headOut, sourcePassMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  refine Eq.trans ?_ (key'.trans ?_) <;> bicategory

/-- **The right side square from its blocks**: (R0), (RA), (RB) give `KappaHeadRightSide`. -/
theorem kappaHeadRightSide_of_blocks (h0 : ShadowEvents.KappaLowerRegroup dR.braided dS.braided M N)
    (hRA : HeadZigzagSquare dR dS M N) (hRB : HeadSourceCellsLowerSquare dR dS M N) :
    KappaHeadRightSide dR dS M N := by
  unfold KappaHeadRightSide kappaHeadPrimeRight
  unfold ShadowEvents.KappaLowerRegroup at h0
  rw [h0]
  have hRA' := congrArg Iso.hom hRA
  have hRB' := congrArg Iso.hom hRB
  simp only [headZigzagChain, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv] at hRA' hRB'
  have key := Cattrace.KappaHeadCutAbstract.rightSide_abs (c := dR.coev) (b := braid dR.dual R) (e := dR.ev)
    ((tensorFun B).map₂Iso
      (Iso.prod (whiskerLeftIso M (whiskerRightIso dS.zigzagIso N)) (Iso.refl (𝟙 dR.dual)))).hom
    (ShadowEvents.headBoxChain dR.braided dS.braided M N).hom
    (headBoxN dR dS M N).hom (sinkHalfSnkUnder dR dS).hom (headNu dR).hom
    (sourcePassSrcSnk dR.dual (headSrc dS N)).hom (headThetaN dR dS N) (braidNat (𝟙 dR.dual) M).inv
    (headSourceChainLower dR dS M N).hom (headLowerCells dR dS M N).hom
    (sourcePassLowerFin (headSrc dR M) (headSrc dS N)).hom (headFrameB dR dS).hom
    (runitInv (unitObj B) ◁ (headSrcSplit dR dS M N).hom) (neckBridgeHead dS dR N M).hom
    (by refine Eq.trans ?_ (hRA'.trans ?_) <;> bicategory)
    (by refine Eq.trans ?_ (hRB'.trans ?_) <;> bicategory)
  have key' := congrArg
    (fun t : dR.sh (M ≫ (dS.T ≫ N)) ⟶ halfOpenHeadLower dS dR N M ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫
        headSinkLow dR dS ≫ braid R dR.dual ≫ (braid dR.dual R ≫ dR.ev) =>
      t ⊗≫ 𝟙 (ShadowEvents.halfOpenHead dR.braided dS.braided M N ≫ ShadowEvents.halfOpenTail dR.braided dS.braided)) key
  beta_reduce at key'
  apply Iso.ext
  simp only [headIn, headOut, headInBox, headSourceChainLower, sourcePassLower, headLowerCells, kappaHead, nuOpen,
    shMapIso, headNu, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv] at key' ⊢
  refine Eq.trans ?_ (key'.trans ?_) <;> bicategory

/-- **(HEAD′) from the block squares and the source pass**: the seven block squares (L0), (LA), (LB), (LC), (R0), (RA), (RB) and
(H5) `SourcePassSquare c_M c″` give `KappaHeadSquarePrime dR dS M N`. -/
theorem kappaHeadSquarePrime_of_squares (h0L : HeadLeftRegroup dR dS M N) (hA : HeadTransportSquare dR dS M N)
    (hB : HeadSourceCellsMirrorSquare dR dS M N) (hC : HeadAbsorbSquare dR dS M N)
    (h0R : ShadowEvents.KappaLowerRegroup dR.braided dS.braided M N)
    (hRA : HeadZigzagSquare dR dS M N) (hRB : HeadSourceCellsLowerSquare dR dS M N)
    (h5 : SourcePassSquare (headSrc dR M) (headSrc dS N)) : KappaHeadSquarePrime dR dS M N :=
  kappaHeadSquarePrime_of_sides dR dS M N (kappaHeadLeftSide_of_blocks dR dS M N h0L hA hB hC)
    (kappaHeadRightSide_of_blocks dR dS M N h0R hRA hRB) h5

end ShadowEventsUpper

end Cattrace
