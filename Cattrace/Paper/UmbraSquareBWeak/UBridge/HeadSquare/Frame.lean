import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Reduction
import Cattrace.Bicategory.Monoidal.Weak.SourcePass.Cells
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaHalfOpen
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaSinkCut
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Necklace
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.ShadowEvents.UpperSource
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The frame of the head square: the two sides through the source pass, two side squares, and the head square from them

Words, isomorphisms, two propositions and two theorems (typed and proved by SHEAF G4 hand UM, 2026-12-02). The head square — marked
(HEAD′) in the declaration docstrings — is the proposition `ShadowEventsUpper.KappaHeadSquarePrime dR dS M N` of
`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Reduction`, unchanged, for raw upper events `dR`, `dS` (with duals `R'`, `S'`, sources
`c_R`, `c_S`, sinks `e_R`, `e_S`) and boxes `M : R ⟶ S`, `N : S ⟶ R`. This module factors both of its sides through the source pass
(`Cattrace.Bicategory.Monoidal.Weak.SourcePass.Cells`) at the sources WITH THE BOXES READ IN,

`c_M = headSrc dR M = c_R ⊙ (U_{R'} ⊗ M) : I ⟶ R' ⊗ S` and `c″ = headSrc dS N = c_S ⊙ (U_{S'} ⊗ N) : I ⟶ S' ⊗ R`,

that is at `(R', A, Z) = (R', S, S' ⊗ R)`. `P(c_M, c″)` and `Q(c_M, c″)` are the two words `sourcePassP c_M c″` and `sourcePassQ c_M c″`
of the source pass.

* `headIn dR dS M N : dR.sh (M ⊙ (dS.T ⊙ N)) ≅ P(c_M, c″) ⊙ W` — called `U0 → U4` in the declaration docstrings — from the upper shadow
  word to the word in front of the source pass, three cells: `headInBox` (in the box, `nThroughSinkUpper` carries `N` through the sink
  half of the upper zigzag and reads it into the source of `S` — `lunitNat N`, `blockInterchange dS.ev N`, `tensorIdLeft` with
  `assocInvNat`, all inverted, and a tensorator, which are the cells k9°, k10°, k11° of the mirror opening without their whiskering;
  `headBoxN`, `headBoxSplit` split the box under `− ⊗ U_{R'}`; then `braidNat (𝟙 R') M`, inverted, carries `M` back across the
  braiding), `sinkHalfSnkUnder` (the cell `Cattrace.ZigzagBraided.zbMidSnkGen R e_S` under `− ⊗ U_{R'}`, between tensorators) and `headNu` (the syllepsis
  `ν_{R,R'}` inverted, in front of the sink `e_R`).
* `W = headFrameTail dR dS = ((b_{S',R} ⊗ U_S) ⊗ U_{R'}) ⊙ tailRest dR dS` — the common tail behind the two words of the source pass;
  with it the words `zigUpperN`, `headBoxSrc`, `headSinkUp`, `headSinkLow`.
* `headOut dR dS M N : Q(c_M, c″) ⊙ W ≅ ShadowEvents.halfOpenHead … ⊙ ShadowEvents.halfOpenTail …`, the half-open lower word at the
  braided events `dR.braided`, `dS.braided` — called `U5 → Ĥ` in the declaration docstrings — three cells: `headFrameB` (the
  pseudonaturality of `a•` at `(b_{S',R}, U_S, U_{R'})` with `tensorIdRight`, and `unitBlockMerge` of the two pair crossings: the
  steps B4, B5 of `delta4BHead`, the head of the four-strand structural cell written `δ₄`, of
  `Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction`), the tensorator `headSrcSplit dR dS M N` (the two sources with the boxes
  read in, split into the sources and the boxes) and `neckBridgeHead dS dR N M`.
* `kappaHeadPrimeLeft`, `kappaHeadPrimeRight` — the two sides of the head square, as its statement module writes them: on the left
  the mirror opening behind the transport, the slide chain `tailSlidePrime dR dS` (called the slide chain of (J′), the junction
  `TailJunctionPrime`, in a declaration docstring), the inverse mirror head swap of the exchanged data and `neckBridgeHead`; on the
  right `kappaHead` and the lower opening at the braided events. `kappaHeadSquarePrime_iff` (PROVED, by `Iff.rfl`): the head square is
  the equation of the two.

The two SIDE squares (propositions; not proved in this module):

* `KappaHeadLeftSide dR dS M N` — `kappaHeadPrimeLeft = headIn ; (sourcePassMirror c_M c″ ▷ W) ; headOut`;
* `KappaHeadRightSide dR dS M N` — `kappaHeadPrimeRight = headIn ; (sourcePassLower c_M c″ ▷ W) ; headOut`.

`kappaHeadSquarePrime_of_sides` (PROVED): the two side squares and the source pass `SourcePassSquare c_M c″` — marked (H5) — give the
head square: three rewritings of isomorphisms.

**The class.** Everything is typed over `SymmetricMonoidalBicategoryWeak`, and the theorems bind it; the events are the raw upper
events `ShadowEventsUpper`, three fields with no relation between source and sink.

**Source.** No document states it; the side squares are a cut of the head square made in this formalization. They are proved from
block squares in `Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Cut`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}

/-- A source with a box read in: `headSrc d f = c ⊙ (U_{A'} ⊗ f) : I ⟶ A' ⊗ A₁` for `f : A ⟶ A₁`. -/
abbrev headSrc {A A₁ : B} (d : ShadowEventsUpper A) (f : A ⟶ A₁) : unitObj B ⟶ d.dual ⊗ A₁ :=
  d.coev ≫ (𝟙 d.dual ⊗ₘ f)

variable (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S) (M : R ⟶ S) (N : S ⟶ R)

/-- The upper zigzag at three 0-cells with the box `N` read into its source:
`R•_S ⊙ (U_S ⊗ c″) ⊙ a•_{S,S',R} ⊙ (e_S ⊗ U_R) ⊙ L_R : S ⟶ R` (the source word of `Cattrace.ZigzagBraided.zigzagBraidedSnkGen c″ e_S`). -/
abbrev zigUpperN : S ⟶ R :=
  runitInv S ≫ (𝟙 S ⊗ₘ headSrc dS N) ≫ assocInv S dS.dual R ≫ (dS.ev ⊗ₘ 𝟙 R) ≫ lunit R

/-- `N` carried through the sink half of the upper zigzag and read into its source (in the box; the cells of k9°, k10°, k11° without
their whiskering `U_{R'} ⊗ −`, then the tensorator `(U_S ⊗ c_S) ⊙ (U_S ⊗ (U_{S'} ⊗ N)) ≅ U_S ⊗ c″`). -/
def nThroughSinkUpper : dS.T ≫ N ≅ zigUpperN dS N :=
  (show dS.T ≫ N ≅
      (runitInv S ≫ ((𝟙 S ⊗ₘ dS.coev) ≫ (assocInv S dS.dual S ≫ ((dS.ev ⊗ₘ 𝟙 S) ≫ lunit S)))) ≫ N from Iso.refl _) ≪⊗≫
    whiskerLeftIso (runitInv S ≫ (𝟙 S ⊗ₘ dS.coev) ≫ assocInv S dS.dual S ≫ (dS.ev ⊗ₘ 𝟙 S)) (lunitNat N).symm ≪⊗≫
    whiskerLeftIso (runitInv S ≫ (𝟙 S ⊗ₘ dS.coev) ≫ assocInv S dS.dual S)
      (whiskerRightIso (blockInterchange dS.ev N).symm (lunit R)) ≪⊗≫
    whiskerLeftIso (runitInv S ≫ (𝟙 S ⊗ₘ dS.coev))
      (whiskerRightIso
        (whiskerLeftIso (assocInv S dS.dual S) (tensorIdLeft S dS.dual N).symm ≪≫ (assocInvNat (𝟙 S) (𝟙 dS.dual) N).symm)
        ((dS.ev ⊗ₘ 𝟙 R) ≫ lunit R)) ≪⊗≫
    whiskerLeftIso (runitInv S)
      (whiskerRightIso (tensorLeftComp S dS.coev (𝟙 dS.dual ⊗ₘ N)) (assocInv S dS.dual R ≫ (dS.ev ⊗ₘ 𝟙 R) ≫ lunit R)) ≪⊗≫
    Iso.refl _

/-- The source half of the box word behind `b_{R',S}`: `(R•_S ⊗ U_{R'}) ⊙ ((U_S ⊗ c″) ⊗ U_{R'})`. -/
abbrev headBoxSrc : S ⊗ dR.dual ⟶ (S ⊗ (dS.dual ⊗ R)) ⊗ dR.dual :=
  (runitInv S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ headSrc dS N) ⊗ₘ 𝟙 dR.dual)

/-- The sink half of the upper zigzag at the third object `R`, under `− ⊗ U_{R'}`. -/
abbrev headSinkUp : (S ⊗ (dS.dual ⊗ R)) ⊗ dR.dual ⟶ R ⊗ dR.dual :=
  (assocInv S dS.dual R ⊗ₘ 𝟙 dR.dual) ≫ ((dS.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual)

/-- The lower tail between the pair crossing and the sink of `R`: `(a_{R,S',S} ⊗ U_{R'}) ⊙ ((U_R ⊗ ê_S) ⊗ U_{R'}) ⊙ (R_R ⊗ U_{R'})`. -/
abbrev headSinkLow : ((R ⊗ dS.dual) ⊗ S) ⊗ dR.dual ⟶ R ⊗ dR.dual :=
  (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ (braid dS.dual S ≫ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual)

/-- The sink half in sink form under `− ⊗ U_{R'}`: `Cattrace.ZigzagBraided.zbMidSnkGen R e_S` between the tensorators (the inner cell of
`tailSlideStep₂ dR dS`, the same text). Syllepsis `ν_{S,S'}⁻¹`. -/
def sinkHalfSnkUnder :
    headSinkUp dR dS ≅
      (braid S (dS.dual ⊗ R) ⊗ₘ 𝟙 dR.dual) ≫ ((braid dS.dual R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ headSinkLow dR dS :=
  tensorRightComp₃ (assocInv S dS.dual R) (dS.ev ⊗ₘ 𝟙 R) (lunit R) dR.dual ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Cattrace.ZigzagBraided.zbMidSnkGen R dS.ev) (Iso.refl (𝟙 dR.dual))) ≪≫
    (tensorRightComp (braid S (dS.dual ⊗ R))
      ((braid dS.dual R ⊗ₘ 𝟙 S) ≫ assoc R dS.dual S ≫ (𝟙 R ⊗ₘ (braid dS.dual S ≫ dS.ev)) ≫ runit R) dR.dual).symm ≪≫
    whiskerLeftIso (braid S (dS.dual ⊗ R) ⊗ₘ 𝟙 dR.dual)
      ((tensorRightComp (braid dS.dual R ⊗ₘ 𝟙 S)
          (assoc R dS.dual S ≫ (𝟙 R ⊗ₘ (braid dS.dual S ≫ dS.ev)) ≫ runit R) dR.dual).symm ≪≫
        whiskerLeftIso ((braid dS.dual R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)
          (tensorRightComp₃ (assoc R dS.dual S) (𝟙 R ⊗ₘ (braid dS.dual S ≫ dS.ev)) (runit R) dR.dual).symm)

/-- `ν_{R,R'}⁻¹` before the sink `e_R` (the cell of `nuOpen` and of `tailSlideStep₃`). -/
def headNu : dR.ev ≅ braid R dR.dual ≫ (braid dR.dual R ≫ dR.ev) :=
  (λ_ dR.ev).symm ≪≫ whiskerRightIso (syllepsis R dR.dual).symm dR.ev ≪≫
    α_ (braid R dR.dual) (braid dR.dual R) dR.ev

/-- The common tail behind the two words of the source pass: `((b_{S',R} ⊗ U_S) ⊗ U_{R'}) ⊙ tailRest dR dS` (the pair crossing of the
strands `S'`, `b`, then the rest of the lower tail with `ν_{R,R'}⁻¹` inserted). -/
abbrev headFrameTail : ((dS.dual ⊗ R) ⊗ S) ⊗ dR.dual ⟶ unitObj B :=
  ((braid dS.dual R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ tailRest dR dS

/-- The box of the upper word split under `− ⊗ U_{R'}` into `M` and the five factors of `zigUpperN`. -/
def headBoxSplit :
    (M ≫ zigUpperN dS N) ⊗ₘ 𝟙 dR.dual ≅
      (M ⊗ₘ 𝟙 dR.dual) ≫ (runitInv S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ headSrc dS N) ⊗ₘ 𝟙 dR.dual) ≫
        (assocInv S dS.dual R ⊗ₘ 𝟙 dR.dual) ≫ ((dS.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) :=
  (tensorRightComp M (zigUpperN dS N) dR.dual).symm ≪≫
    whiskerLeftIso (M ⊗ₘ 𝟙 dR.dual)
      ((tensorRightComp (runitInv S)
          ((𝟙 S ⊗ₘ headSrc dS N) ≫ assocInv S dS.dual R ≫ (dS.ev ⊗ₘ 𝟙 R) ≫ lunit R) dR.dual).symm ≪≫
        whiskerLeftIso (runitInv S ⊗ₘ 𝟙 dR.dual)
          ((tensorRightComp (𝟙 S ⊗ₘ headSrc dS N) (assocInv S dS.dual R ≫ (dS.ev ⊗ₘ 𝟙 R) ≫ lunit R) dR.dual).symm ≪≫
            whiskerLeftIso ((𝟙 S ⊗ₘ headSrc dS N) ⊗ₘ 𝟙 dR.dual)
              (tensorRightComp₃ (assocInv S dS.dual R) (dS.ev ⊗ₘ 𝟙 R) (lunit R) dR.dual).symm))

/-- The box of the upper word under `− ⊗ U_{R'}`, with `N` carried through the sink half of the upper zigzag and read into the source
(`nThroughSinkUpper`), split into `M`, the source half and the sink half. -/
def headBoxN :
    (M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual ≅ (M ⊗ₘ 𝟙 dR.dual) ≫ headBoxSrc dR dS N ≫ headSinkUp dR dS :=
  (tensorFun B).map₂Iso (Iso.prod (whiskerLeftIso M (nThroughSinkUpper dS N)) (Iso.refl (𝟙 dR.dual))) ≪≫
    headBoxSplit dR dS M N ≪⊗≫ Iso.refl _

/-- The first cell of `U0 → U4` on the word `b_{R',R} ⊙ (X ⊗ U_{R'})`: `headBoxN`, then `M` carried back across `b_{R',·}`. -/
def headInBox :
    braid dR.dual R ≫ ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) ≅
      (𝟙 dR.dual ⊗ₘ M) ≫ (braid dR.dual S ≫ headBoxSrc dR dS N) ≫ headSinkUp dR dS :=
  whiskerLeftIso (braid dR.dual R) (headBoxN dR dS M N) ≪⊗≫
    whiskerRightIso (braidNat (𝟙 dR.dual) M).symm (headBoxSrc dR dS N ≫ headSinkUp dR dS) ≪⊗≫ Iso.refl _

/-- **`U0 → U4`**: the upper shadow word brought to the word `P(c_M, c″) ⊙ W` before the source pass. -/
def headIn :
    dR.sh (M ≫ (dS.T ≫ N)) ≅
      sourcePassP (headSrc dR M) (headSrc dS N) ≫ headFrameTail dR dS :=
  Iso.refl (dR.sh (M ≫ (dS.T ≫ N))) ≪⊗≫
    whiskerLeftIso dR.coev (whiskerRightIso (headInBox dR dS M N) dR.ev) ≪⊗≫
    whiskerLeftIso (dR.coev ≫ (𝟙 dR.dual ⊗ₘ M) ≫ braid dR.dual S ≫ headBoxSrc dR dS N)
      (whiskerRightIso (sinkHalfSnkUnder dR dS) dR.ev) ≪⊗≫
    whiskerLeftIso (dR.coev ≫ (𝟙 dR.dual ⊗ₘ M) ≫ braid dR.dual S ≫ headBoxSrc dR dS N ≫
        (braid S (dS.dual ⊗ R) ⊗ₘ 𝟙 dR.dual) ≫ ((braid dS.dual R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ headSinkLow dR dS)
      (headNu dR) ≪⊗≫
    Iso.refl (sourcePassP (headSrc dR M) (headSrc dS N) ≫ headFrameTail dR dS)

/-- The frame cells B4, B5 of `δ₄` (the texts of `delta4BHead`): the pair crossings side by side —
`(U_{S'⊗R} ⊗ b_{R',S}) ⊙ a•_{S'⊗R,S,R'} ⊙ ((b_{S',R} ⊗ U_S) ⊗ U_{R'}) ≅ (b_{S',R} ⊗ b_{R',S}) ⊙ a•_{R⊗S',S,R'}`. -/
def headFrameB :
    ((𝟙 (dS.dual ⊗ R) ⊗ₘ braid dR.dual S) ≫ assocInv (dS.dual ⊗ R) S dR.dual) ≫ ((braid dS.dual R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≅
      (braid dS.dual R ⊗ₘ braid dR.dual S) ≫ assocInv (R ⊗ dS.dual) S dR.dual :=
  Iso.refl _ ≪⊗≫
    -- B4
    whiskerLeftIso (𝟙 (dS.dual ⊗ R) ⊗ₘ braid dR.dual S)
      ((assocInvNat (braid dS.dual R) (𝟙 S) (𝟙 dR.dual)).symm ≪≫
        whiskerRightIso (tensorIdRight (braid dS.dual R) S dR.dual) (assocInv (R ⊗ dS.dual) S dR.dual)) ≪⊗≫
    -- B5
    whiskerRightIso (unitBlockMerge (braid dS.dual R) (braid dR.dual S)) (assocInv (R ⊗ dS.dual) S dR.dual) ≪⊗≫
    Iso.refl _

/-- The tensorator splitting the two sources with the boxes read in: `c″ ⊗ c_M ≅ (c_S ⊗ c_R) ⊙ ((U_{S'} ⊗ N) ⊗ (U_{R'} ⊗ M))`. -/
def headSrcSplit :
    headSrc dS N ⊗ₘ headSrc dR M ≅ (dS.coev ⊗ₘ dR.coev) ≫ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) :=
  (tensorFun B).mapComp (dS.coev ×ₘ dR.coev) ((𝟙 dS.dual ⊗ₘ N) ×ₘ (𝟙 dR.dual ⊗ₘ M))

/-- **`U5 → Ĥ`**: the word `Q(c_M, c″) ⊙ W` behind the source pass brought to the half-open lower word before the swap: the frame cells
B4, B5 of `δ₄`, the tensorator `headSrcSplit`, `neckBridgeHead dS dR N M`. -/
def headOut :
    sourcePassQ (headSrc dR M) (headSrc dS N) ≫ headFrameTail dR dS ≅
      ShadowEvents.halfOpenHead dR.braided dS.braided M N ≫ ShadowEvents.halfOpenTail dR.braided dS.braided :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B) ≫ (headSrc dS N ⊗ₘ headSrc dR M))
      (whiskerRightIso (headFrameB dR dS) (headSinkLow dR dS ≫ braid R dR.dual ≫ (braid dR.dual R ≫ dR.ev))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (runitInv (unitObj B)) (headSrcSplit dR dS M N))
      ((braid dS.dual R ⊗ₘ braid dR.dual S) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ headSinkLow dR dS ≫
        braid R dR.dual ≫ (braid dR.dual R ≫ dR.ev)) ≪⊗≫
    whiskerRightIso (neckBridgeHead dS dR N M)
      (assocInv (R ⊗ dS.dual) S dR.dual ≫ headSinkLow dR dS ≫ braid R dR.dual ≫ (braid dR.dual R ≫ dR.ev)) ≪⊗≫
    Iso.refl (ShadowEvents.halfOpenHead dR.braided dS.braided M N ≫ ShadowEvents.halfOpenTail dR.braided dS.braided)

/-- The left side of (HEAD′) (the text of `KappaHeadSquarePrime`). -/
def kappaHeadPrimeLeft :
    dR.sh (M ≫ (dS.T ≫ N)) ≅
      ShadowEvents.halfOpenHead dR.braided dS.braided M N ≫ ShadowEvents.halfOpenTail dR.braided dS.braided :=
  ((dR.transport (M ≫ (dS.T ≫ N))).symm ≪≫ kappaMirror dR dS M N ≪≫ (kappaMirrorTail_14 dR dS M N).symm) ≪⊗≫
    whiskerLeftIso (halfOpenHeadMirror dR dS M N) (tailSlidePrime dR dS) ≪⊗≫
    whiskerRightIso (headSwapMirror dS dR N M).symm
      ((braid dS.dual R ⊗ₘ braid dR.dual S) ≫ ShadowEvents.halfOpenTail dR.braided dS.braided) ≪⊗≫
    whiskerRightIso (neckBridgeHead dS dR N M) (ShadowEvents.halfOpenTail dR.braided dS.braided) ≪⊗≫
    Iso.refl (ShadowEvents.halfOpenHead dR.braided dS.braided M N ≫
      ShadowEvents.halfOpenTail dR.braided dS.braided)

/-- The right side of (HEAD′) (the text of `KappaHeadSquarePrime`). -/
def kappaHeadPrimeRight :
    dR.sh (M ≫ (dS.T ≫ N)) ≅
      ShadowEvents.halfOpenHead dR.braided dS.braided M N ≫ ShadowEvents.halfOpenTail dR.braided dS.braided :=
  (kappaHead dR dS M N ≪≫ ShadowEvents.kappaLower dR.braided dS.braided M N ≪≫
      (ShadowEvents.kappaTail₁₄ dR.braided dS.braided M N).symm) ≪⊗≫
    Iso.refl (ShadowEvents.halfOpenHead dR.braided dS.braided M N ≫
      ShadowEvents.halfOpenTail dR.braided dS.braided)

/-- (HEAD′) is the equation of its two sides (`rfl`). -/
theorem kappaHeadSquarePrime_iff :
    KappaHeadSquarePrime dR dS M N ↔ kappaHeadPrimeLeft dR dS M N = kappaHeadPrimeRight dR dS M N :=
  Iff.rfl

/-- **The LEFT side square of (HEAD′)** (a proposition; NOT proved here): the mirror opening behind `β_R⁻¹`, the slide chain of (J′),
the inverse mirror head swap of the exchanged data and `neckBridgeHead dS dR N M` equal `U0 → U4`, the MIRROR route of the source
pass at `(c_M, c″)`, `U5 → Ĥ`. Two syllepsis cells on each side (`ν_{S,S'}⁻¹`, `ν_{R,R'}⁻¹` on both sides). -/
def KappaHeadLeftSide : Prop :=
  kappaHeadPrimeLeft dR dS M N =
    headIn dR dS M N ≪≫
      whiskerRightIso (sourcePassMirror (headSrc dR M) (headSrc dS N)) (headFrameTail dR dS) ≪≫
      headOut dR dS M N

/-- **The RIGHT side square of (HEAD′)** (a proposition; NOT proved here): `kappaHead` followed by the lower opening k1…k13 equals
`U0 → U4`, the LOWER route of the source pass at `(c_M, c″)`, `U5 → Ĥ`. Two syllepsis cells on each side (right: `ν_{S',S}⁻¹` in
`ζ_S`, `ν_{R,R'}⁻¹`; left: `ν_{S,S'}⁻¹`, `ν_{R,R'}⁻¹` in `headIn`). -/
def KappaHeadRightSide : Prop :=
  kappaHeadPrimeRight dR dS M N =
    headIn dR dS M N ≪≫
      whiskerRightIso (sourcePassLower (headSrc dR M) (headSrc dS N)) (headFrameTail dR dS) ≪≫
      headOut dR dS M N

/-- **(HEAD′) from the two side squares and the source pass (H5)** — algebra of isomorphisms. -/
theorem kappaHeadSquarePrime_of_sides (hL : KappaHeadLeftSide dR dS M N) (hR : KappaHeadRightSide dR dS M N)
    (h5 : SourcePassSquare (headSrc dR M) (headSrc dS N)) : KappaHeadSquarePrime dR dS M N := by
  rw [kappaHeadSquarePrime_iff]
  unfold KappaHeadLeftSide at hL
  unfold KappaHeadRightSide at hR
  unfold SourcePassSquare at h5
  rw [hL, hR, h5]

end ShadowEventsUpper

end Cattrace
