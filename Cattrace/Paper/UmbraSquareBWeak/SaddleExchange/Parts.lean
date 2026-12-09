import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Frame
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Gen
import Cattrace.Bicategory.Monoidal.DualTriangleCompare
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger
import Cattrace.Paper.UmbraSquareBWeak.DualTriangleFrames
import Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeStatements
import Cattrace.Paper.UmbraSquareBWeak.RightHalf

/-!
# The frame of the saddle exchange (SX), concretely: its cells, the four corner propositions, the pure-braid core

Twenty-four definitions — cells and five propositions — and one theorem, no `sorry` (typed and proved by SHEAF G4 hand SX, 2026-12-02).
(SX) is the saddle exchange, the proposition `SaddleExchange d M P` of the statement module
(`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeStatements`). This module gives a concrete frame to `saddleExchange_of_frame`
(`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Frame`): two 1-cells `Y_L`, `Y_R`, five isomorphisms `t`, `t′`, `u`, `u′`, `θ`,
and the four corner identities at them as propositions. The five propositions are stated, NOT proved here; the one theorem derives (SX)
from the four corner propositions.

## The cells

`A` is a 0-cell with 2-dualizable data `d`, `A* = d.dual`, `P`, `M : A ⟶ A`; `X = A* ⊗ A`, `X′ = A ⊗ A*`, `W = A ⊗ (A* ⊗ A)`; `b` is the
braiding, `a`, `a•` the associator and its adjoint inverse, `L`, `R` the unitors, `U` an identity 1-cell, `ν` the syllepsis,
`C = d.coev`, `C* = d.coevDual`, `E = d.ev`, `E* = d.evDual`; `𝖯`, `𝖯*`, `𝖰`, `𝖰*`, `tl`, `tl′`, `hd`, `hd′`, `λ₁`, `λ₂` are the half-frames and
the cells of `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Frame`.

* For an arbitrary strand `A` (no datum): `sxSrcPass c : R•_A ⊙ (U_A ⊗ c) ≅ L•_A ⊙ ((c ⊗ U_A) ⊙ b_{Y,A})` for a source `c : I ⟶ Y` and
  `sxSnkPass e : b_{A,Y} ⊙ ((e ⊗ U_A) ⊙ L_A) ≅ (U_A ⊗ e) ⊙ R_A` for a sink `e : Y ⟶ I` — abbreviations of `Cattrace.ZigzagBraided.zbSrcGen A c`,
  `Cattrace.ZigzagBraided.zbSnkGen A e` (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Gen`); `sxBoxTail e f` and `sxBoxHeadUp f c` — a 1-cell
  `f : A ⟶ A` through a tail `(U_A ⊗ e) ⊙ R_A` and through a head `R•_A ⊙ (U_A ⊗ c)` (the pseudonaturality of the right unitor,
  `runitNat`, `runitInvNaturality`, and `blockInterchange`); `sxSyllepsisLeft Z X Y : (U_Z ⊗ b_{X,Y}) ⊙ (U_Z ⊗ b_{Y,X}) ≅ U` — the
  syllepsis under `U_Z ⊗ −` (tensorator, `ν_{X,Y}`, unit constraint).
* `sxK d P = b_{A*,A} ⊙ (P ⊗ U_{A*}) : X ⟶ X′` and `sxK' d M = (M ⊗ U_{A*}) ⊙ b_{A,A*} : X′ ⟶ X`; the two frames
  `Y_L = sxFrameL d P M = (M ⊗ U_X) ⊙ (U_A ⊗ K) ⊙ b_{A,X′} ⊙ a` and `Y_R = sxFrameR d P M = a• ⊙ (K′ ⊗ U_A) ⊙ b_{X,A} ⊙ (P ⊗ U_X)`, both `W ⟶ W`.
* `sxT d P M : tl ≅ Y_L ⊙ 𝖯*` — `sxBoxTail`, the sink split under `U_A ⊗ −` (`sxSinkSplit`), `Cattrace.ZigzagBraided.zbSnk d.coevDual` inverted, the unit of `a`.
* `sxT' d P M : hd′ ≅ 𝖯 ⊙ Y_R` — `sxBoxHeadUp`, `Cattrace.ZigzagBraided.zbSrc`, an inverse tensorator, the unit of `a`.
* `sxU d P M : 𝖰* ⊙ Y_L ≅ hd` — `sxBoxHeadUp` inverted, a tensorator, `sxSrcPass`, the syllepsis `ν_{X′,A}`.
* `sxU' d P M : Y_R ⊙ 𝖰 ≅ tl′` — `sxBoxTail` inverted, `sxSnkPass` inverted, the syllepsis `ν_{X,A}`, a tensorator and one associator.
* `sxTheta d P M : Y_R ≅ Y_L` — an inverse tensorator, the counit of `a` inverted, `Cattrace.ZigzagBraided.zbTheta A* A A`, `Cattrace.ZigzagBraided.zbSyllepsisRight A A* A`,
  `Cattrace.ZigzagBraided.zpAssocInvIdRight M` inverted, the counit of `a`, `Cattrace.ZigzagBraided.zpAssocIdRight P` inverted, the square of `b` at `(U_A, P ⊗ U_{A*})`
  (`braidNat`) inverted, a tensorator.
* The pure-braid core, for two 0-cells `A`, `A′` and no datum: the words
  `sxCoreSrc A A' = b_{A′⊗A,A} ⊙ a•_{A,A′,A} ⊙ (b_{A,A′} ⊗ U_A)` and `sxCoreTgt A A' = (b_{A′,A} ⊗ U_A) ⊙ a_{A,A′,A} ⊙ b_{A,A′⊗A}`, 1-cells of
  `(A′ ⊗ A) ⊗ A`, and two isomorphisms between them: `sxCoreZeta A A'` (`Cattrace.ZigzagBraided.zbTheta A' A A`, the square of `b` at `(U_A, b_{A,A′})`
  inverted, `sxSyllepsisLeft A A' A`) and `sxCoreFrame A A'` (`ν_{A′⊗A,A}⁻¹`, the counit of `a` inverted, `Cattrace.ZigzagBraided.zbTheta A' A A`,
  `Cattrace.ZigzagBraided.zbSyllepsisRight A A' A`, the counit of `a`, the square of `b` at `(b_{A′,A}, U_A)` inverted, `ν_{A⊗A′,A}`).

The cells `Cattrace.ZigzagBraided.zbSnk`, `Cattrace.ZigzagBraided.zbSrc`, `Cattrace.ZigzagBraided.zbTheta`, `Cattrace.ZigzagBraided.zbSyllepsisRight` are those of
`Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic`, `Cattrace.ZigzagBraided.zpAssocIdRight`, `Cattrace.ZigzagBraided.zpAssocInvIdRight` those of
`Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger`.

## The propositions and the theorem

* (CORE) `SXCore A A'`: `sxCoreZeta A A' = sxCoreFrame A A'`.
* (SX-L) `SXL d P M`: `λ₁ = 𝖰* ◁ t ; u ▷ 𝖯*`. (SX-R) `SXR d P M`: `λ₂ = t′ ▷ 𝖰 ; 𝖯 ◁ u′`.
* (CURL) `SXCurl d P M`: `sxCurlFr d P M = 𝖯 ◁ t ; 𝖯 ◁ (θ⁻¹ ▷ 𝖯*) ; t′⁻¹ ▷ 𝖯*`.
  (CURL′) `SXCurl' d P M`: `sxCurlFr' d P M = u⁻¹ ▷ 𝖰 ; 𝖰* ◁ (θ⁻¹ ▷ 𝖰) ; 𝖰* ◁ u′`. Each of the four is written with its associator; they are
  the four hypotheses of `saddleExchange_of_frame` at the cells above.
* `saddleExchange_of_parts : SXL d P M → SXR d P M → SXCurl d P M → SXCurl' d P M → SaddleExchange d M P`.

**The class.** Everything is typed over and binds `SymmetricMonoidalBicategoryWeak`; the cells of the frame take `d : TwoDualizableData A`.

**Proof.** `saddleExchange_of_parts` is `saddleExchange_of_frame` at `sxT`, `sxT'`, `sxU`, `sxU'`, `sxTheta`. Nothing else is proved.

**Source.** No document states them; the propositions are the corners of the frame of this module, typed here.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

noncomputable section

/-! ### Structure cells for an arbitrary strand `A` (no datum) -/

section Strand

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}

/-- The strand past a SOURCE `c : I ⟶ Y`, through `u_A`: `R•_A ⊙ (U_A ⊗ c) ≅ L•_A ⊙ ((c ⊗ U_A) ⊙ b_{Y,A})` — `R• ≅ L• ⊙ b_{I,A}`
(`runitInv_iso_lunitInv_braidUnit`), the pseudonaturality of `b` at `(c, U_A)`. Only `b_{−,A}` occurs. NOT a definition of its own: an
abbreviation of `Cattrace.ZigzagBraided.zbSrcGen A c` (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Gen`, `Cattrace.ZigzagBraided.zbSrc` for an arbitrary
0-cell, `Cattrace.ZigzagBraided.zbSrc_eq_gen : zbSrc c = zbSrcGen A c := rfl`). -/
abbrev sxSrcPass {Y : B} (c : unitObj B ⟶ Y) :
    runitInv A ≫ (𝟙 A ⊗ₘ c) ≅ lunitInv A ≫ ((c ⊗ₘ 𝟙 A) ≫ braid Y A) :=
  Cattrace.ZigzagBraided.zbSrcGen A c

/-- The strand past a SINK `e : Y ⟶ I`, through `ζ_A`: `b_{A,Y} ⊙ ((e ⊗ U_A) ⊙ L_A) ≅ (U_A ⊗ e) ⊙ R_A` — the pseudonaturality of `b` at
`(U_A, e)`, `b_{A,I} ⊙ L ≅ R` (`braidUnitZetaIso`). Only `b_{A,−}` occurs. NOT a definition of its own: an abbreviation of
`Cattrace.ZigzagBraided.zbSnkGen A e` (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Gen`; `Cattrace.ZigzagBraided.zbSnk_eq_gen : zbSnk e = zbSnkGen A e := rfl`). -/
abbrev sxSnkPass {Y : B} (e : Y ⟶ unitObj B) :
    braid A Y ≫ ((e ⊗ₘ 𝟙 A) ≫ lunit A) ≅ (𝟙 A ⊗ₘ e) ≫ runit A :=
  Cattrace.ZigzagBraided.zbSnkGen A e

/-- A box through a lower tail: `((U_A ⊗ e) ⊙ R_A) ⊙ f ≅ (f ⊗ U_Y) ⊙ ((U_A ⊗ e) ⊙ R_A)` — the pseudonaturality of `R` at `f`
(`runitNat`), the interchange of the blocks `f` and `e` (the first two cells of `scalarBoxNat`). -/
def sxBoxTail {Y : B} (e : Y ⟶ unitObj B) (f : A ⟶ A) :
    ((𝟙 A ⊗ₘ e) ≫ runit A) ≫ f ≅ (f ⊗ₘ 𝟙 Y) ≫ ((𝟙 A ⊗ₘ e) ≫ runit A) :=
  Iso.refl (((𝟙 A ⊗ₘ e) ≫ runit A) ≫ f) ≪⊗≫
    whiskerLeftIso (𝟙 A ⊗ₘ e) (runitNat f).symm ≪⊗≫
    whiskerRightIso (blockInterchange f e) (runit A) ≪⊗≫
    Iso.refl ((f ⊗ₘ 𝟙 Y) ≫ ((𝟙 A ⊗ₘ e) ≫ runit A))

/-- A box through an upper head: `f ⊙ (R•_A ⊙ (U_A ⊗ c)) ≅ (R•_A ⊙ (U_A ⊗ c)) ⊙ (f ⊗ U_Y)` — the pseudonaturality of `R•` at `f`
(`runitInvNaturality`), the interchange of the blocks `f` and `c` (the last two cells of `scalarBoxNat`, inverted). -/
def sxBoxHeadUp {Y : B} (f : A ⟶ A) (c : unitObj B ⟶ Y) :
    f ≫ (runitInv A ≫ (𝟙 A ⊗ₘ c)) ≅ (runitInv A ≫ (𝟙 A ⊗ₘ c)) ≫ (f ⊗ₘ 𝟙 Y) :=
  Iso.refl (f ≫ (runitInv A ≫ (𝟙 A ⊗ₘ c))) ≪⊗≫
    whiskerRightIso (runitInvNaturality f) (𝟙 A ⊗ₘ c) ≪⊗≫
    whiskerLeftIso (runitInv A) (blockInterchange f c).symm ≪⊗≫
    Iso.refl ((runitInv A ≫ (𝟙 A ⊗ₘ c)) ≫ (f ⊗ₘ 𝟙 Y))

/-- The syllepsis under `U_Z ⊗ −`: `(U_Z ⊗ b_{X,Y}) ⊙ (U_Z ⊗ b_{Y,X}) ≅ U_{Z⊗(X⊗Y)}` (the tensorator, `1 ⊗ ν_{X,Y}`, the unit constraint;
the mirror of `Cattrace.ZigzagBraided.zbSyllepsisRight`). -/
def sxSyllepsisLeft (Z X Y : B) :
    (𝟙 Z ⊗ₘ braid X Y) ≫ (𝟙 Z ⊗ₘ braid Y X) ≅ 𝟙 (Z ⊗ (X ⊗ Y)) :=
  tensorLeftComp Z (braid X Y) (braid Y X) ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 Z)) (syllepsis X Y)) ≪≫ (tensorFun B).mapId (Z, X ⊗ Y)

end Strand

/-! ### The pure-braid core -/

section Core

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] (A A' : B)

/-- The source word of the core: `b_{A′⊗A,A} ⊙ a•_{A,A′,A} ⊙ (b_{A,A′} ⊗ U_A)` — the third strand jumps to the front over the pair, then
is swapped with the first strand of the pair. -/
abbrev sxCoreSrc : (A' ⊗ A) ⊗ A ⟶ (A' ⊗ A) ⊗ A :=
  braid (A' ⊗ A) A ≫ (assocInv A A' A ≫ (braid A A' ⊗ₘ 𝟙 A))

/-- The target word of the core: `(b_{A′,A} ⊗ U_A) ⊙ a_{A,A′,A} ⊙ b_{A,A′⊗A}` — the pair is swapped, then its new first strand jumps to
the back over the other two. -/
abbrev sxCoreTgt : (A' ⊗ A) ⊗ A ⟶ (A' ⊗ A) ⊗ A :=
  (braid A' A ⊗ₘ 𝟙 A) ≫ (assoc A A' A ≫ braid A (A' ⊗ A))

/-- **The core, as the cell ζ of `curl′` reads it** (the cells of `curl′`): `Θ_{A′,A,A}` (`Cattrace.ZigzagBraided.zbTheta`) on `b_{A′⊗A,A} ⊙ a•`, the second-slot
pseudonaturality `b_{(U_A, b_{A,A′})}` backwards, `1 ⊗ ν_{A′,A}`. -/
def sxCoreZeta : sxCoreSrc A A' ≅ sxCoreTgt A A' :=
  Iso.refl (braid (A' ⊗ A) A ≫ (assocInv A A' A ≫ (braid A A' ⊗ₘ 𝟙 A))) ≪⊗≫
    whiskerRightIso (Cattrace.ZigzagBraided.zbTheta A' A A) (braid A A' ⊗ₘ 𝟙 A) ≪⊗≫
    whiskerLeftIso ((braid A' A ⊗ₘ 𝟙 A) ≫ assoc A A' A ≫ (𝟙 A ⊗ₘ braid A' A)) (braidNat (𝟙 A) (braid A A')).symm ≪⊗≫
    whiskerLeftIso ((braid A' A ⊗ₘ 𝟙 A) ≫ assoc A A' A)
      (whiskerRightIso (sxSyllepsisLeft A A' A) (braid A (A' ⊗ A))) ≪⊗≫
    Iso.refl ((braid A' A ⊗ₘ 𝟙 A) ≫ (assoc A A' A ≫ braid A (A' ⊗ A)))

/-- **The core, as the frame reads it** (the cells of `sxU'`, `sxTheta`, `sxU` without their events and boxes): `ν_{A′⊗A,A}⁻¹` inserted
behind, the counit of `a` inverted, `Θ_{A′,A,A}` on the inserted `b_{A′⊗A,A} ⊙ a•`, `ν_{A,A′} ⊗ 1`, the counit of `a`, the first-slot
pseudonaturality `b_{(b_{A′,A}, U_A)}` backwards, `ν_{A⊗A′,A}`. -/
def sxCoreFrame : sxCoreSrc A A' ≅ sxCoreTgt A A' :=
  Iso.refl (braid (A' ⊗ A) A ≫ (assocInv A A' A ≫ (braid A A' ⊗ₘ 𝟙 A))) ≪⊗≫
    whiskerLeftIso (braid (A' ⊗ A) A ≫ assocInv A A' A ≫ (braid A A' ⊗ₘ 𝟙 A)) (syllepsis (A' ⊗ A) A).symm ≪⊗≫
    whiskerLeftIso (braid (A' ⊗ A) A ≫ assocInv A A' A ≫ (braid A A' ⊗ₘ 𝟙 A) ≫ braid (A' ⊗ A) A)
      (whiskerRightIso (assocCounit A A' A).symm (braid A (A' ⊗ A))) ≪⊗≫
    whiskerLeftIso (braid (A' ⊗ A) A ≫ assocInv A A' A ≫ (braid A A' ⊗ₘ 𝟙 A))
      (whiskerRightIso (Cattrace.ZigzagBraided.zbTheta A' A A) (assoc A A' A ≫ braid A (A' ⊗ A))) ≪⊗≫
    whiskerLeftIso (braid (A' ⊗ A) A ≫ assocInv A A' A)
      (whiskerRightIso (Cattrace.ZigzagBraided.zbSyllepsisRight A A' A)
        (assoc A A' A ≫ (𝟙 A ⊗ₘ braid A' A) ≫ braid A (A ⊗ A') ≫ assoc A A' A ≫ braid A (A' ⊗ A))) ≪⊗≫
    whiskerLeftIso (braid (A' ⊗ A) A)
      (whiskerRightIso (assocCounit A A' A) ((𝟙 A ⊗ₘ braid A' A) ≫ braid A (A ⊗ A') ≫ assoc A A' A ≫ braid A (A' ⊗ A))) ≪⊗≫
    whiskerRightIso (braidNat (braid A' A) (𝟙 A)).symm (braid A (A ⊗ A') ≫ assoc A A' A ≫ braid A (A' ⊗ A)) ≪⊗≫
    whiskerLeftIso (braid A' A ⊗ₘ 𝟙 A)
      (whiskerRightIso (syllepsis (A ⊗ A') A) (assoc A A' A ≫ braid A (A' ⊗ A))) ≪⊗≫
    Iso.refl ((braid A' A ⊗ₘ 𝟙 A) ≫ (assoc A A' A ≫ braid A (A' ⊗ A)))

/-- **(CORE), the pure-braid core of the saddle exchange** (a proposition; NOT proved here). Two isomorphisms
`b_{A′⊗A,A} ⊙ a• ⊙ (b_{A,A′} ⊗ U_A) ≅ (b_{A′,A} ⊗ U_A) ⊙ a ⊙ b_{A,A′⊗A}` of 1-cells of `(A′ ⊗ A) ⊗ A` agree: the one made of `Θ_{A′,A,A}`,
`b_{(U_A, b_{A,A′})}` and `ν_{A′,A}` (how the cell ζ of `curl′` turns the kink), and the one made of `ν_{A′⊗A,A}⁻¹`, `Θ_{A′,A,A}`, `ν_{A,A′}`,
`b_{(b_{A′,A}, U_A)}` and `ν_{A⊗A′,A}` (how the frame turns it). No event, no box, no datum. -/
def SXCore : Prop := sxCoreZeta A A' = sxCoreFrame A A'

end Core

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (P M : A ⟶ A)

/-! ### The frames -/

/-- `K = b′ ⊙ X_P : A* ⊗ A ⟶ A ⊗ A*`: the common middle of the sink `F_P = K ⊙ C*` and of the source `E* ⊙ K`. -/
abbrev sxK : d.dual ⊗ A ⟶ A ⊗ d.dual := braid d.dual A ≫ (P ⊗ₘ 𝟙 d.dual)

/-- `K′ = X_M ⊙ b : A ⊗ A* ⟶ A* ⊗ A`: the common middle of the source `G_M = C ⊙ K′` and of the sink `K′ ⊙ E`. -/
abbrev sxK' : A ⊗ d.dual ⟶ d.dual ⊗ A := (M ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual

/-- **The left frame** `Y_L = (M ⊗ U_X) ⊙ (U_A ⊗ K) ⊙ b_{A,X′} ⊙ a : W ⟶ W`. -/
abbrev sxFrameL : A ⊗ (d.dual ⊗ A) ⟶ A ⊗ (d.dual ⊗ A) :=
  (M ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((𝟙 A ⊗ₘ sxK d P) ≫ (braid A (A ⊗ d.dual) ≫ assoc A d.dual A))

/-- **The right frame** `Y_R = a• ⊙ (K′ ⊗ U_A) ⊙ b_{X,A} ⊙ (P ⊗ U_X) : W ⟶ W`. -/
abbrev sxFrameR : A ⊗ (d.dual ⊗ A) ⟶ A ⊗ (d.dual ⊗ A) :=
  assocInv A d.dual A ≫ ((sxK' d M ⊗ₘ 𝟙 A) ≫ (braid (d.dual ⊗ A) A ≫ (P ⊗ₘ 𝟙 (d.dual ⊗ A))))

/-- The sink `F_P` under `U_A ⊗ −`, split as `K ⊙ C*`: one associator of `B` and the tensorator. -/
def sxSinkSplit : 𝟙 A ⊗ₘ genSink d P ≅ (𝟙 A ⊗ₘ sxK d P) ≫ (𝟙 A ⊗ₘ d.coevDual) :=
  (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A)) (α_ (braid d.dual A) (P ⊗ₘ 𝟙 d.dual) d.coevDual).symm) ≪≫
    (tensorLeftComp A (sxK d P) d.coevDual).symm

/-- **`t`**, the tail conversion at the corner `(𝖯, 𝖯*)`: `tl = ((U ⊗ F_P)R) ⊙ M ≅ Y_L ⊙ 𝖯*` — `M` through the tail (`sxBoxTail`), the sink
split as `K ⊙ C*` (`sxSinkSplit`), the strand past the sink `C*` THROUGH `ζ_A` (`Cattrace.ZigzagBraided.zbSnk`, inverted), the unit of `a`. -/
def sxT : sxTailLo d P M ≅ sxFrameL d P M ≫ d.splitPStar :=
  sxBoxTail (genSink d P) M ≪⊗≫
    whiskerLeftIso (M ⊗ₘ 𝟙 (d.dual ⊗ A)) (whiskerRightIso (sxSinkSplit d P) (runit A)) ≪⊗≫
    whiskerLeftIso ((M ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ sxK d P)) (Cattrace.ZigzagBraided.zbSnk d.coevDual).symm ≪⊗≫
    whiskerLeftIso ((M ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ sxK d P) ≫ braid A (A ⊗ d.dual))
      (whiskerRightIso (assocUnit A d.dual A) ((d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≪⊗≫
    Iso.refl (((M ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((𝟙 A ⊗ₘ sxK d P) ≫ (braid A (A ⊗ d.dual) ≫ assoc A d.dual A))) ≫
      (assocInv A d.dual A ≫ ((d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))

/-- **`t′`**, the head conversion at the corner `(𝖯, 𝖯*)`: `hd′ = P ⊙ (R•(U ⊗ G_M)) ≅ 𝖯 ⊙ Y_R` — `P` through the head (`sxBoxHeadUp`), the
strand past the source `G_M` THROUGH `u_A` (`Cattrace.ZigzagBraided.zbSrc`), the source split as `C ⊙ K′` (the tensorator), the unit of `a`. -/
def sxT' : sxHeadUp d P M ≅ d.splitP ≫ sxFrameR d P M :=
  sxBoxHeadUp P (genSource d M) ≪⊗≫
    whiskerRightIso (Cattrace.ZigzagBraided.zbSrc (genSource d M)) (P ⊗ₘ 𝟙 (d.dual ⊗ A)) ≪⊗≫
    whiskerLeftIso (lunitInv A) (whiskerRightIso (tensorRightComp d.coev (sxK' d M) A).symm
      (braid (d.dual ⊗ A) A ≫ (P ⊗ₘ 𝟙 (d.dual ⊗ A)))) ≪⊗≫
    whiskerLeftIso (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A)) (whiskerRightIso (assocUnit A d.dual A)
      ((sxK' d M ⊗ₘ 𝟙 A) ≫ (braid (d.dual ⊗ A) A ≫ (P ⊗ₘ 𝟙 (d.dual ⊗ A))))) ≪⊗≫
    Iso.refl (((lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A)) ≫ assoc A d.dual A) ≫
      (assocInv A d.dual A ≫ ((sxK' d M ⊗ₘ 𝟙 A) ≫ (braid (d.dual ⊗ A) A ≫ (P ⊗ₘ 𝟙 (d.dual ⊗ A))))))

/-- **`u`**, the head conversion at the corner `(𝖰*, 𝖰)`: `𝖰* ⊙ Y_L ≅ hd = M ⊙ (L•((E* ⊙ K) ⊗ U)a)` — `M` out through `𝖰*` (`sxBoxHeadUp`
inverted), the tensorator at `(E*, K)`, the strand past the source `E* ⊙ K` THROUGH `u_A` (`sxSrcPass`), then the syllepsis
`ν_{X′,A} : b_{X′,A} ⊙ b_{A,X′} ≅ 1`. -/
def sxU : d.splitQStar ≫ sxFrameL d P M ≅ sxHeadLo d P M :=
  Iso.refl ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫
      ((M ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((𝟙 A ⊗ₘ sxK d P) ≫ (braid A (A ⊗ d.dual) ≫ assoc A d.dual A)))) ≪⊗≫
    whiskerRightIso (sxBoxHeadUp M d.evDual).symm ((𝟙 A ⊗ₘ sxK d P) ≫ (braid A (A ⊗ d.dual) ≫ assoc A d.dual A)) ≪⊗≫
    whiskerLeftIso (M ≫ runitInv A)
      (whiskerRightIso (tensorLeftComp A d.evDual (sxK d P)) (braid A (A ⊗ d.dual) ≫ assoc A d.dual A)) ≪⊗≫
    whiskerLeftIso M
      (whiskerRightIso (sxSrcPass (A := A) (d.evDual ≫ sxK d P)) (braid A (A ⊗ d.dual) ≫ assoc A d.dual A)) ≪⊗≫
    whiskerLeftIso (M ≫ lunitInv A ≫ ((d.evDual ≫ sxK d P) ⊗ₘ 𝟙 A))
      (whiskerRightIso (syllepsis (A ⊗ d.dual) A) (assoc A d.dual A)) ≪⊗≫
    Iso.refl (M ≫ (lunitInv A ≫ (((d.evDual ≫ sxK d P) ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)))

/-- **`u′`**, the tail conversion at the corner `(𝖰*, 𝖰)`: `Y_R ⊙ 𝖰 ≅ tl′ = (a•((X_M b E) ⊗ U)L) ⊙ P` — `P` out through `𝖰` (`sxBoxTail`
inverted), the strand past the sink `E` THROUGH `ζ_A` (`sxSnkPass`, inverted), then the syllepsis `ν_{X,A} : b_{X,A} ⊙ b_{A,X} ≅ 1`, the
tensorator at `(K′, E)` and one associator of `B`. -/
def sxU' : sxFrameR d P M ≫ d.splitQ ≅ sxTailUp d P M :=
  Iso.refl ((assocInv A d.dual A ≫ ((sxK' d M ⊗ₘ 𝟙 A) ≫ (braid (d.dual ⊗ A) A ≫ (P ⊗ₘ 𝟙 (d.dual ⊗ A))))) ≫
      ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≪⊗≫
    whiskerLeftIso (assocInv A d.dual A ≫ (sxK' d M ⊗ₘ 𝟙 A) ≫ braid (d.dual ⊗ A) A) (sxBoxTail d.ev P).symm ≪⊗≫
    whiskerLeftIso (assocInv A d.dual A ≫ (sxK' d M ⊗ₘ 𝟙 A) ≫ braid (d.dual ⊗ A) A)
      (whiskerRightIso (sxSnkPass (A := A) d.ev).symm P) ≪⊗≫
    whiskerLeftIso (assocInv A d.dual A ≫ (sxK' d M ⊗ₘ 𝟙 A))
      (whiskerRightIso (syllepsis (d.dual ⊗ A) A) (((d.ev ⊗ₘ 𝟙 A) ≫ lunit A) ≫ P)) ≪⊗≫
    whiskerLeftIso (assocInv A d.dual A)
      (whiskerRightIso (tensorRightComp (sxK' d M) d.ev A ≪≫
        (tensorFun B).map₂Iso (Iso.prod (α_ (M ⊗ₘ 𝟙 d.dual) (braid A d.dual) d.ev) (Iso.refl (𝟙 A)))) (lunit A ≫ P)) ≪⊗≫
    Iso.refl ((assocInv A d.dual A ≫ ((lambdaEshRest d M ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ P)

/-- **`θ`**, the two frames compared: `Y_R ≅ Y_L` — the tensorator at `(X_M, b)`, the counit of `a` inverted, `Θ_{A*,A,A}` on
`b_{X,A} ⊙ a•` (`Cattrace.ZigzagBraided.zbTheta`), `ν_{A,A*} ⊗ 1` (`Cattrace.ZigzagBraided.zbSyllepsisRight`), `M` through `a•` (`Cattrace.ZigzagBraided.zpAssocInvIdRight`), the counit of
`a`, `P` through `a` (`Cattrace.ZigzagBraided.zpAssocIdRight`) and through `b_{A,X′}` (`braidNat (𝟙 A) X_P`), the tensorator at `(b′, X_P)`. -/
def sxTheta : sxFrameR d P M ≅ sxFrameL d P M :=
  Iso.refl (assocInv A d.dual A ≫ ((sxK' d M ⊗ₘ 𝟙 A) ≫ (braid (d.dual ⊗ A) A ≫ (P ⊗ₘ 𝟙 (d.dual ⊗ A))))) ≪⊗≫
    whiskerLeftIso (assocInv A d.dual A)
      (whiskerRightIso (tensorRightComp (M ⊗ₘ 𝟙 d.dual) (braid A d.dual) A).symm
        (braid (d.dual ⊗ A) A ≫ (P ⊗ₘ 𝟙 (d.dual ⊗ A)))) ≪⊗≫
    whiskerLeftIso (assocInv A d.dual A ≫ ((M ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 A) ≫ (braid A d.dual ⊗ₘ 𝟙 A) ≫ braid (d.dual ⊗ A) A)
      (whiskerRightIso (assocCounit A d.dual A).symm (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≪⊗≫
    whiskerLeftIso (assocInv A d.dual A ≫ ((M ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 A) ≫ (braid A d.dual ⊗ₘ 𝟙 A))
      (whiskerRightIso (Cattrace.ZigzagBraided.zbTheta d.dual A A) (assoc A d.dual A ≫ (P ⊗ₘ 𝟙 (d.dual ⊗ A)))) ≪⊗≫
    whiskerLeftIso (assocInv A d.dual A ≫ ((M ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 A))
      (whiskerRightIso (Cattrace.ZigzagBraided.zbSyllepsisRight A d.dual A)
        (assoc A d.dual A ≫ (𝟙 A ⊗ₘ braid d.dual A) ≫ braid A (A ⊗ d.dual) ≫ assoc A d.dual A ≫
          (P ⊗ₘ 𝟙 (d.dual ⊗ A)))) ≪⊗≫
    whiskerRightIso (Cattrace.ZigzagBraided.zpAssocInvIdRight M d.dual A).symm
      (assoc A d.dual A ≫ (𝟙 A ⊗ₘ braid d.dual A) ≫ braid A (A ⊗ d.dual) ≫ assoc A d.dual A ≫
        (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≪⊗≫
    whiskerLeftIso (M ⊗ₘ 𝟙 (d.dual ⊗ A))
      (whiskerRightIso (assocCounit A d.dual A)
        ((𝟙 A ⊗ₘ braid d.dual A) ≫ braid A (A ⊗ d.dual) ≫ assoc A d.dual A ≫ (P ⊗ₘ 𝟙 (d.dual ⊗ A)))) ≪⊗≫
    whiskerLeftIso ((M ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ braid d.dual A) ≫ braid A (A ⊗ d.dual))
      (Cattrace.ZigzagBraided.zpAssocIdRight P d.dual A).symm ≪⊗≫
    whiskerLeftIso ((M ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ braid d.dual A))
      (whiskerRightIso (braidNat (𝟙 A) (P ⊗ₘ 𝟙 d.dual)).symm (assoc A d.dual A)) ≪⊗≫
    whiskerLeftIso (M ⊗ₘ 𝟙 (d.dual ⊗ A))
      (whiskerRightIso (tensorLeftComp A (braid d.dual A) (P ⊗ₘ 𝟙 d.dual)) (braid A (A ⊗ d.dual) ≫ assoc A d.dual A)) ≪⊗≫
    Iso.refl ((M ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((𝟙 A ⊗ₘ sxK d P) ≫ (braid A (A ⊗ d.dual) ≫ assoc A d.dual A)))

/-! ### The four corner propositions -/

/-- **(SX-L), the corner `(𝖰*, 𝖯*)`** (a proposition; NOT proved here): `λ₁ = (𝖰* ◁ t) ; (u ▷ 𝖯*)` — the left column's way from the first
merger to the second (the frame closed to the scalar box of `⟨⟨P⟩⟩ = E* ⊙ K ⊙ C*`, the box carried past `M`, the WHOLE closed loop carried
to the other side of the strand through `u_A`, split as `(E* ⊙ K) | C*`) is the frame's way (`C*` passes the strand through `ζ_A`, `M`
leaves through `𝖰*`, `E* ⊙ K` passes through `u_A`, `ν_{X′,A}`). -/
def SXL : Prop :=
  (sxLam1 d P M).hom =
    d.splitQStar ◁ (sxT d P M).hom ≫ (α_ d.splitQStar (sxFrameL d P M) d.splitPStar).inv ≫ (sxU d P M).hom ▷ d.splitPStar

/-- **(SX-R), the corner `(𝖯, 𝖰)`** (a proposition; NOT proved here): `λ₂ = (t′ ▷ 𝖰) ; (𝖯 ◁ u′)` — the right column's way from the first
merger to the second (the frame closed to the scalar box of `⟨M⟩ = C ⊙ K′ ⊙ E`, the box carried back past `P`, the WHOLE closed loop
carried to the other side of the strand through `ζ_A`, split as `C | (K′ ⊙ E)`) is the frame's way (`P` enters through the head, `G_M`
passes the strand through `u_A`, `P` leaves through `𝖰`, `E` passes through `ζ_A`, `ν_{X,A}`). -/
def SXR : Prop :=
  (sxLam2 d P M).hom =
    (sxT' d P M).hom ▷ d.splitQ ≫ (α_ d.splitP (sxFrameR d P M) d.splitQ).hom ≫ d.splitP ◁ (sxU' d P M).hom

/-- **(CURL), the corner `(𝖯, 𝖯*)`** (a proposition; NOT proved here): the cell `curl` between the half-frame forms is
`(𝖯 ◁ t) ; (𝖯 ◁ θ⁻¹ ▷ 𝖯*) ; (t′⁻¹ ▷ 𝖯*)`. Both sides hold the same braid cells (`Cattrace.ZigzagBraided.zbSnk d.coevDual`, `Θ_{A*,A,A}`, `ν_{A,A*}`,
`Cattrace.ZigzagBraided.zbSrc (genSource d M)`); they differ by the routes of the boxes and by bookkeeping. -/
def SXCurl : Prop :=
  (sxCurlFr d P M).hom =
    d.splitP ◁ (sxT d P M).hom ≫ d.splitP ◁ ((sxTheta d P M).inv ▷ d.splitPStar) ≫
      (α_ d.splitP (sxFrameR d P M) d.splitPStar).inv ≫ (sxT' d P M).inv ▷ d.splitPStar

/-- **(CURL′), the corner `(𝖰*, 𝖰)`** (a proposition; NOT proved here): the cell `curl′` between the half-frame forms is
`(u⁻¹ ▷ 𝖰) ; (𝖰* ◁ θ⁻¹ ▷ 𝖰) ; (𝖰* ◁ u′)`. THE BRAID CONTENT OF (SX) IS HERE: after the events `E*`, `E` are taken off by the interchange law
(both sides pass `E*` by `sxSrcPass`, `E` by `sxSnkPass`) and the boxes by their passenger squares, it is the pure-braid core `SXCore A A*`. -/
def SXCurl' : Prop :=
  (sxCurlFr' d P M).hom =
    (sxU d P M).inv ▷ d.splitQ ≫ (α_ d.splitQStar (sxFrameL d P M) d.splitQ).hom ≫
      d.splitQStar ◁ ((sxTheta d P M).inv ▷ d.splitQ) ≫ d.splitQStar ◁ (sxU' d P M).hom

/-- **(SX) from the four corner propositions** (the concrete reduction): `saddleExchange_of_frame` at the frame of this file. -/
theorem saddleExchange_of_parts (hL : SXL d P M) (hR : SXR d P M) (hc : SXCurl d P M) (hc' : SXCurl' d P M) :
    SaddleExchange d M P :=
  saddleExchange_of_frame d P M (sxT d P M) (sxT' d P M) (sxU d P M) (sxU' d P M) (sxTheta d P M) hL hR hc hc'

end

end TwoDualizableData

end Cattrace
