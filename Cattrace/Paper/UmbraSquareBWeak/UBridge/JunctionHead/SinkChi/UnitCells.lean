import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Struct

/-!
# The sink square at `χ` cut into sub-squares: the unit-level cells and five propositions

Eleven definitions and five propositions, no proof (typed by SHEAF G4 hand UG, 2026-12-02): `Cattrace.natPaste` for any bicategory, the others in the
namespace `Cattrace.BraidedMonoidalBicategory` over a symmetric weak monoidal bicategory. Throughout, `V`, `R`, `R'` are 0-cells and `e : V ⟶ I`,
`f : R ⊗ R' ⟶ I` arbitrary 1-cells (two sinks; no triangle 2-cell is assumed). Notation: `I` is the unit 0-cell, `U_X` the identity 1-cell of `X`,
`a`, `a•` the associator and its adjoint inverse, `b` the braiding and `b_{(f,g)} = braidNat f g` its pseudonaturality cell, `lunit`, `runit` the
unitors, `u_X = braidUnitUIso X : b_{I,X} ⊙ runit X ≅ lunit X` the unit cell of the braiding (`Cattrace.Bicategory.Monoidal.BraidingUnit`), `ν` the
syllepsis, `⊙` composition in diagrammatic order.

**The letters.** (N-χ) is the proposition `SinkChiSquare e f` of the statement module
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi`), the sink square at `χ`: `sinkOverTensor e f` (the sink `e` carried over the block
`R ⊗ R'`) followed by `chiStep V R R'` equals `sinkChiRhs e f` (the sink carried over `R`, then `ν_{R,R'}⁻¹`, then `R ⊗ sink` carried back over `R'`),
where `chiStep V R R' : a_{V,R,R'} ⊙ b_{V,R⊗R'} ≅ (b_{V,R} ⊗ U_{R'}) ⊙ chiTail V R R'` is the cell `χ`. (N-L) is `SinkOverTensorNat e f`, (N-R) is
`SinkChiRhsNat e f`, (S1) is `SinkUnitSquare g`, (S3) is `SinkChiUnitCore R R'` and (U) is `SinkChiUnitSquare f` — the five propositions of
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitCells`, the sub-squares into which (N-χ) is cut; (S2) is the modification property
of `χ` in its variable `V` (`chiStep_isModif`, `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.Assembly`). The declaration docstrings
use these names.

* `Cattrace.natPaste E P σ m` (any bicategory), for `P : s₀ ≅ sI ⊙ g ⊙ l`, `σ : E ⊙ sI ≅ sV ⊙ y`, `m : y ⊙ g ≅ g'` — the 2-isomorphism
  `E ⊙ s₀ ≅ sV ⊙ g' ⊙ l` made of `E ◁ P`, `σ ▷ (g ⊙ l)` and `sV ◁ (m ▷ l)`: a unit-level cell, then the carried 1-cell through the word, then a
  merger.
* `chiSrcNat w R R'`, `chiTgtNat w R R'`, for `w : V ⟶ V₁` — the pseudonaturality cells at `w` of the source word `a_{−,R,R'} ⊙ b_{−,R⊗R'}` and of the
  target word `(b_{−,R} ⊗ U_{R'}) ⊙ chiTail − R R'` of `chiStep − R R'`: pastings (`compNat`, `whiskerNatRight`,
  `Cattrace.Bicategory.Monoidal.Struct`) of the cells `assocNat`, `assocInvNat`, `braidNat`.
* `sinkMerge f e : ((U_R ⊗ U_{R'}) ⊗ e) ⊙ (f ⊗ U_I) ≅ f ⊗ e` — the carried event meets the sink: `tensorIdLeft R R' e`, then `unitBlockMerge f e`
  (`Cattrace.Bicategory.Monoidal.ShadowRearrangement`).
* at `V = I`, without the event `e`: `sinkOverTensorUnit f` and `sinkChiRhsUnit f` (with its tail `sinkBackTailUnit f`), two 2-isomorphisms from
  `(lunit R ⊗ U_{R'}) ⊙ f` — the two sides of (N-χ) at the unit; the second holds `ν_{R,R'}⁻¹` (`nuStep f` of the statement module), the first no
  syllepsis.
* without the sink `f`: `sinkChiUnitLhs R R'` and `sinkChiUnitRhs R R'`, two 2-isomorphisms
  `lunit R ⊗ U_{R'} ≅ ((b_{I,R} ⊗ U_{R'}) ⊙ chiTail I R R') ⊙ runit (R ⊗ R')` — the first through `u_{R⊗R'}⁻¹` and `chiStep I R R'`, the second
  through `(u_R ⊗ U_{R'})⁻¹`, `ν_{R,R'}⁻¹` and `braidNat (runit R) (𝟙 R')`.
* `sinkUnitBeta g`, `sinkUnitU g : lunit W ⊙ g ≅ b_{I,W} ⊙ (g ⊗ U_I) ⊙ lunit I`, for a sink `g : W ⟶ I` — the unit cell `u_W` carried along the sink,
  in two forms: `(lunitNat g)⁻¹`, `braidUnitLunitIso⁻¹`, `braidNat (𝟙 I) g`; and `u_W⁻¹`, `(runitNat g)⁻¹`, `unitorsAgreeIso⁻¹`.
* the propositions (no proof here): **(N-L)** `SinkOverTensorNat e f` — `sinkOverTensor e f` equals `natPaste` of `sinkOverTensorUnit f`,
  `chiSrcNat e R R'` and `sinkMerge f e` at `E = (e ⊗ U_R) ⊗ U_{R'}`; **(N-R)** `SinkChiRhsNat e f` — `sinkChiRhs e f` equals `natPaste` of
  `sinkChiRhsUnit f`, `chiTgtNat e R R'` and `sinkMerge f e`; **(S1)** `SinkUnitSquare g` — `sinkUnitBeta g = sinkUnitU g`; **(S3)**
  `SinkChiUnitCore R R'` — `sinkChiUnitLhs R R' = sinkChiUnitRhs R R'`; **(U)** `SinkChiUnitSquare f` — `sinkOverTensorUnit f` followed by
  `chiStep I R R'` equals `sinkChiRhsUnit f`.

**Where they are proved.** (N-L): `sinkOverTensorNat` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.OverTensorNat`). (N-R):
`sinkChiRhsNat` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.RhsNat`). (S1): `sinkUnitSquare`, and (U) from (S3):
`sinkChiUnitSquare_of_unitCore` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitSquare`). (S3) from the combined unit leaf:
`sinkChiUnitCore_of_runitTensor` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitCore`). (N-χ) from these: `sinkChiSquare`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.Closed`).

**The class.** The declarations of the namespace `Cattrace.BraidedMonoidalBicategory` bind `SymmetricMonoidalBicategoryWeak B`, as the statement
module does.

**Source.** No document states them; they are the cut of the proposition (N-χ), which is unchanged in the statement module.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

/-- **A unit-level cell, then the carried 1-cell through the word** (any bicategory): `E ◁ P`, `σ ▷ (g ⊙ l)`, `sV ◁ (m ▷ l)`. -/
def natPaste {C : Type u} [Bicategory.{w, v} C] {A₀ A₁ B₀ B₁ M Z : C} (E : A₀ ⟶ A₁) {s₀ : A₁ ⟶ Z} {sI : A₁ ⟶ B₁}
    {sV : A₀ ⟶ B₀} {y : B₀ ⟶ B₁} {g : B₁ ⟶ M} {g' : B₀ ⟶ M} {l : M ⟶ Z}
    (P : s₀ ≅ sI ≫ g ≫ l) (σ : E ≫ sI ≅ sV ≫ y) (m : y ≫ g ≅ g') : E ≫ s₀ ≅ sV ≫ g' ≫ l :=
  whiskerLeftIso E P ≪⊗≫ whiskerRightIso σ (g ≫ l) ≪⊗≫ whiskerLeftIso sV (whiskerRightIso m l) ≪⊗≫ Iso.refl (sV ≫ g' ≫ l)

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

section Nat

variable {V V₁ : B} (w : V ⟶ V₁) (R R' : B)

/-- The pseudonaturality cell at `w` of the source word `a_{−,R,R'} ⊙ b_{−,R⊗R'}` of `chiStep − R R'`. -/
def chiSrcNat :
    ((w ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (assoc V₁ R R' ≫ braid V₁ (R ⊗ R')) ≅
      (assoc V R R' ≫ braid V (R ⊗ R')) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ w) :=
  compNat (assocNat w (𝟙 R) (𝟙 R')) (braidNat w (𝟙 R ⊗ₘ 𝟙 R'))

/-- The pseudonaturality cell at `w` of the target word `(b_{−,R} ⊗ U_{R'}) ⊙ chiTail − R R'` of `chiStep − R R'`. -/
def chiTgtNat :
    ((w ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ ((braid V₁ R ⊗ₘ 𝟙 R') ≫ chiTail V₁ R R') ≅
      ((braid V R ⊗ₘ 𝟙 R') ≫ chiTail V R R') ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ w) :=
  compNat (whiskerNatRight (braidNat w (𝟙 R)) (𝟙 R'))
    (compNat (braidNat (𝟙 R ⊗ₘ w) (𝟙 R'))
      (compNat (assocInvNat (𝟙 R') (𝟙 R) w) (whiskerNatRight (braidNat (𝟙 R') (𝟙 R)) w)))

end Nat

variable {V R R' : B}

/-- The carried event meets the sink: `((U_R ⊗ U_{R'}) ⊗ e) ⊙ (f ⊗ U_I) ≅ f ⊗ e` (`tensorIdLeft`, `unitBlockMerge`). -/
def sinkMerge (f : R ⊗ R' ⟶ unitObj B) (e : V ⟶ unitObj B) :
    ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ e) ≫ (f ⊗ₘ 𝟙 (unitObj B)) ≅ f ⊗ₘ e :=
  whiskerRightIso (tensorIdLeft R R' e) (f ⊗ₘ 𝟙 (unitObj B)) ≪≫ unitBlockMerge f e

section UnitLevel

variable (f : R ⊗ R' ⟶ unitObj B)

/-- **The left side of (N-χ) at the unit, without the event**: the unit of `a_{I,R,R'}`, `leftTwoUnitorAssocInv R R'`, `(lunitNat f)⁻¹`,
`(braidUnitLunitIso)⁻¹`, `braidNat (𝟙 I) f`. No syllepsis. -/
def sinkOverTensorUnit :
    (lunit R ⊗ₘ 𝟙 R') ≫ f ≅
      (assoc (unitObj B) R R' ≫ braid (unitObj B) (R ⊗ R')) ≫ (f ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocUnit (unitObj B) R R') ((lunit R ⊗ₘ 𝟙 R') ≫ f) ≪⊗≫
    whiskerLeftIso (assoc (unitObj B) R R') (whiskerRightIso (leftTwoUnitorAssocInv R R') f) ≪⊗≫
    whiskerLeftIso (assoc (unitObj B) R R') (lunitNat f).symm ≪⊗≫
    whiskerLeftIso (assoc (unitObj B) R R' ≫ (𝟙 (unitObj B) ⊗ₘ f)) (braidUnitLunitIso (B := B)).symm ≪⊗≫
    whiskerLeftIso (assoc (unitObj B) R R') (whiskerRightIso (braidNat (𝟙 (unitObj B)) f) (lunit (unitObj B))) ≪⊗≫
    Iso.refl _

/-- The evaluator cells behind `b_{R⊗I,R'}` at the unit: the counit of `a_{R',R,I}` inverted, `(rightTwoUnitor R' R)⁻¹`,
`(runitNat b_{R',R})⁻¹`, `(runitNat f)⁻¹`, `υ⁻¹`. Structure only. -/
def sinkBackTailUnit :
    (𝟙 R' ⊗ₘ runit R) ≫ braid R' R ≫ f ≅
      assocInv R' R (unitObj B) ≫ (braid R' R ⊗ₘ 𝟙 (unitObj B)) ≫ (f ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocCounit R' R (unitObj B)).symm ((𝟙 R' ⊗ₘ runit R) ≫ braid R' R ≫ f) ≪⊗≫
    whiskerLeftIso (assocInv R' R (unitObj B)) (whiskerRightIso (rightTwoUnitor R' R).symm (braid R' R ≫ f)) ≪⊗≫
    whiskerLeftIso (assocInv R' R (unitObj B)) (whiskerRightIso (runitNat (braid R' R)).symm f) ≪⊗≫
    whiskerLeftIso (assocInv R' R (unitObj B) ≫ (braid R' R ⊗ₘ 𝟙 (unitObj B))) (runitNat f).symm ≪⊗≫
    whiskerLeftIso (assocInv R' R (unitObj B) ≫ (braid R' R ⊗ₘ 𝟙 (unitObj B)) ≫ (f ⊗ₘ 𝟙 (unitObj B)))
      (unitorsAgreeIso (B := B)).symm ≪⊗≫
    Iso.refl _

/-- **The right side of (N-χ) at the unit, without the event**: `u_R⁻¹ ⊗ U_{R'}` (`trComp₂₁`, inverted), `nuStep f`,
`braidNat (runit R) (𝟙 R')`, `sinkBackTailUnit f`. Syllepsis `ν_{R,R'}⁻¹`. -/
def sinkChiRhsUnit :
    (lunit R ⊗ₘ 𝟙 R') ≫ f ≅
      ((braid (unitObj B) R ⊗ₘ 𝟙 R') ≫ chiTail (unitObj B) R R') ≫ (f ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (trComp₂₁ (braidUnitUIso R) R').symm f ≪⊗≫
    whiskerLeftIso ((braid (unitObj B) R ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R')) (nuStep f) ≪⊗≫
    whiskerLeftIso (braid (unitObj B) R ⊗ₘ 𝟙 R')
      (whiskerRightIso (braidNat (runit R) (𝟙 R')) (braid R' R ≫ f)) ≪⊗≫
    whiskerLeftIso ((braid (unitObj B) R ⊗ₘ 𝟙 R') ≫ braid (R ⊗ unitObj B) R') (sinkBackTailUnit f) ≪⊗≫
    Iso.refl _

variable (R R')

/-- **The left side of the unit core**: the unit of `a_{I,R,R'}`, `leftTwoUnitorAssocInv R R'`, `u_{R⊗R'}⁻¹`, `chiStep I R R'` before
`R_{R⊗R'}`. Syllepsis `ν_{R,R'}⁻¹ ⊗ U_I` (in `chiStep`). -/
def sinkChiUnitLhs :
    lunit R ⊗ₘ 𝟙 R' ≅ ((braid (unitObj B) R ⊗ₘ 𝟙 R') ≫ chiTail (unitObj B) R R') ≫ runit (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocUnit (unitObj B) R R') (lunit R ⊗ₘ 𝟙 R') ≪⊗≫
    whiskerLeftIso (assoc (unitObj B) R R') (leftTwoUnitorAssocInv R R') ≪⊗≫
    whiskerLeftIso (assoc (unitObj B) R R') (braidUnitUIso (R ⊗ R')).symm ≪⊗≫
    whiskerRightIso (chiStep (unitObj B) R R') (runit (R ⊗ R')) ≪⊗≫
    Iso.refl _

/-- **The right side of the unit core**: `u_R⁻¹ ⊗ U_{R'}`, `ν_{R,R'}⁻¹`, `braidNat (runit R) (𝟙 R')`, the counit of `a_{R',R,I}` inverted,
`(rightTwoUnitor R' R)⁻¹`, `(runitNat b_{R',R})⁻¹`. Syllepsis `ν_{R,R'}⁻¹`. -/
def sinkChiUnitRhs :
    lunit R ⊗ₘ 𝟙 R' ≅ ((braid (unitObj B) R ⊗ₘ 𝟙 R') ≫ chiTail (unitObj B) R R') ≫ runit (R ⊗ R') :=
  (trComp₂₁ (braidUnitUIso R) R').symm ≪⊗≫
    whiskerLeftIso ((braid (unitObj B) R ⊗ₘ 𝟙 R') ≫ (runit R ⊗ₘ 𝟙 R')) (syllepsis R R').symm ≪⊗≫
    whiskerLeftIso (braid (unitObj B) R ⊗ₘ 𝟙 R') (whiskerRightIso (braidNat (runit R) (𝟙 R')) (braid R' R)) ≪⊗≫
    whiskerLeftIso ((braid (unitObj B) R ⊗ₘ 𝟙 R') ≫ braid (R ⊗ unitObj B) R')
      (whiskerRightIso (assocCounit R' R (unitObj B)).symm ((𝟙 R' ⊗ₘ runit R) ≫ braid R' R)) ≪⊗≫
    whiskerLeftIso ((braid (unitObj B) R ⊗ₘ 𝟙 R') ≫ braid (R ⊗ unitObj B) R' ≫ assocInv R' R (unitObj B))
      (whiskerRightIso (rightTwoUnitor R' R).symm (braid R' R)) ≪⊗≫
    whiskerLeftIso ((braid (unitObj B) R ⊗ₘ 𝟙 R') ≫ braid (R ⊗ unitObj B) R' ≫ assocInv R' R (unitObj B))
      (runitNat (braid R' R)).symm ≪⊗≫
    Iso.refl _

/-- **(S3), the unit core of (N-χ)** (a proposition; NOT proved here): two 0-cells, no 1-cell. It is the combined unit leaf
`BraidNatRunitTensorWeak R R'` with `ν_{R,R'}` carried through the right unitor. Syllepsis 1 | 1; triangle 0 | 0, triangleDual 0 | 0. -/
def SinkChiUnitCore : Prop :=
  sinkChiUnitLhs R R' = sinkChiUnitRhs R R'

variable {R R'}

/-- **(U), (N-χ) at the unit without the event** (a proposition; NOT proved here). Syllepsis 1 | 1. -/
def SinkChiUnitSquare : Prop :=
  sinkOverTensorUnit f ≪≫
      whiskerRightIso (chiStep (unitObj B) R R') ((f ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B)) =
    sinkChiRhsUnit f

end UnitLevel

variable (e : V ⟶ unitObj B) (f : R ⊗ R' ⟶ unitObj B)

/-- **(N-L)** (a proposition; NOT proved here): the sink carried over the block `R ⊗ R'` is the unit-level cell followed by the
pseudonaturality of `a_{−,R,R'} ⊙ b_{−,R⊗R'}` at `e`. No syllepsis. -/
def SinkOverTensorNat : Prop :=
  sinkOverTensor e f = natPaste ((e ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') (sinkOverTensorUnit f) (chiSrcNat e R R') (sinkMerge f e)

/-- **(N-R)** (a proposition; NOT proved here): the slide side is the unit-level cell followed by the pseudonaturality of
`(b_{−,R} ⊗ U_{R'}) ⊙ chiTail − R R'` at `e`. Syllepsis 1 | 1 (`nuStep f`, a passenger). -/
def SinkChiRhsNat : Prop :=
  sinkChiRhs e f = natPaste ((e ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') (sinkChiRhsUnit f) (chiTgtNat e R R') (sinkMerge f e)

section Sink

variable {W : B} (g : W ⟶ unitObj B)

/-- `u_W` carried along a sink `g : W ⟶ I`, in `β_I`-form: `(lunitNat g)⁻¹`, `(braidUnitLunitIso)⁻¹`, `braidNat (𝟙 I) g`. -/
def sinkUnitBeta :
    lunit W ≫ g ≅ braid (unitObj B) W ≫ (g ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B) :=
  (lunitNat g).symm ≪⊗≫
    whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ g) (braidUnitLunitIso (B := B)).symm ≪⊗≫
    whiskerRightIso (braidNat (𝟙 (unitObj B)) g) (lunit (unitObj B)) ≪⊗≫
    Iso.refl _

/-- `u_W` carried along a sink `g : W ⟶ I`, in `u`-form: `u_W⁻¹`, `(runitNat g)⁻¹`, `υ⁻¹`. -/
def sinkUnitU :
    lunit W ≫ g ≅ braid (unitObj B) W ≫ (g ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B) :=
  whiskerRightIso (braidUnitUIso W).symm g ≪⊗≫
    whiskerLeftIso (braid (unitObj B) W) (runitNat g).symm ≪⊗≫
    whiskerLeftIso (braid (unitObj B) W ≫ (g ⊗ₘ 𝟙 (unitObj B))) (unitorsAgreeIso (B := B)).symm ≪⊗≫
    Iso.refl _

/-- **(S1), `u` is natural at a sink** (a proposition; NOT proved here): the `β_I`-form is the `u`-form. One 0-cell `W`, one 1-cell
`g : W ⟶ I`. No syllepsis; no hexagon. -/
def SinkUnitSquare : Prop :=
  sinkUnitBeta g = sinkUnitU g

end Sink

end BraidedMonoidalBicategory

end Cattrace
