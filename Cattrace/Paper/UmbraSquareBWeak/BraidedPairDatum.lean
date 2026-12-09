import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeStatements
import Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSinkFst
import Cattrace.Bicategory.Monoidal.Weak.ShadowRearrangementCocycle
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSource
import Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSnd
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.TriangleStar
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger
import Cattrace.Paper.ShadowEitherSide
import Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells
import Cattrace.Paper.UmbraSquareBWeak.RightHalf
import Cattrace.Paper.UmbraSquareBWeak.RightNormalForm
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement

/-!
# The braided upper pair as a lower shadow datum, the cocycle at it, and the passenger in the source of the first pair

Six definitions, two propositions and seven theorems, all proved, no `sorry` (typed and proved by SHEAF G4 hand IN3, 2026-12-02). The
module is typed over `[SymmetricMonoidalBicategoryWeak B]`, the class its theorems bind. Data: `d : TwoDualizableData A`,
`M N P : A ⟶ A`. The notation is that of `Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells`: `C = d.coev`, `E = d.ev`,
`C* = d.coevDual`, `E* = d.evDual`, `b = braid A A*`, `b′ = braid A* A`, `F_P = genSink d P`; `upperEvents d = (A*, E*, C*)` are the raw upper
events of `d` and `(upperEvents d).braided = (A*, E* ⊙ b′, b′ ⊙ C*)` their braided lower events.

The module prepares the proof of the proposition `FramesAgreeSrc d M N P` of `Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeStatements`.

## The passenger in the source of the first pair

* `ShadowEvents.GammaPassSrcFst dR dS z M N : Prop` — for raw events `dR`, `dS` and a passenger `z : R ⟶ R`: the raw rotation
  `ShadowEvents.gammaLower` with `z` in the SOURCE of `dR` (the source `dR.coev ⊙ (z ⊗ U)`) is `ShadowEvents.shPassSrc`, a
  re-bracketing, the rotation `gammaLower dR dS (z ⊙ M) N`, and a re-bracketing with the zigzag-level passenger isomorphism
  `Cattrace.ZigzagBraided.passLoSrc` inside the target word. The source twin of `ShadowEvents.GammaPassSnkFst`
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSinkFst`). Not proved in this module.

## The two data

* `bigSqLoDatum d = d.toOneDualizableData.toShadowDatum : ShadowDatum .lower A` — the lower shadow datum of `d`;
  `bigSqLoDatum_toEvents : (bigSqLoDatum d).toEvents = lowerEvents d` (`rfl`).
* `bigSqBrTriangle d : U_A ≅ (upperEvents d).braided.T` — `d.triangleStarIso` (`Cattrace.Bicategory.Monoidal.TriangleStar`), `bigSqTStarIso d`,
  `(upperEvents d).zigzagIso`; `bigSqBrTriangle_inv : (bigSqBrTriangle d).inv = bigSqDropBr d`.
* `bigSqBrSrcNu d : E* ≅ (E* ⊙ b′) ⊙ b`, `bigSqBrSnkNu d : C* ≅ b ⊙ (b′ ⊙ C*)` — the syllepses `ν_{A*,A}⁻¹` behind `E*` and `ν_{A,A*}⁻¹` in front
  of `C*`.
* `bigSqBrTriangleDual d : U_{A*} ≅ MonoidalBicategory.triangleOneCellDual (E* ⊙ b′) (b′ ⊙ C*)` — `d.starOneDualizableData.triangle`,
  `bigSqBrSrcNu` in the source and `bigSqBrSnkNu` in the sink of that zigzag at `A*`, then `Cattrace.ZigzagBraided.zigzagBraided`
  (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic`) at the 0-cell `A*`, inverted.
* `bigSqBrDatum d : ShadowDatum .lower A` — the braided upper pair as a lower shadow datum: `dual := A*`, `coev := E* ⊙ b′`,
  `ev := b′ ⊙ C*`, `triangle := bigSqBrTriangle d`, `triangleDual := bigSqBrTriangleDual d`;
  `bigSqBrDatum_toEvents : (bigSqBrDatum d).toEvents = (upperEvents d).braided` (`rfl`).
* `bigSqTransfer_eq_datum : bigSqTransfer d N C* X = ShadowDatum.gammaLower (bigSqLoDatum d) (bigSqBrDatum d) N X` (`rfl`).

## The cocycle

* `MidCocycle d M N P : Prop` — written on raw rotations and raw re-bracketings, with `Q = (genSinkEvents d P).T` and
  `T̂ = (upperEvents d).braided.T`: the rotation `ShadowEvents.gammaLower (lowerEvents d) (upperEvents d).braided (M ⊙ T ⊙ N) Q` is a re-bracketing,
  `gammaLower (lowerEvents d) (lowerEvents d) M (N ⊙ T̂ ⊙ Q)`, a re-bracketing, `gammaLower (lowerEvents d) (upperEvents d).braided N (Q ⊙ T ⊙ M)` and a
  re-bracketing.
* `midCocycle_landed : MidCocycle d M N P` — the cocycle of the lower rearrangement, `ShadowDatum.gammaLower_cocycle_weak`
  (`Cattrace.Bicategory.Monoidal.Weak.ShadowRearrangementCocycle`), at `(bigSqLoDatum d, bigSqLoDatum d, bigSqBrDatum d; M, N, Q)`; its term
  is accepted for the raw statement as it stands.
* `midCocycle_of_any_triangles` — the same proposition `MidCocycle d M N P` from the same theorem at the braided datum with ARBITRARY
  isomorphisms `t`, `t'` in its fields `triangle` and `triangleDual`; and `bigSqBrDatum_gammaLower_triangleFields_irrelevant` (`rfl`):
  the rotation `ShadowDatum.gammaLower` at that datum is `ShadowEvents.gammaLower (lowerEvents d) (upperEvents d).braided N X` for every `t`, `t'`.
  So the statements used here do not read the two triangle fields of `bigSqBrDatum d`.

**Source.** No document states it. It is a step of the direct route for the weak big square.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace ShadowEvents

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S)

/-- **The passenger in the source of the FIRST datum** (a proposition; NOT proved here; raw events: the zigzag-level
passenger isomorphism (LC) is `Cattrace.ZigzagBraided.passLoSrc`, the closure-level one `shPassSrc`, a tensorator): the raw rotation with the
passenger `z` in the SOURCE of `dR` is the rotation with `z` before `M`:
`Γ((C'_R ⊙ (z ⊗ U), E'_R); dS; M, N) = shPassSrc ; sh_R(a⁻¹) ; Γ(dR; dS; z ⊙ M, N) ; sh_S(N ◁ (a⁻¹ ; (LC) ▷ M))`,
isomorphisms `sh_{(C'_R ⊙ (z ⊗ U), E'_R)}(M ⊙ T_S ⊙ N) ≅ sh_S(N ⊙ Z(C'_R ⊙ (z ⊗ U), E'_R) ⊙ M)`. The source twin of
`GammaPassSnkFst`. -/
def GammaPassSrcFst (z : R ⟶ R) (M : R ⟶ S) (N : S ⟶ R) : Prop :=
  gammaLower (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N =
    dR.shPassSrc z (M ≫ (dS.T ≫ N)) ≪≫ dR.shMapIso (α_ z M (dS.T ≫ N)).symm ≪≫
      gammaLower dR dS (z ≫ M) N ≪≫
      (dS.shMapIso
        (whiskerLeftIso N (whiskerRightIso (Cattrace.ZigzagBraided.passLoSrc dR.coev dR.ev z).symm M ≪≫ α_ dR.T z M))).symm

end ShadowEvents

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

noncomputable section

/-! ### The two genuine data -/

/-- The genuine lower shadow datum `(A*, C, E, △_A, △_{A*})` of `d`. -/
abbrev bigSqLoDatum : ShadowDatum .lower A := d.toOneDualizableData.toShadowDatum

/-- Its events are `lowerEvents d` (by `rfl`). -/
theorem bigSqLoDatum_toEvents : (bigSqLoDatum d).toEvents = lowerEvents d := rfl

/-- The `triangle` field of the braided datum: `△*_A`, the re-bracketing `T* ≅ Z°(E*, C*)`, `ζ(E*, C*)` — the inverse of
`bigSqDropBr`. -/
def bigSqBrTriangle : 𝟙 A ≅ (upperEvents d).braided.T :=
  d.triangleStarIso ≪≫ bigSqTStarIso d ≪≫ (upperEvents d).zigzagIso

/-- `bigSqDropBr` is the inverse of `bigSqBrTriangle`. -/
theorem bigSqBrTriangle_inv : (bigSqBrTriangle d).inv = bigSqDropBr d := by
  simp only [bigSqBrTriangle, bigSqDropBr, Iso.trans_inv, triangleStarIso_inv, Category.assoc]

/-- The syllepsis `ν_{A*,A}⁻¹` behind `E*`: `E* ≅ (E* ⊙ b′) ⊙ b`. -/
def bigSqBrSrcNu : d.evDual ≅ (d.evDual ≫ braid d.dual A) ≫ braid A d.dual :=
  (ρ_ d.evDual).symm ≪≫ whiskerLeftIso d.evDual (syllepsis d.dual A).symm ≪≫
    (α_ d.evDual (braid d.dual A) (braid A d.dual)).symm

/-- The syllepsis `ν_{A,A*}⁻¹` in front of `C*`: `C* ≅ b ⊙ (b′ ⊙ C*)`. -/
def bigSqBrSnkNu : d.coevDual ≅ braid A d.dual ≫ (braid d.dual A ≫ d.coevDual) :=
  (λ_ d.coevDual).symm ≪≫ whiskerRightIso (syllepsis A d.dual).symm d.coevDual ≪≫
    α_ (braid A d.dual) (braid d.dual A) d.coevDual

/-- The `triangleDual` field of the braided datum: the dual triangle of the upper datum (`△*_{A*} : U_{A*} ≅ Z_{A*}(E*, C*)`), the two
syllepses in the source and in the sink of that lower zigzag at `A*`, and `ζ` (`Cattrace.ZigzagBraided.zigzagBraided`) at the 0-cell `A*` and the events
`(E* ⊙ b′, b′ ⊙ C*)`, inverted: `U_{A*} ≅ Z°_{A*}(E* ⊙ b′, b′ ⊙ C*)`. -/
def bigSqBrTriangleDual :
    𝟙 d.dual ≅ MonoidalBicategory.triangleOneCellDual (A := A) (A' := d.dual)
      (d.evDual ≫ braid d.dual A) (braid d.dual A ≫ d.coevDual) :=
  d.starOneDualizableData.triangle ≪≫
    Cattrace.ZigzagBraided.zbLoMapSrcIso (bigSqBrSrcNu d) d.coevDual ≪≫
    Cattrace.ZigzagBraided.zbLoMapSnkIso ((d.evDual ≫ braid d.dual A) ≫ braid A d.dual) (bigSqBrSnkNu d) ≪≫
    (Cattrace.ZigzagBraided.zigzagBraided (A := d.dual) (A' := A) (d.evDual ≫ braid d.dual A) (braid d.dual A ≫ d.coevDual)).symm

/-- **The braided upper pair `P̂ = (E* ⊙ b′, b′ ⊙ C*)` as a GENUINE lower shadow datum.** -/
def bigSqBrDatum : ShadowDatum .lower A where
  dual := d.dual
  coev := d.evDual ≫ braid d.dual A
  ev := braid d.dual A ≫ d.coevDual
  triangle := bigSqBrTriangle d
  triangleDual := bigSqBrTriangleDual d

/-- Its events are the braided events of the upper pair (by `rfl`). -/
theorem bigSqBrDatum_toEvents : (bigSqBrDatum d).toEvents = (upperEvents d).braided := rfl

/-- The transfer IS the rearrangement `ShadowDatum.gammaLower` at the genuine data `(d, P̂)` (by `rfl`; `ShadowDatum.gammaLower_eq_events`). -/
theorem bigSqTransfer_eq_datum (X : A ⟶ A) :
    bigSqTransfer d N d.coevDual X = ShadowDatum.gammaLower (bigSqLoDatum d) (bigSqBrDatum d) N X := rfl

/-! ### The cocycle instance -/

/-- **The lower cocycle at `(C, E)`, `(C, E)`, `P̂ = (E* b′, b′ C*)` and the boxes `M`, `N`, `Q = Z(C, F_P)`** (a proposition on RAW
rotations and raw re-bracketings; it mentions no datum):
`Γ(C, E; P̂; M ⊙ T ⊙ N, Q) = ⟨a⟩ ; Γ(C, E; C, E; M, N ⊙ T̂ ⊙ Q) ; ⟨a⟩ ; Γ(C, E; P̂; N, Q ⊙ T ⊙ M) ; Sh_P̂(a)`.
It is `ShadowDatum.gammaLower_cocycle_weak` at the genuine data (`midCocycle_landed`).
Raw rotations and associators only: NO triangle 2-cell of `d`, and none of the datum `bigSqBrDatum d`
(`midCocycle_of_any_triangles`: the statement is the same for every choice of its two triangle fields). -/
def MidCocycle : Prop :=
  (ShadowEvents.gammaLower (lowerEvents d) (upperEvents d).braided (M ≫ ((lowerEvents d).T ≫ N)) (genSinkEvents d P).T).hom =
    ((lowerEvents d).shMapIso (α_ M ((lowerEvents d).T ≫ N) ((upperEvents d).braided.T ≫ (genSinkEvents d P).T) ≪≫
        whiskerLeftIso M (α_ (lowerEvents d).T N ((upperEvents d).braided.T ≫ (genSinkEvents d P).T)))).hom ≫
      (ShadowEvents.gammaLower (lowerEvents d) (lowerEvents d) M (N ≫ ((upperEvents d).braided.T ≫ (genSinkEvents d P).T))).hom ≫
      ((lowerEvents d).shMapIso (α_ N ((upperEvents d).braided.T ≫ (genSinkEvents d P).T) ((lowerEvents d).T ≫ M) ≪≫
        whiskerLeftIso N (α_ (upperEvents d).braided.T (genSinkEvents d P).T ((lowerEvents d).T ≫ M)))).hom ≫
      (ShadowEvents.gammaLower (lowerEvents d) (upperEvents d).braided N ((genSinkEvents d P).T ≫ ((lowerEvents d).T ≫ M))).hom ≫
      ((upperEvents d).braided.shMapIso (α_ (genSinkEvents d P).T ((lowerEvents d).T ≫ M) ((lowerEvents d).T ≫ N) ≪≫
        whiskerLeftIso (genSinkEvents d P).T (α_ (lowerEvents d).T M ((lowerEvents d).T ≫ N)))).hom

/-- **The cocycle instance is the cocycle of the lower rearrangement at the genuine datum `bigSqBrDatum d`**
(`ShadowDatum.gammaLower_cocycle_weak`; by definitional unfolding). -/
theorem midCocycle_landed : MidCocycle d M N P :=
  ShadowDatum.gammaLower_cocycle_weak (bigSqLoDatum d) (bigSqLoDatum d) (bigSqBrDatum d) M N (genSinkEvents d P).T

/-- **The cocycle instance does not read the two triangle fields**: the SAME proposition `MidCocycle d M N P` is the cocycle at the braided datum
with ARBITRARY isomorphisms `t`, `t'` in its `triangle` and `triangleDual` fields. So nothing that is used reads those two fields. -/
theorem midCocycle_of_any_triangles
    (t : 𝟙 A ≅ ShadowSide.triangleOneCell .lower (bigSqBrDatum d).coev (bigSqBrDatum d).ev)
    (t' : 𝟙 (bigSqBrDatum d).dual ≅ ShadowSide.triangleOneCellDual .lower (bigSqBrDatum d).coev (bigSqBrDatum d).ev) :
    MidCocycle d M N P :=
  ShadowDatum.gammaLower_cocycle_weak (bigSqLoDatum d) (bigSqLoDatum d)
    { bigSqBrDatum d with triangle := t, triangleDual := t' } M N (genSinkEvents d P).T

/-- The rotation at the braided datum does not read its triangle fields (by `rfl`). -/
theorem bigSqBrDatum_gammaLower_triangleFields_irrelevant
    (t : 𝟙 A ≅ ShadowSide.triangleOneCell .lower (bigSqBrDatum d).coev (bigSqBrDatum d).ev)
    (t' : 𝟙 (bigSqBrDatum d).dual ≅ ShadowSide.triangleOneCellDual .lower (bigSqBrDatum d).coev (bigSqBrDatum d).ev)
    (X : A ⟶ A) :
    ShadowDatum.gammaLower (bigSqLoDatum d) { bigSqBrDatum d with triangle := t, triangleDual := t' } N X =
      ShadowEvents.gammaLower (lowerEvents d) (upperEvents d).braided N X := rfl

end

end TwoDualizableData

end Cattrace
