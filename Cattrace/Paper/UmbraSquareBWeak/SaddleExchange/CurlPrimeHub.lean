import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Parts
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
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Frame

/-!
# The corner (CURL′) of the saddle exchange reduced to a hub form: three bookkeeping propositions and the box-carrying core

Two theorems, proved, no `sorry`; eleven cells and four propositions, stated and NOT proved here (typed and proved by SHEAF G4 hand SX,
2026-12-02). (CURL′) is the proposition `SXCurl' d P M` of `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Parts`, the fourth
corner identity of the frame of the saddle exchange: `sxCurlFr' = u⁻¹ ▷ 𝖰 ; 𝖰* ◁ (θ⁻¹ ▷ 𝖰) ; 𝖰* ◁ u′`. This module takes the two events
`E* = d.evDual`, `E = d.ev` off its cells and derives it from four propositions:
`sxCurl'_of_hub : SXHubL d P M → SXHubU d P M → SXHubU' d P M → SXCoreBox d P M → SXCurl' d P M`.

## The cells

`A` is a 0-cell with 2-dualizable data `d`, `A* = d.dual`, `P`, `M : A ⟶ A`; `X = A* ⊗ A`, `X′ = A ⊗ A*`, `W = A ⊗ X`; `b` is the braiding
(`b = b_{A,A*}`, `b′ = b_{A*,A}`), `a`, `a•` the associator and its adjoint inverse at `(A, A*, A)`, `L`, `L•` the left unitor and its
adjoint inverse, `U` an identity 1-cell, `ν` the syllepsis; `hd`, `tl′`, `𝖰`, `𝖰*`, `Y_L`, `Y_R`, `u`, `u′`, `θ` are the cells of
`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Frame` and of `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Parts`.

* The events with the strand behind them: `ev = sxEvHd d = L•_A ⊙ (E* ⊗ U_A) : A ⟶ X ⊗ A`, `tl = sxEvTl d = (E ⊗ U_A) ⊙ L_A : X ⊗ A ⟶ A`.
* The hub words: `T₀ = sxHubT d P M = (U_X ⊗ M) ⊙ (b′ ⊗ U_A) ⊙ ((P ⊗ U_{A*}) ⊗ U_A) ⊙ a : X ⊗ A ⟶ W` and
  `S₀ = sxHubS d P M = a• ⊙ ((M ⊗ U_{A*}) ⊗ U_A) ⊙ (b ⊗ U_A) ⊙ (U_X ⊗ P) : W ⟶ X ⊗ A`.
* The event passes: `sxSrcE d : 𝖰* ≅ ev ⊙ b_{X,A}` (`sxSrcPass` at `E*` and one associator), `sxSnkE d : b_{A,X} ⊙ tl ≅ 𝖰` (`sxSnkPass` at `E`).
* `sxOpenSrc d P M : hd ≅ ev ⊙ T₀` — two inverse tensorators, `M` through `L•` (`lunitInvNaturality`) and through `E* ⊗ U_A`
  (`blockInterchange`). `sxCloseSnk d P M : S₀ ⊙ tl ≅ tl′` — `P` through `E ⊗ U_A` (`blockInterchange`) and through `L` (`lunitNat`),
  two tensorators.
* `sxRegU d P M : T₀ ≅ b_{X,A} ⊙ Y_L` — `ν_{X′,A}⁻¹` inserted, three squares of `b` at `(−, U_A)` and at `(U_X, M)` (`braidNat`), a
  tensorator. `sxRegU' d P M : Y_R ⊙ b_{A,X} ≅ S₀` — the square of `b` at `(P, U_X)`, `ν_{X,A}`, an inverse tensorator.
* `sxPsiL d P M : T₀ ⊙ b_{A,X} ≅ b_{X,A} ⊙ S₀` — `Cattrace.ZigzagBraided.zpAssocIdRight P`, the square of `b` at `(P, U_X)`, `blockInterchange b′ M`,
  `Cattrace.ZigzagBraided.zpAssocIdLeft` at `M`, `sxSyllepsisLeft A A* A` inverted, `whiskerNatLeft U_A` of the square of `b` at `(U_{A*}, M)`, the squares of
  `b` at `(U_A, b)` and at `(U_A, M ⊗ U_{A*})`, `Cattrace.ZigzagBraided.zbTheta A* A A` inverted (`Cattrace.ZigzagBraided.zbTheta`:
  `Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic`; `Cattrace.ZigzagBraided.zpAssocIdRight`, `Cattrace.ZigzagBraided.zpAssocIdLeft`:
  `Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger`).

## The propositions and the theorems

* (HUB-U) `SXHubU d P M`: `u⁻¹ = open ; ev ◁ regU ; srcE⁻¹ ▷ Y_L`. (HUB-U′) `SXHubU' d P M`: `u′ = Y_R ◁ snkE⁻¹ ; regU′ ▷ tl ; close`.
* (CORE-BOX) `SXCoreBox d P M`: `ψ_L = regU ▷ b_{A,X} ; b_{X,A} ◁ (θ⁻¹ ▷ b_{A,X}) ; b_{X,A} ◁ regU′` — no event occurs in it.
* (HUB-L) `SXHubL d P M`: `sxCurlFr' d P M = open ▷ 𝖰 ; snkE⁻¹ ; ev ◁ (ψ_L ▷ tl) ; srcE⁻¹ ; 𝖰* ◁ close`.
  Here `open = sxOpenSrc`, `close = sxCloseSnk`, `regU = sxRegU`, `regU′ = sxRegU'`, `ψ_L = sxPsiL`, `srcE = sxSrcE`, `snkE = sxSnkE`; each
  identity is written with its associators.
* `sx_curl'_assemble` (any bicategory): for isomorphisms of these shapes, the four identities imply
  `curl′ = u⁻¹ ▷ q ; q* ◁ (θ⁻¹ ▷ q) ; q* ◁ u′`.
* `sxCurl'_of_hub`: (CURL′) from the four propositions.

**The class.** `sx_curl'_assemble` binds a bicategory, nothing else. The cells, the propositions and `sxCurl'_of_hub` are typed over and
bind `SymmetricMonoidalBicategoryWeak`, with `d : TwoDualizableData A`.

**Proof.** `sx_curl'_assemble`: the four hypotheses are substituted, then two uses of the interchange law (`whisker_exchange`, Mathlib)
— the sink pass against the cells in front of it, the source pass against the cells behind it — between re-bracketings by the tactic
`bicategory`. `sxCurl'_of_hub` is `sx_curl'_assemble` at the cells of this module. No landed fact beyond the definitions is used.

**Source.** No document states them; the propositions are typed here as the steps of the proof of (CURL′).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

/-- **The assembly of (CURL′), in any bicategory.** If `u⁻¹` and `u′` factor through the event-free cells `regU`, `regU′` (`hU`,
`hU′`), the event-free cell `ψ` is `regU ; θ⁻¹ ; regU′` (`hCB`) and `curl′` is `ψ` between the event passes (`hL`), then `curl′` is
`(u⁻¹ ▷ q) ; (qs ◁ θ⁻¹ ▷ q) ; (qs ◁ u′)`: two uses of the interchange law (the sink pass against the cells in front of it, the
source pass against the cells behind it). -/
theorem sx_curl'_assemble {C : Type u} [Bicategory.{w, v} C] {a₀ w₀ x₀ : C}
    {hd qs : a₀ ⟶ w₀} {q tlUp : w₀ ⟶ a₀} {YL YR : w₀ ⟶ w₀} {ev : a₀ ⟶ x₀} {tl : x₀ ⟶ a₀} {T₀ : x₀ ⟶ w₀}
    {dd : w₀ ⟶ x₀} {bb : x₀ ⟶ w₀} {S₀ : w₀ ⟶ x₀}
    (u : qs ≫ YL ≅ hd) (u' : YR ≫ q ≅ tlUp) (θ : YR ≅ YL) (op : hd ≅ ev ≫ T₀) (snk : dd ≫ tl ≅ q)
    (src : qs ≅ ev ≫ bb) (regU : T₀ ≅ bb ≫ YL) (regU' : YR ≫ dd ≅ S₀) (cl : S₀ ≫ tl ≅ tlUp)
    (ψ : T₀ ≫ dd ≅ bb ≫ S₀) (curl : hd ≫ q ≅ qs ≫ tlUp)
    (hU : u.inv = op.hom ≫ ev ◁ regU.hom ≫ (α_ ev bb YL).inv ≫ src.inv ▷ YL)
    (hU' : u'.hom = YR ◁ snk.inv ≫ (α_ YR dd tl).inv ≫ regU'.hom ▷ tl ≫ cl.hom)
    (hCB : ψ.hom = regU.hom ▷ dd ≫ (α_ bb YL dd).hom ≫ bb ◁ (θ.inv ▷ dd) ≫ bb ◁ regU'.hom)
    (hL : curl.hom = op.hom ▷ q ≫ (ev ≫ T₀) ◁ snk.inv ≫ (α_ ev T₀ (dd ≫ tl)).hom ≫ ev ◁ (α_ T₀ dd tl).inv ≫
      ev ◁ (ψ.hom ▷ tl) ≫ ev ◁ (α_ bb S₀ tl).hom ≫ (α_ ev bb (S₀ ≫ tl)).inv ≫ src.inv ▷ (S₀ ≫ tl) ≫
      qs ◁ cl.hom) :
    curl.hom = u.inv ▷ q ≫ (α_ qs YL q).hom ≫ qs ◁ (θ.inv ▷ q) ≫ qs ◁ u'.hom := by
  rw [hL, hCB, hU, hU']
  have ex1 := whisker_exchange (ev ◁ (regU.hom ≫ bb ◁ θ.inv)) snk.inv
  have ex2 := whisker_exchange src.inv (θ.inv ▷ q ≫ YR ◁ snk.inv ≫ (α_ YR dd tl).inv ≫ regU'.hom ▷ tl)
  calc _ = 𝟙 _ ⊗≫ op.hom ▷ q ⊗≫ ((ev ≫ T₀) ◁ snk.inv ≫ (ev ◁ (regU.hom ≫ bb ◁ θ.inv)) ▷ (dd ≫ tl)) ⊗≫
          (ev ≫ bb) ◁ (regU'.hom ▷ tl) ⊗≫ src.inv ▷ (S₀ ≫ tl) ⊗≫ qs ◁ cl.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ op.hom ▷ q ⊗≫ ((ev ◁ (regU.hom ≫ bb ◁ θ.inv)) ▷ q ≫ (ev ≫ bb ≫ YR) ◁ snk.inv) ⊗≫
          (ev ≫ bb) ◁ (regU'.hom ▷ tl) ⊗≫ src.inv ▷ (S₀ ≫ tl) ⊗≫ qs ◁ cl.hom ⊗≫ 𝟙 _ := by rw [ex1]
    _ = 𝟙 _ ⊗≫ op.hom ▷ q ⊗≫ (ev ◁ regU.hom) ▷ q ⊗≫
          ((ev ≫ bb) ◁ (θ.inv ▷ q ≫ YR ◁ snk.inv ≫ (α_ YR dd tl).inv ≫ regU'.hom ▷ tl) ≫ src.inv ▷ (S₀ ≫ tl)) ⊗≫
          qs ◁ cl.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ op.hom ▷ q ⊗≫ (ev ◁ regU.hom) ▷ q ⊗≫
          (src.inv ▷ (YL ≫ q) ≫ qs ◁ (θ.inv ▷ q ≫ YR ◁ snk.inv ≫ (α_ YR dd tl).inv ≫ regU'.hom ▷ tl)) ⊗≫
          qs ◁ cl.hom ⊗≫ 𝟙 _ := by rw [ex2]
    _ = _ := by bicategory

noncomputable section

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (P M : A ⟶ A)

/-! ### The hub words and the event passes -/

/-- The source event with the strand behind it: `ev = L•_A ⊙ (E* ⊗ U_A) : A ⟶ (A* ⊗ A) ⊗ A`. -/
abbrev sxEvHd : A ⟶ (d.dual ⊗ A) ⊗ A := lunitInv A ≫ (d.evDual ⊗ₘ 𝟙 A)

/-- The sink event with the strand behind it: `tl = (E ⊗ U_A) ⊙ L_A : (A* ⊗ A) ⊗ A ⟶ A`. -/
abbrev sxEvTl : (d.dual ⊗ A) ⊗ A ⟶ A := (d.ev ⊗ₘ 𝟙 A) ≫ lunit A

/-- `T₀ = m ⊙ p′ ⊙ x_P ⊙ a = (U_X ⊗ M) ⊙ (b′ ⊗ U_A) ⊙ ((P ⊗ U_{A*}) ⊗ U_A) ⊙ a_{A,A*,A} : X ⊗ A ⟶ W`. -/
abbrev sxHubT : (d.dual ⊗ A) ⊗ A ⟶ A ⊗ (d.dual ⊗ A) :=
  (𝟙 (d.dual ⊗ A) ⊗ₘ M) ≫ ((braid d.dual A ⊗ₘ 𝟙 A) ≫ (((P ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 A) ≫ assoc A d.dual A))

/-- `S₀ = a• ⊙ x_M ⊙ p ⊙ p_P = a•_{A,A*,A} ⊙ ((M ⊗ U_{A*}) ⊗ U_A) ⊙ (b ⊗ U_A) ⊙ (U_X ⊗ P) : W ⟶ X ⊗ A`. -/
abbrev sxHubS : A ⊗ (d.dual ⊗ A) ⟶ (d.dual ⊗ A) ⊗ A :=
  assocInv A d.dual A ≫ (((M ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 A) ≫ ((braid A d.dual ⊗ₘ 𝟙 A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ P)))

/-- The strand past the source `E*` through `u_A` (`sxSrcPass E*`), re-bracketed: `𝖰* ≅ ev ⊙ b_{X,A}`. -/
def sxSrcE : d.splitQStar ≅ sxEvHd d ≫ braid (d.dual ⊗ A) A :=
  sxSrcPass (A := A) d.evDual ≪≫ (α_ (lunitInv A) (d.evDual ⊗ₘ 𝟙 A) (braid (d.dual ⊗ A) A)).symm

/-- The strand past the sink `E` through `ζ_A` (`sxSnkPass E`): `b_{A,X} ⊙ tl ≅ 𝖰`. -/
def sxSnkE : braid A (d.dual ⊗ A) ≫ sxEvTl d ≅ d.splitQ :=
  sxSnkPass (A := A) d.ev

/-! ### The cells -/

/-- `open : hd = M ⊙ L•((E* ⊙ K) ⊗ U)a ≅ ev ⊙ T₀` — the tensorators at `(E*, K)` and `(b′, X_P)` backwards, `M` through `L•`
(`lunitInvNaturality M`) and through `E* ⊗ U_A` (`blockInterchange E* M`). -/
def sxOpenSrc : sxHeadLo d P M ≅ sxEvHd d ≫ sxHubT d P M :=
  Iso.refl (M ≫ (lunitInv A ≫ (((d.evDual ≫ sxK d P) ⊗ₘ 𝟙 A) ≫ assoc A d.dual A))) ≪⊗≫
    whiskerLeftIso (M ≫ lunitInv A)
      (whiskerRightIso (tensorRightComp d.evDual (sxK d P) A).symm (assoc A d.dual A)) ≪⊗≫
    whiskerLeftIso (M ≫ lunitInv A ≫ (d.evDual ⊗ₘ 𝟙 A))
      (whiskerRightIso (tensorRightComp (braid d.dual A) (P ⊗ₘ 𝟙 d.dual) A).symm (assoc A d.dual A)) ≪⊗≫
    whiskerRightIso (lunitInvNaturality M)
      ((d.evDual ⊗ₘ 𝟙 A) ≫ (braid d.dual A ⊗ₘ 𝟙 A) ≫ ((P ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 A) ≫ assoc A d.dual A) ≪⊗≫
    whiskerLeftIso (lunitInv A)
      (whiskerRightIso (blockInterchange d.evDual M)
        ((braid d.dual A ⊗ₘ 𝟙 A) ≫ ((P ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)) ≪⊗≫
    Iso.refl ((lunitInv A ≫ (d.evDual ⊗ₘ 𝟙 A)) ≫ ((𝟙 (d.dual ⊗ A) ⊗ₘ M) ≫ ((braid d.dual A ⊗ₘ 𝟙 A) ≫
      (((P ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 A) ≫ assoc A d.dual A))))

/-- `close : S₀ ⊙ tl ≅ tl′ = (a•((X_M ⊙ b ⊙ E) ⊗ U)L) ⊙ P` — `P` through `E ⊗ U_A` (`blockInterchange E P`) and through `L`
(`lunitNat P`), the tensorators at `(b, E)` and `(X_M, b ⊙ E)`. -/
def sxCloseSnk : sxHubS d P M ≫ sxEvTl d ≅ sxTailUp d P M :=
  Iso.refl ((assocInv A d.dual A ≫ (((M ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 A) ≫ ((braid A d.dual ⊗ₘ 𝟙 A) ≫
      (𝟙 (d.dual ⊗ A) ⊗ₘ P)))) ≫ ((d.ev ⊗ₘ 𝟙 A) ≫ lunit A)) ≪⊗≫
    whiskerLeftIso (assocInv A d.dual A ≫ ((M ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 A) ≫ (braid A d.dual ⊗ₘ 𝟙 A))
      (whiskerRightIso (blockInterchange d.ev P) (lunit A)) ≪⊗≫
    whiskerLeftIso (assocInv A d.dual A ≫ ((M ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 A) ≫ (braid A d.dual ⊗ₘ 𝟙 A) ≫ (d.ev ⊗ₘ 𝟙 A))
      (lunitNat P) ≪⊗≫
    whiskerLeftIso (assocInv A d.dual A ≫ ((M ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 A))
      (whiskerRightIso (tensorRightComp (braid A d.dual) d.ev A) (lunit A ≫ P)) ≪⊗≫
    whiskerLeftIso (assocInv A d.dual A)
      (whiskerRightIso (tensorRightComp (M ⊗ₘ 𝟙 d.dual) (braid A d.dual ≫ d.ev) A) (lunit A ≫ P)) ≪⊗≫
    Iso.refl ((assocInv A d.dual A ≫ ((lambdaEshRest d M ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ P)

/-- `regU : T₀ ≅ b_{X,A} ⊙ Y_L` — `ν_{X′,A}⁻¹` inserted behind `x_P`; `x_P`, `p′`, `m` through `b_{−,A}` (`braidNat (P ⊗ U) U_A`,
`braidNat b′ U_A`, `braidNat U_X M`); the tensorator at `(b′, X_P)`. Syllepsis component: `ν_{A⊗A*,A}⁻¹` (block). -/
def sxRegU : sxHubT d P M ≅ braid (d.dual ⊗ A) A ≫ sxFrameL d P M :=
  Iso.refl ((𝟙 (d.dual ⊗ A) ⊗ₘ M) ≫ ((braid d.dual A ⊗ₘ 𝟙 A) ≫ (((P ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 A) ≫ assoc A d.dual A))) ≪⊗≫
    whiskerLeftIso ((𝟙 (d.dual ⊗ A) ⊗ₘ M) ≫ (braid d.dual A ⊗ₘ 𝟙 A) ≫ ((P ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 A))
      (whiskerRightIso (syllepsis (A ⊗ d.dual) A).symm (assoc A d.dual A)) ≪⊗≫
    whiskerLeftIso ((𝟙 (d.dual ⊗ A) ⊗ₘ M) ≫ (braid d.dual A ⊗ₘ 𝟙 A))
      (whiskerRightIso (braidNat (P ⊗ₘ 𝟙 d.dual) (𝟙 A)) (braid A (A ⊗ d.dual) ≫ assoc A d.dual A)) ≪⊗≫
    whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ M)
      (whiskerRightIso (braidNat (braid d.dual A) (𝟙 A))
        ((𝟙 A ⊗ₘ (P ⊗ₘ 𝟙 d.dual)) ≫ braid A (A ⊗ d.dual) ≫ assoc A d.dual A)) ≪⊗≫
    whiskerRightIso (braidNat (𝟙 (d.dual ⊗ A)) M)
      ((𝟙 A ⊗ₘ braid d.dual A) ≫ (𝟙 A ⊗ₘ (P ⊗ₘ 𝟙 d.dual)) ≫ braid A (A ⊗ d.dual) ≫ assoc A d.dual A) ≪⊗≫
    whiskerLeftIso (braid (d.dual ⊗ A) A ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ A)))
      (whiskerRightIso (tensorLeftComp A (braid d.dual A) (P ⊗ₘ 𝟙 d.dual))
        (braid A (A ⊗ d.dual) ≫ assoc A d.dual A)) ≪⊗≫
    Iso.refl (braid (d.dual ⊗ A) A ≫ ((M ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((𝟙 A ⊗ₘ sxK d P) ≫
      (braid A (A ⊗ d.dual) ≫ assoc A d.dual A))))

/-- `regU′ : Y_R ⊙ b_{A,X} ≅ S₀` — `P` through `b_{A,X}` (`braidNat P U_X`), `ν_{X,A}`, the tensorator at `(X_M, b)` backwards.
Syllepsis component: `ν_{A*⊗A,A}` (block). -/
def sxRegU' : sxFrameR d P M ≫ braid A (d.dual ⊗ A) ≅ sxHubS d P M :=
  Iso.refl ((assocInv A d.dual A ≫ ((sxK' d M ⊗ₘ 𝟙 A) ≫ (braid (d.dual ⊗ A) A ≫ (P ⊗ₘ 𝟙 (d.dual ⊗ A))))) ≫
      braid A (d.dual ⊗ A)) ≪⊗≫
    whiskerLeftIso (assocInv A d.dual A ≫ (sxK' d M ⊗ₘ 𝟙 A) ≫ braid (d.dual ⊗ A) A)
      (braidNat P (𝟙 (d.dual ⊗ A))) ≪⊗≫
    whiskerLeftIso (assocInv A d.dual A ≫ (sxK' d M ⊗ₘ 𝟙 A))
      (whiskerRightIso (syllepsis (d.dual ⊗ A) A) (𝟙 (d.dual ⊗ A) ⊗ₘ P)) ≪⊗≫
    whiskerLeftIso (assocInv A d.dual A)
      (whiskerRightIso (tensorRightComp (M ⊗ₘ 𝟙 d.dual) (braid A d.dual) A).symm (𝟙 (d.dual ⊗ A) ⊗ₘ P)) ≪⊗≫
    Iso.refl (assocInv A d.dual A ≫ (((M ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 A) ≫ ((braid A d.dual ⊗ₘ 𝟙 A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ P))))

/-- `ψ_L : T₀ ⊙ b_{A,X} ≅ b_{X,A} ⊙ S₀`, the route of the cell `curl′` with the events stripped — `P` out through `a` (`Cattrace.ZigzagBraided.zpAssocIdRight P`) and
`b_{A,X}` (`braidNat P U_X`); `M` through `p′` (`blockInterchange b′ M`) and `a` (`Cattrace.ZigzagBraided.zpAssocIdLeft`); `U_A ⊗ ν_{A*,A}⁻¹` inserted
(`sxSyllepsisLeft` inverted); `M` through `U_A ⊗ b′` (`whiskerNatLeft U_A (braidNat U_{A*} M)`); the square of `b` at `(U_A, b)`;
`M` through `b_{A,X′}` (`braidNat U_A X_M`); `Θ_{A*,A,A}⁻¹`. Without boxes: `sxCoreZeta A A*` inverted. -/
def sxPsiL : sxHubT d P M ≫ braid A (d.dual ⊗ A) ≅ braid (d.dual ⊗ A) A ≫ sxHubS d P M :=
  Iso.refl (((𝟙 (d.dual ⊗ A) ⊗ₘ M) ≫ ((braid d.dual A ⊗ₘ 𝟙 A) ≫ (((P ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 A) ≫ assoc A d.dual A))) ≫
      braid A (d.dual ⊗ A)) ≪⊗≫
    whiskerLeftIso ((𝟙 (d.dual ⊗ A) ⊗ₘ M) ≫ (braid d.dual A ⊗ₘ 𝟙 A))
      (whiskerRightIso (Cattrace.ZigzagBraided.zpAssocIdRight P d.dual A) (braid A (d.dual ⊗ A))) ≪⊗≫
    whiskerLeftIso ((𝟙 (d.dual ⊗ A) ⊗ₘ M) ≫ (braid d.dual A ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)
      (braidNat P (𝟙 (d.dual ⊗ A))) ≪⊗≫
    whiskerRightIso (blockInterchange (braid d.dual A) M)
      (assoc A d.dual A ≫ braid A (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ P)) ≪⊗≫
    whiskerLeftIso (braid d.dual A ⊗ₘ 𝟙 A)
      (whiskerRightIso (Cattrace.ZigzagBraided.zpAssocIdLeft A d.dual M) (braid A (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ P))) ≪⊗≫
    whiskerLeftIso ((braid d.dual A ⊗ₘ 𝟙 A) ≫ assoc A d.dual A ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ M)))
      (whiskerRightIso (sxSyllepsisLeft A d.dual A).symm (braid A (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ P))) ≪⊗≫
    whiskerLeftIso ((braid d.dual A ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)
      (whiskerRightIso (whiskerNatLeft (𝟙 A) (braidNat (𝟙 d.dual) M))
        ((𝟙 A ⊗ₘ braid A d.dual) ≫ braid A (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ P))) ≪⊗≫
    whiskerLeftIso ((braid d.dual A ⊗ₘ 𝟙 A) ≫ assoc A d.dual A ≫ (𝟙 A ⊗ₘ braid d.dual A) ≫
        (𝟙 A ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))
      (whiskerRightIso (braidNat (𝟙 A) (braid A d.dual)) (𝟙 (d.dual ⊗ A) ⊗ₘ P)) ≪⊗≫
    whiskerLeftIso ((braid d.dual A ⊗ₘ 𝟙 A) ≫ assoc A d.dual A ≫ (𝟙 A ⊗ₘ braid d.dual A))
      (whiskerRightIso (braidNat (𝟙 A) (M ⊗ₘ 𝟙 d.dual)) ((braid A d.dual ⊗ₘ 𝟙 A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ P))) ≪⊗≫
    whiskerRightIso (Cattrace.ZigzagBraided.zbTheta d.dual A A).symm
      (((M ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 A) ≫ (braid A d.dual ⊗ₘ 𝟙 A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ P)) ≪⊗≫
    Iso.refl (braid (d.dual ⊗ A) A ≫ (assocInv A d.dual A ≫ (((M ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 A) ≫ ((braid A d.dual ⊗ₘ 𝟙 A) ≫
      (𝟙 (d.dual ⊗ A) ⊗ₘ P)))))

/-! ### The four propositions -/

/-- **(HUB-U)** (a proposition; NOT proved here): `u⁻¹ = open ; (ev ◁ regU) ; (srcE⁻¹ ▷ Y_L)`. Frame cells only. -/
def SXHubU : Prop :=
  (sxU d P M).inv =
    (sxOpenSrc d P M).hom ≫ sxEvHd d ◁ (sxRegU d P M).hom ≫
      (α_ (sxEvHd d) (braid (d.dual ⊗ A) A) (sxFrameL d P M)).inv ≫ (sxSrcE d).inv ▷ sxFrameL d P M

/-- **(HUB-U′)** (a proposition; NOT proved here): `u′ = (Y_R ◁ snkE⁻¹) ; (regU′ ▷ tl) ; close`. Frame cells only. -/
def SXHubU' : Prop :=
  (sxU' d P M).hom =
    sxFrameR d P M ◁ (sxSnkE d).inv ≫ (α_ (sxFrameR d P M) (braid A (d.dual ⊗ A)) (sxEvTl d)).inv ≫
      (sxRegU' d P M).hom ▷ sxEvTl d ≫ (sxCloseSnk d P M).hom

/-- **(CORE-BOX)** (a proposition; NOT proved here): `ψ_L = (regU ▷ dd) ; (bb ◁ θ⁻¹ ▷ dd) ; (bb ◁ regU′)` — NO event occurs. -/
def SXCoreBox : Prop :=
  (sxPsiL d P M).hom =
    (sxRegU d P M).hom ▷ braid A (d.dual ⊗ A) ≫
      (α_ (braid (d.dual ⊗ A) A) (sxFrameL d P M) (braid A (d.dual ⊗ A))).hom ≫
      braid (d.dual ⊗ A) A ◁ ((sxTheta d P M).inv ▷ braid A (d.dual ⊗ A)) ≫
      braid (d.dual ⊗ A) A ◁ (sxRegU' d P M).hom

/-- **(HUB-L)** (a proposition; NOT proved here): the cell `curl′` between the half-frame forms (`sxCurlFr'`) is
`(open ▷ 𝖰) ; snkE⁻¹ ; (ev ◁ ψ_L ▷ tl) ; srcE⁻¹ ; (𝖰* ◁ close)`. -/
def SXHubL : Prop :=
  (sxCurlFr' d P M).hom =
    (sxOpenSrc d P M).hom ▷ d.splitQ ≫ (sxEvHd d ≫ sxHubT d P M) ◁ (sxSnkE d).inv ≫
      (α_ (sxEvHd d) (sxHubT d P M) (braid A (d.dual ⊗ A) ≫ sxEvTl d)).hom ≫
      sxEvHd d ◁ (α_ (sxHubT d P M) (braid A (d.dual ⊗ A)) (sxEvTl d)).inv ≫
      sxEvHd d ◁ ((sxPsiL d P M).hom ▷ sxEvTl d) ≫
      sxEvHd d ◁ (α_ (braid (d.dual ⊗ A) A) (sxHubS d P M) (sxEvTl d)).hom ≫
      (α_ (sxEvHd d) (braid (d.dual ⊗ A) A) (sxHubS d P M ≫ sxEvTl d)).inv ≫
      (sxSrcE d).inv ▷ (sxHubS d P M ≫ sxEvTl d) ≫ d.splitQStar ◁ (sxCloseSnk d P M).hom

/-- **(CURL′) from the hub propositions**: `sx_curl'_assemble` at the cells of this file. -/
theorem sxCurl'_of_hub (hL : SXHubL d P M) (hU : SXHubU d P M) (hU' : SXHubU' d P M) (hCB : SXCoreBox d P M) :
    SXCurl' d P M :=
  sx_curl'_assemble (sxU d P M) (sxU' d P M) (sxTheta d P M) (sxOpenSrc d P M) (sxSnkE d) (sxSrcE d)
    (sxRegU d P M) (sxRegU' d P M) (sxCloseSnk d P M) (sxPsiL d P M) (sxCurlFr' d P M) hU hU' hCB hL

end

end TwoDualizableData

end Cattrace
