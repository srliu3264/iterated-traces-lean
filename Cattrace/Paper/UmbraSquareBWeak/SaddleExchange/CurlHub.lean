import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Parts
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Frame

/-!
# The corner (CURL) of the saddle exchange reduced to a hub form: one bookkeeping proposition and one event-free proposition

Two theorems, proved, no `sorry`; two words, one cell and two propositions, stated and NOT proved here (typed and proved by SHEAF G4
hand SX, 2026-12-02). (CURL) is the proposition `SXCurl d P M` of `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Parts`, the
third corner identity of the frame of the saddle exchange (`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Frame`):
`sxCurlFr = 𝖯 ◁ t ; 𝖯 ◁ (θ⁻¹ ▷ 𝖯*) ; t′⁻¹ ▷ 𝖯*`. This module takes the two events `C = d.coev`, `C* = d.coevDual` off its cells and derives
it from two propositions: `sxCurl_of_hub : SXCurlHub d P M → SXCurlBox d P M → SXCurl d P M`.

## The cells

`A` is a 0-cell with 2-dualizable data `d`, `A* = d.dual`, `P`, `M : A ⟶ A`; `X = A* ⊗ A`, `X′ = A ⊗ A*`; `b` is the braiding, `a`, `a•` the
associator `a_{A,A*,A}` and its adjoint inverse, `L`, `L•` the left unitor and its adjoint inverse, `U` an identity 1-cell.
`Y_L = sxFrameL d P M`, `Y_R = sxFrameR d P M`, `θ = sxTheta d P M : Y_R ≅ Y_L`, `t = sxT d P M`, `t′ = sxT' d P M`, `K = sxK d P`,
`K′ = sxK' d M` are the cells of `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Parts`.

* `sxCoHd d = L•_A ⊙ (C ⊗ U_A) : A ⟶ X′ ⊗ A` (`ev₂`) and `sxCoTl d = (C* ⊗ U_A) ⊙ L_A : X′ ⊗ A ⟶ A` (`tl₂`) — the two events with the strand
  behind them; the half-frames are `𝖯 = ev₂ ⊙ a` and `𝖯* = a• ⊙ tl₂`.
* `sxOmega d P M : a ⊙ (Y_L ⊙ a•) ≅ a ⊙ (Y_R ⊙ a•)` (`Ω`) — words `X′ ⊗ A ⟶ X′ ⊗ A`, no event. Twelve cells: the pair `a ⊙ a•` at the end
  removed (the unit `assocUnit A A* A` of `a`, inverted); the tensorator `tensorLeftComp A (braid A* A) (P ⊗ₘ 𝟙 A*)` inverted; `P` out of
  `K` across `U_A ⊗ b_{A*,A}` (`whiskerNatLeft (𝟙 A) (braidNat (𝟙 A*) P)` inverted), across `M ⊗ U_X` (`blockInterchange M (𝟙 A* ⊗ₘ P)`
  inverted) and across `a` (`Cattrace.ZigzagBraided.zpAssocIdLeft A A* P` inverted) to the front; `M` across `a` (`Cattrace.ZigzagBraided.zpAssocIdRight M A* A` inverted);
  `Cattrace.ZigzagBraided.zbSyllepsisRight A A* A` inverted; `Cattrace.ZigzagBraided.zbTheta A* A A` inverted; the tensorator `tensorRightComp (M ⊗ₘ 𝟙 A*) (braid A A*) A`;
  `P` across `K′ ⊗ U_A` (`blockInterchange K′ P`) and across `b_{X,A}` (`braidNat (𝟙 X) P`); the pair `a ⊙ a•` inserted in front
  (`assocUnit A A* A`).

## The propositions and the theorems

* (CURL-BOX) `SXCurlBox d P M`: `Ω = a ◁ (θ⁻¹ ▷ a•)` — no event occurs. It is proved in
  `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CurlBox` (`sxCurlBox`).
* (CURL-HUB) `SXCurlHub d P M`: the cell `sxCurlFr d P M` is `t` behind `𝖯`, then `Ω` between `ev₂` and `tl₂`, then `t′⁻¹` before `𝖯*`, with
  the associators written out.
* `sx_curl_assemble` (any bicategory): for letters `ev`, `a`, `ai`, `tl₂`, isomorphisms `t`, `t′`, `θ`, `Ω`, `curl` of these shapes, the
  two identities (`hB`, `hH`) give `curl = (ev ⊙ a) ◁ t ; (ev ⊙ a) ◁ (θ⁻¹ ▷ (ai ⊙ tl₂)) ; t′⁻¹ ▷ (ai ⊙ tl₂)` with one associator. Coherence
  only.
* `sxCurl_of_hub`: (CURL-HUB) and (CURL-BOX) give (CURL) — `sx_curl_assemble` at the cells of this module.

**The class.** `sx_curl_assemble` binds a bicategory, nothing else. The cells, the propositions and `sxCurl_of_hub` are typed over
and bind `SymmetricMonoidalBicategoryWeak`, with `d : TwoDualizableData A`. Cells of other modules: `Cattrace.ZigzagBraided.zpAssocIdLeft`,
`Cattrace.ZigzagBraided.zpAssocIdRight` (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger`); `Cattrace.ZigzagBraided.zbSyllepsisRight`, `Cattrace.ZigzagBraided.zbTheta`
(`Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic`); landed: `blockInterchange`
(`Cattrace.Bicategory.Monoidal.ShadowRearrangement`); `assocUnit`, `whiskerNatLeft`, `tensorLeftComp`, `tensorRightComp`
(`Cattrace.Bicategory.Monoidal.Struct`).

**Source.** No document states it; (CURL) is a corner identity of the frame of the saddle exchange (SX), the proposition
`SaddleExchange d M P` of the statement module (`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeStatements`), and this module is the cut
of its proof.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

/-- **The assembly of (CURL), in any bicategory.** If `Ω = a ◁ θ⁻¹ ▷ a•` (`hB`) and `curl` is `Ω` between `ev`, `tl₂` and the
conversions `t`, `t′` (`hH`), then `curl = ((ev ⊙ a) ◁ t) ; ((ev ⊙ a) ◁ θ⁻¹ ▷ (a• ⊙ tl₂)) ; (t′⁻¹ ▷ (a• ⊙ tl₂))`: coherence only. -/
theorem sx_curl_assemble {C : Type u} [Bicategory.{w, v} C] {a₀ w₀ x₀ : C}
    {ev : a₀ ⟶ x₀} {a : x₀ ⟶ w₀} {ai : w₀ ⟶ x₀} {tl₂ : x₀ ⟶ a₀} {YL YR : w₀ ⟶ w₀} {tl : w₀ ⟶ a₀} {hd' : a₀ ⟶ w₀}
    (t : tl ≅ YL ≫ (ai ≫ tl₂)) (t' : hd' ≅ (ev ≫ a) ≫ YR) (θ : YR ≅ YL)
    (Ω : a ≫ (YL ≫ ai) ≅ a ≫ (YR ≫ ai)) (curl : (ev ≫ a) ≫ tl ≅ hd' ≫ (ai ≫ tl₂))
    (hB : Ω.hom = a ◁ (θ.inv ▷ ai))
    (hH : curl.hom = (ev ≫ a) ◁ t.hom ≫
      ((α_ ev a (YL ≫ (ai ≫ tl₂))).hom ≫ ev ◁ (a ◁ (α_ YL ai tl₂).inv ≫ (α_ a (YL ≫ ai) tl₂).inv)) ≫
      ev ◁ (Ω.hom ▷ tl₂) ≫
      (ev ◁ ((α_ a (YR ≫ ai) tl₂).hom ≫ a ◁ (α_ YR ai tl₂).hom) ≫ (α_ ev a (YR ≫ (ai ≫ tl₂))).inv ≫
        (α_ (ev ≫ a) YR (ai ≫ tl₂)).inv) ≫
      t'.inv ▷ (ai ≫ tl₂)) :
    curl.hom = (ev ≫ a) ◁ t.hom ≫ (ev ≫ a) ◁ (θ.inv ▷ (ai ≫ tl₂)) ≫ (α_ (ev ≫ a) YR (ai ≫ tl₂)).inv ≫
      t'.inv ▷ (ai ≫ tl₂) := by
  rw [hH, hB]
  bicategory

noncomputable section

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (P M : A ⟶ A)

/-- The source event `C` with the strand behind it: `ev₂ = L•_A ⊙ (C ⊗ U_A) : A ⟶ (A ⊗ A*) ⊗ A`; `𝖯 = ev₂ ⊙ a`. -/
abbrev sxCoHd : A ⟶ (A ⊗ d.dual) ⊗ A := lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A)

/-- The sink event `C*` with the strand behind it: `tl₂ = (C* ⊗ U_A) ⊙ L_A : (A ⊗ A*) ⊗ A ⟶ A`; `𝖯* = a• ⊙ tl₂`. -/
abbrev sxCoTl : (A ⊗ d.dual) ⊗ A ⟶ A := (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A

/-- **`Ω : a ⊙ Y_L ⊙ a• ≅ a ⊙ Y_R ⊙ a•`**, the cell `curl` with the events `C`, `C*` stripped (module docstring). Syllepsis
components: `ν_{A,A*}⁻¹` (`Cattrace.ZigzagBraided.zbSyllepsisRight A A* A` inverted), `ν_{A*,A}` (inside `Θ⁻¹`). -/
def sxOmega : assoc A d.dual A ≫ (sxFrameL d P M ≫ assocInv A d.dual A) ≅
    assoc A d.dual A ≫ (sxFrameR d P M ≫ assocInv A d.dual A) :=
  Iso.refl (assoc A d.dual A ≫ (((M ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((𝟙 A ⊗ₘ sxK d P) ≫ (braid A (A ⊗ d.dual) ≫
      assoc A d.dual A))) ≫ assocInv A d.dual A)) ≪⊗≫
    whiskerLeftIso (assoc A d.dual A ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ sxK d P) ≫ braid A (A ⊗ d.dual))
      (assocUnit A d.dual A).symm ≪⊗≫
    whiskerLeftIso (assoc A d.dual A ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ A)))
      (whiskerRightIso (tensorLeftComp A (braid d.dual A) (P ⊗ₘ 𝟙 d.dual)).symm (braid A (A ⊗ d.dual))) ≪⊗≫
    whiskerLeftIso (assoc A d.dual A ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ A)))
      (whiskerRightIso (whiskerNatLeft (𝟙 A) (braidNat (𝟙 d.dual) P)).symm (braid A (A ⊗ d.dual))) ≪⊗≫
    whiskerLeftIso (assoc A d.dual A)
      (whiskerRightIso (blockInterchange M (𝟙 d.dual ⊗ₘ P)).symm
        ((𝟙 A ⊗ₘ braid d.dual A) ≫ braid A (A ⊗ d.dual))) ≪⊗≫
    whiskerRightIso (Cattrace.ZigzagBraided.zpAssocIdLeft A d.dual P).symm
      ((M ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ braid d.dual A) ≫ braid A (A ⊗ d.dual)) ≪⊗≫
    whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ P)
      (whiskerRightIso (Cattrace.ZigzagBraided.zpAssocIdRight M d.dual A).symm ((𝟙 A ⊗ₘ braid d.dual A) ≫ braid A (A ⊗ d.dual))) ≪⊗≫
    whiskerLeftIso ((𝟙 (A ⊗ d.dual) ⊗ₘ P) ≫ ((M ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 A))
      (whiskerRightIso (Cattrace.ZigzagBraided.zbSyllepsisRight A d.dual A).symm
        (assoc A d.dual A ≫ (𝟙 A ⊗ₘ braid d.dual A) ≫ braid A (A ⊗ d.dual))) ≪⊗≫
    whiskerLeftIso ((𝟙 (A ⊗ d.dual) ⊗ₘ P) ≫ ((M ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 A) ≫ (braid A d.dual ⊗ₘ 𝟙 A))
      (Cattrace.ZigzagBraided.zbTheta d.dual A A).symm ≪⊗≫
    whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ P)
      (whiskerRightIso (tensorRightComp (M ⊗ₘ 𝟙 d.dual) (braid A d.dual) A)
        (braid (d.dual ⊗ A) A ≫ assocInv A d.dual A)) ≪⊗≫
    whiskerRightIso (blockInterchange (sxK' d M) P) (braid (d.dual ⊗ A) A ≫ assocInv A d.dual A) ≪⊗≫
    whiskerLeftIso (sxK' d M ⊗ₘ 𝟙 A)
      (whiskerRightIso (braidNat (𝟙 (d.dual ⊗ A)) P) (assocInv A d.dual A)) ≪⊗≫
    whiskerRightIso (assocUnit A d.dual A)
      ((sxK' d M ⊗ₘ 𝟙 A) ≫ braid (d.dual ⊗ A) A ≫ (P ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assocInv A d.dual A) ≪⊗≫
    Iso.refl (assoc A d.dual A ≫ ((assocInv A d.dual A ≫ ((sxK' d M ⊗ₘ 𝟙 A) ≫ (braid (d.dual ⊗ A) A ≫
      (P ⊗ₘ 𝟙 (d.dual ⊗ A))))) ≫ assocInv A d.dual A))

/-- **(CURL-BOX)** (a proposition; NOT proved here): `Ω = a ◁ θ⁻¹ ▷ a•` — NO event occurs. -/
def SXCurlBox : Prop :=
  (sxOmega d P M).hom = assoc A d.dual A ◁ ((sxTheta d P M).inv ▷ assocInv A d.dual A)

/-- **(CURL-HUB)** (a proposition; NOT proved here): the cell `curl` between the half-frame forms (`sxCurlFr`) is
`(𝖯 ◁ t) ; (ev₂ ◁ Ω ▷ tl₂) ; (t′⁻¹ ▷ 𝖯*)` (associators of `B` written out). -/
def SXCurlHub : Prop :=
  (sxCurlFr d P M).hom =
    (sxCoHd d ≫ assoc A d.dual A) ◁ (sxT d P M).hom ≫
      ((α_ (sxCoHd d) (assoc A d.dual A) (sxFrameL d P M ≫ (assocInv A d.dual A ≫ sxCoTl d))).hom ≫
        sxCoHd d ◁ (assoc A d.dual A ◁ (α_ (sxFrameL d P M) (assocInv A d.dual A) (sxCoTl d)).inv ≫
          (α_ (assoc A d.dual A) (sxFrameL d P M ≫ assocInv A d.dual A) (sxCoTl d)).inv)) ≫
      sxCoHd d ◁ ((sxOmega d P M).hom ▷ sxCoTl d) ≫
      (sxCoHd d ◁ ((α_ (assoc A d.dual A) (sxFrameR d P M ≫ assocInv A d.dual A) (sxCoTl d)).hom ≫
          assoc A d.dual A ◁ (α_ (sxFrameR d P M) (assocInv A d.dual A) (sxCoTl d)).hom) ≫
        (α_ (sxCoHd d) (assoc A d.dual A) (sxFrameR d P M ≫ (assocInv A d.dual A ≫ sxCoTl d))).inv ≫
        (α_ (sxCoHd d ≫ assoc A d.dual A) (sxFrameR d P M) (assocInv A d.dual A ≫ sxCoTl d)).inv) ≫
      (sxT' d P M).inv ▷ (assocInv A d.dual A ≫ sxCoTl d)

/-- **(CURL) from the hub propositions**: `sx_curl_assemble` at the cells of this file. -/
theorem sxCurl_of_hub (hH : SXCurlHub d P M) (hB : SXCurlBox d P M) : SXCurl d P M :=
  sx_curl_assemble (ev := sxCoHd d) (a := assoc A d.dual A) (ai := assocInv A d.dual A) (tl₂ := sxCoTl d)
    (sxT d P M) (sxT' d P M) (sxTheta d P M) (sxOmega d P M) (sxCurlFr d P M) hB hH

end

end TwoDualizableData

end Cattrace
