import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CurlPrimeHub
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CoreBoxAbstract
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Core
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.ThetaNatBox
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Parts
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger
import Cattrace.Bicategory.Monoidal.ThreeBlockBraiding
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# (CORE-BOX) proved: the box-carrying core of the corner (CURL′) of the saddle exchange

One theorem, proved, no `sorry` (proved by SHEAF G4 hand SXC, 2026-12-02): `sxCoreBox d P M : SXCoreBox d P M`. (CORE-BOX) is the
proposition `SXCoreBox d P M` of `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CurlPrimeHub`, unchanged:
`ψ_L = regU ▷ b_{A,X} ; b_{X,A} ◁ (θ⁻¹ ▷ b_{A,X}) ; b_{X,A} ◁ regU′` for the cells `sxPsiL`, `sxRegU`, `sxTheta`, `sxRegU'`, with `A` a 0-cell with
2-dualizable data `d`, `A* = d.dual`, `X = A* ⊗ A`, `X′ = A ⊗ A*` and two 1-cells `P`, `M : A ⟶ A` (the boxes). It belongs to the proof
of the corner (CURL′) of the saddle exchange (SX), the proposition `SaddleExchange d M P` of the statement module
(`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeStatements`).

## Proof

ONE application of the abstract theorem `Cattrace.SXCoreBoxAbstract.corebox_main`
(`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CoreBoxAbstract`: any bicategory) at twenty cells — the passenger cells
`Cattrace.ZigzagBraided.zpAssocIdRight P A* A`, `Cattrace.ZigzagBraided.zpAssocIdLeft A A* M`, `Cattrace.ZigzagBraided.zpAssocInvIdRight M A* A`
(`Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger`); `blockInterchange (braid A* A) M`; pseudonaturality squares of the
braiding `b` at the boxes and at two braidings; `sxSyllepsisLeft A A* A` (`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Parts`);
`Cattrace.ZigzagBraided.zbTheta A* A A` and `Cattrace.ZigzagBraided.zbSyllepsisRight A A* A` (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic`); the syllepses
`ν_{A⊗A*,A}`, `ν_{A*⊗A,A}`; two tensorators; the counit of the associator `assocCounit A A* A` — and three hypotheses, each a proved fact:

* `syllepsis_isModif (P ⊗ₘ 𝟙 A*) (𝟙 A)` (`Cattrace.Bicategory.Monoidal.ThreeBlockBraiding`), the landed modification axiom of the
  syllepsis: the box `P` across the inserted pair `b_{X′,A} ⊙ b_{A,X′}`;
* (Θ-NAT-BOX) `sxThetaNatBox A* A M` (`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.ThetaNatBox`): the box `M` across
  `Θ_{A*,A,A}`;
* N2, the pure-braid core `sxCore A A*` (`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Core`).

**The class.** The theorem binds `SymmetricMonoidalBicategoryWeak`, with `d : TwoDualizableData A`. Landed cells: `blockInterchange`
(`Cattrace.Bicategory.Monoidal.ShadowRearrangement`); `syllepsis` (`Cattrace.Bicategory.Monoidal.Weak.Sylleptic`); `assocCounit`,
`whiskerNatLeft`, `tensorLeftComp`, `tensorRightComp` (`Cattrace.Bicategory.Monoidal.Struct`).

**Source.** No document states it; (CORE-BOX) is a proposition of the proof of (SX), and this module is its proof.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (P M : A ⟶ A)

/-- **(CORE-BOX)**: `ψ_L = (regU ▷ b_{A,X}) ; (b_{X,A} ◁ θ⁻¹ ▷ b_{A,X}) ; (b_{X,A} ◁ regU′)`. -/
theorem sxCoreBox : SXCoreBox d P M :=
  SXCoreBoxAbstract.corebox_main
    (Cattrace.ZigzagBraided.zpAssocIdRight P d.dual A) (braidNat P (𝟙 (d.dual ⊗ A))) (blockInterchange (braid d.dual A) M)
    (Cattrace.ZigzagBraided.zpAssocIdLeft A d.dual M) (sxSyllepsisLeft A d.dual A) (whiskerNatLeft (𝟙 A) (braidNat (𝟙 d.dual) M))
    (braidNat (𝟙 A) (braid A d.dual)) (braidNat (𝟙 A) (M ⊗ₘ 𝟙 d.dual)) (Cattrace.ZigzagBraided.zbTheta d.dual A A)
    (syllepsis (A ⊗ d.dual) A) (braidNat (P ⊗ₘ 𝟙 d.dual) (𝟙 A)) (braidNat (braid d.dual A) (𝟙 A))
    (braidNat (𝟙 (d.dual ⊗ A)) M) (tensorLeftComp A (braid d.dual A) (P ⊗ₘ 𝟙 d.dual)) (syllepsis (d.dual ⊗ A) A)
    (tensorRightComp (M ⊗ₘ 𝟙 d.dual) (braid A d.dual) A) (assocCounit A d.dual A) (Cattrace.ZigzagBraided.zbSyllepsisRight A d.dual A)
    (Cattrace.ZigzagBraided.zpAssocInvIdRight M d.dual A) (braidNat (𝟙 A) (P ⊗ₘ 𝟙 d.dual))
    (syllepsis_isModif (P ⊗ₘ 𝟙 d.dual) (𝟙 A))
    (sxThetaNatBox d.dual A M)
    (sxCore A d.dual)

end TwoDualizableData

end Cattrace
