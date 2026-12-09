import Cattrace.Paper.UmbraSquareBWeak.FramesAgreeSourceOfCocycle
import Cattrace.Paper.UmbraSquareBWeak.SinkBoxForm
import Cattrace.Paper.UmbraSquareBWeak.Leaves.MidBoxFrame
import Cattrace.Paper.UmbraSquareBWeak.Leaves.PassLoSnkCompProof
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSinkFst
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TriangleAdjunction
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.BraidedPairDatum
import Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeStatements
import Cattrace.Paper.UmbraSquareBWeak.RightHalf
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement

/-!
# The conversion at an arbitrary sink, the conversion `μK`, and the frames at the source with two of three frames discharged

Three cells and one theorem, proved, no `sorry` (typed and proved by SHEAF G4 hand RF, 2026-12-02). `d : TwoDualizableData A`; `A*` is
`d.dual`, `C = d.coev`, `E = d.ev`, `C* = d.coevDual`, `b′ = b_{A*,A}`, `U` an identity 1-cell, and
`Z(C, F) = MonoidalBicategory.triangleOneCell d.coev F` the zigzag 1-cell of a source and a sink.

* `bigSqMuSink d F : F ≅ (U_{A*} ⊗ Z(C, F)) ⊙ E`, for EVERY sink `F : A* ⊗ A ⟶ I` — "the sink `F` is the genuine sink `E` behind the box
  `Z(C, F)`": the round trip `DualPair.tensorLeftRoundTrip` of the pair `genuineDualPair d`, inverted, `genuineEvLegIso d` inverted
  (`Cattrace.Paper.UmbraSquareBWeak.SinkBoxForm`), the tensorator of `U_{A*} ⊗ −` and the re-bracketing
  `bigSqZBracket d F`. It is the text of `genSinkBoxIso` of that module with its sink replaced by an arbitrary 1-cell `F`.
* `bigSqZBracket d F` — the re-bracketing `(coevLegLeft ⊙ (U_A ⊗ F)) ⊙ R_A ≅ Z(C, F)`, associators only.
* `bigSqMuK d := bigSqMuSink d (b′ ⊙ C*) : b′ ⊙ C* ≅ (U_{A*} ⊗ (bigSqEvK d).T) ⊙ E` — the conversion at the sink of the pair of events
  `bigSqEvK d` (`Cattrace.Paper.UmbraSquareBWeak.FramesAgreeSourceOfCocycle`).
* `framesAgreeSrc_of_cocycle_muK d M N P hCoc hU hSnkF hSnkK hSrcM hS : FramesAgreeSrc d M N P` — `FramesAgreeSrc_of_cocycle`
  (`Cattrace.Paper.UmbraSquareBWeak.FramesAgreeSourceOfCocycle`) at `μK = bigSqMuK d`, with its box frame and its target frame discharged by
  `midBoxFrame` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.MidBoxFrame`) and `midTargetFrame`
  (`Cattrace.Paper.UmbraSquareBWeak.Leaves.PassLoSnkCompProof`). What remains as hypotheses: the cocycle instance
  `MidCocycle d M N P`, `UAtSource d M N P`, three passenger squares, and the source frame `MidSourceFrame d M N P (bigSqMuK d)`.

**The class.** Typed over, and the theorem binds, `SymmetricMonoidalBicategoryWeak`.

**Source.** No document states it. `bigSqMuK` and the theorem are used in the assembly of the route (a later
module).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

noncomputable section

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A)

/-- The bracketing `(K''_A ⊙ (U_A ⊗ F)) ⊙ R_A ≅ Z(C, F)` for an arbitrary sink `F` (associators only). -/
def bigSqZBracket (F : d.dual ⊗ A ⟶ unitObj B) :
    ((genuineDualPair d).coevLegLeft A ≫ (𝟙 A ⊗ₘ F)) ≫ runit A ≅ MonoidalBicategory.triangleOneCell d.coev F :=
  show ((lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A) ≫ (𝟙 A ⊗ₘ F)) ≫ runit A ≅
      lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A ≫ (𝟙 A ⊗ₘ F) ≫ runit A from
    Iso.refl _ ≪⊗≫ Iso.refl _

/-- **The conversion at an arbitrary sink**: `F ≅ (U_{A*} ⊗ Z(C, F)) ⊙ E` — "the sink `F` is the genuine sink `E` behind the box
`Z(C, F)`" (the text of `genSinkBoxIso` at an arbitrary sink). -/
def bigSqMuSink (F : d.dual ⊗ A ⟶ unitObj B) :
    F ≅ (𝟙 d.dual ⊗ₘ MonoidalBicategory.triangleOneCell d.coev F) ≫ d.ev :=
  ((genuineDualPair d).tensorLeftRoundTrip A (unitObj B) F).symm ≪≫
    whiskerLeftIso (𝟙 d.dual ⊗ₘ ((genuineDualPair d).coevLegLeft A ≫ (𝟙 A ⊗ₘ F))) (genuineEvLegIso d).symm ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso
      (tensorLeftComp d.dual ((genuineDualPair d).coevLegLeft A ≫ (𝟙 A ⊗ₘ F)) (runit A) ≪≫
        (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 d.dual)) (bigSqZBracket d F)))
      d.ev

/-- **The conversion cell `μK`** at the sink `b′ ⊙ C*` of the braided upper pair: `b′ ⊙ C* ≅ (U_{A*} ⊗ K̂) ⊙ E`,
`K̂ = Z(C, b′C*)`. -/
def bigSqMuK : braid d.dual A ≫ d.coevDual ≅ (𝟙 d.dual ⊗ₘ (bigSqEvK d).T) ≫ d.ev :=
  bigSqMuSink d (braid d.dual A ≫ d.coevDual)

variable (M N P : A ⟶ A)

/-- **`FramesAgreeSrc` at the defined conversion, its box frame and its target frame discharged**: `FramesAgreeSrc d M N P` from the
cocycle instance, `UAtSource`, the three passengers and the source frame `MidSourceFrame d M N P (bigSqMuK d)` alone. -/
theorem framesAgreeSrc_of_cocycle_muK
    (hCoc : MidCocycle d M N P) (hU : UAtSource d M N P)
    (hSnkF : ShadowEvents.GammaPassSnkFst (lowerEvents d) (lowerEvents d) M (N ≫ d.TStar) ((genSinkEvents d P).T))
    (hSnkK : ShadowEvents.GammaPassSnkFst (lowerEvents d) (upperEvents d).braided (M ≫ ((lowerEvents d).T ≫ N)) P (bigSqEvK d).T)
    (hSrcM : ShadowEvents.GammaPassSrcFst (bigSqEvK d) (upperEvents d).braided M ((lowerEvents d).T ≫ N) P)
    (hS : MidSourceFrame d M N P (bigSqMuK d)) :
    FramesAgreeSrc d M N P :=
  FramesAgreeSrc_of_cocycle d M N P (bigSqMuK d) hCoc hU hSnkF hSnkK hSrcM hS
    (midBoxFrame d M N P (bigSqMuK d)) (midTargetFrame d M N P (bigSqMuK d))

end

end TwoDualizableData

end Cattrace
