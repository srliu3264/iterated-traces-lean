import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.SourceFrame
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.SigmaSrcIn
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.SigmaSrcOut
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterSrcSquare
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.InnerSrcHead
import Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSnd
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSource
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The source passenger forms of the raw lower rearrangement of the shadow, without hypothesis: `gammaPassSrcSnd`, `gammaPassSrcFst`

Two theorems, proved, no `sorry` (proved by SHEAF G4 hands PS2 and PS3, 2026-12-02). `Γ(dR; dS; M, N) = κ ; σ ; κ⁻¹` is the raw
lower rearrangement `gammaLower` of the shadow for two raw event data `dR : ShadowEvents R`, `dS : ShadowEvents S` and two boxes
`M : R ⟶ S`, `N : S ⟶ R` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`). A PASSENGER is a 1-cell `z`
read inside an event of a datum; read inside a SOURCE event it is the same as `z` joined, from the left, to the box that this
source feeds.

* `gammaPassSrcSnd dR dS M N z : GammaPassSrcSnd dR dS z M N` (the proposition of
  `Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSnd`) — the source of the SECOND datum (`z : S ⟶ S`): `Γ` at the datum
  `dS.withSource (dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual))` against `Γ(dR; dS; M, z ⊙ N)`;
* `gammaPassSrcFst dR dS M N z` — the source of the FIRST datum (`z : R ⟶ R`), against `Γ(dR; dS; z ⊙ M, N)`. No proposition is
  named for it: its statement is the conclusion of `gammaPassSrcFst_of` written out, with (LC), the zigzag passenger iso
  `Cattrace.ZigzagBraided.passLoSrc dR.coev dR.ev z` (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger`).

**Proof.** The frame's `gammaPassSrcSnd_of`, `gammaPassSrcFst_of`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.SourceFrame`) at the four squares `kappaPassInnerSrc`
(`….Passenger.InnerSrcHead`), `kappaPassOuterSrc` (`….Passenger.OuterSrcSquare`), `sigmaPassSrcInOut` (`….Passenger.SigmaSrcIn`),
`sigmaPassSrcOutIn` (`….Passenger.SigmaSrcOut`); each uses one `κ` square as it is stated and the other with the two data and the
two boxes exchanged.

**The class.** Typed over and bound to `SymmetricMonoidalBicategoryWeak`.

**Source.** No document states it; it is the agents' (the passenger calculus of G4's direct route for the weak big square).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowEvents
open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S) (M : R ⟶ S) (N : S ⟶ R)

/-- **The passenger in the source of the SECOND datum** (no hypothesis). -/
theorem gammaPassSrcSnd (z : S ⟶ S) : GammaPassSrcSnd dR dS z M N :=
  gammaPassSrcSnd_of dR dS M N z (kappaPassInnerSrc dR dS z M N) (sigmaPassSrcInOut dR dS z M N)
    (kappaPassOuterSrc dS dR z N M)

/-- **The passenger in the source of the FIRST datum** (no hypothesis; the inner square with the data exchanged). -/
theorem gammaPassSrcFst (z : R ⟶ R) :
    gammaLower (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N =
      dR.shPassSrc z (M ≫ (dS.T ≫ N)) ≪≫ dR.shMapIso (α_ z M (dS.T ≫ N)).symm ≪≫
        gammaLower dR dS (z ≫ M) N ≪≫
        (dS.shMapIso
          (whiskerLeftIso N (whiskerRightIso (Cattrace.ZigzagBraided.passLoSrc dR.coev dR.ev z).symm M ≪≫ α_ dR.T z M))).symm :=
  gammaPassSrcFst_of dR dS M N z (kappaPassOuterSrc dR dS z M N) (sigmaPassSrcOutIn dR dS z M N)
    (kappaPassInnerSrc dS dR z N M)

end Cattrace.ShadowEvents
