import Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSinkFst
import Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSnd
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterSquare
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.InnerHead
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.SigmaIn
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.SigmaOut
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The sink passenger forms of the raw lower rearrangement of the shadow, without hypothesis: `gammaPassSnkFst`, `gammaPassSnkSnd`

Two theorems, proved, no `sorry` (proved by SHEAF G4 hand PS, 2026-12-02). `Γ(dR; dS; M, N) = κ ; σ ; κ⁻¹` is the raw lower
rearrangement `gammaLower` of the shadow for two raw event data `dR : ShadowEvents R`, `dS : ShadowEvents S` and two boxes
`M : R ⟶ S`, `N : S ⟶ R` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`). A PASSENGER is a 1-cell `z`
read inside an event of a datum; read inside a SINK event it is the same as `z` joined to the box that feeds that sink. The two
statements are the propositions of the frame modules `Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSinkFst` and
`Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSnd`, here with no hypothesis:

* `gammaPassSnkFst dR dS M N z : GammaPassSnkFst dR dS M N z` — the sink of the FIRST datum (`z : R ⟶ R`): `Γ` at the datum
  `dR.withSink ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)` is `Γ(dR; dS; M, N ⊙ z)` between isomorphisms of shadows — the sink passenger iso
  `shPassSnk` of the shadow and `shMapIso` of associators and of (LS), the zigzag passenger iso `Cattrace.ZigzagBraided.passLoSnk z dR.coev dR.ev`
  (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger`);
* `gammaPassSnkSnd dR dS M N z : GammaPassSnkSnd dR dS z M N` — the sink of the SECOND datum (`z : S ⟶ S`), with
  `Γ(dR; dS; M ⊙ z, N)`.

**Proof.** The frame's `gammaPassSnkFst_of`, `gammaPassSnkSnd_of` at the four squares `kappaPassOuterSnk`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterSquare`), `kappaPassInnerSnk` (`….Passenger.InnerHead`),
`sigmaPassSnkInOut` (`….Passenger.SigmaIn`), `sigmaPassSnkOutIn` (`….Passenger.SigmaOut`); each uses one `κ` square as it is
stated and the other with the two data and the two boxes exchanged.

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

/-- **The passenger in the sink of the FIRST datum**: `Γ((C'_R, (U ⊗ z) ⊙ E'_R); dS; M, N) = shPassSnk ; sh_R(a) ; Γ(dR; dS; M, N ⊙ z) ;
sh_S(N ◁ ((LS) ▷ M))` — no hypothesis. -/
theorem gammaPassSnkFst (z : R ⟶ R) : GammaPassSnkFst dR dS M N z :=
  gammaPassSnkFst_of dR dS M N z (kappaPassOuterSnk dR dS z M N) (sigmaPassSnkOutIn dR dS z M N)
    (kappaPassInnerSnk dS dR z N M)

/-- **The passenger in the sink of the SECOND datum** — no hypothesis. -/
theorem gammaPassSnkSnd (z : S ⟶ S) : GammaPassSnkSnd dR dS z M N :=
  gammaPassSnkSnd_of dR dS M N z (kappaPassInnerSnk dR dS z M N) (sigmaPassSnkInOut dR dS z M N)
    (kappaPassOuterSnk dS dR z N M)

end Cattrace.ShadowEvents
