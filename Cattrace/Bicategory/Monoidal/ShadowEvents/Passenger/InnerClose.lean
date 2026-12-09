import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.InnerMerge
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.InnerInterchange
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.InnerSquare
import Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSinkFst
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# `κ` with the passenger in its inner sink, from three of its squares: `kappaPassInnerSnk_of_three`

One theorem, proved, no `sorry` (proved by SHEAF G4 hand PK, 2026-12-02). `κ` is `kappaLower dR dS M N`, the first factor of the
raw lower rearrangement `Γ = κ ; σ ; κ⁻¹` of the shadow (`gammaLower`; raw event data `dR : ShadowEvents R`,
`dS : ShadowEvents S`, boxes `M : R ⟶ S`, `N : S ⟶ R`), and (k1)–(k20) are its twenty cells in the order of its tails
`kappaTail_j` (`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink`); `kappaStep_j` is the j-th of them as
a step (`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.KappaSteps`). The INNER SINK PASSENGER is a 1-cell `z : S ⟶ S` in the
sink `(U_{S'} ⊗ z) ⊙ E'_S` of the second datum (`dS.withSink ((𝟙 dS.dual ⊗ₘ z) ≫ dS.ev)`); it travels through the word to the box
`M`, which it joins (`M ≫ z`). `kappaPassInnerSnk_of_three`: the proposition `KappaPassInnerSnk dR dS M N z`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSinkFst`) from the three propositions `KpiSq₁` (the split (k1)), `KpiSq₁₁`,
`KpiSq₁₂` (the cells (k11), (k12), which pass the box `N` on the passenger's route) of
`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.InnerSquare`.

**Proof.** `kappaPassInnerSnk_of` (`….Passenger.InnerSquare`) at the squares `kpi_sq₁₀` (`….Passenger.InnerInterchange`) and
`kpi_sq₁₃` (`….Passenger.InnerMerge`). The three hypotheses are proved in `….Passenger.InnerHead` and `….Passenger.InnerAssoc`.

**The class.** Typed over and bound to `SymmetricMonoidalBicategoryWeak`.

**Source.** No document states it; it is the agents' (the passenger calculus of G4's direct route for the weak big square).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowEvents
open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S) (z : S ⟶ S) (M : R ⟶ S) (N : S ⟶ R)

/-- **`κ` with the passenger in its INNER sink, from three of its squares** (its hypotheses: the split (k1) and the two cubes (k11), (k12)). -/
theorem kappaPassInnerSnk_of_three (h₁ : KpiSq₁ dR dS z M N) (h₁₁ : KpiSq₁₁ dR dS z M N) (h₁₂ : KpiSq₁₂ dR dS z M N) :
    KappaPassInnerSnk dR dS M N z :=
  kappaPassInnerSnk_of dR dS z M N h₁ (kpi_sq₁₀ dR dS z M N) h₁₁ h₁₂ (kpi_sq₁₃ dR dS z M N)

end Cattrace.ShadowEvents
