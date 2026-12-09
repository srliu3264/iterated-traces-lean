import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorLunit
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor.BridgeForms
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor.BridgeUnique
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor.BridgeSplit
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor.LunitFirst

/-!
# The braiding at the right unitor of its first variable, weak: `b_{(R_X, U_W)}` is its split chain

DAG node `lem_braiding_naturality_runit_weak` (the weak unit leaf (Ξ₁) of G4's direct route for the weak big square): G3 hand KT,
2026-12-02. The statement is G4's Prop `BraidNatRunitWeak` (`Weak/BraidingAtUnitor`), as typed.

`braidNat_runit_weak X W : braidNat (runit X) (𝟙 W) = braidNatRunitSplitW X W`, for all 0-cells `X`, `W` of a braided monoidal bicategory in
the fully weak sense: the pseudonaturality cell of the braiding at `R_X : X ⊗ I → X` is the chain through `u_W` and the hexagon `Ŝ(X,I,W)` —
`μ_{X,W}`, `U_X ⊗ u_W⁻¹`, `ρ_{X,W}⁻¹` (solved along `a`), `R_{b_{X,W}}⁻¹`, `ρ_{W,X}`, `Ŝ(X,I,W)⁻¹`.

Proof: the bridge at `Z = I`. The true cells `b_{(R_X,U_W)}`, `b_{(L_I,U_W)}` satisfy the bridge relation (`unitBridge_braidNat X I W`); the
second is its split chain (`braidNat_lunitFirst_weak I W`, `Weak/BraidingAtUnitor/LunitFirst`); the two split chains satisfy the relation too
(`unitBridge_split X I W`: the (3,1) shuffle at `(X, I, I, W)`); and at `Z = I` the relation determines its first cell
(`unitBridge_runit_unique`). Over the class of the hexagons alone the statement is false for general objects (a rescaling of `hexagonS`
keeps the data and moves the split chain): the shuffle axiom is needed, and it enters twice, through `unitBridge_split`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- **(Ξ₁), the pseudonaturality of the braiding at the right unitor of its first variable, weak**: G4's Prop `BraidNatRunitWeak X W`,
i.e. `b_{(R_X, U_W)} = braidNatRunitSplitW X W`, in every braided monoidal bicategory in the fully weak sense. Proof: the bridge at
`Z = I` (`unitBridge_braidNat`, `braidNat_lunitFirst_weak`, `unitBridge_split`, `unitBridge_runit_unique`). -/
theorem braidNat_runit_weak (X W : B) : BraidNatRunitWeak X W := by
  have hBR := unitBridge_braidNat X (unitObj B) W
  rw [show braidNat (lunit (unitObj B)) (𝟙 W) = braidNatLunitFirstSplitW (unitObj B) W from braidNat_lunitFirst_weak (unitObj B) W] at hBR
  exact unitBridge_runit_unique hBR (unitBridge_split X (unitObj B) W)

end Cattrace.BraidedMonoidalBicategory
