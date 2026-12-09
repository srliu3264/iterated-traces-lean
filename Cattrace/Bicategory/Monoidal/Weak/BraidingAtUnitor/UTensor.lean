import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor.LunitFirst
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor.UTensor.Core

/-!
# The unit cell `u` of the braiding at a tensor, weak: `u_{Z⊗W}` is its split chain

DAG node `lem_braiding_unit_u_tensor_weak` (the weak unit leaf (Ξ₂)): G3 hand GR, 2026-12-02. The statement is G4's Prop
`BraidUnitUTensorWeak` (`Weak/BraidingAtUnitor`), as typed.

`braidUnitU_tensor_weak Z W : braidUnitUIso (Z ⊗ W) = braidUnitUSplitW Z W`, for all 0-cells `Z`, `W` of a braided monoidal bicategory in
the fully weak sense: the unit cell `u_{Z⊗W} : b_{I,Z⊗W} ⊙ R_{Z⊗W} ≅ L_{Z⊗W}` is the chain through the hexagon `R̂(I,Z,W)` at the unit and
the unit cells of the factors — `R̂₁(I,Z,W)`, `ρ•_{Z,W}`, `U_Z ⊗ u_W`, `μ_{Z,W}⁻¹`, `u_Z ⊗ U_W`, `λ•_{Z,W}`.

Proof: the bridge of `UTensor/Bridge` at the spectator `Y = I`. A candidate `v` for `u_{Z⊗W}` satisfies the bridge when the split chain of
the leaf `lunitFirst` at `(Y, Z ⊗ W)`, with `v` in the place of `u_{Z⊗W}`, is the true cell `b_{(L_Y, U_{Z⊗W})}`. The true cell `u_{Z⊗W}`
satisfies it: this is the leaf at `(I, Z ⊗ W)` (`braidNat_lunitFirst_weak`, `Weak/BraidingAtUnitor/LunitFirst`). The split chain
`braidUnitUSplitW Z W` satisfies it (`unitTensorBridge_split`, `UTensor/Core`): the (2,2) shuffle at `(I, I, Z, W)` in the context of the
frame (`UTensor/Frame`), the leaf at `(I, Z)`, `(I, W)`, and the core (`unitTensorCore`: three pastings in a bare bicategory, whose rules
are the unit forms of the six pentagon variants of the axiom, the modification axioms of the 2-unitors, naturalities and triangle
identities). At `Y = I` the bridge determines its candidate (`unitTensorBridge_unique`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- **(Ξ₂), the unit cell `u` of the braiding at a tensor, weak**: G4's Prop `BraidUnitUTensorWeak Z W`, i.e.
`u_{Z⊗W} = braidUnitUSplitW Z W`, in every braided monoidal bicategory in the fully weak sense. Proof: the bridge at the spectator
`Y = I` (`braidUnitU_tensor_weak_of_lunitFirst`) with the leaf `braidNat_lunitFirst_weak` at `(I, Z ⊗ W)`, `(I, Z)`, `(I, W)`. -/
theorem braidUnitU_tensor_weak (Z W : B) : BraidUnitUTensorWeak Z W :=
  braidUnitU_tensor_weak_of_lunitFirst Z W (braidNat_lunitFirst_weak (unitObj B) (Z ⊗ W))
    (braidNat_lunitFirst_weak (unitObj B) Z) (braidNat_lunitFirst_weak (unitObj B) W)

end Cattrace.BraidedMonoidalBicategory
