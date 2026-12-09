import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorLunit
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor.RunitAtUnit
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor.BridgeForms
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor.BridgeUnique
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor.BridgeSplit

/-!
# The braiding at the left unitor of its first variable, weak: `b_{(L_Z, U_W)}` is its split chain

DAG node `lem_braiding_naturality_lunit_first_weak` (the weak unit leaf (Ξ₄); a step on the way to (Ξ₁), `Weak/BraidingAtUnitor/Runit`):
G3 hand KT, 2026-12-02. The statement is G4's Prop `BraidNatLunitFirstWeak` (`Weak/BraidingAtUnitorLunit`), as typed.

`braidNat_lunitFirst_weak Z W : braidNat (lunit Z) (𝟙 W) = braidNatLunitFirstSplitW Z W`, for all 0-cells `Z`, `W` of a braided monoidal
bicategory in the fully weak sense: the pseudonaturality cell of the braiding at `L_Z : I ⊗ Z → Z` is the chain through `u_W` and the hexagon
`Ŝ(I,Z,W)` — `λ_{Z,W}`, `L_{b_{Z,W}}⁻¹`, `λ'_{W,Z}⁻¹`, `u_W⁻¹ ⊗ U_Z`, `μ_{W,Z}`, `Ŝ(I,Z,W)⁻¹`.

Proof: the bridge at `X = I`. The true cells `b_{(R_I,U_W)}`, `b_{(L_Z,U_W)}` satisfy the bridge relation (`unitBridge_braidNat I Z W`); the
first is its split chain (`braidNat_runit_unit_weak W`, the formal instance of (Ξ₁) at the unit object); the two split chains satisfy the
relation too (`unitBridge_split I Z W`: the (3,1) shuffle at `(I, I, Z, W)`); and at `X = I` the relation determines its second cell
(`unitBridge_lunit_unique`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- **(Ξ₄), the pseudonaturality of the braiding at the left unitor of its first variable, weak**: G4's Prop `BraidNatLunitFirstWeak Z W`,
i.e. `b_{(L_Z, U_W)} = braidNatLunitFirstSplitW Z W`, in every braided monoidal bicategory in the fully weak sense. Proof: the bridge at
`X = I` (`unitBridge_braidNat`, `braidNat_runit_unit_weak`, `unitBridge_split`, `unitBridge_lunit_unique`). -/
theorem braidNat_lunitFirst_weak (Z W : B) : BraidNatLunitFirstWeak Z W := by
  have hBR := unitBridge_braidNat (unitObj B) Z W
  rw [show braidNat (runit (unitObj B)) (𝟙 W) = braidNatRunitSplitW (unitObj B) W from braidNat_runit_unit_weak W] at hBR
  exact unitBridge_lunit_unique hBR (unitBridge_split (unitObj B) Z W)

end Cattrace.BraidedMonoidalBicategory
