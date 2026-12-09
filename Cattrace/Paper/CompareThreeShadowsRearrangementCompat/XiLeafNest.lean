import Cattrace.Bicategory.Monoidal.NecklaceSlotOpen
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Core1

/-!
# The left xi ladder: cast rows for the nesting combinators

`nestIso P e` (a 2-cell nested under the strands `P`, `tlWhisk` strand by strand) is a cast when `e` is; `nestComp P f g` (nesting distributes over
composition: `tensorLeftComp` strand by strand) is a cast under the quasistrict fields. The rung casts of the ladder are the two Ξ comparisons nested
under the strands below the block (SCOPE_XI_L_DIRECT.md §7); `kit_closure` reaches them through these rows.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- A cast nested under strands is a cast. -/
theorem isCast_nestIso_of : (P : List B) → {X Y : B} → {f g : X ⟶ Y} → (e : f ≅ g) → IsCastIso e → IsCastIso (nestIso P e)
  | [], _, _, _, _, e, h => h
  | x :: xs, _, _, _, _, e, h => isCast_tlWhisk_of x _ (isCast_nestIso_of xs e h)

/-- Nesting distributes over composition by casts. -/
theorem isCast_nestComp : (P : List B) → {X Y Z : B} → (f : X ⟶ Y) → (g : Y ⟶ Z) → IsCastIso (nestComp P f g)
  | [], _, _, _, _, _ => IsCastIso.refl _
  | x :: xs, _, _, _, f, g => IsCastIso.trans (isCast_tlWhisk_of x _ (isCast_nestComp xs f g)) (isCast_tensorLeftComp _ _ _).symm

end MonoidalBicategory

end Cattrace
