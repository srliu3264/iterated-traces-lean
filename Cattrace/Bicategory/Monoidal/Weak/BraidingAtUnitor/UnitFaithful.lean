import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeakBricks
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR1

/-!
# Tensoring a square with the unit object is faithful (regions (C-L), (C-R) of the bridge)

DAG node `lem_braiding_naturality_unitor_bridge_weak` (the bridge of the weak unit leaves of the braiding: the two cancellations of the
bridge between `b` at `R_X` and `b` at `L_Z`), part `Weak/BraidingAtUnitor/UnitFaithful`: G3 hand KT, 2026-12-02. The statements are the
agent's; no source states them.

`whiskerNatLeft (𝟙 I) m` (the square `m` under `U_I ⊗ −`) determines `m`, and `whiskerNatRight n (𝟙 I)` (under `− ⊗ U_I`) determines `n`:
the square under the tensor is `tlWhisk I m` (`trWhisk n I`) between two tensorators (`whiskerNatLeft_id_eq_tlWhisk`,
`whiskerNatRight_id_eq_trWhisk`), and `U_I ⊗ −`, `− ⊗ U_I` are injective on 2-cells because `L`, `R` are pseudonatural equivalences
(`eq_of_tensorLeftHom₁₁_eq`, `eq_of_tensorRightHom₁₁_eq`: `lunitNat_natural₂`, `runitNat_natural₂` and the cancellation along `L_X`, `R_X`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- **(C-L) `U_I ⊗ −` is faithful on squares**: if two squares `m, m' : x ≫ s' ≅ s ≫ y` agree under `whiskerNatLeft (𝟙 I)`, they are
equal. -/
theorem whiskerNatLeft_unit_injective {X X' Y Y' : B} {x : X ⟶ X'} {s' : X' ⟶ Y'} {s : X ⟶ Y} {y : Y ⟶ Y'} {m m' : x ≫ s' ≅ s ≫ y}
    (h : (whiskerNatLeft (𝟙 (unitObj B)) m).hom = (whiskerNatLeft (𝟙 (unitObj B)) m').hom) : m = m' := by
  rw [whiskerNatLeft_id_eq_tlWhisk, whiskerNatLeft_id_eq_tlWhisk] at h
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.cancel_iso_hom_left, Iso.cancel_iso_inv_right] at h
  ext
  exact eq_of_tensorLeftHom₁₁_eq h

/-- **(C-R) `− ⊗ U_I` is faithful on squares**: if two squares `n, n' : x ≫ s' ≅ s ≫ y` agree under `whiskerNatRight − (𝟙 I)`, they are
equal. -/
theorem whiskerNatRight_unit_injective {X X' Y Y' : B} {x : X ⟶ X'} {s' : X' ⟶ Y'} {s : X ⟶ Y} {y : Y ⟶ Y'} {n n' : x ≫ s' ≅ s ≫ y}
    (h : (whiskerNatRight n (𝟙 (unitObj B))).hom = (whiskerNatRight n' (𝟙 (unitObj B))).hom) : n = n' := by
  rw [whiskerNatRight_id_eq_trWhisk, whiskerNatRight_id_eq_trWhisk] at h
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.cancel_iso_hom_left, Iso.cancel_iso_inv_right] at h
  ext
  exact eq_of_tensorRightHom₁₁_eq h

end Cattrace.BraidedMonoidalBicategory
