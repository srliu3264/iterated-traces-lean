import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.AutClassTransportRel

/-!
# `Aut(𝟙 X)` as an additive abelian group, and the class maps as additive maps

Part 3 of the transport brick `lem_braiding_unit_agree_weak_aut_class_transport` (G3, hand NL; region C1 of the direct proof of
`lem_braiding_unit_2cells_agree_weak`, hand BU's PLAN.md §11.4): the bookkeeping behind the additive reading. The ledgers of `BraidPseudonatAtUnitMain`
and `Shuffle22Classes` are long sums `relClass … ≪≫ relClass … ≪≫ …` in `Aut(𝟙 X) = (𝟙 X ≅ 𝟙 X)`, whose terms cancel in pairs that are far apart;
`Aut(𝟙 X)` is abelian by Eckmann–Hilton (`endo_id_comm`), so the cancellations are the business of `abel`, once the sums are written additively.

* `AutId.instAddCommGroup` (scoped, `open scoped Cattrace.Bicategory.AutId`): `AddCommGroup (𝟙 X ≅ 𝟙 X)` with `a + b := a ≪≫ b`, `0 := Iso.refl`,
  `-a := a.symm`. The conversion lemmas `trans_eq_add`, `symm_eq_neg`, `refl_eq_zero` (all `rfl`) rewrite a ledger into a sum; `hom_add`, `hom_neg`,
  `hom_zero` read a sum back as a 2-cell.
* `autClass_add`, `autClass_neg`, `relClass_neg`, `autTransport_add`, `autTransport_neg`, `autTransport_zero`, `autTransport_sub`: the class map,
  the relative class and the transport are additive (restatements of `autClass_trans`, `relClass_symm`, `autTransport_trans`, `autTransport_refl` in
  the additive notation, for `simp` to push a transport through a sum before `abel` runs).

Convention: the ledger lemmas of the braiding-unit modules are stated with `≪≫` and `.symm`, as the rest of the library; this module is the bridge to
`abel`, used inside proofs only (`simp only [trans_eq_add, symm_eq_neg, refl_eq_zero] at *; abel`).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.Bicategory

variable {C : Type u} [CategoryTheory.Bicategory.{w, v} C]

namespace AutId

/-- `Aut(𝟙 X)` as an additive abelian group: `a + b := a ≪≫ b`, `0 := Iso.refl`, `-a := a.symm`; commutative by Eckmann–Hilton. Scoped: it is a
structure on an `Iso` type, used only where the ledgers are summed. -/
scoped instance instAddCommGroup (X : C) : AddCommGroup (𝟙 X ≅ 𝟙 X) where
  add a b := a ≪≫ b
  zero := Iso.refl (𝟙 X)
  neg a := a.symm
  add_assoc a b c := Iso.trans_assoc a b c
  zero_add a := Iso.refl_trans a
  add_zero a := Iso.trans_refl a
  neg_add_cancel a := Iso.symm_self_id a
  add_comm a b := Iso.ext (endo_id_comm a.hom b.hom)
  nsmul := @nsmulRec _ ⟨Iso.refl (𝟙 X)⟩ ⟨fun a b => a ≪≫ b⟩
  zsmul := @zsmulRec _ ⟨Iso.refl (𝟙 X)⟩ ⟨fun a b => a ≪≫ b⟩ ⟨Iso.symm⟩ (@nsmulRec _ ⟨Iso.refl (𝟙 X)⟩ ⟨fun a b => a ≪≫ b⟩)
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

variable {X : C}

theorem trans_eq_add (a b : 𝟙 X ≅ 𝟙 X) : a ≪≫ b = a + b := rfl
theorem symm_eq_neg (a : 𝟙 X ≅ 𝟙 X) : a.symm = -a := rfl
theorem refl_eq_zero : Iso.refl (𝟙 X) = (0 : 𝟙 X ≅ 𝟙 X) := rfl

@[simp] theorem hom_add (a b : 𝟙 X ≅ 𝟙 X) : (a + b).hom = a.hom ≫ b.hom := rfl
@[simp] theorem hom_neg (a : 𝟙 X ≅ 𝟙 X) : (-a).hom = a.inv := rfl
@[simp] theorem hom_zero : (0 : 𝟙 X ≅ 𝟙 X).hom = 𝟙 (𝟙 X) := rfl

/-- An equation `a = Iso.refl _` in `Aut(𝟙 X)` is `a = 0`. -/
theorem eq_refl_iff_eq_zero (a : 𝟙 X ≅ 𝟙 X) : a = Iso.refl (𝟙 X) ↔ a = 0 := Iff.rfl

end AutId

open scoped AutId

variable {X Y : C}

theorem autClass_add {W : X ⟶ Y} {W' : Y ⟶ X} (ε : W ≫ W' ≅ 𝟙 X) (φ φ' : W ≅ W) :
    autClass ε (φ ≪≫ φ') = autClass ε φ + autClass ε φ' := by
  rw [← AutId.trans_eq_add]; exact autClass_trans ε φ φ'

theorem autClass_zero {W : X ⟶ Y} {W' : Y ⟶ X} (ε : W ≫ W' ≅ 𝟙 X) : autClass ε (Iso.refl W) = 0 := by
  rw [← AutId.refl_eq_zero]; exact autClass_refl ε

theorem autClass_neg {W : X ⟶ Y} {W' : Y ⟶ X} (ε : W ≫ W' ≅ 𝟙 X) (φ : W ≅ W) :
    autClass ε φ.symm = -autClass ε φ := by
  rw [eq_neg_iff_add_eq_zero, ← autClass_add, Iso.symm_self_id, autClass_zero]

theorem relClass_neg {V : X ⟶ Y} {V' : Y ⟶ X} (ε : V ≫ V' ≅ 𝟙 X) {w₁ w₂ : X ⟶ Y} (ρ₁ : w₁ ≅ V) (ρ₂ : w₂ ≅ V) (θ : w₁ ≅ w₂) :
    relClass ε ρ₂ ρ₁ θ.symm = -relClass ε ρ₁ ρ₂ θ := by
  unfold relClass
  rw [← autClass_neg]
  congr 1
  ext
  simp

theorem autTransport_add {T : X ⟶ Y} {T' : Y ⟶ X} (ε : T ≫ T' ≅ 𝟙 X) (u v : 𝟙 Y ≅ 𝟙 Y) :
    autTransport ε (u + v) = autTransport ε u + autTransport ε v := by
  rw [← AutId.trans_eq_add, ← AutId.trans_eq_add]; exact autTransport_trans ε u v

theorem autTransport_zero {T : X ⟶ Y} {T' : Y ⟶ X} (ε : T ≫ T' ≅ 𝟙 X) : autTransport ε (0 : 𝟙 Y ≅ 𝟙 Y) = 0 := by
  rw [← AutId.refl_eq_zero, ← AutId.refl_eq_zero]; exact autTransport_refl ε

theorem autTransport_neg {T : X ⟶ Y} {T' : Y ⟶ X} (ε : T ≫ T' ≅ 𝟙 X) (u : 𝟙 Y ≅ 𝟙 Y) :
    autTransport ε (-u) = -autTransport ε u := by
  rw [eq_neg_iff_add_eq_zero, ← autTransport_add, neg_add_cancel, autTransport_zero]

theorem autTransport_sub {T : X ⟶ Y} {T' : Y ⟶ X} (ε : T ≫ T' ≅ 𝟙 X) (u v : 𝟙 Y ≅ 𝟙 Y) :
    autTransport ε (u - v) = autTransport ε u - autTransport ε v := by
  rw [sub_eq_add_neg, autTransport_add, autTransport_neg, sub_eq_add_neg]

/-- The transport as an additive homomorphism `Aut(𝟙 Y) →+ Aut(𝟙 X)`. -/
def autTransportHom {T : X ⟶ Y} {T' : Y ⟶ X} (ε : T ≫ T' ≅ 𝟙 X) : (𝟙 Y ≅ 𝟙 Y) →+ (𝟙 X ≅ 𝟙 X) where
  toFun := autTransport ε
  map_zero' := autTransport_zero ε
  map_add' := autTransport_add ε

@[simp] theorem autTransportHom_apply {T : X ⟶ Y} {T' : Y ⟶ X} (ε : T ≫ T' ≅ 𝟙 X) (u : 𝟙 Y ≅ 𝟙 Y) :
    autTransportHom ε u = autTransport ε u := rfl

end Cattrace.Bicategory
