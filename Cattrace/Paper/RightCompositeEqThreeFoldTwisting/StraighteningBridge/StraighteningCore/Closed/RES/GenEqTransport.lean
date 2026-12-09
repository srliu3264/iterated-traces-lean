import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.WholeCells
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.Gen
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.GenLanded

/-!
# (GEN_eq), step (C) as transport bookkeeping: the generic lemmas

Node `lem_rcg_gen_eq_landed`, step (C), maintainer's ruling of 2026-11-17 21:2xZ (direction 3, four conditions). GEN's 64 head steps are the
landed prefix's 64 non-slot cells (data/c_head.json): the SAME kit constructor, with the unit slot `s = 𝟙 X` (`X = A ⊗ d.dual`; bare, or
`assocInv A d.dual R ≫ (𝟙 X ⊗ₘ 𝟙 R) ≫ assoc A d.dual R`) sitting in the landed cell's whisker context and absent from GEN's. The transport
square `(landed cell).hom = eqToHom (erase_src) ≫ (rcgStep).hom ≫ eqToHom (erase_tgt).symm` (`erase_*` the slot erasures of `GenEqErase.lean`)
is an instance of ONE principle — whiskering by equal 1-cells is `eqToHom`-conjugation — in exactly TWO shapes:

* **BELOW** (48 squares): the slot is a `whiskerLeftIso s` layer below the window; `transport_square_below`: `(whiskerLeftIso s η).hom =
  eqToHom _ ≫ η.hom ≫ eqToHom _` for `s = 𝟙 _` (`whiskerLeft_of_eq_id`; the two slot shapes `slot_whiskerLeft_eqToHom`, `id_whiskerLeft_eqToHom`).
* **ABOVE** (15 squares): the slot is a factor of the right whisker `rest` of the window; `transport_square_above`: `(whiskerRightIso θ r).hom =
  eqToHom _ ≫ (whiskerRightIso θ r').hom ≫ eqToHom _` for `r = r'` (`whiskerRight_of_eq`; `r = r'` is the slot erasure of `rest`).

The 65th pair, `pentRNA_eq_NB (𝟙 X)` against `rcgStep51 = rcgBetaA`, is the transport BY DEFINITION (`WholeCells.lean`). The 12 bookkeeping
cells `pentRnAAux1–8 (𝟙 X)`, `pentRnBAux1–4 (𝟙 X)` are GEN's `esRAux4–11`, `rcgNBAux3–6` verbatim (`rfl`). Everything else in an instance is
Mathlib's: `whiskerLeftIso_hom/_inv`, `whiskerRightIso_hom`, `Iso.trans_hom`, `Iso.symm_hom`, `whiskerLeft_comp`,
`Bicategory.whiskerLeft_eqToHom`, `Bicategory.Strict.associator_eqToIso`, `eqToHom_trans`, `Category.assoc`. The generic lemmas are
stated for a strict bicategory (`MonoidalBicategory.strict`), by `subst`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory RcrRES

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ## The principle: whiskering by equal 1-cells is `eqToHom`-conjugation -/

/-- Whiskering on the left by a 1-cell equal to the identity is conjugation by the two casts. -/
theorem whiskerLeft_of_eq_id {a b : B} {s : a ⟶ a} (hs : s = 𝟙 a) {g h : a ⟶ b} (η : g ⟶ h) :
    s ◁ η = eqToHom (by rw [hs, Category.id_comp]) ≫ η ≫ eqToHom (by rw [hs, Category.id_comp]) := by
  subst hs; simp only [Bicategory.id_whiskerLeft, Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv]

/-- Whiskering on the right by equal 1-cells differs by the two casts. -/
theorem whiskerRight_of_eq {a b c : B} {f g : a ⟶ b} (θ : f ⟶ g) {r r' : b ⟶ c} (hr : r = r') :
    θ ▷ r = eqToHom (congrArg (f ≫ ·) hr) ≫ θ ▷ r' ≫ eqToHom (congrArg (g ≫ ·) hr.symm) := by
  subst hr; simp

/-! ## The two slot shapes -/

/-- The conjugated unit slot `assocInv ≫ (𝟙 (y₁ ⊗ y₂) ⊗ₘ 𝟙 R) ≫ assoc` as a left whisker: conjugation by the casts of `unitSlotId_src_eq_tgt`. -/
theorem slot_whiskerLeft_eqToHom (y₁ y₂ R : B) {b : B} {g h : y₁ ⊗ (y₂ ⊗ R) ⟶ b} (η : g ⟶ h) :
    (assocInv y₁ y₂ R ≫ (𝟙 (y₁ ⊗ y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) ◁ η =
      eqToHom (by rw [unitSlotId_src_eq_tgt, Category.id_comp]) ≫ η ≫ eqToHom (by rw [unitSlotId_src_eq_tgt, Category.id_comp]) :=
  whiskerLeft_of_eq_id (unitSlotId_src_eq_tgt y₁ y₂ R) η

/-- The bare unit slot `𝟙 a` as a left whisker (strict: the unitors are casts). -/
theorem id_whiskerLeft_eqToHom {a b : B} {g h : a ⟶ b} (η : g ⟶ h) :
    𝟙 a ◁ η = eqToHom (Category.id_comp g) ≫ η ≫ eqToHom (Category.id_comp h).symm :=
  whiskerLeft_of_eq_id rfl η

/-! ## The two transport squares (the generic lemma in its two shapes, on isos) -/

/-- **BELOW**: a `whiskerLeftIso` layer by the unit slot is the inner cell up to the casts. -/
theorem transport_square_below {a b : B} {s : a ⟶ a} (hs : s = 𝟙 a) {g h : a ⟶ b} (η : g ≅ h) :
    (whiskerLeftIso s η).hom = eqToHom (by rw [hs, Category.id_comp]) ≫ η.hom ≫ eqToHom (by rw [hs, Category.id_comp]) :=
  whiskerLeft_of_eq_id hs η.hom

/-- **ABOVE**: `whiskerRightIso` by the slotted `rest` is `whiskerRightIso` by the erased `rest` up to the casts. -/
theorem transport_square_above {a b c : B} {f g : a ⟶ b} (θ : f ≅ g) {r r' : b ⟶ c} (hr : r = r') :
    (whiskerRightIso θ r).hom = eqToHom (congrArg (f ≫ ·) hr) ≫ (whiskerRightIso θ r').hom ≫ eqToHom (congrArg (g ≫ ·) hr.symm) :=
  whiskerRight_of_eq θ.hom hr

end TwoDualizableData

end Cattrace
