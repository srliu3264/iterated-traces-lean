import Cattrace.Bicategory.Monoidal.NecklaceCasts.Core2
import Cattrace.Bicategory.Monoidal.Quasistrict

/-!
# Slot letters as flat equations (hand CL for the rcL_sideB leaf's slot steps, 2026-10-31)

The κ-words of the unit-slot steps spell the slot `Z = F ≫ S` (a sink then a source on a pair) with its neighbouring crossings either
absorbed (`b ≫ Z ≫ b'` in one letter, `slotConj`) or as separate letters. Their end words and the κ-cells' prefixes differ by three
1-cell equations: a box on one strand of the pair passing a crossing letter (`crossLetter_box_snd`/`_fst`, the braid's naturality
`braid_natural_id_fst`/`_snd` with the associators), the three letters `b ≫ (Z-letter) ≫ b'` being the one letter of the conjugated slot
(the landed `slotConj_src_eq_tgt`), and the conjugated slot followed by its crossing being the crossing followed by the bare slot (the landed
`slotConjCancel_src_eq_tgt`). The latter two are re-stated FLAT (right-nested, the slot's factors explicit) so that `rw` matches a word
normalised by `Category.assoc`; `wl_swap`/`wl_fuse3` lift a two-letter swap or a three-into-one fusion under one `𝟙 x ⊗ₘ −` layer.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.CastConj Cattrace.BraidedMonoidalBicategory Cattrace.SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- A two-letter swap lifted under one whisker `𝟙 x ⊗ₘ −`. -/
theorem wl_swap (x : B) {X Y Z W : B} {f : X ⟶ Y} {g : Y ⟶ W} {g' : X ⟶ Z} {f' : Z ⟶ W} (h : f ≫ g = g' ≫ f') :
    (𝟙 x ⊗ₘ f) ≫ (𝟙 x ⊗ₘ g) = (𝟙 x ⊗ₘ g') ≫ (𝟙 x ⊗ₘ f') := by
  rw [← id_tensorHom_comp, ← id_tensorHom_comp, h]

/-- A three-letters-into-one fusion lifted under one whisker `𝟙 x ⊗ₘ −`. -/
theorem wl_fuse3 (x : B) {X Y Z W : B} {f : X ⟶ Y} {g : Y ⟶ Z} {k : Z ⟶ W} {m : X ⟶ W} (h : f ≫ g ≫ k = m) :
    (𝟙 x ⊗ₘ f) ≫ (𝟙 x ⊗ₘ g) ≫ (𝟙 x ⊗ₘ k) = 𝟙 x ⊗ₘ m := by
  rw [← id_tensorHom_comp, ← id_tensorHom_comp, h]

/-- **A box on the second strand of a pair passes the crossing letter**: `P` on `a`, the pair `(y, a)` crossed by `braid y a` with the
rest `R` below; afterwards `P` sits on the first strand (`braid_natural_id_fst` with the associators). -/
@[reassoc]
theorem crossLetter_box_snd (y a R : B) (P : a ⟶ a) :
    (𝟙 y ⊗ₘ (P ⊗ₘ 𝟙 R)) ≫ (assocInv y a R ≫ (braid y a ⊗ₘ 𝟙 R) ≫ assoc a y R) =
      (assocInv y a R ≫ (braid y a ⊗ₘ 𝟙 R) ≫ assoc a y R) ≫ (P ⊗ₘ 𝟙 (y ⊗ R)) := by
  have hnat := congrArg (fun f => f ⊗ₘ 𝟙 R) (braid_natural_id_fst (X := y) P)
  simp only [comp_tensorHom_id] at hnat
  simp only [tensorHom_assoc, assoc_eqToHom, assocInv_eqToHom, id_tensorHom_id, Category.assoc] at hnat ⊢
  rw [eqToHom_comp_iff] at hnat
  rw [reassoc_of% hnat]
  simp only [eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- **A box on the first strand of a pair passes the crossing letter**: `P` on `a`, the pair `(a, y)` crossed by `braid a y` with the
rest `R` below; afterwards `P` sits on the second strand (`braid_natural_id_snd` with the associators). -/
@[reassoc]
theorem crossLetter_box_fst (y a R : B) (P : a ⟶ a) :
    (P ⊗ₘ 𝟙 (y ⊗ R)) ≫ (assocInv a y R ≫ (braid a y ⊗ₘ 𝟙 R) ≫ assoc y a R) =
      (assocInv a y R ≫ (braid a y ⊗ₘ 𝟙 R) ≫ assoc y a R) ≫ (𝟙 y ⊗ₘ (P ⊗ₘ 𝟙 R)) := by
  have hnat := congrArg (fun f => f ⊗ₘ 𝟙 R) (braid_natural_id_snd (Y := y) P)
  simp only [comp_tensorHom_id] at hnat
  simp only [tensorHom_assoc, assoc_eqToHom, assocInv_eqToHom, id_tensorHom_id, Category.assoc] at hnat ⊢
  rw [eqToHom_comp_iff] at hnat
  rw [reassoc_of% hnat]
  simp only [eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- **The conjugated slot, flat**: the crossing `braid y₁ y₂`, the slot `F ≫ S` on `(y₂, y₁)` and the crossing back, each with the rest
`T`, are the one slot letter of `braid y₁ y₂ ≫ F ≫ S ≫ braid y₂ y₁` on `(y₁, y₂)` (`slotConj_src_eq_tgt`, right-nested). -/
@[reassoc]
theorem slotConj_flat_FS (y₁ y₂ T : B) {U : B} (F : y₂ ⊗ y₁ ⟶ U) (S : U ⟶ y₂ ⊗ y₁) :
    (assocInv y₁ y₂ T ≫ (braid y₁ y₂ ⊗ₘ 𝟙 T) ≫ assoc y₂ y₁ T) ≫ (assocInv y₂ y₁ T ≫ ((F ≫ S) ⊗ₘ 𝟙 T) ≫ assoc y₂ y₁ T) ≫
        (assocInv y₂ y₁ T ≫ (braid y₂ y₁ ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) =
      assocInv y₁ y₂ T ≫ ((braid y₁ y₂ ≫ F ≫ S ≫ braid y₂ y₁) ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T := by
  have h := slotConj_src_eq_tgt (F ≫ S) T
  simp only [Category.assoc] at h ⊢
  exact h

/-- **The doubly conjugated slot, flat**: the inner slot is itself a conjugated slot `braid y₂ y₁ ≫ F ≫ S ≫ braid y₁ y₂` on `(y₂, y₁)`. -/
@[reassoc]
theorem slotConj_flat_bFSb (y₁ y₂ T : B) {U : B} (F : y₁ ⊗ y₂ ⟶ U) (S : U ⟶ y₁ ⊗ y₂) :
    (assocInv y₁ y₂ T ≫ (braid y₁ y₂ ⊗ₘ 𝟙 T) ≫ assoc y₂ y₁ T) ≫
        (assocInv y₂ y₁ T ≫ ((braid y₂ y₁ ≫ F ≫ S ≫ braid y₁ y₂) ⊗ₘ 𝟙 T) ≫ assoc y₂ y₁ T) ≫
        (assocInv y₂ y₁ T ≫ (braid y₂ y₁ ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) =
      assocInv y₁ y₂ T ≫ ((braid y₁ y₂ ≫ braid y₂ y₁ ≫ F ≫ S ≫ braid y₁ y₂ ≫ braid y₂ y₁) ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T := by
  have h := slotConj_src_eq_tgt (braid y₂ y₁ ≫ F ≫ S ≫ braid y₁ y₂) T
  simp only [Category.assoc] at h ⊢
  exact h

/-- **The conjugated slot cancels its crossing, flat**: the slot letter of `braid y₁ y₂ ≫ Z ≫ braid y₂ y₁` on `(y₁, y₂)` (`Z` itself the
conjugated slot `braid y₂ y₁ ≫ F ≫ S ≫ braid y₁ y₂`) followed by the crossing `braid y₁ y₂` is the crossing followed by the slot `Z` on
`(y₂, y₁)` (`slotConjCancel_src_eq_tgt`, right-nested). -/
@[reassoc]
theorem slotConjCancel_flat_bFSb (y₁ y₂ T : B) {U : B} (F : y₁ ⊗ y₂ ⟶ U) (S : U ⟶ y₁ ⊗ y₂) :
    (assocInv y₁ y₂ T ≫ ((braid y₁ y₂ ≫ braid y₂ y₁ ≫ F ≫ S ≫ braid y₁ y₂ ≫ braid y₂ y₁) ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ≫
        (assocInv y₁ y₂ T ≫ (braid y₁ y₂ ⊗ₘ 𝟙 T) ≫ assoc y₂ y₁ T) =
      (assocInv y₁ y₂ T ≫ (braid y₁ y₂ ⊗ₘ 𝟙 T) ≫ assoc y₂ y₁ T) ≫
        (assocInv y₂ y₁ T ≫ ((braid y₂ y₁ ≫ F ≫ S ≫ braid y₁ y₂) ⊗ₘ 𝟙 T) ≫ assoc y₂ y₁ T) := by
  have h := slotConjCancel_src_eq_tgt (braid y₂ y₁ ≫ F ≫ S ≫ braid y₁ y₂) T
  simp only [Category.assoc] at h ⊢
  exact h

end Cattrace.MonoidalBicategory
