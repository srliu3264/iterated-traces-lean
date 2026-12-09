import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20g
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickFrameZigzagWindows
import Cattrace.Bicategory.VerticalMate

/-!
# SL-mid in its `a•` form: the mixed whiskered counit through `a•`

Generic kit lemma of the frame junction JT-1 of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand LA2, 2026-12-02; CS2's
`BRIEF_JT_20261202.md`: "the kill changes slot (SL-mid, `whiskerEquivCounit_mid_eq`, Region6fT20g)"). For an equivalence counit
`ε : s' ≫ s ≅ 𝟙 Z` the landed SL-mid compares the mixed counit `(U_X ⊗ ε) ⊗ U_Y` with `U_X ⊗ (ε ⊗ U_Y)` across the letter `a_{X,Z,Y}`, the two
letters carried by `a`'s naturality squares. On a path the two letters of the pair stand on the two sides of an `a•`: the word is
`(X ⊗ (s' ⊗ Y)) ⊙ a•_{X,Y₀,Y} ⊙ ((X ⊗ s) ⊗ Y)`, and the pair is brought together either behind `a•` (the first letter crosses by `a•`'s
square, then the kill in the slot `(X ⊗ −) ⊗ Y`) or in front of it (the second letter crosses back, then the kill in the slot `X ⊗ (− ⊗ Y)`).
`whiskerEquivCounit_mid_assocInv_eq X ε Y` says the two agree.

Proof in words. Whiskering by the equivalence `a_{X,Z,Y}` is injective on 2-cells (`whiskerLeft_injective_of_counit`, VerticalMate), so it
suffices to compare `a ◁ −` of the two sides. Under a leading `a`, `a•`'s square at `s'` is `a`'s square inverted between two units (M1′,
`assocNat_inv_unitInv_eq_assocInvNat`), and the inverse of `a•`'s square at `s` under a leading `a_{X,Y₀,Y}` is `a`'s square between two
units (`unit_assocNat_eq_unit_assocInvNat_inv`); `a_{X,Z,Y} ⊙ (X ⊗ (s' ⊗ Y))` is turned into `((X ⊗ s') ⊗ Y) ⊙ a_{X,Y₀,Y}` by `a`'s square at
`s'` and back. Both sides become: `a`'s square at `s'` inverted, the unit of `a_{X,Y₀,Y}` removed, the kill `(U_X ⊗ ε) ⊗ U_Y`, the unit of
`a_{X,Z,Y}` — on the second side through SL-mid itself (`whiskerEquivCounit_mid_eq`), and one interchange of the kill with a unit on each
side. No coherence theorem; binder `[MonoidalBicategoryWeak B]`. Mirror (BB): the same lemma (it is symmetric in the two outer slots).
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory
namespace Cattrace.MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **SL-mid, `a•` form.** On `(X ⊗ (s' ⊗ Y)) ⊙ a•_{X,Y₀,Y} ⊙ ((X ⊗ s) ⊗ Y)`: the second letter carried back across `a•` and the kill
`U_X ⊗ (ε ⊗ U_Y)` in front of `a•_{X,Z,Y}` equal the first letter carried across `a•` and the kill `(U_X ⊗ ε) ⊗ U_Y` behind it. -/
theorem whiskerEquivCounit_mid_assocInv_eq (X : B) {Z Y₀ : B} {s : Y₀ ⟶ Z} {s' : Z ⟶ Y₀} (ε : s' ≫ s ≅ 𝟙 Z) (Y : B) :
    𝟙 ((𝟙 X ⊗ₘ (s' ⊗ₘ 𝟙 Y)) ≫ assocInv X Y₀ Y ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
        (𝟙 X ⊗ₘ (s' ⊗ₘ 𝟙 Y)) ◁ (assocInvNat (𝟙 X) s (𝟙 Y)).inv ⊗≫
        (whiskerLeftEquivCounit X (whiskerRightEquivCounit ε Y)).hom ▷ assocInv X Z Y ⊗≫
        𝟙 (assocInv X Z Y) =
      𝟙 ((𝟙 X ⊗ₘ (s' ⊗ₘ 𝟙 Y)) ≫ assocInv X Y₀ Y ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
        (assocInvNat (𝟙 X) s' (𝟙 Y)).hom ▷ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y) ⊗≫
        assocInv X Z Y ◁ (whiskerRightEquivCounit (whiskerLeftEquivCounit X ε) Y).hom ⊗≫
        𝟙 (assocInv X Z Y) := by
  -- M1′ at `s'`, the inverse form of M1′ at `s`, SL-mid as 2-cells
  have h1 : 𝟙 (assoc X Z Y ≫ (𝟙 X ⊗ₘ (s' ⊗ₘ 𝟙 Y)) ≫ assocInv X Y₀ Y) ⊗≫ (assocNat (𝟙 X) s' (𝟙 Y)).inv ▷ assocInv X Y₀ Y ⊗≫ ((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ◁ (assocUnit X Y₀ Y).inv ⊗≫ 𝟙 ((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) =
      𝟙 (assoc X Z Y ≫ (𝟙 X ⊗ₘ (s' ⊗ₘ 𝟙 Y)) ≫ assocInv X Y₀ Y) ⊗≫ assoc X Z Y ◁ (assocInvNat (𝟙 X) s' (𝟙 Y)).hom ⊗≫ (assocUnit X Z Y).inv ▷ ((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ⊗≫ 𝟙 ((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) :=
    assocNat_inv_unitInv_eq_assocInvNat (𝟙 X) s' (𝟙 Y)
  have h2 : 𝟙 ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y) ⊗≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y) ◁ (assocUnit X Z Y).hom ⊗≫ (assocNat (𝟙 X) s (𝟙 Y)).hom ▷ assocInv X Z Y ⊗≫ 𝟙 (assoc X Y₀ Y ≫ (𝟙 X ⊗ₘ (s ⊗ₘ 𝟙 Y)) ≫ assocInv X Z Y) =
      𝟙 ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y) ⊗≫ (assocUnit X Y₀ Y).hom ▷ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y) ⊗≫ assoc X Y₀ Y ◁ (assocInvNat (𝟙 X) s (𝟙 Y)).inv ⊗≫ 𝟙 (assoc X Y₀ Y ≫ (𝟙 X ⊗ₘ (s ⊗ₘ 𝟙 Y)) ≫ assocInv X Z Y) :=
    unit_assocNat_eq_unit_assocInvNat_inv (𝟙 X) s (𝟙 Y)
  have hM := congrArg Iso.hom (whiskerEquivCounit_mid_eq X ε Y)
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at hM
  have hS : (whiskerRightEquivCounit (whiskerLeftEquivCounit X ε) Y).hom ▷ assoc X Z Y ≫ (λ_ (assoc X Z Y)).hom =
      𝟙 ((((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ≫ assoc X Z Y) ⊗≫ ((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ◁ (assocNat (𝟙 X) s (𝟙 Y)).hom ⊗≫ (assocNat (𝟙 X) s' (𝟙 Y)).hom ▷ (𝟙 X ⊗ₘ (s ⊗ₘ 𝟙 Y)) ⊗≫ assoc X Z Y ◁ (whiskerLeftEquivCounit X (whiskerRightEquivCounit ε Y)).hom ⊗≫ 𝟙 (assoc X Z Y) := hM
  apply whiskerLeft_injective_of_counit (assocCounit X Z Y)
  -- the side with the kill behind `a•`
  have s1 : assoc X Z Y ◁ (𝟙 ((𝟙 X ⊗ₘ (s' ⊗ₘ 𝟙 Y)) ≫ assocInv X Y₀ Y ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
        (assocInvNat (𝟙 X) s' (𝟙 Y)).hom ▷ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y) ⊗≫
        assocInv X Z Y ◁ (whiskerRightEquivCounit (whiskerLeftEquivCounit X ε) Y).hom ⊗≫
        𝟙 (assocInv X Z Y)) =
        𝟙 (assoc X Z Y ≫ (𝟙 X ⊗ₘ (s' ⊗ₘ 𝟙 Y)) ≫ assocInv X Y₀ Y ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
          (assocNat (𝟙 X) s' (𝟙 Y)).inv ▷ (assocInv X Y₀ Y ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
          ((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ◁ ((assocUnit X Y₀ Y).inv ▷ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
          (whiskerRightEquivCounit (whiskerLeftEquivCounit X ε) Y).hom ⊗≫
          (assocUnit X Z Y).hom ⊗≫
          𝟙 (assoc X Z Y ≫ assocInv X Z Y) := by
    calc _ = 𝟙 (assoc X Z Y ≫ (𝟙 X ⊗ₘ (s' ⊗ₘ 𝟙 Y)) ≫ assocInv X Y₀ Y ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
          (assoc X Z Y ◁ (assocInvNat (𝟙 X) s' (𝟙 Y)).hom) ▷ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y) ⊗≫
          ((assocUnit X Z Y).inv ≫ (assocUnit X Z Y).hom) ▷ (((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
          (assoc X Z Y ≫ assocInv X Z Y) ◁ (whiskerRightEquivCounit (whiskerLeftEquivCounit X ε) Y).hom ⊗≫
          𝟙 (assoc X Z Y ≫ assocInv X Z Y) := by
            conv_rhs => rw [Iso.inv_hom_id]
            bicategory
      _ = 𝟙 (assoc X Z Y ≫ (𝟙 X ⊗ₘ (s' ⊗ₘ 𝟙 Y)) ≫ assocInv X Y₀ Y ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
          (𝟙 (assoc X Z Y ≫ (𝟙 X ⊗ₘ (s' ⊗ₘ 𝟙 Y)) ≫ assocInv X Y₀ Y) ⊗≫ assoc X Z Y ◁ (assocInvNat (𝟙 X) s' (𝟙 Y)).hom ⊗≫ (assocUnit X Z Y).inv ▷ ((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ⊗≫ 𝟙 ((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y)) ▷ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y) ⊗≫
          ((assocUnit X Z Y).hom ▷ (((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ≫ (assoc X Z Y ≫ assocInv X Z Y) ◁ (whiskerRightEquivCounit (whiskerLeftEquivCounit X ε) Y).hom) ⊗≫
          𝟙 (assoc X Z Y ≫ assocInv X Z Y) := by
            bicategory
      _ = 𝟙 (assoc X Z Y ≫ (𝟙 X ⊗ₘ (s' ⊗ₘ 𝟙 Y)) ≫ assocInv X Y₀ Y ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
          (𝟙 (assoc X Z Y ≫ (𝟙 X ⊗ₘ (s' ⊗ₘ 𝟙 Y)) ≫ assocInv X Y₀ Y) ⊗≫ (assocNat (𝟙 X) s' (𝟙 Y)).inv ▷ assocInv X Y₀ Y ⊗≫ ((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ◁ (assocUnit X Y₀ Y).inv ⊗≫ 𝟙 ((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y)) ▷ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y) ⊗≫
          ((assocUnit X Z Y).hom ▷ (((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ≫ (assoc X Z Y ≫ assocInv X Z Y) ◁ (whiskerRightEquivCounit (whiskerLeftEquivCounit X ε) Y).hom) ⊗≫
          𝟙 (assoc X Z Y ≫ assocInv X Z Y) := by
            rw [← h1]
      _ = 𝟙 (assoc X Z Y ≫ (𝟙 X ⊗ₘ (s' ⊗ₘ 𝟙 Y)) ≫ assocInv X Y₀ Y ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
          (𝟙 (assoc X Z Y ≫ (𝟙 X ⊗ₘ (s' ⊗ₘ 𝟙 Y)) ≫ assocInv X Y₀ Y) ⊗≫ (assocNat (𝟙 X) s' (𝟙 Y)).inv ▷ assocInv X Y₀ Y ⊗≫ ((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ◁ (assocUnit X Y₀ Y).inv ⊗≫ 𝟙 ((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y)) ▷ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y) ⊗≫
          (𝟙 ((X ⊗ Z) ⊗ Y) ◁ (whiskerRightEquivCounit (whiskerLeftEquivCounit X ε) Y).hom ≫ (assocUnit X Z Y).hom ▷ 𝟙 ((X ⊗ Z) ⊗ Y)) ⊗≫
          𝟙 (assoc X Z Y ≫ assocInv X Z Y) := by
            rw [← whisker_exchange]
      _ = _ := by
            bicategory
  -- the side with the kill in front of `a•`
  have s2 : assoc X Z Y ◁ (𝟙 ((𝟙 X ⊗ₘ (s' ⊗ₘ 𝟙 Y)) ≫ assocInv X Y₀ Y ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
        (𝟙 X ⊗ₘ (s' ⊗ₘ 𝟙 Y)) ◁ (assocInvNat (𝟙 X) s (𝟙 Y)).inv ⊗≫
        (whiskerLeftEquivCounit X (whiskerRightEquivCounit ε Y)).hom ▷ assocInv X Z Y ⊗≫
        𝟙 (assocInv X Z Y)) =
        𝟙 (assoc X Z Y ≫ (𝟙 X ⊗ₘ (s' ⊗ₘ 𝟙 Y)) ≫ assocInv X Y₀ Y ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
          (assocNat (𝟙 X) s' (𝟙 Y)).inv ▷ (assocInv X Y₀ Y ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
          ((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ◁ ((assocUnit X Y₀ Y).inv ▷ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
          (whiskerRightEquivCounit (whiskerLeftEquivCounit X ε) Y).hom ⊗≫
          (assocUnit X Z Y).hom ⊗≫
          𝟙 (assoc X Z Y ≫ assocInv X Z Y) := by
    calc _ = 𝟙 (assoc X Z Y ≫ (𝟙 X ⊗ₘ (s' ⊗ₘ 𝟙 Y)) ≫ assocInv X Y₀ Y ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
          ((assocNat (𝟙 X) s' (𝟙 Y)).inv ≫ (assocNat (𝟙 X) s' (𝟙 Y)).hom) ▷ (assocInv X Y₀ Y ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
          (assoc X Z Y ≫ (𝟙 X ⊗ₘ (s' ⊗ₘ 𝟙 Y))) ◁ (assocInvNat (𝟙 X) s (𝟙 Y)).inv ⊗≫
          assoc X Z Y ◁ ((whiskerLeftEquivCounit X (whiskerRightEquivCounit ε Y)).hom ▷ assocInv X Z Y) ⊗≫
          𝟙 (assoc X Z Y ≫ assocInv X Z Y) := by
            conv_rhs => rw [Iso.inv_hom_id]
            bicategory
      _ = 𝟙 (assoc X Z Y ≫ (𝟙 X ⊗ₘ (s' ⊗ₘ 𝟙 Y)) ≫ assocInv X Y₀ Y ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
          (assocNat (𝟙 X) s' (𝟙 Y)).inv ▷ (assocInv X Y₀ Y ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
          ((assocNat (𝟙 X) s' (𝟙 Y)).hom ▷ (assocInv X Y₀ Y ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ≫ (assoc X Z Y ≫ (𝟙 X ⊗ₘ (s' ⊗ₘ 𝟙 Y))) ◁ (assocInvNat (𝟙 X) s (𝟙 Y)).inv) ⊗≫
          assoc X Z Y ◁ ((whiskerLeftEquivCounit X (whiskerRightEquivCounit ε Y)).hom ▷ assocInv X Z Y) ⊗≫
          𝟙 (assoc X Z Y ≫ assocInv X Z Y) := by
            bicategory
      _ = 𝟙 (assoc X Z Y ≫ (𝟙 X ⊗ₘ (s' ⊗ₘ 𝟙 Y)) ≫ assocInv X Y₀ Y ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
          (assocNat (𝟙 X) s' (𝟙 Y)).inv ▷ (assocInv X Y₀ Y ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
          ((((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ≫ assoc X Y₀ Y) ◁ (assocInvNat (𝟙 X) s (𝟙 Y)).inv ≫ (assocNat (𝟙 X) s' (𝟙 Y)).hom ▷ ((𝟙 X ⊗ₘ (s ⊗ₘ 𝟙 Y)) ≫ assocInv X Z Y)) ⊗≫
          assoc X Z Y ◁ ((whiskerLeftEquivCounit X (whiskerRightEquivCounit ε Y)).hom ▷ assocInv X Z Y) ⊗≫
          𝟙 (assoc X Z Y ≫ assocInv X Z Y) := by
            rw [← whisker_exchange]
      _ = 𝟙 (assoc X Z Y ≫ (𝟙 X ⊗ₘ (s' ⊗ₘ 𝟙 Y)) ≫ assocInv X Y₀ Y ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
          (assocNat (𝟙 X) s' (𝟙 Y)).inv ▷ (assocInv X Y₀ Y ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
          ((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ◁ (((assocUnit X Y₀ Y).inv ≫ (assocUnit X Y₀ Y).hom) ▷ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
          (((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ≫ assoc X Y₀ Y) ◁ (assocInvNat (𝟙 X) s (𝟙 Y)).inv ⊗≫
          (assocNat (𝟙 X) s' (𝟙 Y)).hom ▷ ((𝟙 X ⊗ₘ (s ⊗ₘ 𝟙 Y)) ≫ assocInv X Z Y) ⊗≫
          assoc X Z Y ◁ ((whiskerLeftEquivCounit X (whiskerRightEquivCounit ε Y)).hom ▷ assocInv X Z Y) ⊗≫
          𝟙 (assoc X Z Y ≫ assocInv X Z Y) := by
            conv_rhs => rw [Iso.inv_hom_id]
            bicategory
      _ = 𝟙 (assoc X Z Y ≫ (𝟙 X ⊗ₘ (s' ⊗ₘ 𝟙 Y)) ≫ assocInv X Y₀ Y ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
          (assocNat (𝟙 X) s' (𝟙 Y)).inv ▷ (assocInv X Y₀ Y ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
          ((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ◁ ((assocUnit X Y₀ Y).inv ▷ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
          ((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ◁ (𝟙 ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y) ⊗≫ (assocUnit X Y₀ Y).hom ▷ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y) ⊗≫ assoc X Y₀ Y ◁ (assocInvNat (𝟙 X) s (𝟙 Y)).inv ⊗≫ 𝟙 (assoc X Y₀ Y ≫ (𝟙 X ⊗ₘ (s ⊗ₘ 𝟙 Y)) ≫ assocInv X Z Y)) ⊗≫
          (assocNat (𝟙 X) s' (𝟙 Y)).hom ▷ ((𝟙 X ⊗ₘ (s ⊗ₘ 𝟙 Y)) ≫ assocInv X Z Y) ⊗≫
          assoc X Z Y ◁ ((whiskerLeftEquivCounit X (whiskerRightEquivCounit ε Y)).hom ▷ assocInv X Z Y) ⊗≫
          𝟙 (assoc X Z Y ≫ assocInv X Z Y) := by
            bicategory
      _ = 𝟙 (assoc X Z Y ≫ (𝟙 X ⊗ₘ (s' ⊗ₘ 𝟙 Y)) ≫ assocInv X Y₀ Y ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
          (assocNat (𝟙 X) s' (𝟙 Y)).inv ▷ (assocInv X Y₀ Y ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
          ((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ◁ ((assocUnit X Y₀ Y).inv ▷ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
          ((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ◁ (𝟙 ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y) ⊗≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y) ◁ (assocUnit X Z Y).hom ⊗≫ (assocNat (𝟙 X) s (𝟙 Y)).hom ▷ assocInv X Z Y ⊗≫ 𝟙 (assoc X Y₀ Y ≫ (𝟙 X ⊗ₘ (s ⊗ₘ 𝟙 Y)) ≫ assocInv X Z Y)) ⊗≫
          (assocNat (𝟙 X) s' (𝟙 Y)).hom ▷ ((𝟙 X ⊗ₘ (s ⊗ₘ 𝟙 Y)) ≫ assocInv X Z Y) ⊗≫
          assoc X Z Y ◁ ((whiskerLeftEquivCounit X (whiskerRightEquivCounit ε Y)).hom ▷ assocInv X Z Y) ⊗≫
          𝟙 (assoc X Z Y ≫ assocInv X Z Y) := by
            rw [← h2]
      _ = 𝟙 (assoc X Z Y ≫ (𝟙 X ⊗ₘ (s' ⊗ₘ 𝟙 Y)) ≫ assocInv X Y₀ Y ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
          (assocNat (𝟙 X) s' (𝟙 Y)).inv ▷ (assocInv X Y₀ Y ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
          ((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ◁ ((assocUnit X Y₀ Y).inv ▷ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
          (((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ◁ (assocUnit X Z Y).hom ⊗≫
          (𝟙 ((((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ≫ assoc X Z Y) ⊗≫ ((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ◁ (assocNat (𝟙 X) s (𝟙 Y)).hom ⊗≫ (assocNat (𝟙 X) s' (𝟙 Y)).hom ▷ (𝟙 X ⊗ₘ (s ⊗ₘ 𝟙 Y)) ⊗≫ assoc X Z Y ◁ (whiskerLeftEquivCounit X (whiskerRightEquivCounit ε Y)).hom ⊗≫ 𝟙 (assoc X Z Y)) ▷ assocInv X Z Y ⊗≫
          𝟙 (assoc X Z Y ≫ assocInv X Z Y) := by
            bicategory
      _ = 𝟙 (assoc X Z Y ≫ (𝟙 X ⊗ₘ (s' ⊗ₘ 𝟙 Y)) ≫ assocInv X Y₀ Y ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
          (assocNat (𝟙 X) s' (𝟙 Y)).inv ▷ (assocInv X Y₀ Y ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
          ((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ◁ ((assocUnit X Y₀ Y).inv ▷ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
          (((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ◁ (assocUnit X Z Y).hom ⊗≫
          ((whiskerRightEquivCounit (whiskerLeftEquivCounit X ε) Y).hom ▷ assoc X Z Y ≫ (λ_ (assoc X Z Y)).hom) ▷ assocInv X Z Y ⊗≫
          𝟙 (assoc X Z Y ≫ assocInv X Z Y) := by
            rw [← hS]
      _ = 𝟙 (assoc X Z Y ≫ (𝟙 X ⊗ₘ (s' ⊗ₘ 𝟙 Y)) ≫ assocInv X Y₀ Y ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
          (assocNat (𝟙 X) s' (𝟙 Y)).inv ▷ (assocInv X Y₀ Y ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
          ((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ◁ ((assocUnit X Y₀ Y).inv ▷ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
          ((((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ◁ (assocUnit X Z Y).hom ≫ (whiskerRightEquivCounit (whiskerLeftEquivCounit X ε) Y).hom ▷ (assoc X Z Y ≫ assocInv X Z Y)) ⊗≫
          𝟙 (assoc X Z Y ≫ assocInv X Z Y) := by
            bicategory
      _ = 𝟙 (assoc X Z Y ≫ (𝟙 X ⊗ₘ (s' ⊗ₘ 𝟙 Y)) ≫ assocInv X Y₀ Y ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
          (assocNat (𝟙 X) s' (𝟙 Y)).inv ▷ (assocInv X Y₀ Y ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
          ((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ◁ ((assocUnit X Y₀ Y).inv ▷ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫
          ((whiskerRightEquivCounit (whiskerLeftEquivCounit X ε) Y).hom ▷ 𝟙 ((X ⊗ Z) ⊗ Y) ≫ 𝟙 ((X ⊗ Z) ⊗ Y) ◁ (assocUnit X Z Y).hom) ⊗≫
          𝟙 (assoc X Z Y ≫ assocInv X Z Y) := by
            rw [whisker_exchange]
      _ = _ := by
            bicategory
  exact s2.trans s1.symm

end Cattrace.MonoidalBicategory
