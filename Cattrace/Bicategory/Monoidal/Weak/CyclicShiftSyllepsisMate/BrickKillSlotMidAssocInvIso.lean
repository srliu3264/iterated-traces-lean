import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillSlotMidAssocInv

/-!
# SL-mid in its `a•` form, as an equation of isomorphisms

Generic kit lemma of the engine runs of `lem_cyclic_shift_braiding_syllepsis_compat` and its mirror (G1 hand BB2, 2026-12-02; used by the
mirror Θ head, family Region6fT26 of the mirror directory, and by the (u6) halves). The landed SL-mid `whiskerEquivCounit_mid_eq X ε Y`
(Region6fT20g) is an equation of isomorphisms between explicit chains: the mixed whiskered counit `(U_X ⊗ ε) ⊗ U_Y`, whiskered by
`a_{X,Z,Y}` on the right, is the two middle-slot `a`-naturalities and the counit `U_X ⊗ (ε ⊗ U_Y)` under `a`. Its `a•` form
`whiskerEquivCounit_mid_assocInv_eq X ε Y` (LA2, BrickKillSlotMidAssocInv) is an equation of 2-cells on the three-letter word
`(X ⊗ (s' ⊗ Y)) ⊙ a•_{X,Y₀,Y} ⊙ ((X ⊗ s) ⊗ Y)`. `whiskerEquivCounit_mid_assocInv_iso_eq X ε Y` is that fact in the shape of SL-mid itself, with
`a•` for `a`: the form in which a chain engine replaces the three cells (two `a•`-naturalities and the kill behind `a•`) by the one kill in
front of `a•`, or the reverse.

Proof in words. After `ext`, the left side is `K₂ ▷ a•_{X,Z,Y}` followed by the left unitor, `K₂ = U_X ⊗ (ε ⊗ U_Y)`. Insert in front of it
`a•`'s naturality square at `s` under `X ⊗ (s' ⊗ Y)` and its inverse (`whiskerLeft_hom_inv`); the inverse square followed by `K₂ ▷ a•` is the
left side of LA2's lemma, which is replaced by its right side — `a•`'s square at `s'` and the kill `K₁ = (U_X ⊗ ε) ⊗ U_Y` under `a•`. What
stands now is the right side of the statement up to associators and unitors (`bicategory`). No coherence theorem; binder
`[MonoidalBicategoryWeak B]`. The lemma is symmetric in the two outer slots: the mirror uses it as it is.
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory
namespace Cattrace.MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **SL-mid, `a•` form, as an equation of isomorphisms** (the shape of `whiskerEquivCounit_mid_eq`, with `a•` for `a`): the mixed
whiskered counit `U_X ⊗ (ε ⊗ U_Y)`, whiskered by `a•_{X,Z,Y}` on the right, is the two middle-slot `a•`-naturalities and the counit
`(U_X ⊗ ε) ⊗ U_Y` under `a•`. Corollary of `whiskerEquivCounit_mid_assocInv_eq` (BrickKillSlotMidAssocInv), which compares the two ways of
bringing the pair together on `(X ⊗ (s' ⊗ Y)) ⊙ a• ⊙ ((X ⊗ s) ⊗ Y)`: here its first `a•`-naturality is moved to the other side. -/
theorem whiskerEquivCounit_mid_assocInv_iso_eq (X : B) {Z Y₀ : B} {s : Y₀ ⟶ Z} {s' : Z ⟶ Y₀} (ε : s' ≫ s ≅ 𝟙 Z) (Y : B) :
    whiskerRightIso (whiskerLeftEquivCounit X (whiskerRightEquivCounit ε Y)) (assocInv X Z Y) ≪≫ λ_ (assocInv X Z Y) =
      Iso.refl _ ≪⊗≫
        whiskerLeftIso (𝟙 X ⊗ₘ (s' ⊗ₘ 𝟙 Y)) (assocInvNat (𝟙 X) s (𝟙 Y)) ≪⊗≫
        whiskerRightIso (assocInvNat (𝟙 X) s' (𝟙 Y)) ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y) ≪⊗≫
        whiskerLeftIso (assocInv X Z Y) (whiskerRightEquivCounit (whiskerLeftEquivCounit X ε) Y) ≪⊗≫
        Iso.refl _ := by
  ext
  have h := whiskerEquivCounit_mid_assocInv_eq X ε Y
  calc _ = (𝟙 _ ⊗≫ ((𝟙 X ⊗ₘ (s' ⊗ₘ 𝟙 Y)) ◁ (assocInvNat (𝟙 X) s (𝟙 Y)).hom ≫ (𝟙 X ⊗ₘ (s' ⊗ₘ 𝟙 Y)) ◁ (assocInvNat (𝟙 X) s (𝟙 Y)).inv) ⊗≫ (whiskerLeftEquivCounit X (whiskerRightEquivCounit ε Y)).hom ▷ assocInv X Z Y ⊗≫ 𝟙 (assocInv X Z Y) :
        ((𝟙 X ⊗ₘ (s' ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ (s ⊗ₘ 𝟙 Y))) ≫ assocInv X Z Y ⟶ assocInv X Z Y) := by
        rw [whiskerLeft_hom_inv]
        simp only [Iso.trans_hom, whiskerRightIso_hom]
        bicategory
    _ = (𝟙 _ ⊗≫ (𝟙 X ⊗ₘ (s' ⊗ₘ 𝟙 Y)) ◁ (assocInvNat (𝟙 X) s (𝟙 Y)).hom ⊗≫ (𝟙 ((𝟙 X ⊗ₘ (s' ⊗ₘ 𝟙 Y)) ≫ assocInv X Y₀ Y ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫ (𝟙 X ⊗ₘ (s' ⊗ₘ 𝟙 Y)) ◁ (assocInvNat (𝟙 X) s (𝟙 Y)).inv ⊗≫ (whiskerLeftEquivCounit X (whiskerRightEquivCounit ε Y)).hom ▷ assocInv X Z Y ⊗≫ 𝟙 (assocInv X Z Y)) :
        ((𝟙 X ⊗ₘ (s' ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ (s ⊗ₘ 𝟙 Y))) ≫ assocInv X Z Y ⟶ assocInv X Z Y) := by
        bicategory
    _ = (𝟙 _ ⊗≫ (𝟙 X ⊗ₘ (s' ⊗ₘ 𝟙 Y)) ◁ (assocInvNat (𝟙 X) s (𝟙 Y)).hom ⊗≫ (𝟙 ((𝟙 X ⊗ₘ (s' ⊗ₘ 𝟙 Y)) ≫ assocInv X Y₀ Y ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ⊗≫ (assocInvNat (𝟙 X) s' (𝟙 Y)).hom ▷ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y) ⊗≫ assocInv X Z Y ◁ (whiskerRightEquivCounit (whiskerLeftEquivCounit X ε) Y).hom ⊗≫ 𝟙 (assocInv X Z Y)) :
        ((𝟙 X ⊗ₘ (s' ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ (s ⊗ₘ 𝟙 Y))) ≫ assocInv X Z Y ⟶ assocInv X Z Y) := by
        rw [h]
    _ = _ := by
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory

end Cattrace.MonoidalBicategory
