import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideRBoundaryLAK
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20g

/-!
# Frame windows of the right strand: the inverse form of M1′ᵐ and SL-mid in its `a` form

Generic kit of the MIRROR frame junction JT-1ᵐ, `bJunctionMirror₁` (node `lem_cyclic_shift_braiding_syllepsis_compat_mirror`; G1 hand LA2,
2026-12-02): the right-strand twins of the two kit lemmas of the lower junction JT-1 that are not their own mirror images — BB's dictionary
exchanges `a ↔ a•` and units with inverse counits —

* `counitInv_assocInvNat_eq_counitInv_assocNat_inv f g h` — the twin of `unit_assocNat_eq_unit_assocInvNat_inv` (BrickFrameZigzagWindows). On the letter `f ⊗ (g ⊗ h)`: the
  inverse counit inserting `a•_{X',Y',Z'} ⊙ a_{X',Y',Z'}` behind the letter and `a•`'s naturality square moving the letter across `a•` equal the
  inverse counit inserting `a•_{X,Y,Z} ⊙ a_{X,Y,Z}` in front of the letter and the inverse of `a`'s square under the leading `a•`. Proof: the two
  sides are the `.hom` of two isomorphisms whose `.inv` are the two sides of the landed `assocInvNat_inv_counit_eq_assocNat`
  (BrickSlideRBoundaryLAK, BB's twin of M1′) (`Iso.ext_inv`); coherence in between.
* `whiskerEquivCounit_mid_assoc_eq X ε Y` — the twin of `whiskerEquivCounit_mid_assocInv_eq` (BrickKillSlotMidAssocInv). For an equivalence counit
  `ε : s' ≫ s ≅ 𝟙 Z`, on the word `((X ⊗ s') ⊗ Y) ⊙ a_{X,Y₀,Y} ⊙ (X ⊗ (s ⊗ Y))` the two letters of the pair stand on the two sides of an `a`;
  the pair is brought together either in front of `a` (the second letter crosses back by `a`'s square inverted, then the kill in the slot
  `(X ⊗ −) ⊗ Y`) or behind it (the first letter crosses by `a`'s square, then the kill in the slot `X ⊗ (− ⊗ Y)`), and the two agree. Here no
  mate is needed: the landed SL-mid (`whiskerEquivCounit_mid_eq`, Region6fT20g) says that the kill `(U_X ⊗ ε) ⊗ U_Y` in front of `a_{X,Z,Y}`
  is `a`'s square at `s`, `a`'s square at `s'` and the kill `U_X ⊗ (ε ⊗ U_Y)` behind `a`; the inverse square at `s` cancels against the first
  of these.

The third kit lemma of the lower junction, the zigzag window `assocInv_unit_counit_window`, has its twin in the library already
(`assoc_counitInv_unitInv_window`, BrickStrandSlideAK, G1 hand RB): the mirror junction cites it.
No coherence theorem; binder `[MonoidalBicategoryWeak B]`, namespace `Cattrace.MonoidalBicategory`. The statements are `⊗≫`-blocks on the
window's own letters, the form in which a move of the move engine rewrites a window of consecutive cells.
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory
namespace Cattrace.MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- M1′ᵐ inverted: on the letter `f ⊗ (g ⊗ h)`, the inverse counit of `a_{X',Y',Z'}` behind the letter and `a•`'s naturality square moving
the letter across `a•` equal the inverse counit of `a_{X,Y,Z}` in front of the letter and the inverse of `a`'s square under the leading `a•`. -/
theorem counitInv_assocInvNat_eq_counitInv_assocNat_inv {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    𝟙 (f ⊗ₘ (g ⊗ₘ h)) ⊗≫ (f ⊗ₘ (g ⊗ₘ h)) ◁ (assocCounit X' Y' Z').inv ⊗≫ (assocInvNat f g h).hom ▷ assoc X' Y' Z' ⊗≫
        𝟙 (assocInv X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z') =
      𝟙 (f ⊗ₘ (g ⊗ₘ h)) ⊗≫ (assocCounit X Y Z).inv ▷ (f ⊗ₘ (g ⊗ₘ h)) ⊗≫ assocInv X Y Z ◁ (assocNat f g h).inv ⊗≫
        𝟙 (assocInv X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z') := by
  have key : (Iso.refl _ ≪⊗≫ whiskerLeftIso (f ⊗ₘ (g ⊗ₘ h)) (assocCounit X' Y' Z').symm ≪⊗≫
        whiskerRightIso (assocInvNat f g h) (assoc X' Y' Z') ≪⊗≫ Iso.refl _ :
        f ⊗ₘ (g ⊗ₘ h) ≅ assocInv X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z') =
      Iso.refl _ ≪⊗≫ whiskerRightIso (assocCounit X Y Z).symm (f ⊗ₘ (g ⊗ₘ h)) ≪⊗≫
        whiskerLeftIso (assocInv X Y Z) (assocNat f g h).symm ≪⊗≫ Iso.refl _ := by
    apply Iso.ext_inv
    simp only [bicategoricalIsoComp, Iso.trans_inv, Iso.refl_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
    calc _ = 𝟙 (assocInv X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z') ⊗≫
          (assocInvNat f g h).inv ▷ assoc X' Y' Z' ⊗≫
          (f ⊗ₘ (g ⊗ₘ h)) ◁ (assocCounit X' Y' Z').hom ⊗≫
          𝟙 (f ⊗ₘ (g ⊗ₘ h)) := by bicategory
      _ = 𝟙 (assocInv X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z') ⊗≫
          assocInv X Y Z ◁ (assocNat f g h).hom ⊗≫
          (assocCounit X Y Z).hom ▷ (f ⊗ₘ (g ⊗ₘ h)) ⊗≫
          𝟙 (f ⊗ₘ (g ⊗ₘ h)) := assocInvNat_inv_counit_eq_assocNat h g f
      _ = _ := by bicategory
  have key' := congrArg Iso.hom key
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at key'
  calc _ = _ := by bicategory
    _ = _ := key'
    _ = _ := by bicategory

/-- **SL-mid, `a` form.** On `((X ⊗ s') ⊗ Y) ⊙ a_{X,Y₀,Y} ⊙ (X ⊗ (s ⊗ Y))`: the second letter carried back across `a` and the kill
`(U_X ⊗ ε) ⊗ U_Y` in front of `a_{X,Z,Y}` equal the first letter carried across `a` and the kill `U_X ⊗ (ε ⊗ U_Y)` behind it. -/
theorem whiskerEquivCounit_mid_assoc_eq (X : B) {Z Y₀ : B} {s : Y₀ ⟶ Z} {s' : Z ⟶ Y₀} (ε : s' ≫ s ≅ 𝟙 Z) (Y : B) :
    𝟙 (((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ≫ assoc X Y₀ Y ≫ (𝟙 X ⊗ₘ (s ⊗ₘ 𝟙 Y))) ⊗≫
        ((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ◁ (assocNat (𝟙 X) s (𝟙 Y)).inv ⊗≫
        (whiskerRightEquivCounit (whiskerLeftEquivCounit X ε) Y).hom ▷ assoc X Z Y ⊗≫
        𝟙 (assoc X Z Y) =
      𝟙 (((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ≫ assoc X Y₀ Y ≫ (𝟙 X ⊗ₘ (s ⊗ₘ 𝟙 Y))) ⊗≫
        (assocNat (𝟙 X) s' (𝟙 Y)).hom ▷ (𝟙 X ⊗ₘ (s ⊗ₘ 𝟙 Y)) ⊗≫
        assoc X Z Y ◁ (whiskerLeftEquivCounit X (whiskerRightEquivCounit ε Y)).hom ⊗≫
        𝟙 (assoc X Z Y) := by
  have hM := congrArg Iso.hom (whiskerEquivCounit_mid_eq X ε Y)
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at hM
  have hS : (whiskerRightEquivCounit (whiskerLeftEquivCounit X ε) Y).hom ▷ assoc X Z Y ≫ (λ_ (assoc X Z Y)).hom =
      𝟙 ((((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ≫ assoc X Z Y) ⊗≫ ((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ◁ (assocNat (𝟙 X) s (𝟙 Y)).hom ⊗≫ (assocNat (𝟙 X) s' (𝟙 Y)).hom ▷ (𝟙 X ⊗ₘ (s ⊗ₘ 𝟙 Y)) ⊗≫ assoc X Z Y ◁ (whiskerLeftEquivCounit X (whiskerRightEquivCounit ε Y)).hom ⊗≫ 𝟙 (assoc X Z Y) := hM
  calc _ = 𝟙 (((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ≫ assoc X Y₀ Y ≫ (𝟙 X ⊗ₘ (s ⊗ₘ 𝟙 Y))) ⊗≫
        ((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ◁ (assocNat (𝟙 X) s (𝟙 Y)).inv ⊗≫
        ((whiskerRightEquivCounit (whiskerLeftEquivCounit X ε) Y).hom ▷ assoc X Z Y ≫ (λ_ (assoc X Z Y)).hom) ⊗≫
        𝟙 (assoc X Z Y) := by
          bicategory
    _ = 𝟙 (((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ≫ assoc X Y₀ Y ≫ (𝟙 X ⊗ₘ (s ⊗ₘ 𝟙 Y))) ⊗≫
        ((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ◁ (assocNat (𝟙 X) s (𝟙 Y)).inv ⊗≫
        (𝟙 ((((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ≫ ((𝟙 X ⊗ₘ s) ⊗ₘ 𝟙 Y)) ≫ assoc X Z Y) ⊗≫ ((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ◁ (assocNat (𝟙 X) s (𝟙 Y)).hom ⊗≫ (assocNat (𝟙 X) s' (𝟙 Y)).hom ▷ (𝟙 X ⊗ₘ (s ⊗ₘ 𝟙 Y)) ⊗≫ assoc X Z Y ◁ (whiskerLeftEquivCounit X (whiskerRightEquivCounit ε Y)).hom ⊗≫ 𝟙 (assoc X Z Y)) ⊗≫
        𝟙 (assoc X Z Y) := by
          rw [hS]
    _ = 𝟙 (((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ≫ assoc X Y₀ Y ≫ (𝟙 X ⊗ₘ (s ⊗ₘ 𝟙 Y))) ⊗≫
        ((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) ◁ ((assocNat (𝟙 X) s (𝟙 Y)).inv ≫ (assocNat (𝟙 X) s (𝟙 Y)).hom) ⊗≫
        (assocNat (𝟙 X) s' (𝟙 Y)).hom ▷ (𝟙 X ⊗ₘ (s ⊗ₘ 𝟙 Y)) ⊗≫
        assoc X Z Y ◁ (whiskerLeftEquivCounit X (whiskerRightEquivCounit ε Y)).hom ⊗≫
        𝟙 (assoc X Z Y) := by
          bicategory
    _ = _ := by
          rw [Iso.inv_hom_id]
          bicategory

end Cattrace.MonoidalBicategory
