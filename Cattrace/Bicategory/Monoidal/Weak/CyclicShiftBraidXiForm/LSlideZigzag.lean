import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region5t

/-!
# Brick G of the lower swaps residue (Σ), part `LSlideZigzag`: the slide–kill conversion and the double zigzag of the symmetry axiom

Part module of `Cattrace.Bicategory.Monoidal.Weak.CyclicShiftBraidXiForm` (DAG node `lem_cyclic_shift_braid_halves_xi_form`, part L; G3 hand BN under the
text protocol, 2026-12-02). Generic in the objects; the only non-formal inputs are landed bricks.

* `braidNat_inv_whiskerLeft_syllepsis_eq u X Y` (binder `[SyllepticMonoidalBicategoryStructWeak B]`): sliding back by `b_{(U_u, b_{Y,X})}⁻¹` and killing
  `(u ⊗ b_{X,Y}) ⊙ (u ⊗ b_{Y,X})` by `u ⊗ ν_{X,Y}` equals sliding forward by `b_{(U_u, b_{X,Y})}` and killing `(b_{X,Y} ⊗ u) ⊙ (b_{Y,X} ⊗ u)` by
  `ν_{X,Y} ⊗ u` — the steps L4, L5 of `Θ_L` (and R6, R7 of `Θ_R`) in the form in which Breen's equation meets them. It is the landed
  `braidNat_counit_paste_weak u (syllepsis X Y)` (`Weak/CyclicShiftSyllepsisMate/Region5t.lean`) with its paste opened (`squarePaste_hom`); the SAME
  syllepsis `ν_{X,Y}` on both sides, so no symmetry axiom.
* `syllepsis_symmetry_assoc_zigzag W X Y`, `syllepsis_symmetry_assoc_zigzag_whisker W X Y θ` (binder `[SymmetricMonoidalBicategoryWeak B]`): on
  `(W ⊗ b_{X,Y}) ⊙ a•_{W,Y,X}`, inserting `(W ⊗ b_{X,Y}) ⊙ (W ⊗ b_{Y,X})` by `(W ⊗ ν_{X,Y})⁻¹` and `a• ⊙ a` by `(ε^a)⁻¹` and killing
  `(W ⊗ b_{Y,X}) ⊙ (W ⊗ b_{X,Y})` by `W ⊗ ν_{Y,X}` and `a ⊙ a•` by `(η^a)⁻¹` is the identity; the second form carries an arbitrary 2-cell `θ` that
  creates the two letters. This is where Stay's symmetry axiom enters brick G (once): `syllepsis_symmetry_counit_form W X Y` and the triangle
  `assocEquiv_right_triangle_inv W Y X` (`Weak/SyllepsisCounitForms.lean`), one interchange each.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section SlideKill

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- T1. Sliding back by `b_{(U_u, b_{Y,X})}⁻¹` and killing `(u ⊗ b_{X,Y}) ⊙ (u ⊗ b_{Y,X})` by `u ⊗ ν_{X,Y}` is sliding forward by `b_{(U_u, b_{X,Y})}` and
killing `(b_{X,Y} ⊗ u) ⊙ (b_{Y,X} ⊗ u)` by `ν_{X,Y} ⊗ u` (the landed `braidNat_counit_paste_weak u (syllepsis X Y)` with its paste opened). -/
theorem braidNat_inv_whiskerLeft_syllepsis_eq (u X Y : B) :
    (𝟙 _ ⊗≫ (𝟙 u ⊗ₘ braid X Y) ◁ (braidNat (𝟙 u) (braid Y X)).inv ⊗≫
        (whiskerLeftEquivCounit u (syllepsis X Y)).hom ▷ braid u (X ⊗ Y) ⊗≫ 𝟙 _ :
        (𝟙 u ⊗ₘ braid X Y) ≫ braid u (Y ⊗ X) ≫ (braid Y X ⊗ₘ 𝟙 u) ⟶ braid u (X ⊗ Y)) =
      𝟙 _ ⊗≫ (braidNat (𝟙 u) (braid X Y)).hom ▷ (braid Y X ⊗ₘ 𝟙 u) ⊗≫
        braid u (X ⊗ Y) ◁ (whiskerRightEquivCounit (syllepsis X Y) u).hom ⊗≫ 𝟙 _ := by
  have h := braidNat_counit_paste_weak u (syllepsis X Y)
  rw [squarePaste_hom] at h
  have h' : (whiskerLeftEquivCounit u (syllepsis X Y)).hom ▷ braid u (X ⊗ Y) =
      𝟙 _ ⊗≫ (𝟙 u ⊗ₘ braid X Y) ◁ (braidNat (𝟙 u) (braid Y X)).hom ⊗≫
        (braidNat (𝟙 u) (braid X Y)).hom ▷ (braid Y X ⊗ₘ 𝟙 u) ⊗≫
        braid u (X ⊗ Y) ◁ (whiskerRightEquivCounit (syllepsis X Y) u).hom ⊗≫ 𝟙 _ := by
    calc (whiskerLeftEquivCounit u (syllepsis X Y)).hom ▷ braid u (X ⊗ Y)
        = ((whiskerLeftEquivCounit u (syllepsis X Y)).hom ▷ braid u (X ⊗ Y) ≫ (λ_ _).hom ≫ (ρ_ _).inv) ≫
            (ρ_ _).hom ≫ (λ_ _).inv := by simp
      _ = _ := by rw [← h]; bicategory
  rw [h']
  trans (𝟙 _ ⊗≫ (𝟙 u ⊗ₘ braid X Y) ◁ ((braidNat (𝟙 u) (braid Y X)).inv ≫ (braidNat (𝟙 u) (braid Y X)).hom) ⊗≫
      (braidNat (𝟙 u) (braid X Y)).hom ▷ (braid Y X ⊗ₘ 𝟙 u) ⊗≫
      braid u (X ⊗ Y) ◁ (whiskerRightEquivCounit (syllepsis X Y) u).hom ⊗≫ 𝟙 _)
  · bicategory
  rw [Iso.inv_hom_id]
  bicategory

end SlideKill

section Zigzag

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- Z. The double zigzag under `W ⊗ −`: insert `(W ⊗ b_{X,Y}) ⊙ (W ⊗ b_{Y,X})` by `(W ⊗ ν_{X,Y})⁻¹` and `a•_{W,Y,X} ⊙ a_{W,Y,X}` by `(ε^a)⁻¹`, kill
`(W ⊗ b_{Y,X}) ⊙ (W ⊗ b_{X,Y})` by `W ⊗ ν_{Y,X}` and `a ⊙ a•` by `(η^a)⁻¹`: the identity of `(W ⊗ b_{X,Y}) ⊙ a•_{W,Y,X}` (Stay's symmetry axiom in
the form `syllepsis_symmetry_counit_form W X Y`, the triangle `assocEquiv_right_triangle_inv W Y X`, one interchange). -/
theorem syllepsis_symmetry_assoc_zigzag (W X Y : B) :
    (𝟙 _ ⊗≫ (whiskerLeftEquivCounit W (syllepsis X Y)).inv ▷ ((𝟙 W ⊗ₘ braid X Y) ≫ assocInv W Y X) ⊗≫
        (𝟙 W ⊗ₘ braid X Y) ◁ (assocCounit W Y X).inv ▷ ((𝟙 W ⊗ₘ braid Y X) ≫ (𝟙 W ⊗ₘ braid X Y) ≫ assocInv W Y X) ⊗≫
        ((𝟙 W ⊗ₘ braid X Y) ≫ assocInv W Y X ≫ assoc W Y X) ◁
          (whiskerLeftEquivCounit W (syllepsis Y X)).hom ▷ assocInv W Y X ⊗≫
        ((𝟙 W ⊗ₘ braid X Y) ≫ assocInv W Y X) ◁ (assocUnit W Y X).inv ⊗≫ 𝟙 _ :
        (𝟙 W ⊗ₘ braid X Y) ≫ assocInv W Y X ⟶ (𝟙 W ⊗ₘ braid X Y) ≫ assocInv W Y X) = 𝟙 _ := by
  have hs := syllepsis_symmetry_counit_form W X Y
  have tS : (whiskerLeftEquivCounit W (syllepsis X Y)).inv ▷ (𝟙 W ⊗ₘ braid X Y) ≫ (α_ _ _ _).hom ≫
      (𝟙 W ⊗ₘ braid X Y) ◁ (whiskerLeftEquivCounit W (syllepsis Y X)).hom =
      (λ_ (𝟙 W ⊗ₘ braid X Y)).hom ≫ (ρ_ (𝟙 W ⊗ₘ braid X Y)).inv := by
    rw [← cancel_epi ((whiskerLeftEquivCounit W (syllepsis X Y)).hom ▷ (𝟙 W ⊗ₘ braid X Y)), hom_inv_whiskerRight_assoc,
      reassoc_of% hs]
    simp
  have tA := assocEquiv_right_triangle_inv W Y X
  have ex := whisker_exchange (assocCounit W Y X).inv (whiskerLeftEquivCounit W (syllepsis Y X)).hom
  trans (𝟙 _ ⊗≫ (whiskerLeftEquivCounit W (syllepsis X Y)).inv ▷ ((𝟙 W ⊗ₘ braid X Y) ≫ assocInv W Y X) ⊗≫
      (𝟙 W ⊗ₘ braid X Y) ◁ (((assocCounit W Y X).inv ▷ ((𝟙 W ⊗ₘ braid Y X) ≫ (𝟙 W ⊗ₘ braid X Y)) ≫
        (assocInv W Y X ≫ assoc W Y X) ◁ (whiskerLeftEquivCounit W (syllepsis Y X)).hom) ▷ assocInv W Y X) ⊗≫
      ((𝟙 W ⊗ₘ braid X Y) ≫ assocInv W Y X) ◁ (assocUnit W Y X).inv ⊗≫ 𝟙 _)
  · bicategory
  rw [← ex]
  trans (𝟙 _ ⊗≫ ((whiskerLeftEquivCounit W (syllepsis X Y)).inv ▷ (𝟙 W ⊗ₘ braid X Y) ≫ (α_ _ _ _).hom ≫
        (𝟙 W ⊗ₘ braid X Y) ◁ (whiskerLeftEquivCounit W (syllepsis Y X)).hom) ▷ assocInv W Y X ⊗≫
      (𝟙 W ⊗ₘ braid X Y) ◁ ((assocCounit W Y X).inv ▷ assocInv W Y X ≫ (α_ _ _ _).hom ≫
        assocInv W Y X ◁ (assocUnit W Y X).inv) ⊗≫ 𝟙 _)
  · bicategory
  rw [tS, tA]
  bicategory

/-- Z′. The double zigzag of `syllepsis_symmetry_assoc_zigzag` around an arbitrary 2-cell `θ` that creates `(W ⊗ b_{X,Y}) ⊙ a•_{W,Y,X}` at its front. -/
theorem syllepsis_symmetry_assoc_zigzag_whisker (W X Y : B) {V : B} {F : W ⊗ (X ⊗ Y) ⟶ V} {G : (W ⊗ Y) ⊗ X ⟶ V}
    (θ : F ⟶ (𝟙 W ⊗ₘ braid X Y) ≫ assocInv W Y X ≫ G) :
    (𝟙 _ ⊗≫ (whiskerLeftEquivCounit W (syllepsis X Y)).inv ▷ F ⊗≫
        (𝟙 W ⊗ₘ braid X Y) ◁ (assocCounit W Y X).inv ▷ ((𝟙 W ⊗ₘ braid Y X) ≫ F) ⊗≫
        ((𝟙 W ⊗ₘ braid X Y) ≫ assocInv W Y X ≫ assoc W Y X ≫ (𝟙 W ⊗ₘ braid Y X)) ◁ θ ⊗≫
        ((𝟙 W ⊗ₘ braid X Y) ≫ assocInv W Y X ≫ assoc W Y X) ◁
          (whiskerLeftEquivCounit W (syllepsis Y X)).hom ▷ (assocInv W Y X ≫ G) ⊗≫
        ((𝟙 W ⊗ₘ braid X Y) ≫ assocInv W Y X) ◁ (assocUnit W Y X).inv ▷ G ⊗≫ 𝟙 _ :
        F ⟶ (𝟙 W ⊗ₘ braid X Y) ≫ assocInv W Y X ≫ G) = θ := by
  have hz := syllepsis_symmetry_assoc_zigzag W X Y
  have ex := whisker_exchange
    (𝟙 _ ⊗≫ (whiskerLeftEquivCounit W (syllepsis X Y)).inv ⊗≫
        (𝟙 W ⊗ₘ braid X Y) ◁ (assocCounit W Y X).inv ▷ (𝟙 W ⊗ₘ braid Y X) ⊗≫ 𝟙 _ :
      𝟙 (W ⊗ (X ⊗ Y)) ⟶ (𝟙 W ⊗ₘ braid X Y) ≫ assocInv W Y X ≫ assoc W Y X ≫ (𝟙 W ⊗ₘ braid Y X)) θ
  trans (𝟙 _ ⊗≫ ((𝟙 _ ⊗≫ (whiskerLeftEquivCounit W (syllepsis X Y)).inv ⊗≫
        (𝟙 W ⊗ₘ braid X Y) ◁ (assocCounit W Y X).inv ▷ (𝟙 W ⊗ₘ braid Y X) ⊗≫ 𝟙 _ :
      𝟙 (W ⊗ (X ⊗ Y)) ⟶ (𝟙 W ⊗ₘ braid X Y) ≫ assocInv W Y X ≫ assoc W Y X ≫ (𝟙 W ⊗ₘ braid Y X)) ▷ F ≫
        ((𝟙 W ⊗ₘ braid X Y) ≫ assocInv W Y X ≫ assoc W Y X ≫ (𝟙 W ⊗ₘ braid Y X)) ◁ θ) ⊗≫
      ((𝟙 W ⊗ₘ braid X Y) ≫ assocInv W Y X ≫ assoc W Y X) ◁
        (whiskerLeftEquivCounit W (syllepsis Y X)).hom ▷ (assocInv W Y X ≫ G) ⊗≫
      ((𝟙 W ⊗ₘ braid X Y) ≫ assocInv W Y X) ◁ (assocUnit W Y X).inv ▷ G ⊗≫ 𝟙 _)
  · bicategory
  rw [← ex]
  trans (𝟙 _ ⊗≫ θ ⊗≫
      (𝟙 _ ⊗≫ (whiskerLeftEquivCounit W (syllepsis X Y)).inv ▷ ((𝟙 W ⊗ₘ braid X Y) ≫ assocInv W Y X) ⊗≫
        (𝟙 W ⊗ₘ braid X Y) ◁ (assocCounit W Y X).inv ▷ ((𝟙 W ⊗ₘ braid Y X) ≫ (𝟙 W ⊗ₘ braid X Y) ≫ assocInv W Y X) ⊗≫
        ((𝟙 W ⊗ₘ braid X Y) ≫ assocInv W Y X ≫ assoc W Y X) ◁
          (whiskerLeftEquivCounit W (syllepsis Y X)).hom ▷ assocInv W Y X ⊗≫
        ((𝟙 W ⊗ₘ braid X Y) ≫ assocInv W Y X) ◁ (assocUnit W Y X).inv ⊗≫ 𝟙 _ :
        (𝟙 W ⊗ₘ braid X Y) ≫ assocInv W Y X ⟶ (𝟙 W ⊗ₘ braid X Y) ≫ assocInv W Y X) ▷ G ⊗≫ 𝟙 _)
  · bicategory
  rw [hz]
  bicategory

end Zigzag

end BraidedMonoidalBicategory

end Cattrace
