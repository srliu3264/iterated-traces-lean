import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region5t
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate

/-!
# Region 5t of the MIRROR mate identity: the triangle-slide brick with the moving strand in the second slot (generic)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18). The mirror dictionary of
`def_shadow_functor_either_side` reverses every tensor product, so the mirror of CR's generic brick `triangleSlide_right u X Y`
(`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region5t`, md5 df3a5ad5) has the moving strand `u` in the SECOND tensor slot: the
brick is not slot-symmetric and its mirror twins are stated and proved here, with CR's proofs and the two tensor slots exchanged
(`𝟙 u ⊗ₘ f ↔ f ⊗ₘ 𝟙 u`, `braid u A ↔ braid A u`, `whiskerLeftEquiv* u ↔ whiskerRightEquiv* _ u`, `braidNat (𝟙 u) f ↔ braidNat f (𝟙 u)`;
generator `lean/.sandbox/G1/direct_plans/BB/cs/gen_region5t_mirror.py`). Generic in the objects `u X Y`; no cyclic-shift cell is used.

* `braidNat_counit_paste_snd_weak`, `braidNat_inv_eq_vmate_snd_weak`: the weak mate twins in the second slot (`braidNat_tensorRightComp_hom` in
  place of `braidNat_tensorLeftComp_hom`; the right triangle of `U_Z ⊗ e ⊣ U_Z ⊗ e'` from `whiskerLeftEquiv_left_triangle`).
* `braidNat_braid_eq_vmate_snd u X Y`: `braidNat (braid X Y) (𝟙 u) = vmate (whiskerRightEquivCounit (syllepsis X Y) u)
  (whiskerLeftEquivUnit u (syllepsis Y X).symm) (braidNat (braid Y X) (𝟙 u))`. Binder `SymmetricMonoidalBicategoryWeak` from here on.
* (TS-Rᵐ) `triangleSlide_right_mirror u X Y`: insertion `(whiskerLeftEquivCounit u (syllepsis Y X)).inv` on the left of the sliding crossing
  (`u ⊗ −`), slide `(braidNat (braid Y X) (𝟙 u)).inv`, kill `(whiskerRightEquivCounit (syllepsis X Y) u).hom` on the right (`− ⊗ u`), result
  `(braidNat (braid X Y) (𝟙 u)).hom`. The mirror of Region 6a (`KitRᵐ`'s inner insertion `(S ⊗ ν_{Wᵐ,S'})⁻¹`, R6ᵐ, R7ᵐ) uses it at
  `(u, X, Y) = (S, S', R ⊗ R')` — the mirror of the lower instance `triangleSlide_right S (R' ⊗ R) S'`, with `X` and `Y` exchanged.
* (TS-Lᵐ) `triangleSlide_left_mirror u X Y`: insertion `(whiskerRightEquivCounit (syllepsis Y X) u).inv` on the right, slide
  `(braidNat (braid X Y) (𝟙 u)).hom`, kill on the right; the right triangle `syllepsis_symmetry_counit_form_right X Y u` after one interchange
  (the mirror of Region 6b will use it at the mirror letters).

What is NOT a slot exchange of CR's text: TS-Rᵐ's proof rewrites `whiskerLeftEquivUnit u (syllepsis Y X).symm` to the inverted counit through the
public `whiskerLeftEquivCounit_symm_eq` and `Iso.symm_symm_eq` (the fourth `…_symm_eq`, `whiskerLeftEquivUnit_symm_eq`, is not public: CR's
`whiskerRightEquivUnit_symm_eq` has no landed left twin). No axiom beyond the pseudonaturality of `b` and Stay's symmetry axiom (through the
landed kit); the glue is `bicategory`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section MateWeak

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- **The counit compatibility of the braiding's squares at an adjoint pair, SECOND slot, fully weak**: `b_{(e', U_Z)}` pasted with `b_{(e, U_Z)}`
and closed by the whiskered counit `(U_Z ⊗ e') ⊙ (U_Z ⊗ e) ≅ U` is the whiskered counit `(e' ⊗ U_Z) ⊙ (e ⊗ U_Z) ≅ U`. The second-slot twin of CR's
`braidNat_counit_paste_weak` (mirror of `braidNat_counit_paste`): the naturality of `b` at `εe` (`braidNat_natural`), the composite split through
the tensorators (`braidNat_tensorRightComp_hom`) and `braidNat_id_id_hom`. -/
theorem braidNat_counit_paste_snd_weak (Z : B) {Y Y' : B} {e : Y ⟶ Y'} {e' : Y' ⟶ Y} (εe : e' ≫ e ≅ 𝟙 Y') :
    (squarePaste (braidNat e' (𝟙 Z)) (braidNat e (𝟙 Z))).hom ≫ braid Y' Z ◁ (whiskerLeftEquivCounit Z εe).hom =
      (whiskerRightEquivCounit εe Z).hom ▷ braid Y' Z ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
  have h2 := braidNat_natural εe.hom (𝟙 (𝟙 Z))
  rw [braidNat_tensorRightComp_hom] at h2
  have h4 := braidNat_id_id_hom Y' Z
  simp only [whiskerLeftEquivCounit, whiskerRightEquivCounit, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  simp only [Category.assoc] at h2
  rw [← cancel_epi ((tensorRightComp e' e Z).inv ▷ braid Y' Z)]
  rw [← reassoc_of% h2, h4]
  simp only [Category.assoc, inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom, Category.comp_id]

/-- **The braiding's square at an adjoint inverse in the SECOND slot is the vertical mate of the square at the 1-cell, fully weak**: for an adjoint
equivalence `e ⊣ e'` (unit `ηe`, counit `εe`, left triangle `tri`), `b_{(e', U_Z)} = vmate (εe ⊗ U_Z) (U_Z ⊗ ηe) b_{(e, U_Z)}`. The second-slot twin of
CR's `braidNat_inv_eq_vmate_weak` (`eq_vmate_of_whiskerRight` with `braidNat_counit_paste_snd_weak`; the right triangle from `whiskerLeftEquiv_left_triangle`). -/
theorem braidNat_inv_eq_vmate_snd_weak (Z : B) {Y Y' : B} {e : Y ⟶ Y'} {e' : Y' ⟶ Y} (ηe : 𝟙 Y ≅ e ≫ e')
    (εe : e' ≫ e ≅ 𝟙 Y') (tri : ηe.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ εe.hom = (λ_ e).hom ≫ (ρ_ e).inv) :
    braidNat e' (𝟙 Z) =
      vmate (whiskerRightEquivCounit εe Z) (whiskerLeftEquivUnit Z ηe) (braidNat e (𝟙 Z)) := by
  apply eq_vmate_of_whiskerRight (whiskerRightEquivCounit εe Z) (whiskerLeftEquivUnit Z ηe)
    (whiskerLeftEquivCounit Z εe)
  · exact (adjOfTriangle (whiskerLeftEquivUnit Z ηe) (whiskerLeftEquivCounit Z εe)
      (whiskerLeftEquiv_left_triangle Z ηe εe tri)).right_triangle
  · have H := braidNat_counit_paste_snd_weak Z εe
    rw [squarePaste_hom] at H
    simp only [Category.assoc] at H
    rw [← cancel_epi ((α_ _ _ _).hom ≫ (e' ⊗ₘ 𝟙 Z) ◁ (braidNat e (𝟙 Z)).hom ≫ (α_ _ _ _).inv)]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc]
    exact H

end MateWeak

section TriangleSlide

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **The braiding's square at `b_{X,Y} ⊗ u` is the vertical mate of its square at `b_{Y,X} ⊗ u`** along the syllepsis equivalences
`b_{Y,X} ⊗ u ⊣ b_{X,Y} ⊗ u` (counit `ν_{X,Y} ⊗ u`) and `u ⊗ b_{Y,X} ⊣ u ⊗ b_{X,Y}` (unit `u ⊗ ν_{Y,X}⁻¹`): `braidNat_inv_eq_vmate_snd_weak` at
`e = b_{Y,X}`, `e' = b_{X,Y}`, triangle `syllepsis_left_triangle_explicit Y X`. The second-slot twin of CR's `braidNat_braid_eq_vmate`. -/
theorem braidNat_braid_eq_vmate_snd (u X Y : B) :
    braidNat (braid X Y) (𝟙 u) =
      vmate (whiskerRightEquivCounit (syllepsis X Y) u) (whiskerLeftEquivUnit u (syllepsis Y X).symm)
        (braidNat (braid Y X) (𝟙 u)) :=
  braidNat_inv_eq_vmate_snd_weak u (syllepsis Y X).symm (syllepsis X Y) (syllepsis_left_triangle_explicit Y X)

/-- (TS-Rᵐ) **The triangle slide with the moving strand `u` in the SECOND slot, insertion on the left**: on `(b_{X,Y} ⊗ u) ⊙ b_{Y⊗X,u}`, insert
`(u ⊗ b_{Y,X}) ⊙ (u ⊗ b_{X,Y})` by `(u ⊗ ν_{Y,X})⁻¹` (`whiskerLeftEquivCounit u (syllepsis Y X)`, inverted), slide `u ⊗ b_{Y,X}` across by
`b_{(b_{Y,X}, U_u)}⁻¹`, kill `(b_{X,Y} ⊗ u) ⊙ (b_{Y,X} ⊗ u)` by `ν_{X,Y} ⊗ u` (`whiskerRightEquivCounit (syllepsis X Y) u`): the result is the single slide
`b_{(b_{X,Y}, U_u)}`. The mirror of CR's `triangleSlide_right` (the two tensor slots exchanged; `braidNat_braid_eq_vmate_snd` through `vmate_hom`).
The mirror of Region 6a uses it at `(u, X, Y) = (S, S', R ⊗ R')`. -/
theorem triangleSlide_right_mirror (u X Y : B) :
    𝟙 ((braid X Y ⊗ₘ 𝟙 u) ≫ braid (Y ⊗ X) u) ⊗≫
      ((braid X Y ⊗ₘ 𝟙 u) ≫ braid (Y ⊗ X) u) ◁ (whiskerLeftEquivCounit u (syllepsis Y X)).inv ⊗≫
      (braid X Y ⊗ₘ 𝟙 u) ◁ ((braidNat (braid Y X) (𝟙 u)).inv ▷ (𝟙 u ⊗ₘ braid X Y)) ⊗≫
      (whiskerRightEquivCounit (syllepsis X Y) u).hom ▷ (braid (X ⊗ Y) u ≫ (𝟙 u ⊗ₘ braid X Y)) ⊗≫
      𝟙 (braid (X ⊗ Y) u ≫ (𝟙 u ⊗ₘ braid X Y)) =
    (braidNat (braid X Y) (𝟙 u)).hom := by
  have hu : whiskerLeftEquivUnit u (syllepsis Y X).symm = (whiskerLeftEquivCounit u (syllepsis Y X)).symm := by
    rw [← Iso.symm_symm_eq (whiskerLeftEquivUnit u (syllepsis Y X).symm), ← whiskerLeftEquivCounit_symm_eq, Iso.symm_symm_eq]
  rw [braidNat_braid_eq_vmate_snd u X Y, vmate_hom, hu, Iso.symm_hom]
  bicategory

/-- (TS-Lᵐ) **The triangle slide with `u` in the SECOND slot, insertion on the right**: on `(b_{X,Y} ⊗ u) ⊙ b_{Y⊗X,u}`, insert `(b_{Y,X} ⊗ u) ⊙ (b_{X,Y} ⊗ u)`
after `b_{X,Y} ⊗ u` by `(ν_{Y,X} ⊗ u)⁻¹`, slide the new `b_{X,Y} ⊗ u` across `u` by `b_{(b_{X,Y}, U_u)}` itself, kill `(b_{X,Y} ⊗ u) ⊙ (b_{Y,X} ⊗ u)` by
`ν_{X,Y} ⊗ u`: the result is the single slide `b_{(b_{X,Y}, U_u)}`. Both syllepses sit on the `− ⊗ u` side: the right triangle of
`b_{Y,X} ⊗ u ⊣ b_{X,Y} ⊗ u` (the kit's `syllepsis_symmetry_counit_form_right X Y u`) after one interchange. The mirror of CR's `triangleSlide_left`. -/
theorem triangleSlide_left_mirror (u X Y : B) :
    𝟙 ((braid X Y ⊗ₘ 𝟙 u) ≫ braid (Y ⊗ X) u) ⊗≫
      (braid X Y ⊗ₘ 𝟙 u) ◁ ((whiskerRightEquivCounit (syllepsis Y X) u).inv ▷ braid (Y ⊗ X) u) ⊗≫
      ((braid X Y ⊗ₘ 𝟙 u) ≫ (braid Y X ⊗ₘ 𝟙 u)) ◁ (braidNat (braid X Y) (𝟙 u)).hom ⊗≫
      (whiskerRightEquivCounit (syllepsis X Y) u).hom ▷ (braid (X ⊗ Y) u ≫ (𝟙 u ⊗ₘ braid X Y)) ⊗≫
      𝟙 (braid (X ⊗ Y) u ≫ (𝟙 u ⊗ₘ braid X Y)) =
    (braidNat (braid X Y) (𝟙 u)).hom := by
  -- the right triangle of `u ⊗ b_{Y,X} ⊣ u ⊗ b_{X,Y}`, from the kit's counit form of the symmetry axiom
  have tri : (braid X Y ⊗ₘ 𝟙 u) ◁ (whiskerRightEquivCounit (syllepsis Y X) u).inv ≫
        (α_ (braid X Y ⊗ₘ 𝟙 u) (braid Y X ⊗ₘ 𝟙 u) (braid X Y ⊗ₘ 𝟙 u)).inv ≫
        (whiskerRightEquivCounit (syllepsis X Y) u).hom ▷ (braid X Y ⊗ₘ 𝟙 u) =
      (ρ_ (braid X Y ⊗ₘ 𝟙 u)).hom ≫ (λ_ (braid X Y ⊗ₘ 𝟙 u)).inv := by
    have h := syllepsis_symmetry_counit_form_right X Y u
    rw [← cancel_mono (λ_ (braid X Y ⊗ₘ 𝟙 u)).hom]
    simp only [Category.assoc, h, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id, Category.comp_id]
  calc _ = 𝟙 ((braid X Y ⊗ₘ 𝟙 u) ≫ braid (Y ⊗ X) u) ⊗≫
          ((braid X Y ⊗ₘ 𝟙 u) ◁ (whiskerRightEquivCounit (syllepsis Y X) u).inv) ▷ braid (Y ⊗ X) u ⊗≫
          (((braid X Y ⊗ₘ 𝟙 u) ≫ (braid Y X ⊗ₘ 𝟙 u)) ◁ (braidNat (braid X Y) (𝟙 u)).hom ≫
            (whiskerRightEquivCounit (syllepsis X Y) u).hom ▷ (braid (X ⊗ Y) u ≫ (𝟙 u ⊗ₘ braid X Y))) ⊗≫
          𝟙 (braid (X ⊗ Y) u ≫ (𝟙 u ⊗ₘ braid X Y)) := by
        bicategory
    -- the kill passes the slide
    _ = 𝟙 ((braid X Y ⊗ₘ 𝟙 u) ≫ braid (Y ⊗ X) u) ⊗≫
          ((braid X Y ⊗ₘ 𝟙 u) ◁ (whiskerRightEquivCounit (syllepsis Y X) u).inv) ▷ braid (Y ⊗ X) u ⊗≫
          ((whiskerRightEquivCounit (syllepsis X Y) u).hom ▷ ((braid X Y ⊗ₘ 𝟙 u) ≫ braid (Y ⊗ X) u) ≫
            𝟙 ((X ⊗ Y) ⊗ u) ◁ (braidNat (braid X Y) (𝟙 u)).hom) ⊗≫
          𝟙 (braid (X ⊗ Y) u ≫ (𝟙 u ⊗ₘ braid X Y)) := by
        rw [whisker_exchange (whiskerRightEquivCounit (syllepsis X Y) u).hom (braidNat (braid X Y) (𝟙 u)).hom]
    _ = 𝟙 ((braid X Y ⊗ₘ 𝟙 u) ≫ braid (Y ⊗ X) u) ⊗≫
          ((braid X Y ⊗ₘ 𝟙 u) ◁ (whiskerRightEquivCounit (syllepsis Y X) u).inv ≫
              (α_ (braid X Y ⊗ₘ 𝟙 u) (braid Y X ⊗ₘ 𝟙 u) (braid X Y ⊗ₘ 𝟙 u)).inv ≫
              (whiskerRightEquivCounit (syllepsis X Y) u).hom ▷ (braid X Y ⊗ₘ 𝟙 u)) ▷ braid (Y ⊗ X) u ⊗≫
          (braidNat (braid X Y) (𝟙 u)).hom ⊗≫
          𝟙 (braid (X ⊗ Y) u ≫ (𝟙 u ⊗ₘ braid X Y)) := by
        bicategory
    _ = _ := by
        rw [tri]
        bicategory

end TriangleSlide

end BraidedMonoidalBicategory

end Cattrace
