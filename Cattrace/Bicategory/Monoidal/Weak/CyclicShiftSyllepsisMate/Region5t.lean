import Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitForms
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotComp
import Cattrace.Bicategory.VerticalMate

/-!
# Region 5t of the lower mate identity: the triangle-slide brick TS (generic)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (the mate identity `cyclicShiftBraid_swap_eq_vmate`,
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate`; design `lean/.sandbox/G1/direct_plans/CS/DESIGN57.md` §7; G1 hand CR,
2026-11-17). Generic in the objects `u X Y` of a symmetric monoidal bicategory in the fully weak sense; no cyclic-shift cell is used.

**The pattern.** Three of the six block syllepses of the mate side `M` of the identity are "insert `ν⁻¹`, slide one half across the moving
strand `u`, kill the other half against a crossing already present": `(u ⊗ b_{X,Y}) ⊙ b_{u,Y⊗X}` → insert `(b_{Y,X} ⊗ u) ⊙ (b_{X,Y} ⊗ u)` by
`ν_{Y,X}⁻¹ ⊗ u` → slide `b_{Y,X}` across `u` by `b_{(U_u, b_{Y,X})}⁻¹` → kill `(u ⊗ b_{X,Y}) ⊙ (u ⊗ b_{Y,X})` by `u ⊗ ν_{X,Y}`. Such a pattern
equals ONE slide, the naturality cell `b_{(U_u, b_{X,Y})}` itself (the design's TS): it is the statement that the braiding's naturality cell
at the adjoint inverse `b_{X,Y}` of `b_{Y,X}` is the vertical mate of the cell at `b_{Y,X}` along the whiskered adjoint equivalences
`u ⊗ b_{Y,X} ⊣ u ⊗ b_{X,Y}` (counit `u ⊗ ν_{X,Y}`) and `b_{Y,X} ⊗ u ⊣ b_{X,Y} ⊗ u` (unit `ν_{Y,X}⁻¹ ⊗ u`) — the landed `braidNat_inv_eq_vmate`
(`Cattrace.Bicategory.Monoidal.BraidNatMate`), whose binder is the quasistrict `BraidedMonoidalBicategoryHexStruct`; the fully weak twins are
proved here with the weak composite-splitting `braidNat_tensorLeftComp_hom` (`Weak.ThreeBlockCells.BraidNatSlotComp`) in place of
`braidNat_split'`:

* `braidNat_counit_paste_weak`: `b_{(U_Z, e')}` pasted with `b_{(U_Z, e)}` and closed by the whiskered counit `(e' ⊗ U_Z) ⊙ (e ⊗ U_Z) ≅ U` is the
  whiskered counit `(U_Z ⊗ e') ⊙ (U_Z ⊗ e) ≅ U` (`braidNat_natural` at `εe`, `braidNat_tensorLeftComp_hom`, `braidNat_id_id_hom`).
* `braidNat_inv_eq_vmate_weak`: `braidNat (𝟙 Z) e' = vmate (whiskerLeftEquivCounit Z εe) (whiskerRightEquivUnit ηe Z) (braidNat (𝟙 Z) e)` for an
  adjoint equivalence `e ⊣ e'` with the left triangle identity (`eq_vmate_of_whiskerRight`).
* `braidNat_braid_eq_vmate u X Y`: the instance at `e = b_{Y,X}`, `e' = b_{X,Y}`, unit `ν_{Y,X}⁻¹`, counit `ν_{X,Y}`; the triangle identity is Stay's
  symmetry axiom, `syllepsis_left_triangle_explicit Y X` (`Weak.SyllepsisCounitForms`, from module A's `syllepsis_left_triangle`). Binder
  `SymmetricMonoidalBicategoryWeak` from here on.
* (TS-R) `triangleSlide_right`: the pattern in hom form — insertion on the right of the sliding crossing (`− ⊗ u`), kill on the left
  (`u ⊗ −`) — equals `(braidNat (𝟙 u) (braid X Y)).hom`: `vmate_hom` and the `⊗≫`-glue. Instances in the design: TS-R at `(S, W, S')` for
  KitR's `(ν_{S',W} ⊗ S)⁻¹`, R6, R7 (Region6a).
* (TS-L) `triangleSlide_left`: insertion on the left (`u ⊗ ν_{Y,X}⁻¹` after `u ⊗ b_{X,Y}`), slide by `b_{(U_u, b_{X,Y})}` itself, kill on
  the left (`u ⊗ ν_{X,Y}`) — equals `(braidNat (𝟙 u) (braid X Y)).hom`. Here both syllepses sit on the `u ⊗ −` side: the identity is the right
  triangle of `u ⊗ b_{Y,X} ⊣ u ⊗ b_{X,Y}` (the kit's `syllepsis_symmetry_counit_form u X Y`, D5) after one interchange of the kill with the
  slide. Instance: TS-L at `(S, Z, R')` for L5⁻¹, L4⁻¹, KitL's `S ⊗ ν_{Z,R'}` (Region6b).

No axiom beyond the pseudonaturality of `b` and Stay's symmetry axiom (through the landed kit); the glue is `bicategory`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section MateWeak

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- **The counit compatibility of the braiding's squares at an adjoint pair, fully weak**: `b_{(U_Z, e')}` pasted with `b_{(U_Z, e)}` and
closed by the whiskered counit `(e' ⊗ U_Z) ⊙ (e ⊗ U_Z) ≅ U` is the whiskered counit `(U_Z ⊗ e') ⊙ (U_Z ⊗ e) ≅ U`. The weak twin of
`braidNat_counit_paste` (`Cattrace.Bicategory.Monoidal.BraidNatMate`, quasistrict binder): the naturality of `b` at `εe` (`braidNat_natural`),
the composite split through the tensorators (`braidNat_tensorLeftComp_hom`) and `braidNat_id_id_hom`. -/
theorem braidNat_counit_paste_weak (Z : B) {Y Y' : B} {e : Y ⟶ Y'} {e' : Y' ⟶ Y} (εe : e' ≫ e ≅ 𝟙 Y') :
    (squarePaste (braidNat (𝟙 Z) e') (braidNat (𝟙 Z) e)).hom ≫ braid Z Y' ◁ (whiskerRightEquivCounit εe Z).hom =
      (whiskerLeftEquivCounit Z εe).hom ▷ braid Z Y' ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
  have h2 := braidNat_natural (𝟙 (𝟙 Z)) εe.hom
  rw [braidNat_tensorLeftComp_hom] at h2
  have h4 := braidNat_id_id_hom Z Y'
  simp only [whiskerLeftEquivCounit, whiskerRightEquivCounit, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  simp only [Category.assoc] at h2
  rw [← cancel_epi ((tensorLeftComp Z e' e).inv ▷ braid Z Y')]
  rw [← reassoc_of% h2, h4]
  simp only [Category.assoc, inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom, Category.comp_id]

/-- **The braiding's square at an adjoint inverse is the vertical mate of the square at the 1-cell, fully weak**: for an adjoint
equivalence `e ⊣ e'` (unit `ηe`, counit `εe`, left triangle `tri`), `b_{(U_Z, e')} = vmate (U_Z ⊗ εe) (ηe ⊗ U_Z) b_{(U_Z, e)}`. The weak twin of
`braidNat_inv_eq_vmate` (`eq_vmate_of_whiskerRight` with `braidNat_counit_paste_weak`). -/
theorem braidNat_inv_eq_vmate_weak (Z : B) {Y Y' : B} {e : Y ⟶ Y'} {e' : Y' ⟶ Y} (ηe : 𝟙 Y ≅ e ≫ e')
    (εe : e' ≫ e ≅ 𝟙 Y') (tri : ηe.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ εe.hom = (λ_ e).hom ≫ (ρ_ e).inv) :
    braidNat (𝟙 Z) e' =
      vmate (whiskerLeftEquivCounit Z εe) (whiskerRightEquivUnit ηe Z) (braidNat (𝟙 Z) e) := by
  apply eq_vmate_of_whiskerRight (whiskerLeftEquivCounit Z εe) (whiskerRightEquivUnit ηe Z)
    (whiskerRightEquivCounit εe Z)
  · exact (adjOfTriangle (whiskerRightEquivUnit ηe Z) (whiskerRightEquivCounit εe Z)
      (whiskerRightEquiv_left_triangle ηe εe tri Z)).right_triangle
  · have H := braidNat_counit_paste_weak Z εe
    rw [squarePaste_hom] at H
    simp only [Category.assoc] at H
    rw [← cancel_epi ((α_ _ _ _).hom ≫ (𝟙 Z ⊗ₘ e') ◁ (braidNat (𝟙 Z) e).hom ≫ (α_ _ _ _).inv)]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc]
    exact H

end MateWeak

section TriangleSlide

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **The braiding's square at `b_{X,Y}` is the vertical mate of its square at `b_{Y,X}`** along the syllepsis equivalences
`u ⊗ b_{Y,X} ⊣ u ⊗ b_{X,Y}` (counit `u ⊗ ν_{X,Y}`) and `b_{Y,X} ⊗ u ⊣ b_{X,Y} ⊗ u` (unit `ν_{Y,X}⁻¹ ⊗ u`): `braidNat_inv_eq_vmate_weak` at
`e = b_{Y,X}`, `e' = b_{X,Y}`, whose triangle identity is Stay's symmetry axiom in the kit's explicit form, `syllepsis_left_triangle_explicit Y X`. -/
theorem braidNat_braid_eq_vmate (u X Y : B) :
    braidNat (𝟙 u) (braid X Y) =
      vmate (whiskerLeftEquivCounit u (syllepsis X Y)) (whiskerRightEquivUnit (syllepsis Y X).symm u)
        (braidNat (𝟙 u) (braid Y X)) :=
  braidNat_inv_eq_vmate_weak u (syllepsis Y X).symm (syllepsis X Y) (syllepsis_left_triangle_explicit Y X)

/-- (TS-R) **The triangle slide, insertion on the right**: on `(u ⊗ b_{X,Y}) ⊙ b_{u,Y⊗X}`, insert `(b_{Y,X} ⊗ u) ⊙ (b_{X,Y} ⊗ u)` by
`(ν_{Y,X} ⊗ u)⁻¹` (`whiskerRightEquivCounit (syllepsis Y X) u`, inverted), slide `b_{Y,X}` across `u` by `b_{(U_u, b_{Y,X})}⁻¹`, kill
`(u ⊗ b_{X,Y}) ⊙ (u ⊗ b_{Y,X})` by `u ⊗ ν_{X,Y}` (`whiskerLeftEquivCounit u (syllepsis X Y)`): the result is the single slide
`b_{(U_u, b_{X,Y})}`. `braidNat_braid_eq_vmate` read through `vmate_hom`; `⊗≫` for the unitors and associators of `B`. -/
theorem triangleSlide_right (u X Y : B) :
    𝟙 ((𝟙 u ⊗ₘ braid X Y) ≫ braid u (Y ⊗ X)) ⊗≫
      ((𝟙 u ⊗ₘ braid X Y) ≫ braid u (Y ⊗ X)) ◁ (whiskerRightEquivCounit (syllepsis Y X) u).inv ⊗≫
      (𝟙 u ⊗ₘ braid X Y) ◁ ((braidNat (𝟙 u) (braid Y X)).inv ▷ (braid X Y ⊗ₘ 𝟙 u)) ⊗≫
      (whiskerLeftEquivCounit u (syllepsis X Y)).hom ▷ (braid u (X ⊗ Y) ≫ (braid X Y ⊗ₘ 𝟙 u)) ⊗≫
      𝟙 (braid u (X ⊗ Y) ≫ (braid X Y ⊗ₘ 𝟙 u)) =
    (braidNat (𝟙 u) (braid X Y)).hom := by
  rw [braidNat_braid_eq_vmate u X Y, vmate_hom, whiskerRightEquivUnit_symm_eq, Iso.symm_hom]
  bicategory

/-- (TS-L) **The triangle slide, insertion on the left**: on `(u ⊗ b_{X,Y}) ⊙ b_{u,Y⊗X}`, insert `(u ⊗ b_{Y,X}) ⊙ (u ⊗ b_{X,Y})` after
`u ⊗ b_{X,Y}` by `(u ⊗ ν_{Y,X})⁻¹`, slide the new `u ⊗ b_{X,Y}` across `u` by `b_{(U_u, b_{X,Y})}`, kill `(u ⊗ b_{X,Y}) ⊙ (u ⊗ b_{Y,X})` by
`u ⊗ ν_{X,Y}`: the result is the single slide `b_{(U_u, b_{X,Y})}`. Both syllepses sit on the `u ⊗ −` side, so this is the right triangle of
`u ⊗ b_{Y,X} ⊣ u ⊗ b_{X,Y}` — Stay's symmetry axiom in the kit's counit form `syllepsis_symmetry_counit_form u X Y` — after one interchange
(`whisker_exchange`) of the kill with the slide. -/
theorem triangleSlide_left (u X Y : B) :
    𝟙 ((𝟙 u ⊗ₘ braid X Y) ≫ braid u (Y ⊗ X)) ⊗≫
      (𝟙 u ⊗ₘ braid X Y) ◁ ((whiskerLeftEquivCounit u (syllepsis Y X)).inv ▷ braid u (Y ⊗ X)) ⊗≫
      ((𝟙 u ⊗ₘ braid X Y) ≫ (𝟙 u ⊗ₘ braid Y X)) ◁ (braidNat (𝟙 u) (braid X Y)).hom ⊗≫
      (whiskerLeftEquivCounit u (syllepsis X Y)).hom ▷ (braid u (X ⊗ Y) ≫ (braid X Y ⊗ₘ 𝟙 u)) ⊗≫
      𝟙 (braid u (X ⊗ Y) ≫ (braid X Y ⊗ₘ 𝟙 u)) =
    (braidNat (𝟙 u) (braid X Y)).hom := by
  -- the right triangle of `u ⊗ b_{Y,X} ⊣ u ⊗ b_{X,Y}`, from the kit's counit form of the symmetry axiom
  have tri : (𝟙 u ⊗ₘ braid X Y) ◁ (whiskerLeftEquivCounit u (syllepsis Y X)).inv ≫
        (α_ (𝟙 u ⊗ₘ braid X Y) (𝟙 u ⊗ₘ braid Y X) (𝟙 u ⊗ₘ braid X Y)).inv ≫
        (whiskerLeftEquivCounit u (syllepsis X Y)).hom ▷ (𝟙 u ⊗ₘ braid X Y) =
      (ρ_ (𝟙 u ⊗ₘ braid X Y)).hom ≫ (λ_ (𝟙 u ⊗ₘ braid X Y)).inv := by
    have h := syllepsis_symmetry_counit_form u X Y
    rw [← cancel_mono (λ_ (𝟙 u ⊗ₘ braid X Y)).hom]
    simp only [Category.assoc, h, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id, Category.comp_id]
  calc _ = 𝟙 ((𝟙 u ⊗ₘ braid X Y) ≫ braid u (Y ⊗ X)) ⊗≫
          ((𝟙 u ⊗ₘ braid X Y) ◁ (whiskerLeftEquivCounit u (syllepsis Y X)).inv) ▷ braid u (Y ⊗ X) ⊗≫
          (((𝟙 u ⊗ₘ braid X Y) ≫ (𝟙 u ⊗ₘ braid Y X)) ◁ (braidNat (𝟙 u) (braid X Y)).hom ≫
            (whiskerLeftEquivCounit u (syllepsis X Y)).hom ▷ (braid u (X ⊗ Y) ≫ (braid X Y ⊗ₘ 𝟙 u))) ⊗≫
          𝟙 (braid u (X ⊗ Y) ≫ (braid X Y ⊗ₘ 𝟙 u)) := by
        bicategory
    -- the kill passes the slide
    _ = 𝟙 ((𝟙 u ⊗ₘ braid X Y) ≫ braid u (Y ⊗ X)) ⊗≫
          ((𝟙 u ⊗ₘ braid X Y) ◁ (whiskerLeftEquivCounit u (syllepsis Y X)).inv) ▷ braid u (Y ⊗ X) ⊗≫
          ((whiskerLeftEquivCounit u (syllepsis X Y)).hom ▷ ((𝟙 u ⊗ₘ braid X Y) ≫ braid u (Y ⊗ X)) ≫
            𝟙 (u ⊗ (X ⊗ Y)) ◁ (braidNat (𝟙 u) (braid X Y)).hom) ⊗≫
          𝟙 (braid u (X ⊗ Y) ≫ (braid X Y ⊗ₘ 𝟙 u)) := by
        rw [whisker_exchange (whiskerLeftEquivCounit u (syllepsis X Y)).hom (braidNat (𝟙 u) (braid X Y)).hom]
    _ = 𝟙 ((𝟙 u ⊗ₘ braid X Y) ≫ braid u (Y ⊗ X)) ⊗≫
          ((𝟙 u ⊗ₘ braid X Y) ◁ (whiskerLeftEquivCounit u (syllepsis Y X)).inv ≫
              (α_ (𝟙 u ⊗ₘ braid X Y) (𝟙 u ⊗ₘ braid Y X) (𝟙 u ⊗ₘ braid X Y)).inv ≫
              (whiskerLeftEquivCounit u (syllepsis X Y)).hom ▷ (𝟙 u ⊗ₘ braid X Y)) ▷ braid u (Y ⊗ X) ⊗≫
          (braidNat (𝟙 u) (braid X Y)).hom ⊗≫
          𝟙 (braid u (X ⊗ Y) ≫ (braid X Y ⊗ₘ 𝟙 u)) := by
        bicategory
    _ = _ := by
        rw [tri]
        bicategory

end TriangleSlide

end BraidedMonoidalBicategory

end Cattrace
