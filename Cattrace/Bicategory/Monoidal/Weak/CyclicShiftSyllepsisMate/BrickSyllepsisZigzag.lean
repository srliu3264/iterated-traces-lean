import Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitForms
import Cattrace.Bicategory.Monoidal.BraidNatMate

/-!
# BRK-KK (ZIG): the syllepsis zigzag (equalities of isomorphisms)

Brick for Stage 3 of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand LA, 2026-11-18; CS's DESIGN57.md §7.6.P0 M-part "ZIG"). On a crossing
`R×S` the un-kill `U(S,R)` inserting `S×R · R×S` right AFTER it, followed by the kill `K(R,S)` of the ORIGINAL `R×S` with the new `S×R`, is the identity
(the new `R×S` survives): in Lean, `b_{R,S} ◁ ν⁻¹_{S,R} ; a⁻¹ ; ν_{R,S} ▷ b_{R,S} = r ; l⁻¹`, the inverse-zigzag form of the left triangle identity of the
syllepsis as an adjoint equivalence `b_{R,S} ⊣ b_{S,R}` (unit `ν⁻¹_{R,S}`, counit `ν_{S,R}`), which is Stay's symmetry axiom (`syllepsis_left_triangle_explicit`,
`Weak/SyllepsisCounitForms`, from `syllepsis_symmetry`). Stated as equalities of isomorphisms `b ≅ b` with `Iso.refl`, so that `.hom` and `.inv` give both
readings (un-kill then kill; its inverse). Six instances, generic in opaque letters:

* `syllepsis_zigzag_after_eq_refl R S`: bare, the un-kill AFTER the crossing (CS's ZIG); `syllepsis_zigzag_before_eq_refl R S`: the un-kill `U(R,S)` BEFORE
  the crossing, the kill `K(S,R)` of the new `S×R` with the original `R×S` (the left triangle itself);
* the same two under `W ⊗ −` with the landed whiskered kill cells `whiskerLeftEquivCounit W (syllepsis _ _)` (`…_whiskerLeft_eq_refl W R S`), and under
  `− ⊗ W` with `whiskerRightEquivCounit (syllepsis _ _) W` (`…_whiskerRight_eq_refl R S W`) — the forms in which the kills of the chains occur
  (`syllepsisHexRStrandsW`/`…WR` are `compCounit₂` of these).

Proof: `Iso.ext`, `bicategoricalIsoComp`/`whiskerLeftIso_hom`/`whiskerRightIso_hom`, then `zigzag_inv_of_left_triangle` (BraidNatMate) on
the triangle `syllepsis_left_triangle_explicit R S` (bare, "after"), `syllepsis_left_triangle_explicit` itself ("before"); for the whiskered forms the
triangles `whiskerLeftEquiv_left_triangle`/`whiskerRightEquiv_left_triangle` (SlotUnitForms/Syllepsis) in their counit-only reading
`syllepsis_symmetry_counit_form`/`…_right` (Weak/SyllepsisCounitForms); `bicategory` for the unitors. Binder `[SymmetricMonoidalBicategoryWeak B]`
(the symmetry axiom is the content).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **ZIG, bare, un-kill after.** `b_{R,S} ◁ ν⁻¹_{S,R}` then `ν_{R,S} ▷ b_{R,S}` is the identity of `b_{R,S}`. -/
theorem syllepsis_zigzag_after_eq_refl (R S : B) :
    (Iso.refl _ ≪⊗≫ whiskerLeftIso (braid R S) (syllepsis S R).symm ≪⊗≫ whiskerRightIso (syllepsis R S) (braid R S) ≪⊗≫ Iso.refl _ :
      braid R S ≅ braid R S) = Iso.refl (braid R S) := by
  ext
  have h := zigzag_inv_of_left_triangle (syllepsis R S).symm (syllepsis S R) (syllepsis_left_triangle_explicit R S)
  simp only [Iso.symm_inv] at h
  calc _ = 𝟙 _ ⊗≫ (braid R S ◁ (syllepsis S R).inv ≫ (α_ _ _ _).inv ≫ (syllepsis R S).hom ▷ braid R S) ⊗≫ 𝟙 _ := by
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
        bicategory
    _ = _ := by rw [h]; simp only [Iso.refl_hom]; bicategory

/-- **ZIG, bare, un-kill before.** `ν⁻¹_{R,S} ▷ b_{R,S}` then `b_{R,S} ◁ ν_{S,R}` is the identity of `b_{R,S}` (the left triangle). -/
theorem syllepsis_zigzag_before_eq_refl (R S : B) :
    (Iso.refl _ ≪⊗≫ whiskerRightIso (syllepsis R S).symm (braid R S) ≪⊗≫ whiskerLeftIso (braid R S) (syllepsis S R) ≪⊗≫ Iso.refl _ :
      braid R S ≅ braid R S) = Iso.refl (braid R S) := by
  ext
  have h := syllepsis_left_triangle_explicit R S
  calc _ = 𝟙 _ ⊗≫ ((syllepsis R S).inv ▷ braid R S ≫ (α_ _ _ _).hom ≫ braid R S ◁ (syllepsis S R).hom) ⊗≫ 𝟙 _ := by
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
        bicategory
    _ = _ := by rw [h]; simp only [Iso.refl_hom]; bicategory

/-- **ZIG under `W ⊗ −`, un-kill after**, with the whiskered kills `whiskerLeftEquivCounit W (syllepsis _ _)`. -/
theorem syllepsis_zigzag_after_whiskerLeft_eq_refl (W R S : B) :
    (Iso.refl _ ≪⊗≫ whiskerLeftIso (𝟙 W ⊗ₘ braid R S) (whiskerLeftEquivCounit W (syllepsis S R)).symm ≪⊗≫
        whiskerRightIso (whiskerLeftEquivCounit W (syllepsis R S)) (𝟙 W ⊗ₘ braid R S) ≪⊗≫ Iso.refl _ :
      𝟙 W ⊗ₘ braid R S ≅ 𝟙 W ⊗ₘ braid R S) = Iso.refl (𝟙 W ⊗ₘ braid R S) := by
  ext
  have tri := whiskerLeftEquiv_left_triangle W (syllepsis R S).symm (syllepsis S R) (syllepsis_left_triangle_explicit R S)
  have hu : whiskerLeftEquivUnit W (syllepsis R S).symm = (whiskerLeftEquivCounit W (syllepsis R S)).symm := by
    rw [← Iso.symm_symm_eq (whiskerLeftEquivUnit W (syllepsis R S).symm), ← whiskerLeftEquivCounit_symm_eq, Iso.symm_symm_eq]
  rw [hu] at tri
  have h := zigzag_inv_of_left_triangle (whiskerLeftEquivCounit W (syllepsis R S)).symm (whiskerLeftEquivCounit W (syllepsis S R)) tri
  simp only [Iso.symm_inv] at h
  calc _ = 𝟙 _ ⊗≫ ((𝟙 W ⊗ₘ braid R S) ◁ (whiskerLeftEquivCounit W (syllepsis S R)).inv ≫ (α_ _ _ _).inv ≫
          (whiskerLeftEquivCounit W (syllepsis R S)).hom ▷ (𝟙 W ⊗ₘ braid R S)) ⊗≫ 𝟙 _ := by
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
        bicategory
    _ = _ := by rw [h]; simp only [Iso.refl_hom]; bicategory

/-- **ZIG under `W ⊗ −`, un-kill before.** -/
theorem syllepsis_zigzag_before_whiskerLeft_eq_refl (W R S : B) :
    (Iso.refl _ ≪⊗≫ whiskerRightIso (whiskerLeftEquivCounit W (syllepsis R S)).symm (𝟙 W ⊗ₘ braid R S) ≪⊗≫
        whiskerLeftIso (𝟙 W ⊗ₘ braid R S) (whiskerLeftEquivCounit W (syllepsis S R)) ≪⊗≫ Iso.refl _ :
      𝟙 W ⊗ₘ braid R S ≅ 𝟙 W ⊗ₘ braid R S) = Iso.refl (𝟙 W ⊗ₘ braid R S) := by
  ext
  have tri := whiskerLeftEquiv_left_triangle W (syllepsis R S).symm (syllepsis S R) (syllepsis_left_triangle_explicit R S)
  have hu : whiskerLeftEquivUnit W (syllepsis R S).symm = (whiskerLeftEquivCounit W (syllepsis R S)).symm := by
    rw [← Iso.symm_symm_eq (whiskerLeftEquivUnit W (syllepsis R S).symm), ← whiskerLeftEquivCounit_symm_eq, Iso.symm_symm_eq]
  rw [hu, Iso.symm_hom] at tri
  calc _ = 𝟙 _ ⊗≫ ((whiskerLeftEquivCounit W (syllepsis R S)).inv ▷ (𝟙 W ⊗ₘ braid R S) ≫ (α_ _ _ _).hom ≫
          (𝟙 W ⊗ₘ braid R S) ◁ (whiskerLeftEquivCounit W (syllepsis S R)).hom) ⊗≫ 𝟙 _ := by
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
        bicategory
    _ = _ := by rw [tri]; simp only [Iso.refl_hom]; bicategory

/-- **ZIG under `− ⊗ W`, un-kill after**, with the whiskered kills `whiskerRightEquivCounit (syllepsis _ _) W`. -/
theorem syllepsis_zigzag_after_whiskerRight_eq_refl (R S W : B) :
    (Iso.refl _ ≪⊗≫ whiskerLeftIso (braid R S ⊗ₘ 𝟙 W) (whiskerRightEquivCounit (syllepsis S R) W).symm ≪⊗≫
        whiskerRightIso (whiskerRightEquivCounit (syllepsis R S) W) (braid R S ⊗ₘ 𝟙 W) ≪⊗≫ Iso.refl _ :
      braid R S ⊗ₘ 𝟙 W ≅ braid R S ⊗ₘ 𝟙 W) = Iso.refl (braid R S ⊗ₘ 𝟙 W) := by
  ext
  have tri := whiskerRightEquiv_left_triangle (syllepsis R S).symm (syllepsis S R) (syllepsis_left_triangle_explicit R S) W
  have hu : whiskerRightEquivUnit (syllepsis R S).symm W = (whiskerRightEquivCounit (syllepsis R S) W).symm := by
    rw [← Iso.symm_symm_eq (whiskerRightEquivUnit (syllepsis R S).symm W), ← whiskerRightEquivCounit_symm_eq, Iso.symm_symm_eq]
  rw [hu] at tri
  have h := zigzag_inv_of_left_triangle (whiskerRightEquivCounit (syllepsis R S) W).symm (whiskerRightEquivCounit (syllepsis S R) W) tri
  simp only [Iso.symm_inv] at h
  calc _ = 𝟙 _ ⊗≫ ((braid R S ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivCounit (syllepsis S R) W).inv ≫ (α_ _ _ _).inv ≫
          (whiskerRightEquivCounit (syllepsis R S) W).hom ▷ (braid R S ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
        bicategory
    _ = _ := by rw [h]; simp only [Iso.refl_hom]; bicategory

/-- **ZIG under `− ⊗ W`, un-kill before.** -/
theorem syllepsis_zigzag_before_whiskerRight_eq_refl (R S W : B) :
    (Iso.refl _ ≪⊗≫ whiskerRightIso (whiskerRightEquivCounit (syllepsis R S) W).symm (braid R S ⊗ₘ 𝟙 W) ≪⊗≫
        whiskerLeftIso (braid R S ⊗ₘ 𝟙 W) (whiskerRightEquivCounit (syllepsis S R) W) ≪⊗≫ Iso.refl _ :
      braid R S ⊗ₘ 𝟙 W ≅ braid R S ⊗ₘ 𝟙 W) = Iso.refl (braid R S ⊗ₘ 𝟙 W) := by
  ext
  have tri := whiskerRightEquiv_left_triangle (syllepsis R S).symm (syllepsis S R) (syllepsis_left_triangle_explicit R S) W
  have hu : whiskerRightEquivUnit (syllepsis R S).symm W = (whiskerRightEquivCounit (syllepsis R S) W).symm := by
    rw [← Iso.symm_symm_eq (whiskerRightEquivUnit (syllepsis R S).symm W), ← whiskerRightEquivCounit_symm_eq, Iso.symm_symm_eq]
  rw [hu, Iso.symm_hom] at tri
  calc _ = 𝟙 _ ⊗≫ ((whiskerRightEquivCounit (syllepsis R S) W).inv ▷ (braid R S ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
          (braid R S ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivCounit (syllepsis S R) W).hom) ⊗≫ 𝟙 _ := by
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
        bicategory
    _ = _ := by rw [tri]; simp only [Iso.refl_hom]; bicategory

end BraidedMonoidalBicategory
end Cattrace
