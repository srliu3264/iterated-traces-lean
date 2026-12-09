import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3FBv
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.FullMateVarCommute

/-!
# Region 6f₃FBp of the MIRROR mate identity: the pentagon variation `pentVar₄` with its two units re-inserted is `pentRev⁻¹` (brick FBᵐ, sub-brick FB-Pᵐ)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18). In the mirror's `blockBraidHalfLToWordL R' S S' R` the node-F
word `WordL'` is reached from `HalfL'` by `(pentVar₄ R' S' R S)⁻¹` (the pentagon variation: `a•_{R',Zᵐ,S} ≅ (R' ⊗ a_{S',R,S}) ⊙ a•_{R',S',R⊗S} ⊙ a•_{R'⊗S',R,S} ⊙ (a_{R',S',R} ⊗ S)`)
and the two `₃₃` openings; in brick FBᵐ its inverse (closing `WordL'` back to `HalfL'`) is followed by KillLᵐ's re-insertion of the unit `(R' ⊗ a_{S',R,S}) ⊙ (R' ⊗ a•_{S',R,S})`
and slide_Zᵐ's re-insertion of `(a•_{R',S',R} ⊗ S) ⊙ (a_{R',S',R} ⊗ S)`. The landed `pentVar₄_eq_var_pentRev_inv` (BraidingUnitAgreeWeak/FullMateVarCommute) writes
`pentVar₄` as `(pentRev)⁻¹` dressed by exactly these two units (`varTgtLast`/`varTgtFirst`); the re-insertions undo the dressing (SU2's generic `varTgtLast_unit_cancel`,
Region6f3FBv, and its `varTgtFirst` twin proved here), leaving `(pentRev X Y Z W)⁻¹` on the middle pair with the letters `X ⊗ a_{Y,Z,W}`, `a_{X,Y,Z} ⊗ W` untouched —
the middle frame cell of `cyclicShiftMirrorFPartFrame`.

* `varTgtFirst_counit_cancel` (generic): `(varTgtFirst ε θ).hom ≫ λ⁻¹ ≫ ε⁻¹ ▷ G' = e' ◁ θ.hom ≫ α⁻¹` — the twin of SU2's `varTgtLast_unit_cancel` on the other side;
* `pentVar₄_units_eq_pentRev_inv` (generic, `MonoidalBicategoryWeak`): `pentVar₄ X Y Z W` followed by the re-insertion of `η_{X⊗a_{Y,Z,W}}` in front and of
  `ε•_{a_{X,Y,Z}⊗W}` behind is `(X ⊗ a_{Y,Z,W}) ◁ (pentRev X Y Z W)⁻¹ ▷ (a_{X,Y,Z} ⊗ W)` up to the associators.
-/

universe w v u
open CategoryTheory Bicategory

namespace Cattrace.BraidedMonoidalBicategory

section Generic
variable {C : Type u} [Bicategory.{w, v} C]

/-- `varTgtFirst ε θ` followed by the re-insertion of its counit `ε` is `e' ◁ θ ; α⁻¹` (the `ε ; ε⁻¹` pair cancels) — the twin of SU2's
`varTgtLast_unit_cancel` on the other side. -/
@[reassoc]
theorem varTgtFirst_counit_cancel {X Y W : C} {e : X ⟶ Y} {e' : Y ⟶ X} (ε : e' ≫ e ≅ 𝟙 Y) {F : X ⟶ W} {G' : Y ⟶ W}
    (θ : F ≅ e ≫ G') :
    (varTgtFirst ε θ).hom ≫ (λ_ G').inv ≫ ε.inv ▷ G' = e' ◁ θ.hom ≫ (α_ e' e G').inv := by
  simp only [varTgtFirst, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    Iso.hom_inv_id_assoc, hom_inv_whiskerRight, Category.comp_id]

end Generic

section Pentagon
open MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `pentVar₄ X Y Z W` followed by the re-insertion of `ε•_{a_{X,Y,Z}⊗W}` (the right-whiskered unit `(a• ⊗ W) ⊙ (a ⊗ W)`) behind and of `η_{X⊗a_{Y,Z,W}}`
(the left-whiskered unit `(X ⊗ a) ⊙ (X ⊗ a•)`) in front is `(X ⊗ a_{Y,Z,W}) ◁ (pentRev X Y Z W)⁻¹ ▷ (a_{X,Y,Z} ⊗ W)` — the two dressings of
`pentVar₄_eq_var_pentRev_inv` undone. -/
theorem pentVar₄_units_eq_pentRev_inv (X Y Z W : B) :
    (pentVar₄ X Y Z W).hom ≫ (ρ_ (assocInv X (Y ⊗ Z) W)).inv ≫
        assocInv X (Y ⊗ Z) W ◁ (whiskerRightEquivCounit (assocCounit X Y Z) W).inv ≫
        (λ_ (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W))).inv ≫
        (whiskerLeftEquivUnit X (assocUnit Y Z W)).hom ▷ (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) =
      𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) ⊗≫
        (𝟙 X ⊗ₘ assoc Y Z W) ◁ ((pentRev X Y Z W).inv ▷ (assoc X Y Z ⊗ₘ 𝟙 W)) ⊗≫
        𝟙 (((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W)) ≫ assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) := by
  have hL := varTgtLast_unit_cancel (whiskerRightEquivCounit (assocCounit X Y Z) W).symm
    (varTgtFirst (whiskerLeftEquivUnit X (assocUnit Y Z W)).symm (pentRev X Y Z W).symm)
  have hF := varTgtFirst_counit_cancel (whiskerLeftEquivUnit X (assocUnit Y Z W)).symm (pentRev X Y Z W).symm
  simp only [Iso.symm_hom, Iso.symm_inv] at hL hF
  rw [pentVar₄_eq_var_pentRev_inv]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc]
  rw [reassoc_of% hL]
  calc _ = 𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) ⊗≫
        ((varTgtFirst (whiskerLeftEquivUnit X (assocUnit Y Z W)).symm (pentRev X Y Z W).symm).hom ≫
            (λ_ (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W))).inv ≫
            (whiskerLeftEquivUnit X (assocUnit Y Z W)).hom ▷ (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W))) ▷ (assoc X Y Z ⊗ₘ 𝟙 W) ⊗≫
        𝟙 (((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W)) ≫ assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) := by
        bicategory
    _ = _ := by
        rw [hF]
        bicategory

end Pentagon

end Cattrace.BraidedMonoidalBicategory
