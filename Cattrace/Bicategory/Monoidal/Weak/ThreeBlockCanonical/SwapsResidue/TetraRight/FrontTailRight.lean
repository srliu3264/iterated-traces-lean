import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.LeftTail
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.PentR0Form
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.FrontTailSlide

/-!
# The right tetrahedron T2 of (Σ), region F3: the right side of the front-tail identity

DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) of `lem_three_block_cyclic_shift_compat_weak`), part
`TetraRight/FrontTailRight` of the front-tail identity `tetraRight_front_tail` (G3 hand PX for G2's hand t2, 2026-12-02; text protocol).

After the landed tail pentagon `openingsResidue_tail_pentagon Y Y' Z Z' X X'` the right side of the front-tail identity is the left tail
`openingsResidueLeftTail Y Y' Z Z' X X'` followed by the lower tail cell. Its first three cells — R0 of `Θ_R(U, Z', Y, Y')`, the unit constraint of
`⊗` at `(Y', Y)` and the naturality of `a•` at `(U_{Y'}, U_Y, ψ)` — close the left tail:

* `whiskerLeft_counitInv_cell_cancel` (plain bicategory): a cell `P⁻¹` and its inverse `P` on the two sides of a cell that they do not touch
  cancel (one interchange);
* `tetraRightFrontTail_leftTail_slide`: the left tail, then these three cells, is the cell of the tensorators and
  `closeRebracket Z Z' X X'` on the letters `U_{Y'} ⊗ (U_Y ⊗ −)`. By K3 `pentagonInvPair_eq_counit_pentagonCell` at `(Y', Y, Z', U)` and K1
  `cyclicShiftPentR0_eq_pentagonCell_symm` (the pentagon `π(Y',Y,Z',U)` occurs in two variations, inverse to each other), the cancellation above,
  and the round trip `assocSlide_roundTrip` of `a_{Y',Y,−}`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section Generic

variable {C : Type u} [Bicategory.{w, v} C] {T₀ T₁ T₂ T₃ : C}

/-- A cell `P⁻¹` in front of a cell `Θ` that it does not touch and `P` behind it cancel: with the inverse counit `ε⁻¹` of `a'` in front and a
cell `Ψ` behind, the chain is the whiskering by `u` of `ε⁻¹ ; a' ◁ Θ ; Ψ`. -/
theorem whiskerLeft_counitInv_cell_cancel {p : T₀ ⟶ T₂} {u : T₀ ⟶ T₁} {a' : T₁ ⟶ T₂} {a : T₂ ⟶ T₁} {r r' : T₁ ⟶ T₃} {e : T₂ ⟶ T₃}
    (Pc : p ≅ u ≫ a') (ε : a' ≫ a ≅ 𝟙 T₁) (Θ : a ≫ r ⟶ e) (Ψ : a' ≫ e ⟶ r') {N : r ⟶ r'}
    (h : 𝟙 _ ⊗≫ ε.inv ▷ r ⊗≫ a' ◁ Θ ⊗≫ Ψ = N) :
    (𝟙 _ ⊗≫ u ◁ (ε.inv ▷ r) ⊗≫ Pc.inv ▷ (a ≫ r) ⊗≫ p ◁ Θ ⊗≫ Pc.hom ▷ e ⊗≫ u ◁ Ψ ⊗≫ 𝟙 _ : u ≫ r ⟶ u ≫ r') = u ◁ N := by
  subst h
  calc _ = 𝟙 _ ⊗≫ u ◁ (ε.inv ▷ r) ⊗≫ (Pc.inv ▷ (a ≫ r) ≫ p ◁ Θ) ⊗≫ Pc.hom ▷ e ⊗≫ u ◁ Ψ ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ u ◁ (ε.inv ▷ r) ⊗≫ ((u ≫ a') ◁ Θ ≫ Pc.inv ▷ e) ⊗≫ Pc.hom ▷ e ⊗≫ u ◁ Ψ ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ u ◁ (ε.inv ▷ r) ⊗≫ (u ≫ a') ◁ Θ ⊗≫ (Pc.inv ≫ Pc.hom) ▷ e ⊗≫ u ◁ Ψ ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [Iso.inv_hom_id]; bicategory

end Generic

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **Region R of the front-tail identity.** The left tail `openingsResidueLeftTail Y Y' Z Z' X X'`, then the first three cells of the lower
tail cell (R0 of `Θ_R(U, Z', Y, Y')`, `tensorIdLeft Y' Y ψ` inverted, the naturality of `a•` at `(U_{Y'}, U_Y, ψ)` inverted), is the cell
`U_{Y'} ⊗ (U_Y ⊗ (Z' ⊗ a_{Z,X',X}))`, `U_{Y'} ⊗ (U_Y ⊗ a•_{Z',Z,Ex})` ⟶ `U_{Y'} ⊗ (U_Y ⊗ ψ)` of the tensorators and `closeRebracket Z Z' X X'`,
between `U_{Y'} ⊗ a_{Y,Z',U}` and `a•_{Y',Y,Ez⊗Ex}`. -/
theorem tetraRightFrontTail_leftTail_slide (X X' Y Y' Z Z' : B) :
    (openingsResidueLeftTail Y Y' Z Z' X X').hom ⊗≫
        (cyclicShiftPentR0 ((Z ⊗ X') ⊗ X) Z' Y Y').inv ▷
          (𝟙 (Y' ⊗ Y) ⊗ₘ (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X)) ⊗≫
        ((𝟙 Y' ⊗ₘ assoc Y Z' ((Z ⊗ X') ⊗ X)) ≫ assocInv Y' Y (Z' ⊗ ((Z ⊗ X') ⊗ X))) ◁
          (tensorIdLeft Y' Y (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X)).inv ⊗≫
        (𝟙 Y' ⊗ₘ assoc Y Z' ((Z ⊗ X') ⊗ X)) ◁
          (assocInvNat (𝟙 Y') (𝟙 Y) (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X)).inv ⊗≫ 𝟙 _ =
      (𝟙 Y' ⊗ₘ assoc Y Z' ((Z ⊗ X') ⊗ X)) ◁
        (𝟙 _ ⊗≫
          ((tensorLeftComp Y' (𝟙 Y ⊗ₘ (𝟙 Z' ⊗ₘ assoc Z X' X)) (𝟙 Y ⊗ₘ assocInv Z' Z (X' ⊗ X))).hom ≫
            (tensorFun B).map₂ (𝟙 (𝟙 Y') ×ₘ (tensorLeftComp Y (𝟙 Z' ⊗ₘ assoc Z X' X) (assocInv Z' Z (X' ⊗ X))).hom) ≫
            (tensorFun B).map₂ (𝟙 (𝟙 Y') ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ (closeRebracket Z Z' X X').hom))) ▷
            assocInv Y' Y ((Z' ⊗ Z) ⊗ (X' ⊗ X)) ⊗≫ 𝟙 _ :
          (𝟙 Y' ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z' ⊗ₘ assoc Z X' X))) ≫ (𝟙 Y' ⊗ₘ (𝟙 Y ⊗ₘ assocInv Z' Z (X' ⊗ X))) ≫
              assocInv Y' Y ((Z' ⊗ Z) ⊗ (X' ⊗ X)) ⟶
            (𝟙 Y' ⊗ₘ (𝟙 Y ⊗ₘ (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X))) ≫
              assocInv Y' Y ((Z' ⊗ Z) ⊗ (X' ⊗ X))) := by
  have hr := assocSlide_roundTrip Y' Y (𝟙 Z' ⊗ₘ assoc Z X' X) (assocInv Z' Z (X' ⊗ X)) (closeRebracket Z Z' X X')
  refine Eq.trans ?_ (whiskerLeft_counitInv_cell_cancel (pentagonCell Y' Y Z' ((Z ⊗ X') ⊗ X)) (assocCounit Y' Y (Z' ⊗ ((Z ⊗ X') ⊗ X)))
    (𝟙 _ ⊗≫
        ((assocNat (𝟙 Y') (𝟙 Y) (𝟙 Z' ⊗ₘ assoc Z X' X)).inv ≫
          (tensorIdLeft Y' Y (𝟙 Z' ⊗ₘ assoc Z X' X)).hom ▷ assoc Y' Y (Z' ⊗ (Z ⊗ (X' ⊗ X)))) ▷
          ((𝟙 Y' ⊗ₘ (𝟙 Y ⊗ₘ assocInv Z' Z (X' ⊗ X))) ≫ assocInv Y' Y ((Z' ⊗ Z) ⊗ (X' ⊗ X))) ⊗≫
        (𝟙 (Y' ⊗ Y) ⊗ₘ (𝟙 Z' ⊗ₘ assoc Z X' X)) ◁
          (((assocNat (𝟙 Y') (𝟙 Y) (assocInv Z' Z (X' ⊗ X))).inv ≫
            (tensorIdLeft Y' Y (assocInv Z' Z (X' ⊗ X))).hom ▷ assoc Y' Y ((Z' ⊗ Z) ⊗ (X' ⊗ X))) ▷
            assocInv Y' Y ((Z' ⊗ Z) ⊗ (X' ⊗ X))) ⊗≫
        ((𝟙 (Y' ⊗ Y) ⊗ₘ (𝟙 Z' ⊗ₘ assoc Z X' X)) ≫ (𝟙 (Y' ⊗ Y) ⊗ₘ assocInv Z' Z (X' ⊗ X))) ◁
          (assocUnit Y' Y ((Z' ⊗ Z) ⊗ (X' ⊗ X))).inv ⊗≫
        (tensorLeftComp (Y' ⊗ Y) (𝟙 Z' ⊗ₘ assoc Z X' X) (assocInv Z' Z (X' ⊗ X))).hom ≫
          (tensorFun B).map₂ (𝟙 (𝟙 (Y' ⊗ Y)) ×ₘ (closeRebracket Z Z' X X').hom) :
      assoc Y' Y (Z' ⊗ ((Z ⊗ X') ⊗ X)) ≫ (𝟙 Y' ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z' ⊗ₘ assoc Z X' X))) ≫ (𝟙 Y' ⊗ₘ (𝟙 Y ⊗ₘ assocInv Z' Z (X' ⊗ X))) ≫
          assocInv Y' Y ((Z' ⊗ Z) ⊗ (X' ⊗ X)) ⟶
        𝟙 (Y' ⊗ Y) ⊗ₘ (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X))
    (assocInv Y' Y (Z' ⊗ ((Z ⊗ X') ⊗ X)) ◁
        (tensorIdLeft Y' Y (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X)).inv ≫
      (assocInvNat (𝟙 Y') (𝟙 Y) (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X)).inv)
    (Eq.trans ?_ hr))
  · rw [cyclicShiftPentR0_eq_pentagonCell_symm]
    simp only [openingsResidueLeftTail, pentagonInvPair_eq_counit_pentagonCell, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
      Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
    bicategory
  · bicategory

end Cattrace.BraidedMonoidalBicategory
