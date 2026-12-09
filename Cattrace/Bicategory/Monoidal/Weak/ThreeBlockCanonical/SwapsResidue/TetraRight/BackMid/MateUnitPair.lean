import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideBoundaryRAiK
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.PentagonNormalFormsRows

/-!
# The right tetrahedron T2 of (Σ), region B2: the pair `π(Ez,X',Bx,Y)`

DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) of `lem_three_block_cyclic_shift_compat_weak`), part
`TetraRight/BackMid/MateUnitPair` of `tetraRight_back_mid` (G3 hand PX for G2's hand t2, 2026-12-02; text protocol).

Behind the unit `η_s` of `a` at `(Z' ⊗ Bz, Bx, Y)` (left by the pair `π(Z',Bz,Bx,Y)`) stand the naturality cell of `a•` at `(a•_{Z',Z,X'}, U, U)`
inverted, `pentVar₂ Ez X' Bx Y⁻¹`, the naturality cell of `a` at `(a•_{Z',Z,X'}, U, U)` inverted and `pentagonator Ez X' Bx Y⁻¹`. On abstract
cells of a plain bicategory:

* `unit_mate_inv_cell`: the unit `η_s`, the inverse of the mate `n'` and the cell `N` compose to the unit `η_t` (from the mate identity
  `h` in the form of the landed `assocNat_inv_unitInv_eq_assocInvNat`);
* `unit_cell_counit_conj`: `π` between the unit and the counit of `a_t`, then `π⁻¹`, is the identity (left zigzag of `a_t`, one interchange);
* `unit_mate_pair_cancel`: the whole chain is the unit `η'` (of `U_{Ez} ⊗ a_{X',Bx,Y}`) behind the three letters it starts from.

The instance, for `f : A ⟶ X ⊗ Y` and letters `Z W` (in B2: `f = a•_{Z',Z,X'}`, `(X, Y, Z, W) = (Ez, X', Bx, Y)`), `[MonoidalBicategoryWeak B]`:

* `assocInvNat_pentVar₂_inv_pentagonator_inv_eq_unit`, from the landed mate identity `assocNat_inv_unitInv_eq_assocInvNat`
  (`Weak/CyclicShiftSyllepsisMate/BrickSlideBoundaryRAiK`), the row `pentVar₂_inv_normal` (`OpeningsResidue/PentagonNormalFormsRows`) and
  the zigzag `assocUnit_assocCounit_left_id` (`Weak/ThreeBlockCells/AssocEquivTriangles`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

section Generic

variable {C : Type u} [Bicategory.{w, v} C] {Os Os' Ot Ot' O₅ O₆ O₇ : C}
  {aS : Os' ⟶ Os} {aS' : Os ⟶ Os'} {aT : Ot' ⟶ Ot} {aT' : Ot ⟶ Ot'} {k₁ : Os ⟶ Ot} {k₂ : Os' ⟶ Ot'}

/-- The unit of `aS`, the inverse of the mate `n'`, then `N`: the unit of `aT` behind `k₂` (the mate identity `h` and three
cancellations). -/
theorem unit_mate_inv_cell (ηS : 𝟙 Os' ≅ aS ≫ aS') (ηT : 𝟙 Ot' ≅ aT ≫ aT') (N : aS ≫ k₁ ≅ k₂ ≫ aT) (n' : k₁ ≫ aT' ≅ aS' ≫ k₂)
    (h : (𝟙 _ ⊗≫ N.hom ▷ aT' ⊗≫ k₂ ◁ ηT.inv ⊗≫ 𝟙 _ : aS ≫ k₁ ≫ aT' ⟶ k₂) = 𝟙 _ ⊗≫ aS ◁ n'.hom ⊗≫ ηS.inv ▷ k₂ ⊗≫ 𝟙 _) :
    (𝟙 _ ⊗≫ ηS.hom ▷ k₂ ⊗≫ aS ◁ n'.inv ⊗≫ N.hom ▷ aT' ⊗≫ 𝟙 _ : k₂ ⟶ k₂ ≫ aT ≫ aT') = 𝟙 _ ⊗≫ k₂ ◁ ηT.hom ⊗≫ 𝟙 _ := by
  calc _ = 𝟙 _ ⊗≫ ηS.hom ▷ k₂ ⊗≫ aS ◁ n'.inv ⊗≫ N.hom ▷ aT' ⊗≫ k₂ ◁ (ηT.inv ≫ ηT.hom) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ ηS.hom ▷ k₂ ⊗≫ aS ◁ n'.inv ⊗≫
          (𝟙 _ ⊗≫ N.hom ▷ aT' ⊗≫ k₂ ◁ ηT.inv ⊗≫ 𝟙 _ : aS ≫ k₁ ≫ aT' ⟶ k₂) ⊗≫ k₂ ◁ ηT.hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ηS.hom ▷ k₂ ⊗≫ aS ◁ n'.inv ⊗≫
          (𝟙 _ ⊗≫ aS ◁ n'.hom ⊗≫ ηS.inv ▷ k₂ ⊗≫ 𝟙 _ : aS ≫ k₁ ≫ aT' ⟶ k₂) ⊗≫ k₂ ◁ ηT.hom ⊗≫ 𝟙 _ := by
        rw [h]
    _ = 𝟙 _ ⊗≫ ηS.hom ▷ k₂ ⊗≫ aS ◁ (n'.inv ≫ n'.hom) ⊗≫ ηS.inv ▷ k₂ ⊗≫ k₂ ◁ ηT.hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (ηS.hom ≫ ηS.inv) ▷ k₂ ⊗≫ k₂ ◁ ηT.hom ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; bicategory
    _ = _ := by
        rw [Iso.hom_inv_id]; bicategory

/-- An iso `π : w ≅ aT ≫ v₂` between the unit of `aT` in front and its counit, then `π⁻¹`: the identity (left zigzag `tri` of `aT`, one
interchange). -/
theorem unit_cell_counit_conj (ηT : 𝟙 Ot' ≅ aT ≫ aT') (εT : aT' ≫ aT ≅ 𝟙 Ot)
    (tri : (λ_ aT).inv ≫ ηT.hom ▷ aT ≫ (α_ aT aT' aT).hom ≫ aT ◁ εT.hom ≫ (ρ_ aT).hom = 𝟙 aT)
    {w : Ot' ⟶ O₇} {v₂ : Ot ⟶ O₇} (π : w ≅ aT ≫ v₂) :
    (𝟙 _ ⊗≫ ηT.hom ▷ w ⊗≫ (aT ≫ aT') ◁ π.hom ⊗≫ aT ◁ (εT.hom ▷ v₂) ⊗≫ π.inv ⊗≫ 𝟙 _ : w ⟶ w) = 𝟙 w := by
  calc _ = 𝟙 _ ⊗≫ (ηT.hom ▷ w ≫ (aT ≫ aT') ◁ π.hom) ⊗≫ aT ◁ (εT.hom ▷ v₂) ⊗≫ π.inv ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ π.hom ≫ ηT.hom ▷ (aT ≫ v₂)) ⊗≫ aT ◁ (εT.hom ▷ v₂) ⊗≫ π.inv ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = π.hom ⊗≫ ((λ_ aT).inv ≫ ηT.hom ▷ aT ≫ (α_ aT aT' aT).hom ≫ aT ◁ εT.hom ≫ (ρ_ aT).hom) ▷ v₂ ⊗≫ π.inv ⊗≫ 𝟙 _ := by
        bicategory
    _ = π.hom ≫ π.inv := by
        rw [tri]; bicategory
    _ = _ := Iso.hom_inv_id π

/-- **The pair behind the unit `ηS`.** `n'` is the mate of `N` (`h`), `Vinv` is the unit `η'`, `π` and the counit `εT` (`hV`, the shape of
`pentVar₂_inv_normal`): the unit `ηS`, the inverse of `n'`, `Vinv`, `N` and `π⁻¹` compose to the unit `η'` behind `k₂ ≫ u₁ ≫ u₂`. -/
theorem unit_mate_pair_cancel {u₁ : Ot' ⟶ O₆} {u₂ : O₆ ⟶ O₅} {s : O₅ ⟶ O₇} {s' : O₇ ⟶ O₅} {v₂ : Ot ⟶ O₇}
    (ηS : 𝟙 Os' ≅ aS ≫ aS') (ηT : 𝟙 Ot' ≅ aT ≫ aT') (εT : aT' ≫ aT ≅ 𝟙 Ot)
    (tri : (λ_ aT).inv ≫ ηT.hom ▷ aT ≫ (α_ aT aT' aT).hom ≫ aT ◁ εT.hom ≫ (ρ_ aT).hom = 𝟙 aT)
    (N : aS ≫ k₁ ≅ k₂ ≫ aT) (n' : k₁ ≫ aT' ≅ aS' ≫ k₂)
    (h : (𝟙 _ ⊗≫ N.hom ▷ aT' ⊗≫ k₂ ◁ ηT.inv ⊗≫ 𝟙 _ : aS ≫ k₁ ≫ aT' ⟶ k₂) = 𝟙 _ ⊗≫ aS ◁ n'.hom ⊗≫ ηS.inv ▷ k₂ ⊗≫ 𝟙 _)
    (π : u₁ ≫ u₂ ≫ s ≅ aT ≫ v₂) (η' : 𝟙 O₅ ≅ s ≫ s') (Vinv : aT' ≫ u₁ ≫ u₂ ⟶ v₂ ≫ s')
    (hV : Vinv = 𝟙 _ ⊗≫ (aT' ≫ u₁ ≫ u₂) ◁ η'.hom ⊗≫ (aT' ◁ π.hom) ▷ s' ⊗≫ εT.hom ▷ (v₂ ≫ s') ⊗≫ 𝟙 _) :
    (𝟙 _ ⊗≫ ηS.hom ▷ (k₂ ≫ u₁ ≫ u₂) ⊗≫ aS ◁ (n'.inv ▷ (u₁ ≫ u₂)) ⊗≫ (aS ≫ k₁) ◁ Vinv ⊗≫ N.hom ▷ (v₂ ≫ s') ⊗≫
        k₂ ◁ (π.inv ▷ s') ⊗≫ 𝟙 _ : k₂ ≫ u₁ ≫ u₂ ⟶ k₂ ≫ (u₁ ≫ u₂ ≫ s) ≫ s') =
      𝟙 _ ⊗≫ (k₂ ≫ u₁ ≫ u₂) ◁ η'.hom ⊗≫ 𝟙 _ := by
  subst hV
  have h1 := unit_mate_inv_cell ηS ηT N n' h
  have h2 : (𝟙 _ ⊗≫ ηT.hom ▷ (u₁ ≫ u₂ ≫ s) ⊗≫ (aT ≫ aT') ◁ π.hom ⊗≫ aT ◁ (εT.hom ▷ v₂) ⊗≫ π.inv ⊗≫ 𝟙 _ :
      u₁ ≫ u₂ ≫ s ⟶ u₁ ≫ u₂ ≫ s) = 𝟙 _ :=
    Eq.trans (by bicategory) (unit_cell_counit_conj ηT εT tri π)
  have hbr : (𝟙 _ ⊗≫ ηS.hom ▷ (k₂ ≫ u₁ ≫ u₂ ≫ s) ⊗≫ aS ◁ (n'.inv ▷ (u₁ ≫ u₂ ≫ s)) ⊗≫
        ((aS ≫ k₁) ◁ (𝟙 _ ⊗≫ aT' ◁ π.hom ⊗≫ εT.hom ▷ v₂ ⊗≫ 𝟙 _ : aT' ≫ u₁ ≫ u₂ ≫ s ⟶ v₂) ≫ N.hom ▷ v₂) ⊗≫
        k₂ ◁ π.inv ⊗≫ 𝟙 _ : k₂ ≫ u₁ ≫ u₂ ≫ s ⟶ k₂ ≫ u₁ ≫ u₂ ≫ s) = 𝟙 _ := by
    calc _ = 𝟙 _ ⊗≫ ηS.hom ▷ (k₂ ≫ u₁ ≫ u₂ ≫ s) ⊗≫ aS ◁ (n'.inv ▷ (u₁ ≫ u₂ ≫ s)) ⊗≫
            (N.hom ▷ (aT' ≫ u₁ ≫ u₂ ≫ s) ≫
              (k₂ ≫ aT) ◁ (𝟙 _ ⊗≫ aT' ◁ π.hom ⊗≫ εT.hom ▷ v₂ ⊗≫ 𝟙 _ : aT' ≫ u₁ ≫ u₂ ≫ s ⟶ v₂)) ⊗≫
            k₂ ◁ π.inv ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ (𝟙 _ ⊗≫ ηS.hom ▷ k₂ ⊗≫ aS ◁ n'.inv ⊗≫ N.hom ▷ aT' ⊗≫ 𝟙 _ : k₂ ⟶ k₂ ≫ aT ≫ aT') ▷ (u₁ ≫ u₂ ≫ s) ⊗≫
            k₂ ◁ (aT ◁ (aT' ◁ π.hom)) ⊗≫ k₂ ◁ (aT ◁ (εT.hom ▷ v₂)) ⊗≫ k₂ ◁ π.inv ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ (𝟙 _ ⊗≫ k₂ ◁ ηT.hom ⊗≫ 𝟙 _ : k₂ ⟶ k₂ ≫ aT ≫ aT') ▷ (u₁ ≫ u₂ ≫ s) ⊗≫
            k₂ ◁ (aT ◁ (aT' ◁ π.hom)) ⊗≫ k₂ ◁ (aT ◁ (εT.hom ▷ v₂)) ⊗≫ k₂ ◁ π.inv ⊗≫ 𝟙 _ := by
          rw [h1]
      _ = 𝟙 _ ⊗≫ k₂ ◁ (𝟙 _ ⊗≫ ηT.hom ▷ (u₁ ≫ u₂ ≫ s) ⊗≫ (aT ≫ aT') ◁ π.hom ⊗≫ aT ◁ (εT.hom ▷ v₂) ⊗≫ π.inv ⊗≫ 𝟙 _ :
            u₁ ≫ u₂ ≫ s ⟶ u₁ ≫ u₂ ≫ s) ⊗≫ 𝟙 _ := by
          bicategory
      _ = _ := by
          rw [h2]; bicategory
  calc _ = 𝟙 _ ⊗≫
          ((𝟙 _ ⊗≫ ηS.hom ▷ (k₂ ≫ u₁ ≫ u₂) ⊗≫ aS ◁ (n'.inv ▷ (u₁ ≫ u₂)) ⊗≫ 𝟙 _ :
              k₂ ≫ u₁ ≫ u₂ ⟶ aS ≫ k₁ ≫ aT' ≫ u₁ ≫ u₂) ▷ 𝟙 _ ≫ (aS ≫ k₁ ≫ aT' ≫ u₁ ≫ u₂) ◁ η'.hom) ⊗≫
          (aS ≫ k₁) ◁ ((aT' ◁ π.hom) ▷ s') ⊗≫ (aS ≫ k₁) ◁ (εT.hom ▷ (v₂ ≫ s')) ⊗≫ N.hom ▷ (v₂ ≫ s') ⊗≫
          k₂ ◁ (π.inv ▷ s') ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          ((k₂ ≫ u₁ ≫ u₂) ◁ η'.hom ≫
            (𝟙 _ ⊗≫ ηS.hom ▷ (k₂ ≫ u₁ ≫ u₂) ⊗≫ aS ◁ (n'.inv ▷ (u₁ ≫ u₂)) ⊗≫ 𝟙 _ :
              k₂ ≫ u₁ ≫ u₂ ⟶ aS ≫ k₁ ≫ aT' ≫ u₁ ≫ u₂) ▷ (s ≫ s')) ⊗≫
          (aS ≫ k₁) ◁ ((aT' ◁ π.hom) ▷ s') ⊗≫ (aS ≫ k₁) ◁ (εT.hom ▷ (v₂ ≫ s')) ⊗≫ N.hom ▷ (v₂ ≫ s') ⊗≫
          k₂ ◁ (π.inv ▷ s') ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (k₂ ≫ u₁ ≫ u₂) ◁ η'.hom ⊗≫
          (𝟙 _ ⊗≫ ηS.hom ▷ (k₂ ≫ u₁ ≫ u₂ ≫ s) ⊗≫ aS ◁ (n'.inv ▷ (u₁ ≫ u₂ ≫ s)) ⊗≫
            ((aS ≫ k₁) ◁ (𝟙 _ ⊗≫ aT' ◁ π.hom ⊗≫ εT.hom ▷ v₂ ⊗≫ 𝟙 _ : aT' ≫ u₁ ≫ u₂ ≫ s ⟶ v₂) ≫ N.hom ▷ v₂) ⊗≫
            k₂ ◁ π.inv ⊗≫ 𝟙 _ : k₂ ≫ u₁ ≫ u₂ ≫ s ⟶ k₂ ≫ u₁ ≫ u₂ ≫ s) ▷ s' ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [hbr]; bicategory

end Generic

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **The pair `pentVar₂⁻¹`, `π⁻¹` behind the unit of `a` at `(A, Z, W)`.** For `f : A ⟶ X ⊗ Y`: the unit of `a_{A,Z,W}`, the naturality cell of
`a•` at `(f, U_Z, U_W)` inverted, `pentVar₂ X Y Z W⁻¹`, the naturality cell of `a` at `(f, U_Z, U_W)` inverted and `pentagonator X Y Z W⁻¹`
compose to the unit of `a_{Y,Z,W}` under `U_X ⊗ −`, behind `((f ⊗ U_Z) ⊗ U_W) ⊙ (a_{X,Y,Z} ⊗ U_W) ⊙ a_{X,Y⊗Z,W}`. -/
theorem assocInvNat_pentVar₂_inv_pentagonator_inv_eq_unit {A X Y : B} (f : A ⟶ X ⊗ Y) (Z W : B) :
    (𝟙 _ ⊗≫ (assocUnit A Z W).hom ▷ (((f ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ⊗≫
        assoc A Z W ◁ ((assocInvNat f (𝟙 Z) (𝟙 W)).inv ▷ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W)) ⊗≫
        (assoc A Z W ≫ (f ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 W))) ◁ (pentVar₂ X Y Z W).inv ⊗≫
        (assocNat f (𝟙 Z) (𝟙 W)).inv ▷ (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W)) ⊗≫
        ((f ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ◁ ((pentagonator X Y Z W).inv ▷ (𝟙 X ⊗ₘ assocInv Y Z W)) ⊗≫ 𝟙 _ :
      ((f ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ⟶
        ((f ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y Z W)) =
      𝟙 _ ⊗≫ (((f ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁
        (whiskerLeftEquivUnit X (assocUnit Y Z W)).hom ⊗≫ 𝟙 _ :=
  unit_mate_pair_cancel (assocUnit A Z W) (assocUnit (X ⊗ Y) Z W) (assocCounit (X ⊗ Y) Z W)
    (assocUnit_assocCounit_left_id (X ⊗ Y) Z W) (assocNat f (𝟙 Z) (𝟙 W)).symm (assocInvNat f (𝟙 Z) (𝟙 W))
    (assocNat_inv_unitInv_eq_assocInvNat f (𝟙 Z) (𝟙 W)) (pentagonator X Y Z W) (whiskerLeftEquivUnit X (assocUnit Y Z W))
    (pentVar₂ X Y Z W).inv ((pentVar₂_inv_normal X Y Z W).trans (by bicategory))

end Cattrace.MonoidalBicategory
