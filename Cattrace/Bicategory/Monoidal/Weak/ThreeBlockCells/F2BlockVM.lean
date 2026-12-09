import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocInvNatSymmVmateWeak

/-!
# The middle-slot `a•`-square in vertical-mate letters (lemma VM of the brick `f2block_right = f2block_left`; G3 hand UE2, 2026-11-18)

`assocInvNat (𝟙 P) (assocInv Q R S) (𝟙 T)` — the square R22 of `f2block_right`, carrying `U_P ⊗ (a•_{Q,R,S} ⊗ U_T)` across `a•_{P,(Q⊗R)⊗S,T}` —
is the vertical mate of `a`'s square at the `a•`-letter along the outer `a`s (DC's `assocInvNat_symm_eq_vmate_weak`, `vmate_inv`): the counit
`ε_{P,Q⊗(R⊗S),T}` inverted in front, `(assocNat (𝟙 P) (assocInv Q R S) (𝟙 T))⁻¹` under `a•_{P,Q⊗(R⊗S),T} ◁ − ▷ a•_{P,(Q⊗R)⊗S,T}`, the unit
`η_{P,(Q⊗R)⊗S,T}` inverted behind. In the chain's spelling (LA's emitter), so that `rw` replaces the atom.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]
variable (P Q R S T : B)

/-- **R22 in vertical-mate letters**: `ε⁻¹_{P,Q⊗(R⊗S),T}` in front, the a-square at the `a•`-letter inverted in the middle, `η⁻¹_{P,(Q⊗R)⊗S,T}` behind. -/
theorem assocInvNat_mid_hom_eq_chain :
    (assocInvNat (𝟙 P) (assocInv Q R S) (𝟙 T)).hom =
      (𝟙 _ ⊗≫
        (assocCounit P (Q ⊗ (R ⊗ S)) T).inv ▷ (((𝟙 P) ⊗ₘ ((assocInv Q R S) ⊗ₘ (𝟙 T))) ≫ (assocInv P ((Q ⊗ R) ⊗ S) T)) ⊗≫
        ((assocInv P (Q ⊗ (R ⊗ S)) T)) ◁ ((assocNat (𝟙 P) (assocInv Q R S) (𝟙 T)).inv ▷ ((assocInv P ((Q ⊗ R) ⊗ S) T))) ⊗≫
        ((assocInv P (Q ⊗ (R ⊗ S)) T) ≫ (((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T))) ◁ (assocUnit P ((Q ⊗ R) ⊗ S) T).inv ⊗≫
        𝟙 _ :
        ((𝟙 P) ⊗ₘ ((assocInv Q R S) ⊗ₘ (𝟙 T))) ≫ (assocInv P ((Q ⊗ R) ⊗ S) T) ⟶
          (assocInv P (Q ⊗ (R ⊗ S)) T) ≫ (((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T))) := by
  have h := assocInvNat_symm_eq_vmate_weak (𝟙 P) (assocInv Q R S) (𝟙 T)
  calc (assocInvNat (𝟙 P) (assocInv Q R S) (𝟙 T)).hom
      = (assocInvNat (𝟙 P) (assocInv Q R S) (𝟙 T)).symm.inv := rfl
    _ = (vmate (assocCounit P (Q ⊗ (R ⊗ S)) T) (assocUnit P ((Q ⊗ R) ⊗ S) T)
          (assocNat (𝟙 P) (assocInv Q R S) (𝟙 T)).symm).inv := by rw [h]
    _ = _ := by
        rw [vmate_inv]
        simp only [Iso.symm_hom]
        bicategory

end Cattrace.MonoidalBicategory
