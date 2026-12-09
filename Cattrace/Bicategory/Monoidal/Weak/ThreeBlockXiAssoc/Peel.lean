import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelFrontFirst
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelBackFirst

/-!
# Brick TΞ: `Ξ` at a block `D ⊗ X` is `D ⊗ Ξ` at `X`; `Ξ` at `X ⊗ D` is `Ξ ⊗ D` at `X`

Part of DAG node `lem_three_block_xi_lower_normal_form` (region SqB of brick TΞ; G2 hand tx, 2026-12-02; `lean/.sandbox/G2/txi_tx/REGIONS.md` §10).
The two peels of the three-block braiding cell, each pasted from its two halves:

* `threeBlockXiIso_peelFront : Ξ_{D⊗X,Y,Z} ≪≫ xiFrontTgt = xiFrontSrc ≪≫ xiFrontIso D Ξ_{X,Y,Z}` from `xiHalf₁_peelFront` (two instances of Stay's
  (1,3)) and `xiHalf₂_peelFront` (one instance of (2,2), the modification axiom of `R`);
* `threeBlockXiIso_peelBack : Ξ_{X⊗D,Y,Z} ≪≫ xiBackTgt = xiBackSrc ≪≫ xiBackIso D Ξ_{X,Y,Z}` from `xiHalf₁_peelBack` (one instance of (1,3)) and
  `xiHalf₂_peelBack` (one instance of (2,2), the modification axiom of `R`, the 2-naturality of `b` at `ν`).

Both are Iso algebra with the functoriality of the frame isomorphisms `xiFrontIso`, `xiBackIso` (proved here).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section Functoriality

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- `xiFrontIso` is functorial. -/
theorem xiFrontIso_trans {X Y Z : B} (D : B) {w w' w'' : Y ⊗ (Z ⊗ X) ⟶ (X ⊗ Y) ⊗ Z} (θ : w ≅ w') (θ' : w' ≅ w'') :
    xiFrontIso D (θ ≪≫ θ') = xiFrontIso D θ ≪≫ xiFrontIso D θ' := by
  have h : (tensorLeftIso₁₁ D (θ ≪≫ θ')).hom = (tensorLeftIso₁₁ D θ).hom ≫ (tensorLeftIso₁₁ D θ').hom := by
    simp only [tensorLeftIso₁₁, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.trans_hom, Iso.refl_hom]
    rw [← PrelaxFunctor.map₂_comp]
    congr 1
    simp
  ext
  simp only [xiFrontIso, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, h, comp_whiskerRight, whiskerLeft_comp]

/-- `xiBackIso` is functorial. -/
theorem xiBackIso_trans {X Y Z : B} (D : B) {w w' w'' : Y ⊗ (Z ⊗ X) ⟶ (X ⊗ Y) ⊗ Z} (θ : w ≅ w') (θ' : w' ≅ w'') :
    xiBackIso D (θ ≪≫ θ') = xiBackIso D θ ≪≫ xiBackIso D θ' := by
  have h : (tensorRightIso₁₁ (θ ≪≫ θ') D).hom = (tensorRightIso₁₁ θ D).hom ≫ (tensorRightIso₁₁ θ' D).hom := by
    simp only [tensorRightIso₁₁, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.trans_hom, Iso.refl_hom]
    rw [← PrelaxFunctor.map₂_comp]
    congr 1
    simp
  ext
  simp only [xiBackIso, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, h, comp_whiskerRight, whiskerLeft_comp]

end Functoriality

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **The front peel of `Ξ`**: `Ξ_{D⊗X,Y,Z}` followed by the `D`-front form of the merged rotation is the `D`-first normal form of the closed source
word followed by `D ⊗ Ξ_{X,Y,Z}`. From the two halves (`xiHalf₁_peelFront`, `xiHalf₂_peelFront`) and `threeBlockXiIso_eq_halves`. -/
theorem threeBlockXiIso_peelFront (X Y Z D : B) :
    threeBlockXiIso (D ⊗ X) Y Z ≪≫ xiFrontTgt X Y Z D = xiFrontSrc X Y Z D ≪≫ xiFrontIso D (threeBlockXiIso X Y Z) := by
  calc threeBlockXiIso (D ⊗ X) Y Z ≪≫ xiFrontTgt X Y Z D
      = xiHalf₁ (D ⊗ X) Y Z ≪≫ (xiHalf₂ (D ⊗ X) Y Z ≪≫ xiFrontTgt X Y Z D) := by rw [threeBlockXiIso_eq_halves, Iso.trans_assoc]
    _ = (xiHalf₁ (D ⊗ X) Y Z ≪≫ xiFrontMid X Y Z D) ≪≫ xiFrontIso D (xiHalf₂ X Y Z) := by rw [xiHalf₂_peelFront, Iso.trans_assoc]
    _ = xiFrontSrc X Y Z D ≪≫ (xiFrontIso D (xiHalf₁ X Y Z) ≪≫ xiFrontIso D (xiHalf₂ X Y Z)) := by rw [xiHalf₁_peelFront, Iso.trans_assoc]
    _ = xiFrontSrc X Y Z D ≪≫ xiFrontIso D (threeBlockXiIso X Y Z) := by rw [← xiFrontIso_trans, ← threeBlockXiIso_eq_halves]

/-- **The back peel of `Ξ`**: `Ξ_{X⊗D,Y,Z}` followed by the `D`-back form of the merged rotation is the `D`-last normal form of the closed source
word followed by `Ξ_{X,Y,Z} ⊗ D`. From the two halves (`xiHalf₁_peelBack`, `xiHalf₂_peelBack`) and `threeBlockXiIso_eq_halves`. -/
theorem threeBlockXiIso_peelBack (X Y Z D : B) :
    threeBlockXiIso (X ⊗ D) Y Z ≪≫ xiBackTgt X Y Z D = xiBackSrc X Y Z D ≪≫ xiBackIso D (threeBlockXiIso X Y Z) := by
  calc threeBlockXiIso (X ⊗ D) Y Z ≪≫ xiBackTgt X Y Z D
      = xiHalf₁ (X ⊗ D) Y Z ≪≫ (xiHalf₂ (X ⊗ D) Y Z ≪≫ xiBackTgt X Y Z D) := by rw [threeBlockXiIso_eq_halves, Iso.trans_assoc]
    _ = (xiHalf₁ (X ⊗ D) Y Z ≪≫ xiBackMid X Y Z D) ≪≫ xiBackIso D (xiHalf₂ X Y Z) := by rw [xiHalf₂_peelBack, Iso.trans_assoc]
    _ = xiBackSrc X Y Z D ≪≫ (xiBackIso D (xiHalf₁ X Y Z) ≪≫ xiBackIso D (xiHalf₂ X Y Z)) := by rw [xiHalf₁_peelBack, Iso.trans_assoc]
    _ = xiBackSrc X Y Z D ≪≫ xiBackIso D (threeBlockXiIso X Y Z) := by rw [← xiBackIso_trans, ← threeBlockXiIso_eq_halves]

end BraidedMonoidalBicategory

end Cattrace
