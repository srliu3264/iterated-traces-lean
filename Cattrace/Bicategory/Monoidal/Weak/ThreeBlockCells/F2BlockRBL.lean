import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.PentagonNormalFormsRows2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocNatAssocInvMidDemateWeak

/-!
# The inverse of `a`'s square at the `a•`-letter, in letters (lemma RBL of the brick `f2block_right = f2block_left`; G3 hand UE2, 2026-11-18)

G4 KIT's `assocNat_assocInv_mid_demate_weak P Q R S T` (AssocNatAssocInvMidDemateWeak, node lem_assocnat_mid_demate_weak): `assocNat (𝟙 P) (assocInv Q R S) (𝟙 T)` is
`f1 = assocNat (𝟙 P) (assoc Q R S) (𝟙 T)` inverted and varied along its two moving letters — (V2) along `(U_P ⊗ a_{Q,R,S}) ⊗ U_T` with the counit
`whiskerRightEquivCounit (whiskerLeftEquivCounit P (assocCounit Q R S)) T` (= `cancelInner P Q R S T`: lv's landed `cancelInner_eq_whiskerRightEquivCounit`, Rows2 l.370), (V3) along `U_P ⊗ (a_{Q,R,S} ⊗ U_T)` with the
unit `whiskerLeftEquivUnit P (whiskerRightEquivUnit (assocUnit Q R S) T)`. Its INVERSE in the chain's letters: `cancelInner⁻¹` inserts the pair in front, `f1` acts
on the borrowed `(U_P ⊗ a) ⊗ U_T` and the real `a_{P,Q⊗(R⊗S),T}`, the unit inverted closes `U_P ⊗ (a ⊗ U_T)` against `U_P ⊗ (a• ⊗ U_T)`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]
variable (P Q R S T : B)

/-- **RBL**: `(assocNat (𝟙 P) (assocInv Q R S) (𝟙 T)).inv` as `cancelInner⁻¹`, `f1`, the unit of `U_P ⊗ (a ⊗ U_T)` inverted. -/
theorem assocNat_mid_inv_eq_chain :
    (assocNat (𝟙 P) (assocInv Q R S) (𝟙 T)).inv =
      (𝟙 _ ⊗≫
      (cancelInner P Q R S T).inv ▷ ((assoc P (Q ⊗ (R ⊗ S)) T) ≫ ((𝟙 P) ⊗ₘ ((assocInv Q R S) ⊗ₘ (𝟙 T)))) ⊗≫
      ((((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T))) ◁ ((assocNat (𝟙 P) (assoc Q R S) (𝟙 T)).hom ▷ (((𝟙 P) ⊗ₘ ((assocInv Q R S) ⊗ₘ (𝟙 T))))) ⊗≫
      ((((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T)) ≫ (assoc P ((Q ⊗ R) ⊗ S) T)) ◁ (whiskerLeftEquivUnit P (whiskerRightEquivUnit (assocUnit Q R S) T)).inv ⊗≫
      𝟙 _ :
      (assoc P (Q ⊗ (R ⊗ S)) T) ≫ ((𝟙 P) ⊗ₘ ((assocInv Q R S) ⊗ₘ (𝟙 T))) ⟶
        (((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T)) ≫ (assoc P ((Q ⊗ R) ⊗ S) T)) := by
  rw [cancelInner_eq_whiskerRightEquivCounit, assocNat_assocInv_mid_demate_weak]
  simp only [varSrcLast, varTgtFirst, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom, whiskerLeftIso_inv, whiskerRightIso_inv,
    Iso.symm_symm_eq, Category.assoc]
  bicategory

end Cattrace.MonoidalBicategory
