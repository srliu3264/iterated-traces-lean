import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.F2BlockPIP
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPastingLeft
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorMapUnitorSlots
import Cattrace.Bicategory.Monoidal.TensorWith

/-!
# The f2 face of the brick: `U_P ⊗ pentagonInvPair` with both borrows closed is `U_P ⊗ π` (lemma F2CLOSE; G3 hand UE2, 2026-11-18)

The atoms R1–R4 of `f2block_right` (`(tensorFun B).map₂ (𝟙 ×ₘ (pentagonInvPair Q R S T).hom)` and its three `tensorLeftComp⁻¹` splits), whiskered on
the left by the two real letters `U_P ⊗ (a_{Q,R,S} ⊗ U_T)` and `U_P ⊗ a_{Q,R⊗S,T}` and closed by their units inverted, equal the face
`f2 = (tensorLeftIso₃₂ P (pentagonator Q R S T)).hom`: PIPCLOSE (F2BlockPIP) pushed through the pseudofunctor `tensorLeft P` by the slot laws
(TensorSlotLift, TensorSlotPastingLeft, TensorMapUnitorSlots), the tensorator pairs cancelled, coherence.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `⊗.map₂ (𝟙 ×ₘ (p ≫ q))` in the slot `U_X ⊗ (−)` splits (the slot form of `map₂_comp`). -/
theorem tensorLeft_map₂_comp_slot (X : B) {Y Z : B} {f g h : Y ⟶ Z} (p : f ⟶ g) (q : g ⟶ h) :
    (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (p ≫ q) : 𝟙 X ×ₘ f ⟶ 𝟙 X ×ₘ h) =
      (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ p : 𝟙 X ×ₘ f ⟶ 𝟙 X ×ₘ g) ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ q : 𝟙 X ×ₘ g ⟶ 𝟙 X ×ₘ h) := by
  rw [← PrelaxFunctor.map₂_comp, prod_comp, Category.comp_id]

variable (P Q R S T : B)

/-- PIPCLOSE in `≫`-form (the shape the slot laws take apart). -/
theorem pentagonInvPair_closed_eq_pentagonator' :
    (assoc Q R S ⊗ₘ 𝟙 T) ◁ (assoc Q (R ⊗ S) T ◁ (pentagonInvPair Q R S T).hom ≫ (α_ (assoc Q (R ⊗ S) T) (assocInv Q (R ⊗ S) T) ((assocInv Q R S ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ R) S T ≫ assoc Q R (S ⊗ T))).inv ≫ (assocUnit Q (R ⊗ S) T).inv ▷ ((assocInv Q R S ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ R) S T ≫ assoc Q R (S ⊗ T)) ≫ (λ_ ((assocInv Q R S ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ R) S T ≫ assoc Q R (S ⊗ T))).hom) ≫ (α_ (assoc Q R S ⊗ₘ 𝟙 T) (assocInv Q R S ⊗ₘ 𝟙 T) (assoc (Q ⊗ R) S T ≫ assoc Q R (S ⊗ T))).inv ≫ (whiskerRightEquivUnit (assocUnit Q R S) T).inv ▷ (assoc (Q ⊗ R) S T ≫ assoc Q R (S ⊗ T)) ≫ (λ_ (assoc (Q ⊗ R) S T ≫ assoc Q R (S ⊗ T))).hom = (pentagonator Q R S T).hom := by
  rw [← pentagonInvPair_closed_eq_pentagonator]
  bicategory

/-- The inverse of the whiskered unit, letter by letter (`whiskerLeftEquivUnit X η = mapId⁻¹ ≪≫ map₂Iso (𝟙 × η) ≪≫ tensorLeftComp⁻¹`). -/
theorem whiskerLeftEquivUnit_inv_eq (X : B) {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (η : 𝟙 Y ≅ s ≫ s') :
    (whiskerLeftEquivUnit X η).inv =
      (tensorLeftComp X s s').hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ η.inv) ≫ ((tensorFun B).mapId (X, Y)).hom := by
  simp only [whiskerLeftEquivUnit, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, Category.assoc]

/-- **F2CLOSE**: R1, R2, the closing of `U_P ⊗ a_{Q,R⊗S,T}`, R3, the closing of `U_P ⊗ (a_{Q,R,S} ⊗ U_T)`, R4 — under the two real letters — is `f2`. -/
theorem f2_closed_eq :
    (𝟙 _ ⊗≫
      (((𝟙 P) ⊗ₘ ((assoc Q R S) ⊗ₘ (𝟙 T))) ≫ ((𝟙 P) ⊗ₘ (assoc Q (R ⊗ S) T))) ◁ (tensorFun B).map₂ (𝟙 (𝟙 P) ×ₘ (pentagonInvPair Q R S T).hom : 𝟙 P ×ₘ ((𝟙 Q) ⊗ₘ (assoc R S T)) ⟶ 𝟙 P ×ₘ ((assocInv Q (R ⊗ S) T) ≫ ((assocInv Q R S) ⊗ₘ (𝟙 T)) ≫ (assoc (Q ⊗ R) S T) ≫ (assoc Q R (S ⊗ T)))) ⊗≫
      (((𝟙 P) ⊗ₘ ((assoc Q R S) ⊗ₘ (𝟙 T))) ≫ ((𝟙 P) ⊗ₘ (assoc Q (R ⊗ S) T))) ◁ (tensorLeftComp P (assocInv Q (R ⊗ S) T) (((assocInv Q R S) ⊗ₘ (𝟙 T)) ≫ (assoc (Q ⊗ R) S T) ≫ (assoc Q R (S ⊗ T)))).inv ⊗≫
      (((𝟙 P) ⊗ₘ ((assoc Q R S) ⊗ₘ (𝟙 T)))) ◁ ((whiskerLeftEquivUnit P (assocUnit Q (R ⊗ S) T)).inv ▷ (((𝟙 P) ⊗ₘ (((assocInv Q R S) ⊗ₘ (𝟙 T)) ≫ (assoc (Q ⊗ R) S T) ≫ (assoc Q R (S ⊗ T)))))) ⊗≫
      (((𝟙 P) ⊗ₘ ((assoc Q R S) ⊗ₘ (𝟙 T)))) ◁ (tensorLeftComp P ((assocInv Q R S) ⊗ₘ (𝟙 T)) ((assoc (Q ⊗ R) S T) ≫ (assoc Q R (S ⊗ T)))).inv ⊗≫
      (whiskerLeftEquivUnit P (whiskerRightEquivUnit (assocUnit Q R S) T)).inv ▷ (((𝟙 P) ⊗ₘ ((assoc (Q ⊗ R) S T) ≫ (assoc Q R (S ⊗ T))))) ⊗≫
      (tensorLeftComp P (assoc (Q ⊗ R) S T) (assoc Q R (S ⊗ T))).inv ⊗≫
      𝟙 _ :
      ((𝟙 P) ⊗ₘ ((assoc Q R S) ⊗ₘ (𝟙 T))) ≫ ((𝟙 P) ⊗ₘ (assoc Q (R ⊗ S) T)) ≫ ((𝟙 P) ⊗ₘ ((𝟙 Q) ⊗ₘ (assoc R S T))) ⟶
        ((𝟙 P) ⊗ₘ (assoc (Q ⊗ R) S T)) ≫ ((𝟙 P) ⊗ₘ (assoc Q R (S ⊗ T)))) =
      (𝟙 _ ⊗≫
      (tensorLeftIso₃₂ P (pentagonator Q R S T)).hom ⊗≫
      𝟙 _ :
      ((𝟙 P) ⊗ₘ ((assoc Q R S) ⊗ₘ (𝟙 T))) ≫ ((𝟙 P) ⊗ₘ (assoc Q (R ⊗ S) T)) ≫ ((𝟙 P) ⊗ₘ ((𝟙 Q) ⊗ₘ (assoc R S T))) ⟶
        ((𝟙 P) ⊗ₘ (assoc (Q ⊗ R) S T)) ≫ ((𝟙 P) ⊗ₘ (assoc Q R (S ⊗ T)))) := by
  have hf2 : (tensorLeftIso₃₂ P (pentagonator Q R S T)).hom =
      (tensorLeftComp₃ P (assoc Q R S ⊗ₘ 𝟙 T) (assoc Q (R ⊗ S) T) (𝟙 Q ⊗ₘ assoc R S T)).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 P) ×ₘ (pentagonator Q R S T).hom) ≫
        (tensorLeftComp P (assoc (Q ⊗ R) S T) (assoc Q R (S ⊗ T))).inv := by
    simp only [tensorLeftIso₃₂, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [hf2, ← pentagonInvPair_closed_eq_pentagonator']
  repeat (first
    | rw [tensorLeft_map₂_comp_slot]
    | rw [tensorLeft_map₂_whiskerLeft_weak] | rw [tensorLeft_map₂_whiskerRight_weak]
    | rw [tensorLeft_map₂_associator_inv] | rw [tensorLeft_map₂_leftUnitor])
  rw [whiskerLeftEquivUnit_inv_eq, whiskerLeftEquivUnit_inv_eq]
  simp only [tensorLeftComp₃, Iso.trans_hom, whiskerLeftIso_hom, whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc,
    hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc]
  bicategory

end Cattrace.MonoidalBicategory
