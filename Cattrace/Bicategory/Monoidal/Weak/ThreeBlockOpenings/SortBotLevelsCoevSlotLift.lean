import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevSlotForms
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeCompFirst
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPasting
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCellsComp

/-!
# The front under a passive letter (G1, step (E), the pass calculus)

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). A letter `U_{Y⊗K} ⊗ m` acting on the strand passes the two front letters
`(L•_Y ⊗ U_K) ⊗ U`, `((C ⊗ U_Y) ⊗ U_K) ⊗ U` by two interchanges (as `nestedCoevLHS` does, cells (11), (17)), or the merged front
`L•_{Y⊗K} ⊗ U`, `(C ⊗ U_{Y⊗K}) ⊗ U` by two interchanges (as `passFront_tensorLeft` does); `frontStep` (the merge of the front) connects the two,
with the interchange of `m` with `a•_{A⊗A',Y,K} ⊗ U` closing (`frontStep_tensorLeft_pass`): the interchange is natural in its first 1-cell
(`blockInterchange_natural_left` at `frontMerge`) and splits along composites (`blockInterchange_comp_hom`), `frontStep` being the slot lift of
`frontMerge` (`frontStep_hom_eq`).
Source: Campbell–Ponto, proof of Proposition 6.11.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section FrontPassive

variable {A A' Y K Q W : B} (C : unitObj B ⟶ A ⊗ A') (m : Q ⟶ W)

/-- **The merged front passes a passive letter as the unmerged one does.** `frontStep` (strand `W`) under `U_{Y⊗K} ⊗ m`, then the interchanges of `m`
with the merged letters `L•_{Y⊗K} ⊗ U`, `(C ⊗ U_{Y⊗K}) ⊗ U`, equal the interchanges of `m` with the unmerged letters `(L•_Y ⊗ U_K) ⊗ U`,
`((C ⊗ U_Y) ⊗ U_K) ⊗ U`, then `frontStep` (strand `Q`), then the interchange of `m` with `a•_{A⊗A',Y,K} ⊗ U` inverted. -/
theorem frontStep_tensorLeft_pass :
    (𝟙 (Y ⊗ K) ⊗ₘ m) ◁ (frontStep (W := W) C).hom ≫ (α_ _ _ _).inv ≫
        (blockInterchange (lunitInv (Y ⊗ K)) m).hom ▷ (((C ⊗ₘ 𝟙 (Y ⊗ K)) ⊗ₘ 𝟙 W) ≫ (assocInv (A ⊗ A') Y K ⊗ₘ 𝟙 W)) ≫ (α_ _ _ _).hom ≫
        (lunitInv (Y ⊗ K) ⊗ₘ 𝟙 Q) ◁ ((α_ _ _ _).inv ≫ (blockInterchange (C ⊗ₘ 𝟙 (Y ⊗ K)) m).hom ▷ (assocInv (A ⊗ A') Y K ⊗ₘ 𝟙 W) ≫
          (α_ _ _ _).hom) =
      (α_ _ _ _).inv ≫ (blockInterchange (lunitInv Y ⊗ₘ 𝟙 K) m).hom ▷ (((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        ((lunitInv Y ⊗ₘ 𝟙 K) ⊗ₘ 𝟙 Q) ◁ (blockInterchange ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K) m).hom ≫ (α_ _ _ _).inv ≫
        (frontStep (W := Q) C).hom ▷ (𝟙 (((A ⊗ A') ⊗ Y) ⊗ K) ⊗ₘ m) ≫ (α_ _ _ _).hom ≫
        (lunitInv (Y ⊗ K) ⊗ₘ 𝟙 Q) ◁ ((α_ _ _ _).hom ≫
          ((C ⊗ₘ 𝟙 (Y ⊗ K)) ⊗ₘ 𝟙 Q) ◁ (blockInterchange (assocInv (A ⊗ A') Y K) m).inv) := by
  -- `frontStep` at both strands as the slot lift of `frontMerge`
  have hSW : (frontStep (W := W) C).hom =
      (tensorRightComp (lunitInv Y ⊗ₘ 𝟙 K) ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K) W).hom ≫
        (tensorFun B).map₂ ((frontMerge C Y K).hom ×ₘ 𝟙 (𝟙 W)) ≫
        (tensorRightComp₃ (lunitInv (Y ⊗ K)) (C ⊗ₘ 𝟙 (Y ⊗ K)) (assocInv (A ⊗ A') Y K) W).inv := by
    rw [frontStep_hom_eq]; simp only [PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  have hSQ : (frontStep (W := Q) C).hom =
      (tensorRightComp (lunitInv Y ⊗ₘ 𝟙 K) ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K) Q).hom ≫
        (tensorFun B).map₂ ((frontMerge C Y K).hom ×ₘ 𝟙 (𝟙 Q)) ≫
        (tensorRightComp₃ (lunitInv (Y ⊗ K)) (C ⊗ₘ 𝟙 (Y ⊗ K)) (assocInv (A ⊗ A') Y K) Q).inv := by
    rw [frontStep_hom_eq]; simp only [PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  -- the interchange with `m` is natural in the front
  have hN := blockInterchange_natural_left (frontMerge C Y K).hom m
  -- the interchanges with the composite fronts split along the letters
  have hF := blockInterchange_comp_hom (lunitInv Y ⊗ₘ 𝟙 K) ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K) m
  have hG : (blockInterchange (lunitInv (Y ⊗ K) ≫ (C ⊗ₘ 𝟙 (Y ⊗ K)) ≫ assocInv (A ⊗ A') Y K) m).hom =
      (𝟙 (Y ⊗ K) ⊗ₘ m) ◁ (tensorRightComp₃ (lunitInv (Y ⊗ K)) (C ⊗ₘ 𝟙 (Y ⊗ K)) (assocInv (A ⊗ A') Y K) W).inv ≫
        𝟙 _ ⊗≫ (blockInterchange (lunitInv (Y ⊗ K)) m).hom ▷ (((C ⊗ₘ 𝟙 (Y ⊗ K)) ⊗ₘ 𝟙 W) ≫ (assocInv (A ⊗ A') Y K ⊗ₘ 𝟙 W)) ⊗≫
        (lunitInv (Y ⊗ K) ⊗ₘ 𝟙 Q) ◁ ((blockInterchange (C ⊗ₘ 𝟙 (Y ⊗ K)) m).hom ▷ (assocInv (A ⊗ A') Y K ⊗ₘ 𝟙 W)) ⊗≫
        ((lunitInv (Y ⊗ K) ⊗ₘ 𝟙 Q) ≫ ((C ⊗ₘ 𝟙 (Y ⊗ K)) ⊗ₘ 𝟙 Q)) ◁ (blockInterchange (assocInv (A ⊗ A') Y K) m).hom ⊗≫ 𝟙 _ ≫
        (tensorRightComp₃ (lunitInv (Y ⊗ K)) (C ⊗ₘ 𝟙 (Y ⊗ K)) (assocInv (A ⊗ A') Y K) Q).hom ▷
          (𝟙 (((A ⊗ A') ⊗ Y) ⊗ K) ⊗ₘ m) := by
    rw [blockInterchange_comp_hom (lunitInv (Y ⊗ K)) ((C ⊗ₘ 𝟙 (Y ⊗ K)) ≫ assocInv (A ⊗ A') Y K) m,
      blockInterchange_comp_hom (C ⊗ₘ 𝟙 (Y ⊗ K)) (assocInv (A ⊗ A') Y K) m]
    calc _ = 𝟙 _ ⊗≫ (𝟙 (Y ⊗ K) ⊗ₘ m) ◁ (tensorRightComp (lunitInv (Y ⊗ K)) ((C ⊗ₘ 𝟙 (Y ⊗ K)) ≫ assocInv (A ⊗ A') Y K) W).inv ⊗≫
          ((blockInterchange (lunitInv (Y ⊗ K)) m).hom ▷ (((C ⊗ₘ 𝟙 (Y ⊗ K)) ≫ assocInv (A ⊗ A') Y K) ⊗ₘ 𝟙 W) ≫
            ((lunitInv (Y ⊗ K) ⊗ₘ 𝟙 Q) ≫ (𝟙 (unitObj B ⊗ Y ⊗ K) ⊗ₘ m)) ◁
              (tensorRightComp (C ⊗ₘ 𝟙 (Y ⊗ K)) (assocInv (A ⊗ A') Y K) W).inv) ⊗≫
          (lunitInv (Y ⊗ K) ⊗ₘ 𝟙 Q) ◁ ((blockInterchange (C ⊗ₘ 𝟙 (Y ⊗ K)) m).hom ▷ (assocInv (A ⊗ A') Y K ⊗ₘ 𝟙 W)) ⊗≫
          ((lunitInv (Y ⊗ K) ⊗ₘ 𝟙 Q) ≫ ((C ⊗ₘ 𝟙 (Y ⊗ K)) ⊗ₘ 𝟙 Q)) ◁ (blockInterchange (assocInv (A ⊗ A') Y K) m).hom ⊗≫
          (lunitInv (Y ⊗ K) ⊗ₘ 𝟙 Q) ◁ ((tensorRightComp (C ⊗ₘ 𝟙 (Y ⊗ K)) (assocInv (A ⊗ A') Y K) Q).hom ▷
            (𝟙 (((A ⊗ A') ⊗ Y) ⊗ K) ⊗ₘ m)) ⊗≫
          (tensorRightComp (lunitInv (Y ⊗ K)) ((C ⊗ₘ 𝟙 (Y ⊗ K)) ≫ assocInv (A ⊗ A') Y K) Q).hom ▷
            (𝟙 (((A ⊗ A') ⊗ Y) ⊗ K) ⊗ₘ m) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ (𝟙 (Y ⊗ K) ⊗ₘ m) ◁ (tensorRightComp (lunitInv (Y ⊗ K)) ((C ⊗ₘ 𝟙 (Y ⊗ K)) ≫ assocInv (A ⊗ A') Y K) W).inv ⊗≫
          (((𝟙 (Y ⊗ K) ⊗ₘ m) ≫ (lunitInv (Y ⊗ K) ⊗ₘ 𝟙 W)) ◁
              (tensorRightComp (C ⊗ₘ 𝟙 (Y ⊗ K)) (assocInv (A ⊗ A') Y K) W).inv ≫
            (blockInterchange (lunitInv (Y ⊗ K)) m).hom ▷ (((C ⊗ₘ 𝟙 (Y ⊗ K)) ⊗ₘ 𝟙 W) ≫ (assocInv (A ⊗ A') Y K ⊗ₘ 𝟙 W))) ⊗≫
          (lunitInv (Y ⊗ K) ⊗ₘ 𝟙 Q) ◁ ((blockInterchange (C ⊗ₘ 𝟙 (Y ⊗ K)) m).hom ▷ (assocInv (A ⊗ A') Y K ⊗ₘ 𝟙 W)) ⊗≫
          ((lunitInv (Y ⊗ K) ⊗ₘ 𝟙 Q) ≫ ((C ⊗ₘ 𝟙 (Y ⊗ K)) ⊗ₘ 𝟙 Q)) ◁ (blockInterchange (assocInv (A ⊗ A') Y K) m).hom ⊗≫
          (lunitInv (Y ⊗ K) ⊗ₘ 𝟙 Q) ◁ ((tensorRightComp (C ⊗ₘ 𝟙 (Y ⊗ K)) (assocInv (A ⊗ A') Y K) Q).hom ▷
            (𝟙 (((A ⊗ A') ⊗ Y) ⊗ K) ⊗ₘ m)) ⊗≫
          (tensorRightComp (lunitInv (Y ⊗ K)) ((C ⊗ₘ 𝟙 (Y ⊗ K)) ≫ assocInv (A ⊗ A') Y K) Q).hom ▷
            (𝟙 (((A ⊗ A') ⊗ Y) ⊗ K) ⊗ₘ m) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
      _ = _ := by
          simp only [tensorRightComp₃, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
          bicategory
  -- the main computation: compose both sides with the interchange of `m` with `a• ⊗ U` and the merge of the three letters
  rw [← Iso.cancel_iso_hom_right _ _
    (whiskerLeftIso (lunitInv (Y ⊗ K) ⊗ₘ 𝟙 Q)
        (whiskerLeftIso ((C ⊗ₘ 𝟙 (Y ⊗ K)) ⊗ₘ 𝟙 Q) (blockInterchange (assocInv (A ⊗ A') Y K) m)) ≪≫
      whiskerLeftIso (lunitInv (Y ⊗ K) ⊗ₘ 𝟙 Q) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (tensorRightComp₃ (lunitInv (Y ⊗ K)) (C ⊗ₘ 𝟙 (Y ⊗ K)) (assocInv (A ⊗ A') Y K) Q)
        (𝟙 (((A ⊗ A') ⊗ Y) ⊗ K) ⊗ₘ m))]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  calc _ = (𝟙 (Y ⊗ K) ⊗ₘ m) ◁ (tensorRightComp (lunitInv Y ⊗ₘ 𝟙 K) ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K) W).hom ≫
        ((𝟙 (Y ⊗ K) ⊗ₘ m) ◁ (tensorFun B).map₂ ((frontMerge C Y K).hom ×ₘ 𝟙 (𝟙 W)) ≫
          (blockInterchange (lunitInv (Y ⊗ K) ≫ (C ⊗ₘ 𝟙 (Y ⊗ K)) ≫ assocInv (A ⊗ A') Y K) m).hom) := by
        rw [hSW, hG]
        simp only [Category.assoc, whiskerLeft_comp]
        bicategory
    _ = (𝟙 (Y ⊗ K) ⊗ₘ m) ◁ (tensorRightComp (lunitInv Y ⊗ₘ 𝟙 K) ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K) W).hom ≫
        ((blockInterchange ((lunitInv Y ⊗ₘ 𝟙 K) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K)) m).hom ≫
          (tensorFun B).map₂ ((frontMerge C Y K).hom ×ₘ 𝟙 (𝟙 Q)) ▷ (𝟙 (((A ⊗ A') ⊗ Y) ⊗ K) ⊗ₘ m)) := by
        rw [hN]
    _ = (α_ _ _ _).inv ≫ (blockInterchange (lunitInv Y ⊗ₘ 𝟙 K) m).hom ▷ (((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        ((lunitInv Y ⊗ₘ 𝟙 K) ⊗ₘ 𝟙 Q) ◁ (blockInterchange ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K) m).hom ≫ (α_ _ _ _).inv ≫
        ((tensorRightComp (lunitInv Y ⊗ₘ 𝟙 K) ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K) Q).hom ≫
          (tensorFun B).map₂ ((frontMerge C Y K).hom ×ₘ 𝟙 (𝟙 Q))) ▷ (𝟙 (((A ⊗ A') ⊗ Y) ⊗ K) ⊗ₘ m) := by
        rw [hF]
        simp only [Category.assoc, whiskerLeft_hom_inv_assoc, comp_whiskerRight]
    _ = (α_ _ _ _).inv ≫ (blockInterchange (lunitInv Y ⊗ₘ 𝟙 K) m).hom ▷ (((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        ((lunitInv Y ⊗ₘ 𝟙 K) ⊗ₘ 𝟙 Q) ◁ (blockInterchange ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K) m).hom ≫ (α_ _ _ _).inv ≫
        ((frontStep (W := Q) C).hom ≫
          (tensorRightComp₃ (lunitInv (Y ⊗ K)) (C ⊗ₘ 𝟙 (Y ⊗ K)) (assocInv (A ⊗ A') Y K) Q).hom) ▷
          (𝟙 (((A ⊗ A') ⊗ Y) ⊗ K) ⊗ₘ m) := by
        rw [hSQ]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = _ := by
        symm
        calc _ = 𝟙 _ ⊗≫ (blockInterchange (lunitInv Y ⊗ₘ 𝟙 K) m).hom ▷ (((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K) ⊗ₘ 𝟙 W) ⊗≫
              ((lunitInv Y ⊗ₘ 𝟙 K) ⊗ₘ 𝟙 Q) ◁ (blockInterchange ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K) m).hom ⊗≫
              (frontStep (W := Q) C).hom ▷ (𝟙 (((A ⊗ A') ⊗ Y) ⊗ K) ⊗ₘ m) ⊗≫
              (lunitInv (Y ⊗ K) ⊗ₘ 𝟙 Q) ◁ (((C ⊗ₘ 𝟙 (Y ⊗ K)) ⊗ₘ 𝟙 Q) ◁ (blockInterchange (assocInv (A ⊗ A') Y K) m).inv ≫
                ((C ⊗ₘ 𝟙 (Y ⊗ K)) ⊗ₘ 𝟙 Q) ◁ (blockInterchange (assocInv (A ⊗ A') Y K) m).hom) ⊗≫
              (tensorRightComp₃ (lunitInv (Y ⊗ K)) (C ⊗ₘ 𝟙 (Y ⊗ K)) (assocInv (A ⊗ A') Y K) Q).hom ▷
                (𝟙 (((A ⊗ A') ⊗ Y) ⊗ K) ⊗ₘ m) ⊗≫ 𝟙 _ := by
              bicategory
          _ = _ := by
              rw [whiskerLeft_inv_hom, whiskerLeft_id]
              bicategory

end FrontPassive

section SlotR

/-- The slot `− ⊗ U_Q` on 2-cells: `⊗` applied to `(θ, 𝟙)` (a plain function, so that its composition and whiskering laws rewrite without the
seams of the pseudofunctor `tensorRight Q`). -/
def slotR (Q : B) {X Y : B} {f g : X ⟶ Y} (θ : f ⟶ g) : f ⊗ₘ 𝟙 Q ⟶ g ⊗ₘ 𝟙 Q :=
  (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 Q))

variable (Q : B)

theorem slotR_comp {X Y : B} {f g h : X ⟶ Y} (η : f ⟶ g) (θ : g ⟶ h) : slotR Q (η ≫ θ) = slotR Q η ≫ slotR Q θ := by
  unfold slotR
  rw [← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext rfl (Category.comp_id _).symm

theorem slotR_whiskerLeft {X Y Z : B} (f : X ⟶ Y) {g h : Y ⟶ Z} (η : g ⟶ h) :
    slotR Q (f ◁ η) = (tensorRightComp f g Q).inv ≫ (f ⊗ₘ 𝟙 Q) ◁ slotR Q η ≫ (tensorRightComp f h Q).hom :=
  tensorRight_map₂_whiskerLeft_weak f η Q

theorem slotR_whiskerRight {X Y Z : B} {f g : X ⟶ Y} (η : f ⟶ g) (h : Y ⟶ Z) :
    slotR Q (η ▷ h) = (tensorRightComp f h Q).inv ≫ slotR Q η ▷ (h ⊗ₘ 𝟙 Q) ≫ (tensorRightComp g h Q).hom :=
  tensorRight_map₂_whiskerRight_weak η h Q

theorem slotR_associator {X₀ X₁ X₂ X₃ : B} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (h : X₂ ⟶ X₃) :
    slotR Q (α_ f g h).hom =
      (tensorRightComp (f ≫ g) h Q).inv ≫ (tensorRightComp f g Q).inv ▷ (h ⊗ₘ 𝟙 Q) ≫ (α_ _ _ _).hom ≫
        (f ⊗ₘ 𝟙 Q) ◁ (tensorRightComp g h Q).hom ≫ (tensorRightComp f (g ≫ h) Q).hom :=
  tensorRight_map₂_associator f g h Q

theorem slotR_associator_inv {X₀ X₁ X₂ X₃ : B} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (h : X₂ ⟶ X₃) :
    slotR Q (α_ f g h).inv =
      (tensorRightComp f (g ≫ h) Q).inv ≫ (f ⊗ₘ 𝟙 Q) ◁ (tensorRightComp g h Q).inv ≫ (α_ _ _ _).inv ≫
        (tensorRightComp f g Q).hom ▷ (h ⊗ₘ 𝟙 Q) ≫ (tensorRightComp (f ≫ g) h Q).hom :=
  tensorRight_map₂_associator_inv f g h Q

/-- `frontStep` through `slotR`. -/
theorem frontStep_hom_eq_slotR {A A' Y K : B} (C : unitObj B ⟶ A ⊗ A') :
    (frontStep (W := Q) C).hom =
      (tensorRightComp (lunitInv Y ⊗ₘ 𝟙 K) ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K) Q).hom ≫ slotR Q (frontMerge C Y K).hom ≫
        (tensorRightComp₃ (lunitInv (Y ⊗ K)) (C ⊗ₘ 𝟙 (Y ⊗ K)) (assocInv (A ⊗ A') Y K) Q).inv := by
  rw [frontStep_hom_eq]; rfl

/-- `k2Gen` through `slotR`. -/
theorem k2Gen_hom_slotR {X Y : B} (x : X ⟶ Y) :
    (k2Gen Q x).hom =
      (tensorRightComp x (lunitInv Y) Q).hom ≫ slotR Q (lunitInvNaturalityWeak x).hom ≫
        (tensorRightComp (lunitInv X) (𝟙 (unitObj B) ⊗ₘ x) Q).inv := by
  simp only [k2Gen, Iso.trans_hom]
  rfl

/-- `k3Gen` through `slotR`. -/
theorem k3Gen_hom_slotR {A A' X Y : B} (C : unitObj B ⟶ A ⊗ A') (x : X ⟶ Y) :
    (k3Gen C x Q).hom =
      (tensorRightComp (𝟙 (unitObj B) ⊗ₘ x) (C ⊗ₘ 𝟙 Y) Q).hom ≫ slotR Q (blockInterchange C x).hom ≫
        (tensorRightComp (C ⊗ₘ 𝟙 X) (𝟙 (A ⊗ A') ⊗ₘ x) Q).inv :=
  k3Gen_hom C x Q

end SlotR

section SlotLift

variable {A A' X Y K Q : B} (C : unitObj B ⟶ A ⊗ A') (x : X ⟶ Y ⊗ K)

/-- **The slot lift of `passFront`**: `frontStep` (strand `Q`) under `x ⊗ U_Q` and `passFront C (x ⊗ U_Q)` before `a• ⊗ U` equal the merge of
`x` with the two front letters in the slot (`tensorRightComp`), `passFront C x` carried through `− ⊗ U_Q`, the split of the four letters of the
result (`tensorRightComp⁻¹`), the front read at `X ⊗ Q` (`frontMerge C X Q`), and `a•` past `(U ⊗ x) ⊗ U` (`k8Gen`). -/
theorem passFront_slot_lift :
    (𝟙 _ ⊗≫ (x ⊗ₘ 𝟙 Q) ◁ (frontStep (W := Q) C).hom ⊗≫ (passFront C (x ⊗ₘ 𝟙 Q)).hom ▷ (assocInv (A ⊗ A') Y K ⊗ₘ 𝟙 Q) ⊗≫ 𝟙 _ :
      (x ⊗ₘ 𝟙 Q) ≫ ((lunitInv Y ⊗ₘ 𝟙 K) ⊗ₘ 𝟙 Q) ≫ (((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K) ⊗ₘ 𝟙 Q) ⟶
        lunitInv (X ⊗ Q) ≫ (C ⊗ₘ 𝟙 (X ⊗ Q)) ≫ (𝟙 (A ⊗ A') ⊗ₘ (x ⊗ₘ 𝟙 Q)) ≫ assocInv (A ⊗ A') (Y ⊗ K) Q ≫
          (assocInv (A ⊗ A') Y K ⊗ₘ 𝟙 Q)) =
      𝟙 _ ⊗≫ (x ⊗ₘ 𝟙 Q) ◁ (tensorRightComp (lunitInv Y ⊗ₘ 𝟙 K) ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K) Q).hom ⊗≫
        ((tensorRightComp x ((lunitInv Y ⊗ₘ 𝟙 K) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K)) Q).hom ≫ slotR Q (passFront C x).hom ≫
          (tensorRightComp (lunitInv X) ((C ⊗ₘ 𝟙 X) ≫ (𝟙 (A ⊗ A') ⊗ₘ x) ≫ assocInv (A ⊗ A') Y K) Q).inv) ⊗≫
        (lunitInv X ⊗ₘ 𝟙 Q) ◁ (tensorRightComp (C ⊗ₘ 𝟙 X) ((𝟙 (A ⊗ A') ⊗ₘ x) ≫ assocInv (A ⊗ A') Y K) Q).inv ⊗≫
        (lunitInv X ⊗ₘ 𝟙 Q) ◁ (((C ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Q) ◁ (tensorRightComp (𝟙 (A ⊗ A') ⊗ₘ x) (assocInv (A ⊗ A') Y K) Q).inv) ⊗≫
        (frontMerge C X Q).hom ▷ (((𝟙 (A ⊗ A') ⊗ₘ x) ⊗ₘ 𝟙 Q) ≫ (assocInv (A ⊗ A') Y K ⊗ₘ 𝟙 Q)) ⊗≫
        lunitInv (X ⊗ Q) ◁ ((C ⊗ₘ 𝟙 (X ⊗ Q)) ◁ ((k8Gen (A ⊗ A') x Q).hom ▷ (assocInv (A ⊗ A') Y K ⊗ₘ 𝟙 Q))) ⊗≫ 𝟙 _ := by
  -- the pass at `x` with its cells and the associators of `⊙` written out
  have hP : (passFront C x).hom =
      x ◁ (frontMerge C Y K).hom ≫ x ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ▷ assocInv (A ⊗ A') Y K ≫
        ((lunitInvNaturalityWeak x).hom ▷ (C ⊗ₘ 𝟙 (Y ⊗ K))) ▷ assocInv (A ⊗ A') Y K ≫
        (α_ _ _ _).hom ▷ assocInv (A ⊗ A') Y K ≫ (lunitInv X ◁ (blockInterchange C x).hom) ▷ assocInv (A ⊗ A') Y K ≫
        (α_ _ _ _).hom ≫ lunitInv X ◁ (α_ _ _ _).hom := by
    rw [passFront_hom, passCore_hom]
    simp only [comp_whiskerRight, Category.assoc]
  rw [passFront_tensorRight C x Q, frontStep_hom_eq_slotR, k2Gen_hom_slotR, k3Gen_hom_slotR, hP]
  simp only [slotR_comp, slotR_whiskerLeft, slotR_whiskerRight, slotR_associator, slotR_associator_inv, tensorRightComp₃, Iso.trans_inv,
    whiskerLeftIso_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc,
    hom_inv_whiskerRight_assoc]
  symm
  -- the three cancelling pairs of tensorators, grouped
  calc _ = 𝟙 _ ⊗≫ (x ⊗ₘ 𝟙 Q) ◁ (tensorRightComp (lunitInv Y ⊗ₘ 𝟙 K) ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K) Q).hom ⊗≫
        (x ⊗ₘ 𝟙 Q) ◁ slotR Q (frontMerge C Y K).hom ⊗≫
        (x ⊗ₘ 𝟙 Q) ◁ (tensorRightComp (lunitInv (Y ⊗ K)) ((C ⊗ₘ 𝟙 (Y ⊗ K)) ≫ assocInv (A ⊗ A') Y K) Q).inv ⊗≫
        (x ⊗ₘ 𝟙 Q) ◁ ((lunitInv (Y ⊗ K) ⊗ₘ 𝟙 Q) ◁ (tensorRightComp (C ⊗ₘ 𝟙 (Y ⊗ K)) (assocInv (A ⊗ A') Y K) Q).inv) ⊗≫
        (x ⊗ₘ 𝟙 Q) ◁ (((tensorRightComp (lunitInv (Y ⊗ K)) (C ⊗ₘ 𝟙 (Y ⊗ K)) Q).hom ≫
          (tensorRightComp (lunitInv (Y ⊗ K)) (C ⊗ₘ 𝟙 (Y ⊗ K)) Q).inv) ▷ (assocInv (A ⊗ A') Y K ⊗ₘ 𝟙 Q)) ⊗≫
        ((tensorRightComp x (lunitInv (Y ⊗ K)) Q).hom ▷ ((C ⊗ₘ 𝟙 (Y ⊗ K)) ⊗ₘ 𝟙 Q)) ▷ (assocInv (A ⊗ A') Y K ⊗ₘ 𝟙 Q) ⊗≫
        (slotR Q (lunitInvNaturalityWeak x).hom ▷ ((C ⊗ₘ 𝟙 (Y ⊗ K)) ⊗ₘ 𝟙 Q)) ▷ (assocInv (A ⊗ A') Y K ⊗ₘ 𝟙 Q) ⊗≫
        ((tensorRightComp (lunitInv X) (𝟙 (unitObj B) ⊗ₘ x) Q).inv ▷ ((C ⊗ₘ 𝟙 (Y ⊗ K)) ⊗ₘ 𝟙 Q)) ▷ (assocInv (A ⊗ A') Y K ⊗ₘ 𝟙 Q) ⊗≫
        ((lunitInv X ⊗ₘ 𝟙 Q) ◁ (tensorRightComp (𝟙 (unitObj B) ⊗ₘ x) (C ⊗ₘ 𝟙 (Y ⊗ K)) Q).hom) ▷ (assocInv (A ⊗ A') Y K ⊗ₘ 𝟙 Q) ⊗≫
        ((lunitInv X ⊗ₘ 𝟙 Q) ◁ slotR Q (blockInterchange C x).hom) ▷ (assocInv (A ⊗ A') Y K ⊗ₘ 𝟙 Q) ⊗≫
        ((lunitInv X ⊗ₘ 𝟙 Q) ◁ (tensorRightComp (C ⊗ₘ 𝟙 X) (𝟙 (A ⊗ A') ⊗ₘ x) Q).inv) ▷ (assocInv (A ⊗ A') Y K ⊗ₘ 𝟙 Q) ⊗≫
        ((lunitInv X ⊗ₘ 𝟙 Q) ◁ (((C ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Q) ◁ (tensorRightComp (𝟙 (A ⊗ A') ⊗ₘ x) (assocInv (A ⊗ A') Y K) Q).hom) ≫
          (lunitInv X ⊗ₘ 𝟙 Q) ◁ (tensorRightComp (C ⊗ₘ 𝟙 X) ((𝟙 (A ⊗ A') ⊗ₘ x) ≫ assocInv (A ⊗ A') Y K) Q).hom ≫
          (tensorRightComp (lunitInv X) ((C ⊗ₘ 𝟙 X) ≫ (𝟙 (A ⊗ A') ⊗ₘ x) ≫ assocInv (A ⊗ A') Y K) Q).hom ≫
          (tensorRightComp (lunitInv X) ((C ⊗ₘ 𝟙 X) ≫ (𝟙 (A ⊗ A') ⊗ₘ x) ≫ assocInv (A ⊗ A') Y K) Q).inv ≫
          (lunitInv X ⊗ₘ 𝟙 Q) ◁ (tensorRightComp (C ⊗ₘ 𝟙 X) ((𝟙 (A ⊗ A') ⊗ₘ x) ≫ assocInv (A ⊗ A') Y K) Q).inv ≫
          (lunitInv X ⊗ₘ 𝟙 Q) ◁ (((C ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Q) ◁ (tensorRightComp (𝟙 (A ⊗ A') ⊗ₘ x) (assocInv (A ⊗ A') Y K) Q).inv)) ⊗≫
        (frontMerge C X Q).hom ▷ (((𝟙 (A ⊗ A') ⊗ₘ x) ⊗ₘ 𝟙 Q) ≫ (assocInv (A ⊗ A') Y K ⊗ₘ 𝟙 Q)) ⊗≫
        lunitInv (X ⊗ Q) ◁ ((C ⊗ₘ 𝟙 (X ⊗ Q)) ◁ ((k8Gen (A ⊗ A') x Q).hom ▷ (assocInv (A ⊗ A') Y K ⊗ₘ 𝟙 Q))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        simp only [Iso.hom_inv_id, Iso.hom_inv_id_assoc, id_whiskerRight, whiskerLeft_id, ← whiskerLeft_comp]
        bicategory

end SlotLift

end Cattrace.MonoidalBicategory
