import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevSlotFormsMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeCompFirst
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeCompRightInv
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPasting
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPastingLeft
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCellsComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCellsComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevSlotLift

/-!
# MIRROR — The front under a passive letter (G1, step (E), the pass calculus)

DAG node `lem_three_block_openings_sort_bot_upper_levels_coev` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of lv's
`SortBotLevelsCoevSlotLift` (b036f36c), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; the front under a passive letter).
The Lean text is authoritative; the paragraph below is lv's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). Prepared in su's sandbox (lean/.sandbox/G2/sort_upper) to land right behind the lower module.

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). A letter `U_{Y⊗K} ⊗ m` acting on the strand passes the two front letters
`(L•_Y ⊗ U_K) ⊗ U`, `((C ⊗ U_Y) ⊗ U_K) ⊗ U` by two interchanges (as `nestedCoevLHSMirror` does, cells (11), (17)), or the merged front
`L•_{Y⊗K} ⊗ U`, `(C ⊗ U_{Y⊗K}) ⊗ U` by two interchanges (as `passFront_tensorLeft` does); `frontStep` (the merge of the front) connects the two,
with the interchange of `m` with `a_{A⊗A',Y,K} ⊗ U` closing (`frontStep_tensorLeft_pass`): the interchange is natural in its first 1-cell
(`blockInterchange_inv_natural_right_weak` at `frontMerge`) and splits along composites (`blockInterchange_comp_right_inv`), `frontStep` being the slot lift of
`frontMerge` (`frontStep_hom_eq`).
Source: Campbell–Ponto, proof of Proposition 6.11.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section FrontPassive

variable {A A' Y K Q W : B} (C : unitObj B ⟶ A' ⊗ A) (m : Q ⟶ W)

section InvNaturalRight

variable {X X' Y Y' : B} (g : Y ⟶ Y') {f f' : X ⟶ X'} (φ : f ⟶ f')

/-- BRICK — the inverse form of `blockInterchange_natural_right`: the interchange cell `(blockInterchange g f).inv : (g ⊗ U) ⊙ (U ⊗ f) ⟶
(U ⊗ f) ⊙ (g ⊗ U)` is natural in its second argument. The mirror of su's landed `blockInterchange_inv_natural_left_weak`
(`SortBotLevelsCoevPextMirror`), needed where lv's `SortBotLevelsCoevSlotLift` uses the library's `blockInterchange_natural_left`
(the dictionary: `blockInterchange_natural_left φ g ↦ blockInterchange_inv_natural_right_weak g φ`). Registered in G2's BRICKS.md. -/
theorem blockInterchange_inv_natural_right_weak :
    (g ⊗ₘ 𝟙 X) ◁ (tensorFun B).map₂ (𝟙 (𝟙 Y') ×ₘ φ) ≫ (blockInterchange g f').inv =
      (blockInterchange g f).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ φ) ▷ (g ⊗ₘ 𝟙 X') := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (blockInterchange_natural_right g φ).symm

end InvNaturalRight

/-- Mirror of `frontStep_tensorLeft_pass` (`SortBotLevelsCoevSlotLift`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The merged front passes a passive letter as the unmerged one does.** `frontStepMirror` (strand `W`) under `U_{Y⊗K} ⊗ m`, then the interchanges of `m`
with the merged letters `L•_{Y⊗K} ⊗ U`, `(C ⊗ U_{Y⊗K}) ⊗ U`, equal the interchanges of `m` with the unmerged letters `(L•_Y ⊗ U_K) ⊗ U`,
`((C ⊗ U_Y) ⊗ U_K) ⊗ U`, then `frontStepMirror` (strand `Q`), then the interchange of `m` with `a_{A⊗A',Y,K} ⊗ U` inverted. -/
theorem frontStepMirror_tensorLeft_pass :
    (m ⊗ₘ 𝟙 (K ⊗ Y)) ◁ (frontStepMirror (W := W) C).hom ≫ (α_ _ _ _).inv ≫ (blockInterchange m (runitInv (K ⊗ Y))).inv ▷ ((𝟙 W ⊗ₘ (𝟙 (K ⊗ Y) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ assoc K Y (A' ⊗ A))) ≫ (α_ _ _ _).hom ≫ (𝟙 Q ⊗ₘ runitInv (K ⊗ Y)) ◁ ((α_ _ _ _).inv ≫ (blockInterchange m (𝟙 (K ⊗ Y) ⊗ₘ C)).inv ▷ (𝟙 W ⊗ₘ assoc K Y (A' ⊗ A)) ≫ (α_ _ _ _).hom) =
      (α_ _ _ _).inv ≫ (blockInterchange m (𝟙 K ⊗ₘ runitInv Y)).inv ▷ (𝟙 W ⊗ₘ (𝟙 K ⊗ₘ (𝟙 Y ⊗ₘ C))) ≫ (α_ _ _ _).hom ≫ (𝟙 Q ⊗ₘ (𝟙 K ⊗ₘ runitInv Y)) ◁ (blockInterchange m (𝟙 K ⊗ₘ (𝟙 Y ⊗ₘ C))).inv ≫ (α_ _ _ _).inv ≫ (frontStepMirror (W := Q) C).hom ▷ (m ⊗ₘ 𝟙 (K ⊗ (Y ⊗ (A' ⊗ A)))) ≫ (α_ _ _ _).hom ≫ (𝟙 Q ⊗ₘ runitInv (K ⊗ Y)) ◁ ((α_ _ _ _).hom ≫ (𝟙 Q ⊗ₘ (𝟙 (K ⊗ Y) ⊗ₘ C)) ◁ (blockInterchange m (assoc K Y (A' ⊗ A))).hom) := by
  -- `frontStepMirror` at both strands as the slot lift of `frontMergeMirror`
  have hSW : (frontStepMirror (W := W) C).hom = (tensorLeftComp W (𝟙 K ⊗ₘ runitInv Y) (𝟙 K ⊗ₘ (𝟙 Y ⊗ₘ C))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (frontMergeMirror C Y K).hom) ≫ (tensorLeftComp₃ W (runitInv (K ⊗ Y)) (𝟙 (K ⊗ Y) ⊗ₘ C) (assoc K Y (A' ⊗ A))).inv := by
    rw [frontStepMirror_hom_eq]; simp only [PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  have hSQ : (frontStepMirror (W := Q) C).hom = (tensorLeftComp Q (𝟙 K ⊗ₘ runitInv Y) (𝟙 K ⊗ₘ (𝟙 Y ⊗ₘ C))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Q) ×ₘ (frontMergeMirror C Y K).hom) ≫ (tensorLeftComp₃ Q (runitInv (K ⊗ Y)) (𝟙 (K ⊗ Y) ⊗ₘ C) (assoc K Y (A' ⊗ A))).inv := by
    rw [frontStepMirror_hom_eq]; simp only [PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  -- the interchange with `m` is natural in the front
  have hN := blockInterchange_inv_natural_right_weak m (frontMergeMirror C Y K).hom
  -- the interchanges with the composite fronts split along the letters
  have hF := blockInterchange_comp_right_inv m (𝟙 K ⊗ₘ runitInv Y) (𝟙 K ⊗ₘ (𝟙 Y ⊗ₘ C))
  have hG : (blockInterchange m (runitInv (K ⊗ Y) ≫ (𝟙 (K ⊗ Y) ⊗ₘ C) ≫ assoc K Y (A' ⊗ A))).inv = (m ⊗ₘ 𝟙 (K ⊗ Y)) ◁ (tensorLeftComp₃ W (runitInv (K ⊗ Y)) (𝟙 (K ⊗ Y) ⊗ₘ C) (assoc K Y (A' ⊗ A))).inv ≫ 𝟙 _ ⊗≫ (blockInterchange m (runitInv (K ⊗ Y))).inv ▷ ((𝟙 W ⊗ₘ (𝟙 (K ⊗ Y) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ assoc K Y (A' ⊗ A))) ⊗≫ (𝟙 Q ⊗ₘ runitInv (K ⊗ Y)) ◁ ((blockInterchange m (𝟙 (K ⊗ Y) ⊗ₘ C)).inv ▷ (𝟙 W ⊗ₘ assoc K Y (A' ⊗ A))) ⊗≫ ((𝟙 Q ⊗ₘ runitInv (K ⊗ Y)) ≫ (𝟙 Q ⊗ₘ (𝟙 (K ⊗ Y) ⊗ₘ C))) ◁ (blockInterchange m (assoc K Y (A' ⊗ A))).inv ⊗≫ 𝟙 _ ≫ (tensorLeftComp₃ Q (runitInv (K ⊗ Y)) (𝟙 (K ⊗ Y) ⊗ₘ C) (assoc K Y (A' ⊗ A))).hom ▷ (m ⊗ₘ 𝟙 (K ⊗ (Y ⊗ (A' ⊗ A)))) := by
    rw [blockInterchange_comp_right_inv m (runitInv (K ⊗ Y)) ((𝟙 (K ⊗ Y) ⊗ₘ C) ≫ assoc K Y (A' ⊗ A)), blockInterchange_comp_right_inv m (𝟙 (K ⊗ Y) ⊗ₘ C) (assoc K Y (A' ⊗ A))]
    calc _ = 𝟙 _ ⊗≫
          (m ⊗ₘ 𝟙 (K ⊗ Y)) ◁ (tensorLeftComp W (runitInv (K ⊗ Y)) ((𝟙 (K ⊗ Y) ⊗ₘ C) ≫ assoc K Y (A' ⊗ A))).inv ⊗≫
          ((blockInterchange m (runitInv (K ⊗ Y))).inv ▷ (𝟙 W ⊗ₘ ((𝟙 (K ⊗ Y) ⊗ₘ C) ≫ assoc K Y (A' ⊗ A))) ≫ ((𝟙 Q ⊗ₘ runitInv (K ⊗ Y)) ≫ (m ⊗ₘ 𝟙 ((K ⊗ Y) ⊗ unitObj B))) ◁ (tensorLeftComp W (𝟙 (K ⊗ Y) ⊗ₘ C) (assoc K Y (A' ⊗ A))).inv) ⊗≫
          (𝟙 Q ⊗ₘ runitInv (K ⊗ Y)) ◁ ((blockInterchange m (𝟙 (K ⊗ Y) ⊗ₘ C)).inv ▷ (𝟙 W ⊗ₘ assoc K Y (A' ⊗ A))) ⊗≫
          ((𝟙 Q ⊗ₘ runitInv (K ⊗ Y)) ≫ (𝟙 Q ⊗ₘ (𝟙 (K ⊗ Y) ⊗ₘ C))) ◁ (blockInterchange m (assoc K Y (A' ⊗ A))).inv ⊗≫
          (𝟙 Q ⊗ₘ runitInv (K ⊗ Y)) ◁ ((tensorLeftComp Q (𝟙 (K ⊗ Y) ⊗ₘ C) (assoc K Y (A' ⊗ A))).hom ▷ (m ⊗ₘ 𝟙 (K ⊗ (Y ⊗ (A' ⊗ A))))) ⊗≫
          (tensorLeftComp Q (runitInv (K ⊗ Y)) ((𝟙 (K ⊗ Y) ⊗ₘ C) ≫ assoc K Y (A' ⊗ A))).hom ▷ (m ⊗ₘ 𝟙 (K ⊗ (Y ⊗ (A' ⊗ A)))) ⊗≫
          𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫
            (m ⊗ₘ 𝟙 (K ⊗ Y)) ◁ (tensorLeftComp W (runitInv (K ⊗ Y)) ((𝟙 (K ⊗ Y) ⊗ₘ C) ≫ assoc K Y (A' ⊗ A))).inv ⊗≫
            (((m ⊗ₘ 𝟙 (K ⊗ Y)) ≫ (𝟙 W ⊗ₘ runitInv (K ⊗ Y))) ◁ (tensorLeftComp W (𝟙 (K ⊗ Y) ⊗ₘ C) (assoc K Y (A' ⊗ A))).inv ≫ (blockInterchange m (runitInv (K ⊗ Y))).inv ▷ ((𝟙 W ⊗ₘ (𝟙 (K ⊗ Y) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ assoc K Y (A' ⊗ A)))) ⊗≫
            (𝟙 Q ⊗ₘ runitInv (K ⊗ Y)) ◁ ((blockInterchange m (𝟙 (K ⊗ Y) ⊗ₘ C)).inv ▷ (𝟙 W ⊗ₘ assoc K Y (A' ⊗ A))) ⊗≫
            ((𝟙 Q ⊗ₘ runitInv (K ⊗ Y)) ≫ (𝟙 Q ⊗ₘ (𝟙 (K ⊗ Y) ⊗ₘ C))) ◁ (blockInterchange m (assoc K Y (A' ⊗ A))).inv ⊗≫
            (𝟙 Q ⊗ₘ runitInv (K ⊗ Y)) ◁ ((tensorLeftComp Q (𝟙 (K ⊗ Y) ⊗ₘ C) (assoc K Y (A' ⊗ A))).hom ▷ (m ⊗ₘ 𝟙 (K ⊗ (Y ⊗ (A' ⊗ A))))) ⊗≫
            (tensorLeftComp Q (runitInv (K ⊗ Y)) ((𝟙 (K ⊗ Y) ⊗ₘ C) ≫ assoc K Y (A' ⊗ A))).hom ▷ (m ⊗ₘ 𝟙 (K ⊗ (Y ⊗ (A' ⊗ A)))) ⊗≫
            𝟙 _ := by
          rw [← whisker_exchange]
      _ = _ := by
          simp only [tensorLeftComp₃, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
          bicategory
  -- the main computation: compose both sides with the interchange of `m` with `a• ⊗ U` and the merge of the three letters
  rw [← Iso.cancel_iso_hom_right _ _ (whiskerLeftIso (𝟙 Q ⊗ₘ runitInv (K ⊗ Y)) (whiskerLeftIso (𝟙 Q ⊗ₘ (𝟙 (K ⊗ Y) ⊗ₘ C)) (blockInterchange m (assoc K Y (A' ⊗ A))).symm) ≪≫ whiskerLeftIso (𝟙 Q ⊗ₘ runitInv (K ⊗ Y)) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (tensorLeftComp₃ Q (runitInv (K ⊗ Y)) (𝟙 (K ⊗ Y) ⊗ₘ C) (assoc K Y (A' ⊗ A))) (m ⊗ₘ 𝟙 (K ⊗ (Y ⊗ (A' ⊗ A)))))]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  calc _ = (m ⊗ₘ 𝟙 (K ⊗ Y)) ◁ (tensorLeftComp W (𝟙 K ⊗ₘ runitInv Y) (𝟙 K ⊗ₘ (𝟙 Y ⊗ₘ C))).hom ≫ ((m ⊗ₘ 𝟙 (K ⊗ Y)) ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (frontMergeMirror C Y K).hom) ≫ (blockInterchange m (runitInv (K ⊗ Y) ≫ (𝟙 (K ⊗ Y) ⊗ₘ C) ≫ assoc K Y (A' ⊗ A))).inv) := by
        rw [hSW, hG]
        simp only [Category.assoc, whiskerLeft_comp]
        bicategory
    _ = (m ⊗ₘ 𝟙 (K ⊗ Y)) ◁ (tensorLeftComp W (𝟙 K ⊗ₘ runitInv Y) (𝟙 K ⊗ₘ (𝟙 Y ⊗ₘ C))).hom ≫ ((blockInterchange m ((𝟙 K ⊗ₘ runitInv Y) ≫ (𝟙 K ⊗ₘ (𝟙 Y ⊗ₘ C)))).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 Q) ×ₘ (frontMergeMirror C Y K).hom) ▷ (m ⊗ₘ 𝟙 (K ⊗ (Y ⊗ (A' ⊗ A))))) := by
        rw [hN]
    _ = (α_ _ _ _).inv ≫ (blockInterchange m (𝟙 K ⊗ₘ runitInv Y)).inv ▷ (𝟙 W ⊗ₘ (𝟙 K ⊗ₘ (𝟙 Y ⊗ₘ C))) ≫ (α_ _ _ _).hom ≫ (𝟙 Q ⊗ₘ (𝟙 K ⊗ₘ runitInv Y)) ◁ (blockInterchange m (𝟙 K ⊗ₘ (𝟙 Y ⊗ₘ C))).inv ≫ (α_ _ _ _).inv ≫ ((tensorLeftComp Q (𝟙 K ⊗ₘ runitInv Y) (𝟙 K ⊗ₘ (𝟙 Y ⊗ₘ C))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Q) ×ₘ (frontMergeMirror C Y K).hom)) ▷ (m ⊗ₘ 𝟙 (K ⊗ (Y ⊗ (A' ⊗ A)))) := by
        rw [hF]
        simp only [Category.assoc, whiskerLeft_hom_inv_assoc, comp_whiskerRight]
    _ = (α_ _ _ _).inv ≫ (blockInterchange m (𝟙 K ⊗ₘ runitInv Y)).inv ▷ (𝟙 W ⊗ₘ (𝟙 K ⊗ₘ (𝟙 Y ⊗ₘ C))) ≫ (α_ _ _ _).hom ≫ (𝟙 Q ⊗ₘ (𝟙 K ⊗ₘ runitInv Y)) ◁ (blockInterchange m (𝟙 K ⊗ₘ (𝟙 Y ⊗ₘ C))).inv ≫ (α_ _ _ _).inv ≫ ((frontStepMirror (W := Q) C).hom ≫ (tensorLeftComp₃ Q (runitInv (K ⊗ Y)) (𝟙 (K ⊗ Y) ⊗ₘ C) (assoc K Y (A' ⊗ A))).hom) ▷ (m ⊗ₘ 𝟙 (K ⊗ (Y ⊗ (A' ⊗ A)))) := by
        rw [hSQ]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = _ := by
        symm
        calc _ = 𝟙 _ ⊗≫
              (blockInterchange m (𝟙 K ⊗ₘ runitInv Y)).inv ▷ (𝟙 W ⊗ₘ (𝟙 K ⊗ₘ (𝟙 Y ⊗ₘ C))) ⊗≫
              (𝟙 Q ⊗ₘ (𝟙 K ⊗ₘ runitInv Y)) ◁ (blockInterchange m (𝟙 K ⊗ₘ (𝟙 Y ⊗ₘ C))).inv ⊗≫
              (frontStepMirror (W := Q) C).hom ▷ (m ⊗ₘ 𝟙 (K ⊗ (Y ⊗ (A' ⊗ A)))) ⊗≫
              (𝟙 Q ⊗ₘ runitInv (K ⊗ Y)) ◁ ((𝟙 Q ⊗ₘ (𝟙 (K ⊗ Y) ⊗ₘ C)) ◁ (blockInterchange m (assoc K Y (A' ⊗ A))).hom ≫ (𝟙 Q ⊗ₘ (𝟙 (K ⊗ Y) ⊗ₘ C)) ◁ (blockInterchange m (assoc K Y (A' ⊗ A))).inv) ⊗≫
              (tensorLeftComp₃ Q (runitInv (K ⊗ Y)) (𝟙 (K ⊗ Y) ⊗ₘ C) (assoc K Y (A' ⊗ A))).hom ▷ (m ⊗ₘ 𝟙 (K ⊗ (Y ⊗ (A' ⊗ A)))) ⊗≫
              𝟙 _ := by
              bicategory
          _ = _ := by
              rw [whiskerLeft_hom_inv]; rw [whiskerLeft_id]
              bicategory

end FrontPassive

section SlotR

/-- Mirror of `slotR` (`SortBotLevelsCoevSlotLift`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The slot `− ⊗ U_Q` on 2-cells: `⊗` applied to `(θ, 𝟙)` (a plain function, so that its composition and whiskering laws rewrite without the
seams of the pseudofunctor `tensorLeft Q`). -/
def slotRMirror (Q : B) {X Y : B} {f g : X ⟶ Y} (θ : f ⟶ g) :
    𝟙 Q ⊗ₘ f ⟶
      𝟙 Q ⊗ₘ g :=
  (tensorFun B).map₂ (𝟙 (𝟙 Q) ×ₘ θ)

variable (Q : B)

theorem slotRMirror_comp {X Y : B} {f g h : X ⟶ Y} (η : f ⟶ g) (θ : g ⟶ h) :
    slotRMirror Q (η ≫ θ) =
      slotRMirror Q η ≫ slotRMirror Q θ := by
  unfold slotRMirror
  rw [← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (Category.comp_id _).symm rfl

theorem slotRMirror_whiskerLeft {X Y Z : B} (f : X ⟶ Y) {g h : Y ⟶ Z} (η : g ⟶ h) :
    slotRMirror Q (f ◁ η) =
      (tensorLeftComp Q f g).inv ≫ (𝟙 Q ⊗ₘ f) ◁ slotRMirror Q η ≫ (tensorLeftComp Q f h).hom :=
  tensorLeft_map₂_whiskerLeft_weak Q f η

theorem slotRMirror_whiskerRight {X Y Z : B} {f g : X ⟶ Y} (η : f ⟶ g) (h : Y ⟶ Z) :
    slotRMirror Q (η ▷ h) =
      (tensorLeftComp Q f h).inv ≫ slotRMirror Q η ▷ (𝟙 Q ⊗ₘ h) ≫ (tensorLeftComp Q g h).hom :=
  tensorLeft_map₂_whiskerRight_weak Q η h

theorem slotRMirror_associator {X₀ X₁ X₂ X₃ : B} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (h : X₂ ⟶ X₃) :
    slotRMirror Q (α_ f g h).hom =
      (tensorLeftComp Q (f ≫ g) h).inv ≫ (tensorLeftComp Q f g).inv ▷ (𝟙 Q ⊗ₘ h) ≫ (α_ _ _ _).hom ≫ (𝟙 Q ⊗ₘ f) ◁ (tensorLeftComp Q g h).hom ≫ (tensorLeftComp Q f (g ≫ h)).hom :=
  tensorLeft_map₂_associator Q f g h

theorem slotRMirror_associator_inv {X₀ X₁ X₂ X₃ : B} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (h : X₂ ⟶ X₃) :
    slotRMirror Q (α_ f g h).inv =
      (tensorLeftComp Q f (g ≫ h)).inv ≫ (𝟙 Q ⊗ₘ f) ◁ (tensorLeftComp Q g h).inv ≫ (α_ _ _ _).inv ≫ (tensorLeftComp Q f g).hom ▷ (𝟙 Q ⊗ₘ h) ≫ (tensorLeftComp Q (f ≫ g) h).hom :=
  tensorLeft_map₂_associator_inv Q f g h

/-- Mirror of `frontStep_hom_eq_slotR` (`SortBotLevelsCoevSlotLift`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `frontStepMirror` through `slotRMirror`. -/
theorem frontStepMirror_hom_eq_slotR {A A' Y K : B} (C : unitObj B ⟶ A' ⊗ A) :
    (frontStepMirror (W := Q) C).hom =
      (tensorLeftComp Q (𝟙 K ⊗ₘ runitInv Y) (𝟙 K ⊗ₘ (𝟙 Y ⊗ₘ C))).hom ≫ slotRMirror Q (frontMergeMirror C Y K).hom ≫ (tensorLeftComp₃ Q (runitInv (K ⊗ Y)) (𝟙 (K ⊗ Y) ⊗ₘ C) (assoc K Y (A' ⊗ A))).inv := by
  rw [frontStepMirror_hom_eq]; rfl

/-- Mirror of `k2Gen_hom_slotR` (`SortBotLevelsCoevSlotLift`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `k2MirrorGen` through `slotRMirror`. -/
theorem k2GenMirror_hom_slotR {X Y : B} (x : X ⟶ Y) :
    (k2MirrorGen Q x).hom =
      (tensorLeftComp Q x (runitInv Y)).hom ≫ slotRMirror Q (runitInvNaturalityWeak x).hom ≫ (tensorLeftComp Q (runitInv X) (x ⊗ₘ 𝟙 (unitObj B))).inv := by
  simp only [k2MirrorGen, slotRMirror, Pseudofunctor.StrongTrans.postcompNaturality, tensorLeft_mapComp_eq]
  rfl

/-- Mirror of `k3Gen_hom_slotR` (`SortBotLevelsCoevSlotLift`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `k3MirrorGen` through `slotRMirror`. -/
theorem k3GenMirror_hom_slotR {A A' X Y : B} (C : unitObj B ⟶ A' ⊗ A) (x : X ⟶ Y) :
    (k3MirrorGen Q C x).hom =
      (tensorLeftComp Q (x ⊗ₘ 𝟙 (unitObj B)) (𝟙 Y ⊗ₘ C)).hom ≫ slotRMirror Q (blockInterchange x C).inv ≫ (tensorLeftComp Q (𝟙 X ⊗ₘ C) (x ⊗ₘ 𝟙 (A' ⊗ A))).inv := by
  simp only [k3MirrorGen, slotRMirror, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]

end SlotR

section SlotLift

variable {A A' X Y K Q : B} (C : unitObj B ⟶ A' ⊗ A) (x : X ⟶ K ⊗ Y)

/-- Mirror of `passFront_slot_lift` (`SortBotLevelsCoevSlotLift`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The slot lift of `passFrontMirror`**: `frontStepMirror` (strand `Q`) under `x ⊗ U_Q` and `passFrontMirror C (x ⊗ U_Q)` before `a ⊗ U` equal the merge of
`x` with the two front letters in the slot (`tensorLeftComp`), `passFrontMirror C x` carried through `− ⊗ U_Q`, the split of the four letters of the
result (`tensorLeftComp⁻¹`), the front read at `X ⊗ Q` (`frontMergeMirror C X Q`), and `a` past `(U ⊗ x) ⊗ U` (`k8MirrorGen`). -/
theorem passFrontMirror_slot_lift :
    (𝟙 _ ⊗≫ (𝟙 Q ⊗ₘ x) ◁ (frontStepMirror (W := Q) C).hom ⊗≫ (passFrontMirror C (𝟙 Q ⊗ₘ x)).hom ▷ (𝟙 Q ⊗ₘ assoc K Y (A' ⊗ A)) ⊗≫ 𝟙 _ : (𝟙 Q ⊗ₘ x) ≫ (𝟙 Q ⊗ₘ (𝟙 K ⊗ₘ runitInv Y)) ≫ (𝟙 Q ⊗ₘ (𝟙 K ⊗ₘ (𝟙 Y ⊗ₘ C))) ⟶ runitInv (Q ⊗ X) ≫ (𝟙 (Q ⊗ X) ⊗ₘ C) ≫ ((𝟙 Q ⊗ₘ x) ⊗ₘ 𝟙 (A' ⊗ A)) ≫ assoc Q (K ⊗ Y) (A' ⊗ A) ≫ (𝟙 Q ⊗ₘ assoc K Y (A' ⊗ A))) =
      𝟙 _ ⊗≫
      (𝟙 Q ⊗ₘ x) ◁ (tensorLeftComp Q (𝟙 K ⊗ₘ runitInv Y) (𝟙 K ⊗ₘ (𝟙 Y ⊗ₘ C))).hom ⊗≫
      ((tensorLeftComp Q x ((𝟙 K ⊗ₘ runitInv Y) ≫ (𝟙 K ⊗ₘ (𝟙 Y ⊗ₘ C)))).hom ≫ slotRMirror Q (passFrontMirror C x).hom ≫ (tensorLeftComp Q (runitInv X) ((𝟙 X ⊗ₘ C) ≫ (x ⊗ₘ 𝟙 (A' ⊗ A)) ≫ assoc K Y (A' ⊗ A))).inv) ⊗≫
      (𝟙 Q ⊗ₘ runitInv X) ◁ (tensorLeftComp Q (𝟙 X ⊗ₘ C) ((x ⊗ₘ 𝟙 (A' ⊗ A)) ≫ assoc K Y (A' ⊗ A))).inv ⊗≫
      (𝟙 Q ⊗ₘ runitInv X) ◁ ((𝟙 Q ⊗ₘ (𝟙 X ⊗ₘ C)) ◁ (tensorLeftComp Q (x ⊗ₘ 𝟙 (A' ⊗ A)) (assoc K Y (A' ⊗ A))).inv) ⊗≫
      (frontMergeMirror C X Q).hom ▷ ((𝟙 Q ⊗ₘ (x ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 Q ⊗ₘ assoc K Y (A' ⊗ A))) ⊗≫
      runitInv (Q ⊗ X) ◁ ((𝟙 (Q ⊗ X) ⊗ₘ C) ◁ ((k8MirrorGen Q x (A' ⊗ A)).hom ▷ (𝟙 Q ⊗ₘ assoc K Y (A' ⊗ A)))) ⊗≫
      𝟙 _ := by
  -- the pass at `x` with its cells and the associators of `⊙` written out
  have hP : (passFrontMirror C x).hom = x ◁ (frontMergeMirror C Y K).hom ≫ x ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ▷ assoc K Y (A' ⊗ A) ≫ ((runitInvNaturalityWeak x).hom ▷ (𝟙 (K ⊗ Y) ⊗ₘ C)) ▷ assoc K Y (A' ⊗ A) ≫ (α_ _ _ _).hom ▷ assoc K Y (A' ⊗ A) ≫ (runitInv X ◁ (blockInterchange x C).inv) ▷ assoc K Y (A' ⊗ A) ≫ (α_ _ _ _).hom ≫ runitInv X ◁ (α_ _ _ _).hom := by
    rw [passFrontMirror_hom, passCoreMirror_hom]
    simp only [comp_whiskerRight, Category.assoc]
  rw [passFrontMirror_tensorRight C x Q, frontStepMirror_hom_eq_slotR, k2GenMirror_hom_slotR, k3GenMirror_hom_slotR, hP]
  simp only [slotRMirror_comp, slotRMirror_whiskerLeft, slotRMirror_whiskerRight, slotRMirror_associator, slotRMirror_associator_inv, tensorLeftComp₃, Iso.trans_inv, whiskerLeftIso_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight_assoc]
  symm
  -- the three cancelling pairs of tensorators, grouped
  calc _ = 𝟙 _ ⊗≫
        (𝟙 Q ⊗ₘ x) ◁ (tensorLeftComp Q (𝟙 K ⊗ₘ runitInv Y) (𝟙 K ⊗ₘ (𝟙 Y ⊗ₘ C))).hom ⊗≫
        (𝟙 Q ⊗ₘ x) ◁ slotRMirror Q (frontMergeMirror C Y K).hom ⊗≫
        (𝟙 Q ⊗ₘ x) ◁ (tensorLeftComp Q (runitInv (K ⊗ Y)) ((𝟙 (K ⊗ Y) ⊗ₘ C) ≫ assoc K Y (A' ⊗ A))).inv ⊗≫
        (𝟙 Q ⊗ₘ x) ◁ ((𝟙 Q ⊗ₘ runitInv (K ⊗ Y)) ◁ (tensorLeftComp Q (𝟙 (K ⊗ Y) ⊗ₘ C) (assoc K Y (A' ⊗ A))).inv) ⊗≫
        (𝟙 Q ⊗ₘ x) ◁ (((tensorLeftComp Q (runitInv (K ⊗ Y)) (𝟙 (K ⊗ Y) ⊗ₘ C)).hom ≫ (tensorLeftComp Q (runitInv (K ⊗ Y)) (𝟙 (K ⊗ Y) ⊗ₘ C)).inv) ▷ (𝟙 Q ⊗ₘ assoc K Y (A' ⊗ A))) ⊗≫
        ((tensorLeftComp Q x (runitInv (K ⊗ Y))).hom ▷ (𝟙 Q ⊗ₘ (𝟙 (K ⊗ Y) ⊗ₘ C))) ▷ (𝟙 Q ⊗ₘ assoc K Y (A' ⊗ A)) ⊗≫
        (slotRMirror Q (runitInvNaturalityWeak x).hom ▷ (𝟙 Q ⊗ₘ (𝟙 (K ⊗ Y) ⊗ₘ C))) ▷ (𝟙 Q ⊗ₘ assoc K Y (A' ⊗ A)) ⊗≫
        ((tensorLeftComp Q (runitInv X) (x ⊗ₘ 𝟙 (unitObj B))).inv ▷ (𝟙 Q ⊗ₘ (𝟙 (K ⊗ Y) ⊗ₘ C))) ▷ (𝟙 Q ⊗ₘ assoc K Y (A' ⊗ A)) ⊗≫
        ((𝟙 Q ⊗ₘ runitInv X) ◁ (tensorLeftComp Q (x ⊗ₘ 𝟙 (unitObj B)) (𝟙 (K ⊗ Y) ⊗ₘ C)).hom) ▷ (𝟙 Q ⊗ₘ assoc K Y (A' ⊗ A)) ⊗≫
        ((𝟙 Q ⊗ₘ runitInv X) ◁ slotRMirror Q (blockInterchange x C).inv) ▷ (𝟙 Q ⊗ₘ assoc K Y (A' ⊗ A)) ⊗≫
        ((𝟙 Q ⊗ₘ runitInv X) ◁ (tensorLeftComp Q (𝟙 X ⊗ₘ C) (x ⊗ₘ 𝟙 (A' ⊗ A))).inv) ▷ (𝟙 Q ⊗ₘ assoc K Y (A' ⊗ A)) ⊗≫
        ((𝟙 Q ⊗ₘ runitInv X) ◁ ((𝟙 Q ⊗ₘ (𝟙 X ⊗ₘ C)) ◁ (tensorLeftComp Q (x ⊗ₘ 𝟙 (A' ⊗ A)) (assoc K Y (A' ⊗ A))).hom) ≫ (𝟙 Q ⊗ₘ runitInv X) ◁ (tensorLeftComp Q (𝟙 X ⊗ₘ C) ((x ⊗ₘ 𝟙 (A' ⊗ A)) ≫ assoc K Y (A' ⊗ A))).hom ≫ (tensorLeftComp Q (runitInv X) ((𝟙 X ⊗ₘ C) ≫ (x ⊗ₘ 𝟙 (A' ⊗ A)) ≫ assoc K Y (A' ⊗ A))).hom ≫ (tensorLeftComp Q (runitInv X) ((𝟙 X ⊗ₘ C) ≫ (x ⊗ₘ 𝟙 (A' ⊗ A)) ≫ assoc K Y (A' ⊗ A))).inv ≫ (𝟙 Q ⊗ₘ runitInv X) ◁ (tensorLeftComp Q (𝟙 X ⊗ₘ C) ((x ⊗ₘ 𝟙 (A' ⊗ A)) ≫ assoc K Y (A' ⊗ A))).inv ≫ (𝟙 Q ⊗ₘ runitInv X) ◁ ((𝟙 Q ⊗ₘ (𝟙 X ⊗ₘ C)) ◁ (tensorLeftComp Q (x ⊗ₘ 𝟙 (A' ⊗ A)) (assoc K Y (A' ⊗ A))).inv)) ⊗≫
        (frontMergeMirror C X Q).hom ▷ ((𝟙 Q ⊗ₘ (x ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 Q ⊗ₘ assoc K Y (A' ⊗ A))) ⊗≫
        runitInv (Q ⊗ X) ◁ ((𝟙 (Q ⊗ X) ⊗ₘ C) ◁ ((k8MirrorGen Q x (A' ⊗ A)).hom ▷ (𝟙 Q ⊗ₘ assoc K Y (A' ⊗ A)))) ⊗≫
        𝟙 _ := by
        bicategory
    _ = _ := by
        simp only [Iso.hom_inv_id, Iso.hom_inv_id_assoc, id_whiskerRight, whiskerLeft_id, ← whiskerLeft_comp]
        bicategory

end SlotLift

end Cattrace.MonoidalBicategory
