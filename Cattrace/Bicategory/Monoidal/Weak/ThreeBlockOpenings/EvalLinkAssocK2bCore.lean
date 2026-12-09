import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkAssocK2CutDefs
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.WordCell

/-!
# The evaluation link, (K2b) C3: the assembly of `k2b_forms_eq` down to the two cores after the common cells (hand MS)

For `lem_three_block_openings_eval_link_post_assoc_k2b` (EvalLinkAssocK2Cut; the forms module `EvalLinkAssocK2bForms`, statement (C3)
`k2b_forms_eq : NF_bot = NF_mid`). This module peels the two normal forms down to the content that the associahedron must settle:
* `sigma_split`: the slot chain `Σ` (DS's `closing_slot_normal` RHS at `(R, P, P', S, S')`) is `Σ_bot` (κ_slot's three slot cells) followed by
  the K₅ face `π_{R,P',P,S'⊗S}⁻¹` (`bicategory`); `prefix_eval`: `splitCellL dR.dual wY wMid` of the face part in letters — the ρ-merge and the slot
  sandwich `tensorLeftComp ≫ U_{R'} ⊗ π⁻¹ ≫ tensorLeftComp₃⁻¹` under `U_{R'}⊗ρ ⊙ U⊗a_{V',S',S}` (the `splitCellL` calculus: `splitCellL_comp` at
  explicit words, `_assoc(_inv)`, `_whiskerLeft/Right`, `_two_of`, `splitLeft_two_inv/three_hom`).
* `botCore`/`midCore` (from `U_{R'}⊗ρ ⊙ y3 ⊙ y4 ⊙ y5` to `X_B⁺`): `botNF_core : NF_bot = κ_slot ⊗≫ ρ-merge ⊗≫ botCore ⊗≫ 𝟙`,
  `midNF_core : NF_mid = κ_slot ⊗≫ ρ-merge ⊗≫ midCore ⊗≫ 𝟙` under the hypothesis that `κ_slot` is `splitCellL dR.dual wT wY Σ_bot`
  (`k2b_slot_bridge` of the forms module, proved there by LB — this module does not import the forms module).
* `botTailShiftAfterTail`/`botAssemblyCore` (generic): `botTailShiftAfter` without its first cell `pIP(X',(X⊗Y')⊗Y,Z',Z)` and `botAssemblyAfter`,
  both without the whisker `shiftTailBot ◁` (`botTailShiftAfter_hom_tail`, `botAssemblyAfter_hom_core`).
* `botCore3`/`midCore3` (from `a_{R',V',V} ⊙ y4 ⊙ y5` to `(L3P ⊗ U_V) ⊙ a_{R'R,P'P,V} ⊙ a_{R',R,(P'P)V} ⊙ U⊗(U⊗a_{P',P,V})`): the cores after
  the shared `pIP(R',V',S',S)` with `(U_{R'}⊗ρ ⊙ shiftTailBot) ◁` stripped; `bot_core_split` (`bicategory`), `mid_core_split` — `pIP(R',V',S',S)`,
  the first cell of `botTailShiftAfter`, moved to the front of the Mid past the counit insertion and the slot sandwich (two `whisker_exchange`).
`k2b_forms_eq` then is `botNF_core`, `midNF_core`, the two splits and `core3`'s identity `botCore3 = midCore3` (EvalLinkAssocK2bCore3).
Over `[SymmetricMonoidalBicategoryWeak B]`. Hand MS, 2026-11-15.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory Cattrace.Pseudofunctor
open Cattrace.Pseudofunctor.StrongTrans (Word)

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)

set_option maxHeartbeats 3200000 in
/-- Σ_f2 as the explicit composite: two α⁻¹, the (identity) letter merge, the whiskered face, three α. -/
theorem sigf_explicit :
    (𝟙 _ ⊗≫ (openRebracket R P dP.dual S dS.dual ≫ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ◁ (pentagonator R dP.dual P (dS.dual ⊗ S)).inv ⊗≫ 𝟙 _ :
      assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ≫ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ≫ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S) ≫ assoc R dP.dual (P ⊗ (dS.dual ⊗ S)) ⟶
        openRebracket R P dP.dual S dS.dual ≫ openTailBot R P dP.dual S dS.dual ≫ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))) =
    (((α_ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ≫ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S) ≫ assoc R dP.dual (P ⊗ (dS.dual ⊗ S)))).inv ≫ (α_ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)) (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S) ≫ assoc R dP.dual (P ⊗ (dS.dual ⊗ S)))).inv) ≫
      𝟙 (((assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)) ≫ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ≫ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S) ≫ assoc R dP.dual (P ⊗ (dS.dual ⊗ S)))) ≫
      (openRebracket R P dP.dual S dS.dual ≫ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ◁ (pentagonator R dP.dual P (dS.dual ⊗ S)).inv ≫
      ((α_ (openRebracket R P dP.dual S dS.dual) (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ((assoc R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc R (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))).hom ≫ openRebracket R P dP.dual S dS.dual ◁ (α_ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) (assoc R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S)) (assoc R (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))).inv ≫ openRebracket R P dP.dual S dS.dual ◁ (α_ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ≫ (assoc R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S))) (assoc R (dP.dual ⊗ P) (dS.dual ⊗ S)) (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))).inv) :
      assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ≫ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ≫ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S) ≫ assoc R dP.dual (P ⊗ (dS.dual ⊗ S)) ⟶ openRebracket R P dP.dual S dS.dual ≫ openTailBot R P dP.dual S dS.dual ≫ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))) := by
  bicategory

set_option maxHeartbeats 3200000 in
/-- The Mid prefix: `splitCellL wY wMid Σ_f2` in letters — the ρ-merge, then the slot sandwich of `π⁻¹` under `U_{R'}⊗ρ ⊙ U⊗a₃`. -/
theorem prefix_eval :
    splitCellL dR.dual (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.comp (.of (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) (.of (assoc R dP.dual (P ⊗ (dS.dual ⊗ S)))))))) (.comp (.of (openRebracket R P dP.dual S dS.dual)) (.comp (.comp (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.of ((assoc R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S))))) (.of (assoc R (dP.dual ⊗ P) (dS.dual ⊗ S)))) (.of ((𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))))))
      (𝟙 _ ⊗≫ (openRebracket R P dP.dual S dS.dual ≫ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ◁ (pentagonator R dP.dual P (dS.dual ⊗ S)).inv ⊗≫ 𝟙 _ :
      assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ≫ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ≫ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S) ≫ assoc R dP.dual (P ⊗ (dS.dual ⊗ S)) ⟶
        openRebracket R P dP.dual S dS.dual ≫ openTailBot R P dP.dual S dS.dual ≫ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))) =
    (α_ (𝟙 dR.dual ⊗ₘ assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) (𝟙 dR.dual ⊗ₘ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)) ((𝟙 dR.dual ⊗ₘ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ assoc R dP.dual (P ⊗ (dS.dual ⊗ S))))).inv ≫ (α_ ((𝟙 dR.dual ⊗ₘ assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) ≫ (𝟙 dR.dual ⊗ₘ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) (𝟙 dR.dual ⊗ₘ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ((𝟙 dR.dual ⊗ₘ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ assoc R dP.dual (P ⊗ (dS.dual ⊗ S))))).inv ≫
      ((tensorLeftComp dR.dual (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)).hom ▷ (𝟙 dR.dual ⊗ₘ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) ▷ ((𝟙 dR.dual ⊗ₘ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ assoc R dP.dual (P ⊗ (dS.dual ⊗ S)))) ≫
      ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ (𝟙 dR.dual ⊗ₘ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) ◁ ((tensorLeftComp dR.dual (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) (assoc R dP.dual (P ⊗ (dS.dual ⊗ S)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (pentagonator R dP.dual P (dS.dual ⊗ S)).inv) ≫
        (tensorLeftComp₃ dR.dual (assoc R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S)) (assoc R (dP.dual ⊗ P) (dS.dual ⊗ S)) (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))).inv) ≫
      (α_ (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) (𝟙 dR.dual ⊗ₘ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ((𝟙 dR.dual ⊗ₘ (assoc R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assoc R (dP.dual ⊗ P) (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))))).hom ≫ (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ◁ (α_ (𝟙 dR.dual ⊗ₘ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) (𝟙 dR.dual ⊗ₘ (assoc R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S))) ((𝟙 dR.dual ⊗ₘ assoc R (dP.dual ⊗ P) (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))))).inv ≫ (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ◁ (α_ ((𝟙 dR.dual ⊗ₘ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (assoc R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S)))) (𝟙 dR.dual ⊗ₘ assoc R (dP.dual ⊗ P) (dS.dual ⊗ S)) (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))).inv := by
  erw [sigf_explicit dS dP]
  erw [splitCellL_comp _ _ (.comp (.comp (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.of ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)))) (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S))) (.comp (.of (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) (.of (assoc R dP.dual (P ⊗ (dS.dual ⊗ S)))))) _, splitCellL_comp _ _ (.comp (.comp (.of (openRebracket R P dP.dual S dS.dual)) (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S))) (.comp (.of (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) (.of (assoc R dP.dual (P ⊗ (dS.dual ⊗ S)))))) _, splitCellL_comp _ _ (.comp (.comp (.of (openRebracket R P dP.dual S dS.dual)) (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S))) (.comp (.of ((assoc R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S)))) (.comp (.of (assoc R (dP.dual ⊗ P) (dS.dual ⊗ S))) (.of ((𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))))))) _]
  -- the first factor: two α⁻¹
  erw [splitCellL_comp _ _ (.comp (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.of ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)))) (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.comp (.of (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) (.of (assoc R dP.dual (P ⊗ (dS.dual ⊗ S))))))) _,
    splitCellL_assoc_inv, splitCellL_assoc_inv]
  -- the letter merge (the identity cell read as a whiskered identity)
  rw [show 𝟙 (((assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)) ≫ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ≫ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S) ≫ assoc R dP.dual (P ⊗ (dS.dual ⊗ S)))) = (𝟙 (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)) ▷ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ▷ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S) ≫ assoc R dP.dual (P ⊗ (dS.dual ⊗ S))) by simp]
  erw [splitCellL_whiskerRight, splitCellL_whiskerRight, splitCellL_two_of]
  -- the face
  erw [splitCellL_whiskerLeft, splitCellL_eq', splitLeft_two_inv, splitLeft_three_hom]
  -- the three α
  erw [splitCellL_comp _ _ (.comp (.of (openRebracket R P dP.dual S dS.dual)) (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.comp (.of ((assoc R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S)))) (.comp (.of (assoc R (dP.dual ⊗ P) (dS.dual ⊗ S))) (.of ((𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))))))) _,
    splitCellL_comp _ _ (.comp (.of (openRebracket R P dP.dual S dS.dual)) (.comp (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.of ((assoc R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S))))) (.comp (.of (assoc R (dP.dual ⊗ P) (dS.dual ⊗ S))) (.of ((𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))))))) _,
    splitCellL_assoc, splitCellL_whiskerLeft, splitCellL_assoc_inv, splitCellL_whiskerLeft, splitCellL_assoc_inv]
  simp only [← prod_id]
  erw [PrelaxFunctor.map₂_id, Category.comp_id]
  simp only [wordL_of, wordL_comp, Category.assoc]
  rfl

set_option maxHeartbeats 3200000 in
/-- The slot chain `Σ` is `Σ_bot` (κ_slot's three slot cells, R-level) followed by the face `π_{R,P',P,S'⊗S}⁻¹` under `ρ ⊙ a_{V',S',S}`. -/
theorem sigma_split :
            (𝟙 _ ⊗≫
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁ ((𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ ((𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ◁
                (tensorLeftComp R (assoc (dP.dual ⊗ P) dS.dual S) (assoc dP.dual P (dS.dual ⊗ S))).hom)) ⊗≫
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁ ((𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁
                (tensorLeftComp R (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S))).hom) ⊗≫
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁
                (tensorLeftComp R (assocInv dP.dual (P ⊗ dS.dual) S) ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S))).hom ⊗≫
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ (pentagonInvPair dP.dual P dS.dual S).inv) ⊗≫
              (k16Gen R dP.dual (assoc P dS.dual S)).hom ⊗≫
              (pentagonInvPair (R ⊗ dP.dual) P dS.dual S).hom ▷ assoc R dP.dual (P ⊗ (dS.dual ⊗ S)) ⊗≫
              (openRebracket R P dP.dual S dS.dual ≫ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ◁ (pentagonator R dP.dual P (dS.dual ⊗ S)).inv ⊗≫ 𝟙 _ :
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ≫ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ≫
                  (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S) ≫ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)) ⟶
                openRebracket R P dP.dual S dS.dual ≫ openTailBot R P dP.dual S dS.dual ≫ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))) =
            (𝟙 _ ⊗≫
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁ ((𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ ((𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ◁
                (tensorLeftComp R (assoc (dP.dual ⊗ P) dS.dual S) (assoc dP.dual P (dS.dual ⊗ S))).hom)) ⊗≫
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁ ((𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁
                (tensorLeftComp R (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S))).hom) ⊗≫
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁
                (tensorLeftComp R (assocInv dP.dual (P ⊗ dS.dual) S) ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S))).hom ⊗≫
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ (pentagonInvPair dP.dual P dS.dual S).inv) ⊗≫
              (k16Gen R dP.dual (assoc P dS.dual S)).hom ⊗≫
              (pentagonInvPair (R ⊗ dP.dual) P dS.dual S).hom ▷ assoc R dP.dual (P ⊗ (dS.dual ⊗ S)) ⊗≫ 𝟙 _ :
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ≫ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ≫
                  (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S) ≫ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)) ⟶
                assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ≫ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ≫
                  assoc (R ⊗ dP.dual) P (dS.dual ⊗ S) ≫ assoc R dP.dual (P ⊗ (dS.dual ⊗ S))) ≫
      (𝟙 _ ⊗≫ (openRebracket R P dP.dual S dS.dual ≫ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ◁ (pentagonator R dP.dual P (dS.dual ⊗ S)).inv ⊗≫ 𝟙 _ :
      assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ≫ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ≫ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S) ≫ assoc R dP.dual (P ⊗ (dS.dual ⊗ S)) ⟶
        openRebracket R P dP.dual S dS.dual ≫ openTailBot R P dP.dual S dS.dual ≫ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))) := by
  bicategory

/-- The bottom's core after `κ_slot` and the ρ-merge: `pIP(R',V',S',S)` and the eight transport cells, from `UR ⊙ y3 ⊙ y4 ⊙ y5` to `X_B⁺`. -/
def botCore : (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ (𝟙 dR.dual ⊗ₘ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ assoc R dP.dual (P ⊗ (dS.dual ⊗ S))) ⟶ (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (((assocInv dR.dual (R ⊗ dP.dual) P) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ (assoc (dR.dual ⊗ R) dP.dual P)) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))) :=
  (𝟙 _ ⊗≫
      (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ◁ (((pentagonInvPair dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual S).hom) ▷ ((𝟙 dR.dual ⊗ₘ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assoc R dP.dual (P ⊗ (dS.dual ⊗ S))))) ⊗≫
      ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (assoc dR.dual ((R ⊗ dP.dual) ⊗ P) (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)))) ◁ ((pentagonInvPair dR.dual R dP.dual (P ⊗ (dS.dual ⊗ S))).hom) ⊗≫
      ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual) ◁ ((whiskerRightIso (whiskerRightEquivCounit (assocCounit dR.dual (R ⊗ dP.dual) P) (dS.dual ⊗ S)).symm ((assoc dR.dual ((R ⊗ dP.dual) ⊗ P) (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) ≫ assocInv dR.dual (R ⊗ dP.dual) (P ⊗ (dS.dual ⊗ S)) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 (P ⊗ (dS.dual ⊗ S))) ≫ assoc (dR.dual ⊗ R) dP.dual (P ⊗ (dS.dual ⊗ S)) ≫ (assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S)))))).hom) ⊗≫
      ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (assocInv dR.dual (R ⊗ dP.dual) P ⊗ₘ 𝟙 (dS.dual ⊗ S))) ◁ (((pentagonator dR.dual (R ⊗ dP.dual) P (dS.dual ⊗ S)).hom) ▷ (assocInv dR.dual (R ⊗ dP.dual) (P ⊗ (dS.dual ⊗ S)) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 (P ⊗ (dS.dual ⊗ S))) ≫ assoc (dR.dual ⊗ R) dP.dual (P ⊗ (dS.dual ⊗ S)) ≫ (assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S)))))) ⊗≫
      ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (assocInv dR.dual (R ⊗ dP.dual) P ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ (assoc (dR.dual ⊗ (R ⊗ dP.dual)) P (dS.dual ⊗ S))) ◁ ((whiskerRightIso (assocUnit dR.dual (R ⊗ dP.dual) (P ⊗ (dS.dual ⊗ S))).symm ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 (P ⊗ (dS.dual ⊗ S))) ≫ (assoc (dR.dual ⊗ R) dP.dual (P ⊗ (dS.dual ⊗ S))) ≫ (assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S)))))).hom) ⊗≫
      ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (assocInv dR.dual (R ⊗ dP.dual) P ⊗ₘ 𝟙 (dS.dual ⊗ S))) ◁ ((whiskerRightIso (assocNatFirst (assocInv dR.dual R dP.dual) P (dS.dual ⊗ S)).symm ((assoc (dR.dual ⊗ R) dP.dual (P ⊗ (dS.dual ⊗ S))) ≫ (assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S)))))).hom) ⊗≫
      ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (assocInv dR.dual (R ⊗ dP.dual) P ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dS.dual ⊗ S))) ◁ ((whiskerRightIso (pentagonator (dR.dual ⊗ R) dP.dual P (dS.dual ⊗ S)).symm ((assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S)))))).hom) ⊗≫
      ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual) ◁ (((tensorRightComp₃ (assocInv dR.dual (R ⊗ dP.dual) P) (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) (assoc (dR.dual ⊗ R) dP.dual P) (dS.dual ⊗ S)).hom) ▷ ((assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S)) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)) ≫ (assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S)))))) ⊗≫
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (((assocInv dR.dual (R ⊗ dP.dual) P) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ (assoc (dR.dual ⊗ R) dP.dual P)) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S)) (k16Gen dR.dual R (assoc dP.dual P (dS.dual ⊗ S)))).inv ⊗≫ 𝟙 _ :
      (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ (𝟙 dR.dual ⊗ₘ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ assoc R dP.dual (P ⊗ (dS.dual ⊗ S))) ⟶
      (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (((assocInv dR.dual (R ⊗ dP.dual) P) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ (assoc (dR.dual ⊗ R) dP.dual P)) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))))

/-- The Mid's core after `κ_slot` and the ρ-merge: the slot sandwich of `π(R,P',P,S'⊗S)⁻¹` under `UR ⊙ y3`, the counit insertion, `botTailShiftAfter`, `botAssemblyAfter`. -/
def midCore : (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ (𝟙 dR.dual ⊗ₘ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ assoc R dP.dual (P ⊗ (dS.dual ⊗ S))) ⟶ (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (((assocInv dR.dual (R ⊗ dP.dual) P) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ (assoc (dR.dual ⊗ R) dP.dual P)) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))) :=
  (𝟙 _ ⊗≫
      ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ (𝟙 dR.dual ⊗ₘ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) ◁ ((tensorLeftComp dR.dual (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) (assoc R dP.dual (P ⊗ (dS.dual ⊗ S)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (pentagonator R dP.dual P (dS.dual ⊗ S)).inv) ≫ (tensorLeftComp₃ dR.dual (assoc R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S)) (assoc R (dP.dual ⊗ P) (dS.dual ⊗ S)) (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))).inv) ⊗≫
      ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ (𝟙 dR.dual ⊗ₘ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) ≫ (𝟙 dR.dual ⊗ₘ (assoc R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assoc R (dP.dual ⊗ P) (dS.dual ⊗ S))) ◁ ((assocCounit dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S))).inv ▷ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))) ⊗≫
      (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ◁ ((botTailShiftAfter R dR.dual P dP.dual S dS.dual).hom ▷ (assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))))) ⊗≫
      (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ◁ ((botAssemblyAfter R dR.dual P dP.dual S dS.dual).hom ▷ (assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))))) ⊗≫ 𝟙 _ :
      (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ (𝟙 dR.dual ⊗ₘ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ assoc R dP.dual (P ⊗ (dS.dual ⊗ S))) ⟶
      (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (((assocInv dR.dual (R ⊗ dP.dual) P) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ (assoc (dR.dual ⊗ R) dP.dual P)) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))))

set_option maxHeartbeats 3200000 in
/-- `NF_bot` is `κ_slot`, the ρ-merge, then `botCore` (a regrouping). -/
theorem botNF_core :
    ((postLinkKappaSlot dR dS dP).hom ⊗≫
      ((tensorLeftComp dR.dual (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)).hom) ▷ ((𝟙 dR.dual ⊗ₘ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) ≫ (𝟙 dR.dual ⊗ₘ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assoc R dP.dual (P ⊗ (dS.dual ⊗ S)))) ⊗≫
      (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ◁ (((pentagonInvPair dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual S).hom) ▷ ((𝟙 dR.dual ⊗ₘ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assoc R dP.dual (P ⊗ (dS.dual ⊗ S))))) ⊗≫
      ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (assoc dR.dual ((R ⊗ dP.dual) ⊗ P) (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)))) ◁ ((pentagonInvPair dR.dual R dP.dual (P ⊗ (dS.dual ⊗ S))).hom) ⊗≫
      ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual) ◁ ((whiskerRightIso (whiskerRightEquivCounit (assocCounit dR.dual (R ⊗ dP.dual) P) (dS.dual ⊗ S)).symm ((assoc dR.dual ((R ⊗ dP.dual) ⊗ P) (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) ≫ assocInv dR.dual (R ⊗ dP.dual) (P ⊗ (dS.dual ⊗ S)) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 (P ⊗ (dS.dual ⊗ S))) ≫ assoc (dR.dual ⊗ R) dP.dual (P ⊗ (dS.dual ⊗ S)) ≫ (assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S)))))).hom) ⊗≫
      ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (assocInv dR.dual (R ⊗ dP.dual) P ⊗ₘ 𝟙 (dS.dual ⊗ S))) ◁ (((pentagonator dR.dual (R ⊗ dP.dual) P (dS.dual ⊗ S)).hom) ▷ (assocInv dR.dual (R ⊗ dP.dual) (P ⊗ (dS.dual ⊗ S)) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 (P ⊗ (dS.dual ⊗ S))) ≫ assoc (dR.dual ⊗ R) dP.dual (P ⊗ (dS.dual ⊗ S)) ≫ (assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S)))))) ⊗≫
      ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (assocInv dR.dual (R ⊗ dP.dual) P ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ (assoc (dR.dual ⊗ (R ⊗ dP.dual)) P (dS.dual ⊗ S))) ◁ ((whiskerRightIso (assocUnit dR.dual (R ⊗ dP.dual) (P ⊗ (dS.dual ⊗ S))).symm ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 (P ⊗ (dS.dual ⊗ S))) ≫ (assoc (dR.dual ⊗ R) dP.dual (P ⊗ (dS.dual ⊗ S))) ≫ (assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S)))))).hom) ⊗≫
      ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (assocInv dR.dual (R ⊗ dP.dual) P ⊗ₘ 𝟙 (dS.dual ⊗ S))) ◁ ((whiskerRightIso (assocNatFirst (assocInv dR.dual R dP.dual) P (dS.dual ⊗ S)).symm ((assoc (dR.dual ⊗ R) dP.dual (P ⊗ (dS.dual ⊗ S))) ≫ (assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S)))))).hom) ⊗≫
      ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (assocInv dR.dual (R ⊗ dP.dual) P ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dS.dual ⊗ S))) ◁ ((whiskerRightIso (pentagonator (dR.dual ⊗ R) dP.dual P (dS.dual ⊗ S)).symm ((assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S)))))).hom) ⊗≫
      ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual) ◁ (((tensorRightComp₃ (assocInv dR.dual (R ⊗ dP.dual) P) (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) (assoc (dR.dual ⊗ R) dP.dual P) (dS.dual ⊗ S)).hom) ▷ ((assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S)) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)) ≫ (assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S)))))) ⊗≫
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (((assocInv dR.dual (R ⊗ dP.dual) P) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ (assoc (dR.dual ⊗ R) dP.dual P)) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S)) (k16Gen dR.dual R (assoc dP.dual P (dS.dual ⊗ S)))).inv ⊗≫ 𝟙 _ :
      ((𝟙 dR.dual ⊗ₘ assoc R dP.dual ((P ⊗ dS.dual) ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))) ⟶
      (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (((assocInv dR.dual (R ⊗ dP.dual) P) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ (assoc (dR.dual ⊗ R) dP.dual P)) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))) =
    ((postLinkKappaSlot dR dS dP).hom ⊗≫ ((tensorLeftComp dR.dual (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)).hom) ▷ ((𝟙 dR.dual ⊗ₘ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) ≫ (𝟙 dR.dual ⊗ₘ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assoc R dP.dual (P ⊗ (dS.dual ⊗ S)))) ⊗≫ botCore dR dS dP ⊗≫ 𝟙 _ : ((𝟙 dR.dual ⊗ₘ assoc R dP.dual ((P ⊗ dS.dual) ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))) ⟶ (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (((assocInv dR.dual (R ⊗ dP.dual) P) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ (assoc (dR.dual ⊗ R) dP.dual P)) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))) := by
  simp only [botCore, whiskerRightIso_hom, whiskerLeftIso_inv, Iso.symm_hom]
  bicategory

set_option maxHeartbeats 3200000 in
/-- `NF_mid` is `κ_slot`, the ρ-merge, then `midCore`, given the slot bridge `κ_slot = splitCellL dR.dual wT wY Σ_bot` (`k2b_slot_bridge`). -/
theorem midNF_core (hb : (postLinkKappaSlot dR dS dP).hom =
    splitCellL dR.dual
        (.comp (.of (assoc R dP.dual ((P ⊗ dS.dual) ⊗ S))) (.comp (.of (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) (.comp (.of (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S)) (.of (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))))))
        (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)) (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.comp (.of (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) (.of (assoc R dP.dual (P ⊗ (dS.dual ⊗ S))))))))
            (𝟙 _ ⊗≫
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁ ((𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ ((𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ◁
                (tensorLeftComp R (assoc (dP.dual ⊗ P) dS.dual S) (assoc dP.dual P (dS.dual ⊗ S))).hom)) ⊗≫
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁ ((𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁
                (tensorLeftComp R (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S))).hom) ⊗≫
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁
                (tensorLeftComp R (assocInv dP.dual (P ⊗ dS.dual) S) ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S))).hom ⊗≫
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ (pentagonInvPair dP.dual P dS.dual S).inv) ⊗≫
              (k16Gen R dP.dual (assoc P dS.dual S)).hom ⊗≫
              (pentagonInvPair (R ⊗ dP.dual) P dS.dual S).hom ▷ assoc R dP.dual (P ⊗ (dS.dual ⊗ S)) ⊗≫ 𝟙 _ :
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ≫ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ≫
                  (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S) ≫ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)) ⟶
                assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ≫ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ≫
                  assoc (R ⊗ dP.dual) P (dS.dual ⊗ S) ≫ assoc R dP.dual (P ⊗ (dS.dual ⊗ S)))) :
    ((splitCellL dR.dual
        (.comp (.of (assoc R dP.dual ((P ⊗ dS.dual) ⊗ S))) (.comp (.of (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) (.comp (.of (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S)) (.of (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))))))
        (.comp (.of (openRebracket R P dP.dual S dS.dual)) (.comp (.comp (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.of (assoc R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S)))) (.of (assoc R (dP.dual ⊗ P) (dS.dual ⊗ S)))) (.of (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))))
            (𝟙 _ ⊗≫
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁ ((𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ ((𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ◁
                (tensorLeftComp R (assoc (dP.dual ⊗ P) dS.dual S) (assoc dP.dual P (dS.dual ⊗ S))).hom)) ⊗≫
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁ ((𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁
                (tensorLeftComp R (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S))).hom) ⊗≫
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁
                (tensorLeftComp R (assocInv dP.dual (P ⊗ dS.dual) S) ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S))).hom ⊗≫
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ (pentagonInvPair dP.dual P dS.dual S).inv) ⊗≫
              (k16Gen R dP.dual (assoc P dS.dual S)).hom ⊗≫
              (pentagonInvPair (R ⊗ dP.dual) P dS.dual S).hom ▷ assoc R dP.dual (P ⊗ (dS.dual ⊗ S)) ⊗≫
              (openRebracket R P dP.dual S dS.dual ≫ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ◁ (pentagonator R dP.dual P (dS.dual ⊗ S)).inv ⊗≫ 𝟙 _ :
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ≫ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ≫
                  (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S) ≫ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)) ⟶
                openRebracket R P dP.dual S dS.dual ≫ openTailBot R P dP.dual S dS.dual ≫ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))) ≫
      𝟙 ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ (((𝟙 dR.dual ⊗ₘ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (assoc R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S)))) ≫ (𝟙 dR.dual ⊗ₘ assoc R (dP.dual ⊗ P) (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))))) ⊗≫
      ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ (𝟙 dR.dual ⊗ₘ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) ≫ (𝟙 dR.dual ⊗ₘ (assoc R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assoc R (dP.dual ⊗ P) (dS.dual ⊗ S))) ◁ ((assocCounit dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S))).inv ▷ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))) ⊗≫
      (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ◁ ((botTailShiftAfter R dR.dual P dP.dual S dS.dual).hom ▷ (assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))))) ⊗≫
      (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ◁ ((botAssemblyAfter R dR.dual P dP.dual S dS.dual).hom ▷ (assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))))) ⊗≫ 𝟙 _ :
      ((𝟙 dR.dual ⊗ₘ assoc R dP.dual ((P ⊗ dS.dual) ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))) ⟶
      (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (((assocInv dR.dual (R ⊗ dP.dual) P) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ (assoc (dR.dual ⊗ R) dP.dual P)) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))) =
    ((postLinkKappaSlot dR dS dP).hom ⊗≫ ((tensorLeftComp dR.dual (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)).hom) ▷ ((𝟙 dR.dual ⊗ₘ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) ≫ (𝟙 dR.dual ⊗ₘ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assoc R dP.dual (P ⊗ (dS.dual ⊗ S)))) ⊗≫ midCore dR dS dP ⊗≫ 𝟙 _ : ((𝟙 dR.dual ⊗ₘ assoc R dP.dual ((P ⊗ dS.dual) ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))) ⟶ (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (((assocInv dR.dual (R ⊗ dP.dual) P) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ (assoc (dR.dual ⊗ R) dP.dual P)) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))) := by
  rw [sigma_split dS dP]
  erw [splitCellL_comp _ _ (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.comp (.of (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) (.of (assoc R dP.dual (P ⊗ (dS.dual ⊗ S)))))))) _]
  erw [← hb, prefix_eval dR dS dP]
  simp only [midCore]
  bicategory

/-- `botTailShiftAfter` without its first cell (`pIP(X',(X⊗Y')⊗Y,Z',Z)`) and without the whisker `shiftTailBot ◁`: the five remaining cells
(`assocNat (𝟙 X') a_{X,Y',Y} (𝟙 (Z'⊗Z))⁻¹`, the counit `a•_{X',X,Y'⊗Y} ⊙ a_{X',X,Y'⊗Y}` inserted under `− ⊗ U_{Z'⊗Z}`, `pentShiftRight X' X (Y'⊗Y) (Z'⊗Z)`,
`U_{X'} ⊗ (a• ⊙ a)` cancelled, `a_{X',X,−} ⊙ a•_{X',X,−}` cancelled) on the word after the shift. -/
def botTailShiftAfterTail (X X' Y Y' Z Z' : B) :
    assoc X' ((X ⊗ Y') ⊗ Y) (Z' ⊗ Z) ≫ (𝟙 X' ⊗ₘ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z))) ≫ (𝟙 X' ⊗ₘ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ≫
        assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) ≅
      ((𝟙 X' ⊗ₘ assoc X Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ (assocInv X' X (Y' ⊗ Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocNat (𝟙 X') (assoc X Y' Y) (𝟙 (Z' ⊗ Z))).symm
      ((𝟙 X' ⊗ₘ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ≫ assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z))) ≪⊗≫
    whiskerLeftIso ((𝟙 X' ⊗ₘ assoc X Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z))
      (whiskerRightIso
        (((tensorFun B).mapId (X' ⊗ (X ⊗ (Y' ⊗ Y)), Z' ⊗ Z)).symm ≪≫
          (tensorFun B).map₂Iso (Iso.prod (assocCounit X' X (Y' ⊗ Y)).symm (Iso.refl (𝟙 (Z' ⊗ Z)))) ≪≫
          (tensorRightComp (assocInv X' X (Y' ⊗ Y)) (assoc X' X (Y' ⊗ Y)) (Z' ⊗ Z)).symm)
        (assoc X' (X ⊗ (Y' ⊗ Y)) (Z' ⊗ Z) ≫ (𝟙 X' ⊗ₘ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ≫
          assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)))) ≪⊗≫
    whiskerLeftIso (((𝟙 X' ⊗ₘ assoc X Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ (assocInv X' X (Y' ⊗ Y) ⊗ₘ 𝟙 (Z' ⊗ Z)))
      (whiskerRightIso (pentShiftRight X' X (Y' ⊗ Y) (Z' ⊗ Z))
        ((𝟙 X' ⊗ₘ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ≫ assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)))) ≪⊗≫
    whiskerLeftIso (((𝟙 X' ⊗ₘ assoc X Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ (assocInv X' X (Y' ⊗ Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
        assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z) ≫ assoc X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)))
      (whiskerRightIso
        (tensorLeftComp X' (assocInv X (Y' ⊗ Y) (Z' ⊗ Z)) (assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ≪≫
          (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X')) (assocCounit X (Y' ⊗ Y) (Z' ⊗ Z))) ≪≫
          (tensorFun B).mapId (X', X ⊗ ((Y' ⊗ Y) ⊗ (Z' ⊗ Z))))
        (assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)))) ≪⊗≫
    whiskerLeftIso (((𝟙 X' ⊗ₘ assoc X Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ (assocInv X' X (Y' ⊗ Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
        assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))
      (assocUnit X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z))).symm ≪⊗≫
    Iso.refl _

/-- `botAssemblyAfter` without the whisker `shiftTailBot ◁`: `closePhi ⊗ U_{Z'⊗Z}` and the cancelled `(a ⊗ U) ⊙ (a• ⊗ U)`. -/
def botAssemblyCore (X X' Y Y' Z Z' : B) :
    ((𝟙 X' ⊗ₘ assoc X Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ (assocInv X' X (Y' ⊗ Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z) ≅
      ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
        assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso
      ((tensorFun B).map₂Iso (Iso.prod (closePhi X X' Y Y') (Iso.refl (𝟙 (Z' ⊗ Z)))) ≪≫
        (tensorRightComp (assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y)
          (assoc X' X (Y' ⊗ Y)) (Z' ⊗ Z)).symm)
      ((assocInv X' X (Y' ⊗ Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ≪⊗≫
    whiskerLeftIso ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z))
      (whiskerRightIso
        (tensorRightComp (assoc X' X (Y' ⊗ Y)) (assocInv X' X (Y' ⊗ Y)) (Z' ⊗ Z) ≪≫
          (tensorFun B).map₂Iso (Iso.prod (assocUnit X' X (Y' ⊗ Y)).symm (Iso.refl (𝟙 (Z' ⊗ Z)))) ≪≫
          (tensorFun B).mapId ((X' ⊗ X) ⊗ (Y' ⊗ Y), Z' ⊗ Z))
        (assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 3200000 in
/-- `botTailShiftAfter` = its first cell, then the tail under `shiftTailBot ◁`. -/
theorem botTailShiftAfter_hom_tail (X X' Y Y' Z Z' : B) :
    (botTailShiftAfter X X' Y Y' Z Z').hom =
      𝟙 _ ⊗≫ (pentagonInvPair X' ((X ⊗ Y') ⊗ Y) Z' Z).hom ▷
          ((𝟙 X' ⊗ₘ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z))) ≫ (𝟙 X' ⊗ₘ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ≫ assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z))) ⊗≫
        shiftTailBot X X' Y Y' Z Z' ◁ (botTailShiftAfterTail X X' Y Y' Z Z').hom ⊗≫ 𝟙 _ := by
  simp only [botTailShiftAfter, botTailShiftAfterTail, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom]
  bicategory

set_option maxHeartbeats 3200000 in
/-- `botAssemblyAfter` = its core under `shiftTailBot ◁`. -/
theorem botAssemblyAfter_hom_core (X X' Y Y' Z Z' : B) :
    (botAssemblyAfter X X' Y Y' Z Z').hom = 𝟙 _ ⊗≫ shiftTailBot X X' Y Y' Z Z' ◁ (botAssemblyCore X X' Y Y' Z Z').hom ⊗≫ 𝟙 _ := by
  simp only [botAssemblyAfter, botAssemblyCore, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom]
  bicategory

/-- The bottom's core after `pIP(R',V',S',S)`, with the whisker `(U_{R'}⊗ρ ⊙ shiftTailBot) ◁` stripped: the eight transport cells. -/
def botCore3 : assoc dR.dual ((R ⊗ dP.dual) ⊗ P) (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ assoc R dP.dual (P ⊗ (dS.dual ⊗ S))) ⟶ (((assocInv dR.dual (R ⊗ dP.dual) P) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ (assoc (dR.dual ⊗ R) dP.dual P)) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))) :=
  (𝟙 _ ⊗≫
      ((assoc dR.dual ((R ⊗ dP.dual) ⊗ P) (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)))) ◁ ((pentagonInvPair dR.dual R dP.dual (P ⊗ (dS.dual ⊗ S))).hom) ⊗≫
      ((whiskerRightIso (whiskerRightEquivCounit (assocCounit dR.dual (R ⊗ dP.dual) P) (dS.dual ⊗ S)).symm ((assoc dR.dual ((R ⊗ dP.dual) ⊗ P) (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) ≫ assocInv dR.dual (R ⊗ dP.dual) (P ⊗ (dS.dual ⊗ S)) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 (P ⊗ (dS.dual ⊗ S))) ≫ assoc (dR.dual ⊗ R) dP.dual (P ⊗ (dS.dual ⊗ S)) ≫ (assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S)))))).hom) ⊗≫
      ((assocInv dR.dual (R ⊗ dP.dual) P ⊗ₘ 𝟙 (dS.dual ⊗ S))) ◁ (((pentagonator dR.dual (R ⊗ dP.dual) P (dS.dual ⊗ S)).hom) ▷ (assocInv dR.dual (R ⊗ dP.dual) (P ⊗ (dS.dual ⊗ S)) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 (P ⊗ (dS.dual ⊗ S))) ≫ assoc (dR.dual ⊗ R) dP.dual (P ⊗ (dS.dual ⊗ S)) ≫ (assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S)))))) ⊗≫
      ((assocInv dR.dual (R ⊗ dP.dual) P ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ (assoc (dR.dual ⊗ (R ⊗ dP.dual)) P (dS.dual ⊗ S))) ◁ ((whiskerRightIso (assocUnit dR.dual (R ⊗ dP.dual) (P ⊗ (dS.dual ⊗ S))).symm ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 (P ⊗ (dS.dual ⊗ S))) ≫ (assoc (dR.dual ⊗ R) dP.dual (P ⊗ (dS.dual ⊗ S))) ≫ (assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S)))))).hom) ⊗≫
      ((assocInv dR.dual (R ⊗ dP.dual) P ⊗ₘ 𝟙 (dS.dual ⊗ S))) ◁ ((whiskerRightIso (assocNatFirst (assocInv dR.dual R dP.dual) P (dS.dual ⊗ S)).symm ((assoc (dR.dual ⊗ R) dP.dual (P ⊗ (dS.dual ⊗ S))) ≫ (assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S)))))).hom) ⊗≫
      ((assocInv dR.dual (R ⊗ dP.dual) P ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dS.dual ⊗ S))) ◁ ((whiskerRightIso (pentagonator (dR.dual ⊗ R) dP.dual P (dS.dual ⊗ S)).symm ((assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S)))))).hom) ⊗≫
      (((tensorRightComp₃ (assocInv dR.dual (R ⊗ dP.dual) P) (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) (assoc (dR.dual ⊗ R) dP.dual P) (dS.dual ⊗ S)).hom) ▷ ((assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S)) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)) ≫ (assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S)))))) ⊗≫
      (whiskerLeftIso ((((assocInv dR.dual (R ⊗ dP.dual) P) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ (assoc (dR.dual ⊗ R) dP.dual P)) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S)) (k16Gen dR.dual R (assoc dP.dual P (dS.dual ⊗ S)))).inv ⊗≫ 𝟙 _ :
      assoc dR.dual ((R ⊗ dP.dual) ⊗ P) (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ assoc R dP.dual (P ⊗ (dS.dual ⊗ S))) ⟶
      (((assocInv dR.dual (R ⊗ dP.dual) P) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ (assoc (dR.dual ⊗ R) dP.dual P)) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))))

/-- The Mid's core after `pIP(R',V',S',S)`, with `(U_{R'}⊗ρ ⊙ shiftTailBot) ◁` stripped: the slot sandwich of `π(R,P',P,S'⊗S)⁻¹` under
`a_{R',V',V}`, the counit insertion, `botTailShiftAfterTail`, `botAssemblyCore`. -/
def midCore3 : assoc dR.dual ((R ⊗ dP.dual) ⊗ P) (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ assoc R dP.dual (P ⊗ (dS.dual ⊗ S))) ⟶ (((assocInv dR.dual (R ⊗ dP.dual) P) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ (assoc (dR.dual ⊗ R) dP.dual P)) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))) :=
  (𝟙 _ ⊗≫ assoc dR.dual ((R ⊗ dP.dual) ⊗ P) (dS.dual ⊗ S) ◁ ((tensorLeftComp dR.dual (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) (assoc R dP.dual (P ⊗ (dS.dual ⊗ S)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (pentagonator R dP.dual P (dS.dual ⊗ S)).inv) ≫ (tensorLeftComp₃ dR.dual (assoc R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S)) (assoc R (dP.dual ⊗ P) (dS.dual ⊗ S)) (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))).inv) ⊗≫ (assoc dR.dual ((R ⊗ dP.dual) ⊗ P) (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (assoc R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assoc R (dP.dual ⊗ P) (dS.dual ⊗ S))) ◁ ((assocCounit dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S))).inv ▷ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))) ⊗≫
      (botTailShiftAfterTail R dR.dual P dP.dual S dS.dual).hom ▷ (assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))) ⊗≫ (botAssemblyCore R dR.dual P dP.dual S dS.dual).hom ▷ (assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))) ⊗≫ 𝟙 _ : assoc dR.dual ((R ⊗ dP.dual) ⊗ P) (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ assoc R dP.dual (P ⊗ (dS.dual ⊗ S))) ⟶ (((assocInv dR.dual (R ⊗ dP.dual) P) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ (assoc (dR.dual ⊗ R) dP.dual P)) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))))

set_option maxHeartbeats 3200000 in
/-- `botCore` is `pIP(R',V',S',S)` then `botCore3` under `(U_{R'}⊗ρ ⊙ shiftTailBot) ◁` (a regrouping). -/
theorem bot_core_split :
    botCore dR dS dP = (𝟙 _ ⊗≫ (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ◁ ((pentagonInvPair dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual S).hom ▷ ((𝟙 dR.dual ⊗ₘ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ assoc R dP.dual (P ⊗ (dS.dual ⊗ S))))) ⊗≫ ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual) ◁ botCore3 dR dS dP ⊗≫ 𝟙 _ : (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ (𝟙 dR.dual ⊗ₘ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ assoc R dP.dual (P ⊗ (dS.dual ⊗ S))) ⟶ (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (((assocInv dR.dual (R ⊗ dP.dual) P) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ (assoc (dR.dual ⊗ R) dP.dual P)) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))) := by
  simp only [botCore, botCore3, whiskerRightIso_hom, whiskerLeftIso_inv, Iso.symm_hom]
  bicategory

set_option maxHeartbeats 3200000 in
/-- `midCore` is `pIP(R',V',S',S)` then `midCore3` under `(U_{R'}⊗ρ ⊙ shiftTailBot) ◁`: the first cell of `botTailShiftAfter` passes the counit
insertion and the slot sandwich, which act on other letters (`whisker_exchange` twice). -/
theorem mid_core_split :
    midCore dR dS dP = (𝟙 _ ⊗≫ (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ◁ ((pentagonInvPair dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual S).hom ▷ ((𝟙 dR.dual ⊗ₘ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ assoc R dP.dual (P ⊗ (dS.dual ⊗ S))))) ⊗≫ ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual) ◁ midCore3 dR dS dP ⊗≫ 𝟙 _ : (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ (𝟙 dR.dual ⊗ₘ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ assoc R dP.dual (P ⊗ (dS.dual ⊗ S))) ⟶ (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (((assocInv dR.dual (R ⊗ dP.dual) P) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ (assoc (dR.dual ⊗ R) dP.dual P)) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))) := by
  simp only [midCore, botTailShiftAfter_hom_tail, botAssemblyAfter_hom_core]
  calc _ = (𝟙 _ ⊗≫ ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ (𝟙 dR.dual ⊗ₘ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) ◁ ((tensorLeftComp dR.dual (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) (assoc R dP.dual (P ⊗ (dS.dual ⊗ S)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (pentagonator R dP.dual P (dS.dual ⊗ S)).inv) ≫ (tensorLeftComp₃ dR.dual (assoc R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S)) (assoc R (dP.dual ⊗ P) (dS.dual ⊗ S)) (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))).inv) ⊗≫
        (((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ (𝟙 dR.dual ⊗ₘ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) ◁ (((𝟙 dR.dual ⊗ₘ (assoc R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assoc R (dP.dual ⊗ P) (dS.dual ⊗ S))) ◁ ((assocCounit dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S))).inv ▷ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))))) ≫ ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ◁ (pentagonInvPair dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual S).hom) ▷ _) ⊗≫
        ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual) ◁ ((botTailShiftAfterTail R dR.dual P dP.dual S dS.dual).hom ▷ (assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))))) ⊗≫ ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual) ◁ ((botAssemblyCore R dR.dual P dP.dual S dS.dual).hom ▷ (assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))))) ⊗≫ 𝟙 _ : (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ (𝟙 dR.dual ⊗ₘ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ assoc R dP.dual (P ⊗ (dS.dual ⊗ S))) ⟶ (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (((assocInv dR.dual (R ⊗ dP.dual) P) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ (assoc (dR.dual ⊗ R) dP.dual P)) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))) := by
        bicategory
    _ = (𝟙 _ ⊗≫ ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ (𝟙 dR.dual ⊗ₘ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) ◁ ((tensorLeftComp dR.dual (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) (assoc R dP.dual (P ⊗ (dS.dual ⊗ S)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (pentagonator R dP.dual P (dS.dual ⊗ S)).inv) ≫ (tensorLeftComp₃ dR.dual (assoc R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S)) (assoc R (dP.dual ⊗ P) (dS.dual ⊗ S)) (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))).inv) ⊗≫
        (((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ◁ (pentagonInvPair dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual S).hom) ▷ _ ≫ ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ assocInv dR.dual (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S ≫ (assocInv dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ ((R ⊗ dP.dual) ⊗ P)) dS.dual S ≫ assoc dR.dual ((R ⊗ dP.dual) ⊗ P) (dS.dual ⊗ S)) ◁ (((𝟙 dR.dual ⊗ₘ (assoc R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assoc R (dP.dual ⊗ P) (dS.dual ⊗ S))) ◁ ((assocCounit dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S))).inv ▷ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))))) ⊗≫
        ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual) ◁ ((botTailShiftAfterTail R dR.dual P dP.dual S dS.dual).hom ▷ (assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))))) ⊗≫ ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual) ◁ ((botAssemblyCore R dR.dual P dP.dual S dS.dual).hom ▷ (assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))))) ⊗≫ 𝟙 _ : (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ (𝟙 dR.dual ⊗ₘ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ assoc R dP.dual (P ⊗ (dS.dual ⊗ S))) ⟶ (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (((assocInv dR.dual (R ⊗ dP.dual) P) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ (assoc (dR.dual ⊗ R) dP.dual P)) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))) := by
        rw [whisker_exchange ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ◁ (pentagonInvPair dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual S).hom) (((𝟙 dR.dual ⊗ₘ (assoc R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assoc R (dP.dual ⊗ P) (dS.dual ⊗ S))) ◁ ((assocCounit dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S))).inv ▷ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))))]
    _ = (𝟙 _ ⊗≫ (((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ (𝟙 dR.dual ⊗ₘ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) ◁ ((tensorLeftComp dR.dual (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) (assoc R dP.dual (P ⊗ (dS.dual ⊗ S)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (pentagonator R dP.dual P (dS.dual ⊗ S)).inv) ≫ (tensorLeftComp₃ dR.dual (assoc R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S)) (assoc R (dP.dual ⊗ P) (dS.dual ⊗ S)) (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))).inv) ≫ ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ◁ (pentagonInvPair dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual S).hom) ▷ _) ⊗≫
        ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ assocInv dR.dual (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S ≫ (assocInv dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ ((R ⊗ dP.dual) ⊗ P)) dS.dual S ≫ assoc dR.dual ((R ⊗ dP.dual) ⊗ P) (dS.dual ⊗ S)) ◁ (((𝟙 dR.dual ⊗ₘ (assoc R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assoc R (dP.dual ⊗ P) (dS.dual ⊗ S))) ◁ ((assocCounit dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S))).inv ▷ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))))) ⊗≫
        ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual) ◁ ((botTailShiftAfterTail R dR.dual P dP.dual S dS.dual).hom ▷ (assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))))) ⊗≫ ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual) ◁ ((botAssemblyCore R dR.dual P dP.dual S dS.dual).hom ▷ (assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))))) ⊗≫ 𝟙 _ : (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ (𝟙 dR.dual ⊗ₘ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ assoc R dP.dual (P ⊗ (dS.dual ⊗ S))) ⟶ (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (((assocInv dR.dual (R ⊗ dP.dual) P) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ (assoc (dR.dual ⊗ R) dP.dual P)) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))) := by
        bicategory
    _ = (𝟙 _ ⊗≫ (((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ◁ (pentagonInvPair dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual S).hom) ▷ _ ≫ ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ assocInv dR.dual (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S ≫ (assocInv dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ ((R ⊗ dP.dual) ⊗ P)) dS.dual S ≫ assoc dR.dual ((R ⊗ dP.dual) ⊗ P) (dS.dual ⊗ S)) ◁ ((tensorLeftComp dR.dual (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) (assoc R dP.dual (P ⊗ (dS.dual ⊗ S)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (pentagonator R dP.dual P (dS.dual ⊗ S)).inv) ≫ (tensorLeftComp₃ dR.dual (assoc R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S)) (assoc R (dP.dual ⊗ P) (dS.dual ⊗ S)) (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))).inv)) ⊗≫
        ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ assocInv dR.dual (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S ≫ (assocInv dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ ((R ⊗ dP.dual) ⊗ P)) dS.dual S ≫ assoc dR.dual ((R ⊗ dP.dual) ⊗ P) (dS.dual ⊗ S)) ◁ (((𝟙 dR.dual ⊗ₘ (assoc R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assoc R (dP.dual ⊗ P) (dS.dual ⊗ S))) ◁ ((assocCounit dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S))).inv ▷ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))))) ⊗≫
        ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual) ◁ ((botTailShiftAfterTail R dR.dual P dP.dual S dS.dual).hom ▷ (assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))))) ⊗≫ ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual) ◁ ((botAssemblyCore R dR.dual P dP.dual S dS.dual).hom ▷ (assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))))) ⊗≫ 𝟙 _ : (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ (𝟙 dR.dual ⊗ₘ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ assoc R dP.dual (P ⊗ (dS.dual ⊗ S))) ⟶ (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (((assocInv dR.dual (R ⊗ dP.dual) P) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ (assoc (dR.dual ⊗ R) dP.dual P)) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))) := by
        rw [whisker_exchange ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ◁ (pentagonInvPair dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual S).hom) ((tensorLeftComp dR.dual (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) (assoc R dP.dual (P ⊗ (dS.dual ⊗ S)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (pentagonator R dP.dual P (dS.dual ⊗ S)).inv) ≫ (tensorLeftComp₃ dR.dual (assoc R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S)) (assoc R (dP.dual ⊗ P) (dS.dual ⊗ S)) (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))).inv)]
    _ = _ := by
        simp only [midCore3]
        bicategory

end Cattrace.ShadowDatum
