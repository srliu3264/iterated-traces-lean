import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkPostBot
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkPreCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.WordCell
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotCellsComp3

/-!
# The evaluation link, part L2e: the seven cells of `closeInterchange` in the slot `U_{R'} ⊗ (−)`

For `lem_three_block_openings_eval_link_post` (EVAL_LINK_PLAN.md §5e, step (d1)). The bottom route starts with `U_{R'} ⊗ θ`,
`θ = closeInterchange dS dP` (seven cells, `closeInterchange_hom_nested` of et's `EvalLinkPreCells`). Read in the slot `U_{R'} ⊗ (−)` with the
strand words split into their letters (`splitCellL`, `WordCell`), each cell is `U_{R'} ⊗ (its window)` whiskered by `U_{R'} ⊗ letter`s, between
`tensorLeftComp` splits (`splitCellL_theta₁` … `splitCellL_theta₇`); the mirror of et's `splitCell_theta*` (the slot `− ⊗ U_{R'}` of the pre-braid side).
Over `[SymmetricMonoidalBicategoryWeak B]`. G2 hand rightB, 2026-11-14.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory Cattrace.Pseudofunctor
open Cattrace.Pseudofunctor.StrongTrans (Word)

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)

/-- θ's first cell (the S-word split, re-nested) in the slot. -/
theorem splitCellL_theta₁ :
    splitCellL dR.dual (.comp (.of ((𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P))) (.of (blockClose dP R))) (.comp (.of ((𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S))) (.comp (.of ((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) (.comp (.of ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P))) (.of (blockClose dP R)))))
      ((tensorLeftComp₃ (R ⊗ dP.dual) (assoc P dS.dual S) (𝟙 P ⊗ₘ dS.ev) (runit P)).inv ▷ blockClose dP R ≫ (α_ (𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S) ((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P)) (blockClose dP R)).hom ≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S) ◁ (α_ (𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) (blockClose dP R)).hom) =
    ((tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorLeftComp₃ (R ⊗ dP.dual) (assoc P dS.dual S) (𝟙 P ⊗ₘ dS.ev) (runit P)).inv) ≫ (tensorLeftComp₃ dR.dual (𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S) (𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P)).inv) ▷ (𝟙 dR.dual ⊗ₘ (blockClose dP R)) ≫ (α_ _ _ _).hom ≫ (𝟙 dR.dual ⊗ₘ ((𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S))) ◁ (α_ _ _ _).hom := by
  erw [splitCellL_comp _ _ (.comp (.comp (.of ((𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S))) (.comp (.of ((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) (.of ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P))))) (.of (blockClose dP R))) _, splitCellL_comp _ _ (.comp (.of ((𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S))) (.comp (.comp (.of ((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) (.of ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P)))) (.of (blockClose dP R)))) _, splitCellL_whiskerRight, splitCellL_of_left, splitLeft_three_hom, splitCellL_assoc, splitCellL_whiskerLeft, splitCellL_assoc]
  rfl

/-- θ's fifth cell (`runitNat⁻¹`) in the slot: the first block of `evalGen_comp_evaluator`'s prefix. -/
theorem splitCellL_theta₅ :
    splitCellL dR.dual (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.comp (.of ((𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev))) (.comp (.of (runit ((R ⊗ dP.dual) ⊗ P))) (.of (blockClose dP R))))))) (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.comp (.of ((𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev))) (.comp (.of ((blockClose dP R ⊗ₘ 𝟙 (unitObj B)))) (.of (runit R)))))))
      (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ◁ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ◁ (𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev) ◁ (runitNat (blockClose dP R)).inv) =
    (𝟙 dR.dual ⊗ₘ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) ◁ (𝟙 dR.dual ⊗ₘ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) ◁ (𝟙 dR.dual ⊗ₘ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) ◁ (𝟙 dR.dual ⊗ₘ ((𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev))) ◁ ((tensorLeftComp dR.dual (runit ((R ⊗ dP.dual) ⊗ P)) (blockClose dP R)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (runitNat (blockClose dP R)).inv) ≫ (tensorLeftComp dR.dual ((blockClose dP R ⊗ₘ 𝟙 (unitObj B))) (runit R)).inv) := by
  erw [splitCellL_whiskerLeft, splitCellL_whiskerLeft, splitCellL_whiskerLeft, splitCellL_whiskerLeft, splitCellL_two]
  rfl

/-- θ's sixth cell (`blockInterchange`) in the slot: the second block of `evalGen_comp_evaluator`'s prefix. -/
theorem splitCellL_theta₆ :
    splitCellL dR.dual (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.comp (.of ((𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev))) (.comp (.of ((blockClose dP R ⊗ₘ 𝟙 (unitObj B)))) (.of (runit R))))))) (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.comp (.of ((blockClose dP R ⊗ₘ 𝟙 (dS.dual ⊗ S)))) (.comp (.of ((𝟙 R ⊗ₘ dS.ev))) (.of (runit R)))))))
      (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ◁ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ◁ ((α_ (𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev) (blockClose dP R ⊗ₘ 𝟙 (unitObj B)) (runit R)).inv ≫ (blockInterchange (blockClose dP R) dS.ev).hom ▷ runit R ≫ (α_ (blockClose dP R ⊗ₘ 𝟙 (dS.dual ⊗ S)) (𝟙 R ⊗ₘ dS.ev) (runit R)).hom)) =
    (𝟙 dR.dual ⊗ₘ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) ◁ (𝟙 dR.dual ⊗ₘ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) ◁ (𝟙 dR.dual ⊗ₘ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) ◁ ((α_ _ _ _).inv ≫ ((tensorLeftComp dR.dual ((𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev)) ((blockClose dP R ⊗ₘ 𝟙 (unitObj B)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (blockInterchange (blockClose dP R) dS.ev).hom) ≫ (tensorLeftComp dR.dual ((blockClose dP R ⊗ₘ 𝟙 (dS.dual ⊗ S))) ((𝟙 R ⊗ₘ dS.ev))).inv) ▷ (𝟙 dR.dual ⊗ₘ (runit R)) ≫ (α_ _ _ _).hom) := by
  erw [splitCellL_whiskerLeft, splitCellL_whiskerLeft, splitCellL_whiskerLeft, splitCellL_comp _ _ (.comp (.comp (.of ((𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev))) (.of ((blockClose dP R ⊗ₘ 𝟙 (unitObj B))))) (.of (runit R))) _, splitCellL_comp _ _ (.comp (.comp (.of ((blockClose dP R ⊗ₘ 𝟙 (dS.dual ⊗ S)))) (.of ((𝟙 R ⊗ₘ dS.ev)))) (.of (runit R))) _, splitCellL_assoc_inv, splitCellL_whiskerRight, splitCellL_two, splitCellL_assoc]
  rfl

/-- θ's second cell (the pentagonator at the slot's `a_{P,S',S}`, its four letters re-nested) in the slot. -/
theorem splitCellL_theta₂ :
    splitCellL dR.dual (.comp (.of ((𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S))) (.comp (.of ((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) (.comp (.of ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P))) (.of (blockClose dP R))))) (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.comp (.of (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) (.comp (.of ((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) (.comp (.of ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P))) (.of (blockClose dP R))))))))
      ((pentagonInvPair (R ⊗ dP.dual) P dS.dual S).hom ▷ ((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ≫ blockClose dP R) ≫ (α_ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ≫ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ≫ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) ((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ≫ blockClose dP R)).hom ≫ assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ◁ ((α_ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ≫ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) ((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ≫ blockClose dP R)).hom ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ◁ (α_ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) ((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ≫ blockClose dP R)).hom)) =
    ((tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (pentagonInvPair (R ⊗ dP.dual) P dS.dual S).hom) ≫ (tensorLeftComp dR.dual (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ≫ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ≫ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))).inv ≫ (𝟙 dR.dual ⊗ₘ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) ◁ ((tensorLeftComp dR.dual ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)) (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ≫ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))).inv ≫ (𝟙 dR.dual ⊗ₘ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) ◁ (tensorLeftComp dR.dual (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))).inv)) ▷ ((𝟙 dR.dual ⊗ₘ ((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) ≫ (𝟙 dR.dual ⊗ₘ ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P))) ≫ (𝟙 dR.dual ⊗ₘ (blockClose dP R))) ≫ (α_ _ _ _).hom ≫ (𝟙 dR.dual ⊗ₘ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) ◁ ((α_ _ _ _).hom ≫ (𝟙 dR.dual ⊗ₘ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) ◁ (α_ _ _ _).hom) := by
  erw [splitCellL_comp _ _ (.comp (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.of (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)))))) (.comp (.of ((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) (.comp (.of ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P))) (.of (blockClose dP R))))) _, splitCellL_comp _ _ (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.comp (.of ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.of (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))))) (.comp (.of ((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) (.comp (.of ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P))) (.of (blockClose dP R)))))) _, splitCellL_whiskerRight, splitCellL_of_left, splitLeft_four_hom, splitCellL_assoc, splitCellL_whiskerLeft, splitCellL_comp _ _ (.comp (.of ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) (.comp (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.of (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)))) (.comp (.of ((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) (.comp (.of ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P))) (.of (blockClose dP R)))))) _, splitCellL_assoc, splitCellL_whiskerLeft, splitCellL_assoc]
  rfl

/-- θ's third cell (`k16Gen` on the window `a_{Bx,P,S'⊗S} ⊙ (U ⊗ (U ⊗ E'_S))`) in the slot. -/
theorem splitCellL_theta₃ :
    splitCellL dR.dual (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.comp (.of (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) (.comp (.of ((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) (.comp (.of ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P))) (.of (blockClose dP R)))))))) (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.comp (.of ((𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev))) (.comp (.of (assoc (R ⊗ dP.dual) P (unitObj B))) (.comp (.of ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P))) (.of (blockClose dP R))))))))
      (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ◁ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ◁ ((α_ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) (𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ≫ blockClose dP R)).inv ≫ (k16Gen (R ⊗ dP.dual) P dS.ev).hom ▷ ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ≫ blockClose dP R) ≫ (α_ (𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev) (assoc (R ⊗ dP.dual) P (unitObj B)) ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ≫ blockClose dP R)).hom)) =
    (𝟙 dR.dual ⊗ₘ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) ◁ (𝟙 dR.dual ⊗ₘ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) ◁ (𝟙 dR.dual ⊗ₘ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) ◁ ((α_ _ _ _).inv ≫ ((tensorLeftComp dR.dual (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) ((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (k16Gen (R ⊗ dP.dual) P dS.ev).hom) ≫ (tensorLeftComp dR.dual ((𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev)) (assoc (R ⊗ dP.dual) P (unitObj B))).inv) ▷ ((𝟙 dR.dual ⊗ₘ ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P))) ≫ (𝟙 dR.dual ⊗ₘ (blockClose dP R))) ≫ (α_ _ _ _).hom) := by
  erw [splitCellL_whiskerLeft, splitCellL_whiskerLeft, splitCellL_whiskerLeft, splitCellL_comp _ _ (.comp (.comp (.of (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) (.of ((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev))))) (.comp (.of ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P))) (.of (blockClose dP R)))) _, splitCellL_comp _ _ (.comp (.comp (.of ((𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev))) (.of (assoc (R ⊗ dP.dual) P (unitObj B)))) (.comp (.of ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P))) (.of (blockClose dP R)))) _, splitCellL_assoc_inv, splitCellL_whiskerRight, splitCellL_two, splitCellL_assoc]
  rfl

/-- θ's fourth cell (the triangle `rightTwoUnitor⁻¹`) in the slot. -/
theorem splitCellL_theta₄ :
    splitCellL dR.dual (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.comp (.of ((𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev))) (.comp (.of (assoc (R ⊗ dP.dual) P (unitObj B))) (.comp (.of ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P))) (.of (blockClose dP R)))))))) (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.comp (.of ((𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev))) (.comp (.of (runit ((R ⊗ dP.dual) ⊗ P))) (.of (blockClose dP R)))))))
      (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ◁ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ◁ (𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev) ◁ ((α_ (assoc (R ⊗ dP.dual) P (unitObj B)) (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) (blockClose dP R)).inv ≫ (rightTwoUnitor (R ⊗ dP.dual) P).inv ▷ blockClose dP R)) =
    (𝟙 dR.dual ⊗ₘ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) ◁ (𝟙 dR.dual ⊗ₘ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) ◁ (𝟙 dR.dual ⊗ₘ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) ◁ (𝟙 dR.dual ⊗ₘ ((𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev))) ◁ ((α_ _ _ _).inv ≫ ((tensorLeftComp dR.dual (assoc (R ⊗ dP.dual) P (unitObj B)) ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (rightTwoUnitor (R ⊗ dP.dual) P).inv)) ▷ (𝟙 dR.dual ⊗ₘ (blockClose dP R))) := by
  erw [splitCellL_whiskerLeft, splitCellL_whiskerLeft, splitCellL_whiskerLeft, splitCellL_whiskerLeft, splitCellL_comp _ _ (.comp (.comp (.of (assoc (R ⊗ dP.dual) P (unitObj B))) (.of ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P)))) (.of (blockClose dP R))) _, splitCellL_assoc_inv, splitCellL_whiskerRight, splitCellL_two_of]
  rfl

/-- θ's seventh cell (`tensorIdRight⁻¹`, `assocNat⁻¹` = `(assocNatFirst bcP S' S)⁻¹`) in the slot. -/
theorem splitCellL_theta₇ :
    splitCellL dR.dual (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.comp (.of ((blockClose dP R ⊗ₘ 𝟙 (dS.dual ⊗ S)))) (.comp (.of ((𝟙 R ⊗ₘ dS.ev))) (.of (runit R))))))) (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S))) (.comp (.of (assoc R dS.dual S)) (.comp (.of ((𝟙 R ⊗ₘ dS.ev))) (.of (runit R)))))))
      (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ◁ ((α_ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) (blockClose dP R ⊗ₘ 𝟙 (dS.dual ⊗ S)) ((𝟙 R ⊗ₘ dS.ev) ≫ runit R)).inv ≫ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ◁ (tensorIdRight (blockClose dP R) dS.dual S).inv ≫ (assocNat (blockClose dP R) (𝟙 dS.dual) (𝟙 S)).inv) ▷ ((𝟙 R ⊗ₘ dS.ev) ≫ runit R) ≫ (α_ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) (assoc R dS.dual S) ((𝟙 R ⊗ₘ dS.ev) ≫ runit R)).hom)) =
    (𝟙 dR.dual ⊗ₘ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) ◁ (𝟙 dR.dual ⊗ₘ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) ◁ ((α_ _ _ _).inv ≫ ((tensorLeftComp dR.dual (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ((blockClose dP R ⊗ₘ 𝟙 (dS.dual ⊗ S)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ◁ (tensorIdRight (blockClose dP R) dS.dual S).inv ≫ (assocNat (blockClose dP R) (𝟙 dS.dual) (𝟙 S)).inv)) ≫ (tensorLeftComp dR.dual (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S)) (assoc R dS.dual S)).inv) ▷ ((𝟙 dR.dual ⊗ₘ ((𝟙 R ⊗ₘ dS.ev))) ≫ (𝟙 dR.dual ⊗ₘ (runit R))) ≫ (α_ _ _ _).hom) := by
  erw [splitCellL_whiskerLeft, splitCellL_whiskerLeft, splitCellL_comp _ _ (.comp (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.of ((blockClose dP R ⊗ₘ 𝟙 (dS.dual ⊗ S))))) (.comp (.of ((𝟙 R ⊗ₘ dS.ev))) (.of (runit R)))) _, splitCellL_comp _ _ (.comp (.comp (.of (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S))) (.of (assoc R dS.dual S))) (.comp (.of ((𝟙 R ⊗ₘ dS.ev))) (.of (runit R)))) _, splitCellL_assoc_inv, splitCellL_whiskerRight, splitCellL_two, splitCellL_assoc]
  rfl


/-- B1's first two cells `λ⁻¹ ; χ'` are the split `tensorLeftComp⁻¹` of `U_{R'} ⊗ (P-word ⊙ bcS_R)`. -/
theorem b12_eq :
    (tensorFun B).map₂ ((λ_ (𝟙 dR.dual)).inv ×ₘ 𝟙 (closingCompBot dS dP)) ≫
        ((tensorFun B).mapComp (𝟙 dR.dual ×ₘ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S)) (𝟙 dR.dual ×ₘ blockClose dS R)).hom =
      (tensorLeftComp dR.dual ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) (blockClose dS R)).inv := by
  simp only [tensorLeftComp, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv]

/-- θ's last cell (the two letters of `ρ` re-nested) in the slot, read into the two-letter word `ρ ⊙ cB`: the associator, the merge
of `ρ`'s two letters, and (under `U_{R'} ⊗ ρ`) the merges of `cB`'s four letters (B1's `b3` and `b1 ; b2` read backwards). -/
theorem splitCellL_thetaEnd :
    splitCellL dR.dual (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S))) (.comp (.of (assoc R dS.dual S)) (.comp (.of ((𝟙 R ⊗ₘ dS.ev))) (.of (runit R))))))) (.comp (.of (openRebracket R P dP.dual S dS.dual)) (.of (closingCompBot dS dP))) (α_ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) (closingCompBot dS dP)).inv =
      (α_ _ _ _).inv ≫ (tensorLeftComp dR.dual (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)).hom ▷ ((𝟙 dR.dual ⊗ₘ (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S))) ≫ (𝟙 dR.dual ⊗ₘ (assoc R dS.dual S)) ≫ (𝟙 dR.dual ⊗ₘ ((𝟙 R ⊗ₘ dS.ev))) ≫ (𝟙 dR.dual ⊗ₘ (runit R))) ≫
        (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ◁
          ((𝟙 dR.dual ⊗ₘ (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S))) ◁ (tensorLeftComp₃ dR.dual (assoc R dS.dual S) (𝟙 R ⊗ₘ dS.ev) (runit R)).hom ≫ (tensorLeftComp dR.dual ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) (blockClose dS R)).hom) := by
  conv_lhs => rw [← Category.comp_id (α_ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) (closingCompBot dS dP)).inv]
  erw [splitCellL_comp _ _ (.comp (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.of ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)))) (.comp (.of (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S))) (.comp (.of (assoc R dS.dual S)) (.comp (.of ((𝟙 R ⊗ₘ dS.ev))) (.of (runit R)))))) _, splitCellL_assoc_inv]
  congr 1
  rw [← eqToHom_refl ((assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)) ≫ closingCompBot dS dP) rfl]
  erw [splitCellL_eqToHom, eqToHom_refl, Category.id_comp, Iso.inv_comp_eq, splitLeft_two_hom, splitLeft_comp_hom, splitLeft_two_hom,
    splitLeft_four_hom]
  dsimp only [Word.eval_comp, Word.eval_of, Iso.symm_hom, wordL_comp, wordL_of]
  simp only [tensorLeftComp₃, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
  rw [← whisker_exchange_assoc, inv_hom_whiskerRight_assoc]
  simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, Category.assoc, Category.id_comp, Category.comp_id, Iso.inv_hom_id,
    whiskerLeft_id]

/-- θ's seventh cell in the slot against B1's `pentSrc₂` (`U_{R'} ⊗ assocNatFirst bcP S' S` between the same splits): they cancel. -/
theorem theta₇_pentSrc₂_cancel :
    (tensorLeftComp dR.dual (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) (blockClose dP R ⊗ₘ 𝟙 (dS.dual ⊗ S))).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ◁ (tensorIdRight (blockClose dP R) dS.dual S).inv ≫ (assocNat (blockClose dP R) (𝟙 dS.dual) (𝟙 S)).inv)) ≫
        (tensorLeftComp dR.dual ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) (assoc R dS.dual S)).inv ≫ pentSrc₂ dR.dual (blockClose dP R) dS.dual S = 𝟙 _ := by
  rw [pentSrc₂_eq]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc ((tensorFun B).map₂ _), ← map₂_fst_id_comp]
  simp only [assocNatFirst, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp, Iso.inv_hom_id,
    whiskerLeft_id]
  rw [show (𝟙 (𝟙 dR.dual) ×ₘ 𝟙 ((assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ≫ (blockClose dP R ⊗ₘ 𝟙 (dS.dual ⊗ S))) : (𝟙 dR.dual, (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ≫ (blockClose dP R ⊗ₘ 𝟙 (dS.dual ⊗ S))) ⟶ (𝟙 dR.dual, (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ≫ (blockClose dP R ⊗ₘ 𝟙 (dS.dual ⊗ S)))) = 𝟙 (𝟙 dR.dual, (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ≫ (blockClose dP R ⊗ₘ 𝟙 (dS.dual ⊗ S))) from rfl,
    PrelaxFunctor.map₂_id, Category.id_comp, Iso.hom_inv_id]

/-- The merges of `cB`'s four letters (`b1`–`b3` read backwards) against the splits: identity. -/
theorem merge_split_cancel :
    ((𝟙 dR.dual ⊗ₘ (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S))) ◁ (tensorLeftComp₃ dR.dual (assoc R dS.dual S) (𝟙 R ⊗ₘ dS.ev) (runit R)).hom ≫ (tensorLeftComp dR.dual ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) (blockClose dS R)).hom) ≫ ((tensorLeftComp dR.dual (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S)) (blockClose dS R)).inv ≫ (𝟙 dR.dual ⊗ₘ (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S))) ◁ (tensorLeftComp₃ dR.dual (assoc R dS.dual S) (𝟙 R ⊗ₘ dS.ev) (runit R)).inv) = 𝟙 _ := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id,
    Category.comp_id]

set_option maxHeartbeats 1600000 in
/-- **The head of the bottom side**: `U_{R'} ⊗ θ`, the split `tensorLeftComp (ρ, cB)⁻¹` and B1's `b1`–`b3` (the splits of `U_{R'} ⊗ cB`), as the
chain of θ's seven cells in the slot `U_{R'} ⊗ (−)` between the split words, the associator and the merge of `ρ`'s letters. -/
theorem theta_head :
    (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (closeInterchange dS dP).hom) ≫
        (tensorLeftComp dR.dual (openRebracket R P dP.dual S dS.dual) (closingCompBot dS dP)).inv ≫
        (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ◁ ((tensorLeftComp dR.dual (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S)) (blockClose dS R)).inv ≫ (𝟙 dR.dual ⊗ₘ (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S))) ◁ (tensorLeftComp₃ dR.dual (assoc R dS.dual S) (𝟙 R ⊗ₘ dS.ev) (runit R)).inv) =
      (tensorLeftComp dR.dual (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P) (blockClose dP R)).inv ≫ (((tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorLeftComp₃ (R ⊗ dP.dual) (assoc P dS.dual S) (𝟙 P ⊗ₘ dS.ev) (runit P)).inv) ≫ (tensorLeftComp₃ dR.dual (𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S) (𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P)).inv) ▷ (𝟙 dR.dual ⊗ₘ (blockClose dP R)) ≫ (α_ _ _ _).hom ≫ (𝟙 dR.dual ⊗ₘ ((𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S))) ◁ (α_ _ _ _).hom) ≫ (((tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (pentagonInvPair (R ⊗ dP.dual) P dS.dual S).hom) ≫ (tensorLeftComp dR.dual (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ≫ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ≫ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))).inv ≫ (𝟙 dR.dual ⊗ₘ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) ◁ ((tensorLeftComp dR.dual ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)) (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ≫ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))).inv ≫ (𝟙 dR.dual ⊗ₘ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) ◁ (tensorLeftComp dR.dual (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))).inv)) ▷ ((𝟙 dR.dual ⊗ₘ ((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) ≫ (𝟙 dR.dual ⊗ₘ ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P))) ≫ (𝟙 dR.dual ⊗ₘ (blockClose dP R))) ≫ (α_ _ _ _).hom ≫ (𝟙 dR.dual ⊗ₘ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) ◁ ((α_ _ _ _).hom ≫ (𝟙 dR.dual ⊗ₘ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) ◁ (α_ _ _ _).hom)) ≫ ((𝟙 dR.dual ⊗ₘ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) ◁ (𝟙 dR.dual ⊗ₘ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) ◁ (𝟙 dR.dual ⊗ₘ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) ◁ ((α_ _ _ _).inv ≫ ((tensorLeftComp dR.dual (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) ((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (k16Gen (R ⊗ dP.dual) P dS.ev).hom) ≫ (tensorLeftComp dR.dual ((𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev)) (assoc (R ⊗ dP.dual) P (unitObj B))).inv) ▷ ((𝟙 dR.dual ⊗ₘ ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P))) ≫ (𝟙 dR.dual ⊗ₘ (blockClose dP R))) ≫ (α_ _ _ _).hom)) ≫ ((𝟙 dR.dual ⊗ₘ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) ◁ (𝟙 dR.dual ⊗ₘ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) ◁ (𝟙 dR.dual ⊗ₘ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) ◁ (𝟙 dR.dual ⊗ₘ ((𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev))) ◁ ((α_ _ _ _).inv ≫ ((tensorLeftComp dR.dual (assoc (R ⊗ dP.dual) P (unitObj B)) ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (rightTwoUnitor (R ⊗ dP.dual) P).inv)) ▷ (𝟙 dR.dual ⊗ₘ (blockClose dP R)))) ≫ ((𝟙 dR.dual ⊗ₘ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) ◁ (𝟙 dR.dual ⊗ₘ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) ◁ (𝟙 dR.dual ⊗ₘ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) ◁ (𝟙 dR.dual ⊗ₘ ((𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev))) ◁ ((tensorLeftComp dR.dual (runit ((R ⊗ dP.dual) ⊗ P)) (blockClose dP R)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (runitNat (blockClose dP R)).inv) ≫ (tensorLeftComp dR.dual ((blockClose dP R ⊗ₘ 𝟙 (unitObj B))) (runit R)).inv)) ≫ ((𝟙 dR.dual ⊗ₘ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) ◁ (𝟙 dR.dual ⊗ₘ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) ◁ (𝟙 dR.dual ⊗ₘ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) ◁ ((α_ _ _ _).inv ≫ ((tensorLeftComp dR.dual ((𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev)) ((blockClose dP R ⊗ₘ 𝟙 (unitObj B)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (blockInterchange (blockClose dP R) dS.ev).hom) ≫ (tensorLeftComp dR.dual ((blockClose dP R ⊗ₘ 𝟙 (dS.dual ⊗ S))) ((𝟙 R ⊗ₘ dS.ev))).inv) ▷ (𝟙 dR.dual ⊗ₘ (runit R)) ≫ (α_ _ _ _).hom)) ≫ ((𝟙 dR.dual ⊗ₘ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) ◁ (𝟙 dR.dual ⊗ₘ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) ◁ ((α_ _ _ _).inv ≫ ((tensorLeftComp dR.dual (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ((blockClose dP R ⊗ₘ 𝟙 (dS.dual ⊗ S)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ◁ (tensorIdRight (blockClose dP R) dS.dual S).inv ≫ (assocNat (blockClose dP R) (𝟙 dS.dual) (𝟙 S)).inv)) ≫ (tensorLeftComp dR.dual (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S)) (assoc R dS.dual S)).inv) ▷ ((𝟙 dR.dual ⊗ₘ ((𝟙 R ⊗ₘ dS.ev))) ≫ (𝟙 dR.dual ⊗ₘ (runit R))) ≫ (α_ _ _ _).hom)) ≫
        (α_ _ _ _).inv ≫ (tensorLeftComp dR.dual (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)).hom ▷ ((𝟙 dR.dual ⊗ₘ (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S))) ≫ (𝟙 dR.dual ⊗ₘ (assoc R dS.dual S)) ≫ (𝟙 dR.dual ⊗ₘ ((𝟙 R ⊗ₘ dS.ev))) ≫ (𝟙 dR.dual ⊗ₘ (runit R))) := by
  have e : (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (closeInterchange dS dP).hom) =
      (splitLeft dR.dual (.comp (.of ((𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P))) (.of (blockClose dP R)))).hom ≫ splitCellL dR.dual (.comp (.of ((𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P))) (.of (blockClose dP R))) (.comp (.of (openRebracket R P dP.dual S dS.dual)) (.of (closingCompBot dS dP))) (closeInterchange dS dP).hom ≫ (splitLeft dR.dual (.comp (.of (openRebracket R P dP.dual S dS.dual)) (.of (closingCompBot dS dP)))).inv :=
    map₂_eq_splitCellL dR.dual (.comp (.of ((𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P))) (.of (blockClose dP R))) (.comp (.of (openRebracket R P dP.dual S dS.dual)) (.of (closingCompBot dS dP))) (closeInterchange dS dP).hom
  erw [e]
  rw [closeInterchange_hom_nested]
  erw [splitCellL_comp _ _ (.comp (.of ((𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S))) (.comp (.of ((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) (.comp (.of ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P))) (.of (blockClose dP R))))) _, splitCellL_comp _ _ (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.comp (.of (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) (.comp (.of ((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) (.comp (.of ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P))) (.of (blockClose dP R)))))))) _, splitCellL_comp _ _ (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.comp (.of ((𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev))) (.comp (.of (assoc (R ⊗ dP.dual) P (unitObj B))) (.comp (.of ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P))) (.of (blockClose dP R)))))))) _, splitCellL_comp _ _ (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.comp (.of ((𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev))) (.comp (.of (runit ((R ⊗ dP.dual) ⊗ P))) (.of (blockClose dP R))))))) _,
    splitCellL_comp _ _ (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.comp (.of ((𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev))) (.comp (.of ((blockClose dP R ⊗ₘ 𝟙 (unitObj B)))) (.of (runit R))))))) _, splitCellL_comp _ _ (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.comp (.of ((blockClose dP R ⊗ₘ 𝟙 (dS.dual ⊗ S)))) (.comp (.of ((𝟙 R ⊗ₘ dS.ev))) (.of (runit R))))))) _, splitCellL_comp _ _ (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S))) (.comp (.of (assoc R dS.dual S)) (.comp (.of ((𝟙 R ⊗ₘ dS.ev))) (.of (runit R))))))) _,
    splitCellL_theta₁, splitCellL_theta₂, splitCellL_theta₃, splitCellL_theta₄, splitCellL_theta₅, splitCellL_theta₆, splitCellL_theta₇,
    splitCellL_thetaEnd]
  dsimp only [wordL_of, wordL_comp, Word.eval_of, Word.eval_comp]
  rw [splitLeft_two_hom, splitLeft_two_inv]
  simp only [Iso.symm_hom, Iso.symm_inv, Category.assoc, Iso.hom_inv_id_assoc]
  rw [show (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ◁ ((𝟙 dR.dual ⊗ₘ (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S))) ◁ (tensorLeftComp₃ dR.dual (assoc R dS.dual S) (𝟙 R ⊗ₘ dS.ev) (runit R)).hom ≫ (tensorLeftComp dR.dual ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) (blockClose dS R)).hom) ≫
      (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ◁ ((tensorLeftComp dR.dual (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S)) (blockClose dS R)).inv ≫ (𝟙 dR.dual ⊗ₘ (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S))) ◁ (tensorLeftComp₃ dR.dual (assoc R dS.dual S) (𝟙 R ⊗ₘ dS.ev) (runit R)).inv) = 𝟙 _ from by
    rw [← whiskerLeft_comp, merge_split_cancel, whiskerLeft_id], Category.comp_id]


end Cattrace.ShadowDatum
