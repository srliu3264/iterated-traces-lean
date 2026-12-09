import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkCloseOpenNested
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkPostTopNormal
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SplitLLCell

/-!
# The evaluation link: N3's inner cell `U_{R'} ⊗ (U_R ⊗ innerS)` as a `wordCell` of the composite slot ((II), step (f), (2))

For `lem_three_block_openings_eval_link_post_structural` (EVAL_LINK_PLAN.md §5e (f), step (2)). `innerS dS dP = closeOpen dP dS ; closeRebracket⁻¹`
is a 2-cell between the bracketed words `(U_{P'} ⊗ bcS) ⊙ E'_P` and `l1 ⊙ l2 ⊙ E_ev`; N3 carries it as `U_{R'} ⊗ (U_R ⊗ innerS)` between the
tensorator merges J1a, J1b and the splits J3a, J3b — which are exactly the word splits `splitLL R R'` of the two words (`SplitLLCell`), so
the block J1a ≫ J1b ≫ U ⊗ (U ⊗ innerS) ≫ J3a ≫ J3b is `wordCell ((tensorLeft R).comp (tensorLeft R')) w₀ w₄ innerS` (`top_inner_wordCell`),
and `innerS_wordCell` computes it letter by letter: the twelve cells of `innerS` (`closeOpen_hom_nested`, `innerS_eq`) become whiskered
tensorators and associators on the split letters, with THE INNER EVALUATION `U_{R'} ⊗ (U_R ⊗ evalSlot dP E'_S)` appearing once, under
`U_{R'} ⊗ (U_R ⊗ a•) ⊙ U_{R'} ⊗ (U_R ⊗ (a• ⊗ U)) ⊙ U_{R'} ⊗ (U_R ⊗ a)` and after `(splitLL wflat)⁻¹`. Over `[SymmetricMonoidalBicategoryWeak B]`.
G2 hand rightB, 2026-11-14.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory Cattrace.Pseudofunctor
open Cattrace.Pseudofunctor.StrongTrans (Word)

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)

/-- The composite slot `U_{R'} ⊗ (U_R ⊗ (−))` of the inner cell. -/
abbrev innerF : B ⥤ᵖ B := (tensorLeft R).comp (tensorLeft dR.dual)

/-- Cell 1 of `innerS` on the split words: θ₁ of `innerS` (`tensorLeftComp₃⁻¹` of `U_{P'} ⊗ bcS`) on the split words. -/
theorem innerS_cell1 :
    wordCell (innerF dR) (.comp (.of ((𝟙 dP.dual ⊗ₘ blockClose dS P))) (.of (dP.ev))) (.comp (.comp (.of ((𝟙 dP.dual ⊗ₘ assoc P dS.dual S))) (.comp (.of ((𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) (.of ((𝟙 dP.dual ⊗ₘ runit P))))) (.of (dP.ev)))
      ((tensorLeftComp₃ dP.dual (assoc P dS.dual S) (𝟙 P ⊗ₘ dS.ev) (runit P)).inv ▷ dP.ev) =
    ((tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ (tensorLeftComp₃ dP.dual (assoc P dS.dual S) (𝟙 P ⊗ₘ dS.ev) (runit P)).inv)) ≫ (splitLL R dR.dual (.comp (.of ((𝟙 dP.dual ⊗ₘ assoc P dS.dual S))) (.comp (.of ((𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) (.of ((𝟙 dP.dual ⊗ₘ runit P)))))).hom) ▷ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev)) := by
  erw [wordCell_whiskerRight, wordCell_of_left]
  rfl

/-- Cell 2 of `innerS` on the split words: the first associator of the S-window's letters. -/
theorem innerS_cell2 :
    wordCell (innerF dR) (.comp (.comp (.of ((𝟙 dP.dual ⊗ₘ assoc P dS.dual S))) (.comp (.of ((𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) (.of ((𝟙 dP.dual ⊗ₘ runit P))))) (.of (dP.ev))) (.comp (.of ((𝟙 dP.dual ⊗ₘ assoc P dS.dual S))) (.comp (.comp (.of ((𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) (.of ((𝟙 dP.dual ⊗ₘ runit P)))) (.of (dP.ev))))
      ((α_ (𝟙 dP.dual ⊗ₘ assoc P dS.dual S) ((𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ≫ (𝟙 dP.dual ⊗ₘ runit P)) dP.ev).hom) =
    (α_ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ assoc P dS.dual S))) ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ runit P)))) (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev))).hom := by
  erw [wordCell_assoc]
  rfl

/-- Cell 3 of `innerS` on the split words: the second associator. -/
theorem innerS_cell3 :
    wordCell (innerF dR) (.comp (.of ((𝟙 dP.dual ⊗ₘ assoc P dS.dual S))) (.comp (.comp (.of ((𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) (.of ((𝟙 dP.dual ⊗ₘ runit P)))) (.of (dP.ev)))) (.comp (.of ((𝟙 dP.dual ⊗ₘ assoc P dS.dual S))) (.comp (.of ((𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) (.comp (.of ((𝟙 dP.dual ⊗ₘ runit P))) (.of (dP.ev)))))
      ((𝟙 dP.dual ⊗ₘ assoc P dS.dual S) ◁ (α_ (𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) (𝟙 dP.dual ⊗ₘ runit P) dP.ev).hom) =
    (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ assoc P dS.dual S))) ◁ (α_ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ runit P))) (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev))).hom := by
  erw [wordCell_whiskerLeft, wordCell_assoc]
  rfl

/-- Cell 4 of `innerS` on the split words: the pentagonator `pIP(P', P, S', S)` on `U_{P'} ⊗ a_{P,S',S}`. -/
theorem innerS_cell4 :
    wordCell (innerF dR) (.comp (.of ((𝟙 dP.dual ⊗ₘ assoc P dS.dual S))) (.comp (.of ((𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) (.comp (.of ((𝟙 dP.dual ⊗ₘ runit P))) (.of (dP.ev))))) (.comp (.comp (.of (assocInv dP.dual (P ⊗ dS.dual) S)) (.comp (.of ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (assoc (dP.dual ⊗ P) dS.dual S)) (.of (assoc dP.dual P (dS.dual ⊗ S)))))) (.comp (.of ((𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) (.comp (.of ((𝟙 dP.dual ⊗ₘ runit P))) (.of (dP.ev)))))
      ((pentagonInvPair dP.dual P dS.dual S).hom ▷ ((𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ≫ (𝟙 dP.dual ⊗ₘ runit P) ≫ dP.ev)) =
    ((tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ (pentagonInvPair dP.dual P dS.dual S).hom)) ≫ (splitLL R dR.dual (.comp (.of (assocInv dP.dual (P ⊗ dS.dual) S)) (.comp (.of ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (assoc (dP.dual ⊗ P) dS.dual S)) (.of (assoc dP.dual P (dS.dual ⊗ S))))))).hom) ▷ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ runit P))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev))) := by
  erw [wordCell_whiskerRight, wordCell_of_left]
  rfl

/-- Cell 5 of `innerS` on the split words: the associator after the pentagonator. -/
theorem innerS_cell5 :
    wordCell (innerF dR) (.comp (.comp (.of (assocInv dP.dual (P ⊗ dS.dual) S)) (.comp (.of ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (assoc (dP.dual ⊗ P) dS.dual S)) (.of (assoc dP.dual P (dS.dual ⊗ S)))))) (.comp (.of ((𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) (.comp (.of ((𝟙 dP.dual ⊗ₘ runit P))) (.of (dP.ev))))) (.comp (.of (assocInv dP.dual (P ⊗ dS.dual) S)) (.comp (.comp (.of ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (assoc (dP.dual ⊗ P) dS.dual S)) (.of (assoc dP.dual P (dS.dual ⊗ S))))) (.comp (.of ((𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) (.comp (.of ((𝟙 dP.dual ⊗ₘ runit P))) (.of (dP.ev))))))
      ((α_ (assocInv dP.dual (P ⊗ dS.dual) S) ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S)) ((𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ≫ (𝟙 dP.dual ⊗ₘ runit P) ≫ dP.ev)).hom) =
    (α_ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))) ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ runit P))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev)))).hom := by
  erw [wordCell_assoc]
  rfl

/-- Cell 6 of `innerS` on the split words: the second. -/
theorem innerS_cell6 :
    wordCell (innerF dR) (.comp (.of (assocInv dP.dual (P ⊗ dS.dual) S)) (.comp (.comp (.of ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (assoc (dP.dual ⊗ P) dS.dual S)) (.of (assoc dP.dual P (dS.dual ⊗ S))))) (.comp (.of ((𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) (.comp (.of ((𝟙 dP.dual ⊗ₘ runit P))) (.of (dP.ev)))))) (.comp (.of (assocInv dP.dual (P ⊗ dS.dual) S)) (.comp (.of ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) (.comp (.comp (.of (assoc (dP.dual ⊗ P) dS.dual S)) (.of (assoc dP.dual P (dS.dual ⊗ S)))) (.comp (.of ((𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) (.comp (.of ((𝟙 dP.dual ⊗ₘ runit P))) (.of (dP.ev)))))))
      (assocInv dP.dual (P ⊗ dS.dual) S ◁ (α_ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S)) ((𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ≫ (𝟙 dP.dual ⊗ₘ runit P) ≫ dP.ev)).hom) =
    (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) ◁ (α_ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))) ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ runit P))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev)))).hom := by
  erw [wordCell_whiskerLeft, wordCell_assoc]
  rfl

/-- Cell 7 of `innerS` on the split words: the third: the window `a_{P',P,S'⊗S} ⊙ (U ⊗ (U ⊗ E'_S)) ⊙ (U ⊗ r_P) ⊙ E'_P` assembled. -/
theorem innerS_cell7 :
    wordCell (innerF dR) (.comp (.of (assocInv dP.dual (P ⊗ dS.dual) S)) (.comp (.of ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) (.comp (.comp (.of (assoc (dP.dual ⊗ P) dS.dual S)) (.of (assoc dP.dual P (dS.dual ⊗ S)))) (.comp (.of ((𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) (.comp (.of ((𝟙 dP.dual ⊗ₘ runit P))) (.of (dP.ev))))))) (.comp (.of (assocInv dP.dual (P ⊗ dS.dual) S)) (.comp (.of ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (assoc (dP.dual ⊗ P) dS.dual S)) (.comp (.of (assoc dP.dual P (dS.dual ⊗ S))) (.comp (.of ((𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) (.comp (.of ((𝟙 dP.dual ⊗ₘ runit P))) (.of (dP.ev))))))))
      (assocInv dP.dual (P ⊗ dS.dual) S ◁ ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ◁ (α_ (assoc (dP.dual ⊗ P) dS.dual S) (assoc dP.dual P (dS.dual ⊗ S)) ((𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ≫ (𝟙 dP.dual ⊗ₘ runit P) ≫ dP.ev)).hom)) =
    (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) ◁ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) ◁ (α_ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S)) (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))) ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ runit P))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev)))).hom) := by
  erw [wordCell_whiskerLeft, wordCell_whiskerLeft, wordCell_assoc]
  rfl

/-- Cell 8 of `innerS` on the split words: **the inner evaluation**: `evalSlot dP E'_S` under the three letters, on the split words — `(splitLL wflat)⁻¹ ≫ U_{R'} ⊗ (U_R ⊗ evalSlot dP E'_S)`. -/
theorem innerS_cell8 :
    wordCell (innerF dR) (.comp (.of (assocInv dP.dual (P ⊗ dS.dual) S)) (.comp (.of ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (assoc (dP.dual ⊗ P) dS.dual S)) (.comp (.of (assoc dP.dual P (dS.dual ⊗ S))) (.comp (.of ((𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) (.comp (.of ((𝟙 dP.dual ⊗ₘ runit P))) (.of (dP.ev)))))))) (.comp (.of (assocInv dP.dual (P ⊗ dS.dual) S)) (.comp (.of ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (assoc (dP.dual ⊗ P) dS.dual S)) (.of (((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))))))
      (assocInv dP.dual (P ⊗ dS.dual) S ◁ ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ◁ (assoc (dP.dual ⊗ P) dS.dual S ◁ evalSlot dP dS.ev))) =
    (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) ◁ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) ◁ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S)) ◁ ((splitLL R dR.dual (.comp (.of (assoc dP.dual P (dS.dual ⊗ S))) (.comp (.of ((𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) (.comp (.of ((𝟙 dP.dual ⊗ₘ runit P))) (.of (dP.ev)))))).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ evalSlot dP dS.ev))))) := by
  erw [wordCell_whiskerLeft, wordCell_whiskerLeft, wordCell_whiskerLeft, wordCell_of_right]
  rfl

/-- Cell 9 of `innerS` on the split words: the associator back, first. -/
theorem innerS_cell9 :
    wordCell (innerF dR) (.comp (.of (assocInv dP.dual (P ⊗ dS.dual) S)) (.comp (.of ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (assoc (dP.dual ⊗ P) dS.dual S)) (.of (((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))))) (.comp (.of (assocInv dP.dual (P ⊗ dS.dual) S)) (.comp (.comp (.of ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) (.of (assoc (dP.dual ⊗ P) dS.dual S))) (.of (((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))))
      (assocInv dP.dual (P ⊗ dS.dual) S ◁ (α_ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S) ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv) =
    (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) ◁ (α_ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S)) (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))).inv := by
  erw [wordCell_whiskerLeft, wordCell_assoc_inv]
  rfl

/-- Cell 10 of `innerS` on the split words: second. -/
theorem innerS_cell10 :
    wordCell (innerF dR) (.comp (.of (assocInv dP.dual (P ⊗ dS.dual) S)) (.comp (.comp (.of ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) (.of (assoc (dP.dual ⊗ P) dS.dual S))) (.of (((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))))) (.comp (.comp (.of (assocInv dP.dual (P ⊗ dS.dual) S)) (.comp (.of ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) (.of (assoc (dP.dual ⊗ P) dS.dual S)))) (.of (((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))))
      ((α_ (assocInv dP.dual (P ⊗ dS.dual) S) ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S) ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv) =
    (α_ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S))) (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))).inv := by
  erw [wordCell_assoc_inv]
  rfl

/-- Cell 11 of `innerS` on the split words: `closeRebracket⁻¹` (`L3_PS ⟶ l1 ⊙ l2`) on the split words. -/
theorem innerS_cell11 :
    wordCell (innerF dR) (.comp (.comp (.of (assocInv dP.dual (P ⊗ dS.dual) S)) (.comp (.of ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) (.of (assoc (dP.dual ⊗ P) dS.dual S)))) (.of (((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))) (.comp (.comp (.of ((𝟙 dP.dual ⊗ₘ assoc P dS.dual S))) (.of (assocInv dP.dual P (dS.dual ⊗ S)))) (.of (((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))))
      ((closeRebracket P dP.dual S dS.dual).inv ▷ ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) =
    ((splitLL R dR.dual (.comp (.of (assocInv dP.dual (P ⊗ dS.dual) S)) (.comp (.of ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) (.of (assoc (dP.dual ⊗ P) dS.dual S))))).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ (closeRebracket P dP.dual S dS.dual).inv)) ≫ (splitLL R dR.dual (.comp (.of ((𝟙 dP.dual ⊗ₘ assoc P dS.dual S))) (.of (assocInv dP.dual P (dS.dual ⊗ S))))).hom) ▷ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))) := by
  erw [wordCell_whiskerRight]
  rfl

/-- Cell 12 of `innerS` on the split words: the last associator: the word `l1 ⊙ l2 ⊙ E_ev` of N3. -/
theorem innerS_cell12 :
    wordCell (innerF dR) (.comp (.comp (.of ((𝟙 dP.dual ⊗ₘ assoc P dS.dual S))) (.of (assocInv dP.dual P (dS.dual ⊗ S)))) (.of (((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))) (.comp (.of ((𝟙 dP.dual ⊗ₘ assoc P dS.dual S))) (.comp (.of (assocInv dP.dual P (dS.dual ⊗ S))) (.of (((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))))
      ((α_ (𝟙 dP.dual ⊗ₘ assoc P dS.dual S) (assocInv dP.dual P (dS.dual ⊗ S)) ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).hom) =
    (α_ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ assoc P dS.dual S))) (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assocInv dP.dual P (dS.dual ⊗ S))) (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))).hom := by
  erw [wordCell_assoc]
  rfl

set_option maxHeartbeats 1600000 in
/-- **`innerS` on the split words**: the twelve cells. -/
theorem innerS_wordCell :
    wordCell (innerF dR) (.comp (.of ((𝟙 dP.dual ⊗ₘ blockClose dS P))) (.of (dP.ev))) (.comp (.of ((𝟙 dP.dual ⊗ₘ assoc P dS.dual S))) (.comp (.of (assocInv dP.dual P (dS.dual ⊗ S))) (.of (((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))))) (innerS dS dP) =
      ((tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ (tensorLeftComp₃ dP.dual (assoc P dS.dual S) (𝟙 P ⊗ₘ dS.ev) (runit P)).inv)) ≫ (splitLL R dR.dual (.comp (.of ((𝟙 dP.dual ⊗ₘ assoc P dS.dual S))) (.comp (.of ((𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) (.of ((𝟙 dP.dual ⊗ₘ runit P)))))).hom) ▷ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev)) ≫
      (α_ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ assoc P dS.dual S))) ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ runit P)))) (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev))).hom ≫
      (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ assoc P dS.dual S))) ◁ (α_ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ runit P))) (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev))).hom ≫
      ((tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ (pentagonInvPair dP.dual P dS.dual S).hom)) ≫ (splitLL R dR.dual (.comp (.of (assocInv dP.dual (P ⊗ dS.dual) S)) (.comp (.of ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (assoc (dP.dual ⊗ P) dS.dual S)) (.of (assoc dP.dual P (dS.dual ⊗ S))))))).hom) ▷ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ runit P))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev))) ≫
      (α_ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))) ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ runit P))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev)))).hom ≫
      (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) ◁ (α_ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))) ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ runit P))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev)))).hom ≫
      (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) ◁ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) ◁ (α_ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S)) (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))) ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ runit P))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev)))).hom) ≫
      (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) ◁ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) ◁ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S)) ◁ ((splitLL R dR.dual (.comp (.of (assoc dP.dual P (dS.dual ⊗ S))) (.comp (.of ((𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) (.comp (.of ((𝟙 dP.dual ⊗ₘ runit P))) (.of (dP.ev)))))).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ evalSlot dP dS.ev))))) ≫
      (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) ◁ (α_ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S)) (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))).inv ≫
      (α_ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S))) (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))).inv ≫
      ((splitLL R dR.dual (.comp (.of (assocInv dP.dual (P ⊗ dS.dual) S)) (.comp (.of ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) (.of (assoc (dP.dual ⊗ P) dS.dual S))))).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ (closeRebracket P dP.dual S dS.dual).inv)) ≫ (splitLL R dR.dual (.comp (.of ((𝟙 dP.dual ⊗ₘ assoc P dS.dual S))) (.of (assocInv dP.dual P (dS.dual ⊗ S))))).hom) ▷ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))) ≫
      (α_ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ assoc P dS.dual S))) (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assocInv dP.dual P (dS.dual ⊗ S))) (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))).hom := by
  rw [innerS_eq, closeOpen_hom_nested]
  simp only [Category.assoc]
  change wordCell (innerF dR) (.comp (.of ((𝟙 dP.dual ⊗ₘ blockClose dS P))) (.of (dP.ev))) (.comp (.of ((𝟙 dP.dual ⊗ₘ assoc P dS.dual S))) (.comp (.of (assocInv dP.dual P (dS.dual ⊗ S))) (.of (((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))))) ((tensorLeftComp₃ dP.dual (assoc P dS.dual S) (𝟙 P ⊗ₘ dS.ev) (runit P)).inv ▷ dP.ev ≫ (α_ (𝟙 dP.dual ⊗ₘ assoc P dS.dual S) ((𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ≫ (𝟙 dP.dual ⊗ₘ runit P)) dP.ev).hom ≫ (𝟙 dP.dual ⊗ₘ assoc P dS.dual S) ◁ (α_ (𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) (𝟙 dP.dual ⊗ₘ runit P) dP.ev).hom ≫ (pentagonInvPair dP.dual P dS.dual S).hom ▷ ((𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ≫ (𝟙 dP.dual ⊗ₘ runit P) ≫ dP.ev) ≫ (α_ (assocInv dP.dual (P ⊗ dS.dual) S) ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S)) ((𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ≫ (𝟙 dP.dual ⊗ₘ runit P) ≫ dP.ev)).hom ≫ assocInv dP.dual (P ⊗ dS.dual) S ◁ (α_ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S)) ((𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ≫ (𝟙 dP.dual ⊗ₘ runit P) ≫ dP.ev)).hom ≫ assocInv dP.dual (P ⊗ dS.dual) S ◁ ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ◁ (α_ (assoc (dP.dual ⊗ P) dS.dual S) (assoc dP.dual P (dS.dual ⊗ S)) ((𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ≫ (𝟙 dP.dual ⊗ₘ runit P) ≫ dP.ev)).hom) ≫ assocInv dP.dual (P ⊗ dS.dual) S ◁ ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ◁ (assoc (dP.dual ⊗ P) dS.dual S ◁ evalSlot dP dS.ev)) ≫ assocInv dP.dual (P ⊗ dS.dual) S ◁ (α_ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S) ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ≫ (α_ (assocInv dP.dual (P ⊗ dS.dual) S) ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S) ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ≫ (closeRebracket P dP.dual S dS.dual).inv ▷ ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫ (α_ (𝟙 dP.dual ⊗ₘ assoc P dS.dual S) (assocInv dP.dual P (dS.dual ⊗ S)) ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).hom) = _
  erw [wordCell_comp _ _ (.comp (.comp (.of ((𝟙 dP.dual ⊗ₘ assoc P dS.dual S))) (.comp (.of ((𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) (.of ((𝟙 dP.dual ⊗ₘ runit P))))) (.of (dP.ev))) _, wordCell_comp _ _ (.comp (.of ((𝟙 dP.dual ⊗ₘ assoc P dS.dual S))) (.comp (.comp (.of ((𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) (.of ((𝟙 dP.dual ⊗ₘ runit P)))) (.of (dP.ev)))) _, wordCell_comp _ _ (.comp (.of ((𝟙 dP.dual ⊗ₘ assoc P dS.dual S))) (.comp (.of ((𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) (.comp (.of ((𝟙 dP.dual ⊗ₘ runit P))) (.of (dP.ev))))) _, wordCell_comp _ _ (.comp (.comp (.of (assocInv dP.dual (P ⊗ dS.dual) S)) (.comp (.of ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (assoc (dP.dual ⊗ P) dS.dual S)) (.of (assoc dP.dual P (dS.dual ⊗ S)))))) (.comp (.of ((𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) (.comp (.of ((𝟙 dP.dual ⊗ₘ runit P))) (.of (dP.ev))))) _, wordCell_comp _ _ (.comp (.of (assocInv dP.dual (P ⊗ dS.dual) S)) (.comp (.comp (.of ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (assoc (dP.dual ⊗ P) dS.dual S)) (.of (assoc dP.dual P (dS.dual ⊗ S))))) (.comp (.of ((𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) (.comp (.of ((𝟙 dP.dual ⊗ₘ runit P))) (.of (dP.ev)))))) _, wordCell_comp _ _ (.comp (.of (assocInv dP.dual (P ⊗ dS.dual) S)) (.comp (.of ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) (.comp (.comp (.of (assoc (dP.dual ⊗ P) dS.dual S)) (.of (assoc dP.dual P (dS.dual ⊗ S)))) (.comp (.of ((𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) (.comp (.of ((𝟙 dP.dual ⊗ₘ runit P))) (.of (dP.ev))))))) _, wordCell_comp _ _ (.comp (.of (assocInv dP.dual (P ⊗ dS.dual) S)) (.comp (.of ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (assoc (dP.dual ⊗ P) dS.dual S)) (.comp (.of (assoc dP.dual P (dS.dual ⊗ S))) (.comp (.of ((𝟙 dP.dual ⊗ₘ (𝟙 P ⊗ₘ dS.ev)))) (.comp (.of ((𝟙 dP.dual ⊗ₘ runit P))) (.of (dP.ev)))))))) _, wordCell_comp _ _ (.comp (.of (assocInv dP.dual (P ⊗ dS.dual) S)) (.comp (.of ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (assoc (dP.dual ⊗ P) dS.dual S)) (.of (((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))))) _, wordCell_comp _ _ (.comp (.of (assocInv dP.dual (P ⊗ dS.dual) S)) (.comp (.comp (.of ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) (.of (assoc (dP.dual ⊗ P) dS.dual S))) (.of (((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))))) _, wordCell_comp _ _ (.comp (.comp (.of (assocInv dP.dual (P ⊗ dS.dual) S)) (.comp (.of ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) (.of (assoc (dP.dual ⊗ P) dS.dual S)))) (.of (((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))) _, wordCell_comp _ _ (.comp (.comp (.of ((𝟙 dP.dual ⊗ₘ assoc P dS.dual S))) (.of (assocInv dP.dual P (dS.dual ⊗ S)))) (.of (((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))) _]
  erw [innerS_cell1, innerS_cell2, innerS_cell3, innerS_cell4, innerS_cell5, innerS_cell6, innerS_cell7, innerS_cell8, innerS_cell9, innerS_cell10, innerS_cell11, innerS_cell12]
  simp only [Category.assoc]
  try rfl

/-- **N3's inner block is the `wordCell`**: the merges J1a, J1b (`splitLL⁻¹` at `w₀`), `U_{R'} ⊗ (U_R ⊗ innerS)`, the splits J3a, J3b
(`splitLL` at `w₄`). -/
theorem top_inner_wordCell :
    ((tensorLeftComp dR.dual (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ blockClose dS P)) (𝟙 R ⊗ₘ dP.ev)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorLeftComp R (𝟙 dP.dual ⊗ₘ blockClose dS P) dP.ev).hom)) ≫
      (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ innerS dS dP)) ≫
      ((tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorLeftComp₃ R (𝟙 dP.dual ⊗ₘ assoc P dS.dual S) (assocInv dP.dual P (dS.dual ⊗ S)) ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv) ≫ (tensorLeftComp₃ dR.dual (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ assoc P dS.dual S)) (𝟙 R ⊗ₘ assocInv dP.dual P (dS.dual ⊗ S)) (𝟙 R ⊗ₘ ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))).inv) =
    wordCell (innerF dR) (.comp (.of ((𝟙 dP.dual ⊗ₘ blockClose dS P))) (.of (dP.ev))) (.comp (.of ((𝟙 dP.dual ⊗ₘ assoc P dS.dual S))) (.comp (.of (assocInv dP.dual P (dS.dual ⊗ S))) (.of (((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))))) (innerS dS dP) := by
  rw [← splitLL_two_inv, ← splitLL_three_hom]
  change (wordSplitIso (innerF dR) (.comp (.of ((𝟙 dP.dual ⊗ₘ blockClose dS P))) (.of (dP.ev)))).inv ≫ (innerF dR).map₂ (innerS dS dP) ≫ (wordSplitIso (innerF dR) (.comp (.of ((𝟙 dP.dual ⊗ₘ assoc P dS.dual S))) (.comp (.of (assocInv dP.dual P (dS.dual ⊗ S))) (.of (((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))))).hom = _
  rfl

end Cattrace.ShadowDatum
