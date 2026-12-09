import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkPreMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkPostMirror

/-!
# The evaluation link, upper side, part L3°: the glue (III°) (the mirror of `EvalLinkGlue`)

For `lem_three_block_openings_eval_link_upper`: the mirror of `Weak/ThreeBlockOpenings/EvalLinkGlue.lean` (rightB, 2026-11-14) under the dictionary
(tensor factors reversed, `a ↔ a•`, `L ↔ R`, `b_{X,Y} ↔ b_{Y,X}`, `braidNat f g ↔ braidNat g f`, `tensorLeftComp ↔ tensorRightComp`, every eval_link
cell by its `Mirror` name: `preTopMirror`, `postTopMirror`, `postBotMirror`, `closeInterchangeMirror`, `closingCompTop/BotMirror`, `openRebracketMirror`,
`shiftTailBotMirror`, `closingTailBotMirror`, `topTailShiftAfterMirror`, `closingLinkAfterMirror`, `botTailShiftAfterMirror`, `rebracketPreMirror`,
`skeletonLinkMirror`, `topTailShiftMirror`, `closingLinkMirror`, `botTailShiftMirror`; `pre_link ↦ pre_link_mirror`, `post_link ↦ post_link_mirror`,
`cross_link ↦ cross_link_mirror`): from the two routes cut at their crossings (`EvalLinkCoreMirror`), (I°) `pre_link_mirror`, (II°) `post_link_mirror`
and `cross_link_mirror`, by five `whisker_exchange`s: `evalCloseTopMirror.hom ≫ skeletonLinkMirror.hom ▷ tail = evalCloseBotMirror.hom`, the `hom`
form of the closing claim `evalCloseTopMirror = evalCloseBotMirror ≪≫ whiskerRightIso skeletonLinkMirror⁻¹ tail`, which
`ThreeBlockOpeningsEvalLinkUpper` proves from it by `Iso.ext` (the claim itself is stated only there — rule 5).
Over `[SymmetricMonoidalBicategoryWeak B]`; no cast. G1 hand ED (text protocol for G2), 2026-11-15.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)

set_option maxHeartbeats 1600000 in
/-- **(III°) The glue: the closing claim in `hom` form, upper side.** Mirror of `evalCloseTop_hom_skeletonLink` (`EvalLinkGlue.lean` l. 27): from the
two routes cut at their crossings, (I°), (II°) and `cross_link_mirror`, by `whisker_exchange`. -/
theorem evalCloseTopMirror_hom_skeletonLinkMirror :
    (evalCloseTopMirror dR dS dP).hom ≫ (skeletonLinkMirror R dR.dual P dP.dual S dS.dual).hom ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) =
      (evalCloseBotMirror dR dS dP).hom := by
  have sk : (skeletonLinkMirror R dR.dual P dP.dual S dS.dual).hom = (topTailShiftMirror R dR.dual P dP.dual S dS.dual).inv ≫ (closingLinkMirror R dR.dual P dP.dual S dS.dual).hom ≫ (botTailShiftMirror R dR.dual P dP.dual S dS.dual).hom := by
    simp only [skeletonLinkMirror, Iso.trans_hom, Iso.symm_hom]
  -- the five exchanges (`whisker_exchange`), each on cells acting on disjoint factors
  have ex1 :=
      (whisker_exchange (rebracketPreMirror (dP.dual ⊗ R) P dS.dual S dR.dual).inv (braid dR.dual (S ⊗ (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R)))) ◁ ((botTailShiftAfterMirror R dR.dual P dP.dual S dS.dual).hom ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))))).symm
  have ex2 :=
      (whisker_exchange (braidNat (𝟙 dR.dual) (openRebracketMirror R P dP.dual S dS.dual)).inv ((botTailShiftAfterMirror R dR.dual P dP.dual S dS.dual).hom ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)))).symm
  have ex3 := whisker_exchange (braidNat (𝟙 dR.dual) (openRebracketMirror R P dP.dual S dS.dual)).inv (postBotMirror dR dS dP)
  have ex4 := whisker_exchange (rebracketPreMirror (dP.dual ⊗ R) P dS.dual S dR.dual).inv (braid dR.dual (S ⊗ (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R)))) ◁ postBotMirror dR dS dP)
  have ex5 :=
      whisker_exchange (rebracketPreMirror (dP.dual ⊗ R) P dS.dual S dR.dual).inv ((braidNat (𝟙 dR.dual) (closingCompBotMirror dS dP)).hom ▷ dR.ev)
  rw [evalCloseTopMirror_hom_split, evalCloseBotMirror_hom_split, pre_link_mirror, sk, topTailShiftMirror_inv_after, closingLinkMirror_hom_after, botTailShiftMirror_hom_after]
  calc _ = preTopMirror dR dS dP ⊗≫
        (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ ((braidNat (𝟙 dR.dual) (closingCompTopMirror dS dP)).hom ▷ dR.ev)) ⊗≫
        (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ (braid dR.dual ((S ⊗ (dS.dual ⊗ P)) ⊗ (dP.dual ⊗ R)) ◁ (postTopMirror dR dS dP ⊗≫ (topTailShiftAfterMirror R dR.dual P dP.dual S dS.dual).inv ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) ⊗≫ (closingLinkAfterMirror R dR.dual P dP.dual S dS.dual).hom ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))))) ⊗≫
        ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R)) ◁ ((braidNat (𝟙 dR.dual) (openRebracketMirror R P dP.dual S dS.dual)).inv ▷ (closingTailBotMirror R dR.dual P dP.dual S dS.dual ≫ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)))) ⊗≫
        ((rebracketPreMirror (dP.dual ⊗ R) P dS.dual S dR.dual).inv ▷ (braid dR.dual (S ⊗ (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R)))) ≫ closingTailBotMirror R dR.dual P dP.dual S dS.dual ≫ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ≫ (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ assoc dR.dual S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R)))) ◁ (braid dR.dual (S ⊗ (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R)))) ◁ ((botTailShiftAfterMirror R dR.dual P dP.dual S dS.dual).hom ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))))) ⊗≫
        𝟙 _ := by
        bicategory
    _ = preTopMirror dR dS dP ⊗≫
          (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ ((braidNat (𝟙 dR.dual) (closingCompTopMirror dS dP)).hom ▷ dR.ev)) ⊗≫
          (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ (braid dR.dual ((S ⊗ (dS.dual ⊗ P)) ⊗ (dP.dual ⊗ R)) ◁ (postTopMirror dR dS dP ⊗≫ (topTailShiftAfterMirror R dR.dual P dP.dual S dS.dual).inv ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) ⊗≫ (closingLinkAfterMirror R dR.dual P dP.dual S dS.dual).hom ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))))) ⊗≫
          ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R)) ◁ ((braidNat (𝟙 dR.dual) (openRebracketMirror R P dP.dual S dS.dual)).inv ▷ (closingTailBotMirror R dR.dual P dP.dual S dS.dual ≫ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ≫ ((𝟙 dR.dual ⊗ₘ openRebracketMirror R P dP.dual S dS.dual) ≫ braid dR.dual (S ⊗ (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))))) ◁ ((botTailShiftAfterMirror R dR.dual P dP.dual S dS.dual).hom ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)))) ⊗≫
          (rebracketPreMirror (dP.dual ⊗ R) P dS.dual S dR.dual).inv ▷ (braid dR.dual (S ⊗ (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R)))) ≫ shiftTailBotMirror R dR.dual P dP.dual S dS.dual ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (assocInv P dP.dual R ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ assoc (P ⊗ dP.dual) R dR.dual) ≫ assocInv (S ⊗ dS.dual) (P ⊗ dP.dual) (R ⊗ dR.dual) ≫ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫
          𝟙 _ := by
        rw [ex1]; bicategory
    _ = preTopMirror dR dS dP ⊗≫
          (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ ((braidNat (𝟙 dR.dual) (closingCompTopMirror dS dP)).hom ▷ dR.ev)) ⊗≫
          (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ (braid dR.dual ((S ⊗ (dS.dual ⊗ P)) ⊗ (dP.dual ⊗ R)) ◁ ((postTopMirror dR dS dP ⊗≫ (topTailShiftAfterMirror R dR.dual P dP.dual S dS.dual).inv ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) ⊗≫ (closingLinkAfterMirror R dR.dual P dP.dual S dS.dual).hom ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) ⊗≫ (openRebracketMirror R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual) ◁ ((botTailShiftAfterMirror R dR.dual P dP.dual S dS.dual).hom ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫ 𝟙 _ : (closingCompTopMirror dS dP ⊗ₘ 𝟙 dR.dual) ≫ dR.ev ⟶ (openRebracketMirror R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual) ≫ shiftTailBotMirror R dR.dual P dP.dual S dS.dual ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (assocInv P dP.dual R ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ assoc (P ⊗ dP.dual) R dR.dual) ≫ assocInv (S ⊗ dS.dual) (P ⊗ dP.dual) (R ⊗ dR.dual) ≫ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)))))) ⊗≫
          ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R)) ◁ ((braidNat (𝟙 dR.dual) (openRebracketMirror R P dP.dual S dS.dual)).inv ▷ (shiftTailBotMirror R dR.dual P dP.dual S dS.dual ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (assocInv P dP.dual R ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ assoc (P ⊗ dP.dual) R dR.dual) ≫ assocInv (S ⊗ dS.dual) (P ⊗ dP.dual) (R ⊗ dR.dual) ≫ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)))) ⊗≫
          (rebracketPreMirror (dP.dual ⊗ R) P dS.dual S dR.dual).inv ▷ (braid dR.dual (S ⊗ (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R)))) ≫ shiftTailBotMirror R dR.dual P dP.dual S dS.dual ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (assocInv P dP.dual R ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ assoc (P ⊗ dP.dual) R dR.dual) ≫ assocInv (S ⊗ dS.dual) (P ⊗ dP.dual) (R ⊗ dR.dual) ≫ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫
          𝟙 _ := by
        rw [ex2]; bicategory
    _ = preTopMirror dR dS dP ⊗≫
          (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ ((braidNat (𝟙 dR.dual) (closingCompTopMirror dS dP)).hom ▷ dR.ev)) ⊗≫
          (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ (braid dR.dual ((S ⊗ (dS.dual ⊗ P)) ⊗ (dP.dual ⊗ R)) ◁ ((tensorFun B).map₂ ((closeInterchangeMirror dS dP).hom ×ₘ 𝟙 (𝟙 dR.dual)) ▷ dR.ev ⊗≫ (tensorRightComp (openRebracketMirror R P dP.dual S dS.dual) (closingCompBotMirror dS dP) dR.dual).inv ▷ dR.ev ⊗≫ (openRebracketMirror R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual) ◁ postBotMirror dR dS dP ⊗≫ 𝟙 _))) ⊗≫
          ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R)) ◁ ((braidNat (𝟙 dR.dual) (openRebracketMirror R P dP.dual S dS.dual)).inv ▷ (shiftTailBotMirror R dR.dual P dP.dual S dS.dual ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (assocInv P dP.dual R ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ assoc (P ⊗ dP.dual) R dR.dual) ≫ assocInv (S ⊗ dS.dual) (P ⊗ dP.dual) (R ⊗ dR.dual) ≫ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)))) ⊗≫
          (rebracketPreMirror (dP.dual ⊗ R) P dS.dual S dR.dual).inv ▷ (braid dR.dual (S ⊗ (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R)))) ≫ shiftTailBotMirror R dR.dual P dP.dual S dS.dual ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (assocInv P dP.dual R ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ assoc (P ⊗ dP.dual) R dR.dual) ≫ assocInv (S ⊗ dS.dual) (P ⊗ dP.dual) (R ⊗ dR.dual) ≫ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫
          𝟙 _ := by
        rw [post_link_mirror]
    _ = preTopMirror dR dS dP ⊗≫
          (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ ((braidNat (𝟙 dR.dual) (closingCompTopMirror dS dP)).hom ▷ dR.ev)) ⊗≫
          (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ (braid dR.dual ((S ⊗ (dS.dual ⊗ P)) ⊗ (dP.dual ⊗ R)) ◁ ((tensorFun B).map₂ ((closeInterchangeMirror dS dP).hom ×ₘ 𝟙 (𝟙 dR.dual)) ▷ dR.ev))) ⊗≫
          (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ (braid dR.dual ((S ⊗ (dS.dual ⊗ P)) ⊗ (dP.dual ⊗ R)) ◁ ((tensorRightComp (openRebracketMirror R P dP.dual S dS.dual) (closingCompBotMirror dS dP) dR.dual).inv ▷ dR.ev))) ⊗≫
          ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R)) ◁ ((braid dR.dual ((S ⊗ (dS.dual ⊗ P)) ⊗ (dP.dual ⊗ R)) ≫ (openRebracketMirror R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual)) ◁ postBotMirror dR dS dP ≫ (braidNat (𝟙 dR.dual) (openRebracketMirror R P dP.dual S dS.dual)).inv ▷ (shiftTailBotMirror R dR.dual P dP.dual S dS.dual ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (assocInv P dP.dual R ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ assoc (P ⊗ dP.dual) R dR.dual) ≫ assocInv (S ⊗ dS.dual) (P ⊗ dP.dual) (R ⊗ dR.dual) ≫ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)))) ⊗≫
          (rebracketPreMirror (dP.dual ⊗ R) P dS.dual S dR.dual).inv ▷ (braid dR.dual (S ⊗ (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R)))) ≫ shiftTailBotMirror R dR.dual P dP.dual S dS.dual ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (assocInv P dP.dual R ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ assoc (P ⊗ dP.dual) R dR.dual) ≫ assocInv (S ⊗ dS.dual) (P ⊗ dP.dual) (R ⊗ dR.dual) ≫ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫
          𝟙 _ := by
        bicategory
    _ = preTopMirror dR dS dP ⊗≫
          (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ ((braidNat (𝟙 dR.dual) (closingCompTopMirror dS dP)).hom ▷ dR.ev)) ⊗≫
          (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ (braid dR.dual ((S ⊗ (dS.dual ⊗ P)) ⊗ (dP.dual ⊗ R)) ◁ ((tensorFun B).map₂ ((closeInterchangeMirror dS dP).hom ×ₘ 𝟙 (𝟙 dR.dual)) ▷ dR.ev))) ⊗≫
          (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ (braid dR.dual ((S ⊗ (dS.dual ⊗ P)) ⊗ (dP.dual ⊗ R)) ◁ ((tensorRightComp (openRebracketMirror R P dP.dual S dS.dual) (closingCompBotMirror dS dP) dR.dual).inv ▷ dR.ev))) ⊗≫
          ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R)) ◁ ((braidNat (𝟙 dR.dual) (openRebracketMirror R P dP.dual S dS.dual)).inv ▷ ((closingCompBotMirror dS dP ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫
          (((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ openRebracketMirror R P dP.dual S dS.dual)) ◁ (braid dR.dual (S ⊗ (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R)))) ◁ postBotMirror dR dS dP) ≫ (rebracketPreMirror (dP.dual ⊗ R) P dS.dual S dR.dual).inv ▷ (braid dR.dual (S ⊗ (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R)))) ≫ shiftTailBotMirror R dR.dual P dP.dual S dS.dual ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (assocInv P dP.dual R ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ assoc (P ⊗ dP.dual) R dR.dual) ≫ assocInv (S ⊗ dS.dual) (P ⊗ dP.dual) (R ⊗ dR.dual) ≫ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)))) ⊗≫
          𝟙 _ := by
        rw [ex3]; bicategory
    _ = preTopMirror dR dS dP ⊗≫
          (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ (((braidNat (𝟙 dR.dual) (closingCompTopMirror dS dP)).hom ≫ braid dR.dual ((S ⊗ (dS.dual ⊗ P)) ⊗ (dP.dual ⊗ R)) ◁ (tensorFun B).map₂ ((closeInterchangeMirror dS dP).hom ×ₘ 𝟙 (𝟙 dR.dual)) ≫ braid dR.dual ((S ⊗ (dS.dual ⊗ P)) ⊗ (dP.dual ⊗ R)) ◁ (tensorRightComp (openRebracketMirror R P dP.dual S dS.dual) (closingCompBotMirror dS dP) dR.dual).inv ≫ (α_ _ _ _).inv ≫ (braidNat (𝟙 dR.dual) (openRebracketMirror R P dP.dual S dS.dual)).inv ▷ (closingCompBotMirror dS dP ⊗ₘ 𝟙 dR.dual) ≫ (α_ _ _ _).hom) ▷ dR.ev)) ⊗≫
          (rebracketPreMirror (dP.dual ⊗ R) P dS.dual S dR.dual).inv ▷ (braid dR.dual (S ⊗ (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R)))) ≫ (closingCompBotMirror dS dP ⊗ₘ 𝟙 dR.dual) ≫ dR.ev) ⊗≫
          (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ assoc dR.dual S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R)))) ◁ (braid dR.dual (S ⊗ (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R)))) ◁ postBotMirror dR dS dP) ⊗≫
          𝟙 _ := by
        rw [ex4]; bicategory
    _ = preTopMirror dR dS dP ⊗≫
          (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ (((tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (closeInterchangeMirror dS dP).hom) ▷ braid dR.dual R ≫ (tensorLeftComp dR.dual (openRebracketMirror R P dP.dual S dS.dual) (closingCompBotMirror dS dP)).inv ▷ braid dR.dual R ≫ (α_ _ _ _).hom ≫ (𝟙 dR.dual ⊗ₘ openRebracketMirror R P dP.dual S dS.dual) ◁ (braidNat (𝟙 dR.dual) (closingCompBotMirror dS dP)).hom) ▷ dR.ev)) ⊗≫
          (rebracketPreMirror (dP.dual ⊗ R) P dS.dual S dR.dual).inv ▷ (braid dR.dual (S ⊗ (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R)))) ≫ (closingCompBotMirror dS dP ⊗ₘ 𝟙 dR.dual) ≫ dR.ev) ⊗≫
          (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ assoc dR.dual S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R)))) ◁ (braid dR.dual (S ⊗ (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R)))) ◁ postBotMirror dR dS dP) ⊗≫
          𝟙 _ := by
        rw [cross_link_mirror]
    _ = preTopMirror dR dS dP ⊗≫
          (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (closeInterchangeMirror dS dP).hom) ▷ braid dR.dual R ▷ dR.ev)) ⊗≫
          (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ ((tensorLeftComp dR.dual (openRebracketMirror R P dP.dual S dS.dual) (closingCompBotMirror dS dP)).inv ▷ braid dR.dual R ▷ dR.ev)) ⊗≫
          (((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ openRebracketMirror R P dP.dual S dS.dual)) ◁ ((braidNat (𝟙 dR.dual) (closingCompBotMirror dS dP)).hom ▷ dR.ev) ≫ (rebracketPreMirror (dP.dual ⊗ R) P dS.dual S dR.dual).inv ▷ ((braid dR.dual (S ⊗ (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R)))) ≫ (closingCompBotMirror dS dP ⊗ₘ 𝟙 dR.dual)) ≫ dR.ev)) ⊗≫
          (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ assoc dR.dual S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R)))) ◁ (braid dR.dual (S ⊗ (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R)))) ◁ postBotMirror dR dS dP) ⊗≫
          𝟙 _ := by
        bicategory
    _ = _ := by
        rw [ex5]; bicategory

end Cattrace.ShadowDatum
