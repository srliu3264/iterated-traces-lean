import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkPre
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkPost

/-!
# The evaluation link, part L3: the glue (III) and the closing claim

For `lem_three_block_openings_eval_link` (EVAL_LINK_PLAN.md §5 (III)): from the two routes cut at their crossings (`EvalLinkCore`), (I) `pre_link`,
(II) `post_link` and `cross_link`, by five `whisker_exchange`s: `evalCloseTop.hom ≫ skeletonLink.hom ▷ tail = evalCloseBot.hom`, the `hom` form of the closing claim
`evalCloseTop = evalCloseBot ≪≫ whiskerRightIso skeletonLink⁻¹ tail`, which `ThreeBlockOpeningsEvalLink` proves from it by `Iso.ext` (the claim
itself is stated only there — rule 5). Over `[SymmetricMonoidalBicategoryWeak B]`; no cast.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)

set_option maxHeartbeats 1600000 in
/-- **(III) The glue: the closing claim in `hom` form.** From the two routes cut at their crossings, (I), (II) and `cross_link`, by `whisker_exchange`. -/
theorem evalCloseTop_hom_skeletonLink :
    (evalCloseTop dR dS dP).hom ≫ (skeletonLink R dR.dual P dP.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) = (evalCloseBot dR dS dP).hom := by
  have sk : (skeletonLink R dR.dual P dP.dual S dS.dual).hom =
      (topTailShift R dR.dual P dP.dual S dS.dual).inv ≫ (closingLink R dR.dual P dP.dual S dS.dual).hom ≫
        (botTailShift R dR.dual P dP.dual S dS.dual).hom := by
    simp only [skeletonLink, Iso.trans_hom, Iso.symm_hom]
  -- the five exchanges (`whisker_exchange`), each on cells acting on disjoint factors
  have ex1 := (whisker_exchange (rebracketPre (R ⊗ dP.dual) P dS.dual S dR.dual).inv
    (braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁ ((botTailShiftAfter R dR.dual P dP.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))))).symm
  have ex2 := (whisker_exchange (braidNat (openRebracket R P dP.dual S dS.dual) (𝟙 dR.dual)).inv
    ((botTailShiftAfter R dR.dual P dP.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)))).symm
  have ex3 := whisker_exchange (braidNat (openRebracket R P dP.dual S dS.dual) (𝟙 dR.dual)).inv (postBot dR dS dP)
  have ex4 := whisker_exchange (rebracketPre (R ⊗ dP.dual) P dS.dual S dR.dual).inv (braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁ postBot dR dS dP)
  have ex5 := whisker_exchange (rebracketPre (R ⊗ dP.dual) P dS.dual S dR.dual).inv
    ((braidNat (closingCompBot dS dP) (𝟙 dR.dual)).hom ▷ dR.ev)
  rw [evalCloseTop_hom_split, evalCloseBot_hom_split, pre_link, sk, topTailShift_inv_after, closingLink_hom_after,
    botTailShift_hom_after]
  calc _ = preTop dR dS dP ⊗≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ ((braidNat (closingCompTop dS dP) (𝟙 dR.dual)).hom ▷ dR.ev)) ⊗≫
          (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ (braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁ (postTop dR dS dP ⊗≫
            (topTailShiftAfter R dR.dual P dP.dual S dS.dual).inv ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) ⊗≫
            (closingLinkAfter R dR.dual P dP.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))))) ⊗≫
          ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((braidNat (openRebracket R P dP.dual S dS.dual) (𝟙 dR.dual)).inv ▷
            (closingTailBot R dR.dual P dP.dual S dS.dual ≫ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)))) ⊗≫
          ((rebracketPre (R ⊗ dP.dual) P dS.dual S dR.dual).inv ▷ (braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ≫ closingTailBot R dR.dual P dP.dual S dS.dual ≫ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ≫
            (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual) ◁
              (braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁ ((botTailShiftAfter R dR.dual P dP.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = preTop dR dS dP ⊗≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ ((braidNat (closingCompTop dS dP) (𝟙 dR.dual)).hom ▷ dR.ev)) ⊗≫
          (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ (braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁ (postTop dR dS dP ⊗≫
            (topTailShiftAfter R dR.dual P dP.dual S dS.dual).inv ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) ⊗≫
            (closingLinkAfter R dR.dual P dP.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))))) ⊗≫
          ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((braidNat (openRebracket R P dP.dual S dS.dual) (𝟙 dR.dual)).inv ▷
              (closingTailBot R dR.dual P dP.dual S dS.dual ≫ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ≫
            ((openRebracket R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual) ≫ braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual) ◁
              ((botTailShiftAfter R dR.dual P dP.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)))) ⊗≫
          (rebracketPre (R ⊗ dP.dual) P dS.dual S dR.dual).inv ▷ (braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫
            ((𝟙 dR.dual ⊗ₘ assoc R dP.dual P) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ (assocInv dR.dual R (dP.dual ⊗ P) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫
            assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫ 𝟙 _ := by
        rw [ex1]; bicategory
    _ = preTop dR dS dP ⊗≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ ((braidNat (closingCompTop dS dP) (𝟙 dR.dual)).hom ▷ dR.ev)) ⊗≫
          (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ (braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁ ((postTop dR dS dP ⊗≫
            (topTailShiftAfter R dR.dual P dP.dual S dS.dual).inv ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) ⊗≫
            (closingLinkAfter R dR.dual P dP.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) ⊗≫
            (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ◁ ((botTailShiftAfter R dR.dual P dP.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫ 𝟙 _ :
              (𝟙 dR.dual ⊗ₘ closingCompTop dS dP) ≫ dR.ev ⟶
                (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫
                  ((𝟙 dR.dual ⊗ₘ assoc R dP.dual P) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ (assocInv dR.dual R (dP.dual ⊗ P) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫
                  assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)))))) ⊗≫
          ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((braidNat (openRebracket R P dP.dual S dS.dual) (𝟙 dR.dual)).inv ▷
            (shiftTailBot R dR.dual P dP.dual S dS.dual ≫
            ((𝟙 dR.dual ⊗ₘ assoc R dP.dual P) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ (assocInv dR.dual R (dP.dual ⊗ P) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫
            assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)))) ⊗≫
          (rebracketPre (R ⊗ dP.dual) P dS.dual S dR.dual).inv ▷ (braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫
            ((𝟙 dR.dual ⊗ₘ assoc R dP.dual P) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ (assocInv dR.dual R (dP.dual ⊗ P) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫
            assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫ 𝟙 _ := by
        rw [ex2]; bicategory
    _ = preTop dR dS dP ⊗≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ ((braidNat (closingCompTop dS dP) (𝟙 dR.dual)).hom ▷ dR.ev)) ⊗≫
          (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ (braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁ ((tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (closeInterchange dS dP).hom) ▷ dR.ev ⊗≫
            (tensorLeftComp dR.dual (openRebracket R P dP.dual S dS.dual) (closingCompBot dS dP)).inv ▷ dR.ev ⊗≫
            (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ◁ postBot dR dS dP ⊗≫ 𝟙 _))) ⊗≫
          ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((braidNat (openRebracket R P dP.dual S dS.dual) (𝟙 dR.dual)).inv ▷
            (shiftTailBot R dR.dual P dP.dual S dS.dual ≫
            ((𝟙 dR.dual ⊗ₘ assoc R dP.dual P) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ (assocInv dR.dual R (dP.dual ⊗ P) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫
            assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)))) ⊗≫
          (rebracketPre (R ⊗ dP.dual) P dS.dual S dR.dual).inv ▷ (braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫
            ((𝟙 dR.dual ⊗ₘ assoc R dP.dual P) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ (assocInv dR.dual R (dP.dual ⊗ P) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫
            assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫ 𝟙 _ := by
        rw [post_link]
    _ = preTop dR dS dP ⊗≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ ((braidNat (closingCompTop dS dP) (𝟙 dR.dual)).hom ▷ dR.ev)) ⊗≫
          (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ (braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁ ((tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (closeInterchange dS dP).hom) ▷ dR.ev))) ⊗≫
          (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ (braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁ ((tensorLeftComp dR.dual (openRebracket R P dP.dual S dS.dual) (closingCompBot dS dP)).inv ▷ dR.ev))) ⊗≫
          ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ≫ (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual)) ◁ postBot dR dS dP ≫
            (braidNat (openRebracket R P dP.dual S dS.dual) (𝟙 dR.dual)).inv ▷
            (shiftTailBot R dR.dual P dP.dual S dS.dual ≫
            ((𝟙 dR.dual ⊗ₘ assoc R dP.dual P) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ (assocInv dR.dual R (dP.dual ⊗ P) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫
            assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)))) ⊗≫
          (rebracketPre (R ⊗ dP.dual) P dS.dual S dR.dual).inv ▷ (braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫
            ((𝟙 dR.dual ⊗ₘ assoc R dP.dual P) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ (assocInv dR.dual R (dP.dual ⊗ P) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫
            assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = preTop dR dS dP ⊗≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ ((braidNat (closingCompTop dS dP) (𝟙 dR.dual)).hom ▷ dR.ev)) ⊗≫
          (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ (braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁ ((tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (closeInterchange dS dP).hom) ▷ dR.ev))) ⊗≫
          (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ (braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁ ((tensorLeftComp dR.dual (openRebracket R P dP.dual S dS.dual) (closingCompBot dS dP)).inv ▷ dR.ev))) ⊗≫
          ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual) ◁ ((braidNat (openRebracket R P dP.dual S dS.dual) (𝟙 dR.dual)).inv ▷ ((𝟙 dR.dual ⊗ₘ closingCompBot dS dP) ≫ dR.ev)) ⊗≫
          (((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫ (openRebracket R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual)) ◁ (braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁ postBot dR dS dP) ≫
            (rebracketPre (R ⊗ dP.dual) P dS.dual S dR.dual).inv ▷ (braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫
            ((𝟙 dR.dual ⊗ₘ assoc R dP.dual P) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ (assocInv dR.dual R (dP.dual ⊗ P) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫
            assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)))) ⊗≫ 𝟙 _ := by
        rw [ex3]; bicategory
    _ = preTop dR dS dP ⊗≫
          (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ (((braidNat (closingCompTop dS dP) (𝟙 dR.dual)).hom ≫
            braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (closeInterchange dS dP).hom) ≫
            braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁ (tensorLeftComp dR.dual (openRebracket R P dP.dual S dS.dual) (closingCompBot dS dP)).inv ≫
            (α_ _ _ _).inv ≫ (braidNat (openRebracket R P dP.dual S dS.dual) (𝟙 dR.dual)).inv ▷ (𝟙 dR.dual ⊗ₘ closingCompBot dS dP) ≫ (α_ _ _ _).hom) ▷ dR.ev)) ⊗≫
          (rebracketPre (R ⊗ dP.dual) P dS.dual S dR.dual).inv ▷ (braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ≫ (𝟙 dR.dual ⊗ₘ closingCompBot dS dP) ≫ dR.ev) ⊗≫
          (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual) ◁
            (braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁ postBot dR dS dP) ⊗≫ 𝟙 _ := by
        rw [ex4]; bicategory
    _ = preTop dR dS dP ⊗≫
          (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ (((tensorFun B).map₂ ((closeInterchange dS dP).hom ×ₘ 𝟙 (𝟙 dR.dual)) ▷ braid R dR.dual ≫
            (tensorRightComp (openRebracket R P dP.dual S dS.dual) (closingCompBot dS dP) dR.dual).inv ▷ braid R dR.dual ≫
            (α_ _ _ _).hom ≫ (openRebracket R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual) ◁ (braidNat (closingCompBot dS dP) (𝟙 dR.dual)).hom) ▷ dR.ev)) ⊗≫
          (rebracketPre (R ⊗ dP.dual) P dS.dual S dR.dual).inv ▷ (braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ≫ (𝟙 dR.dual ⊗ₘ closingCompBot dS dP) ≫ dR.ev) ⊗≫
          (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual) ◁
            (braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁ postBot dR dS dP) ⊗≫ 𝟙 _ := by
        rw [cross_link]
    _ = preTop dR dS dP ⊗≫
          (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ ((tensorFun B).map₂ ((closeInterchange dS dP).hom ×ₘ 𝟙 (𝟙 dR.dual)) ▷ braid R dR.dual ▷ dR.ev)) ⊗≫
          (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ ((tensorRightComp (openRebracket R P dP.dual S dS.dual) (closingCompBot dS dP) dR.dual).inv ▷ braid R dR.dual ▷ dR.ev)) ⊗≫
          (((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫ (openRebracket R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual)) ◁ ((braidNat (closingCompBot dS dP) (𝟙 dR.dual)).hom ▷ dR.ev) ≫
            (rebracketPre (R ⊗ dP.dual) P dS.dual S dR.dual).inv ▷ ((braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ≫ (𝟙 dR.dual ⊗ₘ closingCompBot dS dP)) ≫ dR.ev)) ⊗≫
          (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual) ◁
            (braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁ postBot dR dS dP) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [ex5]; bicategory

end Cattrace.ShadowDatum
