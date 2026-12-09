import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkCloseTop

/-!
# The evaluation link, part 2b: the top route with its two crossings grouped (T3, step 3)

For `lem_three_block_openings_eval_link`: `evalCloseTop_hom_s2` (the landed `EvalLinkCloseTop`) has the two braiding cells of the top route,
`braidNat (U_{R⊗P'} ⊗ blockClose dS P) U_{R'}` (from `strandShiftSecond`) and `braidNat (blockClose dP R) U_{R'}` (k14), one after the other on the
strand `U_{R'}`; by `squarePaste_closingCompTop_hom` (`EvalLinkBraidGrouping`) their pasting is `braidNat (closingCompTop dS dP) U_{R'}`, the
braiding at the whole closing 1-cell of the P-grouping, conjugated by the `mapComp` cells of `tensorFun` and the unit cells `λ_{U_{R'}}`. This module
states that form of the top route, `evalCloseTop_hom_grouped`. Over `[SymmetricMonoidalBicategoryWeak B]`; no cast.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)

/-- **The top route with its two crossings grouped (T3, step 3).** `evalCloseTop_hom_s2` with the two braiding cells pasted into
`braidNat (closingCompTop dS dP) U_{R'}` (`squarePaste_closingCompTop_hom`): the comparison cells `mapComp` of `tensorFun` and the unit cells
`λ_{U_{R'}}` stand around it, the first and the fifth cell of the chain then being `tensorFun`'s comparison at the two factors of
`closingCompTop dS dP = (U_{R⊗P'} ⊗ blockClose dS P) ⊙ blockClose dP R` and of its mirror image on the other side of the strand. -/
theorem evalCloseTop_hom_grouped :
    (evalCloseTop dR dS dP).hom =
      𝟙 _ ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ◁ assocInv (R ⊗ dP.dual) P dR.dual ◁ ((tensorRightComp (assoc R dP.dual P) ((𝟙 R ⊗ₘ dP.ev) ≫ runit R) dR.dual).inv ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ◁ assocInv (R ⊗ dP.dual) P dR.dual ◁ (assoc R dP.dual P ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp (𝟙 R ⊗ₘ dP.ev) (runit R) dR.dual).inv ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
          ((assocInvNat (𝟙 (R ⊗ dP.dual)) (blockClose dS P) (𝟙 dR.dual)).hom ▷ ((((assoc R dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual)) ≫ braid R dR.dual) ≫ dR.ev) ≫
            (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P) ⊗ₘ 𝟙 dR.dual)) ◁ (((tensorRightComp₃ (assoc R dP.dual P) (𝟙 R ⊗ₘ dP.ev) (runit R) dR.dual).hom ▷ braid R dR.dual) ▷ dR.ev) ⊗≫
            assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁
              ((((tensorFun B).mapComp ((𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P) ×ₘ 𝟙 dR.dual) (blockClose dP R ×ₘ 𝟙 dR.dual)).inv ▷ braid R dR.dual ≫
                (tensorFun B).map₂ (𝟙 (closingCompTop dS dP) ×ₘ (λ_ (𝟙 dR.dual)).hom) ▷ braid R dR.dual ≫
                (braidNat (closingCompTop dS dP) (𝟙 dR.dual)).hom ≫
                braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁
                  (tensorFun B).map₂ ((λ_ (𝟙 dR.dual)).inv ×ₘ 𝟙 (closingCompTop dS dP)) ≫
                braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁
                  ((tensorFun B).mapComp (𝟙 dR.dual ×ₘ (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P)) (𝟙 dR.dual ×ₘ blockClose dP R)).hom) ▷ dR.ev) ⊗≫
            assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁
              ((braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ≫ (𝟙 dR.dual ⊗ₘ (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P))) ◁
                (((tensorLeftComp₃ dR.dual (assoc R dP.dual P) (𝟙 R ⊗ₘ dP.ev) (runit R)).inv ▷ dR.ev) ⊗≫
                ((pentagonInvPair dR.dual R dP.dual P).hom ▷ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
                assocInv dR.dual (R ⊗ dP.dual) P ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ assoc (dR.dual ⊗ R) dP.dual P ◁ ((k16 dR dP).hom ▷ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
                assocInv dR.dual (R ⊗ dP.dual) P ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ assoc (dR.dual ⊗ R) dP.dual P ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ◁ ((rightTwoUnitor dR.dual R).inv ▷ dR.ev) ⊗≫
                assocInv dR.dual (R ⊗ dP.dual) P ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ assoc (dR.dual ⊗ R) dP.dual P ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ◁ (k18 dR).hom ⊗≫
                assocInv dR.dual (R ⊗ dP.dual) P ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ assoc (dR.dual ⊗ R) dP.dual P ◁ ((unitBlockMerge dR.ev dP.ev).hom ▷ runit (unitObj B)) ⊗≫
                assocInv dR.dual (R ⊗ dP.dual) P ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ assoc (dR.dual ⊗ R) dP.dual P ◁ (dR.ev ⊗ₘ dP.ev) ◁ unitorsAgreeIso.inv))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ ((assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁ (((assocInvNat (𝟙 dR.dual) (𝟙 (R ⊗ dP.dual)) (blockClose dS P)).hom ≫ assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ◁ (tensorIdLeft dR.dual (R ⊗ dP.dual) (blockClose dS P)).hom) ▷ ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P))) ▷ ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ ((assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁ assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ◁ ((blockInterchange (assocInv dR.dual R dP.dual) (blockClose dS P)).hom ▷ assoc (dR.dual ⊗ R) dP.dual P)) ▷ ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ ((assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁ assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorIdLeft (dR.dual ⊗ R) dP.dual (blockClose dS P)).inv ▷ assoc (dR.dual ⊗ R) dP.dual P ≫ (assocNat (𝟙 (dR.dual ⊗ R)) (𝟙 dP.dual) (blockClose dS P)).hom)) ▷ ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ ((tensorIdCompLeft dR.ev (𝟙 dP.dual ⊗ₘ blockClose dS P) dP.ev).hom ▷ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ ((tensorFun B).map₂ (𝟙 dR.ev ×ₘ (closeOpen dP dS).hom) ▷ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ ((tensorIdCompLeft dR.ev (assocInv dP.dual (P ⊗ dS.dual) S) ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫ (dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ ((tensorIdCompLeft dR.ev (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S ≫ (dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ◁ ((tensorIdCompLeft dR.ev (assoc (dP.dual ⊗ P) dS.dual S) ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S) ◁ ((compTensorLeftId dR.ev (dP.ev ⊗ₘ dS.ev) (lunit (unitObj B))).inv ▷ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ ((tensorLeftComp₃ (dR.dual ⊗ R) (assocInv dP.dual (P ⊗ dS.dual) S) (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S)).hom ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (dR.dual ⊗ R)) ×ₘ (closeRebracket P dP.dual S dS.dual).inv) ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ ((tensorLeftComp (dR.dual ⊗ R) (𝟙 dP.dual ⊗ₘ assoc P dS.dual S) (assocInv dP.dual P (dS.dual ⊗ S))).inv ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫ 𝟙 _ := by
  rw [evalCloseTop_hom_s2, ← squarePaste_closingCompTop_hom, squarePaste_hom]
  bicategory

end Cattrace.ShadowDatum
