import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkCore
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairNatural

/-!
# The evaluation link, part L2a: the top route's k15 transport ((II), rewrite (a))

For `lem_three_block_openings_eval_link_post` (EVAL_LINK_PLAN.md §5c (a)): in `postTop` the carried S-word `U_{R'} ⊗ (U_{R⊗P'} ⊗ bcS)`
stands before the pentagonator k15 at the generator P; by `pentagonInvPair_natural₄` (et's brick) it passes k15, which becomes the
pentagonator at the compound W = (P ⊗ S') ⊗ S — the cell `topTailShiftAfter` undoes — and the three associator moves of
`strandShiftSecond`'s rest are the first three letters of the brick's target square, so they disappear; what remains of the fourth
letter is `k16Gen R' R (U_{P'} ⊗ bcS)`, the S-word now sitting right before `U_{R'} ⊗ (U_R ⊗ E'_P)`. Over `[SymmetricMonoidalBicategoryWeak B]`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

section WeakGeneric

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `blockInterchange f g` is the inverse of Pstrągowski's `interchanger f g` (the same tensorators, the unitors of `B` the other way). -/
theorem blockInterchange_hom_eq_interchanger_inv {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (blockInterchange f g).hom = (interchanger f g).inv := by
  simp only [blockInterchange, interchanger, unitBlockMerge, blockUnitMerge, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc]
  rfl

end WeakGeneric

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)

set_option maxHeartbeats 1600000 in
/-- **(a) The top's k15 transport.** `postTop` with the S-word carried past k15: `pentSrc₄`, the pentagonator at the compound W, the fourth
letter `k16Gen R' R (U_{P'} ⊗ bcS)`, then k16–k20 at P under `shiftTailTop ⊙ (U_{R'⊗R} ⊗ (U_{P'} ⊗ bcS))`, then the rest of `postTop` unchanged. -/
theorem post_top_k15 :
    postTop dR dS dP =
      𝟙 _ ⊗≫
      (tensorFun B).map₂ ((λ_ (𝟙 dR.dual)).inv ×ₘ 𝟙 (closingCompTop dS dP)) ▷ dR.ev ⊗≫
      ((tensorFun B).mapComp (𝟙 dR.dual ×ₘ (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P)) (𝟙 dR.dual ×ₘ blockClose dP R)).hom ▷ dR.ev ⊗≫
      (𝟙 dR.dual ⊗ₘ (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P)) ◁ ((tensorLeftComp₃ dR.dual (assoc R dP.dual P) (𝟙 R ⊗ₘ dP.ev) (runit R)).inv ▷ dR.ev) ⊗≫
      pentSrc₄ dR.dual R dP.dual (blockClose dS P) ▷ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev) ⊗≫
      (pentagonInvPair dR.dual R dP.dual ((P ⊗ dS.dual) ⊗ S)).hom ▷ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ blockClose dS P))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev) ⊗≫
      shiftTailTop R dR.dual P dP.dual S dS.dual ◁ ((k16Gen dR.dual R (𝟙 dP.dual ⊗ₘ blockClose dS P)).hom ▷ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
      (shiftTailTop R dR.dual P dP.dual S dS.dual ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 dP.dual ⊗ₘ blockClose dS P))) ◁ (((k16 dR dP).hom ▷ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev))) ⊗≫
      (shiftTailTop R dR.dual P dP.dual S dS.dual ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 dP.dual ⊗ₘ blockClose dS P))) ◁ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ◁ ((rightTwoUnitor dR.dual R).inv ▷ dR.ev)) ⊗≫
      (shiftTailTop R dR.dual P dP.dual S dS.dual ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 dP.dual ⊗ₘ blockClose dS P))) ◁ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ◁ (k18 dR).hom) ⊗≫
      (shiftTailTop R dR.dual P dP.dual S dS.dual ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 dP.dual ⊗ₘ blockClose dS P))) ◁ (((unitBlockMerge dR.ev dP.ev).hom ▷ runit (unitObj B))) ⊗≫
      (shiftTailTop R dR.dual P dP.dual S dS.dual ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 dP.dual ⊗ₘ blockClose dS P))) ◁ ((dR.ev ⊗ₘ dP.ev) ◁ unitorsAgreeIso.inv) ⊗≫
      (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorIdCompLeft dR.ev (𝟙 dP.dual ⊗ₘ blockClose dS P) dP.ev).hom ▷ lunit (unitObj B)) ⊗≫
      (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorFun B).map₂ (𝟙 dR.ev ×ₘ (closeOpen dP dS).hom) ▷ lunit (unitObj B)) ⊗≫
      (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorIdCompLeft dR.ev (assocInv dP.dual (P ⊗ dS.dual) S) ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫ (dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B)) ⊗≫
      (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ ((tensorIdCompLeft dR.ev (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S ≫ (dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B)) ⊗≫
      (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ◁ ((tensorIdCompLeft dR.ev (assoc (dP.dual ⊗ P) dS.dual S) ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B)) ⊗≫
      (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S) ◁ ((compTensorLeftId dR.ev (dP.ev ⊗ₘ dS.ev) (lunit (unitObj B))).inv ▷ lunit (unitObj B)) ⊗≫
      (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorLeftComp₃ (dR.dual ⊗ R) (assocInv dP.dual (P ⊗ dS.dual) S) (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S)).hom ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫
      (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (dR.dual ⊗ R)) ×ₘ (closeRebracket P dP.dual S dS.dual).inv) ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫
      (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorLeftComp (dR.dual ⊗ R) (𝟙 dP.dual ⊗ₘ assoc P dS.dual S) (assocInv dP.dual P (dS.dual ⊗ S))).inv ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫
      𝟙 _ := by
  symm
  have brick := pentagonInvPair_natural₄ dR.dual R dP.dual (blockClose dS P)
  have bi := blockInterchange_hom_eq_interchanger_inv (assocInv dR.dual R dP.dual) (blockClose dS P)
  have k16c : (k16Gen (dR.dual ⊗ R) dP.dual (blockClose dS P)).inv =
      (tensorIdLeft (dR.dual ⊗ R) dP.dual (blockClose dS P)).inv ▷ assoc (dR.dual ⊗ R) dP.dual P ≫
        (assocNat (𝟙 (dR.dual ⊗ R)) (𝟙 dP.dual) (blockClose dS P)).hom := by
    simp [k16Gen]
  have ex := whisker_exchange ((𝟙 _ ⊗≫ (((assocInvNat (𝟙 dR.dual) (𝟙 (R ⊗ dP.dual)) (blockClose dS P)).hom ≫ assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ◁ (tensorIdLeft dR.dual (R ⊗ dP.dual) (blockClose dS P)).hom) ▷ ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P)) ⊗≫ assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ◁ ((blockInterchange (assocInv dR.dual R dP.dual) (blockClose dS P)).hom ▷ assoc (dR.dual ⊗ R) dP.dual P) ⊗≫ assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorIdLeft (dR.dual ⊗ R) dP.dual (blockClose dS P)).inv ▷ assoc (dR.dual ⊗ R) dP.dual P ≫ (assocNat (𝟙 (dR.dual ⊗ R)) (𝟙 dP.dual) (blockClose dS P)).hom) ⊗≫ 𝟙 _ : (𝟙 dR.dual ⊗ₘ (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P)) ≫ (assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P) ⟶ shiftTailTop R dR.dual P dP.dual S dS.dual ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 dP.dual ⊗ₘ blockClose dS P)))) ((𝟙 _ ⊗≫ ((k16 dR dP).hom ▷ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ◁ ((rightTwoUnitor dR.dual R).inv ▷ dR.ev) ⊗≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ◁ (k18 dR).hom ⊗≫ ((unitBlockMerge dR.ev dP.ev).hom ▷ runit (unitObj B)) ⊗≫ (dR.ev ⊗ₘ dP.ev) ◁ unitorsAgreeIso.inv ⊗≫ 𝟙 _ : assoc dR.dual R (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev ⟶ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)))
  rw [postTop]
  calc _ = 𝟙 _ ⊗≫
          (tensorFun B).map₂ ((λ_ (𝟙 dR.dual)).inv ×ₘ 𝟙 (closingCompTop dS dP)) ▷ dR.ev ⊗≫
          ((tensorFun B).mapComp (𝟙 dR.dual ×ₘ (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P)) (𝟙 dR.dual ×ₘ blockClose dP R)).hom ▷ dR.ev ⊗≫
          (𝟙 dR.dual ⊗ₘ (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P)) ◁ ((tensorLeftComp₃ dR.dual (assoc R dP.dual P) (𝟙 R ⊗ₘ dP.ev) (runit R)).inv ▷ dR.ev) ⊗≫
          (pentSrc₄ dR.dual R dP.dual (blockClose dS P) ≫
            (pentagonInvPair dR.dual R dP.dual ((P ⊗ dS.dual) ⊗ S)).hom ▷ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ blockClose dS P)))) ▷ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev) ⊗≫
          shiftTailTop R dR.dual P dP.dual S dS.dual ◁ ((k16Gen dR.dual R (𝟙 dP.dual ⊗ₘ blockClose dS P)).hom ▷ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
          (shiftTailTop R dR.dual P dP.dual S dS.dual ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 dP.dual ⊗ₘ blockClose dS P))) ◁ ((𝟙 _ ⊗≫ ((k16 dR dP).hom ▷ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ◁ ((rightTwoUnitor dR.dual R).inv ▷ dR.ev) ⊗≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ◁ (k18 dR).hom ⊗≫ ((unitBlockMerge dR.ev dP.ev).hom ▷ runit (unitObj B)) ⊗≫ (dR.ev ⊗ₘ dP.ev) ◁ unitorsAgreeIso.inv ⊗≫ 𝟙 _ : assoc dR.dual R (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev ⟶ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
          (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorIdCompLeft dR.ev (𝟙 dP.dual ⊗ₘ blockClose dS P) dP.ev).hom ▷ lunit (unitObj B)) ⊗≫
          (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorFun B).map₂ (𝟙 dR.ev ×ₘ (closeOpen dP dS).hom) ▷ lunit (unitObj B)) ⊗≫
          (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorIdCompLeft dR.ev (assocInv dP.dual (P ⊗ dS.dual) S) ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫ (dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B)) ⊗≫
          (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ ((tensorIdCompLeft dR.ev (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S ≫ (dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B)) ⊗≫
          (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ◁ ((tensorIdCompLeft dR.ev (assoc (dP.dual ⊗ P) dS.dual S) ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B)) ⊗≫
          (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S) ◁ ((compTensorLeftId dR.ev (dP.ev ⊗ₘ dS.ev) (lunit (unitObj B))).inv ▷ lunit (unitObj B)) ⊗≫
          (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorLeftComp₃ (dR.dual ⊗ R) (assocInv dP.dual (P ⊗ dS.dual) S) (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S)).hom ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫
          (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (dR.dual ⊗ R)) ×ₘ (closeRebracket P dP.dual S dS.dual).inv) ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫
          (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorLeftComp (dR.dual ⊗ R) (𝟙 dP.dual ⊗ₘ assoc P dS.dual S) (assocInv dP.dual P (dS.dual ⊗ S))).inv ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          (tensorFun B).map₂ ((λ_ (𝟙 dR.dual)).inv ×ₘ 𝟙 (closingCompTop dS dP)) ▷ dR.ev ⊗≫
          ((tensorFun B).mapComp (𝟙 dR.dual ×ₘ (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P)) (𝟙 dR.dual ×ₘ blockClose dP R)).hom ▷ dR.ev ⊗≫
          (𝟙 dR.dual ⊗ₘ (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P)) ◁ ((tensorLeftComp₃ dR.dual (assoc R dP.dual P) (𝟙 R ⊗ₘ dP.ev) (runit R)).inv ▷ dR.ev) ⊗≫
          ((𝟙 dR.dual ⊗ₘ (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P)) ◁ (pentagonInvPair dR.dual R dP.dual P).hom ≫ pentTgt₄ dR.dual R dP.dual (blockClose dS P)) ▷ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev) ⊗≫
          shiftTailTop R dR.dual P dP.dual S dS.dual ◁ ((k16Gen dR.dual R (𝟙 dP.dual ⊗ₘ blockClose dS P)).hom ▷ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
          (shiftTailTop R dR.dual P dP.dual S dS.dual ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 dP.dual ⊗ₘ blockClose dS P))) ◁ ((𝟙 _ ⊗≫ ((k16 dR dP).hom ▷ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ◁ ((rightTwoUnitor dR.dual R).inv ▷ dR.ev) ⊗≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ◁ (k18 dR).hom ⊗≫ ((unitBlockMerge dR.ev dP.ev).hom ▷ runit (unitObj B)) ⊗≫ (dR.ev ⊗ₘ dP.ev) ◁ unitorsAgreeIso.inv ⊗≫ 𝟙 _ : assoc dR.dual R (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev ⟶ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
          (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorIdCompLeft dR.ev (𝟙 dP.dual ⊗ₘ blockClose dS P) dP.ev).hom ▷ lunit (unitObj B)) ⊗≫
          (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorFun B).map₂ (𝟙 dR.ev ×ₘ (closeOpen dP dS).hom) ▷ lunit (unitObj B)) ⊗≫
          (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorIdCompLeft dR.ev (assocInv dP.dual (P ⊗ dS.dual) S) ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫ (dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B)) ⊗≫
          (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ ((tensorIdCompLeft dR.ev (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S ≫ (dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B)) ⊗≫
          (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ◁ ((tensorIdCompLeft dR.ev (assoc (dP.dual ⊗ P) dS.dual S) ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B)) ⊗≫
          (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S) ◁ ((compTensorLeftId dR.ev (dP.ev ⊗ₘ dS.ev) (lunit (unitObj B))).inv ▷ lunit (unitObj B)) ⊗≫
          (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorLeftComp₃ (dR.dual ⊗ R) (assocInv dP.dual (P ⊗ dS.dual) S) (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S)).hom ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫
          (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (dR.dual ⊗ R)) ×ₘ (closeRebracket P dP.dual S dS.dual).inv) ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫
          (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorLeftComp (dR.dual ⊗ R) (𝟙 dP.dual ⊗ₘ assoc P dS.dual S) (assocInv dP.dual P (dS.dual ⊗ S))).inv ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫ 𝟙 _ := by
        rw [brick]
    _ = 𝟙 _ ⊗≫
          (tensorFun B).map₂ ((λ_ (𝟙 dR.dual)).inv ×ₘ 𝟙 (closingCompTop dS dP)) ▷ dR.ev ⊗≫
          ((tensorFun B).mapComp (𝟙 dR.dual ×ₘ (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P)) (𝟙 dR.dual ×ₘ blockClose dP R)).hom ▷ dR.ev ⊗≫
          (𝟙 dR.dual ⊗ₘ (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P)) ◁ ((tensorLeftComp₃ dR.dual (assoc R dP.dual P) (𝟙 R ⊗ₘ dP.ev) (runit R)).inv ▷ dR.ev) ⊗≫ (𝟙 dR.dual ⊗ₘ (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P)) ◁ ((pentagonInvPair dR.dual R dP.dual P).hom ▷ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
          ((𝟙 _ ⊗≫ (((assocInvNat (𝟙 dR.dual) (𝟙 (R ⊗ dP.dual)) (blockClose dS P)).hom ≫ assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ◁ (tensorIdLeft dR.dual (R ⊗ dP.dual) (blockClose dS P)).hom) ▷ ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P)) ⊗≫ assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ◁ ((blockInterchange (assocInv dR.dual R dP.dual) (blockClose dS P)).hom ▷ assoc (dR.dual ⊗ R) dP.dual P) ⊗≫ assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorIdLeft (dR.dual ⊗ R) dP.dual (blockClose dS P)).inv ▷ assoc (dR.dual ⊗ R) dP.dual P ≫ (assocNat (𝟙 (dR.dual ⊗ R)) (𝟙 dP.dual) (blockClose dS P)).hom) ⊗≫ 𝟙 _ : (𝟙 dR.dual ⊗ₘ (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P)) ≫ (assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P) ⟶ shiftTailTop R dR.dual P dP.dual S dS.dual ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 dP.dual ⊗ₘ blockClose dS P)))) ▷ (assoc dR.dual R (dP.dual ⊗ P) ≫ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
          shiftTailTop R dR.dual P dP.dual S dS.dual ◁
            (((k16Gen dR.dual R (𝟙 dP.dual ⊗ₘ blockClose dS P)).inv ≫ (k16Gen dR.dual R (𝟙 dP.dual ⊗ₘ blockClose dS P)).hom) ▷ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
          (shiftTailTop R dR.dual P dP.dual S dS.dual ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 dP.dual ⊗ₘ blockClose dS P))) ◁ ((𝟙 _ ⊗≫ ((k16 dR dP).hom ▷ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ◁ ((rightTwoUnitor dR.dual R).inv ▷ dR.ev) ⊗≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ◁ (k18 dR).hom ⊗≫ ((unitBlockMerge dR.ev dP.ev).hom ▷ runit (unitObj B)) ⊗≫ (dR.ev ⊗ₘ dP.ev) ◁ unitorsAgreeIso.inv ⊗≫ 𝟙 _ : assoc dR.dual R (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev ⟶ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
          (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorIdCompLeft dR.ev (𝟙 dP.dual ⊗ₘ blockClose dS P) dP.ev).hom ▷ lunit (unitObj B)) ⊗≫
          (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorFun B).map₂ (𝟙 dR.ev ×ₘ (closeOpen dP dS).hom) ▷ lunit (unitObj B)) ⊗≫
          (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorIdCompLeft dR.ev (assocInv dP.dual (P ⊗ dS.dual) S) ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫ (dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B)) ⊗≫
          (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ ((tensorIdCompLeft dR.ev (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S ≫ (dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B)) ⊗≫
          (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ◁ ((tensorIdCompLeft dR.ev (assoc (dP.dual ⊗ P) dS.dual S) ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B)) ⊗≫
          (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S) ◁ ((compTensorLeftId dR.ev (dP.ev ⊗ₘ dS.ev) (lunit (unitObj B))).inv ▷ lunit (unitObj B)) ⊗≫
          (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorLeftComp₃ (dR.dual ⊗ R) (assocInv dP.dual (P ⊗ dS.dual) S) (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S)).hom ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫
          (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (dR.dual ⊗ R)) ×ₘ (closeRebracket P dP.dual S dS.dual).inv) ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫
          (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorLeftComp (dR.dual ⊗ R) (𝟙 dP.dual ⊗ₘ assoc P dS.dual S) (assocInv dP.dual P (dS.dual ⊗ S))).inv ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫ 𝟙 _ := by
        rw [pentTgt₄_eq]
        simp only [assocInvNatLast, Iso.trans_hom, whiskerLeftIso_hom, ← bi, k16c]
        bicategory
    _ = 𝟙 _ ⊗≫
          (tensorFun B).map₂ ((λ_ (𝟙 dR.dual)).inv ×ₘ 𝟙 (closingCompTop dS dP)) ▷ dR.ev ⊗≫
          ((tensorFun B).mapComp (𝟙 dR.dual ×ₘ (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P)) (𝟙 dR.dual ×ₘ blockClose dP R)).hom ▷ dR.ev ⊗≫
          (𝟙 dR.dual ⊗ₘ (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P)) ◁ ((tensorLeftComp₃ dR.dual (assoc R dP.dual P) (𝟙 R ⊗ₘ dP.ev) (runit R)).inv ▷ dR.ev) ⊗≫ (𝟙 dR.dual ⊗ₘ (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P)) ◁ ((pentagonInvPair dR.dual R dP.dual P).hom ▷ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
          (((𝟙 _ ⊗≫ (((assocInvNat (𝟙 dR.dual) (𝟙 (R ⊗ dP.dual)) (blockClose dS P)).hom ≫ assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ◁ (tensorIdLeft dR.dual (R ⊗ dP.dual) (blockClose dS P)).hom) ▷ ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P)) ⊗≫ assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ◁ ((blockInterchange (assocInv dR.dual R dP.dual) (blockClose dS P)).hom ▷ assoc (dR.dual ⊗ R) dP.dual P) ⊗≫ assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorIdLeft (dR.dual ⊗ R) dP.dual (blockClose dS P)).inv ▷ assoc (dR.dual ⊗ R) dP.dual P ≫ (assocNat (𝟙 (dR.dual ⊗ R)) (𝟙 dP.dual) (blockClose dS P)).hom) ⊗≫ 𝟙 _ : (𝟙 dR.dual ⊗ₘ (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P)) ≫ (assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P) ⟶ shiftTailTop R dR.dual P dP.dual S dS.dual ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 dP.dual ⊗ₘ blockClose dS P)))) ▷ (assoc dR.dual R (dP.dual ⊗ P) ≫ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ≫
            (shiftTailTop R dR.dual P dP.dual S dS.dual ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 dP.dual ⊗ₘ blockClose dS P))) ◁ ((𝟙 _ ⊗≫ ((k16 dR dP).hom ▷ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ◁ ((rightTwoUnitor dR.dual R).inv ▷ dR.ev) ⊗≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ◁ (k18 dR).hom ⊗≫ ((unitBlockMerge dR.ev dP.ev).hom ▷ runit (unitObj B)) ⊗≫ (dR.ev ⊗ₘ dP.ev) ◁ unitorsAgreeIso.inv ⊗≫ 𝟙 _ : assoc dR.dual R (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev ⟶ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)))) ⊗≫
          (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorIdCompLeft dR.ev (𝟙 dP.dual ⊗ₘ blockClose dS P) dP.ev).hom ▷ lunit (unitObj B)) ⊗≫
          (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorFun B).map₂ (𝟙 dR.ev ×ₘ (closeOpen dP dS).hom) ▷ lunit (unitObj B)) ⊗≫
          (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorIdCompLeft dR.ev (assocInv dP.dual (P ⊗ dS.dual) S) ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫ (dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B)) ⊗≫
          (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ ((tensorIdCompLeft dR.ev (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S ≫ (dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B)) ⊗≫
          (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ◁ ((tensorIdCompLeft dR.ev (assoc (dP.dual ⊗ P) dS.dual S) ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B)) ⊗≫
          (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S) ◁ ((compTensorLeftId dR.ev (dP.ev ⊗ₘ dS.ev) (lunit (unitObj B))).inv ▷ lunit (unitObj B)) ⊗≫
          (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorLeftComp₃ (dR.dual ⊗ R) (assocInv dP.dual (P ⊗ dS.dual) S) (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S)).hom ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫
          (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (dR.dual ⊗ R)) ×ₘ (closeRebracket P dP.dual S dS.dual).inv) ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫
          (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorLeftComp (dR.dual ⊗ R) (𝟙 dP.dual ⊗ₘ assoc P dS.dual S) (assocInv dP.dual P (dS.dual ⊗ S))).inv ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id]
        bicategory
    _ = _ := by
        rw [← ex]
        bicategory

end Cattrace.ShadowDatum
