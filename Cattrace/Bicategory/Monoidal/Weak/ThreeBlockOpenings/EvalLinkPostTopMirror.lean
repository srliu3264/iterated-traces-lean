import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkCoreMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairMirrorNatural

/-!
# MIRROR — The evaluation link, part L2a°: the top route's k15° transport ((II°), rewrite (a))

For `lem_three_block_openings_eval_link_upper_post` (the upper twin of EVAL_LINK_PLAN.md §5c (a)): in `postTopMirror` the carried S-word
`(bcS° ⊗ U_{P'⊗R}) ⊗ U_{R'}` stands before the pentagonator k15° at the generator P; by `pentagonInvPairMirror_natural₄` (su's mirror of
et's brick) it passes k15°, which becomes the pentagonator at the compound W° = S ⊗ (S' ⊗ P) — the cell `topTailShiftAfterMirror` undoes — and
the three associator moves of `strandShiftFirstMirror`'s rest are the first three letters of the brick's target square, so they disappear;
what remains of the fourth letter is `k6Gen (bcS° ⊗ U_{P'}) R R'`, the S-word now sitting right before `(E'_P ⊗ U_R) ⊗ U_{R'}`.
Over `[SymmetricMonoidalBicategoryWeak B]`.

Mirror, under the design's dictionary (CANONICAL_FORMS.md §5 v3.4, UPPER_NOTES.md §1), of the landed `EvalLinkPostTop.lean` (md5 1c7c3266), generated from its text by G4 hand U1's `tools/gen_u1.py` (su's token mirror + gen_lv's tactic mirror; lean/.sandbox/G4/g2_upper_post/U1/) at 2026-11-15T01:45Z: statements, bodies and proofs are the token-level mirror and are authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

section WeakGeneric

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- Mirror of `blockInterchange_hom_eq_interchanger_inv` (`EvalLinkPostTop.lean` l. 28): `blockInterchange f g` is the inverse of Pstrągowski's `interchanger f g` (the same tensorators, the unitors of `B` the other way). -/
theorem blockInterchange_hom_eq_interchanger_inv_mirror {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (blockInterchange g f).inv =
      (interchanger g f).hom := by
  simp only [blockInterchange, interchanger, blockUnitMerge, unitBlockMerge, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc]
  rfl

end WeakGeneric

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)

set_option maxHeartbeats 1600000 in
/-- Mirror of `post_top_k15` (`EvalLinkPostTop.lean` l. 43): **(a) The top's k15 transport.** `postTopMirror` with the S-word carried past k15: `pentSrc₄Mirror`, the pentRev at the compound W, the fourth
letter `k16Gen R' R (U_{P'} ⊗ bcS)`, then k16Mirror–k20 at P under `shiftTailTopMirror ⊙ (U_{R'⊗R} ⊗ (U_{P'} ⊗ bcS))`, then the rest of `postTopMirror` unchanged. -/
theorem post_top_k15_mirror :
    postTopMirror dR dS dP =
      𝟙 _ ⊗≫
      (tensorFun B).map₂ (𝟙 (closingCompTopMirror dS dP) ×ₘ (λ_ (𝟙 dR.dual)).inv) ▷ dR.ev ⊗≫
      ((tensorFun B).mapComp ((blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ×ₘ 𝟙 dR.dual) (blockCloseMirror dP R ×ₘ 𝟙 dR.dual)).hom ▷ dR.ev ⊗≫
      ((blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp₃ (assocInv P dP.dual R) (dP.ev ⊗ₘ 𝟙 R) (lunit R) dR.dual).inv ▷ dR.ev) ⊗≫
      pentSrc₄Mirror dR.dual R dP.dual (blockCloseMirror dS P) ▷ (((dP.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev) ⊗≫
      (pentagonInvPairMirror (S ⊗ (dS.dual ⊗ P)) dP.dual R dR.dual).hom ▷ ((((blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((dP.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev) ⊗≫
      shiftTailTopMirror R dR.dual P dP.dual S dS.dual ◁ ((k6Gen (blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) R dR.dual).hom ▷ (((dP.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫
      (shiftTailTopMirror R dR.dual P dP.dual S dS.dual ≫ ((blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual))) ◁ ((k16Mirror dR dP).hom ▷ ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫
      (shiftTailTopMirror R dR.dual P dP.dual S dS.dual ≫ ((blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual))) ◁ ((dP.ev ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((leftTwoUnitorAssocInv R dR.dual).hom ▷ dR.ev)) ⊗≫
      (shiftTailTopMirror R dR.dual P dP.dual S dS.dual ≫ ((blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual))) ◁ ((dP.ev ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ (k18Mirror dR).hom) ⊗≫
      (shiftTailTopMirror R dR.dual P dP.dual S dS.dual ≫ ((blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual))) ◁ ((blockUnitMerge dP.ev dR.ev).hom ▷ lunit (unitObj B)) ⊗≫
      (shiftTailTopMirror R dR.dual P dP.dual S dS.dual ≫ ((blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual))) ◁ ((dP.ev ⊗ₘ dR.ev) ◁ unitorsAgreeIso.hom) ⊗≫
      (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ ((tensorIdCompRight dR.ev (blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) dP.ev).hom ▷ runit (unitObj B)) ⊗≫
      (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ ((tensorFun B).map₂ ((closeOpenMirror dP dS).hom ×ₘ 𝟙 dR.ev) ▷ runit (unitObj B)) ⊗≫
      (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ ((tensorIdCompRight dR.ev (assoc S (dS.dual ⊗ P) dP.dual) ((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ≫ assocInv S dS.dual (P ⊗ dP.dual) ≫ (dS.ev ⊗ₘ dP.ev) ≫ runit (unitObj B))).inv ▷ runit (unitObj B)) ⊗≫
      (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ (assoc S (dS.dual ⊗ P) dP.dual ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((tensorIdCompRight dR.ev (𝟙 S ⊗ₘ assoc dS.dual P dP.dual) (assocInv S dS.dual (P ⊗ dP.dual) ≫ (dS.ev ⊗ₘ dP.ev) ≫ runit (unitObj B))).inv ▷ runit (unitObj B)) ⊗≫
      (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ (assoc S (dS.dual ⊗ P) dP.dual ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((tensorIdCompRight dR.ev (assocInv S dS.dual (P ⊗ dP.dual)) ((dS.ev ⊗ₘ dP.ev) ≫ runit (unitObj B))).inv ▷ runit (unitObj B)) ⊗≫
      (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ (assoc S (dS.dual ⊗ P) dP.dual ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ (assocInv S dS.dual (P ⊗ dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((compTensorRightId dR.ev (dS.ev ⊗ₘ dP.ev) (runit (unitObj B))).inv ▷ runit (unitObj B)) ⊗≫
      (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ ((tensorRightComp₃ (assoc S (dS.dual ⊗ P) dP.dual) (𝟙 S ⊗ₘ assoc dS.dual P dP.dual) (assocInv S dS.dual (P ⊗ dP.dual)) (R ⊗ dR.dual)).hom ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫
      (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ ((tensorFun B).map₂ ((closeRebracketMirror P dP.dual S dS.dual).inv ×ₘ 𝟙 (𝟙 (R ⊗ dR.dual))) ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫
      (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ ((tensorRightComp (assocInv S dS.dual P ⊗ₘ 𝟙 dP.dual) (assoc (S ⊗ dS.dual) P dP.dual) (R ⊗ dR.dual)).inv ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫
      𝟙 _ := by
  symm
  have brick := pentagonInvPairMirror_natural₄ dR.dual R dP.dual (blockCloseMirror dS P)
  have bi := blockInterchange_hom_eq_interchanger_inv_mirror (assoc dP.dual R dR.dual) (blockCloseMirror dS P)
  have k16c : (k6Gen (blockCloseMirror dS P) dP.dual (R ⊗ dR.dual)).inv = (tensorIdRight (blockCloseMirror dS P) dP.dual (R ⊗ dR.dual)).inv ▷ assocInv P dP.dual (R ⊗ dR.dual) ≫ (assocInvNat (blockCloseMirror dS P) (𝟙 dP.dual) (𝟙 (R ⊗ dR.dual))).hom := by
    simp [k6Gen]
  have ex := whisker_exchange ((𝟙 _ ⊗≫ (((assocNat (blockCloseMirror dS P) (𝟙 (dP.dual ⊗ R)) (𝟙 dR.dual)).hom ≫ assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ◁ (tensorIdRight (blockCloseMirror dS P) (dP.dual ⊗ R) dR.dual).hom) ▷ ((𝟙 P ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv P dP.dual (R ⊗ dR.dual))) ⊗≫ assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ◁ ((blockInterchange (blockCloseMirror dS P) (assoc dP.dual R dR.dual)).inv ▷ assocInv P dP.dual (R ⊗ dR.dual)) ⊗≫ assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ◁ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ◁ ((tensorIdRight (blockCloseMirror dS P) dP.dual (R ⊗ dR.dual)).inv ▷ assocInv P dP.dual (R ⊗ dR.dual) ≫ (assocInvNat (blockCloseMirror dS P) (𝟙 dP.dual) (𝟙 (R ⊗ dR.dual))).hom) ⊗≫ 𝟙 _ : ((blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P (dP.dual ⊗ R) dR.dual ≫ (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv P dP.dual (R ⊗ dR.dual)) ⟶ shiftTailTopMirror R dR.dual P dP.dual S dS.dual ≫ ((blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)))) ((𝟙 _ ⊗≫ ((k16Mirror dR dP).hom ▷ ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫ (dP.ev ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((leftTwoUnitorAssocInv R dR.dual).hom ▷ dR.ev) ⊗≫ (dP.ev ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ (k18Mirror dR).hom ⊗≫ ((blockUnitMerge dP.ev dR.ev).hom ▷ lunit (unitObj B)) ⊗≫ (dP.ev ⊗ₘ dR.ev) ◁ unitorsAgreeIso.hom ⊗≫ 𝟙 _ : assocInv (P ⊗ dP.dual) R dR.dual ≫ ((dP.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev ⟶ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)))
  rw [postTopMirror]
  calc _ = 𝟙 _ ⊗≫
        (tensorFun B).map₂ (𝟙 (closingCompTopMirror dS dP) ×ₘ (λ_ (𝟙 dR.dual)).inv) ▷ dR.ev ⊗≫
        ((tensorFun B).mapComp ((blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ×ₘ 𝟙 dR.dual) (blockCloseMirror dP R ×ₘ 𝟙 dR.dual)).hom ▷ dR.ev ⊗≫
        ((blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp₃ (assocInv P dP.dual R) (dP.ev ⊗ₘ 𝟙 R) (lunit R) dR.dual).inv ▷ dR.ev) ⊗≫
        (pentSrc₄Mirror dR.dual R dP.dual (blockCloseMirror dS P) ≫ (pentagonInvPairMirror (S ⊗ (dS.dual ⊗ P)) dP.dual R dR.dual).hom ▷ (((blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ▷ (((dP.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev) ⊗≫
        shiftTailTopMirror R dR.dual P dP.dual S dS.dual ◁ ((k6Gen (blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) R dR.dual).hom ▷ (((dP.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫
        (shiftTailTopMirror R dR.dual P dP.dual S dS.dual ≫ ((blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual))) ◁ ((𝟙 _ ⊗≫ ((k16Mirror dR dP).hom ▷ ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫ (dP.ev ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((leftTwoUnitorAssocInv R dR.dual).hom ▷ dR.ev) ⊗≫ (dP.ev ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ (k18Mirror dR).hom ⊗≫ ((blockUnitMerge dP.ev dR.ev).hom ▷ lunit (unitObj B)) ⊗≫ (dP.ev ⊗ₘ dR.ev) ◁ unitorsAgreeIso.hom ⊗≫ 𝟙 _ : assocInv (P ⊗ dP.dual) R dR.dual ≫ ((dP.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev ⟶ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ⊗≫
        (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ ((tensorIdCompRight dR.ev (blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) dP.ev).hom ▷ runit (unitObj B)) ⊗≫
        (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ ((tensorFun B).map₂ ((closeOpenMirror dP dS).hom ×ₘ 𝟙 dR.ev) ▷ runit (unitObj B)) ⊗≫
        (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ ((tensorIdCompRight dR.ev (assoc S (dS.dual ⊗ P) dP.dual) ((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ≫ assocInv S dS.dual (P ⊗ dP.dual) ≫ (dS.ev ⊗ₘ dP.ev) ≫ runit (unitObj B))).inv ▷ runit (unitObj B)) ⊗≫
        (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ (assoc S (dS.dual ⊗ P) dP.dual ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((tensorIdCompRight dR.ev (𝟙 S ⊗ₘ assoc dS.dual P dP.dual) (assocInv S dS.dual (P ⊗ dP.dual) ≫ (dS.ev ⊗ₘ dP.ev) ≫ runit (unitObj B))).inv ▷ runit (unitObj B)) ⊗≫
        (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ (assoc S (dS.dual ⊗ P) dP.dual ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((tensorIdCompRight dR.ev (assocInv S dS.dual (P ⊗ dP.dual)) ((dS.ev ⊗ₘ dP.ev) ≫ runit (unitObj B))).inv ▷ runit (unitObj B)) ⊗≫
        (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ (assoc S (dS.dual ⊗ P) dP.dual ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ (assocInv S dS.dual (P ⊗ dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((compTensorRightId dR.ev (dS.ev ⊗ₘ dP.ev) (runit (unitObj B))).inv ▷ runit (unitObj B)) ⊗≫
        (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ ((tensorRightComp₃ (assoc S (dS.dual ⊗ P) dP.dual) (𝟙 S ⊗ₘ assoc dS.dual P dP.dual) (assocInv S dS.dual (P ⊗ dP.dual)) (R ⊗ dR.dual)).hom ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫
        (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ ((tensorFun B).map₂ ((closeRebracketMirror P dP.dual S dS.dual).inv ×ₘ 𝟙 (𝟙 (R ⊗ dR.dual))) ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫
        (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ ((tensorRightComp (assocInv S dS.dual P ⊗ₘ 𝟙 dP.dual) (assoc (S ⊗ dS.dual) P dP.dual) (R ⊗ dR.dual)).inv ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫
        𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          (tensorFun B).map₂ (𝟙 (closingCompTopMirror dS dP) ×ₘ (λ_ (𝟙 dR.dual)).inv) ▷ dR.ev ⊗≫
          ((tensorFun B).mapComp ((blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ×ₘ 𝟙 dR.dual) (blockCloseMirror dP R ×ₘ 𝟙 dR.dual)).hom ▷ dR.ev ⊗≫
          ((blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp₃ (assocInv P dP.dual R) (dP.ev ⊗ₘ 𝟙 R) (lunit R) dR.dual).inv ▷ dR.ev) ⊗≫
          (((blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ⊗ₘ 𝟙 dR.dual) ◁ (pentagonInvPairMirror P dP.dual R dR.dual).hom ≫ pentTgt₄Mirror dR.dual R dP.dual (blockCloseMirror dS P)) ▷ (((dP.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev) ⊗≫
          shiftTailTopMirror R dR.dual P dP.dual S dS.dual ◁ ((k6Gen (blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) R dR.dual).hom ▷ (((dP.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫
          (shiftTailTopMirror R dR.dual P dP.dual S dS.dual ≫ ((blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual))) ◁ ((𝟙 _ ⊗≫ ((k16Mirror dR dP).hom ▷ ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫ (dP.ev ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((leftTwoUnitorAssocInv R dR.dual).hom ▷ dR.ev) ⊗≫ (dP.ev ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ (k18Mirror dR).hom ⊗≫ ((blockUnitMerge dP.ev dR.ev).hom ▷ lunit (unitObj B)) ⊗≫ (dP.ev ⊗ₘ dR.ev) ◁ unitorsAgreeIso.hom ⊗≫ 𝟙 _ : assocInv (P ⊗ dP.dual) R dR.dual ≫ ((dP.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev ⟶ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ⊗≫
          (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ ((tensorIdCompRight dR.ev (blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) dP.ev).hom ▷ runit (unitObj B)) ⊗≫
          (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ ((tensorFun B).map₂ ((closeOpenMirror dP dS).hom ×ₘ 𝟙 dR.ev) ▷ runit (unitObj B)) ⊗≫
          (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ ((tensorIdCompRight dR.ev (assoc S (dS.dual ⊗ P) dP.dual) ((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ≫ assocInv S dS.dual (P ⊗ dP.dual) ≫ (dS.ev ⊗ₘ dP.ev) ≫ runit (unitObj B))).inv ▷ runit (unitObj B)) ⊗≫
          (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ (assoc S (dS.dual ⊗ P) dP.dual ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((tensorIdCompRight dR.ev (𝟙 S ⊗ₘ assoc dS.dual P dP.dual) (assocInv S dS.dual (P ⊗ dP.dual) ≫ (dS.ev ⊗ₘ dP.ev) ≫ runit (unitObj B))).inv ▷ runit (unitObj B)) ⊗≫
          (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ (assoc S (dS.dual ⊗ P) dP.dual ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((tensorIdCompRight dR.ev (assocInv S dS.dual (P ⊗ dP.dual)) ((dS.ev ⊗ₘ dP.ev) ≫ runit (unitObj B))).inv ▷ runit (unitObj B)) ⊗≫
          (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ (assoc S (dS.dual ⊗ P) dP.dual ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ (assocInv S dS.dual (P ⊗ dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((compTensorRightId dR.ev (dS.ev ⊗ₘ dP.ev) (runit (unitObj B))).inv ▷ runit (unitObj B)) ⊗≫
          (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ ((tensorRightComp₃ (assoc S (dS.dual ⊗ P) dP.dual) (𝟙 S ⊗ₘ assoc dS.dual P dP.dual) (assocInv S dS.dual (P ⊗ dP.dual)) (R ⊗ dR.dual)).hom ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫
          (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ ((tensorFun B).map₂ ((closeRebracketMirror P dP.dual S dS.dual).inv ×ₘ 𝟙 (𝟙 (R ⊗ dR.dual))) ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫
          (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ ((tensorRightComp (assocInv S dS.dual P ⊗ₘ 𝟙 dP.dual) (assoc (S ⊗ dS.dual) P dP.dual) (R ⊗ dR.dual)).inv ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫
          𝟙 _ := by
        rw [brick]
    _ = 𝟙 _ ⊗≫
          (tensorFun B).map₂ (𝟙 (closingCompTopMirror dS dP) ×ₘ (λ_ (𝟙 dR.dual)).inv) ▷ dR.ev ⊗≫
          ((tensorFun B).mapComp ((blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ×ₘ 𝟙 dR.dual) (blockCloseMirror dP R ×ₘ 𝟙 dR.dual)).hom ▷ dR.ev ⊗≫
          ((blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp₃ (assocInv P dP.dual R) (dP.ev ⊗ₘ 𝟙 R) (lunit R) dR.dual).inv ▷ dR.ev) ⊗≫
          ((blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ⊗ₘ 𝟙 dR.dual) ◁ ((pentagonInvPairMirror P dP.dual R dR.dual).hom ▷ (((dP.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫
          ((𝟙 _ ⊗≫ (((assocNat (blockCloseMirror dS P) (𝟙 (dP.dual ⊗ R)) (𝟙 dR.dual)).hom ≫ assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ◁ (tensorIdRight (blockCloseMirror dS P) (dP.dual ⊗ R) dR.dual).hom) ▷ ((𝟙 P ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv P dP.dual (R ⊗ dR.dual))) ⊗≫ assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ◁ ((blockInterchange (blockCloseMirror dS P) (assoc dP.dual R dR.dual)).inv ▷ assocInv P dP.dual (R ⊗ dR.dual)) ⊗≫ assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ◁ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ◁ ((tensorIdRight (blockCloseMirror dS P) dP.dual (R ⊗ dR.dual)).inv ▷ assocInv P dP.dual (R ⊗ dR.dual) ≫ (assocInvNat (blockCloseMirror dS P) (𝟙 dP.dual) (𝟙 (R ⊗ dR.dual))).hom) ⊗≫ 𝟙 _ : ((blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P (dP.dual ⊗ R) dR.dual ≫ (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv P dP.dual (R ⊗ dR.dual)) ⟶ shiftTailTopMirror R dR.dual P dP.dual S dS.dual ≫ ((blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)))) ▷ (assocInv (P ⊗ dP.dual) R dR.dual ≫ (((dP.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫
          shiftTailTopMirror R dR.dual P dP.dual S dS.dual ◁ (((k6Gen (blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) R dR.dual).inv ≫ (k6Gen (blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) R dR.dual).hom) ▷ (((dP.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫
          (shiftTailTopMirror R dR.dual P dP.dual S dS.dual ≫ ((blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual))) ◁ ((𝟙 _ ⊗≫ ((k16Mirror dR dP).hom ▷ ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫ (dP.ev ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((leftTwoUnitorAssocInv R dR.dual).hom ▷ dR.ev) ⊗≫ (dP.ev ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ (k18Mirror dR).hom ⊗≫ ((blockUnitMerge dP.ev dR.ev).hom ▷ lunit (unitObj B)) ⊗≫ (dP.ev ⊗ₘ dR.ev) ◁ unitorsAgreeIso.hom ⊗≫ 𝟙 _ : assocInv (P ⊗ dP.dual) R dR.dual ≫ ((dP.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev ⟶ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ⊗≫
          (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ ((tensorIdCompRight dR.ev (blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) dP.ev).hom ▷ runit (unitObj B)) ⊗≫
          (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ ((tensorFun B).map₂ ((closeOpenMirror dP dS).hom ×ₘ 𝟙 dR.ev) ▷ runit (unitObj B)) ⊗≫
          (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ ((tensorIdCompRight dR.ev (assoc S (dS.dual ⊗ P) dP.dual) ((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ≫ assocInv S dS.dual (P ⊗ dP.dual) ≫ (dS.ev ⊗ₘ dP.ev) ≫ runit (unitObj B))).inv ▷ runit (unitObj B)) ⊗≫
          (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ (assoc S (dS.dual ⊗ P) dP.dual ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((tensorIdCompRight dR.ev (𝟙 S ⊗ₘ assoc dS.dual P dP.dual) (assocInv S dS.dual (P ⊗ dP.dual) ≫ (dS.ev ⊗ₘ dP.ev) ≫ runit (unitObj B))).inv ▷ runit (unitObj B)) ⊗≫
          (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ (assoc S (dS.dual ⊗ P) dP.dual ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((tensorIdCompRight dR.ev (assocInv S dS.dual (P ⊗ dP.dual)) ((dS.ev ⊗ₘ dP.ev) ≫ runit (unitObj B))).inv ▷ runit (unitObj B)) ⊗≫
          (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ (assoc S (dS.dual ⊗ P) dP.dual ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ (assocInv S dS.dual (P ⊗ dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((compTensorRightId dR.ev (dS.ev ⊗ₘ dP.ev) (runit (unitObj B))).inv ▷ runit (unitObj B)) ⊗≫
          (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ ((tensorRightComp₃ (assoc S (dS.dual ⊗ P) dP.dual) (𝟙 S ⊗ₘ assoc dS.dual P dP.dual) (assocInv S dS.dual (P ⊗ dP.dual)) (R ⊗ dR.dual)).hom ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫
          (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ ((tensorFun B).map₂ ((closeRebracketMirror P dP.dual S dS.dual).inv ×ₘ 𝟙 (𝟙 (R ⊗ dR.dual))) ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫
          (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ ((tensorRightComp (assocInv S dS.dual P ⊗ₘ 𝟙 dP.dual) (assoc (S ⊗ dS.dual) P dP.dual) (R ⊗ dR.dual)).inv ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫
          𝟙 _ := by
        rw [pentTgt₄Mirror_eq]
        simp only [assocNatFirst, Iso.trans_hom, whiskerLeftIso_hom, ← bi, k16c]
        bicategory
    _ = 𝟙 _ ⊗≫
          (tensorFun B).map₂ (𝟙 (closingCompTopMirror dS dP) ×ₘ (λ_ (𝟙 dR.dual)).inv) ▷ dR.ev ⊗≫
          ((tensorFun B).mapComp ((blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ×ₘ 𝟙 dR.dual) (blockCloseMirror dP R ×ₘ 𝟙 dR.dual)).hom ▷ dR.ev ⊗≫
          ((blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp₃ (assocInv P dP.dual R) (dP.ev ⊗ₘ 𝟙 R) (lunit R) dR.dual).inv ▷ dR.ev) ⊗≫
          ((blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ⊗ₘ 𝟙 dR.dual) ◁ ((pentagonInvPairMirror P dP.dual R dR.dual).hom ▷ (((dP.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫
          (((𝟙 _ ⊗≫ (((assocNat (blockCloseMirror dS P) (𝟙 (dP.dual ⊗ R)) (𝟙 dR.dual)).hom ≫ assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ◁ (tensorIdRight (blockCloseMirror dS P) (dP.dual ⊗ R) dR.dual).hom) ▷ ((𝟙 P ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv P dP.dual (R ⊗ dR.dual))) ⊗≫ assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ◁ ((blockInterchange (blockCloseMirror dS P) (assoc dP.dual R dR.dual)).inv ▷ assocInv P dP.dual (R ⊗ dR.dual)) ⊗≫ assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ◁ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ◁ ((tensorIdRight (blockCloseMirror dS P) dP.dual (R ⊗ dR.dual)).inv ▷ assocInv P dP.dual (R ⊗ dR.dual) ≫ (assocInvNat (blockCloseMirror dS P) (𝟙 dP.dual) (𝟙 (R ⊗ dR.dual))).hom) ⊗≫ 𝟙 _ : ((blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P (dP.dual ⊗ R) dR.dual ≫ (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv P dP.dual (R ⊗ dR.dual)) ⟶ shiftTailTopMirror R dR.dual P dP.dual S dS.dual ≫ ((blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)))) ▷ (assocInv (P ⊗ dP.dual) R dR.dual ≫ (((dP.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ≫ (shiftTailTopMirror R dR.dual P dP.dual S dS.dual ≫ ((blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual))) ◁ ((𝟙 _ ⊗≫ ((k16Mirror dR dP).hom ▷ ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫ (dP.ev ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((leftTwoUnitorAssocInv R dR.dual).hom ▷ dR.ev) ⊗≫ (dP.ev ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ (k18Mirror dR).hom ⊗≫ ((blockUnitMerge dP.ev dR.ev).hom ▷ lunit (unitObj B)) ⊗≫ (dP.ev ⊗ₘ dR.ev) ◁ unitorsAgreeIso.hom ⊗≫ 𝟙 _ : assocInv (P ⊗ dP.dual) R dR.dual ≫ ((dP.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev ⟶ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)))) ⊗≫
          (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ ((tensorIdCompRight dR.ev (blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) dP.ev).hom ▷ runit (unitObj B)) ⊗≫
          (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ ((tensorFun B).map₂ ((closeOpenMirror dP dS).hom ×ₘ 𝟙 dR.ev) ▷ runit (unitObj B)) ⊗≫
          (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ ((tensorIdCompRight dR.ev (assoc S (dS.dual ⊗ P) dP.dual) ((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ≫ assocInv S dS.dual (P ⊗ dP.dual) ≫ (dS.ev ⊗ₘ dP.ev) ≫ runit (unitObj B))).inv ▷ runit (unitObj B)) ⊗≫
          (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ (assoc S (dS.dual ⊗ P) dP.dual ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((tensorIdCompRight dR.ev (𝟙 S ⊗ₘ assoc dS.dual P dP.dual) (assocInv S dS.dual (P ⊗ dP.dual) ≫ (dS.ev ⊗ₘ dP.ev) ≫ runit (unitObj B))).inv ▷ runit (unitObj B)) ⊗≫
          (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ (assoc S (dS.dual ⊗ P) dP.dual ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((tensorIdCompRight dR.ev (assocInv S dS.dual (P ⊗ dP.dual)) ((dS.ev ⊗ₘ dP.ev) ≫ runit (unitObj B))).inv ▷ runit (unitObj B)) ⊗≫
          (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ (assoc S (dS.dual ⊗ P) dP.dual ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ (assocInv S dS.dual (P ⊗ dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((compTensorRightId dR.ev (dS.ev ⊗ₘ dP.ev) (runit (unitObj B))).inv ▷ runit (unitObj B)) ⊗≫
          (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ ((tensorRightComp₃ (assoc S (dS.dual ⊗ P) dP.dual) (𝟙 S ⊗ₘ assoc dS.dual P dP.dual) (assocInv S dS.dual (P ⊗ dP.dual)) (R ⊗ dR.dual)).hom ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫
          (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ ((tensorFun B).map₂ ((closeRebracketMirror P dP.dual S dS.dual).inv ×ₘ 𝟙 (𝟙 (R ⊗ dR.dual))) ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫
          (assoc (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) dR.dual ≫ (𝟙 (S ⊗ (dS.dual ⊗ P)) ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv (S ⊗ (dS.dual ⊗ P)) dP.dual (R ⊗ dR.dual)) ◁ ((tensorRightComp (assocInv S dS.dual P ⊗ₘ 𝟙 dP.dual) (assoc (S ⊗ dS.dual) P dP.dual) (R ⊗ dR.dual)).inv ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫
          𝟙 _ := by
        rw [Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id]
        bicategory
    _ = _ := by
        rw [← ex]
        bicategory

end Cattrace.ShadowDatum
