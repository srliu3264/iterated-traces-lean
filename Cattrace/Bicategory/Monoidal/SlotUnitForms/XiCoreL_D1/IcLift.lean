import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiNormalForm
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiYangBaxter
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.EnclosedPrefix
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiLiftTools

/-!
# `XiCoreL_D1.IcLift`: the interchange cell under a whisker, in context

Generic tools for the Ξ cores (G1, `XiCoreL_D1`; shared through the lead): the two laws that move an interchange `icW' u v` across
an associator so that a whiskered block becomes a whisker of the interchange.

* (IC-L) `xcLD1_rebrConj_ic_tl`: `icW' (U_P ⊗ u) v` in a context is `U_P ⊗ icW' u v` in the context moved across the associator
  `a_{P,s,t}` (`assocNat_mid_rest_isModif`: the associator square `a_{(U_P, u, U_T)}` is natural in the rest).
* (IC-R) `xcLD1_rebrConj_ic_tr`: `icW' u (v ⊗ U_Q)` in a context is `icW' u v ⊗ U_Q` in the context moved across `a⁻¹_{s,t,Q}`
  (`blockInterchange_strand_isModif`).

**Sorries.** None here beyond `rebr` (`Cell.eval_unique`, the Words coherence node).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section IcLiftWords

variable {B : Type u} {s s' t t' : Obj B} (u : Word s s') (v : Word t t')

/-- From `A ⊙ (w ⊙ (α ⊙ D'))` to `(A ⊙ β) ⊙ (w' ⊙ D')`, given `c : w ⊙ α ⇒ β ⊙ w'`. -/
def xcLD1_wrapCell {a b m n k l : Obj B} (A : Word a m) (D' : Word l b) {w : Word m n} {α : Word n l} {β : Word m k}
    {w' : Word k l} (c : Cell (w.comp α) (β.comp w')) :
    Cell (A.comp (w.comp (α.comp D'))) ((A.comp β).comp (w'.comp D')) :=
  Cell.trans (Cell.compL A (Cell.symm (Cell.compAssoc w α D')))
    (Cell.trans (Cell.compL A (Cell.compR c D'))
      (Cell.trans (Cell.compL A (Cell.compAssoc β w' D')) (Cell.symm (Cell.compAssoc A β (w'.comp D')))))

/-- `icSrc (U_P ⊗ u) v ⊙ a_{P,s',t'} ⇒ a_{P,s,t} ⊙ (U_P ⊗ icSrc u v)` (the naturality of `a` in its middle and last slot). -/
def xcLD1_icTlSrcCell (P : Obj B) :
    Cell ((icSrc (Word.whiskerL P u) v).comp (Word.assoc P s' t')) ((Word.assoc P s t).comp (Word.whiskerL P (icSrc u v))) :=
  Cell.trans (Cell.compAssoc _ _ _)
    (Cell.trans (Cell.compL _ (Cell.assocNatM P u t'))
      (Cell.trans (Cell.symm (Cell.compAssoc _ _ _))
        (Cell.trans (Cell.compR (Cell.assocNatR P s v) _)
          (Cell.trans (Cell.compAssoc _ _ _) (Cell.compL _ (Cell.whiskerLComp P _ _))))))

/-- `icTgt (U_P ⊗ u) v ⊙ a_{P,s',t'} ⇒ a_{P,s,t} ⊙ (U_P ⊗ icTgt u v)`. -/
def xcLD1_icTlTgtCell (P : Obj B) :
    Cell ((icTgt (Word.whiskerL P u) v).comp (Word.assoc P s' t')) ((Word.assoc P s t).comp (Word.whiskerL P (icTgt u v))) :=
  Cell.trans (Cell.compAssoc _ _ _)
    (Cell.trans (Cell.compL _ (Cell.assocNatR P s' v))
      (Cell.trans (Cell.symm (Cell.compAssoc _ _ _))
        (Cell.trans (Cell.compR (Cell.assocNatM P u t) _)
          (Cell.trans (Cell.compAssoc _ _ _) (Cell.compL _ (Cell.whiskerLComp P _ _))))))

/-- `icSrc u (v ⊗ U_Q) ⊙ a⁻¹_{s',t',Q} ⇒ a⁻¹_{s,t,Q} ⊙ (icSrc u v ⊗ U_Q)`. -/
def xcLD1_icTrSrcCell (Q : Obj B) :
    Cell ((icSrc u (Word.whiskerR v Q)).comp (Word.assocInv s' t' Q)) ((Word.assocInv s t Q).comp (Word.whiskerR (icSrc u v) Q)) :=
  Cell.trans (Cell.compAssoc _ _ _)
    (Cell.trans (Cell.compL _ (Cell.assocInvNatL u t' Q))
      (Cell.trans (Cell.symm (Cell.compAssoc _ _ _))
        (Cell.trans (Cell.compR (Cell.assocInvNatM s v Q) _)
          (Cell.trans (Cell.compAssoc _ _ _) (Cell.compL _ (Cell.whiskerRComp _ _ Q))))))

/-- `icTgt u (v ⊗ U_Q) ⊙ a⁻¹_{s',t',Q} ⇒ a⁻¹_{s,t,Q} ⊙ (icTgt u v ⊗ U_Q)`. -/
def xcLD1_icTrTgtCell (Q : Obj B) :
    Cell ((icTgt u (Word.whiskerR v Q)).comp (Word.assocInv s' t' Q)) ((Word.assocInv s t Q).comp (Word.whiskerR (icTgt u v) Q)) :=
  Cell.trans (Cell.compAssoc _ _ _)
    (Cell.trans (Cell.compL _ (Cell.assocInvNatM s' v Q))
      (Cell.trans (Cell.symm (Cell.compAssoc _ _ _))
        (Cell.trans (Cell.compR (Cell.assocInvNatL u t Q) _)
          (Cell.trans (Cell.compAssoc _ _ _) (Cell.compL _ (Cell.whiskerRComp _ _ Q))))))

theorem xcLD1_braids_ic_tl_src (P : Obj B) {a b : Obj B} (A : Word a ((P.tensor s).tensor t)) (D' : Word (P.tensor (s'.tensor t')) b) :
    (A.comp ((icSrc (Word.whiskerL P u) v).comp ((Word.assoc P s' t').comp D'))).braids =
      ((A.comp (Word.assoc P s t)).comp ((Word.whiskerL P (icSrc u v)).comp D')).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_nil, List.nil_append, List.append_assoc]

theorem xcLD1_braids_ic_tl_tgt (P : Obj B) {a b : Obj B} (A : Word a ((P.tensor s).tensor t)) (D' : Word (P.tensor (s'.tensor t')) b) :
    (A.comp ((icTgt (Word.whiskerL P u) v).comp ((Word.assoc P s' t').comp D'))).braids =
      ((A.comp (Word.assoc P s t)).comp ((Word.whiskerL P (icTgt u v)).comp D')).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_nil, List.nil_append, List.append_assoc]

theorem xcLD1_braids_ic_tr_src (Q : Obj B) {a b : Obj B} (A : Word a (s.tensor (t.tensor Q))) (D' : Word ((s'.tensor t').tensor Q) b) :
    (A.comp ((icSrc u (Word.whiskerR v Q)).comp ((Word.assocInv s' t' Q).comp D'))).braids =
      ((A.comp (Word.assocInv s t Q)).comp ((Word.whiskerR (icSrc u v) Q).comp D')).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_nil, List.nil_append, List.append_assoc]

theorem xcLD1_braids_ic_tr_tgt (Q : Obj B) {a b : Obj B} (A : Word a (s.tensor (t.tensor Q))) (D' : Word ((s'.tensor t').tensor Q) b) :
    (A.comp ((icTgt u (Word.whiskerR v Q)).comp ((Word.assocInv s' t' Q).comp D'))).braids =
      ((A.comp (Word.assocInv s t Q)).comp ((Word.whiskerR (icTgt u v) Q).comp D')).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_nil, List.nil_append, List.append_assoc]

end IcLiftWords

section IcSquares

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]
variable {s s' t t' : Obj B} (u : Word s s') (v : Word t t')

/-- The square of (IC-L) in explicit form: `blockInterchange (U_P ⊗ u) v ▷ a_{P,s',t'}` through the naturality of `a`
(`assocNat_mid_rest_isModif`). -/
theorem xcLD1_sq_ic_tl_explicit (P : Obj B) :
    (blockInterchange (𝟙 P.eval ⊗ₘ u.eval) v.eval).hom ▷ assoc P.eval s'.eval t'.eval =
      (α_ (𝟙 (P.eval ⊗ s.eval) ⊗ₘ v.eval) ((𝟙 P.eval ⊗ₘ u.eval) ⊗ₘ 𝟙 t'.eval) (assoc P.eval s'.eval t'.eval)).hom ≫
        (𝟙 (P.eval ⊗ s.eval) ⊗ₘ v.eval) ◁ (assocNat (𝟙 P.eval) u.eval (𝟙 t'.eval)).hom ≫
        (α_ (𝟙 (P.eval ⊗ s.eval) ⊗ₘ v.eval) (assoc P.eval s.eval t'.eval) (𝟙 P.eval ⊗ₘ u.eval ⊗ₘ 𝟙 t'.eval)).inv ≫
        ((tensorIdLeft P.eval s.eval v.eval).inv ▷ assoc P.eval s.eval t'.eval ≫
            (assocNat (𝟙 P.eval) (𝟙 s.eval) v.eval).hom) ▷ (𝟙 P.eval ⊗ₘ u.eval ⊗ₘ 𝟙 t'.eval) ≫
        (α_ (assoc P.eval s.eval t.eval) (𝟙 P.eval ⊗ₘ 𝟙 s.eval ⊗ₘ v.eval) (𝟙 P.eval ⊗ₘ u.eval ⊗ₘ 𝟙 t'.eval)).hom ≫
        assoc P.eval s.eval t.eval ◁ ((tensorLeftComp P.eval (𝟙 s.eval ⊗ₘ v.eval) (u.eval ⊗ₘ 𝟙 t'.eval)).hom ≫
          (tensorFun B).map₂ (𝟙 (𝟙 P.eval) ×ₘ (blockInterchange u.eval v.eval).hom) ≫ (tensorLeftComp P.eval (u.eval ⊗ₘ 𝟙 t.eval) (𝟙 s'.eval ⊗ₘ v.eval)).inv) ≫
        (α_ (assoc P.eval s.eval t.eval) (𝟙 P.eval ⊗ₘ u.eval ⊗ₘ 𝟙 t.eval) (𝟙 P.eval ⊗ₘ 𝟙 s'.eval ⊗ₘ v.eval)).inv ≫
        (assocNat (𝟙 P.eval) u.eval (𝟙 t.eval)).inv ▷ (𝟙 P.eval ⊗ₘ 𝟙 s'.eval ⊗ₘ v.eval) ≫
        (α_ ((𝟙 P.eval ⊗ₘ u.eval) ⊗ₘ 𝟙 t.eval) (assoc P.eval s'.eval t.eval) (𝟙 P.eval ⊗ₘ 𝟙 s'.eval ⊗ₘ v.eval)).hom ≫
        ((𝟙 P.eval ⊗ₘ u.eval) ⊗ₘ 𝟙 t.eval) ◁ ((assocNat (𝟙 P.eval) (𝟙 s'.eval) v.eval).inv ≫
          (tensorIdLeft P.eval s'.eval v.eval).hom ▷ assoc P.eval s'.eval t'.eval) ≫
        (α_ ((𝟙 P.eval ⊗ₘ u.eval) ⊗ₘ 𝟙 t.eval) (𝟙 (P.eval ⊗ s'.eval) ⊗ₘ v.eval) (assoc P.eval s'.eval t'.eval)).inv := by
  have h := assocNat_mid_rest_isModif P.eval u.eval v.eval
  unfold IsModif at h
  rw [compNat_hom, compNat_hom, whiskerNatLeft_id_hom] at h
  simp only [slotKappa, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc] at h
  rw [← Iso.inv_comp_eq]
  simp only [← Category.assoc] at h ⊢
  rw [h]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight, whiskerLeft_id, Category.id_comp, Iso.hom_inv_id,
    Category.comp_id]

/-- The square of (IC-L), on the atoms of the word world. -/
theorem xcLD1_sq_ic_tl (P : Obj B) :
    (icW' (Word.whiskerL P u) v).hom ▷ assoc P.eval s'.eval t'.eval =
      (α_ (𝟙 (P.eval ⊗ s.eval) ⊗ₘ v.eval) ((𝟙 P.eval ⊗ₘ u.eval) ⊗ₘ 𝟙 t'.eval) (assoc P.eval s'.eval t'.eval)).hom ≫
        (𝟙 (P.eval ⊗ s.eval) ⊗ₘ v.eval) ◁ (assocNat (𝟙 P.eval) u.eval (𝟙 t'.eval)).hom ≫
        (α_ (𝟙 (P.eval ⊗ s.eval) ⊗ₘ v.eval) (assoc P.eval s.eval t'.eval) (𝟙 P.eval ⊗ₘ u.eval ⊗ₘ 𝟙 t'.eval)).inv ≫
        ((tensorIsoL ((tensorFun B).mapId (P.eval, s.eval)).symm v.eval).hom ▷ assoc P.eval s.eval t'.eval ≫
            (assocNat (𝟙 P.eval) (𝟙 s.eval) v.eval).hom) ▷ (𝟙 P.eval ⊗ₘ u.eval ⊗ₘ 𝟙 t'.eval) ≫
        (α_ (assoc P.eval s.eval t.eval) (𝟙 P.eval ⊗ₘ 𝟙 s.eval ⊗ₘ v.eval) (𝟙 P.eval ⊗ₘ u.eval ⊗ₘ 𝟙 t'.eval)).hom ≫
        assoc P.eval s.eval t.eval ◁ ((tensorLeftComp P.eval (𝟙 s.eval ⊗ₘ v.eval) (u.eval ⊗ₘ 𝟙 t'.eval)).hom ≫
          (tlW P (icW' u v)).hom ≫ (tensorLeftComp P.eval (u.eval ⊗ₘ 𝟙 t.eval) (𝟙 s'.eval ⊗ₘ v.eval)).inv) ≫
        (α_ (assoc P.eval s.eval t.eval) (𝟙 P.eval ⊗ₘ u.eval ⊗ₘ 𝟙 t.eval) (𝟙 P.eval ⊗ₘ 𝟙 s'.eval ⊗ₘ v.eval)).inv ≫
        (assocNat (𝟙 P.eval) u.eval (𝟙 t.eval)).inv ▷ (𝟙 P.eval ⊗ₘ 𝟙 s'.eval ⊗ₘ v.eval) ≫
        (α_ ((𝟙 P.eval ⊗ₘ u.eval) ⊗ₘ 𝟙 t.eval) (assoc P.eval s'.eval t.eval) (𝟙 P.eval ⊗ₘ 𝟙 s'.eval ⊗ₘ v.eval)).hom ≫
        ((𝟙 P.eval ⊗ₘ u.eval) ⊗ₘ 𝟙 t.eval) ◁ ((assocNat (𝟙 P.eval) (𝟙 s'.eval) v.eval).inv ≫
          (tensorIsoL ((tensorFun B).mapId (P.eval, s'.eval)).symm v.eval).inv ▷ assoc P.eval s'.eval t'.eval) ≫
        (α_ ((𝟙 P.eval ⊗ₘ u.eval) ⊗ₘ 𝟙 t.eval) (𝟙 (P.eval ⊗ s'.eval) ⊗ₘ v.eval) (assoc P.eval s'.eval t'.eval)).inv :=
  xcLD1_sq_ic_tl_explicit u v P

/-- The square of (IC-R) in explicit form: `blockInterchange u (v ⊗ U_Q) ▷ a⁻¹_{s',t',Q}` through the naturality of `a⁻¹`
(`blockInterchange_strand_isModif`). -/
theorem xcLD1_sq_ic_tr_explicit (Q : Obj B) :
    (blockInterchange u.eval (v.eval ⊗ₘ 𝟙 Q.eval)).hom ▷ assocInv s'.eval t'.eval Q.eval =
      (α_ (𝟙 s.eval ⊗ₘ v.eval ⊗ₘ 𝟙 Q.eval) (u.eval ⊗ₘ 𝟙 (t'.eval ⊗ Q.eval)) (assocInv s'.eval t'.eval Q.eval)).hom ≫
        (𝟙 s.eval ⊗ₘ v.eval ⊗ₘ 𝟙 Q.eval) ◁ ((tensorIdRight u.eval t'.eval Q.eval).inv ▷
            assocInv s'.eval t'.eval Q.eval ≫ (assocInvNat u.eval (𝟙 t'.eval) (𝟙 Q.eval)).hom) ≫
        (α_ (𝟙 s.eval ⊗ₘ v.eval ⊗ₘ 𝟙 Q.eval) (assocInv s.eval t'.eval Q.eval) ((u.eval ⊗ₘ 𝟙 t'.eval) ⊗ₘ 𝟙 Q.eval)).inv ≫
        (assocInvNat (𝟙 s.eval) v.eval (𝟙 Q.eval)).hom ▷ ((u.eval ⊗ₘ 𝟙 t'.eval) ⊗ₘ 𝟙 Q.eval) ≫
        (α_ (assocInv s.eval t.eval Q.eval) ((𝟙 s.eval ⊗ₘ v.eval) ⊗ₘ 𝟙 Q.eval) ((u.eval ⊗ₘ 𝟙 t'.eval) ⊗ₘ 𝟙 Q.eval)).hom ≫
        assocInv s.eval t.eval Q.eval ◁ ((tensorRightComp (𝟙 s.eval ⊗ₘ v.eval) (u.eval ⊗ₘ 𝟙 t'.eval) Q.eval).hom ≫
          (tensorFun B).map₂ ((blockInterchange u.eval v.eval).hom ×ₘ 𝟙 (𝟙 Q.eval)) ≫ (tensorRightComp (u.eval ⊗ₘ 𝟙 t.eval) (𝟙 s'.eval ⊗ₘ v.eval) Q.eval).inv) ≫
        (α_ (assocInv s.eval t.eval Q.eval) ((u.eval ⊗ₘ 𝟙 t.eval) ⊗ₘ 𝟙 Q.eval) ((𝟙 s'.eval ⊗ₘ v.eval) ⊗ₘ 𝟙 Q.eval)).inv ≫
        ((assocInvNat u.eval (𝟙 t.eval) (𝟙 Q.eval)).inv ≫ (tensorIdRight u.eval t.eval Q.eval).hom ▷
            assocInv s'.eval t.eval Q.eval) ▷ ((𝟙 s'.eval ⊗ₘ v.eval) ⊗ₘ 𝟙 Q.eval) ≫
        (α_ (u.eval ⊗ₘ 𝟙 (t.eval ⊗ Q.eval)) (assocInv s'.eval t.eval Q.eval) ((𝟙 s'.eval ⊗ₘ v.eval) ⊗ₘ 𝟙 Q.eval)).hom ≫
        (u.eval ⊗ₘ 𝟙 (t.eval ⊗ Q.eval)) ◁ (assocInvNat (𝟙 s'.eval) v.eval (𝟙 Q.eval)).inv ≫
        (α_ (u.eval ⊗ₘ 𝟙 (t.eval ⊗ Q.eval)) (𝟙 s'.eval ⊗ₘ v.eval ⊗ₘ 𝟙 Q.eval) (assocInv s'.eval t'.eval Q.eval)).inv := by
  have h := blockInterchange_strand_isModif u.eval v.eval Q.eval
  unfold IsModif at h
  rw [compNat_hom, compNat_hom, whiskerNatRight_id_hom] at h
  simp only [Category.assoc] at h
  rw [← Iso.inv_comp_eq]
  simp only [← Category.assoc] at h ⊢
  rw [h]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight, id_whiskerRight, Category.id_comp,
    Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id, Category.comp_id]

/-- The square of (IC-R), on the atoms of the word world. -/
theorem xcLD1_sq_ic_tr (Q : Obj B) :
    (icW' u (Word.whiskerR v Q)).hom ▷ assocInv s'.eval t'.eval Q.eval =
      (α_ (𝟙 s.eval ⊗ₘ v.eval ⊗ₘ 𝟙 Q.eval) (u.eval ⊗ₘ 𝟙 (t'.eval ⊗ Q.eval)) (assocInv s'.eval t'.eval Q.eval)).hom ≫
        (𝟙 s.eval ⊗ₘ v.eval ⊗ₘ 𝟙 Q.eval) ◁ ((tensorIsoR u.eval ((tensorFun B).mapId (t'.eval, Q.eval)).symm).hom ▷
            assocInv s'.eval t'.eval Q.eval ≫ (assocInvNat u.eval (𝟙 t'.eval) (𝟙 Q.eval)).hom) ≫
        (α_ (𝟙 s.eval ⊗ₘ v.eval ⊗ₘ 𝟙 Q.eval) (assocInv s.eval t'.eval Q.eval) ((u.eval ⊗ₘ 𝟙 t'.eval) ⊗ₘ 𝟙 Q.eval)).inv ≫
        (assocInvNat (𝟙 s.eval) v.eval (𝟙 Q.eval)).hom ▷ ((u.eval ⊗ₘ 𝟙 t'.eval) ⊗ₘ 𝟙 Q.eval) ≫
        (α_ (assocInv s.eval t.eval Q.eval) ((𝟙 s.eval ⊗ₘ v.eval) ⊗ₘ 𝟙 Q.eval) ((u.eval ⊗ₘ 𝟙 t'.eval) ⊗ₘ 𝟙 Q.eval)).hom ≫
        assocInv s.eval t.eval Q.eval ◁ ((tensorRightComp (𝟙 s.eval ⊗ₘ v.eval) (u.eval ⊗ₘ 𝟙 t'.eval) Q.eval).hom ≫
          (trW (icW' u v) Q).hom ≫ (tensorRightComp (u.eval ⊗ₘ 𝟙 t.eval) (𝟙 s'.eval ⊗ₘ v.eval) Q.eval).inv) ≫
        (α_ (assocInv s.eval t.eval Q.eval) ((u.eval ⊗ₘ 𝟙 t.eval) ⊗ₘ 𝟙 Q.eval) ((𝟙 s'.eval ⊗ₘ v.eval) ⊗ₘ 𝟙 Q.eval)).inv ≫
        ((assocInvNat u.eval (𝟙 t.eval) (𝟙 Q.eval)).inv ≫ (tensorIsoR u.eval ((tensorFun B).mapId (t.eval, Q.eval)).symm).inv ▷
            assocInv s'.eval t.eval Q.eval) ▷ ((𝟙 s'.eval ⊗ₘ v.eval) ⊗ₘ 𝟙 Q.eval) ≫
        (α_ (u.eval ⊗ₘ 𝟙 (t.eval ⊗ Q.eval)) (assocInv s'.eval t.eval Q.eval) ((𝟙 s'.eval ⊗ₘ v.eval) ⊗ₘ 𝟙 Q.eval)).hom ≫
        (u.eval ⊗ₘ 𝟙 (t.eval ⊗ Q.eval)) ◁ (assocInvNat (𝟙 s'.eval) v.eval (𝟙 Q.eval)).inv ≫
        (α_ (u.eval ⊗ₘ 𝟙 (t.eval ⊗ Q.eval)) (𝟙 s'.eval ⊗ₘ v.eval ⊗ₘ 𝟙 Q.eval) (assocInv s'.eval t'.eval Q.eval)).inv :=
  xcLD1_sq_ic_tr_explicit u v Q

end IcSquares

section IcLift

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]
variable {s s' t t' : Obj B} (u : Word s s') (v : Word t t')

/-- (IC-L) `icW' (U_P ⊗ u) v` in a context is `U_P ⊗ icW' u v` in the context moved across the associator `a_{P,s,t}`. -/
theorem xcLD1_rebrConj_ic_tl (P : Obj B) {a b : Obj B} (A : Word a ((P.tensor s).tensor t)) (D' : Word (P.tensor (s'.tensor t')) b)
    {x y : Word a b} (h₁ : x.braids = (A.comp ((icSrc (Word.whiskerL P u) v).comp ((Word.assoc P s' t').comp D'))).braids)
    (h₂ : (A.comp ((icTgt (Word.whiskerL P u) v).comp ((Word.assoc P s' t').comp D'))).braids = y.braids) :
    rebrConj x y (ctxIso A (icW' (Word.whiskerL P u) v) ((Word.assoc P s' t').comp D')) h₁ h₂ =
      rebrConj x y (ctxIso (A.comp (Word.assoc P s t)) (tlW P (icW' u v)) D') (h₁.trans (xcLD1_braids_ic_tl_src u v P A D'))
        ((xcLD1_braids_ic_tl_tgt u v P A D').symm.trans h₂) := by
  refine rebrConj_congr_of_iso _ _ (xcLD1_braids_ic_tl_src u v P A D') (xcLD1_braids_ic_tl_tgt u v P A D').symm ?_ h₁ h₂
  rw [rebr_eq_cell (xcLD1_wrapCell A D' (xcLD1_icTlSrcCell u v P)),
    rebr_eq_cell (Cell.symm (xcLD1_wrapCell A D' (xcLD1_icTlTgtCell u v P)))]
  ext
  dsimp only [Cell.eval, ctxIso, Word.eval, whiskerLeftIso, whiskerRightIso, Iso.trans, Iso.symm, Iso.refl, xcLD1_wrapCell,
    xcLD1_icTlSrcCell, xcLD1_icTlTgtCell]
  erw [Bicategory.whiskerRight_comp, xcLD1_sq_ic_tl u v P]
  bicategory

/-- (IC-R) `icW' u (v ⊗ U_Q)` in a context is `icW' u v ⊗ U_Q` in the context moved across `a⁻¹_{s,t,Q}`. -/
theorem xcLD1_rebrConj_ic_tr (Q : Obj B) {a b : Obj B} (A : Word a (s.tensor (t.tensor Q))) (D' : Word ((s'.tensor t').tensor Q) b)
    {x y : Word a b} (h₁ : x.braids = (A.comp ((icSrc u (Word.whiskerR v Q)).comp ((Word.assocInv s' t' Q).comp D'))).braids)
    (h₂ : (A.comp ((icTgt u (Word.whiskerR v Q)).comp ((Word.assocInv s' t' Q).comp D'))).braids = y.braids) :
    rebrConj x y (ctxIso A (icW' u (Word.whiskerR v Q)) ((Word.assocInv s' t' Q).comp D')) h₁ h₂ =
      rebrConj x y (ctxIso (A.comp (Word.assocInv s t Q)) (trW (icW' u v) Q) D') (h₁.trans (xcLD1_braids_ic_tr_src u v Q A D'))
        ((xcLD1_braids_ic_tr_tgt u v Q A D').symm.trans h₂) := by
  refine rebrConj_congr_of_iso _ _ (xcLD1_braids_ic_tr_src u v Q A D') (xcLD1_braids_ic_tr_tgt u v Q A D').symm ?_ h₁ h₂
  rw [rebr_eq_cell (xcLD1_wrapCell A D' (xcLD1_icTrSrcCell u v Q)),
    rebr_eq_cell (Cell.symm (xcLD1_wrapCell A D' (xcLD1_icTrTgtCell u v Q)))]
  ext
  dsimp only [Cell.eval, ctxIso, Word.eval, whiskerLeftIso, whiskerRightIso, Iso.trans, Iso.symm, Iso.refl, xcLD1_wrapCell,
    xcLD1_icTrSrcCell, xcLD1_icTrTgtCell]
  erw [Bicategory.whiskerRight_comp, xcLD1_sq_ic_tr u v Q]
  bicategory

end IcLift

section IcLiftNestWords

variable {B : Type u} {s s' t t' : Obj B} (u : Word s s') (v : Word t t')

theorem xcLD1_braids_ic_tl_d1_src (Q₁ P : Obj B) {m₀ n₀ a₁ b₁ : Obj B} (A₁ : Word a₁ (Q₁.tensor m₀)) (D₁ : Word (Q₁.tensor n₀) b₁)
    (A : Word m₀ ((P.tensor s).tensor t)) (D' : Word (P.tensor (s'.tensor t')) n₀) :
    ((A₁.comp (Word.whiskerL Q₁ A)).comp ((Word.whiskerL Q₁ (icSrc (Word.whiskerL P u) v)).comp ((Word.whiskerL Q₁ ((Word.assoc P s' t').comp D')).comp D₁))).braids = ((A₁.comp (Word.whiskerL Q₁ (A.comp (Word.assoc P s t)))).comp ((Word.whiskerL Q₁ (Word.whiskerL P (icSrc u v))).comp ((Word.whiskerL Q₁ D').comp D₁))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xcLD1_braids_ic_tl_d1_tgt (Q₁ P : Obj B) {m₀ n₀ a₁ b₁ : Obj B} (A₁ : Word a₁ (Q₁.tensor m₀)) (D₁ : Word (Q₁.tensor n₀) b₁)
    (A : Word m₀ ((P.tensor s).tensor t)) (D' : Word (P.tensor (s'.tensor t')) n₀) :
    ((A₁.comp (Word.whiskerL Q₁ A)).comp ((Word.whiskerL Q₁ (icTgt (Word.whiskerL P u) v)).comp ((Word.whiskerL Q₁ ((Word.assoc P s' t').comp D')).comp D₁))).braids = ((A₁.comp (Word.whiskerL Q₁ (A.comp (Word.assoc P s t)))).comp ((Word.whiskerL Q₁ (Word.whiskerL P (icTgt u v))).comp ((Word.whiskerL Q₁ D').comp D₁))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xcLD1_braids_ic_tl_d2_src (Q₁ Q₂ P : Obj B) {m₀ n₀ a₁ a₂ b₁ b₂ : Obj B} (A₁ : Word a₁ (Q₁.tensor m₀)) (D₁ : Word (Q₁.tensor n₀) b₁) (A₂ : Word a₂ (Q₂.tensor a₁)) (D₂ : Word (Q₂.tensor b₁) b₂)
    (A : Word m₀ ((P.tensor s).tensor t)) (D' : Word (P.tensor (s'.tensor t')) n₀) :
    ((A₂.comp (Word.whiskerL Q₂ (A₁.comp (Word.whiskerL Q₁ A)))).comp ((Word.whiskerL Q₂ (Word.whiskerL Q₁ (icSrc (Word.whiskerL P u) v))).comp ((Word.whiskerL Q₂ ((Word.whiskerL Q₁ ((Word.assoc P s' t').comp D')).comp D₁)).comp D₂))).braids = ((A₂.comp (Word.whiskerL Q₂ (A₁.comp (Word.whiskerL Q₁ (A.comp (Word.assoc P s t)))))).comp ((Word.whiskerL Q₂ (Word.whiskerL Q₁ (Word.whiskerL P (icSrc u v)))).comp ((Word.whiskerL Q₂ ((Word.whiskerL Q₁ D').comp D₁)).comp D₂))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xcLD1_braids_ic_tl_d2_tgt (Q₁ Q₂ P : Obj B) {m₀ n₀ a₁ a₂ b₁ b₂ : Obj B} (A₁ : Word a₁ (Q₁.tensor m₀)) (D₁ : Word (Q₁.tensor n₀) b₁) (A₂ : Word a₂ (Q₂.tensor a₁)) (D₂ : Word (Q₂.tensor b₁) b₂)
    (A : Word m₀ ((P.tensor s).tensor t)) (D' : Word (P.tensor (s'.tensor t')) n₀) :
    ((A₂.comp (Word.whiskerL Q₂ (A₁.comp (Word.whiskerL Q₁ A)))).comp ((Word.whiskerL Q₂ (Word.whiskerL Q₁ (icTgt (Word.whiskerL P u) v))).comp ((Word.whiskerL Q₂ ((Word.whiskerL Q₁ ((Word.assoc P s' t').comp D')).comp D₁)).comp D₂))).braids = ((A₂.comp (Word.whiskerL Q₂ (A₁.comp (Word.whiskerL Q₁ (A.comp (Word.assoc P s t)))))).comp ((Word.whiskerL Q₂ (Word.whiskerL Q₁ (Word.whiskerL P (icTgt u v)))).comp ((Word.whiskerL Q₂ ((Word.whiskerL Q₁ D').comp D₁)).comp D₂))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xcLD1_braids_ic_tl_d3_src (Q₁ Q₂ Q₃ P : Obj B) {m₀ n₀ a₁ a₂ a₃ b₁ b₂ b₃ : Obj B} (A₁ : Word a₁ (Q₁.tensor m₀)) (D₁ : Word (Q₁.tensor n₀) b₁) (A₂ : Word a₂ (Q₂.tensor a₁)) (D₂ : Word (Q₂.tensor b₁) b₂) (A₃ : Word a₃ (Q₃.tensor a₂)) (D₃ : Word (Q₃.tensor b₂) b₃)
    (A : Word m₀ ((P.tensor s).tensor t)) (D' : Word (P.tensor (s'.tensor t')) n₀) :
    ((A₃.comp (Word.whiskerL Q₃ (A₂.comp (Word.whiskerL Q₂ (A₁.comp (Word.whiskerL Q₁ A)))))).comp ((Word.whiskerL Q₃ (Word.whiskerL Q₂ (Word.whiskerL Q₁ (icSrc (Word.whiskerL P u) v)))).comp ((Word.whiskerL Q₃ ((Word.whiskerL Q₂ ((Word.whiskerL Q₁ ((Word.assoc P s' t').comp D')).comp D₁)).comp D₂)).comp D₃))).braids = ((A₃.comp (Word.whiskerL Q₃ (A₂.comp (Word.whiskerL Q₂ (A₁.comp (Word.whiskerL Q₁ (A.comp (Word.assoc P s t)))))))).comp ((Word.whiskerL Q₃ (Word.whiskerL Q₂ (Word.whiskerL Q₁ (Word.whiskerL P (icSrc u v))))).comp ((Word.whiskerL Q₃ ((Word.whiskerL Q₂ ((Word.whiskerL Q₁ D').comp D₁)).comp D₂)).comp D₃))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xcLD1_braids_ic_tl_d3_tgt (Q₁ Q₂ Q₃ P : Obj B) {m₀ n₀ a₁ a₂ a₃ b₁ b₂ b₃ : Obj B} (A₁ : Word a₁ (Q₁.tensor m₀)) (D₁ : Word (Q₁.tensor n₀) b₁) (A₂ : Word a₂ (Q₂.tensor a₁)) (D₂ : Word (Q₂.tensor b₁) b₂) (A₃ : Word a₃ (Q₃.tensor a₂)) (D₃ : Word (Q₃.tensor b₂) b₃)
    (A : Word m₀ ((P.tensor s).tensor t)) (D' : Word (P.tensor (s'.tensor t')) n₀) :
    ((A₃.comp (Word.whiskerL Q₃ (A₂.comp (Word.whiskerL Q₂ (A₁.comp (Word.whiskerL Q₁ A)))))).comp ((Word.whiskerL Q₃ (Word.whiskerL Q₂ (Word.whiskerL Q₁ (icTgt (Word.whiskerL P u) v)))).comp ((Word.whiskerL Q₃ ((Word.whiskerL Q₂ ((Word.whiskerL Q₁ ((Word.assoc P s' t').comp D')).comp D₁)).comp D₂)).comp D₃))).braids = ((A₃.comp (Word.whiskerL Q₃ (A₂.comp (Word.whiskerL Q₂ (A₁.comp (Word.whiskerL Q₁ (A.comp (Word.assoc P s t)))))))).comp ((Word.whiskerL Q₃ (Word.whiskerL Q₂ (Word.whiskerL Q₁ (Word.whiskerL P (icTgt u v))))).comp ((Word.whiskerL Q₃ ((Word.whiskerL Q₂ ((Word.whiskerL Q₁ D').comp D₁)).comp D₂)).comp D₃))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xcLD1_braids_ic_tl_d4_src (Q₁ Q₂ Q₃ Q₄ P : Obj B) {m₀ n₀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : Obj B} (A₁ : Word a₁ (Q₁.tensor m₀)) (D₁ : Word (Q₁.tensor n₀) b₁) (A₂ : Word a₂ (Q₂.tensor a₁)) (D₂ : Word (Q₂.tensor b₁) b₂) (A₃ : Word a₃ (Q₃.tensor a₂)) (D₃ : Word (Q₃.tensor b₂) b₃) (A₄ : Word a₄ (Q₄.tensor a₃)) (D₄ : Word (Q₄.tensor b₃) b₄)
    (A : Word m₀ ((P.tensor s).tensor t)) (D' : Word (P.tensor (s'.tensor t')) n₀) :
    ((A₄.comp (Word.whiskerL Q₄ (A₃.comp (Word.whiskerL Q₃ (A₂.comp (Word.whiskerL Q₂ (A₁.comp (Word.whiskerL Q₁ A)))))))).comp ((Word.whiskerL Q₄ (Word.whiskerL Q₃ (Word.whiskerL Q₂ (Word.whiskerL Q₁ (icSrc (Word.whiskerL P u) v))))).comp ((Word.whiskerL Q₄ ((Word.whiskerL Q₃ ((Word.whiskerL Q₂ ((Word.whiskerL Q₁ ((Word.assoc P s' t').comp D')).comp D₁)).comp D₂)).comp D₃)).comp D₄))).braids = ((A₄.comp (Word.whiskerL Q₄ (A₃.comp (Word.whiskerL Q₃ (A₂.comp (Word.whiskerL Q₂ (A₁.comp (Word.whiskerL Q₁ (A.comp (Word.assoc P s t)))))))))).comp ((Word.whiskerL Q₄ (Word.whiskerL Q₃ (Word.whiskerL Q₂ (Word.whiskerL Q₁ (Word.whiskerL P (icSrc u v)))))).comp ((Word.whiskerL Q₄ ((Word.whiskerL Q₃ ((Word.whiskerL Q₂ ((Word.whiskerL Q₁ D').comp D₁)).comp D₂)).comp D₃)).comp D₄))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xcLD1_braids_ic_tl_d4_tgt (Q₁ Q₂ Q₃ Q₄ P : Obj B) {m₀ n₀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : Obj B} (A₁ : Word a₁ (Q₁.tensor m₀)) (D₁ : Word (Q₁.tensor n₀) b₁) (A₂ : Word a₂ (Q₂.tensor a₁)) (D₂ : Word (Q₂.tensor b₁) b₂) (A₃ : Word a₃ (Q₃.tensor a₂)) (D₃ : Word (Q₃.tensor b₂) b₃) (A₄ : Word a₄ (Q₄.tensor a₃)) (D₄ : Word (Q₄.tensor b₃) b₄)
    (A : Word m₀ ((P.tensor s).tensor t)) (D' : Word (P.tensor (s'.tensor t')) n₀) :
    ((A₄.comp (Word.whiskerL Q₄ (A₃.comp (Word.whiskerL Q₃ (A₂.comp (Word.whiskerL Q₂ (A₁.comp (Word.whiskerL Q₁ A)))))))).comp ((Word.whiskerL Q₄ (Word.whiskerL Q₃ (Word.whiskerL Q₂ (Word.whiskerL Q₁ (icTgt (Word.whiskerL P u) v))))).comp ((Word.whiskerL Q₄ ((Word.whiskerL Q₃ ((Word.whiskerL Q₂ ((Word.whiskerL Q₁ ((Word.assoc P s' t').comp D')).comp D₁)).comp D₂)).comp D₃)).comp D₄))).braids = ((A₄.comp (Word.whiskerL Q₄ (A₃.comp (Word.whiskerL Q₃ (A₂.comp (Word.whiskerL Q₂ (A₁.comp (Word.whiskerL Q₁ (A.comp (Word.assoc P s t)))))))))).comp ((Word.whiskerL Q₄ (Word.whiskerL Q₃ (Word.whiskerL Q₂ (Word.whiskerL Q₁ (Word.whiskerL P (icTgt u v)))))).comp ((Word.whiskerL Q₄ ((Word.whiskerL Q₃ ((Word.whiskerL Q₂ ((Word.whiskerL Q₁ D').comp D₁)).comp D₂)).comp D₃)).comp D₄))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

end IcLiftNestWords

section IcLiftNest

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]
variable {s s' t t' : Obj B} (u : Word s s') (v : Word t t')

/-- The interchange at a braid-free right block is bookkeeping (`Cell.interchange`, right form; the twin of
`xcLC_icW_braidfree_eq_rebr`). -/
theorem xcLD1_icW'_braidfree_right_eq_rebr (hv : v.braids = []) (h : (icSrc u v).braids = (icTgt u v).braids) :
    icW' u v = rebr (icSrc u v) (icTgt u v) h := by
  rw [rebr_eq_cell (Cell.symm (Cell.interchange u v (Or.inr hv))) h]; rfl

/-- A `rebr` atom in a context, conjugated, is one `rebr`. -/
theorem xcLD1_rebrConj_ctxIso_rebr {a m n b : Obj B} (pre : Word a m) {p q : Word m n} (h : p.braids = q.braids) (post : Word n b)
    {x y : Word a b} (h₁ : x.braids = (pre.comp (p.comp post)).braids) (h₂ : (pre.comp (q.comp post)).braids = y.braids) :
    rebrConj x y (ctxIso pre (rebr p q h) post) h₁ h₂ = rebr x y (h₁.trans ((braids_compL pre (braids_compR h post)).trans h₂)) := by
  rw [ctxIso_rebr]; ext; simp only [rebrConj_hom, rebr_hom_trans]

/-- (IC-L) under 1 whisker `U_Q ⊗ _` (lifted by `rebrConj_lift_tlW` of XiLiftTools). -/
theorem xcLD1_ic_tl_d1 (Q₁ P : Obj B) {m₀ n₀ a₁ b₁ : Obj B} (A₁ : Word a₁ (Q₁.tensor m₀)) (D₁ : Word (Q₁.tensor n₀) b₁)
    (A : Word m₀ ((P.tensor s).tensor t)) (D' : Word (P.tensor (s'.tensor t')) n₀) {x y : Word a₁ b₁}
    (h₁ : x.braids = ((A₁.comp (Word.whiskerL Q₁ A)).comp ((Word.whiskerL Q₁ (icSrc (Word.whiskerL P u) v)).comp ((Word.whiskerL Q₁ ((Word.assoc P s' t').comp D')).comp D₁))).braids)
    (h₂ : ((A₁.comp (Word.whiskerL Q₁ A)).comp ((Word.whiskerL Q₁ (icTgt (Word.whiskerL P u) v)).comp ((Word.whiskerL Q₁ ((Word.assoc P s' t').comp D')).comp D₁))).braids = y.braids) :
    rebrConj x y (ctxIso (A₁.comp (Word.whiskerL Q₁ A)) (tlW Q₁ (icW' (Word.whiskerL P u) v)) ((Word.whiskerL Q₁ ((Word.assoc P s' t').comp D')).comp D₁)) h₁ h₂ =
      rebrConj x y (ctxIso (A₁.comp (Word.whiskerL Q₁ (A.comp (Word.assoc P s t)))) (tlW Q₁ (tlW P (icW' u v))) ((Word.whiskerL Q₁ D').comp D₁))
        (h₁.trans (xcLD1_braids_ic_tl_d1_src u v Q₁ P A₁ D₁ A D'))
        ((xcLD1_braids_ic_tl_d1_tgt u v Q₁ P A₁ D₁ A D').symm.trans h₂) :=
  rebrConj_lift_tlW (P := Q₁) (A := A₁) (D := D₁)
    (H := xcLD1_rebrConj_ic_tl u v P A D' (x := (A.comp ((icSrc (Word.whiskerL P u) v).comp ((Word.assoc P s' t').comp D')))) (y := (A.comp ((icTgt (Word.whiskerL P u) v).comp ((Word.assoc P s' t').comp D')))) (id rfl) (id rfl)) (h₁ := h₁) (h₂ := h₂)
    (h₁' := h₁.trans (xcLD1_braids_ic_tl_d1_src u v Q₁ P A₁ D₁ A D'))
    (h₂' := (xcLD1_braids_ic_tl_d1_tgt u v Q₁ P A₁ D₁ A D').symm.trans h₂)

/-- (IC-L) under 2 whiskers `U_Q ⊗ _` (lifted by `rebrConj_lift_tlW` of XiLiftTools). -/
theorem xcLD1_ic_tl_d2 (Q₁ Q₂ P : Obj B) {m₀ n₀ a₁ a₂ b₁ b₂ : Obj B} (A₁ : Word a₁ (Q₁.tensor m₀)) (D₁ : Word (Q₁.tensor n₀) b₁) (A₂ : Word a₂ (Q₂.tensor a₁)) (D₂ : Word (Q₂.tensor b₁) b₂)
    (A : Word m₀ ((P.tensor s).tensor t)) (D' : Word (P.tensor (s'.tensor t')) n₀) {x y : Word a₂ b₂}
    (h₁ : x.braids = ((A₂.comp (Word.whiskerL Q₂ (A₁.comp (Word.whiskerL Q₁ A)))).comp ((Word.whiskerL Q₂ (Word.whiskerL Q₁ (icSrc (Word.whiskerL P u) v))).comp ((Word.whiskerL Q₂ ((Word.whiskerL Q₁ ((Word.assoc P s' t').comp D')).comp D₁)).comp D₂))).braids)
    (h₂ : ((A₂.comp (Word.whiskerL Q₂ (A₁.comp (Word.whiskerL Q₁ A)))).comp ((Word.whiskerL Q₂ (Word.whiskerL Q₁ (icTgt (Word.whiskerL P u) v))).comp ((Word.whiskerL Q₂ ((Word.whiskerL Q₁ ((Word.assoc P s' t').comp D')).comp D₁)).comp D₂))).braids = y.braids) :
    rebrConj x y (ctxIso (A₂.comp (Word.whiskerL Q₂ (A₁.comp (Word.whiskerL Q₁ A)))) (tlW Q₂ (tlW Q₁ (icW' (Word.whiskerL P u) v))) ((Word.whiskerL Q₂ ((Word.whiskerL Q₁ ((Word.assoc P s' t').comp D')).comp D₁)).comp D₂)) h₁ h₂ =
      rebrConj x y (ctxIso (A₂.comp (Word.whiskerL Q₂ (A₁.comp (Word.whiskerL Q₁ (A.comp (Word.assoc P s t)))))) (tlW Q₂ (tlW Q₁ (tlW P (icW' u v)))) ((Word.whiskerL Q₂ ((Word.whiskerL Q₁ D').comp D₁)).comp D₂))
        (h₁.trans (xcLD1_braids_ic_tl_d2_src u v Q₁ Q₂ P A₁ D₁ A₂ D₂ A D'))
        ((xcLD1_braids_ic_tl_d2_tgt u v Q₁ Q₂ P A₁ D₁ A₂ D₂ A D').symm.trans h₂) :=
  rebrConj_lift_tlW (P := Q₂) (A := A₂) (D := D₂)
    (H := xcLD1_ic_tl_d1 u v Q₁ P A₁ D₁ A D' (x := ((A₁.comp (Word.whiskerL Q₁ A)).comp ((Word.whiskerL Q₁ (icSrc (Word.whiskerL P u) v)).comp ((Word.whiskerL Q₁ ((Word.assoc P s' t').comp D')).comp D₁)))) (y := ((A₁.comp (Word.whiskerL Q₁ A)).comp ((Word.whiskerL Q₁ (icTgt (Word.whiskerL P u) v)).comp ((Word.whiskerL Q₁ ((Word.assoc P s' t').comp D')).comp D₁)))) (id rfl) (id rfl)) (h₁ := h₁) (h₂ := h₂)
    (h₁' := h₁.trans (xcLD1_braids_ic_tl_d2_src u v Q₁ Q₂ P A₁ D₁ A₂ D₂ A D'))
    (h₂' := (xcLD1_braids_ic_tl_d2_tgt u v Q₁ Q₂ P A₁ D₁ A₂ D₂ A D').symm.trans h₂)

/-- (IC-L) under 3 whiskers `U_Q ⊗ _` (lifted by `rebrConj_lift_tlW` of XiLiftTools). -/
theorem xcLD1_ic_tl_d3 (Q₁ Q₂ Q₃ P : Obj B) {m₀ n₀ a₁ a₂ a₃ b₁ b₂ b₃ : Obj B} (A₁ : Word a₁ (Q₁.tensor m₀)) (D₁ : Word (Q₁.tensor n₀) b₁) (A₂ : Word a₂ (Q₂.tensor a₁)) (D₂ : Word (Q₂.tensor b₁) b₂) (A₃ : Word a₃ (Q₃.tensor a₂)) (D₃ : Word (Q₃.tensor b₂) b₃)
    (A : Word m₀ ((P.tensor s).tensor t)) (D' : Word (P.tensor (s'.tensor t')) n₀) {x y : Word a₃ b₃}
    (h₁ : x.braids = ((A₃.comp (Word.whiskerL Q₃ (A₂.comp (Word.whiskerL Q₂ (A₁.comp (Word.whiskerL Q₁ A)))))).comp ((Word.whiskerL Q₃ (Word.whiskerL Q₂ (Word.whiskerL Q₁ (icSrc (Word.whiskerL P u) v)))).comp ((Word.whiskerL Q₃ ((Word.whiskerL Q₂ ((Word.whiskerL Q₁ ((Word.assoc P s' t').comp D')).comp D₁)).comp D₂)).comp D₃))).braids)
    (h₂ : ((A₃.comp (Word.whiskerL Q₃ (A₂.comp (Word.whiskerL Q₂ (A₁.comp (Word.whiskerL Q₁ A)))))).comp ((Word.whiskerL Q₃ (Word.whiskerL Q₂ (Word.whiskerL Q₁ (icTgt (Word.whiskerL P u) v)))).comp ((Word.whiskerL Q₃ ((Word.whiskerL Q₂ ((Word.whiskerL Q₁ ((Word.assoc P s' t').comp D')).comp D₁)).comp D₂)).comp D₃))).braids = y.braids) :
    rebrConj x y (ctxIso (A₃.comp (Word.whiskerL Q₃ (A₂.comp (Word.whiskerL Q₂ (A₁.comp (Word.whiskerL Q₁ A)))))) (tlW Q₃ (tlW Q₂ (tlW Q₁ (icW' (Word.whiskerL P u) v)))) ((Word.whiskerL Q₃ ((Word.whiskerL Q₂ ((Word.whiskerL Q₁ ((Word.assoc P s' t').comp D')).comp D₁)).comp D₂)).comp D₃)) h₁ h₂ =
      rebrConj x y (ctxIso (A₃.comp (Word.whiskerL Q₃ (A₂.comp (Word.whiskerL Q₂ (A₁.comp (Word.whiskerL Q₁ (A.comp (Word.assoc P s t)))))))) (tlW Q₃ (tlW Q₂ (tlW Q₁ (tlW P (icW' u v))))) ((Word.whiskerL Q₃ ((Word.whiskerL Q₂ ((Word.whiskerL Q₁ D').comp D₁)).comp D₂)).comp D₃))
        (h₁.trans (xcLD1_braids_ic_tl_d3_src u v Q₁ Q₂ Q₃ P A₁ D₁ A₂ D₂ A₃ D₃ A D'))
        ((xcLD1_braids_ic_tl_d3_tgt u v Q₁ Q₂ Q₃ P A₁ D₁ A₂ D₂ A₃ D₃ A D').symm.trans h₂) :=
  rebrConj_lift_tlW (P := Q₃) (A := A₃) (D := D₃)
    (H := xcLD1_ic_tl_d2 u v Q₁ Q₂ P A₁ D₁ A₂ D₂ A D' (x := ((A₂.comp (Word.whiskerL Q₂ (A₁.comp (Word.whiskerL Q₁ A)))).comp ((Word.whiskerL Q₂ (Word.whiskerL Q₁ (icSrc (Word.whiskerL P u) v))).comp ((Word.whiskerL Q₂ ((Word.whiskerL Q₁ ((Word.assoc P s' t').comp D')).comp D₁)).comp D₂)))) (y := ((A₂.comp (Word.whiskerL Q₂ (A₁.comp (Word.whiskerL Q₁ A)))).comp ((Word.whiskerL Q₂ (Word.whiskerL Q₁ (icTgt (Word.whiskerL P u) v))).comp ((Word.whiskerL Q₂ ((Word.whiskerL Q₁ ((Word.assoc P s' t').comp D')).comp D₁)).comp D₂)))) (id rfl) (id rfl)) (h₁ := h₁) (h₂ := h₂)
    (h₁' := h₁.trans (xcLD1_braids_ic_tl_d3_src u v Q₁ Q₂ Q₃ P A₁ D₁ A₂ D₂ A₃ D₃ A D'))
    (h₂' := (xcLD1_braids_ic_tl_d3_tgt u v Q₁ Q₂ Q₃ P A₁ D₁ A₂ D₂ A₃ D₃ A D').symm.trans h₂)

/-- (IC-L) under 4 whiskers `U_Q ⊗ _` (lifted by `rebrConj_lift_tlW` of XiLiftTools). -/
theorem xcLD1_ic_tl_d4 (Q₁ Q₂ Q₃ Q₄ P : Obj B) {m₀ n₀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : Obj B} (A₁ : Word a₁ (Q₁.tensor m₀)) (D₁ : Word (Q₁.tensor n₀) b₁) (A₂ : Word a₂ (Q₂.tensor a₁)) (D₂ : Word (Q₂.tensor b₁) b₂) (A₃ : Word a₃ (Q₃.tensor a₂)) (D₃ : Word (Q₃.tensor b₂) b₃) (A₄ : Word a₄ (Q₄.tensor a₃)) (D₄ : Word (Q₄.tensor b₃) b₄)
    (A : Word m₀ ((P.tensor s).tensor t)) (D' : Word (P.tensor (s'.tensor t')) n₀) {x y : Word a₄ b₄}
    (h₁ : x.braids = ((A₄.comp (Word.whiskerL Q₄ (A₃.comp (Word.whiskerL Q₃ (A₂.comp (Word.whiskerL Q₂ (A₁.comp (Word.whiskerL Q₁ A)))))))).comp ((Word.whiskerL Q₄ (Word.whiskerL Q₃ (Word.whiskerL Q₂ (Word.whiskerL Q₁ (icSrc (Word.whiskerL P u) v))))).comp ((Word.whiskerL Q₄ ((Word.whiskerL Q₃ ((Word.whiskerL Q₂ ((Word.whiskerL Q₁ ((Word.assoc P s' t').comp D')).comp D₁)).comp D₂)).comp D₃)).comp D₄))).braids)
    (h₂ : ((A₄.comp (Word.whiskerL Q₄ (A₃.comp (Word.whiskerL Q₃ (A₂.comp (Word.whiskerL Q₂ (A₁.comp (Word.whiskerL Q₁ A)))))))).comp ((Word.whiskerL Q₄ (Word.whiskerL Q₃ (Word.whiskerL Q₂ (Word.whiskerL Q₁ (icTgt (Word.whiskerL P u) v))))).comp ((Word.whiskerL Q₄ ((Word.whiskerL Q₃ ((Word.whiskerL Q₂ ((Word.whiskerL Q₁ ((Word.assoc P s' t').comp D')).comp D₁)).comp D₂)).comp D₃)).comp D₄))).braids = y.braids) :
    rebrConj x y (ctxIso (A₄.comp (Word.whiskerL Q₄ (A₃.comp (Word.whiskerL Q₃ (A₂.comp (Word.whiskerL Q₂ (A₁.comp (Word.whiskerL Q₁ A)))))))) (tlW Q₄ (tlW Q₃ (tlW Q₂ (tlW Q₁ (icW' (Word.whiskerL P u) v))))) ((Word.whiskerL Q₄ ((Word.whiskerL Q₃ ((Word.whiskerL Q₂ ((Word.whiskerL Q₁ ((Word.assoc P s' t').comp D')).comp D₁)).comp D₂)).comp D₃)).comp D₄)) h₁ h₂ =
      rebrConj x y (ctxIso (A₄.comp (Word.whiskerL Q₄ (A₃.comp (Word.whiskerL Q₃ (A₂.comp (Word.whiskerL Q₂ (A₁.comp (Word.whiskerL Q₁ (A.comp (Word.assoc P s t)))))))))) (tlW Q₄ (tlW Q₃ (tlW Q₂ (tlW Q₁ (tlW P (icW' u v)))))) ((Word.whiskerL Q₄ ((Word.whiskerL Q₃ ((Word.whiskerL Q₂ ((Word.whiskerL Q₁ D').comp D₁)).comp D₂)).comp D₃)).comp D₄))
        (h₁.trans (xcLD1_braids_ic_tl_d4_src u v Q₁ Q₂ Q₃ Q₄ P A₁ D₁ A₂ D₂ A₃ D₃ A₄ D₄ A D'))
        ((xcLD1_braids_ic_tl_d4_tgt u v Q₁ Q₂ Q₃ Q₄ P A₁ D₁ A₂ D₂ A₃ D₃ A₄ D₄ A D').symm.trans h₂) :=
  rebrConj_lift_tlW (P := Q₄) (A := A₄) (D := D₄)
    (H := xcLD1_ic_tl_d3 u v Q₁ Q₂ Q₃ P A₁ D₁ A₂ D₂ A₃ D₃ A D' (x := ((A₃.comp (Word.whiskerL Q₃ (A₂.comp (Word.whiskerL Q₂ (A₁.comp (Word.whiskerL Q₁ A)))))).comp ((Word.whiskerL Q₃ (Word.whiskerL Q₂ (Word.whiskerL Q₁ (icSrc (Word.whiskerL P u) v)))).comp ((Word.whiskerL Q₃ ((Word.whiskerL Q₂ ((Word.whiskerL Q₁ ((Word.assoc P s' t').comp D')).comp D₁)).comp D₂)).comp D₃)))) (y := ((A₃.comp (Word.whiskerL Q₃ (A₂.comp (Word.whiskerL Q₂ (A₁.comp (Word.whiskerL Q₁ A)))))).comp ((Word.whiskerL Q₃ (Word.whiskerL Q₂ (Word.whiskerL Q₁ (icTgt (Word.whiskerL P u) v)))).comp ((Word.whiskerL Q₃ ((Word.whiskerL Q₂ ((Word.whiskerL Q₁ ((Word.assoc P s' t').comp D')).comp D₁)).comp D₂)).comp D₃)))) (id rfl) (id rfl)) (h₁ := h₁) (h₂ := h₂)
    (h₁' := h₁.trans (xcLD1_braids_ic_tl_d4_src u v Q₁ Q₂ Q₃ Q₄ P A₁ D₁ A₂ D₂ A₃ D₃ A₄ D₄ A D'))
    (h₂' := (xcLD1_braids_ic_tl_d4_tgt u v Q₁ Q₂ Q₃ Q₄ P A₁ D₁ A₂ D₂ A₃ D₃ A₄ D₄ A D').symm.trans h₂)

end IcLiftNest

end TwoDualizableData
end Cattrace
