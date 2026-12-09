import Cattrace.Bicategory.Monoidal.SlotUnitForms.MergeAssoc

/-!
# Stacked merge associativity (L2(T)): the braided axiom (1,3) stacked over `Tw`

The stacked twin of `mergeTop_assoc` (part `MergeAssoc`), for the stacked merges of `Jump` with a stacking word
`Tw : Obj B` above the strands: `mergeBlockUnder₂ z₁ z₂ u t r Tw` (the stacked block merge, `R₁(Z, u⊗t, r)⁻¹ ⊗ U_Tw` in its
context, the twin of `mergeBlockTop₂`) and `mergeUnder_assoc`: `mergeUnder₂ t r Tw` under `u` then `mergeUnder₃` equals
`mergeUnder₂ u t (r ⊗ Tw)` then `mergeBlockUnder₂`, up to the associator. In `xiRT` of L1''(T) it applies at
`(u, t, r, Tw) = (v₁, v₂, w₄, T)` under `tlComp₂₁ w₁`.

**Method.** The normal forms of the stacked merges (`mergeUnder₂_rebrConjT`, `mergeUnder₃_rebrConj`,
`mergeBlockUnder₂_rebrConj`, `tlComp₂₁_mergeUnder₂_rebrConj`: each a hexagon `⊗ U_Tw` in a word context, framed by
bookkeeping), the axiom `shuffle_rebrConj Z u t r` stacked over `Tw` (`trW`), whiskered to the source and the target of the
merges, inverted; the merges put `⊗ U_Tw` innermost (`tlW u (trW η Tw)`, `trW η (r ⊗ Tw)`) while the whiskered axiom has it
outermost (`trW (tlW u η) Tw`, `trW (trW η r) Tw`), so two atoms are reassociated by `rebrConj_tl_tr_swap` and
`rebrConj_tr_tr_assoc`: the naturality squares `sq_tl_tr`, `sq_tr_tr` of the associator in a 2-cell (`assocNat_natural`,
with the unit constraint `tensorIdRight_natural`), packaged as "the transport of the atom in context is unchanged". The
rest is the algebra of `MergeAssoc`.

**Sorries.** None here; `#print axioms mergeUnder_assoc` shows `sorryAx` inherited through `rebr` from `Cell.eval_unique` and
`threeFoldBraid_quasistrictBookkeeping` only (the Words coherence nodes), as for `mergeTop_assoc`.
-/

set_option linter.unusedSectionVars false

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section Stacked

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- Right whiskering distributes over composition, typed on words. -/
theorem trW_trans {s t : Obj B} {w₁ w₂ w₃ : Word s t} (α : w₁.eval ≅ w₂.eval) (β : w₂.eval ≅ w₃.eval) (Q : Obj B) :
    trW (α ≪≫ β) Q = trW α Q ≪≫ trW β Q :=
  Iso.ext (trIso_trans_hom α β Q.eval)

/-- Right whiskering (post-composition) distributes over composition, typed on words. -/
theorem wrIso_trans {s t r : Obj B} {w₁ w₂ w₃ : Word s t} (α : w₁.eval ≅ w₂.eval) (β : w₂.eval ≅ w₃.eval) (u : Word t r) :
    wrIso (α ≪≫ β) u = wrIso α u ≪≫ wrIso β u :=
  Iso.ext (comp_whiskerRight _ _ _)

section Swap

variable {m n : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval)

/-- The naturality of the associator at `(U_P, η, U_Q)`. -/
theorem sq_tl_tr (P Q : Obj B) :
    (trIso (tlIso P.eval η) Q.eval).hom ▷ assoc P.eval n.eval Q.eval =
      (assocNat (𝟙 P.eval) ws.eval (𝟙 Q.eval)).hom ≫ assoc P.eval m.eval Q.eval ◁ (tlIso P.eval (trIso η Q.eval)).hom ≫
        (assocNat (𝟙 P.eval) wt.eval (𝟙 Q.eval)).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact assocNat_natural (𝟙 (𝟙 P.eval)) η.hom (𝟙 (𝟙 Q.eval))

/-- The naturality of the associator at `(η, U_R, U_Q)`, with the unit constraint `U_R ⊗ U_Q ≅ U_{R ⊗ Q}`. -/
theorem sq_tr_tr (R Q : Obj B) :
    (trIso (trIso η R.eval) Q.eval).hom ▷ assoc n.eval R.eval Q.eval =
      (assocNat ws.eval (𝟙 R.eval) (𝟙 Q.eval)).hom ≫
        assoc m.eval R.eval Q.eval ◁ (tensorIdRight ws.eval R.eval Q.eval).hom ≫
        assoc m.eval R.eval Q.eval ◁ (trIso η (R.eval ⊗ Q.eval)).hom ≫
        assoc m.eval R.eval Q.eval ◁ (tensorIdRight wt.eval R.eval Q.eval).inv ≫
        (assocNat wt.eval (𝟙 R.eval) (𝟙 Q.eval)).inv := by
  have h2 : (tensorFun B).map₂ (a := (m.eval, R.eval ⊗ Q.eval)) (b := (n.eval, R.eval ⊗ Q.eval))
      (η.hom ×ₘ 𝟙 (𝟙 R.eval ⊗ₘ 𝟙 Q.eval)) =
      (tensorIdRight ws.eval R.eval Q.eval).hom ≫ (trIso η (R.eval ⊗ Q.eval)).hom ≫
        (tensorIdRight wt.eval R.eval Q.eval).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]; exact tensorIdRight_natural η.hom R.eval Q.eval
  have hid : (tensorFun B).map₂ (𝟙 (𝟙 R.eval) ×ₘ 𝟙 (𝟙 Q.eval)) = 𝟙 (𝟙 R.eval ⊗ₘ 𝟙 Q.eval) := by
    simp only [← prod_id]; exact (tensorFun B).map₂_id _
  have h1 := assocNat_natural η.hom (𝟙 (𝟙 R.eval)) (𝟙 (𝟙 Q.eval))
  rw [hid, h2] at h1
  simp only [← Category.assoc]
  rw [Iso.eq_comp_inv]
  exact h1.trans (by simp only [whiskerLeft_comp, Category.assoc])

theorem braids_swap_tl_tr {P Q a b : Obj B} (A : Word a ((P.tensor m).tensor Q)) (w : Word m n)
    (D' : Word (P.tensor (n.tensor Q)) b) :
    (A.comp ((Word.whiskerR (Word.whiskerL P w) Q).comp ((Word.assoc P n Q).comp D'))).braids =
      ((A.comp (Word.assoc P m Q)).comp ((Word.whiskerL P (Word.whiskerR w Q)).comp D')).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_nil, List.nil_append]

theorem braids_assoc_tr_tr {R Q a b : Obj B} (A : Word a ((m.tensor R).tensor Q)) (w : Word m n)
    (D' : Word (n.tensor (R.tensor Q)) b) :
    (A.comp ((Word.whiskerR (Word.whiskerR w R) Q).comp ((Word.assoc n R Q).comp D'))).braids =
      ((A.comp (Word.assoc m R Q)).comp ((Word.whiskerR w (R.tensor Q)).comp D')).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_nil, List.nil_append]

/-- (C7) `(U_P ⊗ η) ⊗ U_Q` in a context is `U_P ⊗ (η ⊗ U_Q)` in the context moved across the associator. -/
theorem rebrConj_tl_tr_swap (P Q : Obj B) {a b : Obj B} (A : Word a ((P.tensor m).tensor Q)) (D' : Word (P.tensor (n.tensor Q)) b)
    {x y : Word a b} (h₁ : x.braids = (A.comp ((Word.whiskerR (Word.whiskerL P ws) Q).comp ((Word.assoc P n Q).comp D'))).braids)
    (h₂ : (A.comp ((Word.whiskerR (Word.whiskerL P wt) Q).comp ((Word.assoc P n Q).comp D'))).braids = y.braids) :
    rebrConj x y (ctxIso A (trW (tlW P η) Q) ((Word.assoc P n Q).comp D')) h₁ h₂ =
      rebrConj x y (ctxIso (A.comp (Word.assoc P m Q)) (tlW P (trW η Q)) D') (h₁.trans (braids_swap_tl_tr A ws D'))
        ((braids_swap_tl_tr A wt D').symm.trans h₂) := by
  refine rebrConj_congr_of_iso _ _ (braids_swap_tl_tr A ws D') (braids_swap_tl_tr A wt D').symm ?_ h₁ h₂
  rw [rebr_eq_cell (Cell.trans (Cell.compL A (Cell.symm (Cell.compAssoc (Word.whiskerR (Word.whiskerL P ws) Q) (Word.assoc P n Q) D')))
      (Cell.trans (Cell.compL A (Cell.compR (Cell.assocNatM P ws Q) D'))
        (Cell.trans (Cell.compL A (Cell.compAssoc (Word.assoc P m Q) (Word.whiskerL P (Word.whiskerR ws Q)) D'))
          (Cell.symm (Cell.compAssoc A (Word.assoc P m Q) _))))),
    rebr_eq_cell (Cell.symm (Cell.trans (Cell.compL A (Cell.symm (Cell.compAssoc (Word.whiskerR (Word.whiskerL P wt) Q) (Word.assoc P n Q) D')))
      (Cell.trans (Cell.compL A (Cell.compR (Cell.assocNatM P wt Q) D'))
        (Cell.trans (Cell.compL A (Cell.compAssoc (Word.assoc P m Q) (Word.whiskerL P (Word.whiskerR wt Q)) D'))
          (Cell.symm (Cell.compAssoc A (Word.assoc P m Q) _))))))]
  ext
  dsimp only [Cell.eval, ctxIso, Word.eval, whiskerLeftIso, whiskerRightIso, Iso.trans, Iso.symm, Iso.refl]
  erw [Bicategory.whiskerRight_comp, sq_tl_tr η P Q]
  bicategory

/-- (C8) `(η ⊗ U_R) ⊗ U_Q` in a context is `η ⊗ U_{R ⊗ Q}` in the context moved across the associator. -/
theorem rebrConj_tr_tr_assoc (R Q : Obj B) {a b : Obj B} (A : Word a ((m.tensor R).tensor Q)) (D' : Word (n.tensor (R.tensor Q)) b)
    {x y : Word a b} (h₁ : x.braids = (A.comp ((Word.whiskerR (Word.whiskerR ws R) Q).comp ((Word.assoc n R Q).comp D'))).braids)
    (h₂ : (A.comp ((Word.whiskerR (Word.whiskerR wt R) Q).comp ((Word.assoc n R Q).comp D'))).braids = y.braids) :
    rebrConj x y (ctxIso A (trW (trW η R) Q) ((Word.assoc n R Q).comp D')) h₁ h₂ =
      rebrConj x y (ctxIso (A.comp (Word.assoc m R Q)) (trW η (R.tensor Q)) D') (h₁.trans (braids_assoc_tr_tr A ws D'))
        ((braids_assoc_tr_tr A wt D').symm.trans h₂) := by
  refine rebrConj_congr_of_iso _ _ (braids_assoc_tr_tr A ws D') (braids_assoc_tr_tr A wt D').symm ?_ h₁ h₂
  rw [rebr_eq_cell (Cell.trans (Cell.compL A (Cell.symm (Cell.compAssoc (Word.whiskerR (Word.whiskerR ws R) Q) (Word.assoc n R Q) D')))
      (Cell.trans (Cell.compL A (Cell.compR (Cell.assocNatL ws R Q) D'))
        (Cell.trans (Cell.compL A (Cell.compAssoc (Word.assoc m R Q) (Word.whiskerR ws (R.tensor Q)) D'))
          (Cell.symm (Cell.compAssoc A (Word.assoc m R Q) _))))),
    rebr_eq_cell (Cell.symm (Cell.trans (Cell.compL A (Cell.symm (Cell.compAssoc (Word.whiskerR (Word.whiskerR wt R) Q) (Word.assoc n R Q) D')))
      (Cell.trans (Cell.compL A (Cell.compR (Cell.assocNatL wt R Q) D'))
        (Cell.trans (Cell.compL A (Cell.compAssoc (Word.assoc m R Q) (Word.whiskerR wt (R.tensor Q)) D'))
          (Cell.symm (Cell.compAssoc A (Word.assoc m R Q) _))))))]
  ext
  dsimp only [Cell.eval, ctxIso, Word.eval, whiskerLeftIso, whiskerRightIso, Iso.trans, Iso.symm, Iso.refl, tensorIsoR]
  erw [Bicategory.whiskerRight_comp, sq_tr_tr η R Q]
  bicategory

end Swap

end Stacked

section StackedMerges

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStruct B]

/-- The stacked block merge (the stacked twin of `mergeBlockTop₂`): the stacked block crossing `⟦Z ▷ (u t)⟧ ⊗ U_{r ⊗ T}`
followed by the crossing `⟦Z ▷ r⟧ ⊗ U_T` under `u, t`, rebracketed to the split stacked block of three, then
`R₁(Z, u⊗t, r)⁻¹ ⊗ U_T` in its context, then the rebracketing to `⟦Z ▷ (u t r)⟧ ⊗ U_T` (`b_{(U_Z, a•_{u,t,r})} ⊗ U_T`
inside the `rebr`). The stacking is a coherence word `Tw : Obj B`, as in `mergeUnder₂`. -/
noncomputable def mergeBlockUnder₂ (z₁ z₂ u t r : B) (Tw : Obj B) :
    crossBlock₂T z₁ z₂ u t (r ⊗ Tw.eval) ≫ (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ crossUnder z₁ z₂ r Tw.eval)) ≅ crossBlock₃T z₁ z₂ u t r Tw.eval :=
  rebr (.comp (wBlock₂T (.atom z₁) (.atom z₂) (.atom u) (.atom t) ((Obj.atom r).tensor Tw)
          (.braid ((Obj.atom z₁).tensor (.atom z₂)) ((Obj.atom u).tensor (.atom t))))
        (.whiskerL (.atom u) (.whiskerL (.atom t) (wCrossUnder (.atom z₁) (.atom z₂) (.atom r) Tw))))
      (.comp (.comp (.comp (.whiskerL (.atom z₁) (.whiskerL (.atom z₂) (.comp (.whiskerL (.atom u) (.assocInv (.atom t) (.atom r) Tw))
              (.comp (.assocInv (.atom u) ((Obj.atom t).tensor (.atom r)) Tw) (.whiskerR (.assocInv (.atom u) (.atom t) (.atom r)) Tw)))))
            (.assocInv (.atom z₁) (.atom z₂) ((((Obj.atom u).tensor (.atom t)).tensor (.atom r)).tensor Tw)))
          (.assocInv ((Obj.atom z₁).tensor (.atom z₂)) (((Obj.atom u).tensor (.atom t)).tensor (.atom r)) Tw))
        (.comp (.whiskerR (wHexR ((Obj.atom z₁).tensor (.atom z₂)) ((Obj.atom u).tensor (.atom t)) (.atom r)) Tw)
          (.comp (.assoc (((Obj.atom u).tensor (.atom t)).tensor (.atom r)) ((Obj.atom z₁).tensor (.atom z₂)) Tw)
            (.comp (.assoc ((Obj.atom u).tensor (.atom t)) (.atom r) (((Obj.atom z₁).tensor (.atom z₂)).tensor Tw))
              (.comp (.assoc (.atom u) (.atom t) ((Obj.atom r).tensor (((Obj.atom z₁).tensor (.atom z₂)).tensor Tw)))
                (.whiskerL (.atom u) (.whiskerL (.atom t) (.whiskerL (.atom r) (.assoc (.atom z₁) (.atom z₂) Tw))))))))) ≪≫
    whiskerLeftIso (((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ ((𝟙 u ⊗ₘ assocInv t r Tw.eval) ≫ (assocInv u (t ⊗ r) Tw.eval ≫ (assocInv u t r ⊗ₘ 𝟙 Tw.eval))))) ≫
        assocInv z₁ z₂ (((u ⊗ t) ⊗ r) ⊗ Tw.eval)) ≫ assocInv (z₁ ⊗ z₂) ((u ⊗ t) ⊗ r) Tw.eval)
      (whiskerRightIso (trWhisk (hexRVar₁ (z₁ ⊗ z₂) (u ⊗ t) r).symm Tw.eval)
        (assoc ((u ⊗ t) ⊗ r) (z₁ ⊗ z₂) Tw.eval ≫ (assoc (u ⊗ t) r ((z₁ ⊗ z₂) ⊗ Tw.eval) ≫
          (assoc u t (r ⊗ ((z₁ ⊗ z₂) ⊗ Tw.eval)) ≫ (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ (𝟙 r ⊗ₘ assoc z₁ z₂ Tw.eval))))))) ≪≫
    rebr (.comp (.comp (.comp (.whiskerL (.atom z₁) (.whiskerL (.atom z₂) (.comp (.whiskerL (.atom u) (.assocInv (.atom t) (.atom r) Tw))
              (.comp (.assocInv (.atom u) ((Obj.atom t).tensor (.atom r)) Tw) (.whiskerR (.assocInv (.atom u) (.atom t) (.atom r)) Tw)))))
            (.assocInv (.atom z₁) (.atom z₂) ((((Obj.atom u).tensor (.atom t)).tensor (.atom r)).tensor Tw)))
          (.assocInv ((Obj.atom z₁).tensor (.atom z₂)) (((Obj.atom u).tensor (.atom t)).tensor (.atom r)) Tw))
        (.comp (.whiskerR (.braid ((Obj.atom z₁).tensor (.atom z₂)) (((Obj.atom u).tensor (.atom t)).tensor (.atom r))) Tw)
          (.comp (.assoc (((Obj.atom u).tensor (.atom t)).tensor (.atom r)) ((Obj.atom z₁).tensor (.atom z₂)) Tw)
            (.comp (.assoc ((Obj.atom u).tensor (.atom t)) (.atom r) (((Obj.atom z₁).tensor (.atom z₂)).tensor Tw))
              (.comp (.assoc (.atom u) (.atom t) ((Obj.atom r).tensor (((Obj.atom z₁).tensor (.atom z₂)).tensor Tw)))
                (.whiskerL (.atom u) (.whiskerL (.atom t) (.whiskerL (.atom r) (.assoc (.atom z₁) (.atom z₂) Tw)))))))))
      (wBlock₃T (.atom z₁) (.atom z₂) (.atom u) (.atom t) (.atom r) Tw
        (.braid ((Obj.atom z₁).tensor (.atom z₂)) ((Obj.atom u).tensor ((Obj.atom t).tensor (.atom r)))))

section NormalForms

variable (z₁ z₂ u t r : B)

/-- Stacked merge (Jumps 18 / slot step 18): `mergeUnder₂ … Tw` is `(hexR Z u t)⁻¹ ⊗ U_Tw` in its context (any stacking). -/
theorem mergeUnder₂_rebrConjT (Tw : Obj B) :
    mergeUnder₂ z₁ z₂ u t Tw =
      rebrConj (.comp (wCrossUnder (.atom z₁) (.atom z₂) (.atom u) ((Obj.atom t).tensor Tw))
          (.whiskerL (.atom u) (wCrossUnder (.atom z₁) (.atom z₂) (.atom t) Tw)))
        ((((Word.whiskerL (.atom z₁) (Word.whiskerL (.atom z₂) (Word.assocInv (.atom u) (.atom t) Tw))).comp
            (Word.assocInv (.atom z₁) (.atom z₂) (((Obj.atom u).tensor (.atom t)).tensor Tw))).comp (Word.assocInv (oZ z₁ z₂) ((Obj.atom u).tensor (.atom t)) Tw)).comp
          ((Word.whiskerR (Word.braid (oZ z₁ z₂) ((Obj.atom u).tensor (.atom t))) Tw).comp
            ((Word.assoc ((Obj.atom u).tensor (.atom t)) (oZ z₁ z₂) Tw).comp ((Word.assoc (.atom u) (.atom t) ((oZ z₁ z₂).tensor Tw)).comp
              (Word.whiskerL (.atom u) (Word.whiskerL (.atom t) (Word.assoc (.atom z₁) (.atom z₂) Tw)))))))
        (ctxIso ((((Word.whiskerL (.atom z₁) (Word.whiskerL (.atom z₂) (Word.assocInv (.atom u) (.atom t) Tw))).comp
              (Word.assocInv (.atom z₁) (.atom z₂) (((Obj.atom u).tensor (.atom t)).tensor Tw))).comp (Word.assocInv (oZ z₁ z₂) ((Obj.atom u).tensor (.atom t)) Tw)).comp
            (Word.whiskerR (Word.assocInv (oZ z₁ z₂) (.atom u) (.atom t)) Tw))
          (trW (hexW (oZ z₁ z₂) (.atom u) (.atom t)).symm Tw)
          ((Word.whiskerR (Word.assocInv (.atom u) (.atom t) (oZ z₁ z₂)) Tw).comp
            ((Word.assoc ((Obj.atom u).tensor (.atom t)) (oZ z₁ z₂) Tw).comp ((Word.assoc (.atom u) (.atom t) ((oZ z₁ z₂).tensor Tw)).comp
              (Word.whiskerL (.atom u) (Word.whiskerL (.atom t) (Word.assoc (.atom z₁) (.atom z₂) Tw))))))) := by
  rw [mergeUnder₂]
  show rebr _ _ _ ≪≫ ctxIso (((Word.whiskerL (.atom z₁) (Word.whiskerL (.atom z₂) (Word.assocInv (.atom u) (.atom t) Tw))).comp
      (Word.assocInv (.atom z₁) (.atom z₂) (((Obj.atom u).tensor (.atom t)).tensor Tw))).comp (Word.assocInv (oZ z₁ z₂) ((Obj.atom u).tensor (.atom t)) Tw))
    (trW (hexRVar₁W (oZ z₁ z₂) (.atom u) (.atom t)).symm Tw)
    ((Word.assoc ((Obj.atom u).tensor (.atom t)) (oZ z₁ z₂) Tw).comp ((Word.assoc (.atom u) (.atom t) ((oZ z₁ z₂).tensor Tw)).comp
      (Word.whiskerL (.atom u) (Word.whiskerL (.atom t) (Word.assoc (.atom z₁) (.atom z₂) Tw))))) = _
  rw [hexRVar₁W_symm_rebrConj, rebrConj_trW, ctxIso_rebrConj]; erw [rebr_trans_rebrConj]
  rw [trW_ctx_eq, ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]

/-- Jumps 19, stacked: `mergeUnder₃ … Tw` is `(hexR Z u (t ⊗ r))⁻¹ ⊗ U_Tw` in its context. -/
theorem mergeUnder₃_rebrConj (Tw : Obj B) :
    mergeUnder₃ z₁ z₂ u t r Tw =
      rebrConj (.comp (wCrossUnder (.atom z₁) (.atom z₂) (.atom u) ((Obj.atom t).tensor ((Obj.atom r).tensor Tw)))
          (.whiskerL (.atom u) (wBlock₂T (.atom z₁) (.atom z₂) (.atom t) (.atom r) Tw (.braid (oZ z₁ z₂) ((Obj.atom t).tensor (.atom r))))))
        (wBlock₃T (.atom z₁) (.atom z₂) (.atom u) (.atom t) (.atom r) Tw (.braid (oZ z₁ z₂) ((Obj.atom u).tensor ((Obj.atom t).tensor (.atom r)))))
        (ctxIso ((((Word.whiskerL (.atom z₁) (Word.whiskerL (.atom z₂) ((Word.whiskerL (.atom u) (Word.assocInv (.atom t) (.atom r) Tw)).comp (Word.assocInv (.atom u) ((Obj.atom t).tensor (.atom r)) Tw)))).comp (Word.assocInv (.atom z₁) (.atom z₂) (((Obj.atom u).tensor ((Obj.atom t).tensor (.atom r))).tensor Tw))).comp (Word.assocInv (oZ z₁ z₂) ((Obj.atom u).tensor ((Obj.atom t).tensor (.atom r))) Tw)).comp (Word.whiskerR (Word.assocInv (oZ z₁ z₂) (.atom u) ((Obj.atom t).tensor (.atom r))) Tw))
          (trW (hexW (oZ z₁ z₂) (.atom u) ((Obj.atom t).tensor (.atom r))).symm Tw)
          ((Word.whiskerR (Word.assocInv (.atom u) ((Obj.atom t).tensor (.atom r)) (oZ z₁ z₂)) Tw).comp ((Word.assoc ((Obj.atom u).tensor ((Obj.atom t).tensor (.atom r))) (oZ z₁ z₂) Tw).comp ((Word.assoc (.atom u) ((Obj.atom t).tensor (.atom r)) ((oZ z₁ z₂).tensor Tw)).comp (Word.whiskerL (.atom u) ((Word.assoc (.atom t) (.atom r) ((oZ z₁ z₂).tensor Tw)).comp (Word.whiskerL (.atom t) (Word.whiskerL (.atom r) (Word.assoc (.atom z₁) (.atom z₂) Tw))))))))) := by
  rw [mergeUnder₃]
  show rebr _ _ _ ≪≫ ctxIso (((Word.whiskerL (.atom z₁) (Word.whiskerL (.atom z₂) ((Word.whiskerL (.atom u) (Word.assocInv (.atom t) (.atom r) Tw)).comp (Word.assocInv (.atom u) ((Obj.atom t).tensor (.atom r)) Tw)))).comp (Word.assocInv (.atom z₁) (.atom z₂) (((Obj.atom u).tensor ((Obj.atom t).tensor (.atom r))).tensor Tw))).comp (Word.assocInv (oZ z₁ z₂) ((Obj.atom u).tensor ((Obj.atom t).tensor (.atom r))) Tw)) (trW (hexRVar₁W (oZ z₁ z₂) (.atom u) ((Obj.atom t).tensor (.atom r))).symm Tw) ((Word.assoc ((Obj.atom u).tensor ((Obj.atom t).tensor (.atom r))) (oZ z₁ z₂) Tw).comp ((Word.assoc (.atom u) ((Obj.atom t).tensor (.atom r)) ((oZ z₁ z₂).tensor Tw)).comp (Word.whiskerL (.atom u) ((Word.assoc (.atom t) (.atom r) ((oZ z₁ z₂).tensor Tw)).comp (Word.whiskerL (.atom t) (Word.whiskerL (.atom r) (Word.assoc (.atom z₁) (.atom z₂) Tw))))))) = _
  rw [hexRVar₁W_symm_rebrConj, rebrConj_trW, ctxIso_rebrConj]; erw [rebr_trans_rebrConj]
  rw [trW_ctx_eq, ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]

/-- The stacked block merge is `(hexR Z (u ⊗ t) r)⁻¹ ⊗ U_Tw` in its context. -/
theorem mergeBlockUnder₂_rebrConj (Tw : Obj B) :
    mergeBlockUnder₂ z₁ z₂ u t r Tw =
      rebrConj (.comp (wBlock₂T (.atom z₁) (.atom z₂) (.atom u) (.atom t) ((Obj.atom r).tensor Tw) (.braid (oZ z₁ z₂) ((Obj.atom u).tensor (.atom t))))
          (.whiskerL (.atom u) (.whiskerL (.atom t) (wCrossUnder (.atom z₁) (.atom z₂) (.atom r) Tw))))
        (wBlock₃T (.atom z₁) (.atom z₂) (.atom u) (.atom t) (.atom r) Tw (.braid (oZ z₁ z₂) ((Obj.atom u).tensor ((Obj.atom t).tensor (.atom r)))))
        (ctxIso ((((Word.whiskerL (.atom z₁) (Word.whiskerL (.atom z₂) ((Word.whiskerL (.atom u) (Word.assocInv (.atom t) (.atom r) Tw)).comp ((Word.assocInv (.atom u) ((Obj.atom t).tensor (.atom r)) Tw).comp (Word.whiskerR (Word.assocInv (.atom u) (.atom t) (.atom r)) Tw))))).comp (Word.assocInv (.atom z₁) (.atom z₂) ((((Obj.atom u).tensor (.atom t)).tensor (.atom r)).tensor Tw))).comp (Word.assocInv (oZ z₁ z₂) (((Obj.atom u).tensor (.atom t)).tensor (.atom r)) Tw)).comp (Word.whiskerR (Word.assocInv (oZ z₁ z₂) ((Obj.atom u).tensor (.atom t)) (.atom r)) Tw))
          (trW (hexW (oZ z₁ z₂) ((Obj.atom u).tensor (.atom t)) (.atom r)).symm Tw)
          ((Word.whiskerR (Word.assocInv ((Obj.atom u).tensor (.atom t)) (.atom r) (oZ z₁ z₂)) Tw).comp ((Word.assoc (((Obj.atom u).tensor (.atom t)).tensor (.atom r)) (oZ z₁ z₂) Tw).comp ((Word.assoc ((Obj.atom u).tensor (.atom t)) (.atom r) ((oZ z₁ z₂).tensor Tw)).comp ((Word.assoc (.atom u) (.atom t) ((Obj.atom r).tensor ((oZ z₁ z₂).tensor Tw))).comp (Word.whiskerL (.atom u) (Word.whiskerL (.atom t) (Word.whiskerL (.atom r) (Word.assoc (.atom z₁) (.atom z₂) Tw))))))))) := by
  rw [mergeBlockUnder₂]
  show rebr _ _ _ ≪≫ (ctxIso (((Word.whiskerL (.atom z₁) (Word.whiskerL (.atom z₂) ((Word.whiskerL (.atom u) (Word.assocInv (.atom t) (.atom r) Tw)).comp ((Word.assocInv (.atom u) ((Obj.atom t).tensor (.atom r)) Tw).comp (Word.whiskerR (Word.assocInv (.atom u) (.atom t) (.atom r)) Tw))))).comp (Word.assocInv (.atom z₁) (.atom z₂) ((((Obj.atom u).tensor (.atom t)).tensor (.atom r)).tensor Tw))).comp (Word.assocInv (oZ z₁ z₂) (((Obj.atom u).tensor (.atom t)).tensor (.atom r)) Tw)) (trW (hexRVar₁W (oZ z₁ z₂) ((Obj.atom u).tensor (.atom t)) (.atom r)).symm Tw) ((Word.assoc (((Obj.atom u).tensor (.atom t)).tensor (.atom r)) (oZ z₁ z₂) Tw).comp ((Word.assoc ((Obj.atom u).tensor (.atom t)) (.atom r) ((oZ z₁ z₂).tensor Tw)).comp ((Word.assoc (.atom u) (.atom t) ((Obj.atom r).tensor ((oZ z₁ z₂).tensor Tw))).comp (Word.whiskerL (.atom u) (Word.whiskerL (.atom t) (Word.whiskerL (.atom r) (Word.assoc (.atom z₁) (.atom z₂) Tw))))))) ≪≫ rebr _ _ _) = _
  rw [hexRVar₁W_symm_rebrConj, rebrConj_trW, ctxIso_rebrConj]; erw [rebrConj_trans_rebr, rebr_trans_rebrConj]
  rw [trW_ctx_eq, ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]

/-- `tlComp₂₁ u (mergeUnder₂ z₁ z₂ t r Tw)`: `U_u ⊗ ((hexR Z t r)⁻¹ ⊗ U_Tw)` in its context. -/
theorem tlComp₂₁_mergeUnder₂_rebrConj (Tw : Obj B) :
    tlComp₂₁ u (mergeUnder₂ z₁ z₂ t r Tw) =
      rebrConj (.comp (.whiskerL (.atom u) (wCrossUnder (.atom z₁) (.atom z₂) (.atom t) ((Obj.atom r).tensor Tw))) (.whiskerL (.atom u) (.whiskerL (.atom t) (wCrossUnder (.atom z₁) (.atom z₂) (.atom r) Tw))))
        (.whiskerL (.atom u) ((((Word.whiskerL (.atom z₁) (Word.whiskerL (.atom z₂) (Word.assocInv (.atom t) (.atom r) Tw))).comp (Word.assocInv (.atom z₁) (.atom z₂) (((Obj.atom t).tensor (.atom r)).tensor Tw))).comp (Word.assocInv (oZ z₁ z₂) ((Obj.atom t).tensor (.atom r)) Tw)).comp ((Word.whiskerR (Word.braid (oZ z₁ z₂) ((Obj.atom t).tensor (.atom r))) Tw).comp ((Word.assoc ((Obj.atom t).tensor (.atom r)) (oZ z₁ z₂) Tw).comp ((Word.assoc (.atom t) (.atom r) ((oZ z₁ z₂).tensor Tw)).comp (Word.whiskerL (.atom t) (Word.whiskerL (.atom r) (Word.assoc (.atom z₁) (.atom z₂) Tw))))))))
        (ctxIso (Word.whiskerL (.atom u) ((((Word.whiskerL (.atom z₁) (Word.whiskerL (.atom z₂) (Word.assocInv (.atom t) (.atom r) Tw))).comp (Word.assocInv (.atom z₁) (.atom z₂) (((Obj.atom t).tensor (.atom r)).tensor Tw))).comp (Word.assocInv (oZ z₁ z₂) ((Obj.atom t).tensor (.atom r)) Tw)).comp (Word.whiskerR (Word.assocInv (oZ z₁ z₂) (.atom t) (.atom r)) Tw))) (tlW (.atom u) (trW (hexW (oZ z₁ z₂) (.atom t) (.atom r)).symm Tw)) (Word.whiskerL (.atom u) ((Word.whiskerR (Word.assocInv (.atom t) (.atom r) (oZ z₁ z₂)) Tw).comp ((Word.assoc ((Obj.atom t).tensor (.atom r)) (oZ z₁ z₂) Tw).comp ((Word.assoc (.atom t) (.atom r) ((oZ z₁ z₂).tensor Tw)).comp (Word.whiskerL (.atom t) (Word.whiskerL (.atom r) (Word.assoc (.atom z₁) (.atom z₂) Tw)))))))) := by
  have e : tensorLeftComp u (crossUnder z₁ z₂ t (r ⊗ Tw.eval)) (𝟙 t ⊗ₘ crossUnder z₁ z₂ r Tw.eval) =
      rebr (.comp (.whiskerL (.atom u) (wCrossUnder (.atom z₁) (.atom z₂) (.atom t) ((Obj.atom r).tensor Tw))) (.whiskerL (.atom u) (.whiskerL (.atom t) (wCrossUnder (.atom z₁) (.atom z₂) (.atom r) Tw))))
        (.whiskerL (.atom u) (.comp (wCrossUnder (.atom z₁) (.atom z₂) (.atom t) ((Obj.atom r).tensor Tw)) (.whiskerL (.atom t) (wCrossUnder (.atom z₁) (.atom z₂) (.atom r) Tw)))) (id rfl) :=
    (rebr_eq_cell (Cell.whiskerLComp (.atom u) (wCrossUnder (.atom z₁) (.atom z₂) (.atom t) ((Obj.atom r).tensor Tw)) (.whiskerL (.atom t) (wCrossUnder (.atom z₁) (.atom z₂) (.atom r) Tw))) _).symm
  rw [tlComp₂₁, e, mergeUnder₂_rebrConjT]
  show rebr _ _ _ ≪≫ tlW (.atom u) (rebrConj _ _ _ _ _) = _
  rw [rebrConj_tlW, tlW_ctx_eq, rebrConj_conj, rebr_trans_rebrConj]

end NormalForms

/-- **(L2(T)) Stacked merge associativity**: the stacked twin of `mergeTop_assoc`. -/
theorem mergeUnder_assoc (z₁ z₂ u t r : B) (Tw : Obj B) :
    whiskerLeftIso (crossUnder z₁ z₂ u (t ⊗ (r ⊗ Tw.eval))) (tlComp₂₁ u (mergeUnder₂ z₁ z₂ t r Tw)) ≪≫
        mergeUnder₃ z₁ z₂ u t r Tw =
      (α_ _ _ _).symm ≪≫
        whiskerRightIso (mergeUnder₂ z₁ z₂ u t ((Obj.atom r).tensor Tw)) (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ crossUnder z₁ z₂ r Tw.eval)) ≪≫
        mergeBlockUnder₂ z₁ z₂ u t r Tw := by
  rw [tlComp₂₁_mergeUnder₂_rebrConj, mergeUnder₃_rebrConj, mergeUnder₂_rebrConjT, mergeBlockUnder₂_rebrConj]
  show wlIso (wCrossUnder (.atom z₁) (.atom z₂) (Obj.atom u) ((Obj.atom t).tensor ((Obj.atom r).tensor Tw))) (rebrConj ((Word.whiskerL (Obj.atom u) (wCrossUnder (.atom z₁) (.atom z₂) (Obj.atom t) ((Obj.atom r).tensor Tw))).comp (Word.whiskerL (Obj.atom u) (Word.whiskerL (Obj.atom t) (wCrossUnder (.atom z₁) (.atom z₂) (Obj.atom r) Tw)))) (Word.whiskerL (Obj.atom u) ((((Word.whiskerL (.atom z₁) (Word.whiskerL (.atom z₂) (Word.assocInv (Obj.atom t) (Obj.atom r) Tw))).comp (Word.assocInv (.atom z₁) (.atom z₂) (((Obj.atom t).tensor (Obj.atom r)).tensor Tw))).comp (Word.assocInv (oZ z₁ z₂) ((Obj.atom t).tensor (Obj.atom r)) Tw)).comp ((Word.whiskerR (Word.braid (oZ z₁ z₂) ((Obj.atom t).tensor (Obj.atom r))) Tw).comp ((Word.assoc ((Obj.atom t).tensor (Obj.atom r)) (oZ z₁ z₂) Tw).comp ((Word.assoc (Obj.atom t) (Obj.atom r) ((oZ z₁ z₂).tensor Tw)).comp (Word.whiskerL (Obj.atom t) (Word.whiskerL (Obj.atom r) (Word.assoc (.atom z₁) (.atom z₂) Tw)))))))) _ _ _) ≪≫ rebrConj _ _ _ _ _ =
    (assocW (wCrossUnder (.atom z₁) (.atom z₂) (Obj.atom u) ((Obj.atom t).tensor ((Obj.atom r).tensor Tw))) (Word.whiskerL (Obj.atom u) (wCrossUnder (.atom z₁) (.atom z₂) (Obj.atom t) ((Obj.atom r).tensor Tw))) (Word.whiskerL (Obj.atom u) (Word.whiskerL (Obj.atom t) (wCrossUnder (.atom z₁) (.atom z₂) (Obj.atom r) Tw)))).symm ≪≫ (wrIso (rebrConj ((wCrossUnder (.atom z₁) (.atom z₂) (Obj.atom u) ((Obj.atom t).tensor ((Obj.atom r).tensor Tw))).comp (Word.whiskerL (Obj.atom u) (wCrossUnder (.atom z₁) (.atom z₂) (Obj.atom t) ((Obj.atom r).tensor Tw)))) ((((Word.whiskerL (.atom z₁) (Word.whiskerL (.atom z₂) (Word.assocInv (Obj.atom u) (Obj.atom t) ((Obj.atom r).tensor Tw)))).comp (Word.assocInv (.atom z₁) (.atom z₂) (((Obj.atom u).tensor (Obj.atom t)).tensor ((Obj.atom r).tensor Tw)))).comp (Word.assocInv (oZ z₁ z₂) ((Obj.atom u).tensor (Obj.atom t)) ((Obj.atom r).tensor Tw))).comp ((Word.whiskerR (Word.braid (oZ z₁ z₂) ((Obj.atom u).tensor (Obj.atom t))) ((Obj.atom r).tensor Tw)).comp ((Word.assoc ((Obj.atom u).tensor (Obj.atom t)) (oZ z₁ z₂) ((Obj.atom r).tensor Tw)).comp ((Word.assoc (Obj.atom u) (Obj.atom t) ((oZ z₁ z₂).tensor ((Obj.atom r).tensor Tw))).comp (Word.whiskerL (Obj.atom u) (Word.whiskerL (Obj.atom t) (Word.assoc (.atom z₁) (.atom z₂) ((Obj.atom r).tensor Tw)))))))) _ _ _) (Word.whiskerL (Obj.atom u) (Word.whiskerL (Obj.atom t) (wCrossUnder (.atom z₁) (.atom z₂) (Obj.atom r) Tw))) ≪≫ rebrConj _ _ _ _ _)
  rw [rebrConj_wlIso, rebrConj_wl_ctx, rebrConj_wrIso, rebrConj_ctx_wr, assocW_eq_rebr (wCrossUnder (.atom z₁) (.atom z₂) (Obj.atom u) ((Obj.atom t).tensor ((Obj.atom r).tensor Tw))) (Word.whiskerL (Obj.atom u) (wCrossUnder (.atom z₁) (.atom z₂) (Obj.atom t) ((Obj.atom r).tensor Tw))) (Word.whiskerL (Obj.atom u) (Word.whiskerL (Obj.atom t) (wCrossUnder (.atom z₁) (.atom z₂) (Obj.atom r) Tw))) (id rfl), rebr_symm,
    ← Iso.trans_assoc, rebr_trans_rebrConj]
  -- the right side's contexts, as the whiskered axiom has them
  rw [rebrConj_ctx' (trW (hexW (oZ z₁ z₂) (Obj.atom u) (Obj.atom t)).symm ((Obj.atom r).tensor Tw)) (((Word.assocInv (.atom z₁) (.atom z₂) ((Obj.atom u).tensor ((Obj.atom t).tensor ((Obj.atom r).tensor Tw)))).comp ((Word.assocInv (oZ z₁ z₂) (Obj.atom u) ((Obj.atom t).tensor ((Obj.atom r).tensor Tw))).comp ((Word.assocInv ((oZ z₁ z₂).tensor (Obj.atom u)) (Obj.atom t) ((Obj.atom r).tensor Tw)).comp (Word.assocInv (((oZ z₁ z₂).tensor (Obj.atom u)).tensor (Obj.atom t)) (Obj.atom r) Tw)))).comp (Word.assoc (((oZ z₁ z₂).tensor (Obj.atom u)).tensor (Obj.atom t)) (Obj.atom r) Tw)) (((Word.whiskerR (Word.assocInv (Obj.atom u) (Obj.atom t) (oZ z₁ z₂)) ((Obj.atom r).tensor Tw)).comp ((Word.assoc ((Obj.atom u).tensor (Obj.atom t)) (oZ z₁ z₂) ((Obj.atom r).tensor Tw)).comp ((Word.assoc (Obj.atom u) (Obj.atom t) ((oZ z₁ z₂).tensor ((Obj.atom r).tensor Tw))).comp (Word.whiskerL (Obj.atom u) (Word.whiskerL (Obj.atom t) (Word.assoc (.atom z₁) (.atom z₂) ((Obj.atom r).tensor Tw))))))).comp (Word.whiskerL (Obj.atom u) (Word.whiskerL (Obj.atom t) (wCrossUnder (.atom z₁) (.atom z₂) (Obj.atom r) Tw)))),
    rebrConj_ctx' (trW (hexW (oZ z₁ z₂) ((Obj.atom u).tensor (Obj.atom t)) (Obj.atom r)).symm Tw) (((Word.assocInv (.atom z₁) (.atom z₂) ((Obj.atom u).tensor ((Obj.atom t).tensor ((Obj.atom r).tensor Tw)))).comp ((Word.assocInv (oZ z₁ z₂) (Obj.atom u) ((Obj.atom t).tensor ((Obj.atom r).tensor Tw))).comp ((Word.assocInv ((oZ z₁ z₂).tensor (Obj.atom u)) (Obj.atom t) ((Obj.atom r).tensor Tw)).comp (Word.assocInv (((oZ z₁ z₂).tensor (Obj.atom u)).tensor (Obj.atom t)) (Obj.atom r) Tw)))).comp (Word.whiskerR (sA₀ (oZ z₁ z₂) (Obj.atom u) (Obj.atom t) (Obj.atom r)) Tw)) ((Word.whiskerR (sA₃ (oZ z₁ z₂) (Obj.atom u) (Obj.atom t) (Obj.atom r)) Tw).comp ((Word.assoc (Obj.atom u) ((Obj.atom t).tensor ((Obj.atom r).tensor (oZ z₁ z₂))) Tw).comp ((Word.whiskerL (Obj.atom u) (Word.assoc (Obj.atom t) ((Obj.atom r).tensor (oZ z₁ z₂)) Tw)).comp ((Word.whiskerL (Obj.atom u) (Word.whiskerL (Obj.atom t) (Word.assoc (Obj.atom r) (oZ z₁ z₂) Tw))).comp (Word.whiskerL (Obj.atom u) (Word.whiskerL (Obj.atom t) (Word.whiskerL (Obj.atom r) (Word.assoc (.atom z₁) (.atom z₂) Tw))))))))]
  rotate_left; exact id rfl; exact id rfl; exact id rfl; exact id rfl
  -- the axiom, stacked over `Tw`, whiskered to the source and the target of the merges, inverted
  have ax1 := congrArg (fun e => trW e Tw) (shuffle_rebrConj (oZ z₁ z₂) (Obj.atom u) (Obj.atom t) (Obj.atom r))
  simp only [trW_trans, rebrConj_trW, trW_ctx_eq, rebrConj_conj] at ax1
  have ax2 := congrArg (fun e => wrIso (wlIso ((Word.assocInv (.atom z₁) (.atom z₂) ((Obj.atom u).tensor ((Obj.atom t).tensor ((Obj.atom r).tensor Tw)))).comp ((Word.assocInv (oZ z₁ z₂) (Obj.atom u) ((Obj.atom t).tensor ((Obj.atom r).tensor Tw))).comp ((Word.assocInv ((oZ z₁ z₂).tensor (Obj.atom u)) (Obj.atom t) ((Obj.atom r).tensor Tw)).comp (Word.assocInv (((oZ z₁ z₂).tensor (Obj.atom u)).tensor (Obj.atom t)) (Obj.atom r) Tw)))) e) ((Word.assoc (Obj.atom u) ((Obj.atom t).tensor ((Obj.atom r).tensor (oZ z₁ z₂))) Tw).comp ((Word.whiskerL (Obj.atom u) (Word.assoc (Obj.atom t) ((Obj.atom r).tensor (oZ z₁ z₂)) Tw)).comp ((Word.whiskerL (Obj.atom u) (Word.whiskerL (Obj.atom t) (Word.assoc (Obj.atom r) (oZ z₁ z₂) Tw))).comp (Word.whiskerL (Obj.atom u) (Word.whiskerL (Obj.atom t) (Word.whiskerL (Obj.atom r) (Word.assoc (.atom z₁) (.atom z₂) Tw)))))))) ax1
  simp only [wlIso_trans, wrIso_trans, rebrConj_wlIso, rebrConj_wl_ctx, rebrConj_wrIso, rebrConj_ctx_wr] at ax2
  have axs := congrArg Iso.symm ax2
  simp only [Iso.trans_symm, rebrConj_symm, ctxIso_symm, trW_symm, Iso.symm_symm_eq, Iso.trans_assoc] at axs
  -- the tensor reassociations of its two whiskered hexagons
  rw [rebrConj_ctx' (trW (trW (hexW (oZ z₁ z₂) (Obj.atom u) (Obj.atom t)).symm (Obj.atom r)) Tw) ((Word.assocInv (.atom z₁) (.atom z₂) ((Obj.atom u).tensor ((Obj.atom t).tensor ((Obj.atom r).tensor Tw)))).comp ((Word.assocInv (oZ z₁ z₂) (Obj.atom u) ((Obj.atom t).tensor ((Obj.atom r).tensor Tw))).comp ((Word.assocInv ((oZ z₁ z₂).tensor (Obj.atom u)) (Obj.atom t) ((Obj.atom r).tensor Tw)).comp (Word.assocInv (((oZ z₁ z₂).tensor (Obj.atom u)).tensor (Obj.atom t)) (Obj.atom r) Tw)))) ((Word.assoc ((Obj.atom u).tensor ((Obj.atom t).tensor (oZ z₁ z₂))) (Obj.atom r) Tw).comp (((Word.whiskerR (Word.assocInv (Obj.atom u) (Obj.atom t) (oZ z₁ z₂)) ((Obj.atom r).tensor Tw)).comp ((Word.assoc ((Obj.atom u).tensor (Obj.atom t)) (oZ z₁ z₂) ((Obj.atom r).tensor Tw)).comp ((Word.assoc (Obj.atom u) (Obj.atom t) ((oZ z₁ z₂).tensor ((Obj.atom r).tensor Tw))).comp (Word.whiskerL (Obj.atom u) (Word.whiskerL (Obj.atom t) (Word.assoc (.atom z₁) (.atom z₂) ((Obj.atom r).tensor Tw))))))).comp (Word.whiskerL (Obj.atom u) (Word.whiskerL (Obj.atom t) (wCrossUnder (.atom z₁) (.atom z₂) (Obj.atom r) Tw)))))] at axs
  rotate_left; exact id rfl; exact id rfl
  rw [rebrConj_tr_tr_assoc] at axs
  rw [rebrConj_ctx' (trW (tlW (Obj.atom u) (hexW (oZ z₁ z₂) (Obj.atom t) (Obj.atom r))) Tw) (((Word.assocInv (.atom z₁) (.atom z₂) ((Obj.atom u).tensor ((Obj.atom t).tensor ((Obj.atom r).tensor Tw)))).comp ((Word.assocInv (oZ z₁ z₂) (Obj.atom u) ((Obj.atom t).tensor ((Obj.atom r).tensor Tw))).comp ((Word.assocInv ((oZ z₁ z₂).tensor (Obj.atom u)) (Obj.atom t) ((Obj.atom r).tensor Tw)).comp (Word.assocInv (((oZ z₁ z₂).tensor (Obj.atom u)).tensor (Obj.atom t)) (Obj.atom r) Tw)))).comp (Word.whiskerR (sPre₆ (oZ z₁ z₂) (Obj.atom u) (Obj.atom t) (Obj.atom r)) Tw)) ((Word.assoc (Obj.atom u) ((Obj.atom t).tensor ((Obj.atom r).tensor (oZ z₁ z₂))) Tw).comp (Word.whiskerL (Obj.atom u) ((Word.whiskerR (Word.assocInv (Obj.atom t) (Obj.atom r) (oZ z₁ z₂)) Tw).comp ((Word.assoc ((Obj.atom t).tensor (Obj.atom r)) (oZ z₁ z₂) Tw).comp ((Word.assoc (Obj.atom t) (Obj.atom r) ((oZ z₁ z₂).tensor Tw)).comp (Word.whiskerL (Obj.atom t) (Word.whiskerL (Obj.atom r) (Word.assoc (.atom z₁) (.atom z₂) Tw))))))))] at axs
  rotate_left; exact id rfl; exact id rfl
  rw [rebrConj_tl_tr_swap] at axs
  -- the left side: the second merge through the axiom
  rw [rebrConj_ctx' (trW (hexW (oZ z₁ z₂) (Obj.atom u) ((Obj.atom t).tensor (Obj.atom r))).symm Tw) (((Word.assocInv (.atom z₁) (.atom z₂) ((Obj.atom u).tensor ((Obj.atom t).tensor ((Obj.atom r).tensor Tw)))).comp ((Word.assocInv (oZ z₁ z₂) (Obj.atom u) ((Obj.atom t).tensor ((Obj.atom r).tensor Tw))).comp ((Word.assocInv ((oZ z₁ z₂).tensor (Obj.atom u)) (Obj.atom t) ((Obj.atom r).tensor Tw)).comp (Word.assocInv (((oZ z₁ z₂).tensor (Obj.atom u)).tensor (Obj.atom t)) (Obj.atom r) Tw)))).comp (Word.whiskerR (sPreL (oZ z₁ z₂) (Obj.atom u) (Obj.atom t) (Obj.atom r)) Tw)) ((Word.whiskerR (sD (oZ z₁ z₂) (Obj.atom u) (Obj.atom t) (Obj.atom r)) Tw).comp ((Word.assoc (Obj.atom u) ((Obj.atom t).tensor ((Obj.atom r).tensor (oZ z₁ z₂))) Tw).comp ((Word.whiskerL (Obj.atom u) (Word.assoc (Obj.atom t) ((Obj.atom r).tensor (oZ z₁ z₂)) Tw)).comp ((Word.whiskerL (Obj.atom u) (Word.whiskerL (Obj.atom t) (Word.assoc (Obj.atom r) (oZ z₁ z₂) Tw))).comp (Word.whiskerL (Obj.atom u) (Word.whiskerL (Obj.atom t) (Word.whiskerL (Obj.atom r) (Word.assoc (.atom z₁) (.atom z₂) Tw))))))))]
  rotate_left; exact id rfl; exact id rfl
  rw [rebrConj_eq_rebrConj_rebrConj (ctxIso (((Word.assocInv (.atom z₁) (.atom z₂) ((Obj.atom u).tensor ((Obj.atom t).tensor ((Obj.atom r).tensor Tw)))).comp ((Word.assocInv (oZ z₁ z₂) (Obj.atom u) ((Obj.atom t).tensor ((Obj.atom r).tensor Tw))).comp ((Word.assocInv ((oZ z₁ z₂).tensor (Obj.atom u)) (Obj.atom t) ((Obj.atom r).tensor Tw)).comp (Word.assocInv (((oZ z₁ z₂).tensor (Obj.atom u)).tensor (Obj.atom t)) (Obj.atom r) Tw)))).comp (Word.whiskerR (sPreL (oZ z₁ z₂) (Obj.atom u) (Obj.atom t) (Obj.atom r)) Tw)) (trW (hexW (oZ z₁ z₂) (Obj.atom u) ((Obj.atom t).tensor (Obj.atom r))).symm Tw) ((Word.whiskerR (sD (oZ z₁ z₂) (Obj.atom u) (Obj.atom t) (Obj.atom r)) Tw).comp ((Word.assoc (Obj.atom u) ((Obj.atom t).tensor ((Obj.atom r).tensor (oZ z₁ z₂))) Tw).comp ((Word.whiskerL (Obj.atom u) (Word.assoc (Obj.atom t) ((Obj.atom r).tensor (oZ z₁ z₂)) Tw)).comp ((Word.whiskerL (Obj.atom u) (Word.whiskerL (Obj.atom t) (Word.assoc (Obj.atom r) (oZ z₁ z₂) Tw))).comp (Word.whiskerL (Obj.atom u) (Word.whiskerL (Obj.atom t) (Word.whiskerL (Obj.atom r) (Word.assoc (.atom z₁) (.atom z₂) Tw))))))))) ((((Word.assocInv (.atom z₁) (.atom z₂) ((Obj.atom u).tensor ((Obj.atom t).tensor ((Obj.atom r).tensor Tw)))).comp ((Word.assocInv (oZ z₁ z₂) (Obj.atom u) ((Obj.atom t).tensor ((Obj.atom r).tensor Tw))).comp ((Word.assocInv ((oZ z₁ z₂).tensor (Obj.atom u)) (Obj.atom t) ((Obj.atom r).tensor Tw)).comp (Word.assocInv (((oZ z₁ z₂).tensor (Obj.atom u)).tensor (Obj.atom t)) (Obj.atom r) Tw)))).comp (Word.whiskerR (wQ (oZ z₁ z₂) (Obj.atom u) (Obj.atom t) (Obj.atom r)) Tw)).comp ((Word.assoc (Obj.atom u) ((Obj.atom t).tensor ((Obj.atom r).tensor (oZ z₁ z₂))) Tw).comp ((Word.whiskerL (Obj.atom u) (Word.assoc (Obj.atom t) ((Obj.atom r).tensor (oZ z₁ z₂)) Tw)).comp ((Word.whiskerL (Obj.atom u) (Word.whiskerL (Obj.atom t) (Word.assoc (Obj.atom r) (oZ z₁ z₂) Tw))).comp (Word.whiskerL (Obj.atom u) (Word.whiskerL (Obj.atom t) (Word.whiskerL (Obj.atom r) (Word.assoc (.atom z₁) (.atom z₂) Tw)))))))) ((((Word.assocInv (.atom z₁) (.atom z₂) ((Obj.atom u).tensor ((Obj.atom t).tensor ((Obj.atom r).tensor Tw)))).comp ((Word.assocInv (oZ z₁ z₂) (Obj.atom u) ((Obj.atom t).tensor ((Obj.atom r).tensor Tw))).comp ((Word.assocInv ((oZ z₁ z₂).tensor (Obj.atom u)) (Obj.atom t) ((Obj.atom r).tensor Tw)).comp (Word.assocInv (((oZ z₁ z₂).tensor (Obj.atom u)).tensor (Obj.atom t)) (Obj.atom r) Tw)))).comp (Word.whiskerR (wP (oZ z₁ z₂) (Obj.atom u) (Obj.atom t) (Obj.atom r)) Tw)).comp ((Word.assoc (Obj.atom u) ((Obj.atom t).tensor ((Obj.atom r).tensor (oZ z₁ z₂))) Tw).comp ((Word.whiskerL (Obj.atom u) (Word.assoc (Obj.atom t) ((Obj.atom r).tensor (oZ z₁ z₂)) Tw)).comp ((Word.whiskerL (Obj.atom u) (Word.whiskerL (Obj.atom t) (Word.assoc (Obj.atom r) (oZ z₁ z₂) Tw))).comp (Word.whiskerL (Obj.atom u) (Word.whiskerL (Obj.atom t) (Word.whiskerL (Obj.atom r) (Word.assoc (.atom z₁) (.atom z₂) Tw))))))))]
  rotate_left; exact id rfl; exact id rfl
  rw [axs, rebrConj_trans₃]
  -- cancel `U_u ⊗ (hexR Z t r ⊗ U_Tw)` against its inverse
  rw [rebrConj_ctx' (tlW (Obj.atom u) (trW (hexW (oZ z₁ z₂) (Obj.atom t) (Obj.atom r)).symm Tw)) ((((Word.assocInv (.atom z₁) (.atom z₂) ((Obj.atom u).tensor ((Obj.atom t).tensor ((Obj.atom r).tensor Tw)))).comp ((Word.assocInv (oZ z₁ z₂) (Obj.atom u) ((Obj.atom t).tensor ((Obj.atom r).tensor Tw))).comp ((Word.assocInv ((oZ z₁ z₂).tensor (Obj.atom u)) (Obj.atom t) ((Obj.atom r).tensor Tw)).comp (Word.assocInv (((oZ z₁ z₂).tensor (Obj.atom u)).tensor (Obj.atom t)) (Obj.atom r) Tw)))).comp (Word.whiskerR (sPre₆ (oZ z₁ z₂) (Obj.atom u) (Obj.atom t) (Obj.atom r)) Tw)).comp (Word.assoc (Obj.atom u) (((oZ z₁ z₂).tensor (Obj.atom t)).tensor (Obj.atom r)) Tw)) (Word.whiskerL (Obj.atom u) ((Word.whiskerR (Word.assocInv (Obj.atom t) (Obj.atom r) (oZ z₁ z₂)) Tw).comp ((Word.assoc ((Obj.atom t).tensor (Obj.atom r)) (oZ z₁ z₂) Tw).comp ((Word.assoc (Obj.atom t) (Obj.atom r) ((oZ z₁ z₂).tensor Tw)).comp (Word.whiskerL (Obj.atom t) (Word.whiskerL (Obj.atom r) (Word.assoc (.atom z₁) (.atom z₂) Tw)))))))]
  rotate_left; exact id rfl; exact id rfl
  rw [← trW_symm (hexW (oZ z₁ z₂) (Obj.atom t) (Obj.atom r)) Tw, ← tlW_symm (trW (hexW (oZ z₁ z₂) (Obj.atom t) (Obj.atom r)) Tw) (Obj.atom u),
    ← ctxIso_symm (tlW (Obj.atom u) (trW (hexW (oZ z₁ z₂) (Obj.atom t) (Obj.atom r)) Tw)) ((((Word.assocInv (.atom z₁) (.atom z₂) ((Obj.atom u).tensor ((Obj.atom t).tensor ((Obj.atom r).tensor Tw)))).comp ((Word.assocInv (oZ z₁ z₂) (Obj.atom u) ((Obj.atom t).tensor ((Obj.atom r).tensor Tw))).comp ((Word.assocInv ((oZ z₁ z₂).tensor (Obj.atom u)) (Obj.atom t) ((Obj.atom r).tensor Tw)).comp (Word.assocInv (((oZ z₁ z₂).tensor (Obj.atom u)).tensor (Obj.atom t)) (Obj.atom r) Tw)))).comp (Word.whiskerR (sPre₆ (oZ z₁ z₂) (Obj.atom u) (Obj.atom t) (Obj.atom r)) Tw)).comp (Word.assoc (Obj.atom u) (((oZ z₁ z₂).tensor (Obj.atom t)).tensor (Obj.atom r)) Tw)) (Word.whiskerL (Obj.atom u) ((Word.whiskerR (Word.assocInv (Obj.atom t) (Obj.atom r) (oZ z₁ z₂)) Tw).comp ((Word.assoc ((Obj.atom t).tensor (Obj.atom r)) (oZ z₁ z₂) Tw).comp ((Word.assoc (Obj.atom t) (Obj.atom r) ((oZ z₁ z₂).tensor Tw)).comp (Word.whiskerL (Obj.atom t) (Word.whiskerL (Obj.atom r) (Word.assoc (.atom z₁) (.atom z₂) Tw))))))),
    ← Iso.trans_assoc, rebrConj_trans_symm_self, ← Iso.trans_assoc, rebr_trans_rebrConj]
  exact rebrConj_trans_rebrConj_mid _ _ _ _ _ _ (by exact id rfl) (by exact id rfl)

end StackedMerges

end BraidedMonoidalBicategory
end Cattrace
