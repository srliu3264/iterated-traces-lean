import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TmplB1_4
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1LadderRungs

/-! # `XiCoreL_LadderB1Helpers`: the four quarters of the transport ladder of Compare B1 (helpers of `xL_ladderB1`)

Helpers of the G3 core `XiCoreL_LadderB1` (`xL_ladderB1`, CORES_L.md §3.4, F2), prefix `xL_ladderB1_`. The ladder is
the vertical
pasting (`IsModif.trans'`) of one modification square per factor of the slot's Compare B1 chain `xL_tmplB1`, along
the transport
`Word.transport f` of the hole-words by any 1-cell `f` on the hole. Every rung is G2's toolkit
`XiCoreL_S1LadderRungs`:
`xcLS1_ladder_rung` turns the square of a factor's atom in context into the square of the `rebrConj` factor (the
bookkeeping `rebr`s
by `rebr_transport`), the atom squares are `xcLS1_ladder_hexS` (hexagon `S₁` splits: B2–B6, B8, B9, B12),
`xcLS1_ladder_hexR`
(hexagon `R₁` splits: B1, B7, B10, B11) and `xcLS1_ladder_ic` (the interchanges of `G1` with a letter: B13–B16),
lifted through
their tensor contexts by `xcLS1_ladder_tlW`/`xcLS1_ladder_trW`. The quarters `xL_ladderB1_p1`–`xL_ladderB1_p4` are
the ladders
of `xL_tmplB1_1`–`xL_tmplB1_4`, each four rungs, stated for any `f`; `xL_ladderB1` pastes them at `f = xL_srcIns d`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-! ### The four quarters of the ladder, along any 1-cell on the hole -/

/-- The transport ladder over factors 1–4 of Compare B1 (`xL_tmplB1_1`), along any 1-cell `f` on the hole: each
factor is a rung (`xcLS1_ladder_rung`) whose atom square is the landed one of its kind
(`xcLS1_ladder_hexS`/`_hexR`/`_ic`)
lifted through its tensor context (`xcLS1_ladder_tlW`/`_trW`) and its composition context
(`IsModif.whiskerLeft`/`whiskerRight`
by the transports of the context words); the four rungs are pasted vertically (`IsModif.trans'`). -/
theorem xL_ladderB1_p1 (d : TwoDualizableData A) {H H' : B} (f : H ⟶ H') :
    IsModif (Word.transport f (xL_B1W0 d)) (Word.transport f (xL_B1W4 d))
      (xL_tmplB1_1 d H').hom (xL_tmplB1_1 d H).hom := by
  unfold xL_tmplB1_1
  simp only [Iso.trans_hom]
  refine (IsModif.trans' (n' := Word.transport f (xL_B1W1 d)) ?_ (IsModif.trans' (n' := Word.transport f (xL_B1W2 d))
    ?_ (IsModif.trans' (n' := Word.transport f (xL_B1W3 d)) ?_ ?_)))
  · refine xcLS1_ladder_rung f _ _ _ _ (ws := (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some
    d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom none)))
    (((Obj.atom (some d.dual))).tensor (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A))))))))) (wt :=
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (wR₁Tgt (Obj.atom (some
    A)) (Obj.atom (some d.dual)) (Obj.atom none)) (((Obj.atom (some d.dual))).tensor (((Obj.atom (some
    d.dual))).tensor ((Obj.atom (some A))))))))) ?_ _ _ _ _
    exact IsModif.whiskerLeft (Word.transport f _) (IsModif.whiskerRight (xcLS1_ladder_tlW f (Obj.atom (some A))
      (xcLS1_ladder_tlW f (Obj.atom (some d.dual)) (xcLS1_ladder_trW f (((Obj.atom (some d.dual))).tensor (((Obj.atom
      (some d.dual))).tensor ((Obj.atom (some A))))) (xcLS1_ladder_hexR f (Obj.atom (some A)) (Obj.atom (some
      d.dual)) (Obj.atom none))))) (Word.transport f _))
  · refine xcLS1_ladder_rung f _ _ _ _ (ws := (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some
    d.dual)) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom none) (Obj.atom (some d.dual))) (Obj.atom (some A)))
    (((Obj.atom (some d.dual))).tensor (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A))))))))) (wt :=
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (wS₁Tgt (Obj.atom none)
    (Obj.atom (some d.dual)) (Obj.atom (some A))) (((Obj.atom (some d.dual))).tensor (((Obj.atom (some
    d.dual))).tensor ((Obj.atom (some A))))))))) ?_ _ _ _ _
    exact IsModif.whiskerLeft (Word.transport f _) (IsModif.whiskerRight (xcLS1_ladder_tlW f (Obj.atom (some A))
      (xcLS1_ladder_tlW f (Obj.atom (some d.dual)) (xcLS1_ladder_trW f (((Obj.atom (some d.dual))).tensor (((Obj.atom
      (some d.dual))).tensor ((Obj.atom (some A))))) (xcLS1_ladder_hexS f (Obj.atom none) (Obj.atom (some d.dual))
      (Obj.atom (some A)))))) (Word.transport f _))
  · refine xcLS1_ladder_rung f _ _ _ _ (ws := (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid
    (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))) (Obj.atom none)) (((Obj.atom (some d.dual))).tensor
    (((Obj.atom (some d.dual))).tensor (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A))))))))) (wt :=
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (wS₁Tgt (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.atom
    none)) (((Obj.atom (some d.dual))).tensor (((Obj.atom (some d.dual))).tensor (((Obj.atom (some d.dual))).tensor
    ((Obj.atom (some A))))))))) ?_ _ _ _ _
    exact IsModif.whiskerLeft (Word.transport f _) (IsModif.whiskerRight (xcLS1_ladder_tlW f (Obj.atom (some A))
      (xcLS1_ladder_trW f (((Obj.atom (some d.dual))).tensor (((Obj.atom (some d.dual))).tensor (((Obj.atom (some
      d.dual))).tensor ((Obj.atom (some A)))))) (xcLS1_ladder_hexS f (Obj.atom (some d.dual)) (Obj.atom (some A))
      (Obj.atom none)))) (Word.transport f _))
  · refine xcLS1_ladder_rung f _ _ _ _ (ws := (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid
    (Obj.tensor (Obj.atom none) (((Obj.atom (some d.dual))).tensor (((Obj.atom (some A))).tensor ((Obj.atom (some
    d.dual)))))) (Obj.atom (some d.dual))) (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A))))))) (wt :=
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (wS₁Tgt (Obj.atom none) (((Obj.atom (some d.dual))).tensor
    (((Obj.atom (some A))).tensor ((Obj.atom (some d.dual))))) (Obj.atom (some d.dual))) (((Obj.atom (some
    d.dual))).tensor ((Obj.atom (some A))))))) ?_ _ _ _ _
    exact IsModif.whiskerLeft (Word.transport f _) (IsModif.whiskerRight (xcLS1_ladder_tlW f (Obj.atom (some A))
      (xcLS1_ladder_trW f (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A)))) (xcLS1_ladder_hexS f (Obj.atom
      none) (((Obj.atom (some d.dual))).tensor (((Obj.atom (some A))).tensor ((Obj.atom (some d.dual))))) (Obj.atom
      (some d.dual))))) (Word.transport f _))

/-- The transport ladder over factors 5–8 of Compare B1 (`xL_tmplB1_2`), along any 1-cell `f` on the hole: each
factor is a rung (`xcLS1_ladder_rung`) whose atom square is the landed one of its kind
(`xcLS1_ladder_hexS`/`_hexR`/`_ic`)
lifted through its tensor context (`xcLS1_ladder_tlW`/`_trW`) and its composition context
(`IsModif.whiskerLeft`/`whiskerRight`
by the transports of the context words); the four rungs are pasted vertically (`IsModif.trans'`). -/
theorem xL_ladderB1_p2 (d : TwoDualizableData A) {H H' : B} (f : H ⟶ H') :
    IsModif (Word.transport f (xL_B1W4 d)) (Word.transport f (xL_B1W8 d))
      (xL_tmplB1_2 d H').hom (xL_tmplB1_2 d H).hom := by
  unfold xL_tmplB1_2
  simp only [Iso.trans_hom]
  refine (IsModif.trans' (n' := Word.transport f (xL_B1W5 d)) ?_ (IsModif.trans' (n' := Word.transport f (xL_B1W6 d))
    ?_ (IsModif.trans' (n' := Word.transport f (xL_B1W7 d)) ?_ ?_)))
  · refine xcLS1_ladder_rung f _ _ _ _ (ws := (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom none)
    (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (some d.dual)) (((Obj.atom (some A))).tensor ((Obj.atom (some
    d.dual))))) (Obj.atom (some d.dual))) (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A)))))))) (wt :=
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom none) (Word.whiskerR (wS₁Tgt (Obj.atom (some d.dual))
    (((Obj.atom (some A))).tensor ((Obj.atom (some d.dual)))) (Obj.atom (some d.dual))) (((Obj.atom (some
    d.dual))).tensor ((Obj.atom (some A)))))))) ?_ _ _ _ _
    exact IsModif.whiskerLeft (Word.transport f _) (IsModif.whiskerRight (xcLS1_ladder_tlW f (Obj.atom (some A))
      (xcLS1_ladder_tlW f (Obj.atom none) (xcLS1_ladder_trW f (((Obj.atom (some d.dual))).tensor ((Obj.atom (some
      A)))) (xcLS1_ladder_hexS f (Obj.atom (some d.dual)) (((Obj.atom (some A))).tensor ((Obj.atom (some d.dual))))
      (Obj.atom (some d.dual)))))) (Word.transport f _))
  · refine xcLS1_ladder_rung f _ _ _ _ (ws := (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (some A)) (Obj.atom
    (some d.dual))) (Obj.atom (some d.dual))) (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A))))))))) (wt :=
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerR (wS₁Tgt (Obj.atom (some A)) (Obj.atom (some d.dual)) (Obj.atom (some d.dual))) (((Obj.atom (some
    d.dual))).tensor ((Obj.atom (some A))))))))) ?_ _ _ _ _
    exact IsModif.whiskerLeft (Word.transport f _) (IsModif.whiskerRight (xcLS1_ladder_tlW f (Obj.atom (some A))
      (xcLS1_ladder_tlW f (Obj.atom none) (xcLS1_ladder_tlW f (Obj.atom (some d.dual)) (xcLS1_ladder_trW f
      (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A)))) (xcLS1_ladder_hexS f (Obj.atom (some A)) (Obj.atom
      (some d.dual)) (Obj.atom (some d.dual))))))) (Word.transport f _))
  · refine xcLS1_ladder_rung f _ _ _ _ (ws := (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some
    d.dual)) (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some
    A)) (Word.braid (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))))))))) (wt :=
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (wR₁Tgt (Obj.atom (some d.dual))
    (Obj.atom (some d.dual)) (Obj.atom (some A))))))))) ?_ _ _ _ _
    exact IsModif.whiskerLeft (Word.transport f _) (IsModif.whiskerRight (xcLS1_ladder_tlW f (Obj.atom (some A))
      (xcLS1_ladder_tlW f (Obj.atom (some d.dual)) (xcLS1_ladder_tlW f (Obj.atom none) (xcLS1_ladder_tlW f (Obj.atom
      (some d.dual)) (xcLS1_ladder_tlW f (Obj.atom (some A)) (xcLS1_ladder_hexR f (Obj.atom (some d.dual)) (Obj.atom
      (some d.dual)) (Obj.atom (some A)))))))) (Word.transport f _))
  · refine xcLS1_ladder_rung f _ _ _ _ (ws := (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (some A)) (Obj.atom
    (some d.dual))) (Obj.atom none)) (((Obj.atom (some d.dual))).tensor (((Obj.atom (some A))).tensor (((Obj.atom
    (some d.dual))).tensor (((Obj.atom (some A))).tensor ((Obj.atom (some d.dual))))))))) (wt := (Word.whiskerR
    (wS₁Tgt (Obj.atom (some A)) (Obj.atom (some d.dual)) (Obj.atom none)) (((Obj.atom (some d.dual))).tensor
    (((Obj.atom (some A))).tensor (((Obj.atom (some d.dual))).tensor (((Obj.atom (some A))).tensor ((Obj.atom (some
    d.dual))))))))) ?_ _ _ _ _
    exact IsModif.whiskerLeft (Word.transport f _) (IsModif.whiskerRight (xcLS1_ladder_trW f (((Obj.atom (some
      d.dual))).tensor (((Obj.atom (some A))).tensor (((Obj.atom (some d.dual))).tensor (((Obj.atom (some A))).tensor
      ((Obj.atom (some d.dual))))))) (xcLS1_ladder_hexS f (Obj.atom (some A)) (Obj.atom (some d.dual)) (Obj.atom
      none))) (Word.transport f _))

/-- The transport ladder over factors 9–12 of Compare B1 (`xL_tmplB1_3`), along any 1-cell `f` on the hole: each
factor is a rung (`xcLS1_ladder_rung`) whose atom square is the landed one of its kind
(`xcLS1_ladder_hexS`/`_hexR`/`_ic`)
lifted through its tensor context (`xcLS1_ladder_tlW`/`_trW`) and its composition context
(`IsModif.whiskerLeft`/`whiskerRight`
by the transports of the context words); the four rungs are pasted vertically (`IsModif.trans'`). -/
theorem xL_ladderB1_p3 (d : TwoDualizableData A) {H H' : B} (f : H ⟶ H') :
    IsModif (Word.transport f (xL_B1W8 d)) (Word.transport f (xL_B1W12 d))
      (xL_tmplB1_3 d H').hom (xL_tmplB1_3 d H).hom := by
  unfold xL_tmplB1_3
  simp only [Iso.trans_hom]
  refine (IsModif.trans' (n' := Word.transport f (xL_B1W9 d)) ?_ (IsModif.trans' (n' := Word.transport f (xL_B1W10
    d)) ?_ (IsModif.trans' (n' := Word.transport f (xL_B1W11 d)) ?_ ?_)))
  · refine xcLS1_ladder_rung f _ _ _ _ (ws := (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom
    (some A))) (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A))))) (Obj.atom (some d.dual))))))) (wt :=
    (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerR (wS₁Tgt (Obj.atom (some d.dual)) (Obj.atom (some A)) (((Obj.atom (some d.dual))).tensor ((Obj.atom
    (some A))))) (Obj.atom (some d.dual))))))) ?_ _ _ _ _
    exact IsModif.whiskerLeft (Word.transport f _) (IsModif.whiskerRight (xcLS1_ladder_tlW f (Obj.atom none)
      (xcLS1_ladder_tlW f (Obj.atom (some A)) (xcLS1_ladder_tlW f (Obj.atom (some d.dual)) (xcLS1_ladder_trW f
      (Obj.atom (some d.dual)) (xcLS1_ladder_hexS f (Obj.atom (some d.dual)) (Obj.atom (some A)) (((Obj.atom (some
      d.dual))).tensor ((Obj.atom (some A))))))))) (Word.transport f _))
  · refine xcLS1_ladder_rung f _ _ _ _ (ws := (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid
    (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))) (Obj.atom (some d.dual)))))))) (wt
    := (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (wR₁Tgt (Obj.atom (some A)) (Obj.atom (some d.dual))
    (Obj.atom (some A))) (Obj.atom (some d.dual)))))))) ?_ _ _ _ _
    exact IsModif.whiskerLeft (Word.transport f _) (IsModif.whiskerRight (xcLS1_ladder_tlW f (Obj.atom none)
      (xcLS1_ladder_tlW f (Obj.atom (some A)) (xcLS1_ladder_tlW f (Obj.atom (some d.dual)) (xcLS1_ladder_tlW f
      (Obj.atom (some d.dual)) (xcLS1_ladder_trW f (Obj.atom (some d.dual)) (xcLS1_ladder_hexR f (Obj.atom (some A))
      (Obj.atom (some d.dual)) (Obj.atom (some A)))))))) (Word.transport f _))
  · refine xcLS1_ladder_rung f _ _ _ _ (ws := (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom
    (some d.dual)) (Obj.atom (some A)))) (((Obj.atom (some A))).tensor ((Obj.atom (some d.dual))))))))) (wt :=
    (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerR (wR₁Tgt (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) (Obj.atom (some A))) (((Obj.atom (some
    A))).tensor ((Obj.atom (some d.dual))))))))) ?_ _ _ _ _
    exact IsModif.whiskerLeft (Word.transport f _) (IsModif.whiskerRight (xcLS1_ladder_tlW f (Obj.atom none)
      (xcLS1_ladder_tlW f (Obj.atom (some A)) (xcLS1_ladder_tlW f (Obj.atom (some d.dual)) (xcLS1_ladder_trW f
      (((Obj.atom (some A))).tensor ((Obj.atom (some d.dual)))) (xcLS1_ladder_hexR f (Obj.atom (some d.dual))
      (Obj.atom (some d.dual)) (Obj.atom (some A))))))) (Word.transport f _))
  · refine xcLS1_ladder_rung f _ _ _ _ (ws := (Word.whiskerL (Obj.atom none) (Word.whiskerR (Word.braid (Obj.tensor
    (Obj.atom (some A)) (Obj.atom (some d.dual))) (Obj.atom (some d.dual))) (((Obj.atom (some A))).tensor (((Obj.atom
    (some d.dual))).tensor (((Obj.atom (some A))).tensor ((Obj.atom (some d.dual))))))))) (wt := (Word.whiskerL
    (Obj.atom none) (Word.whiskerR (wS₁Tgt (Obj.atom (some A)) (Obj.atom (some d.dual)) (Obj.atom (some d.dual)))
    (((Obj.atom (some A))).tensor (((Obj.atom (some d.dual))).tensor (((Obj.atom (some A))).tensor ((Obj.atom (some
    d.dual))))))))) ?_ _ _ _ _
    exact IsModif.whiskerLeft (Word.transport f _) (IsModif.whiskerRight (xcLS1_ladder_tlW f (Obj.atom none)
      (xcLS1_ladder_trW f (((Obj.atom (some A))).tensor (((Obj.atom (some d.dual))).tensor (((Obj.atom (some
      A))).tensor ((Obj.atom (some d.dual)))))) (xcLS1_ladder_hexS f (Obj.atom (some A)) (Obj.atom (some d.dual))
      (Obj.atom (some d.dual))))) (Word.transport f _))

/-- The transport ladder over factors 13–16 of Compare B1 (`xL_tmplB1_4`), along any 1-cell `f` on the hole: each
factor is a rung (`xcLS1_ladder_rung`) whose atom square is the landed one of its kind
(`xcLS1_ladder_hexS`/`_hexR`/`_ic`)
lifted through its tensor context (`xcLS1_ladder_tlW`/`_trW`) and its composition context
(`IsModif.whiskerLeft`/`whiskerRight`
by the transports of the context words); the four rungs are pasted vertically (`IsModif.trans'`). -/
theorem xL_ladderB1_p4 (d : TwoDualizableData A) {H H' : B} (f : H ⟶ H') :
    IsModif (Word.transport f (xL_B1W12 d)) (Word.transport f (xL_B1W16 d))
      (xL_tmplB1_4 d H').hom (xL_tmplB1_4 d H).hom := by
  unfold xL_tmplB1_4
  simp only [Iso.trans_hom]
  refine (IsModif.trans' (n' := Word.transport f (xL_B1W13 d)) ?_ (IsModif.trans' (n' := Word.transport f (xL_B1W14
    d)) ?_ (IsModif.trans' (n' := Word.transport f (xL_B1W15 d)) ?_ ?_)))
  · refine xcLS1_ladder_rung f _ _ _ _ (ws := (icSrc (Word.whiskerL ((Obj.atom (some A))) (Word.whiskerL ((Obj.atom
    (some d.dual))) (Word.braid ((Obj.atom (some A))) ((Obj.atom (some d.dual)))))) (((Word.whiskerL ((Obj.atom
    none)) (Word.assocInv ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual))) ((Obj.atom (some A))))).comp
    (Word.whiskerL ((Obj.atom none)) (Word.whiskerR (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom (some
    d.dual)))) ((Obj.atom (some A)))))).comp (Word.whiskerL ((Obj.atom none)) (Word.assoc ((Obj.atom (some d.dual)))
    ((Obj.atom (some d.dual))) ((Obj.atom (some A)))))))) (wt := (icTgt (Word.whiskerL ((Obj.atom (some A)))
    (Word.whiskerL ((Obj.atom (some d.dual))) (Word.braid ((Obj.atom (some A))) ((Obj.atom (some d.dual))))))
    (((Word.whiskerL ((Obj.atom none)) (Word.assocInv ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual)))
    ((Obj.atom (some A))))).comp (Word.whiskerL ((Obj.atom none)) (Word.whiskerR (Word.braid ((Obj.atom (some
    d.dual))) ((Obj.atom (some d.dual)))) ((Obj.atom (some A)))))).comp (Word.whiskerL ((Obj.atom none)) (Word.assoc
    ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual))) ((Obj.atom (some A)))))))) ?_ _ _ _ _
    exact IsModif.whiskerLeft (Word.transport f _) (IsModif.whiskerRight (xcLS1_ladder_ic f (Word.whiskerL ((Obj.atom
      (some A))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.braid ((Obj.atom (some A))) ((Obj.atom (some
      d.dual)))))) (((Word.whiskerL ((Obj.atom none)) (Word.assocInv ((Obj.atom (some d.dual))) ((Obj.atom (some
      d.dual))) ((Obj.atom (some A))))).comp (Word.whiskerL ((Obj.atom none)) (Word.whiskerR (Word.braid ((Obj.atom
      (some d.dual))) ((Obj.atom (some d.dual)))) ((Obj.atom (some A)))))).comp (Word.whiskerL ((Obj.atom none))
      (Word.assoc ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual))) ((Obj.atom (some A))))))) (Word.transport f
      _))
  · refine xcLS1_ladder_rung f _ _ _ _ (ws := (icSrc (Word.whiskerL ((Obj.atom (some A))) (Word.whiskerL ((Obj.atom
    (some d.dual))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.braid ((Obj.atom (some A))) ((Obj.atom none))))))
    (((Word.assocInv ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual))) ((Obj.atom (some A)))).comp (Word.whiskerR
    (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual)))) ((Obj.atom (some A))))).comp (Word.assoc
    ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual))) ((Obj.atom (some A))))))) (wt := (icTgt (Word.whiskerL
    ((Obj.atom (some A))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some d.dual)))
    (Word.braid ((Obj.atom (some A))) ((Obj.atom none)))))) (((Word.assocInv ((Obj.atom (some d.dual))) ((Obj.atom
    (some d.dual))) ((Obj.atom (some A)))).comp (Word.whiskerR (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom
    (some d.dual)))) ((Obj.atom (some A))))).comp (Word.assoc ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual)))
    ((Obj.atom (some A))))))) ?_ _ _ _ _
    exact IsModif.whiskerLeft (Word.transport f _) (IsModif.whiskerRight (xcLS1_ladder_ic f (Word.whiskerL ((Obj.atom
      (some A))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.braid
      ((Obj.atom (some A))) ((Obj.atom none)))))) (((Word.assocInv ((Obj.atom (some d.dual))) ((Obj.atom (some
      d.dual))) ((Obj.atom (some A)))).comp (Word.whiskerR (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom (some
      d.dual)))) ((Obj.atom (some A))))).comp (Word.assoc ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual)))
      ((Obj.atom (some A)))))) (Word.transport f _))
  · refine xcLS1_ladder_rung f _ _ _ _ (ws := (icSrc (Word.whiskerL ((Obj.atom (some A))) (Word.whiskerL ((Obj.atom
    (some d.dual))) (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom none))))) (((Word.whiskerL ((Obj.atom (some
    A))) (Word.assocInv ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual))) ((Obj.atom (some A))))).comp
    (Word.whiskerL ((Obj.atom (some A))) (Word.whiskerR (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom (some
    d.dual)))) ((Obj.atom (some A)))))).comp (Word.whiskerL ((Obj.atom (some A))) (Word.assoc ((Obj.atom (some
    d.dual))) ((Obj.atom (some d.dual))) ((Obj.atom (some A)))))))) (wt := (icTgt (Word.whiskerL ((Obj.atom (some
    A))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom none)))))
    (((Word.whiskerL ((Obj.atom (some A))) (Word.assocInv ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual)))
    ((Obj.atom (some A))))).comp (Word.whiskerL ((Obj.atom (some A))) (Word.whiskerR (Word.braid ((Obj.atom (some
    d.dual))) ((Obj.atom (some d.dual)))) ((Obj.atom (some A)))))).comp (Word.whiskerL ((Obj.atom (some A)))
    (Word.assoc ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual))) ((Obj.atom (some A)))))))) ?_ _ _ _ _
    exact IsModif.whiskerLeft (Word.transport f _) (IsModif.whiskerRight (xcLS1_ladder_ic f (Word.whiskerL ((Obj.atom
      (some A))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom
      none))))) (((Word.whiskerL ((Obj.atom (some A))) (Word.assocInv ((Obj.atom (some d.dual))) ((Obj.atom (some
      d.dual))) ((Obj.atom (some A))))).comp (Word.whiskerL ((Obj.atom (some A))) (Word.whiskerR (Word.braid
      ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual)))) ((Obj.atom (some A)))))).comp (Word.whiskerL ((Obj.atom
      (some A))) (Word.assoc ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual))) ((Obj.atom (some A)))))))
      (Word.transport f _))
  · refine xcLS1_ladder_rung f _ _ _ _ (ws := (icSrc (Word.whiskerL ((Obj.atom (some A))) (Word.whiskerL ((Obj.atom
    (some d.dual))) (Word.whiskerL ((Obj.atom none)) (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom (some A)))))))
    (((Word.assocInv ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual))) ((Obj.atom (some A)))).comp (Word.whiskerR
    (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual)))) ((Obj.atom (some A))))).comp (Word.assoc
    ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual))) ((Obj.atom (some A))))))) (wt := (icTgt (Word.whiskerL
    ((Obj.atom (some A))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom none)) (Word.braid
    ((Obj.atom (some d.dual))) ((Obj.atom (some A))))))) (((Word.assocInv ((Obj.atom (some d.dual))) ((Obj.atom (some
    d.dual))) ((Obj.atom (some A)))).comp (Word.whiskerR (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom (some
    d.dual)))) ((Obj.atom (some A))))).comp (Word.assoc ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual)))
    ((Obj.atom (some A))))))) ?_ _ _ _ _
    exact IsModif.whiskerLeft (Word.transport f _) (IsModif.whiskerRight (xcLS1_ladder_ic f (Word.whiskerL ((Obj.atom
      (some A))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom none)) (Word.braid ((Obj.atom
      (some d.dual))) ((Obj.atom (some A))))))) (((Word.assocInv ((Obj.atom (some d.dual))) ((Obj.atom (some
      d.dual))) ((Obj.atom (some A)))).comp (Word.whiskerR (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom (some
      d.dual)))) ((Obj.atom (some A))))).comp (Word.assoc ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual)))
      ((Obj.atom (some A)))))) (Word.transport f _))

end

end TwoDualizableData

end Cattrace
