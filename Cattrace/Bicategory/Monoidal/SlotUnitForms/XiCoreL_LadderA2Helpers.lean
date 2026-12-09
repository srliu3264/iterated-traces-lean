import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TmplA2_4
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1LadderRungs

/-! # `XiCoreL_LadderA2Helpers`: the four quarters of the transport ladder of Compare A2 (helpers of `xL_ladderA2`)

Helpers of the G3 core `XiCoreL_LadderA2` (`xL_ladderA2`, CORES_L.md §3.4), prefix `xL_ladderA2_`. The ladder is the
vertical
pasting (`IsModif.trans'`) of one modification square per factor of the slot's Compare A2 chain `xL_tmplA2`, along
the transport
`Word.transport f` of the hole-words by any 1-cell `f` on the hole. Every rung is G2's toolkit
`XiCoreL_S1LadderRungs`:
`xcLS1_ladder_rung` turns the square of a factor's atom in context into the square of the `rebrConj` factor (the
bookkeeping `rebr`s
by `rebr_transport`); the atoms of Compare A2 are the sixteen interchanges of `G1` with a letter (rules A17–A32),
whose squares are
`xcLS1_ladder_ic` (transport commutes with `icW' u v` for any two hole-words), in their composition contexts by
`IsModif.whiskerLeft`/`IsModif.whiskerRight` with the transports of the context words. The quarters
`xL_ladderA2_p1`–`xL_ladderA2_p4` are
the ladders of `xL_tmplA2_1`–`xL_tmplA2_4`, each four rungs, stated for any `f`; `xL_ladderA2` pastes them at `f =
xL_srcInsA2 d`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-! ### The four quarters of the ladder, along any 1-cell on the hole -/

/-- The transport ladder over factors 1–4 of Compare A2 (`xL_tmplA2_1`, rules A17–A20), along any 1-cell `f` on the
hole: each factor is a rung (`xcLS1_ladder_rung`) whose atom square is the interchange square `xcLS1_ladder_ic` in its
composition context (`IsModif.whiskerLeft`/`whiskerRight` by the transports of the context words); the four rungs are
pasted
vertically (`IsModif.trans'`). -/
theorem xL_ladderA2_p1 (d : TwoDualizableData A) {H H' : B} (f : H ⟶ H') :
    IsModif (Word.transport f (xL_A2W0 d)) (Word.transport f (xL_A2W4 d))
      (xL_tmplA2_1 d H').hom (xL_tmplA2_1 d H).hom := by
  unfold xL_tmplA2_1
  simp only [Iso.trans_hom]
  refine (IsModif.trans' (n' := Word.transport f (xL_A2W1 d)) ?_ (IsModif.trans' (n' := Word.transport f (xL_A2W2 d))
    ?_ (IsModif.trans' (n' := Word.transport f (xL_A2W3 d)) ?_ ?_)))
  · refine xcLS1_ladder_rung f _ _ _ _ (ws := (icSrc (Word.whiskerL ((Obj.atom (some A))) (Word.braid ((Obj.atom
      (some d.dual))) ((Obj.atom none)))) (((Word.assocInv ((Obj.atom (some A))) ((Obj.atom (some d.dual)))
      (((Obj.atom (some d.dual))).tensor (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A)))))).comp
      (Word.whiskerR (Word.braid ((Obj.atom (some A))) ((Obj.atom (some d.dual)))) (((Obj.atom (some d.dual))).tensor
      (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A))))))).comp (Word.assoc ((Obj.atom (some d.dual)))
      ((Obj.atom (some A))) (((Obj.atom (some d.dual))).tensor (((Obj.atom (some d.dual))).tensor ((Obj.atom (some
      A))))))))) (wt := (icTgt (Word.whiskerL ((Obj.atom (some A))) (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom
      none)))) (((Word.assocInv ((Obj.atom (some A))) ((Obj.atom (some d.dual))) (((Obj.atom (some d.dual))).tensor
      (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A)))))).comp (Word.whiskerR (Word.braid ((Obj.atom (some
      A))) ((Obj.atom (some d.dual)))) (((Obj.atom (some d.dual))).tensor (((Obj.atom (some d.dual))).tensor
      ((Obj.atom (some A))))))).comp (Word.assoc ((Obj.atom (some d.dual))) ((Obj.atom (some A))) (((Obj.atom (some
      d.dual))).tensor (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A))))))))) ?_ _ _ _ _
    exact IsModif.whiskerLeft (Word.transport f _) (IsModif.whiskerRight (xcLS1_ladder_ic f (Word.whiskerL ((Obj.atom
      (some A))) (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom none)))) (((Word.assocInv ((Obj.atom (some A)))
      ((Obj.atom (some d.dual))) (((Obj.atom (some d.dual))).tensor (((Obj.atom (some d.dual))).tensor ((Obj.atom
      (some A)))))).comp (Word.whiskerR (Word.braid ((Obj.atom (some A))) ((Obj.atom (some d.dual)))) (((Obj.atom
      (some d.dual))).tensor (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A))))))).comp (Word.assoc ((Obj.atom
      (some d.dual))) ((Obj.atom (some A))) (((Obj.atom (some d.dual))).tensor (((Obj.atom (some d.dual))).tensor
      ((Obj.atom (some A)))))))) (Word.transport f _))
  · refine xcLS1_ladder_rung f _ _ _ _ (ws := (icSrc (Word.whiskerL ((Obj.atom (some A))) (Word.braid ((Obj.atom
      (some d.dual))) ((Obj.atom none)))) (((Word.whiskerL ((Obj.atom (some A))) (Word.assocInv ((Obj.atom (some
      d.dual))) ((Obj.atom (some d.dual))) (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A)))))).comp
      (Word.whiskerL ((Obj.atom (some A))) (Word.whiskerR (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom (some
      d.dual)))) (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A))))))).comp (Word.whiskerL ((Obj.atom (some
      A))) (Word.assoc ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual))) (((Obj.atom (some d.dual))).tensor
      ((Obj.atom (some A))))))))) (wt := (icTgt (Word.whiskerL ((Obj.atom (some A))) (Word.braid ((Obj.atom (some
      d.dual))) ((Obj.atom none)))) (((Word.whiskerL ((Obj.atom (some A))) (Word.assocInv ((Obj.atom (some d.dual)))
      ((Obj.atom (some d.dual))) (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A)))))).comp (Word.whiskerL
      ((Obj.atom (some A))) (Word.whiskerR (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual))))
      (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A))))))).comp (Word.whiskerL ((Obj.atom (some A)))
      (Word.assoc ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual))) (((Obj.atom (some d.dual))).tensor ((Obj.atom
      (some A))))))))) ?_ _ _ _ _
    exact IsModif.whiskerLeft (Word.transport f _) (IsModif.whiskerRight (xcLS1_ladder_ic f (Word.whiskerL ((Obj.atom
      (some A))) (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom none)))) (((Word.whiskerL ((Obj.atom (some A)))
      (Word.assocInv ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual))) (((Obj.atom (some d.dual))).tensor
      ((Obj.atom (some A)))))).comp (Word.whiskerL ((Obj.atom (some A))) (Word.whiskerR (Word.braid ((Obj.atom (some
      d.dual))) ((Obj.atom (some d.dual)))) (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A))))))).comp
      (Word.whiskerL ((Obj.atom (some A))) (Word.assoc ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual)))
      (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A)))))))) (Word.transport f _))
  · refine xcLS1_ladder_rung f _ _ _ _ (ws := (icSrc (Word.whiskerL ((Obj.atom (some A))) (Word.whiskerL ((Obj.atom
      none)) (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual)))))) (((Word.whiskerL ((Obj.atom (some
      d.dual))) (Word.assocInv ((Obj.atom (some A))) ((Obj.atom (some A))) ((Obj.atom (some d.dual))))).comp
      (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerR (Word.braid ((Obj.atom (some A))) ((Obj.atom (some
      A)))) ((Obj.atom (some d.dual)))))).comp (Word.whiskerL ((Obj.atom (some d.dual))) (Word.assoc ((Obj.atom (some
      A))) ((Obj.atom (some A))) ((Obj.atom (some d.dual)))))))) (wt := (icTgt (Word.whiskerL ((Obj.atom (some A)))
      (Word.whiskerL ((Obj.atom none)) (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual))))))
      (((Word.whiskerL ((Obj.atom (some d.dual))) (Word.assocInv ((Obj.atom (some A))) ((Obj.atom (some A)))
      ((Obj.atom (some d.dual))))).comp (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerR (Word.braid
      ((Obj.atom (some A))) ((Obj.atom (some A)))) ((Obj.atom (some d.dual)))))).comp (Word.whiskerL ((Obj.atom (some
      d.dual))) (Word.assoc ((Obj.atom (some A))) ((Obj.atom (some A))) ((Obj.atom (some d.dual)))))))) ?_ _ _ _ _
    exact IsModif.whiskerLeft (Word.transport f _) (IsModif.whiskerRight (xcLS1_ladder_ic f (Word.whiskerL ((Obj.atom
      (some A))) (Word.whiskerL ((Obj.atom none)) (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom (some
      d.dual)))))) (((Word.whiskerL ((Obj.atom (some d.dual))) (Word.assocInv ((Obj.atom (some A))) ((Obj.atom (some
      A))) ((Obj.atom (some d.dual))))).comp (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerR (Word.braid
      ((Obj.atom (some A))) ((Obj.atom (some A)))) ((Obj.atom (some d.dual)))))).comp (Word.whiskerL ((Obj.atom (some
      d.dual))) (Word.assoc ((Obj.atom (some A))) ((Obj.atom (some A))) ((Obj.atom (some d.dual)))))))
      (Word.transport f _))
  · refine xcLS1_ladder_rung f _ _ _ _ (ws := (icSrc (Word.whiskerL ((Obj.atom (some A))) (Word.whiskerL ((Obj.atom
      none)) (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual)))))) (Word.whiskerL ((Obj.atom (some
      d.dual))) (Word.whiskerL ((Obj.atom (some A))) (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom (some
      A)))))))) (wt := (icTgt (Word.whiskerL ((Obj.atom (some A))) (Word.whiskerL ((Obj.atom none)) (Word.braid
      ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual)))))) (Word.whiskerL ((Obj.atom (some d.dual)))
      (Word.whiskerL ((Obj.atom (some A))) (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom (some A)))))))) ?_ _ _ _
      _
    exact IsModif.whiskerLeft (Word.transport f _) (IsModif.whiskerRight (xcLS1_ladder_ic f (Word.whiskerL ((Obj.atom
      (some A))) (Word.whiskerL ((Obj.atom none)) (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom (some
      d.dual)))))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some A))) (Word.braid
      ((Obj.atom (some d.dual))) ((Obj.atom (some A))))))) (Word.transport f _))

/-- The transport ladder over factors 5–8 of Compare A2 (`xL_tmplA2_2`, rules A21–A24), along any 1-cell `f` on the
hole: each factor is a rung (`xcLS1_ladder_rung`) whose atom square is the interchange square `xcLS1_ladder_ic` in its
composition context (`IsModif.whiskerLeft`/`whiskerRight` by the transports of the context words); the four rungs are
pasted
vertically (`IsModif.trans'`). -/
theorem xL_ladderA2_p2 (d : TwoDualizableData A) {H H' : B} (f : H ⟶ H') :
    IsModif (Word.transport f (xL_A2W4 d)) (Word.transport f (xL_A2W8 d))
      (xL_tmplA2_2 d H').hom (xL_tmplA2_2 d H).hom := by
  unfold xL_tmplA2_2
  simp only [Iso.trans_hom]
  refine (IsModif.trans' (n' := Word.transport f (xL_A2W5 d)) ?_ (IsModif.trans' (n' := Word.transport f (xL_A2W6 d))
    ?_ (IsModif.trans' (n' := Word.transport f (xL_A2W7 d)) ?_ ?_)))
  · refine xcLS1_ladder_rung f _ _ _ _ (ws := (icSrc (Word.whiskerL ((Obj.atom (some A))) (Word.whiskerL ((Obj.atom
      none)) (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual)))))) (((Word.assocInv ((Obj.atom (some
      A))) ((Obj.atom (some d.dual))) (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A))))).comp (Word.whiskerR
      (Word.braid ((Obj.atom (some A))) ((Obj.atom (some d.dual)))) (((Obj.atom (some d.dual))).tensor ((Obj.atom
      (some A)))))).comp (Word.assoc ((Obj.atom (some d.dual))) ((Obj.atom (some A))) (((Obj.atom (some
      d.dual))).tensor ((Obj.atom (some A)))))))) (wt := (icTgt (Word.whiskerL ((Obj.atom (some A))) (Word.whiskerL
      ((Obj.atom none)) (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual)))))) (((Word.assocInv
      ((Obj.atom (some A))) ((Obj.atom (some d.dual))) (((Obj.atom (some d.dual))).tensor ((Obj.atom (some
      A))))).comp (Word.whiskerR (Word.braid ((Obj.atom (some A))) ((Obj.atom (some d.dual)))) (((Obj.atom (some
      d.dual))).tensor ((Obj.atom (some A)))))).comp (Word.assoc ((Obj.atom (some d.dual))) ((Obj.atom (some A)))
      (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A)))))))) ?_ _ _ _ _
    exact IsModif.whiskerLeft (Word.transport f _) (IsModif.whiskerRight (xcLS1_ladder_ic f (Word.whiskerL ((Obj.atom
      (some A))) (Word.whiskerL ((Obj.atom none)) (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom (some
      d.dual)))))) (((Word.assocInv ((Obj.atom (some A))) ((Obj.atom (some d.dual))) (((Obj.atom (some
      d.dual))).tensor ((Obj.atom (some A))))).comp (Word.whiskerR (Word.braid ((Obj.atom (some A))) ((Obj.atom (some
      d.dual)))) (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A)))))).comp (Word.assoc ((Obj.atom (some
      d.dual))) ((Obj.atom (some A))) (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A))))))) (Word.transport f
      _))
  · refine xcLS1_ladder_rung f _ _ _ _ (ws := (icSrc (Word.whiskerL ((Obj.atom (some A))) (Word.whiskerL ((Obj.atom
      none)) (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual)))))) (((Word.whiskerL ((Obj.atom (some
      A))) (Word.assocInv ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual))) ((Obj.atom (some A))))).comp
      (Word.whiskerL ((Obj.atom (some A))) (Word.whiskerR (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom (some
      d.dual)))) ((Obj.atom (some A)))))).comp (Word.whiskerL ((Obj.atom (some A))) (Word.assoc ((Obj.atom (some
      d.dual))) ((Obj.atom (some d.dual))) ((Obj.atom (some A)))))))) (wt := (icTgt (Word.whiskerL ((Obj.atom (some
      A))) (Word.whiskerL ((Obj.atom none)) (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual))))))
      (((Word.whiskerL ((Obj.atom (some A))) (Word.assocInv ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual)))
      ((Obj.atom (some A))))).comp (Word.whiskerL ((Obj.atom (some A))) (Word.whiskerR (Word.braid ((Obj.atom (some
      d.dual))) ((Obj.atom (some d.dual)))) ((Obj.atom (some A)))))).comp (Word.whiskerL ((Obj.atom (some A)))
      (Word.assoc ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual))) ((Obj.atom (some A)))))))) ?_ _ _ _ _
    exact IsModif.whiskerLeft (Word.transport f _) (IsModif.whiskerRight (xcLS1_ladder_ic f (Word.whiskerL ((Obj.atom
      (some A))) (Word.whiskerL ((Obj.atom none)) (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom (some
      d.dual)))))) (((Word.whiskerL ((Obj.atom (some A))) (Word.assocInv ((Obj.atom (some d.dual))) ((Obj.atom (some
      d.dual))) ((Obj.atom (some A))))).comp (Word.whiskerL ((Obj.atom (some A))) (Word.whiskerR (Word.braid
      ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual)))) ((Obj.atom (some A)))))).comp (Word.whiskerL ((Obj.atom
      (some A))) (Word.assoc ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual))) ((Obj.atom (some A)))))))
      (Word.transport f _))
  · refine xcLS1_ladder_rung f _ _ _ _ (ws := (icSrc (Word.braid ((Obj.atom (some A))) ((Obj.atom none)))
      (((Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom
      (some d.dual))) (Word.assocInv ((Obj.atom (some A))) ((Obj.atom (some A))) ((Obj.atom (some d.dual))))))).comp
      (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom
      (some d.dual))) (Word.whiskerR (Word.braid ((Obj.atom (some A))) ((Obj.atom (some A)))) ((Obj.atom (some
      d.dual)))))))).comp (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some d.dual)))
      (Word.whiskerL ((Obj.atom (some d.dual))) (Word.assoc ((Obj.atom (some A))) ((Obj.atom (some A))) ((Obj.atom
      (some d.dual)))))))))) (wt := (icTgt (Word.braid ((Obj.atom (some A))) ((Obj.atom none))) (((Word.whiskerL
      ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some d.dual)))
      (Word.assocInv ((Obj.atom (some A))) ((Obj.atom (some A))) ((Obj.atom (some d.dual))))))).comp (Word.whiskerL
      ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some d.dual)))
      (Word.whiskerR (Word.braid ((Obj.atom (some A))) ((Obj.atom (some A)))) ((Obj.atom (some d.dual)))))))).comp
      (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom
      (some d.dual))) (Word.assoc ((Obj.atom (some A))) ((Obj.atom (some A))) ((Obj.atom (some d.dual)))))))))) ?_ _
      _ _ _
    exact IsModif.whiskerLeft (Word.transport f _) (IsModif.whiskerRight (xcLS1_ladder_ic f (Word.braid ((Obj.atom
      (some A))) ((Obj.atom none))) (((Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some
      d.dual))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.assocInv ((Obj.atom (some A))) ((Obj.atom (some A)))
      ((Obj.atom (some d.dual))))))).comp (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some
      d.dual))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerR (Word.braid ((Obj.atom (some A))) ((Obj.atom
      (some A)))) ((Obj.atom (some d.dual)))))))).comp (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL
      ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.assoc ((Obj.atom (some A)))
      ((Obj.atom (some A))) ((Obj.atom (some d.dual))))))))) (Word.transport f _))
  · refine xcLS1_ladder_rung f _ _ _ _ (ws := (icSrc (Word.braid ((Obj.atom (some A))) ((Obj.atom none)))
      (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom
      (some d.dual))) (Word.whiskerL ((Obj.atom (some A))) (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom (some
      A)))))))))) (wt := (icTgt (Word.braid ((Obj.atom (some A))) ((Obj.atom none))) (Word.whiskerL ((Obj.atom (some
      d.dual))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL
      ((Obj.atom (some A))) (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom (some A)))))))))) ?_ _ _ _ _
    exact IsModif.whiskerLeft (Word.transport f _) (IsModif.whiskerRight (xcLS1_ladder_ic f (Word.braid ((Obj.atom
      (some A))) ((Obj.atom none))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some
      d.dual))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some A))) (Word.braid ((Obj.atom
      (some d.dual))) ((Obj.atom (some A))))))))) (Word.transport f _))

/-- The transport ladder over factors 9–12 of Compare A2 (`xL_tmplA2_3`, rules A25–A28), along any 1-cell `f` on the
hole: each factor is a rung (`xcLS1_ladder_rung`) whose atom square is the interchange square `xcLS1_ladder_ic` in its
composition context (`IsModif.whiskerLeft`/`whiskerRight` by the transports of the context words); the four rungs are
pasted
vertically (`IsModif.trans'`). -/
theorem xL_ladderA2_p3 (d : TwoDualizableData A) {H H' : B} (f : H ⟶ H') :
    IsModif (Word.transport f (xL_A2W8 d)) (Word.transport f (xL_A2W12 d))
      (xL_tmplA2_3 d H').hom (xL_tmplA2_3 d H).hom := by
  unfold xL_tmplA2_3
  simp only [Iso.trans_hom]
  refine (IsModif.trans' (n' := Word.transport f (xL_A2W9 d)) ?_ (IsModif.trans' (n' := Word.transport f (xL_A2W10
    d)) ?_ (IsModif.trans' (n' := Word.transport f (xL_A2W11 d)) ?_ ?_)))
  · refine xcLS1_ladder_rung f _ _ _ _ (ws := (icSrc (Word.braid ((Obj.atom (some A))) ((Obj.atom none)))
      (((Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.assocInv ((Obj.atom
      (some A))) ((Obj.atom (some d.dual))) (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A))))))).comp
      (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerR (Word.braid
      ((Obj.atom (some A))) ((Obj.atom (some d.dual)))) (((Obj.atom (some d.dual))).tensor ((Obj.atom (some
      A)))))))).comp (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.assoc
      ((Obj.atom (some d.dual))) ((Obj.atom (some A))) (((Obj.atom (some d.dual))).tensor ((Obj.atom (some
      A)))))))))) (wt := (icTgt (Word.braid ((Obj.atom (some A))) ((Obj.atom none))) (((Word.whiskerL ((Obj.atom
      (some d.dual))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.assocInv ((Obj.atom (some A))) ((Obj.atom (some
      d.dual))) (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A))))))).comp (Word.whiskerL ((Obj.atom (some
      d.dual))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerR (Word.braid ((Obj.atom (some A))) ((Obj.atom
      (some d.dual)))) (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A)))))))).comp (Word.whiskerL ((Obj.atom
      (some d.dual))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.assoc ((Obj.atom (some d.dual))) ((Obj.atom
      (some A))) (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A)))))))))) ?_ _ _ _ _
    exact IsModif.whiskerLeft (Word.transport f _) (IsModif.whiskerRight (xcLS1_ladder_ic f (Word.braid ((Obj.atom
      (some A))) ((Obj.atom none))) (((Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some
      d.dual))) (Word.assocInv ((Obj.atom (some A))) ((Obj.atom (some d.dual))) (((Obj.atom (some d.dual))).tensor
      ((Obj.atom (some A))))))).comp (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some
      d.dual))) (Word.whiskerR (Word.braid ((Obj.atom (some A))) ((Obj.atom (some d.dual)))) (((Obj.atom (some
      d.dual))).tensor ((Obj.atom (some A)))))))).comp (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL
      ((Obj.atom (some d.dual))) (Word.assoc ((Obj.atom (some d.dual))) ((Obj.atom (some A))) (((Obj.atom (some
      d.dual))).tensor ((Obj.atom (some A))))))))) (Word.transport f _))
  · refine xcLS1_ladder_rung f _ _ _ _ (ws := (icSrc (Word.braid ((Obj.atom (some A))) ((Obj.atom none)))
      (((Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom
      (some A))) (Word.assocInv ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual))) ((Obj.atom (some A))))))).comp
      (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom
      (some A))) (Word.whiskerR (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual)))) ((Obj.atom (some
      A)))))))).comp (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some d.dual)))
      (Word.whiskerL ((Obj.atom (some A))) (Word.assoc ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual)))
      ((Obj.atom (some A)))))))))) (wt := (icTgt (Word.braid ((Obj.atom (some A))) ((Obj.atom none)))
      (((Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom
      (some A))) (Word.assocInv ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual))) ((Obj.atom (some A))))))).comp
      (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom
      (some A))) (Word.whiskerR (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual)))) ((Obj.atom (some
      A)))))))).comp (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some d.dual)))
      (Word.whiskerL ((Obj.atom (some A))) (Word.assoc ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual)))
      ((Obj.atom (some A)))))))))) ?_ _ _ _ _
    exact IsModif.whiskerLeft (Word.transport f _) (IsModif.whiskerRight (xcLS1_ladder_ic f (Word.braid ((Obj.atom
      (some A))) ((Obj.atom none))) (((Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some
      d.dual))) (Word.whiskerL ((Obj.atom (some A))) (Word.assocInv ((Obj.atom (some d.dual))) ((Obj.atom (some
      d.dual))) ((Obj.atom (some A))))))).comp (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom
      (some d.dual))) (Word.whiskerL ((Obj.atom (some A))) (Word.whiskerR (Word.braid ((Obj.atom (some d.dual)))
      ((Obj.atom (some d.dual)))) ((Obj.atom (some A)))))))).comp (Word.whiskerL ((Obj.atom (some d.dual)))
      (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some A))) (Word.assoc ((Obj.atom (some
      d.dual))) ((Obj.atom (some d.dual))) ((Obj.atom (some A))))))))) (Word.transport f _))
  · refine xcLS1_ladder_rung f _ _ _ _ (ws := (icSrc (Word.braid ((Obj.atom (some A))) ((Obj.atom none)))
      (((Word.assocInv ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual))) (((Obj.atom (some A))).tensor
      (((Obj.atom (some d.dual))).tensor (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A))))))).comp
      (Word.whiskerR (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual)))) (((Obj.atom (some A))).tensor
      (((Obj.atom (some d.dual))).tensor (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A)))))))).comp
      (Word.assoc ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual))) (((Obj.atom (some A))).tensor (((Obj.atom
      (some d.dual))).tensor (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A)))))))))) (wt := (icTgt
      (Word.braid ((Obj.atom (some A))) ((Obj.atom none))) (((Word.assocInv ((Obj.atom (some d.dual))) ((Obj.atom
      (some d.dual))) (((Obj.atom (some A))).tensor (((Obj.atom (some d.dual))).tensor (((Obj.atom (some
      d.dual))).tensor ((Obj.atom (some A))))))).comp (Word.whiskerR (Word.braid ((Obj.atom (some d.dual)))
      ((Obj.atom (some d.dual)))) (((Obj.atom (some A))).tensor (((Obj.atom (some d.dual))).tensor (((Obj.atom (some
      d.dual))).tensor ((Obj.atom (some A)))))))).comp (Word.assoc ((Obj.atom (some d.dual))) ((Obj.atom (some
      d.dual))) (((Obj.atom (some A))).tensor (((Obj.atom (some d.dual))).tensor (((Obj.atom (some d.dual))).tensor
      ((Obj.atom (some A)))))))))) ?_ _ _ _ _
    exact IsModif.whiskerLeft (Word.transport f _) (IsModif.whiskerRight (xcLS1_ladder_ic f (Word.braid ((Obj.atom
      (some A))) ((Obj.atom none))) (((Word.assocInv ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual)))
      (((Obj.atom (some A))).tensor (((Obj.atom (some d.dual))).tensor (((Obj.atom (some d.dual))).tensor ((Obj.atom
      (some A))))))).comp (Word.whiskerR (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual))))
      (((Obj.atom (some A))).tensor (((Obj.atom (some d.dual))).tensor (((Obj.atom (some d.dual))).tensor ((Obj.atom
      (some A)))))))).comp (Word.assoc ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual))) (((Obj.atom (some
      A))).tensor (((Obj.atom (some d.dual))).tensor (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A)))))))))
      (Word.transport f _))
  · refine xcLS1_ladder_rung f _ _ _ _ (ws := (icSrc (Word.braid ((Obj.atom (some A))) ((Obj.atom none)))
      (((Word.whiskerL ((Obj.atom (some d.dual))) (Word.assocInv ((Obj.atom (some A))) ((Obj.atom (some d.dual)))
      (((Obj.atom (some d.dual))).tensor (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A))))))).comp
      (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerR (Word.braid ((Obj.atom (some A))) ((Obj.atom (some
      d.dual)))) (((Obj.atom (some d.dual))).tensor (((Obj.atom (some d.dual))).tensor ((Obj.atom (some
      A)))))))).comp (Word.whiskerL ((Obj.atom (some d.dual))) (Word.assoc ((Obj.atom (some d.dual))) ((Obj.atom
      (some A))) (((Obj.atom (some d.dual))).tensor (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A))))))))))
      (wt := (icTgt (Word.braid ((Obj.atom (some A))) ((Obj.atom none))) (((Word.whiskerL ((Obj.atom (some d.dual)))
      (Word.assocInv ((Obj.atom (some A))) ((Obj.atom (some d.dual))) (((Obj.atom (some d.dual))).tensor (((Obj.atom
      (some d.dual))).tensor ((Obj.atom (some A))))))).comp (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerR
      (Word.braid ((Obj.atom (some A))) ((Obj.atom (some d.dual)))) (((Obj.atom (some d.dual))).tensor (((Obj.atom
      (some d.dual))).tensor ((Obj.atom (some A)))))))).comp (Word.whiskerL ((Obj.atom (some d.dual))) (Word.assoc
      ((Obj.atom (some d.dual))) ((Obj.atom (some A))) (((Obj.atom (some d.dual))).tensor (((Obj.atom (some
      d.dual))).tensor ((Obj.atom (some A)))))))))) ?_ _ _ _ _
    exact IsModif.whiskerLeft (Word.transport f _) (IsModif.whiskerRight (xcLS1_ladder_ic f (Word.braid ((Obj.atom
      (some A))) ((Obj.atom none))) (((Word.whiskerL ((Obj.atom (some d.dual))) (Word.assocInv ((Obj.atom (some A)))
      ((Obj.atom (some d.dual))) (((Obj.atom (some d.dual))).tensor (((Obj.atom (some d.dual))).tensor ((Obj.atom
      (some A))))))).comp (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerR (Word.braid ((Obj.atom (some A)))
      ((Obj.atom (some d.dual)))) (((Obj.atom (some d.dual))).tensor (((Obj.atom (some d.dual))).tensor ((Obj.atom
      (some A)))))))).comp (Word.whiskerL ((Obj.atom (some d.dual))) (Word.assoc ((Obj.atom (some d.dual)))
      ((Obj.atom (some A))) (((Obj.atom (some d.dual))).tensor (((Obj.atom (some d.dual))).tensor ((Obj.atom (some
      A))))))))) (Word.transport f _))

/-- The transport ladder over factors 13–16 of Compare A2 (`xL_tmplA2_4`, rules A29–A32), along any 1-cell `f` on the
hole: each factor is a rung (`xcLS1_ladder_rung`) whose atom square is the interchange square `xcLS1_ladder_ic` in its
composition context (`IsModif.whiskerLeft`/`whiskerRight` by the transports of the context words); the four rungs are
pasted
vertically (`IsModif.trans'`). -/
theorem xL_ladderA2_p4 (d : TwoDualizableData A) {H H' : B} (f : H ⟶ H') :
    IsModif (Word.transport f (xL_A2W12 d)) (Word.transport f (xL_A2W16 d))
      (xL_tmplA2_4 d H').hom (xL_tmplA2_4 d H).hom := by
  unfold xL_tmplA2_4
  simp only [Iso.trans_hom]
  refine (IsModif.trans' (n' := Word.transport f (xL_A2W13 d)) ?_ (IsModif.trans' (n' := Word.transport f (xL_A2W14
    d)) ?_ (IsModif.trans' (n' := Word.transport f (xL_A2W15 d)) ?_ ?_)))
  · refine xcLS1_ladder_rung f _ _ _ _ (ws := (icSrc (Word.braid ((Obj.atom (some A))) ((Obj.atom none)))
      (((Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some A))) (Word.assocInv ((Obj.atom
      (some d.dual))) ((Obj.atom (some d.dual))) (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A))))))).comp
      (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some A))) (Word.whiskerR (Word.braid
      ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual)))) (((Obj.atom (some d.dual))).tensor ((Obj.atom (some
      A)))))))).comp (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some A))) (Word.assoc
      ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual))) (((Obj.atom (some d.dual))).tensor ((Obj.atom (some
      A)))))))))) (wt := (icTgt (Word.braid ((Obj.atom (some A))) ((Obj.atom none))) (((Word.whiskerL ((Obj.atom
      (some d.dual))) (Word.whiskerL ((Obj.atom (some A))) (Word.assocInv ((Obj.atom (some d.dual))) ((Obj.atom (some
      d.dual))) (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A))))))).comp (Word.whiskerL ((Obj.atom (some
      d.dual))) (Word.whiskerL ((Obj.atom (some A))) (Word.whiskerR (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom
      (some d.dual)))) (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A)))))))).comp (Word.whiskerL ((Obj.atom
      (some d.dual))) (Word.whiskerL ((Obj.atom (some A))) (Word.assoc ((Obj.atom (some d.dual))) ((Obj.atom (some
      d.dual))) (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A)))))))))) ?_ _ _ _ _
    exact IsModif.whiskerLeft (Word.transport f _) (IsModif.whiskerRight (xcLS1_ladder_ic f (Word.braid ((Obj.atom
      (some A))) ((Obj.atom none))) (((Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some A)))
      (Word.assocInv ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual))) (((Obj.atom (some d.dual))).tensor
      ((Obj.atom (some A))))))).comp (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some A)))
      (Word.whiskerR (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual)))) (((Obj.atom (some
      d.dual))).tensor ((Obj.atom (some A)))))))).comp (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL
      ((Obj.atom (some A))) (Word.assoc ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual))) (((Obj.atom (some
      d.dual))).tensor ((Obj.atom (some A))))))))) (Word.transport f _))
  · refine xcLS1_ladder_rung f _ _ _ _ (ws := (icSrc (Word.whiskerL ((Obj.atom none)) (Word.braid ((Obj.atom (some
      A))) ((Obj.atom (some d.dual))))) (((Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some
      d.dual))) (Word.assocInv ((Obj.atom (some A))) ((Obj.atom (some A))) ((Obj.atom (some d.dual)))))).comp
      (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerR (Word.braid
      ((Obj.atom (some A))) ((Obj.atom (some A)))) ((Obj.atom (some d.dual))))))).comp (Word.whiskerL ((Obj.atom
      (some d.dual))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.assoc ((Obj.atom (some A))) ((Obj.atom (some
      A))) ((Obj.atom (some d.dual))))))))) (wt := (icTgt (Word.whiskerL ((Obj.atom none)) (Word.braid ((Obj.atom
      (some A))) ((Obj.atom (some d.dual))))) (((Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom
      (some d.dual))) (Word.assocInv ((Obj.atom (some A))) ((Obj.atom (some A))) ((Obj.atom (some d.dual)))))).comp
      (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerR (Word.braid
      ((Obj.atom (some A))) ((Obj.atom (some A)))) ((Obj.atom (some d.dual))))))).comp (Word.whiskerL ((Obj.atom
      (some d.dual))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.assoc ((Obj.atom (some A))) ((Obj.atom (some
      A))) ((Obj.atom (some d.dual))))))))) ?_ _ _ _ _
    exact IsModif.whiskerLeft (Word.transport f _) (IsModif.whiskerRight (xcLS1_ladder_ic f (Word.whiskerL ((Obj.atom
      none)) (Word.braid ((Obj.atom (some A))) ((Obj.atom (some d.dual))))) (((Word.whiskerL ((Obj.atom (some
      d.dual))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.assocInv ((Obj.atom (some A))) ((Obj.atom (some A)))
      ((Obj.atom (some d.dual)))))).comp (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some
      d.dual))) (Word.whiskerR (Word.braid ((Obj.atom (some A))) ((Obj.atom (some A)))) ((Obj.atom (some
      d.dual))))))).comp (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some d.dual)))
      (Word.assoc ((Obj.atom (some A))) ((Obj.atom (some A))) ((Obj.atom (some d.dual)))))))) (Word.transport f _))
  · refine xcLS1_ladder_rung f _ _ _ _ (ws := (icSrc (Word.whiskerL ((Obj.atom none)) (Word.braid ((Obj.atom (some
      A))) ((Obj.atom (some d.dual))))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some
      d.dual))) (Word.whiskerL ((Obj.atom (some A))) (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom (some
      A))))))))) (wt := (icTgt (Word.whiskerL ((Obj.atom none)) (Word.braid ((Obj.atom (some A))) ((Obj.atom (some
      d.dual))))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL
      ((Obj.atom (some A))) (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom (some A))))))))) ?_ _ _ _ _
    exact IsModif.whiskerLeft (Word.transport f _) (IsModif.whiskerRight (xcLS1_ladder_ic f (Word.whiskerL ((Obj.atom
      none)) (Word.braid ((Obj.atom (some A))) ((Obj.atom (some d.dual))))) (Word.whiskerL ((Obj.atom (some d.dual)))
      (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some A))) (Word.braid ((Obj.atom (some
      d.dual))) ((Obj.atom (some A)))))))) (Word.transport f _))
  · refine xcLS1_ladder_rung f _ _ _ _ (ws := (icSrc (Word.whiskerL ((Obj.atom none)) (Word.braid ((Obj.atom (some
      A))) ((Obj.atom (some d.dual))))) (((Word.whiskerL ((Obj.atom (some d.dual))) (Word.assocInv ((Obj.atom (some
      A))) ((Obj.atom (some d.dual))) (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A)))))).comp (Word.whiskerL
      ((Obj.atom (some d.dual))) (Word.whiskerR (Word.braid ((Obj.atom (some A))) ((Obj.atom (some d.dual))))
      (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A))))))).comp (Word.whiskerL ((Obj.atom (some d.dual)))
      (Word.assoc ((Obj.atom (some d.dual))) ((Obj.atom (some A))) (((Obj.atom (some d.dual))).tensor ((Obj.atom
      (some A))))))))) (wt := (icTgt (Word.whiskerL ((Obj.atom none)) (Word.braid ((Obj.atom (some A))) ((Obj.atom
      (some d.dual))))) (((Word.whiskerL ((Obj.atom (some d.dual))) (Word.assocInv ((Obj.atom (some A))) ((Obj.atom
      (some d.dual))) (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A)))))).comp (Word.whiskerL ((Obj.atom
      (some d.dual))) (Word.whiskerR (Word.braid ((Obj.atom (some A))) ((Obj.atom (some d.dual)))) (((Obj.atom (some
      d.dual))).tensor ((Obj.atom (some A))))))).comp (Word.whiskerL ((Obj.atom (some d.dual))) (Word.assoc
      ((Obj.atom (some d.dual))) ((Obj.atom (some A))) (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A)))))))))
      ?_ _ _ _ _
    exact IsModif.whiskerLeft (Word.transport f _) (IsModif.whiskerRight (xcLS1_ladder_ic f (Word.whiskerL ((Obj.atom
      none)) (Word.braid ((Obj.atom (some A))) ((Obj.atom (some d.dual))))) (((Word.whiskerL ((Obj.atom (some
      d.dual))) (Word.assocInv ((Obj.atom (some A))) ((Obj.atom (some d.dual))) (((Obj.atom (some d.dual))).tensor
      ((Obj.atom (some A)))))).comp (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerR (Word.braid ((Obj.atom
      (some A))) ((Obj.atom (some d.dual)))) (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A))))))).comp
      (Word.whiskerL ((Obj.atom (some d.dual))) (Word.assoc ((Obj.atom (some d.dual))) ((Obj.atom (some A)))
      (((Obj.atom (some d.dual))).tensor ((Obj.atom (some A)))))))) (Word.transport f _))

end

end TwoDualizableData

end Cattrace
