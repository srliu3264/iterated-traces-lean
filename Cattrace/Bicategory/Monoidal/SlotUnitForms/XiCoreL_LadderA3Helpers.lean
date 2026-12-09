import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TmplA3_1
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1LadderRungs

/-! # `XiCoreL_LadderA3Helpers`: the pieces of the transport ladder of Compare A3 (helpers of `xL_ladderA3`)

Helpers of the G3 core `XiCoreL_LadderA3` (`xL_ladderA3`, CORES_L.md §3.4), prefix `xL_ladderA3_`. The ladder is the
vertical
pasting (`IsModif.trans'`) of one modification square per factor of the slot's Compare A3 chain `xL_tmplA3` (rules
A33–A35), along
the transport `Word.transport f` of the hole-words by any 1-cell `f` on the hole. Every rung is G2's toolkit
`XiCoreL_S1LadderRungs`:
`xcLS1_ladder_rung` turns the square of a factor's atom in context into the square of the `rebrConj` factor (the
bookkeeping `rebr`s
by `rebr_transport`); the atom squares are `xcLS1_ladder_ic` (the interchange of `G1` with a letter), lifted through
their tensor
contexts by `xcLS1_ladder_tlW`/`xcLS1_ladder_trW` where the template has them, and put into their composition
contexts by
`IsModif.whiskerLeft`/`IsModif.whiskerRight` with the transports of the context words. The pieces
`xL_ladderA3_p1`–`xL_ladderA3_p1` are the
ladders of `xL_tmplA3_1`–`xL_tmplA3_1`, stated for any `f`; `xL_ladderA3` pastes them at `f = xL_srcInsA3 d`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-! ### The pieces of the ladder, along any 1-cell on the hole -/

/-- The transport ladder over factors 1–3 of Compare A3 (`xL_tmplA3_1`, rules A33–A35), along any 1-cell `f` on the
hole: each factor is a rung (`xcLS1_ladder_rung`) whose atom square is the landed one of its kind in its contexts;
the rungs are
pasted vertically (`IsModif.trans'`). -/
theorem xL_ladderA3_p1 (d : TwoDualizableData A) {H H' : B} (f : H ⟶ H') :
    IsModif (Word.transport f (xL_A3W0 d)) (Word.transport f (xL_A3W3 d))
      (xL_tmplA3_1 d H').hom (xL_tmplA3_1 d H).hom := by
  unfold xL_tmplA3_1
  simp only [Iso.trans_hom]
  refine (IsModif.trans' (n' := Word.transport f (xL_A3W1 d)) ?_ (IsModif.trans' (n' := Word.transport f (xL_A3W2 d))
    ?_ ?_))
  · refine xcLS1_ladder_rung f _ _ _ _ (ws := (icSrc (Word.whiskerL ((Obj.atom none)) (Word.braid ((Obj.atom (some
      A))) ((Obj.atom (some d.dual))))) (((Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some
      A))) (Word.assocInv ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual))) ((Obj.atom (some A)))))).comp
      (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some A))) (Word.whiskerR (Word.braid
      ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual)))) ((Obj.atom (some A))))))).comp (Word.whiskerL ((Obj.atom
      (some d.dual))) (Word.whiskerL ((Obj.atom (some A))) (Word.assoc ((Obj.atom (some d.dual))) ((Obj.atom (some
      d.dual))) ((Obj.atom (some A))))))))) (wt := (icTgt (Word.whiskerL ((Obj.atom none)) (Word.braid ((Obj.atom
      (some A))) ((Obj.atom (some d.dual))))) (((Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom
      (some A))) (Word.assocInv ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual))) ((Obj.atom (some A)))))).comp
      (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some A))) (Word.whiskerR (Word.braid
      ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual)))) ((Obj.atom (some A))))))).comp (Word.whiskerL ((Obj.atom
      (some d.dual))) (Word.whiskerL ((Obj.atom (some A))) (Word.assoc ((Obj.atom (some d.dual))) ((Obj.atom (some
      d.dual))) ((Obj.atom (some A))))))))) ?_ _ _ _ _
    exact IsModif.whiskerLeft (Word.transport f _) (IsModif.whiskerRight (xcLS1_ladder_ic f (Word.whiskerL ((Obj.atom
      none)) (Word.braid ((Obj.atom (some A))) ((Obj.atom (some d.dual))))) (((Word.whiskerL ((Obj.atom (some
      d.dual))) (Word.whiskerL ((Obj.atom (some A))) (Word.assocInv ((Obj.atom (some d.dual))) ((Obj.atom (some
      d.dual))) ((Obj.atom (some A)))))).comp (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom
      (some A))) (Word.whiskerR (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual)))) ((Obj.atom (some
      A))))))).comp (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some A))) (Word.assoc
      ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual))) ((Obj.atom (some A)))))))) (Word.transport f _))
  · refine xcLS1_ladder_rung f _ _ _ _ (ws := (icSrc (Word.whiskerL ((Obj.atom none)) (Word.whiskerL ((Obj.atom (some
      d.dual))) (Word.whiskerL ((Obj.atom (some A))) (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom (some
      d.dual))))))) (((Word.assocInv ((Obj.atom (some A))) ((Obj.atom (some A))) ((Obj.atom (some d.dual)))).comp
      (Word.whiskerR (Word.braid ((Obj.atom (some A))) ((Obj.atom (some A)))) ((Obj.atom (some d.dual))))).comp
      (Word.assoc ((Obj.atom (some A))) ((Obj.atom (some A))) ((Obj.atom (some d.dual))))))) (wt := (icTgt
      (Word.whiskerL ((Obj.atom none)) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some A)))
      (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual))))))) (((Word.assocInv ((Obj.atom (some A)))
      ((Obj.atom (some A))) ((Obj.atom (some d.dual)))).comp (Word.whiskerR (Word.braid ((Obj.atom (some A)))
      ((Obj.atom (some A)))) ((Obj.atom (some d.dual))))).comp (Word.assoc ((Obj.atom (some A))) ((Obj.atom (some
      A))) ((Obj.atom (some d.dual))))))) ?_ _ _ _ _
    exact IsModif.whiskerLeft (Word.transport f _) (IsModif.whiskerRight (xcLS1_ladder_ic f (Word.whiskerL ((Obj.atom
      none)) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some A))) (Word.braid ((Obj.atom
      (some d.dual))) ((Obj.atom (some d.dual))))))) (((Word.assocInv ((Obj.atom (some A))) ((Obj.atom (some A)))
      ((Obj.atom (some d.dual)))).comp (Word.whiskerR (Word.braid ((Obj.atom (some A))) ((Obj.atom (some A))))
      ((Obj.atom (some d.dual))))).comp (Word.assoc ((Obj.atom (some A))) ((Obj.atom (some A))) ((Obj.atom (some
      d.dual)))))) (Word.transport f _))
  · refine xcLS1_ladder_rung f _ _ _ _ (ws := (icSrc (Word.whiskerL ((Obj.atom none)) (Word.whiskerL ((Obj.atom (some
      d.dual))) (Word.whiskerL ((Obj.atom (some A))) (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom (some
      d.dual))))))) (Word.whiskerL ((Obj.atom (some A))) (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom (some
      A))))))) (wt := (icTgt (Word.whiskerL ((Obj.atom none)) (Word.whiskerL ((Obj.atom (some d.dual)))
      (Word.whiskerL ((Obj.atom (some A))) (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom (some d.dual)))))))
      (Word.whiskerL ((Obj.atom (some A))) (Word.braid ((Obj.atom (some d.dual))) ((Obj.atom (some A))))))) ?_ _ _ _ _
    exact IsModif.whiskerLeft (Word.transport f _) (IsModif.whiskerRight (xcLS1_ladder_ic f (Word.whiskerL ((Obj.atom
      none)) (Word.whiskerL ((Obj.atom (some d.dual))) (Word.whiskerL ((Obj.atom (some A))) (Word.braid ((Obj.atom
      (some d.dual))) ((Obj.atom (some d.dual))))))) (Word.whiskerL ((Obj.atom (some A))) (Word.braid ((Obj.atom
      (some d.dual))) ((Obj.atom (some A)))))) (Word.transport f _))

end

end TwoDualizableData

end Cattrace
