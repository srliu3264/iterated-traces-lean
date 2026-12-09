import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblySlotXiProof1a
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblySlotXiProof1b
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblySlotXiProof1c
import Cattrace.Paper.ThreeFoldTwistingGamma1Slot

/-! # `XiLAssemblySlotXiProof1`: the right side of the glue `xla_slotXi_eq` re-typed on the plain objects (G3 worker a8b00, 2026-10-27): `xla_slotXi_rhs_plain`
— the frozen right side `rebr ≪≫ xla_slotA d ≪≫ rebr` (with `xla_slotA` unfolded to the seven template chains at `A`) equals the same tree with every template
chain replaced by its plain parts and the two `rebr`s typed on the plain objects, so that the glue proof can merge the bookkeeping `rebr`s by `rw`/`simp` (the
fill-indexed template objects do not unify with G4's plain ones at reducible transparency). The frozen `rebr`s' braids proofs are the hypotheses `h1 h2` (the
head supplies its `xla_slotA_br1/br2`; a restatement here would duplicate them); `xla_p_h0/hN` are their plain forms.-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section
set_option linter.unusedSimpArgs false in
theorem xla_p_h0 (d : TwoDualizableData A) : (gamma1SlotPiJWord d).braids = (((((((((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL
    (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp (Word.whiskerL
    (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual))
    ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) ((Obj.atom
    d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL
    (Obj.atom d.dual) (Word.whiskerR (Word.assocInv (Obj.atom A) (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor (Obj.atom
    A)))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerR (Word.braid ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom
    A).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual)
    (Word.whiskerR (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor (Obj.atom A))))).comp
    (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))
    ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assoc
    (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL
    (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor
    (Obj.atom A))))))))).comp (((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual)
    (Word.assocInv (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual)
    (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.braid ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom
    A)))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc
    (Obj.atom d.dual) (Obj.atom A) ((Obj.atom A).tensor (Obj.atom d.dual))))))))).comp ((((((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual)
    (Word.assocInv (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))).comp
    (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor
    ((Obj.atom A).tensor (Obj.atom d.dual))))))).comp (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))) ((Obj.atom
    d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))))).comp (Word.whiskerR (Word.assocInv (Obj.atom A) (Obj.atom d.dual) ((Obj.atom
    A).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))))).comp (Word.whiskerR (Word.braid
    ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom A).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor
    (Obj.atom d.dual)))))).comp ((((Word.whiskerR (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor
    ((Obj.atom A).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))).comp (Word.assoc (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom
    d.dual))) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))))).comp (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom
    d.dual) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))).comp
    (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor
    ((Obj.atom A).tensor (Obj.atom d.dual)))))))))).comp ((((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A)
    (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) ((Obj.atom A).tensor (Obj.atom d.dual))))))).comp (Word.whiskerL (Obj.atom A)
    (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom A).tensor
    (Obj.atom d.dual))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerR (Word.braid (Obj.atom
    d.dual) ((Obj.atom d.dual).tensor (Obj.atom A))) ((Obj.atom A).tensor (Obj.atom d.dual))))))).comp (((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom
    d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerR (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)) ((Obj.atom A).tensor (Obj.atom
    d.dual)))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) ((Obj.atom
    A).tensor (Obj.atom d.dual)) ((Obj.atom A).tensor (Obj.atom d.dual))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL
    (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual)))))))))).braids := by
  simp only [Word.fill, Obj.fill, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil,
    List.cons_append, List.singleton_append]

set_option linter.unusedSimpArgs false in
theorem xla_p_hN (d : TwoDualizableData A) : ((((((((((((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL
    (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A))))))).comp (Word.whiskerL (Obj.atom A)
    (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerR (Word.braid
    (Obj.atom d.dual) (Obj.atom d.dual)) (Obj.atom A)))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A)
    (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)))))))).comp ((((Word.whiskerL
    (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom
    d.dual).tensor (Obj.atom A))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor
    (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual)
    (Word.whiskerR (Word.braid (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom A))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp
    (((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerR (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom A)) ((Obj.atom
    d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom d.dual)
    ((Obj.atom A).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL
    (Obj.atom d.dual) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom
    A)))))))))).comp (((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) ((Obj.atom A).tensor
    ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerR
    (Word.braid (Obj.atom d.dual) (Obj.atom A)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))).comp (Word.whiskerL
    (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom
    d.dual).tensor (Obj.atom A))))))))).comp (((((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assocInv
    (Obj.atom d.dual) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL
    (Obj.atom d.dual) (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom
    A))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerR (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))
    ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerR
    (Word.braid ((Obj.atom A).tensor (Obj.atom d.dual)) (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp
    ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor
    ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assoc
    (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))).comp (((((Word.whiskerL (Obj.atom A) (Word.whiskerL
    (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom
    A))))))).comp (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom
    d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerR (Word.assocInv (Obj.atom d.dual) (Obj.atom A)
    (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp (Word.whiskerL (Obj.atom A)
    (Word.whiskerR (Word.braid ((Obj.atom d.dual).tensor (Obj.atom A)) (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom
    d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom
    d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A)
    (Word.assoc (Obj.atom d.dual) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))).comp
    (((((((((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom
    d.dual) (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom
    d.dual) (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp (Word.whiskerL (Obj.atom
    A) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor
    (Obj.atom A)))))).comp (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor
    (Obj.atom d.dual)))) ((Obj.atom d.dual).tensor (Obj.atom A))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerR (Word.whiskerL (Obj.atom A) (Word.whiskerL
    (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)))) ((Obj.atom d.dual).tensor (Obj.atom A))))).comp (Word.whiskerL
    (Obj.atom A) (Word.whiskerR (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual)) (Obj.atom d.dual)))
    ((Obj.atom d.dual).tensor (Obj.atom A))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerR (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom
    A).tensor (Obj.atom d.dual))) (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerR (Word.braid
    ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))) (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A))))).comp
    ((((Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))
    ((Obj.atom d.dual).tensor (Obj.atom A)))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) ((Obj.atom
    d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL
    (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom
    A))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc
    (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A)))))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual)
    (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.braid (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom
    A)))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL
    (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))))))))).comp (((((Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual)
    (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))).comp (Word.assocInv
    (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom
    d.dual))))))).comp (Word.whiskerR (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom
    d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))).comp (Word.whiskerR (Word.braid ((Obj.atom A).tensor (Obj.atom d.dual)) (Obj.atom A)) ((Obj.atom
    d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))).comp ((Word.assoc (Obj.atom A) ((Obj.atom
    A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))))).comp
    (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom
    A).tensor (Obj.atom d.dual)))))))))).comp ((((((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL
    (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))))))).comp (Word.whiskerL (Obj.atom A)
    (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor
    (Obj.atom A)) (Obj.atom d.dual))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom
    d.dual) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom A))) (Obj.atom d.dual)))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A)
    (Word.whiskerL (Obj.atom d.dual) (Word.whiskerR (Word.assocInv (Obj.atom d.dual) (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom A))) (Obj.atom
    d.dual)))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerR (Word.braid ((Obj.atom
    d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor (Obj.atom A))) (Obj.atom d.dual)))))).comp ((((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A)
    (Word.whiskerL (Obj.atom d.dual) (Word.whiskerR (Word.assoc (Obj.atom d.dual) (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom A))) (Obj.atom
    d.dual))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom d.dual) ((Obj.atom A).tensor
    ((Obj.atom d.dual).tensor (Obj.atom A))) (Obj.atom d.dual)))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom
    d.dual) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom A)) (Obj.atom d.dual))))))).comp (Word.whiskerL
    (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom
    d.dual) (Obj.atom A) (Obj.atom d.dual)))))))))).comp (((((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom
    d.dual) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))).comp (Word.whiskerL (Obj.atom A) (Word.assocInv
    (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom d.dual)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))).comp
    (Word.whiskerL (Obj.atom A) (Word.whiskerR (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor
    ((Obj.atom A).tensor (Obj.atom d.dual))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerR (Word.braid ((Obj.atom A).tensor (Obj.atom d.dual)) (Obj.atom
    d.dual)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))).comp ((Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom
    d.dual) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))))).comp
    (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor
    ((Obj.atom A).tensor (Obj.atom d.dual)))))))))).braids = (gamma1SlotPiPrimeWord d).braids := by
  simp only [Word.fill, Obj.fill, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil,
    List.cons_append, List.singleton_append]

set_option maxHeartbeats 4000000 in
/-- The right side of `xla_slotXi_eq` with `xla_slotA` unfolded, re-typed on the plain objects: the seven template chains replaced by their
plain parts (`xla_tmpl<P>_plain`), the two `rebr`s re-typed, the same `≪≫` tree. Definitionally the same cell. -/
theorem xla_slotXi_rhs_plain (d : TwoDualizableData A) (h1 : (gamma1SlotPiJWord d).braids = (Word.fill A (xL_A1W0 d)).braids)
    (h2 : (Word.fill A (xL_B1W0 d)).braids = (gamma1SlotPiPrimeWord d).braids) :
    ((rebr (gamma1SlotPiJWord d) (Word.fill A (xL_A1W0 d)) h1 : _ ≅ _) ≪≫
        (xL_tmplA1 d A ≪≫ xL_tmplA2 d A ≪≫ xL_tmplA3 d A ≪≫
          (xL_tmplB4 d A).symm ≪≫ (xL_tmplB3 d A).symm ≪≫ (xL_tmplB2 d A).symm ≪≫ (xL_tmplB1 d A).symm) ≪≫
        (rebr (Word.fill A (xL_B1W0 d)) (gamma1SlotPiPrimeWord d) h2 : _ ≅ _) :
      (gamma1SlotPiJWord d).eval ≅ (gamma1SlotPiPrimeWord d).eval) =
      rebr (gamma1SlotPiJWord d) (((((((((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual)
      (Word.assocInv (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom
      d.dual) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom
      A))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor
      (Obj.atom d.dual))) ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerR
      (Word.assocInv (Obj.atom A) (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp (Word.whiskerL
      (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerR (Word.braid ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom A).tensor (Obj.atom d.dual)))
      ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerR (Word.assoc (Obj.atom A)
      (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor (Obj.atom A))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL
      (Obj.atom d.dual) (Word.assoc (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor (Obj.atom
      A)))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) ((Obj.atom A).tensor
      (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom
      A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A))))))))).comp (((Word.whiskerL
      (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual)
      ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL
      (Obj.atom d.dual) (Word.braid ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A)))))))).comp (Word.whiskerL (Obj.atom A)
      (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom d.dual) (Obj.atom A) ((Obj.atom
      A).tensor (Obj.atom d.dual))))))))).comp ((((((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual)
      ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))).comp (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom
      d.dual) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))).comp
      (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom
      A).tensor (Obj.atom d.dual)))))).comp (Word.whiskerR (Word.assocInv (Obj.atom A) (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual))) ((Obj.atom
      d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))))).comp (Word.whiskerR (Word.braid ((Obj.atom A).tensor (Obj.atom d.dual))
      ((Obj.atom A).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))))).comp ((((Word.whiskerR
      (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor
      (Obj.atom d.dual))))).comp (Word.assoc (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor
      ((Obj.atom A).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))))).comp (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) ((Obj.atom A).tensor
      (Obj.atom d.dual)) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))).comp (Word.whiskerL (Obj.atom A)
      (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor (Obj.atom
      d.dual)))))))))).comp ((((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual)
      (Word.assocInv (Obj.atom d.dual) (Obj.atom A) ((Obj.atom A).tensor (Obj.atom d.dual))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom
      d.dual) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom A).tensor (Obj.atom
      d.dual))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerR (Word.braid (Obj.atom d.dual)
      ((Obj.atom d.dual).tensor (Obj.atom A))) ((Obj.atom A).tensor (Obj.atom d.dual))))))).comp (((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual)
      (Word.whiskerL (Obj.atom A) (Word.whiskerR (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)) ((Obj.atom A).tensor (Obj.atom d.dual)))))).comp
      (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom
      d.dual)) ((Obj.atom A).tensor (Obj.atom d.dual))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A)
      (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual)))))))))) (xla_p_h0 d) ≪≫

      (((xL_tmplA1_eq_P1 d ≪≫
 (xL_tmplA1_eq_P2 d ≪≫
 (xL_tmplA1_eq_P3 d ≪≫
 xL_tmplA1_eq_P4 d))) ≪≫
 (((xL_A2pF_1 d ≪≫
 (xL_A2pF_2 d ≪≫
 (xL_A2pF_3 d ≪≫

      xL_A2pF_4 d))) ≪≫
 ((xL_A2pF_5 d ≪≫
 (xL_A2pF_6 d ≪≫
 (xL_A2pF_7 d ≪≫
 xL_A2pF_8 d))) ≪≫
 ((xL_A2pF_9 d ≪≫
 (xL_A2pF_10 d ≪≫
 (xL_A2pF_11 d ≪≫
 xL_A2pF_12
      d))) ≪≫
 (xL_A2pF_13 d ≪≫
 (xL_A2pF_14 d ≪≫
 (xL_A2pF_15 d ≪≫
 xL_A2pF_16 d)))))) ≪≫
 ((xL_A3pF_1 d ≪≫
 (xL_A3pF_2 d ≪≫
 xL_A3pF_3 d)) ≪≫
 ((((xL_B4pF_1 d
      ≪≫
 (xL_B4pF_2 d ≪≫
 (xL_B4pF_3 d ≪≫
 xL_B4pF_4 d))) ≪≫
 ((xL_B4pF_5 d ≪≫
 (xL_B4pF_6 d ≪≫
 (xL_B4pF_7 d ≪≫
 xL_B4pF_8 d))) ≪≫
 ((xL_B4pF_9 d ≪≫

      (xL_B4pF_10 d ≪≫
 (xL_B4pF_11 d ≪≫
 xL_B4pF_12 d))) ≪≫
 xL_B4pF_13 d)))).symm ≪≫
 ((((xL_B3pF_1 d ≪≫
 (xL_B3pF_2 d ≪≫
 (xL_B3pF_3 d ≪≫
 xL_B3pF_4 d))) ≪≫

      ((xL_B3pF_5 d ≪≫
 (xL_B3pF_6 d ≪≫
 (xL_B3pF_7 d ≪≫
 xL_B3pF_8 d))) ≪≫
 ((xL_B3pF_9 d ≪≫
 (xL_B3pF_10 d ≪≫
 (xL_B3pF_11 d ≪≫
 xL_B3pF_12 d))) ≪≫

      (xL_B3pF_13 d ≪≫
 (xL_B3pF_14 d ≪≫
 (xL_B3pF_15 d ≪≫
 xL_B3pF_16 d))))))).symm ≪≫
 ((((xL_B2pF_1 d ≪≫
 (xL_B2pF_2 d ≪≫
 (xL_B2pF_3 d ≪≫
 xL_B2pF_4 d)))
      ≪≫
 ((xL_B2pF_5 d ≪≫
 (xL_B2pF_6 d ≪≫
 (xL_B2pF_7 d ≪≫
 xL_B2pF_8 d))) ≪≫
 ((xL_B2pF_9 d ≪≫
 (xL_B2pF_10 d ≪≫
 (xL_B2pF_11 d ≪≫
 xL_B2pF_12 d))) ≪≫

      (xL_B2pF_13 d ≪≫
 (xL_B2pF_14 d ≪≫
 (xL_B2pF_15 d ≪≫
 xL_B2pF_16 d))))))).symm ≪≫
 (((xL_B1pF_1 d ≪≫
 (xL_B1pF_2 d ≪≫
 (xL_B1pF_3 d ≪≫
 xL_B1pF_4 d))) ≪≫

      ((xL_B1pF_5 d ≪≫
 (xL_B1pF_6 d ≪≫
 (xL_B1pF_7 d ≪≫
 xL_B1pF_8 d))) ≪≫
 ((xL_B1pF_9 d ≪≫
 (xL_B1pF_10 d ≪≫
 (xL_B1pF_11 d ≪≫
 xL_B1pF_12 d))) ≪≫

      (xL_B1pF_13 d ≪≫
 (xL_B1pF_14 d ≪≫
 (xL_B1pF_15 d ≪≫
 xL_B1pF_16 d))))))).symm)))))) ≪≫
 rebr ((((((((((((Word.whiskerL (Obj.atom A) (Word.whiskerL
      (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom
      d.dual) (Obj.atom A))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual)
      (Word.whiskerL (Obj.atom A) (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.atom d.dual)) (Obj.atom A)))))))).comp (Word.whiskerL (Obj.atom A)
      (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual)
      (Obj.atom d.dual) (Obj.atom A)))))))).comp ((((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assocInv
      (Obj.atom d.dual) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL
      (Obj.atom d.dual) (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom
      A))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerR (Word.braid (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom
      A))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp (((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual)
      (Word.whiskerR (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp
      (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor
      ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom d.dual)
      (Word.assoc (Obj.atom A) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))).comp (((Word.whiskerL (Obj.atom A)
      (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor
      (Obj.atom A))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.atom A)) ((Obj.atom
      A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual)
      (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))))).comp
      (((((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) ((Obj.atom
      d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A)
      ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp (Word.whiskerL (Obj.atom A)
      (Word.whiskerL (Obj.atom d.dual) (Word.whiskerR (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom
      d.dual).tensor (Obj.atom A))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerR (Word.braid ((Obj.atom A).tensor
      (Obj.atom d.dual)) (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL
      (Obj.atom d.dual) (Word.assoc (Obj.atom A) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom
      A)))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual)
      ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))).comp (((((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual)
      (Word.assocInv (Obj.atom A) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp
      (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor
      ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerR (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))
      ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerR
      (Word.braid ((Obj.atom d.dual).tensor (Obj.atom A)) (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom
      A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom
      d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual)
      (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))).comp (((((((((Word.whiskerL (Obj.atom A)
      (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom d.dual) ((Obj.atom
      d.dual).tensor (Obj.atom A))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom
      A) ((Obj.atom d.dual).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A)
      (Word.assocInv (Obj.atom d.dual) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp
      (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))))
      ((Obj.atom d.dual).tensor (Obj.atom A))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerR (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual)
      (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)))) ((Obj.atom d.dual).tensor (Obj.atom A))))).comp (Word.whiskerL (Obj.atom A)
      (Word.whiskerR (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual)) (Obj.atom d.dual))) ((Obj.atom
      d.dual).tensor (Obj.atom A))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerR (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor
      (Obj.atom d.dual))) (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerR (Word.braid ((Obj.atom
      A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))) (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A))))).comp
      ((((Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))
      ((Obj.atom d.dual).tensor (Obj.atom A)))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) ((Obj.atom
      d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL
      (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom
      A))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc
      (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A)))))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual)
      (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.braid (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom
      A)))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL
      (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))))))))).comp (((((Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual)
      (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))).comp (Word.assocInv
      (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor
      (Obj.atom d.dual))))))).comp (Word.whiskerR (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor
      ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))).comp (Word.whiskerR (Word.braid ((Obj.atom A).tensor (Obj.atom d.dual)) (Obj.atom
      A)) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))).comp ((Word.assoc (Obj.atom A)
      ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom
      d.dual)))))).comp (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom
      d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))))))))).comp ((((((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom
      d.dual) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))))))).comp
      (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A)
      ((Obj.atom d.dual).tensor (Obj.atom A)) (Obj.atom d.dual))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom
      d.dual) (Word.assocInv (Obj.atom d.dual) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom A))) (Obj.atom d.dual)))))).comp (Word.whiskerL
      (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerR (Word.assocInv (Obj.atom d.dual) (Obj.atom A) ((Obj.atom
      d.dual).tensor (Obj.atom A))) (Obj.atom d.dual)))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual)
      (Word.whiskerR (Word.braid ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor (Obj.atom A))) (Obj.atom d.dual)))))).comp ((((Word.whiskerL
      (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerR (Word.assoc (Obj.atom d.dual) (Obj.atom A) ((Obj.atom
      d.dual).tensor (Obj.atom A))) (Obj.atom d.dual))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual)
      (Word.assoc (Obj.atom d.dual) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom A))) (Obj.atom d.dual)))))).comp (Word.whiskerL (Obj.atom A)
      (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom
      A)) (Obj.atom d.dual))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom d.dual)
      (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)))))))))).comp (((((Word.whiskerL (Obj.atom A) (Word.whiskerL
      (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom d.dual) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom
      d.dual))))))).comp (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom d.dual)) ((Obj.atom A).tensor ((Obj.atom
      d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerR (Word.assocInv (Obj.atom A) (Obj.atom d.dual)
      (Obj.atom d.dual)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))).comp (Word.whiskerL (Obj.atom A)
      (Word.whiskerR (Word.braid ((Obj.atom A).tensor (Obj.atom d.dual)) (Obj.atom d.dual)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor
      (Obj.atom d.dual))))))).comp ((Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom A).tensor
      ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc
      (Obj.atom A) (Obj.atom d.dual) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))))))))) (gamma1SlotPiPrimeWord d)
      (xla_p_hN d)) := by
  simp only [xla_tmplA1_plain, xla_tmplA2_plain, xla_tmplA3_plain, xla_tmplB1_plain, xla_tmplB2_plain, xla_tmplB3_plain, xla_tmplB4_plain]
  rfl
end

end TwoDualizableData

end Cattrace
