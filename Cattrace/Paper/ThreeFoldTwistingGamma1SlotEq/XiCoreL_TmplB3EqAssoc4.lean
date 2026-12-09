import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TmplB3_4
import Cattrace.Paper.ThreeFoldTwistingGamma1Slot

/-! # `XiCoreL_TmplB3EqAssoc4`: template part 4 of `xL_tmplB3` re-associated with a continuation

Companion of `XiCoreL_TmplB3Eq` (G2 worker a9fa, 2026-10-27; adec's A3 device). `xL_tmplB3_eq_h_assoc_4 : xL_tmplB3_4 d A ≪≫ R =
⟨its four factors⟩ ≪≫ R`, stated in the template's own `Obj.fill`-indexed types (where `Iso.trans_assoc` works; the frozen statement mixes
them with G4's plain-indexed types, where it does not), with the factors' braids facts as named theorems `xL_tmplB3_eq_hb1_j/hb2_j`
(`simp only`). Generated mechanically (`head/gen_b3_head.py`). Prefix `xL_tmplB3_eq_`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

set_option linter.unusedSimpArgs false in
theorem xL_tmplB3_eq_hb1_13 (d : TwoDualizableData A) : ((Word.fill A (xL_B3W12 d))).braids = ((Word.fill A ((((((((((((((Word.whiskerL (Obj.atom (some A))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom none) ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom none)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some
    A)) (Word.assoc (Obj.atom none) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp
    (((Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some A)) (Obj.atom none) ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom (some A))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom none)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.assoc (Obj.atom none) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom
    (some A)))))))))).comp (((Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom none) ((Obj.atom (some A)).tensor ((Obj.atom
    (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom (some A))
    (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom none)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom none) (Obj.atom
    (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom
    (some A)))))))))).comp (((Word.assocInv (Obj.atom (some A)) (Obj.atom none) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerR (Word.braid (Obj.atom (some
    A)) (Obj.atom none)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.assoc (Obj.atom none) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom
    (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp
    (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A))
    (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom
    none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom
    (some d.dual)) (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL
    (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual))
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor
    (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR
    (Word.braid (Obj.atom (some A)) (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp
    (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom
    (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL
    (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv
    (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom
    (some d.dual)) (Obj.atom (some d.dual))) (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some
    d.dual)) (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some
    A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some
    d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp
    (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some
    A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp
    (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL
    (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assoc
    (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom
    (some A)))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom
    (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some
    A)))))))))).comp ((((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some
    d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some d.dual))) ((Obj.atom (some
    A)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom none) (Word.assocInv (Obj.atom (some A)) ((Obj.atom
    (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some d.dual)))) ((Obj.atom (some A)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some
    d.dual))))))).comp (Word.assocInv (Obj.atom none) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom
    (some d.dual))))) ((Obj.atom (some A)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))).comp ((icSrc (Word.whiskerL (Obj.fill A (Obj.atom
    none)) (Word.whiskerL (Obj.fill A (Obj.atom (some A))) (Word.whiskerL (Obj.fill A (Obj.atom (some d.dual))) (Word.braid (Obj.fill A (Obj.atom (some
    d.dual))) (Obj.fill A (Obj.atom (some d.dual))))))) (((Word.assocInv (Obj.fill A (Obj.atom (some A))) (Obj.fill A (Obj.atom (some A))) (Obj.fill A (Obj.atom
    (some d.dual)))).comp (Word.whiskerR (Word.braid (Obj.fill A (Obj.atom (some A))) (Obj.fill A (Obj.atom (some A)))) (Obj.fill A (Obj.atom (some
    d.dual))))).comp (Word.assoc (Obj.fill A (Obj.atom (some A))) (Obj.fill A (Obj.atom (some A))) (Obj.fill A (Obj.atom (some d.dual)))))).comp (Word.fill A
    (((((((Word.assoc (Obj.atom none) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some d.dual)))))
    ((Obj.atom (some A)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))).comp (Word.whiskerL (Obj.atom none) (Word.assoc (Obj.atom (some A))
    ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some d.dual)))) ((Obj.atom (some A)).tensor ((Obj.atom (some A)).tensor
    (Obj.atom (some d.dual))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))).comp (Word.whiskerL
    (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual))
    ((Obj.atom (some A)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some
    A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some A)) ((Obj.atom
    (some A)).tensor (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some
    d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some A))) ((Obj.atom (some A)).tensor
    (Obj.atom (some d.dual))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor (Obj.atom (some
    d.dual)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual))
    ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom
    (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A))
    (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor
    (Obj.atom (some d.dual)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))).comp (Word.whiskerL
    (Obj.atom none) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor
    ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))).comp (Word.whiskerL (Obj.atom none) (Word.assoc (Obj.atom (some
    d.dual)) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor
    (Obj.atom (some d.dual))))))))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, Word.fill, Obj.fill, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

set_option linter.unusedSimpArgs false in
theorem xL_tmplB3_eq_hb2_13 (d : TwoDualizableData A) : ((Word.fill A ((((((((((((((Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom none) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor
    (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR
    (Word.braid (Obj.atom (some d.dual)) (Obj.atom none)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom none) (Obj.atom (some
    d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (((Word.whiskerL (Obj.atom (some A))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some A)) (Obj.atom none) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR
    (Word.braid (Obj.atom (some A)) (Obj.atom none)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor
    (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom none) (Obj.atom (some A))
    ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL
    (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom none) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom
    (some d.dual)) (Obj.atom none)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom none) (Obj.atom (some d.dual)) ((Obj.atom (some
    A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp
    (((Word.assocInv (Obj.atom (some A)) (Obj.atom none) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor
    ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom
    none)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.assoc (Obj.atom none) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor
    ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL
    (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some
    d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom
    (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some
    d.dual))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor
    (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv
    (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL
    (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom (some
    d.dual))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL
    (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some
    d.dual)) (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some d.dual)))
    (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) (Obj.atom (some A)))))))))).comp
    (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.atom
    (some A)) (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom
    (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A))
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor
    (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR
    (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp
    (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom
    (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL
    (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom
    (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom
    (some d.dual)) (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some
    A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom
    (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some A)) (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some A)))))))))).comp ((((Word.whiskerL (Obj.atom none) (Word.whiskerL
    (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor
    ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom
    (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some
    d.dual)))))))).comp (Word.whiskerL (Obj.atom none) (Word.assocInv (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor
    (Obj.atom (some d.dual)))) ((Obj.atom (some A)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))).comp (Word.assocInv (Obj.atom none)
    ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some d.dual))))) ((Obj.atom (some A)).tensor
    ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))).comp ((icTgt (Word.whiskerL (Obj.fill A (Obj.atom none)) (Word.whiskerL (Obj.fill A (Obj.atom
    (some A))) (Word.whiskerL (Obj.fill A (Obj.atom (some d.dual))) (Word.braid (Obj.fill A (Obj.atom (some d.dual))) (Obj.fill A (Obj.atom (some d.dual)))))))
    (((Word.assocInv (Obj.fill A (Obj.atom (some A))) (Obj.fill A (Obj.atom (some A))) (Obj.fill A (Obj.atom (some d.dual)))).comp (Word.whiskerR (Word.braid
    (Obj.fill A (Obj.atom (some A))) (Obj.fill A (Obj.atom (some A)))) (Obj.fill A (Obj.atom (some d.dual))))).comp (Word.assoc (Obj.fill A (Obj.atom (some A)))
    (Obj.fill A (Obj.atom (some A))) (Obj.fill A (Obj.atom (some d.dual)))))).comp (Word.fill A (((((((Word.assoc (Obj.atom none) ((Obj.atom (some A)).tensor
    ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some d.dual))))) ((Obj.atom (some A)).tensor ((Obj.atom (some A)).tensor
    (Obj.atom (some d.dual))))).comp (Word.whiskerL (Obj.atom none) (Word.assoc (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some d.dual)))) ((Obj.atom (some A)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))).comp (Word.whiskerL
    (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some d.dual)))
    ((Obj.atom (some A)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some
    A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some
    A)).tensor (Obj.atom (some d.dual))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some A)) ((Obj.atom (some A)).tensor (Obj.atom (some
    d.dual)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some
    d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some A))) ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))).comp
    (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.assoc (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))))).comp (((Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A))
    (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    A)).tensor (Obj.atom (some d.dual))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual))
    (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))))).comp
    (((Word.whiskerL (Obj.atom none) (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor
    ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerR (Word.braid
    (Obj.atom (some A)) (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    A)).tensor (Obj.atom (some d.dual))))))))).comp (Word.whiskerL (Obj.atom none) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))))))).braids =
    ((Word.fill A (xL_B3W13 d))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, Word.fill, Obj.fill, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

set_option linter.unusedSimpArgs false in
theorem xL_tmplB3_eq_hb1_14 (d : TwoDualizableData A) : ((Word.fill A (xL_B3W13 d))).braids = ((Word.fill A (((((((((((((Word.whiskerL (Obj.atom (some A))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom none) ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom none)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some
    A)) (Word.assoc (Obj.atom none) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp
    (((Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some A)) (Obj.atom none) ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom (some A))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom none)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.assoc (Obj.atom none) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom
    (some A)))))))))).comp (((Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom none) ((Obj.atom (some A)).tensor ((Obj.atom
    (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom (some A))
    (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom none)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom none) (Obj.atom
    (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom
    (some A)))))))))).comp (((Word.assocInv (Obj.atom (some A)) (Obj.atom none) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerR (Word.braid (Obj.atom (some
    A)) (Obj.atom none)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.assoc (Obj.atom none) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom
    (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp
    (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A))
    (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom
    none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom
    (some d.dual)) (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL
    (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual))
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor
    (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR
    (Word.braid (Obj.atom (some A)) (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp
    (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom
    (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL
    (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv
    (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom
    (some d.dual)) (Obj.atom (some d.dual))) (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some
    d.dual)) (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some
    A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some
    d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp
    (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some
    A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp
    (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL
    (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assoc
    (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom
    (some A)))))))))).comp ((((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom
    (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom
    none) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some d.dual))) ((Obj.atom (some
    A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.assocInv (Obj.atom (some A)) ((Obj.atom
    (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some d.dual)))) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom
    (some A))))))).comp (Word.assocInv (Obj.atom none) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom
    (some d.dual))))) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp ((icSrc (Word.whiskerL (Obj.fill A (Obj.atom
    none)) (Word.whiskerL (Obj.fill A (Obj.atom (some A))) (Word.whiskerL (Obj.fill A (Obj.atom (some d.dual))) (Word.braid (Obj.fill A (Obj.atom (some
    d.dual))) (Obj.fill A (Obj.atom (some d.dual))))))) (Word.whiskerL (Obj.fill A (Obj.atom (some A))) (Word.braid (Obj.fill A (Obj.atom (some d.dual)))
    (Obj.fill A (Obj.atom (some A)))))).comp (Word.fill A ((((((((Word.assoc (Obj.atom none) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some d.dual))))) ((Obj.atom (some A)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))).comp
    (Word.whiskerL (Obj.atom none) (Word.assoc (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some d.dual))))
    ((Obj.atom (some A)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A))
    (Word.assoc (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom (some A)).tensor
    (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc
    (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))).comp
    (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some A)) (Obj.atom (some A)) (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom
    none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some
    d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom (some A))) (Obj.atom (some d.dual))))))))).comp (Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.assoc (Obj.atom (some A)) (Obj.atom (some A)) (Obj.atom (some d.dual)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some
    A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some A)) ((Obj.atom
    (some A)).tensor (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some
    d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some A))) ((Obj.atom (some A)).tensor
    (Obj.atom (some d.dual))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor (Obj.atom (some
    d.dual)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual))
    ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom
    (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A))
    (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor
    (Obj.atom (some d.dual)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))).comp (Word.whiskerL
    (Obj.atom none) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor
    ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))).comp (Word.whiskerL (Obj.atom none) (Word.assoc (Obj.atom (some
    d.dual)) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor
    (Obj.atom (some d.dual))))))))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, Word.fill, Obj.fill, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

set_option linter.unusedSimpArgs false in
theorem xL_tmplB3_eq_hb2_14 (d : TwoDualizableData A) : ((Word.fill A (((((((((((((Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom none) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor
    (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR
    (Word.braid (Obj.atom (some d.dual)) (Obj.atom none)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom none) (Obj.atom (some
    d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (((Word.whiskerL (Obj.atom (some A))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some A)) (Obj.atom none) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR
    (Word.braid (Obj.atom (some A)) (Obj.atom none)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor
    (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom none) (Obj.atom (some A))
    ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL
    (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom none) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom
    (some d.dual)) (Obj.atom none)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom none) (Obj.atom (some d.dual)) ((Obj.atom (some
    A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp
    (((Word.assocInv (Obj.atom (some A)) (Obj.atom none) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor
    ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom
    none)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.assoc (Obj.atom none) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor
    ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL
    (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some
    d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom
    (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some
    d.dual))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor
    (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv
    (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL
    (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom (some
    d.dual))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL
    (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some
    d.dual)) (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some d.dual)))
    (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) (Obj.atom (some A)))))))))).comp
    (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.atom
    (some A)) (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom
    (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A))
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor
    (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR
    (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp
    (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom
    (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL
    (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom
    (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom
    (some d.dual)) (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some
    A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom
    (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp ((((Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some
    A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv
    (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom
    (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.assocInv (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor
    (Obj.atom (some d.dual)))) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))).comp (Word.assocInv (Obj.atom none)
    ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some d.dual))))) ((Obj.atom (some A)).tensor
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp ((icTgt (Word.whiskerL (Obj.fill A (Obj.atom none)) (Word.whiskerL (Obj.fill A (Obj.atom
    (some A))) (Word.whiskerL (Obj.fill A (Obj.atom (some d.dual))) (Word.braid (Obj.fill A (Obj.atom (some d.dual))) (Obj.fill A (Obj.atom (some d.dual)))))))
    (Word.whiskerL (Obj.fill A (Obj.atom (some A))) (Word.braid (Obj.fill A (Obj.atom (some d.dual))) (Obj.fill A (Obj.atom (some A)))))).comp (Word.fill A
    ((((((((Word.assoc (Obj.atom none) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some d.dual)))))
    ((Obj.atom (some A)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))).comp (Word.whiskerL (Obj.atom none) (Word.assoc (Obj.atom (some A))
    ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some d.dual)))) ((Obj.atom (some A)).tensor ((Obj.atom (some A)).tensor
    (Obj.atom (some d.dual))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))).comp (Word.whiskerL
    (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual))
    ((Obj.atom (some A)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some
    A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some
    A)) (Obj.atom (some A)) (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some
    d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom (some A)))
    (Obj.atom (some d.dual))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some A)) (Obj.atom (some A)) (Obj.atom (some
    d.dual)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom
    (some d.dual)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some A)) ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))).comp (Word.whiskerL
    (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR
    (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some A))) ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))).comp (Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some A)) (Obj.atom
    (some d.dual)) ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A))
    (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor
    (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual))
    (Obj.atom (some d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))).comp
    (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor
    ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.assocInv (Obj.atom
    (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor
    (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom (some d.dual))) ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))).comp (Word.whiskerL
    (Obj.atom none) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))))))).braids = ((Word.fill A (xL_B3W14 d))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, Word.fill, Obj.fill, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

set_option linter.unusedSimpArgs false in
theorem xL_tmplB3_eq_hb1_15 (d : TwoDualizableData A) : ((Word.fill A (xL_B3W14 d))).braids = ((Word.fill A (((((((((((Word.whiskerL (Obj.atom (some A))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom none) ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom none)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some
    A)) (Word.assoc (Obj.atom none) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp
    (((Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some A)) (Obj.atom none) ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom (some A))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom none)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.assoc (Obj.atom none) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom
    (some A)))))))))).comp (((Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom none) ((Obj.atom (some A)).tensor ((Obj.atom
    (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom (some A))
    (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom none)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom none) (Obj.atom
    (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom
    (some A)))))))))).comp (((Word.assocInv (Obj.atom (some A)) (Obj.atom none) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerR (Word.braid (Obj.atom (some
    A)) (Obj.atom none)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.assoc (Obj.atom none) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom
    (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp
    (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A))
    (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom
    none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom
    (some d.dual)) (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL
    (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual))
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor
    (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR
    (Word.braid (Obj.atom (some A)) (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp
    (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom
    (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL
    (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv
    (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom
    (some d.dual)) (Obj.atom (some d.dual))) (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some
    d.dual)) (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some
    A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some
    d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp
    (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some
    A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv
    (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom
    (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom
    (some d.dual)) (Obj.atom (some d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp ((Word.whiskerL
    (Obj.fill A (Obj.atom none)) (Word.whiskerL (Obj.fill A (Obj.atom (some A))) (Word.whiskerR (wS₁Tgt (Obj.fill A (Obj.atom (some d.dual))) (Obj.fill A
    (Obj.atom (some d.dual))) (Obj.fill A (Obj.atom (some d.dual)))) ((Obj.fill A (Obj.atom (some A))).tensor ((Obj.fill A (Obj.atom (some d.dual))).tensor
    (Obj.fill A (Obj.atom (some A)))))))).comp (Word.fill A ((((((((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some
    d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some
    A))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some d.dual))
    (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (((Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some
    A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp
    (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some A)))))))))).comp
    (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some A)) (Obj.atom (some A)) (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom
    none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some
    d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom (some A))) (Obj.atom (some d.dual))))))))).comp (Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.assoc (Obj.atom (some A)) (Obj.atom (some A)) (Obj.atom (some d.dual)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some
    A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some A)) ((Obj.atom
    (some A)).tensor (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some
    d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some A))) ((Obj.atom (some A)).tensor
    (Obj.atom (some d.dual))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor (Obj.atom (some
    d.dual)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual))
    ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom
    (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A))
    (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor
    (Obj.atom (some d.dual)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))).comp (Word.whiskerL
    (Obj.atom none) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor
    ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))).comp (Word.whiskerL (Obj.atom none) (Word.assoc (Obj.atom (some
    d.dual)) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor
    (Obj.atom (some d.dual))))))))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, Word.fill, Obj.fill, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

set_option linter.unusedSimpArgs false in
theorem xL_tmplB3_eq_hb2_15 (d : TwoDualizableData A) : ((Word.fill A (((((((((((Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom none) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor
    (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR
    (Word.braid (Obj.atom (some d.dual)) (Obj.atom none)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom none) (Obj.atom (some
    d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (((Word.whiskerL (Obj.atom (some A))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some A)) (Obj.atom none) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR
    (Word.braid (Obj.atom (some A)) (Obj.atom none)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor
    (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom none) (Obj.atom (some A))
    ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL
    (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom none) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom
    (some d.dual)) (Obj.atom none)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom none) (Obj.atom (some d.dual)) ((Obj.atom (some
    A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp
    (((Word.assocInv (Obj.atom (some A)) (Obj.atom none) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor
    ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom
    none)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.assoc (Obj.atom none) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor
    ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL
    (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some
    d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom
    (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some
    d.dual))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor
    (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv
    (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL
    (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom (some
    d.dual))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL
    (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some
    d.dual)) (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some d.dual)))
    (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) (Obj.atom (some A)))))))))).comp
    (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.atom
    (some A)) (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom
    (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A))
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor
    (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL
    (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) (Obj.atom (some d.dual)))
    ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp ((Word.whiskerL (Obj.fill A (Obj.atom none)) (Word.whiskerL
    (Obj.fill A (Obj.atom (some A))) (Word.whiskerR (Word.braid ((Obj.fill A (Obj.atom (some d.dual))).tensor (Obj.fill A (Obj.atom (some d.dual)))) (Obj.fill A
    (Obj.atom (some d.dual)))) ((Obj.fill A (Obj.atom (some A))).tensor ((Obj.fill A (Obj.atom (some d.dual))).tensor (Obj.fill A (Obj.atom (some A)))))))).comp
    (Word.fill A ((((((((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor
    (Obj.atom (some d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))).comp (Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some
    A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some
    A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some
    d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (Word.whiskerL (Obj.atom
    none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some
    d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.assocInv (Obj.atom (some A)) (Obj.atom (some A)) (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.atom
    (some A)) (Obj.atom (some A))) (Obj.atom (some d.dual))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some A)) (Obj.atom (some A))
    (Obj.atom (some d.dual)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some A)) ((Obj.atom (some A)).tensor (Obj.atom (some
    d.dual)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some
    d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some A))) ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))).comp
    (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.assoc (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))))).comp (((Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A))
    (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    A)).tensor (Obj.atom (some d.dual))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual))
    (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))))).comp
    (((Word.whiskerL (Obj.atom none) (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor
    ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerR (Word.braid
    (Obj.atom (some A)) (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    A)).tensor (Obj.atom (some d.dual))))))))).comp (Word.whiskerL (Obj.atom none) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))))))).braids =
    ((Word.fill A (xL_B3W15 d))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, Word.fill, Obj.fill, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

set_option linter.unusedSimpArgs false in
theorem xL_tmplB3_eq_hb1_16 (d : TwoDualizableData A) : ((Word.fill A (xL_B3W15 d))).braids = ((Word.fill A (((((((((((Word.whiskerL (Obj.atom (some A))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom none) ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom none)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some
    A)) (Word.assoc (Obj.atom none) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp
    (((Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some A)) (Obj.atom none) ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom (some A))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom none)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.assoc (Obj.atom none) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom
    (some A)))))))))).comp (((Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom none) ((Obj.atom (some A)).tensor ((Obj.atom
    (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom (some A))
    (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom none)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom none) (Obj.atom
    (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom
    (some A)))))))))).comp (((Word.assocInv (Obj.atom (some A)) (Obj.atom none) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerR (Word.braid (Obj.atom (some
    A)) (Obj.atom none)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.assoc (Obj.atom none) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom
    (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp
    (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A))
    (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom
    none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom
    (some d.dual)) (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL
    (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual))
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor
    (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR
    (Word.braid (Obj.atom (some A)) (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp
    (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom
    (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL
    (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv
    (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom
    (some d.dual)) (Obj.atom (some d.dual))) (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some
    d.dual)) (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some
    A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some
    d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp
    (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some
    A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv
    (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom
    (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom
    (some d.dual)) (Obj.atom (some d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp ((Word.whiskerL
    (Obj.fill A (Obj.atom none)) (Word.whiskerL (Obj.fill A (Obj.atom (some A))) (Word.whiskerR (Word.comp (Word.braid ((Obj.fill A (Obj.atom (some
    d.dual))).tensor (Obj.fill A (Obj.atom (some d.dual)))) (Obj.fill A (Obj.atom (some d.dual)))) (Word.whiskerL (Obj.fill A (Obj.atom (some d.dual)))
    (Word.braid (Obj.fill A (Obj.atom (some d.dual))) (Obj.fill A (Obj.atom (some d.dual)))))) ((Obj.fill A (Obj.atom (some A))).tensor ((Obj.fill A (Obj.atom
    (some d.dual))).tensor (Obj.fill A (Obj.atom (some A)))))))).comp (Word.fill A (((((((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A))
    (Word.assoc (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor
    (Obj.atom (some A))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc
    (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp
    (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some A)))))))))).comp
    (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some A)) (Obj.atom (some A)) (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom
    none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some
    d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom (some A))) (Obj.atom (some d.dual))))))))).comp (Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.assoc (Obj.atom (some A)) (Obj.atom (some A)) (Obj.atom (some d.dual)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some
    A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some A)) ((Obj.atom
    (some A)).tensor (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some
    d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some A))) ((Obj.atom (some A)).tensor
    (Obj.atom (some d.dual))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor (Obj.atom (some
    d.dual)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual))
    ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom
    (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A))
    (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor
    (Obj.atom (some d.dual)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))).comp (Word.whiskerL
    (Obj.atom none) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor
    ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))).comp (Word.whiskerL (Obj.atom none) (Word.assoc (Obj.atom (some
    d.dual)) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor
    (Obj.atom (some d.dual))))))))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, Word.fill, Obj.fill, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

set_option linter.unusedSimpArgs false in
theorem xL_tmplB3_eq_hb2_16 (d : TwoDualizableData A) : ((Word.fill A (((((((((((Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom none) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor
    (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR
    (Word.braid (Obj.atom (some d.dual)) (Obj.atom none)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom none) (Obj.atom (some
    d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (((Word.whiskerL (Obj.atom (some A))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some A)) (Obj.atom none) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR
    (Word.braid (Obj.atom (some A)) (Obj.atom none)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor
    (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom none) (Obj.atom (some A))
    ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL
    (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom none) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom
    (some d.dual)) (Obj.atom none)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom none) (Obj.atom (some d.dual)) ((Obj.atom (some
    A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp
    (((Word.assocInv (Obj.atom (some A)) (Obj.atom none) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor
    ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom
    none)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.assoc (Obj.atom none) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor
    ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL
    (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some
    d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom
    (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some
    d.dual))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor
    (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv
    (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL
    (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom (some
    d.dual))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL
    (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some
    d.dual)) (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some d.dual)))
    (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) (Obj.atom (some A)))))))))).comp
    (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.atom
    (some A)) (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom
    (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A))
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor
    (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL
    (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) (Obj.atom (some d.dual)))
    ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp ((Word.whiskerL (Obj.fill A (Obj.atom none)) (Word.whiskerL
    (Obj.fill A (Obj.atom (some A))) (Word.whiskerR (Word.comp (Word.whiskerR (Word.braid (Obj.fill A (Obj.atom (some d.dual))) (Obj.fill A (Obj.atom (some
    d.dual)))) (Obj.fill A (Obj.atom (some d.dual)))) (Word.braid ((Obj.fill A (Obj.atom (some d.dual))).tensor (Obj.fill A (Obj.atom (some d.dual)))) (Obj.fill
    A (Obj.atom (some d.dual))))) ((Obj.fill A (Obj.atom (some A))).tensor ((Obj.fill A (Obj.atom (some d.dual))).tensor (Obj.fill A (Obj.atom (some
    A)))))))).comp (Word.fill A (((((((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))).comp (Word.whiskerL
    (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual))
    ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some
    A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some
    A)) (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some A)) (Obj.atom (some
    A)) (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom (some A)))
    (Obj.atom (some d.dual))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some A)) (Obj.atom (some A)) (Obj.atom (some
    d.dual)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom
    (some d.dual)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some A)) ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))).comp (Word.whiskerL
    (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR
    (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some A))) ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))).comp (Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some A)) (Obj.atom
    (some d.dual)) ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A))
    (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor
    (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual))
    (Obj.atom (some d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))).comp
    (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor
    ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.assocInv (Obj.atom
    (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor
    (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom (some d.dual))) ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))).comp (Word.whiskerL
    (Obj.atom none) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))))))).braids = ((Word.fill A (xL_B3W16 d))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, Word.fill, Obj.fill, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

set_option maxHeartbeats 4000000 in
/-- Template part 4 re-associated with a continuation `R`, in the template's own (`Obj.fill`-indexed) types, where `Iso.trans_assoc`
applies (adec's A3 device). -/
theorem xL_tmplB3_eq_h_assoc_4 (d : TwoDualizableData A) {Z : _} (R : (Word.fill A (xL_B3W16 d)).eval ≅ Z) :
    xL_tmplB3_4 d A ≪≫ R =
(rebrConj (Word.fill A (xL_B3W12 d)) (Word.fill A (xL_B3W13 d)) (ctxIso (Word.fill A ((((((((((((((Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom
    (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom none) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A))
    (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom none)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some
    A))))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom none)
    (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (((Word.whiskerL (Obj.atom (some
    A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some A)) (Obj.atom none) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom none)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom none)
    (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp
    (((Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom none) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor
    ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR
    (Word.braid (Obj.atom (some d.dual)) (Obj.atom none)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom none) (Obj.atom (some d.dual))
    ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some
    A)))))))))).comp (((Word.assocInv (Obj.atom (some A)) (Obj.atom none) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerR (Word.braid (Obj.atom (some
    A)) (Obj.atom none)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.assoc (Obj.atom none) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom
    (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp
    (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A))
    (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom
    none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom
    (some d.dual)) (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL
    (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual))
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor
    (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR
    (Word.braid (Obj.atom (some A)) (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp
    (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom
    (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL
    (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv
    (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom
    (some d.dual)) (Obj.atom (some d.dual))) (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some
    d.dual)) (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some
    A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some
    d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp
    (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some
    A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp
    (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL
    (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assoc
    (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom
    (some A)))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom
    (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some
    A)))))))))).comp ((((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some
    d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some d.dual))) ((Obj.atom (some
    A)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom none) (Word.assocInv (Obj.atom (some A)) ((Obj.atom
    (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some d.dual)))) ((Obj.atom (some A)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some
    d.dual))))))).comp (Word.assocInv (Obj.atom none) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom
    (some d.dual))))) ((Obj.atom (some A)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))) (icW' (Word.whiskerL (Obj.fill A (Obj.atom none))
    (Word.whiskerL (Obj.fill A (Obj.atom (some A))) (Word.whiskerL (Obj.fill A (Obj.atom (some d.dual))) (Word.braid (Obj.fill A (Obj.atom (some d.dual)))
    (Obj.fill A (Obj.atom (some d.dual))))))) (((Word.assocInv (Obj.fill A (Obj.atom (some A))) (Obj.fill A (Obj.atom (some A))) (Obj.fill A (Obj.atom (some
    d.dual)))).comp (Word.whiskerR (Word.braid (Obj.fill A (Obj.atom (some A))) (Obj.fill A (Obj.atom (some A)))) (Obj.fill A (Obj.atom (some d.dual))))).comp
    (Word.assoc (Obj.fill A (Obj.atom (some A))) (Obj.fill A (Obj.atom (some A))) (Obj.fill A (Obj.atom (some d.dual)))))) (Word.fill A (((((((Word.assoc
    (Obj.atom none) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some d.dual))))) ((Obj.atom (some
    A)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))).comp (Word.whiskerL (Obj.atom none) (Word.assoc (Obj.atom (some A)) ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some d.dual)))) ((Obj.atom (some A)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some
    d.dual))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor
    (Obj.atom (some d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some
    A)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some A)) ((Obj.atom (some
    A)).tensor (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some A))) ((Obj.atom (some A)).tensor (Obj.atom (some
    d.dual))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom
    (some d.dual)) (Word.assoc (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))))).comp (((Word.whiskerL
    (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom
    (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A))
    (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    A)).tensor (Obj.atom (some d.dual))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual))
    (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))))).comp
    (((Word.whiskerL (Obj.atom none) (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor
    ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerR (Word.braid
    (Obj.atom (some A)) (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    A)).tensor (Obj.atom (some d.dual))))))))).comp (Word.whiskerL (Obj.atom none) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))))))
    (xL_tmplB3_eq_hb1_13 d) (xL_tmplB3_eq_hb2_13 d)) ≪≫ ((rebrConj (Word.fill A (xL_B3W13 d)) (Word.fill A (xL_B3W14 d)) (ctxIso (Word.fill A
    (((((((((((((Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some
    d.dual)) (Obj.atom none) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom (some A))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom none)) ((Obj.atom
    (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some
    d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom none) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some A))))))))).comp (((Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some
    A)) (Obj.atom none) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom none)) ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom (some A))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom none) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom
    none) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some
    A)))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom none)) ((Obj.atom (some A)).tensor
    ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom
    (some A)) (Word.assoc (Obj.atom none) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.assocInv (Obj.atom (some A)) (Obj.atom none) ((Obj.atom (some d.dual)).tensor
    ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some
    A)))))))).comp (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom none)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.assoc (Obj.atom none) (Obj.atom
    (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some
    A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A))
    (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp
    (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assoc
    (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor ((Obj.atom
    (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some
    d.dual)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some
    A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some
    d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) (Obj.atom (some A)))))))).comp (Word.whiskerL
    (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom
    (some A)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some d.dual))) (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A))
    (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom
    (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual))
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom
    (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom (some d.dual))) ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some
    A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some
    d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some d.dual)))
    ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some
    A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual))
    (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp
    (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some d.dual))) ((Obj.atom
    (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp ((((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual))
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp
    (Word.whiskerL (Obj.atom none) (Word.assocInv (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some
    d.dual)))) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))).comp (Word.assocInv (Obj.atom none) ((Obj.atom (some
    A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some d.dual))))) ((Obj.atom (some A)).tensor ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some A)))))))) (icW' (Word.whiskerL (Obj.fill A (Obj.atom none)) (Word.whiskerL (Obj.fill A (Obj.atom (some A))) (Word.whiskerL
    (Obj.fill A (Obj.atom (some d.dual))) (Word.braid (Obj.fill A (Obj.atom (some d.dual))) (Obj.fill A (Obj.atom (some d.dual))))))) (Word.whiskerL (Obj.fill A
    (Obj.atom (some A))) (Word.braid (Obj.fill A (Obj.atom (some d.dual))) (Obj.fill A (Obj.atom (some A)))))) (Word.fill A ((((((((Word.assoc (Obj.atom none)
    ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some d.dual))))) ((Obj.atom (some A)).tensor
    ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))).comp (Word.whiskerL (Obj.atom none) (Word.assoc (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some d.dual)))) ((Obj.atom (some A)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))).comp
    (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some
    d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL
    (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor
    ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some A)) (Obj.atom (some
    A)) (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom (some A)))
    (Obj.atom (some d.dual))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some A)) (Obj.atom (some A)) (Obj.atom (some
    d.dual)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom
    (some d.dual)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some A)) ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))).comp (Word.whiskerL
    (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR
    (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some A))) ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))).comp (Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some A)) (Obj.atom
    (some d.dual)) ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A))
    (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor
    (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual))
    (Obj.atom (some d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))).comp
    (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor
    ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.assocInv (Obj.atom
    (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor
    (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom (some d.dual))) ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))).comp (Word.whiskerL
    (Obj.atom none) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))))))) (xL_tmplB3_eq_hb1_14 d) (xL_tmplB3_eq_hb2_14 d)) ≪≫ ((rebrConj (Word.fill A
    (xL_B3W14 d)) (Word.fill A (xL_B3W15 d)) (ctxIso (Word.fill A (((((((((((Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom none) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor
    (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR
    (Word.braid (Obj.atom (some d.dual)) (Obj.atom none)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom none) (Obj.atom (some
    d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (((Word.whiskerL (Obj.atom (some A))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some A)) (Obj.atom none) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR
    (Word.braid (Obj.atom (some A)) (Obj.atom none)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor
    (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom none) (Obj.atom (some A))
    ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL
    (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom none) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom
    (some d.dual)) (Obj.atom none)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom none) (Obj.atom (some d.dual)) ((Obj.atom (some
    A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp
    (((Word.assocInv (Obj.atom (some A)) (Obj.atom none) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor
    ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom
    none)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.assoc (Obj.atom none) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor
    ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL
    (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some
    d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom
    (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some
    d.dual))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor
    (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv
    (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL
    (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom (some
    d.dual))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL
    (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some
    d.dual)) (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some d.dual)))
    (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) (Obj.atom (some A)))))))))).comp
    (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.atom
    (some A)) (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom
    (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A))
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor
    (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL
    (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) (Obj.atom (some d.dual)))
    ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))) (tlW (Obj.fill A (Obj.atom none)) (tlW (Obj.fill A (Obj.atom (some
    A))) (trW ((hexSVar₁W (Obj.fill A (Obj.atom (some d.dual))) (Obj.fill A (Obj.atom (some d.dual))) (Obj.fill A (Obj.atom (some d.dual))))).symm ((Obj.fill A
    (Obj.atom (some A))).tensor ((Obj.fill A (Obj.atom (some d.dual))).tensor (Obj.fill A (Obj.atom (some A)))))))) (Word.fill A ((((((((Word.whiskerL (Obj.atom
    none) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some d.dual))) ((Obj.atom (some
    A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor
    (Obj.atom (some A))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv
    (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL
    (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom
    (some d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL
    (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom
    (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.braid (Obj.atom
    (some d.dual)) (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some A)) (Obj.atom (some A)) (Obj.atom (some
    d.dual)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some
    d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom (some A))) (Obj.atom (some d.dual))))))))).comp
    (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some A)) (Obj.atom (some A)) (Obj.atom (some d.dual)))))))))).comp (((Word.whiskerL (Obj.atom
    none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some
    d.dual)) (Obj.atom (some A)) ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some
    A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some A)))
    ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom
    (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor (Obj.atom (some
    d.dual)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual))
    ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom
    (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A))
    (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor
    (Obj.atom (some d.dual)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))).comp (Word.whiskerL
    (Obj.atom none) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor
    ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))).comp (Word.whiskerL (Obj.atom none) (Word.assoc (Obj.atom (some
    d.dual)) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor
    (Obj.atom (some d.dual)))))))))))) (xL_tmplB3_eq_hb1_15 d) (xL_tmplB3_eq_hb2_15 d)) ≪≫ ((rebrConj (Word.fill A (xL_B3W15 d)) (Word.fill A (xL_B3W16 d))
    (ctxIso (Word.fill A (((((((((((Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv
    (Obj.atom (some d.dual)) (Obj.atom none) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL
    (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom
    none)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom none) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom
    (some d.dual)).tensor (Obj.atom (some A))))))))).comp (((Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom
    (some A)) (Obj.atom none) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom none)) ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom (some A))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom none) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom
    none) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some
    A)))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom none)) ((Obj.atom (some A)).tensor
    ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom
    (some A)) (Word.assoc (Obj.atom none) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.assocInv (Obj.atom (some A)) (Obj.atom none) ((Obj.atom (some d.dual)).tensor
    ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some
    A)))))))).comp (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom none)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.assoc (Obj.atom none) (Obj.atom
    (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some
    A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A))
    (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp
    (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assoc
    (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor ((Obj.atom
    (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some
    d.dual)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some
    A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some
    d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) (Obj.atom (some A)))))))).comp (Word.whiskerL
    (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom
    (some A)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some d.dual))) (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A))
    (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom
    (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual))
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom
    (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom (some d.dual))) ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some
    A)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some
    d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some d.dual))) ((Obj.atom (some
    A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR
    (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) (Obj.atom (some d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor
    (Obj.atom (some A)))))))))) (tlW (Obj.fill A (Obj.atom none)) (tlW (Obj.fill A (Obj.atom (some A))) (trW ((ybW' (Obj.fill A (Obj.atom (some d.dual)))
    (Obj.fill A (Obj.atom (some d.dual))) (Obj.fill A (Obj.atom (some d.dual))))).symm ((Obj.fill A (Obj.atom (some A))).tensor ((Obj.fill A (Obj.atom (some
    d.dual))).tensor (Obj.fill A (Obj.atom (some A)))))))) (Word.fill A (((((((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assoc
    (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom
    (some A))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some
    d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom
    none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some
    d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some A)))))))))).comp (((Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.assocInv (Obj.atom (some A)) (Obj.atom (some A)) (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid (Obj.atom
    (some A)) (Obj.atom (some A))) (Obj.atom (some d.dual))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some A)) (Obj.atom (some A))
    (Obj.atom (some d.dual)))))))))).comp (((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some A)) ((Obj.atom (some A)).tensor (Obj.atom (some
    d.dual)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some
    d.dual)) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some A))) ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))).comp
    (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.assoc (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))))).comp (((Word.whiskerL (Obj.atom none)
    (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A))
    (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some d.dual))) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    A)).tensor (Obj.atom (some d.dual))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual))
    (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))))).comp
    (((Word.whiskerL (Obj.atom none) (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor
    ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerR (Word.braid
    (Obj.atom (some A)) (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    A)).tensor (Obj.atom (some d.dual))))))))).comp (Word.whiskerL (Obj.atom none) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))))))
    (xL_tmplB3_eq_hb1_16 d) (xL_tmplB3_eq_hb2_16 d)) ≪≫ R))) := by
  unfold xL_tmplB3_4
  simp only [Iso.trans_assoc]

end

end TwoDualizableData

end Cattrace
