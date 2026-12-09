import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Tools

/-! # `XiCoreL_S1Transport.Lifts`: G4's fired letters of word 45 as hole-free words over `Option B`

G3 worker a450e, 2026-10-27 09:05Z (for G1's (U) and for (T)'s hole-free letters). Prefix `xcLS1_t`. No `sorry`.
`xcLS1_tFkw` is `xcLS1_tFk` (Tools) with every atom wrapped in `some`, so that `Word.fill X (xcLS1_tFkw d) = xcLS1_tFk d` for every filling `X`
(`xcLS1_tFkw_fill`, by `rfl`): the EV letters of the hole-words are `Word.whiskerL (Obj.atom none) (xcLS1_tFkw d)` (the hole as the idle left
whisker, `HoleFree`), and the transport of such a letter along `F` is the transport along the identity (`rfl`), hence a unit swap. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- G4's fired `s2` (`xcLS1_tF1`, word 45 factor 13) as a hole-free word over `Option B`. -/
abbrev xcLS1_tF1w (d : TwoDualizableData A) :=
(Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom (some A)) (Obj.atom (some
    d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))) (Word.assocInv ((Obj.atom
    (some A)).tensor (Obj.atom (some d.dual))) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))
    (Word.whiskerR (Word.braid ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))) (Obj.atom (some A))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some A)))))) (Word.comp (Word.assoc (Obj.atom (some A)) ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))) ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some A)) (Obj.atom (some
    d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))))

theorem xcLS1_tF1w_fill (d : TwoDualizableData A) (X : B) : Word.fill X (xcLS1_tF1w d) = xcLS1_tF1 d := rfl

theorem xcLS1_tF1w_proper (d : TwoDualizableData A) : (xcLS1_tF1w d).Proper := Word.proper_of_properB _ rfl

theorem xcLS1_tF1w_holes (d : TwoDualizableData A) : (xcLS1_tF1w d).src.holes ≤ 1 := Obj.holes_le_one _ rfl

/-- The erase of the lift is the fired letter itself. -/
theorem xcLS1_tF1w_erase (d : TwoDualizableData A) : (xcLS1_tF1w d).erase (xcLS1_tF1w_proper d) (xcLS1_tF1w_holes d) = xcLS1_tF1 d := rfl

/-- G4's fired `s3` (`xcLS1_tF2`, word 45 factor 14) as a hole-free word over `Option B`. -/
abbrev xcLS1_tF2w (d : TwoDualizableData A) :=
(Word.whiskerL (Obj.atom (some A)) (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some A)) ((Obj.atom (some A)).tensor
    ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))) (Word.assocInv ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some A))) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor
    (Obj.atom (some A))))))) (Word.whiskerR (Word.braid ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))) (Obj.atom (some A))) ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))) (Word.comp (Word.assoc (Obj.atom (some A))
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor
    (Obj.atom (some A)))))) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor
    ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))))

theorem xcLS1_tF2w_fill (d : TwoDualizableData A) (X : B) : Word.fill X (xcLS1_tF2w d) = xcLS1_tF2 d := rfl

theorem xcLS1_tF2w_proper (d : TwoDualizableData A) : (xcLS1_tF2w d).Proper := Word.proper_of_properB _ rfl

theorem xcLS1_tF2w_holes (d : TwoDualizableData A) : (xcLS1_tF2w d).src.holes ≤ 1 := Obj.holes_le_one _ rfl

/-- The erase of the lift is the fired letter itself. -/
theorem xcLS1_tF2w_erase (d : TwoDualizableData A) : (xcLS1_tF2w d).erase (xcLS1_tF2w_proper d) (xcLS1_tF2w_holes d) = xcLS1_tF2 d := rfl

/-- G4's fired `s4` (`xcLS1_tF3`, word 45 factor 15) as a hole-free word over `Option B`. -/
abbrev xcLS1_tF3w (d : TwoDualizableData A) :=
(Word.whiskerL (Obj.atom (some A)) (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom (some A)) (Word.comp (Word.whiskerL (Obj.atom (some
    d.dual)) (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some
    A)))))) (Word.assocInv (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some A))))))) (Word.assocInv (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some
    d.dual)))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))) (Word.assocInv ((Obj.atom (some A)).tensor ((Obj.atom
    (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some
    A))))) (Word.whiskerR (Word.braid ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))
    (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))) (Word.comp (Word.assoc (Obj.atom (some d.dual)) ((Obj.atom (some
    A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.comp (Word.assoc (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom
    (some d.dual)))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))) (Word.whiskerL (Obj.atom (some A)) (Word.comp (Word.assoc (Obj.atom (some d.dual))
    ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.assoc (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))))))

theorem xcLS1_tF3w_fill (d : TwoDualizableData A) (X : B) : Word.fill X (xcLS1_tF3w d) = xcLS1_tF3 d := rfl

theorem xcLS1_tF3w_proper (d : TwoDualizableData A) : (xcLS1_tF3w d).Proper := Word.proper_of_properB _ rfl

theorem xcLS1_tF3w_holes (d : TwoDualizableData A) : (xcLS1_tF3w d).src.holes ≤ 1 := Obj.holes_le_one _ rfl

/-- The erase of the lift is the fired letter itself. -/
theorem xcLS1_tF3w_erase (d : TwoDualizableData A) : (xcLS1_tF3w d).erase (xcLS1_tF3w_proper d) (xcLS1_tF3w_holes d) = xcLS1_tF3 d := rfl

/-- G4's fired `s5` (`xcLS1_tF4`, word 45 factor 16) as a hole-free word over `Option B`. -/
abbrev xcLS1_tF4w (d : TwoDualizableData A) :=
(Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some A)) (Word.comp (Word.braid (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))) (Word.assoc
    (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.atom (some d.dual)))))))))

theorem xcLS1_tF4w_fill (d : TwoDualizableData A) (X : B) : Word.fill X (xcLS1_tF4w d) = xcLS1_tF4 d := rfl

theorem xcLS1_tF4w_proper (d : TwoDualizableData A) : (xcLS1_tF4w d).Proper := Word.proper_of_properB _ rfl

theorem xcLS1_tF4w_holes (d : TwoDualizableData A) : (xcLS1_tF4w d).src.holes ≤ 1 := Obj.holes_le_one _ rfl

/-- The erase of the lift is the fired letter itself. -/
theorem xcLS1_tF4w_erase (d : TwoDualizableData A) : (xcLS1_tF4w d).erase (xcLS1_tF4w_proper d) (xcLS1_tF4w_holes d) = xcLS1_tF4 d := rfl

/-- G4's fired `s6` (`xcLS1_tF5`, word 45 factor 17) as a hole-free word over `Option B`. -/
abbrev xcLS1_tF5w (d : TwoDualizableData A) :=
(Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor
    ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))) (Word.assocInv ((Obj.atom (some
    A)).tensor (Obj.atom (some d.dual))) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor
    ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))) (Word.whiskerR (Word.braid ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))) (Obj.atom (some
    A))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some
    d.dual)))))))) (Word.comp (Word.assoc (Obj.atom (some A)) ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor ((Obj.atom
    (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))) (Word.whiskerL (Obj.atom (some A)) (Word.assoc
    (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    A)).tensor (Obj.atom (some d.dual))))))))))

theorem xcLS1_tF5w_fill (d : TwoDualizableData A) (X : B) : Word.fill X (xcLS1_tF5w d) = xcLS1_tF5 d := rfl

theorem xcLS1_tF5w_proper (d : TwoDualizableData A) : (xcLS1_tF5w d).Proper := Word.proper_of_properB _ rfl

theorem xcLS1_tF5w_holes (d : TwoDualizableData A) : (xcLS1_tF5w d).src.holes ≤ 1 := Obj.holes_le_one _ rfl

/-- The erase of the lift is the fired letter itself. -/
theorem xcLS1_tF5w_erase (d : TwoDualizableData A) : (xcLS1_tF5w d).erase (xcLS1_tF5w_proper d) (xcLS1_tF5w_holes d) = xcLS1_tF5 d := rfl

/-- G4's fired `s7` (`xcLS1_tF6`, word 45 factor 18) as a hole-free word over `Option B`. -/
abbrev xcLS1_tF6w (d : TwoDualizableData A) :=
Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.comp (Word.comp (Word.comp (Word.comp
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.atom (some
    d.dual))))) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some A)) (((Obj.atom (some d.dual)).tensor (Obj.atom (some A))).tensor (Obj.atom (some
    d.dual))))) (Word.assocInv ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))) (Obj.atom (some
    d.dual)))) (Word.whiskerR (Word.braid ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))) (Obj.atom
    (some d.dual)))) (Word.comp (Word.assoc ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))
    (Obj.atom (some d.dual))) (Word.comp (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) (((Obj.atom (some d.dual)).tensor (Obj.atom (some A))).tensor
    (Obj.atom (some d.dual)))) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some
    A)) (Obj.atom (some d.dual))))))))))

theorem xcLS1_tF6w_fill (d : TwoDualizableData A) (X : B) : Word.fill X (xcLS1_tF6w d) = xcLS1_tF6 d := rfl

theorem xcLS1_tF6w_proper (d : TwoDualizableData A) : (xcLS1_tF6w d).Proper := Word.proper_of_properB _ rfl

theorem xcLS1_tF6w_holes (d : TwoDualizableData A) : (xcLS1_tF6w d).src.holes ≤ 1 := Obj.holes_le_one _ rfl

/-- The erase of the lift is the fired letter itself. -/
theorem xcLS1_tF6w_erase (d : TwoDualizableData A) : (xcLS1_tF6w d).erase (xcLS1_tF6w_proper d) (xcLS1_tF6w_holes d) = xcLS1_tF6 d := rfl

end

end TwoDualizableData

end Cattrace
