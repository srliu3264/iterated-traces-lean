import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1UnitSide.Slide

/-! # `XiCoreL_S1UnitSide.Words`: the station `xcLS1_HWPi` in G4's shape, and its squares (G1)

Support for `xcLS1_unitSide` (G1 worker ab2520c9, 2026-10-30; prefix `xcLS1_u`). The station `xcLS1_HWPi` is left-nested and its letters are
spliced as the station reads them; G4's bricks read the same letters in G4's shape, right-nested: the slide's hole word `xcLS1_uMw` (Slide),
then the hole whiskered on the left of G4's fired letters `s2 … s7` (`xcLS1_uLg2 … uLg6` of Groups, `xcLS1_tL6g` of HoleFree). `xcLS1_uR` is
that word; it has the braidings of `xcLS1_HWPi` filled by the pair, by the unit, erased, and on the ten strands (`xcLS1_uR_br*`), so the
station's transport-and-erase square is `xcLS1_uR`'s conjugated by two bookkeeping cells (`xcLS1_u_hSP`, from the landed
`Letter6.xcLS1_t_squarePaste_rebr` and `rebr_subst` at the fill boundary), and `xcLS1_uR`'s square is the right-nested `compNat` of the
slide's square and the hole-free squares of the letters (`xcLS1_u𝕋g`, `xcLS1_u𝔼g`; Groups' `xcLS1_uLgk_transport/_eraseNat`). No `sorry`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- A word under the idle pair `A, A*` as two strands: `U_A ⊗ (U_A* ⊗ w)` (G4's `U ⊗ s_k`). -/
abbrev xcLS1_uF (d : TwoDualizableData A) {s t : Obj B} (w : Word s t) :=
  Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) w)

/-- A word under the idle pair as one strand: `U_{A⊗A*} ⊗ w` (the hole word's letter with the pair substituted). -/
abbrev xcLS1_uG (d : TwoDualizableData A) {s t : Obj B} (w : Word s t) :=
  Word.whiskerL ((Obj.atom A).tensor (Obj.atom d.dual)) w

/-- **The station in G4's shape**, right-nested: the slide's hole word, then the hole whiskered on the left of G4's fired letters. -/
abbrev xcLS1_uR (d : TwoDualizableData A) : Word (xcLS1_HWPi d).src (xcLS1_HWPi d).tgt :=
  Word.comp (xcLS1_uMw d) (Word.comp (xcLS1_uLg2 d) (Word.comp (xcLS1_uLg3 d) (Word.comp (xcLS1_uLg4 d)
    (Word.comp (xcLS1_uLg5 d) (Word.comp (xcLS1_uLg6 d) (xcLS1_tL6g d))))))

theorem xcLS1_uR_proper (d : TwoDualizableData A) : (xcLS1_uR d).Proper := Word.proper_of_properB _ rfl
theorem xcLS1_uR_holes (d : TwoDualizableData A) : (xcLS1_uR d).src.holes ≤ 1 := Obj.holes_le_one _ rfl

/-- The erased station in G4's shape. -/
abbrev xcLS1_uRe (d : TwoDualizableData A) := (xcLS1_uR d).erase (xcLS1_uR_proper d) (xcLS1_uR_holes d)
/-- The station in G4's shape on the ten strands (the pair substituted for the hole). -/
abbrev xcLS1_uRσ (d : TwoDualizableData A) := ((xcLS1_uR d).subst (xcLS1_tPair d)).fill (unitObj B)

/-- The erased station in G4's shape is the erased slide word then G4's fired word 45. -/
theorem xcLS1_uRe_eq (d : TwoDualizableData A) : xcLS1_uRe d = Word.comp (xcLS1_uMe d) (xcLS1_tW45 d) := rfl

/-- The ten-strand station in G4's shape: the slid chain then the fired letters under the pair as one strand. -/
theorem xcLS1_uRσ_eq (d : TwoDualizableData A) :
    xcLS1_uRσ d = Word.comp (xcLS1_uMσ d) (Word.comp (xcLS1_uG d (xcLS1_tF1 d)) (Word.comp (xcLS1_uG d (xcLS1_tF2 d))
      (Word.comp (xcLS1_uG d (xcLS1_tF3 d)) (Word.comp (xcLS1_uG d (xcLS1_tF4 d)) (Word.comp (xcLS1_uG d (xcLS1_tF5 d))
        (xcLS1_uG d (xcLS1_tF6 d))))))) := rfl

/-- G4's word 50 is the slide's crossing then the fired letters under the pair, right-nested. -/
theorem xcLS1_u_tW50_eq (d : TwoDualizableData A) :
    xcLS1_tW50 d = Word.comp (xcLS1_uS1Zw d) (Word.comp (xcLS1_uF d (xcLS1_tF1 d)) (Word.comp (xcLS1_uF d (xcLS1_tF2 d))
      (Word.comp (xcLS1_uF d (xcLS1_tF3 d)) (Word.comp (xcLS1_uF d (xcLS1_tF4 d)) (Word.comp (xcLS1_uF d (xcLS1_tF5 d))
        (xcLS1_uF d (xcLS1_tF6 d))))))) := rfl

/-! ### The braidings agree -/

theorem xcLS1_uR_brX (d : TwoDualizableData A) :
    ((xcLS1_HWPi d).fill (A ⊗ d.dual)).braids = ((xcLS1_uR d).fill (A ⊗ d.dual)).braids := by
  simp only [Word.fill, Obj.fill, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xcLS1_uR_brI (d : TwoDualizableData A) :
    ((xcLS1_HWPi d).fill (unitObj B)).braids = ((xcLS1_uR d).fill (unitObj B)).braids := by
  simp only [Word.fill, Obj.fill, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xcLS1_uR_brE (d : TwoDualizableData A) : (xcLS1_feHWPie d).braids = (xcLS1_uRe d).braids := by
  simp only [xcLS1_feHWPie, Word.erase, Word.glueL, Word.glueR, Word.braidE, Word.assocE, Word.assocInvE, Obj.erase, Obj.glue,
    Obj.isHole, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xcLS1_uR_brσ (d : TwoDualizableData A) : (xcLS1_tHWPiσ d).braids = (xcLS1_uRσ d).braids := by
  simp only [xcLS1_tHWPiσ, xcLS1_uRσ, xcLS1_tPair, Word.subst, Obj.subst, Word.fill, Obj.fill, Word.braids, Word.braidsAux,
    Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-- The braids of the pair-grouping of the cell carried to G4's shape (the kappa identity's bookkeeping). -/
theorem xcLS1_uR_brK (d : TwoDualizableData A) :
    (Word.comp (xcLS1_tW50 d) (xcLS1_tAOut d)).braids = (Word.comp (xcLS1_tAIn d) (xcLS1_uRσ d)).braids :=
  (xcLS1_tBr50 d).symm.trans (braids_compL (xcLS1_tAIn d) (xcLS1_uR_brσ d))

/-- The braids of the fired bookkeeping of G4's shape. -/
theorem xcLS1_uRe_br45 (d : TwoDualizableData A) : (xcLS1_uRe d).braids = (xcLS1_tW45 d).braids :=
  (xcLS1_uR_brE d).symm.trans (xcLS1_tBr45' d).symm

end

end TwoDualizableData

end Cattrace
