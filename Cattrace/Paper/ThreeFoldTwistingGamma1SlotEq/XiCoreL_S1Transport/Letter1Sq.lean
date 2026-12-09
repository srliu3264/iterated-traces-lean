import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letter1Words
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letter6

/-! # `XiCoreL_S1Transport.Letter1Sq`: letter 1 (`s2^Z`, Z shape under `A A*`) — the reshaping of the square

G1 worker (D1 taker), 2026-10-27. Prefix `xcLS1_tL1`. No `sorry`. The reshaping `rebr` at the fill boundary on the ten strands
(`rebr_subst`), the hole-free nesting letters' transports as unit swaps (`Word.transport_id`), the G4-shaped letter's transport-and-erase
square as `whiskerNatLeft (𝟙 A) (whiskerNatLeft (𝟙 A*) ·)` of the generic `𝕋`/`𝔼` at letter 1's data (by `rfl` after the unit swaps), and the
reshaping of the square: it equals the station letter's square conjugated by the two reshaping `rebr`s (`xcLS1_t_squarePaste_rebr`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- The reshaping `rebr` at the fill boundary, on the ten strands (`rebr_subst`). -/
theorem xcLS1_tL1_rebr_fill (d : TwoDualizableData A) :
    rebr (Word.fill (A ⊗ d.dual) (xcLS1_tL1g d)) (Word.fill (A ⊗ d.dual) (xcLS1_tL1 d)) (xcLS1_tL1_br_pair d) =
      rebr (xcLS1_tL1gσ d) (xcLS1_tL1σ d) (xcLS1_tL1_br_σ d) :=
  (eq_of_heq (rebr_subst (xcLS1_tPair d) (unitObj B) (xcLS1_tL1g d) (xcLS1_tL1 d) (xcLS1_tL1_br_σ d) (xcLS1_tL1_br_pair d))).symm

/-- The unit swaps of the Z statement at letter 1's nesting letters. -/
abbrev xcLS1_tL1_nE (d : TwoDualizableData A) :=
  unitSwapIso (xcLS1_tL1_ιn d) (xcLS1_tιTens (xcLS1_tL1_ιZ d) (xcLS1_tιCons A (xcLS1_tL1_ιT d))) (xcLS1_tL1_Ew d).eval
abbrev xcLS1_tL1_nE' (d : TwoDualizableData A) :=
  unitSwapIso (xcLS1_tιTens (xcLS1_tL1_ιZ d) (xcLS1_tL1_ιT d)) (xcLS1_tL1_ιn' d) (xcLS1_tL1_E'w d).eval

/-- The hole-free nesting `E` transports along the sink as the unit swap (`Word.transport_id`). -/
theorem xcLS1_tL1_Eh_transport (d : TwoDualizableData A) :
    Word.transport d.coevDual (xcLS1_tL1_Eh d) = xcLS1_tL1_nE d := by
  rw [show Word.transport d.coevDual (xcLS1_tL1_Eh d) = Word.transport (𝟙 (A ⊗ d.dual)) (xcLS1_tL1_Eh d) from rfl, Word.transport_id]; rfl

theorem xcLS1_tL1_E'h_transport (d : TwoDualizableData A) :
    Word.transport d.coevDual (xcLS1_tL1_E'h d) = xcLS1_tL1_nE' d := by
  rw [show Word.transport d.coevDual (xcLS1_tL1_E'h d) = Word.transport (𝟙 (A ⊗ d.dual)) (xcLS1_tL1_E'h d) from rfl, Word.transport_id]; rfl

/-- The hole-free nesting `E`'s unit removal is the same unit swap. -/
theorem xcLS1_tL1_Eh_eraseNat (d : TwoDualizableData A) (hp : (xcLS1_tL1_Eh d).Proper) (h : (xcLS1_tL1_Eh d).src.holes ≤ 1) :
    Word.eraseNat (xcLS1_tL1_Eh d) hp h = xcLS1_tL1_nE d := by
  rw [show Word.eraseNat (xcLS1_tL1_Eh d) hp h = Word.transport (𝟙 (unitObj B)) (xcLS1_tL1_Eh d) from rfl, Word.transport_id]; rfl

theorem xcLS1_tL1_E'h_eraseNat (d : TwoDualizableData A) (hp : (xcLS1_tL1_E'h d).Proper) (h : (xcLS1_tL1_E'h d).src.holes ≤ 1) :
    Word.eraseNat (xcLS1_tL1_E'h d) hp h = xcLS1_tL1_nE' d := by
  rw [show Word.eraseNat (xcLS1_tL1_E'h d) hp h = Word.transport (𝟙 (unitObj B)) (xcLS1_tL1_E'h d) from rfl, Word.transport_id]; rfl

/-- The generic `𝕋`/`𝔼` of the Z shape at letter 1's data (the forms of `xcLS1_t_Z_sq`). -/
abbrev xcLS1_tL1_𝕋 (d : TwoDualizableData A) :=
  xcLS1_tZ𝕋 A (xcLS1_tL1_Ew d) (xcLS1_tL1_E'w d) d.coevDual (xcLS1_tL1_eZ d) (xcLS1_tL1_eT d) (xcLS1_tL1_en d) (xcLS1_tL1_en' d)
    (xcLS1_tL1_nE d) (xcLS1_tL1_nE' d)
abbrev xcLS1_tL1_𝔼 (d : TwoDualizableData A) :=
  xcLS1_tZ𝔼 A (xcLS1_tL1_Ew d) (xcLS1_tL1_E'w d) (xcLS1_tL1_eZ d) (xcLS1_tL1_eT d) (xcLS1_tL1_en d) (xcLS1_tL1_en' d)
    (xcLS1_tL1_nE d) (xcLS1_tL1_nE' d)

/-- The G4-shaped letter's transport is `whiskerNatLeft (𝟙 A) (whiskerNatLeft (𝟙 A*) ·)` of the generic `𝕋` (by definition, the two
nesting letters' transports being the unit swaps). -/
theorem xcLS1_tL1g_transport (d : TwoDualizableData A) :
    Word.transport d.coevDual (xcLS1_tL1g d) = whiskerNatLeft (𝟙 A) (whiskerNatLeft (𝟙 d.dual) (xcLS1_tL1_𝕋 d)) := by
  rw [show Word.transport d.coevDual (xcLS1_tL1g d) = whiskerNatLeft (𝟙 A) (whiskerNatLeft (𝟙 d.dual)
      (xcLS1_tZ𝕋 A (xcLS1_tL1_Ew d) (xcLS1_tL1_E'w d) d.coevDual (xcLS1_tL1_eZ d) (xcLS1_tL1_eT d) (xcLS1_tL1_en d) (xcLS1_tL1_en' d)
        (Word.transport d.coevDual (xcLS1_tL1_Eh d)) (Word.transport d.coevDual (xcLS1_tL1_E'h d)))) from rfl,
    xcLS1_tL1_Eh_transport, xcLS1_tL1_E'h_transport]

/-- The G4-shaped letter's unit removal is `whiskerNatLeft (𝟙 A) (whiskerNatLeft (𝟙 A*) ·)` of the generic `𝔼`. -/
theorem xcLS1_tL1g_eraseNat (d : TwoDualizableData A) :
    Word.eraseNat (xcLS1_tL1g d) (xcLS1_tL1g_proper d) (xcLS1_tL1g_holes d) =
      whiskerNatLeft (𝟙 A) (whiskerNatLeft (𝟙 d.dual) (xcLS1_tL1_𝔼 d)) := by
  rw [show Word.eraseNat (xcLS1_tL1g d) (xcLS1_tL1g_proper d) (xcLS1_tL1g_holes d) = whiskerNatLeft (𝟙 A) (whiskerNatLeft (𝟙 d.dual)
      (xcLS1_tZ𝔼 A (xcLS1_tL1_Ew d) (xcLS1_tL1_E'w d) (xcLS1_tL1_eZ d) (xcLS1_tL1_eT d) (xcLS1_tL1_en d) (xcLS1_tL1_en' d)
        (Word.eraseNat (xcLS1_tL1_Eh d) (Word.proper_of_properB _ rfl) (Obj.holes_le_one _ rfl))
        (Word.eraseNat (xcLS1_tL1_E'h d) (Word.proper_of_properB _ rfl) (Obj.holes_le_one _ rfl)))) from rfl,
    xcLS1_tL1_Eh_eraseNat, xcLS1_tL1_E'h_eraseNat]

/-- The reshaping of the square: the G4-shaped letter's square (in the generic form) equals the station letter's conjugated by the two
reshaping `rebr`s. -/
theorem xcLS1_tL1_sq_reshape (d : TwoDualizableData A) :
    squarePaste (whiskerNatLeft (𝟙 A) (whiskerNatLeft (𝟙 d.dual) (xcLS1_tL1_𝕋 d)))
        (whiskerNatLeft (𝟙 A) (whiskerNatLeft (𝟙 d.dual) (xcLS1_tL1_𝔼 d))) =
      whiskerLeftIso (Obj.hom d.coevDual (xcLS1_tL1g d).src ≫ Obj.eraseHom (xcLS1_tL1g d).src)
          (rebr ((xcLS1_tL1g d).erase (xcLS1_tL1g_proper d) (xcLS1_tL1g_holes d)) ((xcLS1_tL1 d).erase (xcLS1_tL1_proper d) (xcLS1_tL1_holes d))
            (xcLS1_tL1_br_erase d)) ≪≫
        squarePaste (Word.transport d.coevDual (xcLS1_tL1 d)) (Word.eraseNat (xcLS1_tL1 d) (xcLS1_tL1_proper d) (xcLS1_tL1_holes d)) ≪≫
        whiskerRightIso (rebr (xcLS1_tL1gσ d) (xcLS1_tL1σ d) (xcLS1_tL1_br_σ d)).symm
          (Obj.hom d.coevDual (xcLS1_tL1g d).tgt ≫ Obj.eraseHom (xcLS1_tL1g d).tgt) := by
  rw [← xcLS1_tL1g_transport, ← xcLS1_tL1g_eraseNat, ← xcLS1_tL1_rebr_fill]
  exact xcLS1_t_squarePaste_rebr d.coevDual (xcLS1_tL1g d) (xcLS1_tL1 d) (xcLS1_tL1g_proper d) (xcLS1_tL1_proper d) (xcLS1_tL1g_holes d)
    (xcLS1_tL1_br_pair d) (xcLS1_tL1_br_unit d) (xcLS1_tL1_br_erase d)

end

end TwoDualizableData

end Cattrace
