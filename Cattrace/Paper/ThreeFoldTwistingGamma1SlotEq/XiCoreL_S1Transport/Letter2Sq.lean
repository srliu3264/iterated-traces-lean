import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letter2Words

/-! # `XiCoreL_S1Transport.Letter2Sq`: letter 2 (`s3^Z`, W shape under `A`) — the reshaping of the square

G3 worker af404, 2026-10-27. Prefix `xcLS1_t2_`. No `sorry`. The reshaping `rebr` at the fill boundary on the ten strands (`rebr_subst`) and the
reshaping of the square: the G4-shaped letter's transport-and-erase square — `whiskerNatLeft (𝟙 A)` of the generic `𝕋`/`𝔼` at letter 2's inner data,
by `rfl` — equals the station letter's square conjugated by the two reshaping `rebr`s (`xcLS1_t_squarePaste_rebr`). -/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- The reshaping `rebr` at the fill boundary, on the ten strands (`rebr_subst`). -/
theorem xcLS1_t2_rebr_fill (d : TwoDualizableData A) :
    rebr (Word.fill (A ⊗ d.dual) (xcLS1_t2_L2g d)) (Word.fill (A ⊗ d.dual) (xcLS1_tL2 d)) (xcLS1_t2_br_pair d) =
      rebr (xcLS1_t2_L2gσ d) (xcLS1_tL2σ d) (xcLS1_t2_br_σ d) :=
  (eq_of_heq (rebr_subst (xcLS1_tPair d) (unitObj B) (xcLS1_t2_L2g d) (xcLS1_tL2 d) (xcLS1_t2_br_σ d) (xcLS1_t2_br_pair d))).symm

/-- The G4-shaped letter's square is `whiskerNatLeft (𝟙 A)` of the generic `𝕋`/`𝔼` at the inner data (by definition). -/
theorem xcLS1_t2_sq_eq (d : TwoDualizableData A) :
    squarePaste (Word.transport d.coevDual (xcLS1_t2_L2g d)) (Word.eraseNat (xcLS1_t2_L2g d) (xcLS1_t2_L2g_proper d) (xcLS1_t2_L2g_holes d)) =
      squarePaste (whiskerNatLeft (𝟙 A) (xcLS1_tW𝕋 d.dual A A (T := xcLS1_t2_T d) d.coevDual (xcLS1_t2_e d)))
        (whiskerNatLeft (𝟙 A) (xcLS1_tW𝔼 d.dual A A (T := xcLS1_t2_T d) (xcLS1_t2_e d))) := rfl

/-- The reshaping of the square: the G4-shaped letter's square equals the station letter's conjugated by the two reshaping `rebr`s. -/
theorem xcLS1_t2_sq_reshape (d : TwoDualizableData A) :
    squarePaste (whiskerNatLeft (𝟙 A) (xcLS1_tW𝕋 d.dual A A (T := xcLS1_t2_T d) d.coevDual (xcLS1_t2_e d)))
        (whiskerNatLeft (𝟙 A) (xcLS1_tW𝔼 d.dual A A (T := xcLS1_t2_T d) (xcLS1_t2_e d))) =
      whiskerLeftIso (Obj.hom d.coevDual (xcLS1_t2_L2g d).src ≫ Obj.eraseHom (xcLS1_t2_L2g d).src)
          (rebr ((xcLS1_t2_L2g d).erase (xcLS1_t2_L2g_proper d) (xcLS1_t2_L2g_holes d)) ((xcLS1_tL2 d).erase (xcLS1_tL2_proper d) (xcLS1_tL2_holes d))
            (xcLS1_t2_br_erase d)) ≪≫
        squarePaste (Word.transport d.coevDual (xcLS1_tL2 d)) (Word.eraseNat (xcLS1_tL2 d) (xcLS1_tL2_proper d) (xcLS1_tL2_holes d)) ≪≫
        whiskerRightIso (rebr (xcLS1_t2_L2gσ d) (xcLS1_tL2σ d) (xcLS1_t2_br_σ d)).symm
          (Obj.hom d.coevDual (xcLS1_t2_L2g d).tgt ≫ Obj.eraseHom (xcLS1_t2_L2g d).tgt) := by
  rw [← xcLS1_t2_sq_eq, ← xcLS1_t2_rebr_fill]
  exact xcLS1_t_squarePaste_rebr d.coevDual (xcLS1_t2_L2g d) (xcLS1_tL2 d) (xcLS1_t2_L2g_proper d) (xcLS1_tL2_proper d) (xcLS1_t2_L2g_holes d)
    (xcLS1_t2_br_pair d) (xcLS1_t2_br_unit d) (xcLS1_t2_br_erase d)

end
end TwoDualizableData
end Cattrace
