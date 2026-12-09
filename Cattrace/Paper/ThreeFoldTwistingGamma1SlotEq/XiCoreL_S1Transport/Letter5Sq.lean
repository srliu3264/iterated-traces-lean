import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letter5Words

/-! # `XiCoreL_S1Transport.Letter5Sq`: letter 5 (`s6^Z`, W shape) — the reshaping of the square

G3 worker af404, 2026-10-27. Prefix `xcLS1_t5_`. No `sorry`. The reshaping `rebr` at the fill boundary carried to the ten strands
(`xcLS1_t5_rebr_fill`, `rebr_subst`) and the reshaping of the square (`xcLS1_t5_sq_reshape`): the generic square `squarePaste (xcLS1_tW𝕋 …)
(xcLS1_tW𝔼 …)` at letter 5 — which IS the template instance's transport-and-erase square by `rfl` — equals the station letter's square
conjugated by the two reshaping `rebr`s (`xcLS1_t_squarePaste_rebr`: `rebr_transport`, `rebr_eraseNat`). Its own module because the
`rfl` identification of `𝕋`/`𝔼` with `Word.transport`/`Word.eraseNat` of the template is the one costly elaboration (≈ 13 s). -/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-! ### The reshaping -/

/-- The reshaping `rebr` at the fill boundary, on the ten strands (`rebr_subst`). -/
theorem xcLS1_t5_rebr_fill (d : TwoDualizableData A) :
    rebr (Word.fill (A ⊗ d.dual) (xcLS1_t5_L5g d)) (Word.fill (A ⊗ d.dual) (xcLS1_tL5 d)) (xcLS1_t5_br_pair d) =
      rebr (xcLS1_t5_L5gσ d) (xcLS1_tL5σ d) (xcLS1_t5_br_σ d) :=
  (eq_of_heq (rebr_subst (xcLS1_tPair d) (unitObj B) (xcLS1_t5_L5g d) (xcLS1_tL5 d) (xcLS1_t5_br_σ d) (xcLS1_t5_br_pair d))).symm

/-- The generic square at letter 5 (`xcLS1_tW𝕋`/`𝔼`, the template's transport and erase by `rfl`) is the station letter's square conjugated by
the two reshaping `rebr`s (`xcLS1_t_squarePaste_rebr`). -/
theorem xcLS1_t5_sq_reshape (d : TwoDualizableData A) :
    squarePaste (xcLS1_tW𝕋 A d.dual A (T := xcLS1_t5_T d) d.coevDual (xcLS1_t5_e d)) (xcLS1_tW𝔼 A d.dual A (T := xcLS1_t5_T d) (xcLS1_t5_e d)) =
      whiskerLeftIso (Obj.hom d.coevDual (xcLS1_t5_L5g d).src ≫ Obj.eraseHom (xcLS1_t5_L5g d).src)
          (rebr ((xcLS1_t5_L5g d).erase (xcLS1_t5_L5g_proper d) (xcLS1_t5_L5g_holes d)) ((xcLS1_tL5 d).erase (xcLS1_tL5_proper d) (xcLS1_tL5_holes d))
            (xcLS1_t5_br_erase d)) ≪≫
        squarePaste (Word.transport d.coevDual (xcLS1_tL5 d)) (Word.eraseNat (xcLS1_tL5 d) (xcLS1_tL5_proper d) (xcLS1_tL5_holes d)) ≪≫
        whiskerRightIso (rebr (xcLS1_t5_L5gσ d) (xcLS1_tL5σ d) (xcLS1_t5_br_σ d)).symm
          (Obj.hom d.coevDual (xcLS1_t5_L5g d).tgt ≫ Obj.eraseHom (xcLS1_t5_L5g d).tgt) := by
  rw [← xcLS1_t5_rebr_fill]
  exact xcLS1_t_squarePaste_rebr d.coevDual (xcLS1_t5_L5g d) (xcLS1_tL5 d) (xcLS1_t5_L5g_proper d) (xcLS1_tL5_proper d) (xcLS1_t5_L5g_holes d)
    (xcLS1_t5_br_pair d) (xcLS1_t5_br_unit d) (xcLS1_t5_br_erase d)


end
end TwoDualizableData
end Cattrace
