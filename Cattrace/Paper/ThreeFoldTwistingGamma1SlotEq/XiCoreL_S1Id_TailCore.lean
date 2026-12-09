import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailAsmDefs
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailCoreMain

/-! # `XiCoreL_S1Id_TailCore`: `xcLS1_tail_θ₁` is `xcLS1_tail_Ψ` conjugated by the naturality of the sink's associator (G2 worker ad5f)

With `ν = assocInvNat (𝟙 A) (𝟙 A*) E ≪≫ assocInv ◁ tensorIdLeft : Zw ⊙ tAOut' ≅ tAOut ⊙ (A ⊗ A*) ◁ Ew` (the `assocInv` part of
`sinkBottomPast`, `Cell.assocInvNatR` evaluated): `θ₁ ▷ tAOut' ≫ tW50 ◁ ν = tW39 ◁ ν ≫ Ψ ▷ ((A ⊗ A*) ◁ Ew)` up to the associators.
Both sides are `xcLS1_cellH d (A ⊗ d.dual)` in the context `(tAIn, Qw ⊙ tAOut')` resp. `(tAIn, Word.whiskerL (A ⊗ A*) Ew)` between
bookkeeping cells of the same words: `ν = rebr` (`rebr_eq_cell (Cell.assocInvNatR …)`), `rebrConj_wrIso`, `rebrConj_wlIso`,
`rebr_trans_rebrConj`, `rebrConj_trans_rebr`, then `rebrConj_ctx'` with the braids of the contexts. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false

noncomputable section

/-- **The core: `xcLS1_tail_θ₁` is `xcLS1_tail_Ψ` conjugated by the naturality `ν` of the sink's associator.** Source: the `rebrConj`
calculus (MergeAssoc), `Cell.assocInvNatR` (Words) and `sinkBottomPast`'s `assocInv` part (NecklaceMoves).
Proof. (1) `ν := assocInvNat (𝟙 A) (𝟙 d.dual) E ≪≫ whiskerLeftIso (assocInv A d.dual X) (tensorIdLeft A d.dual E)` is
`(Cell.assocInvNatR (Obj.atom A) (Obj.atom d.dual) (xcLS1_tail_Ew d)).eval` once `tensorIdLeft A d.dual E = tensorIsoL ((tensorFun B).mapId
(A, d.dual)) E` (both are `(tensorFun B).map₂Iso` of the same pair; `Iso.ext` and `rfl`), hence `ν = rebr (Zw ⊙ tAOut') (tAOut ⊙ Word.whiskerL
(A ⊗ A*) Ew) _` by `rebr_eq_cell` (`tAOut' := Word.assocInv (atom A) (atom d.dual) X'`). (2) Left side: `whiskerRightIso θ₁ a'` with
`θ₁ = rebrConj (tW39 ⊙ Zw) (tW50 ⊙ Zw) (ctxIso tAIn cellHs Qw)` is `rebrConj ((tW39 ⊙ Zw) ⊙ tAOut') ((tW50 ⊙ Zw) ⊙ tAOut') (ctxIso tAIn cellHs
(Qw ⊙ tAOut'))` (`rebrConj_wrIso`, `rebrConj_ctx_wr`); the associators `α_` are `rebr`s of the re-bracketed words (`rebr_eq_cell
(Cell.compAssoc _ _ _)`), `whiskerLeftIso tW50.eval ν = rebr (tW50 ⊙ (Zw ⊙ tAOut')) (tW50 ⊙ (tAOut ⊙ wl Ew)) _` (`rebr_compL`); `rebr_trans_rebrConj`
and `rebrConj_trans_rebr` absorb them: the left side is `rebrConj ((tW39 ⊙ Zw) ⊙ tAOut') ((tW50 ⊙ tAOut) ⊙ wl Ew) (ctxIso tAIn cellHs (Qw ⊙
tAOut')) _ _`. (3) Right side: `Ψ = rebrConj (tW39 ⊙ tAOut) (tW50 ⊙ tAOut) (wlIso tAIn cellHs)`; `whiskerRightIso Ψ (𝟙 (A ⊗ A*) ⊗ₘ E)` is
`rebrConj ((tW39 ⊙ tAOut) ⊙ wl Ew) ((tW50 ⊙ tAOut) ⊙ wl Ew) (wrIso (wlIso tAIn cellHs) (wl Ew))` (`rebrConj_wrIso`) and `wrIso (wlIso pre η) post`
is `ctxIso pre η post` up to the padding by `Word.id` (`rebrConj_wr_pad`, `rebrConj_ctx_wr`); the associators and `whiskerLeftIso tW39.eval ν`
are absorbed as in (2): the right side is `rebrConj (same) (same) (ctxIso tAIn cellHs (Word.id _ ⊙ wl Ew)) _ _`. (4) `rebrConj_ctx'` with
`pre' = tAIn`, `post' = Word.id _ ⊙ wl Ew`: `(Qw ⊙ tAOut').braids = (Word.id _ ⊙ wl Ew).braids` (both are the one braid of `s8` with the
strands `A A* A` below it, by the braids simp set) closes the equation. -/
theorem xcLS1_tail_core (d : TwoDualizableData A) :
    whiskerRightIso (xcLS1_tail_θ₁ d) (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (assocInvNat (𝟙 A) (𝟙 d.dual) ((𝟙 A ⊗ₘ ((((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (assocInv (A ⊗ d.dual) d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))) ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) (tensorIdLeft A d.dual ((𝟙 A ⊗ₘ ((((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (assocInv (A ⊗ d.dual) d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))))) ≪≫ (α_ _ _ _).symm =
      α_ _ _ _ ≪≫ whiskerLeftIso _ (assocInvNat (𝟙 A) (𝟙 d.dual) ((𝟙 A ⊗ₘ ((((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (assocInv (A ⊗ d.dual) d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))) ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) (tensorIdLeft A d.dual ((𝟙 A ⊗ₘ ((((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (assocInv (A ⊗ d.dual) d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))))) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (xcLS1_tail_Ψ d) (𝟙 (A ⊗ d.dual) ⊗ₘ ((𝟙 A ⊗ₘ ((((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (assocInv (A ⊗ d.dual) d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))))) := by
  exact xcLS1_tailCore_cells (Obj.atom A) (Obj.atom d.dual) (xcLS1_tX d)
    ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))))
    (xcLS1_tW39 d) (xcLS1_tW50 d) (xcLS1_tAIn d) _ _ (xcLS1_tail_cellHs d) (xcLS1_tail_Ew d)
    (xcLS1_tail_brθ₁ d) (xcLS1_tail_brθ₂ d) (xcLS1_tail_brΨ₁ d) (xcLS1_tail_brΨ₂ d) (xcLS1_tail_θ₁ d) (xcLS1_tail_Ψ d) _
    rfl rfl rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl

end

end TwoDualizableData

end Cattrace
