import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiKillTools

/-!
# `XiCoreL_C`: the kill shape for the generated Ξ chains (G1)

Support for `xcLC_core` (`XiCoreL_C.lean`). The interchange/kill bridge at a braid-free kill that this file first stated
(`xcLC_ic_kill`, with its bookkeeping `xcLC_br₁`, `xcLC_br₂`, `xcLC_icW_braidfree_eq_rebr`) is now the library's `ic_kill_free`
(`XiKillTools`, with `kill_free_br₁`, `kill_free_br₂`, `icW_braidfree_eq_rebr`), which is used in its place. What remains here is
the shape of the kill in the generated chains: the kill `η` sits under `tlW P` and three `trW`s, in a context of three associators,
and the stacked laws (`rebrConj_tr_tr_assoc` twice, `rebrConj_tl_tr_swap`) bring it to the generated shape `tlW P (trW η (Q₁ ⊗ (Q₂ ⊗ T)))`.
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

section KillShape

/-- The stacked laws at the top: `((U_P ⊗ η) ⊗ U_{Q₁}) ⊗ U_{Q₂}) ⊗ U_T` in a context is `U_P ⊗ (η ⊗ U_{Q₁ ⊗ (Q₂ ⊗ T)})` in the context
moved across three associators (`rebrConj_tr_tr_assoc` twice, `rebrConj_tl_tr_swap`). -/
theorem xcLC_kill_shape {m n : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval) (P Q₁ Q₂ T : Obj B) {a b : Obj B}
    (A : Word a ((((P.tensor m).tensor Q₁).tensor Q₂).tensor T)) (D' : Word (P.tensor (n.tensor (Q₁.tensor (Q₂.tensor T)))) b)
    {x y : Word a b}
    (h₁ : x.braids = (A.comp ((Word.whiskerR (Word.whiskerR (Word.whiskerR (Word.whiskerL P ws) Q₁) Q₂) T).comp
      ((Word.assoc ((P.tensor n).tensor Q₁) Q₂ T).comp ((Word.assoc (P.tensor n) Q₁ (Q₂.tensor T)).comp
        ((Word.assoc P n (Q₁.tensor (Q₂.tensor T))).comp D'))))).braids)
    (h₂ : (A.comp ((Word.whiskerR (Word.whiskerR (Word.whiskerR (Word.whiskerL P wt) Q₁) Q₂) T).comp
      ((Word.assoc ((P.tensor n).tensor Q₁) Q₂ T).comp ((Word.assoc (P.tensor n) Q₁ (Q₂.tensor T)).comp
        ((Word.assoc P n (Q₁.tensor (Q₂.tensor T))).comp D'))))).braids = y.braids)
    (h₁' : x.braids = ((((A.comp (Word.assoc ((P.tensor m).tensor Q₁) Q₂ T)).comp (Word.assoc (P.tensor m) Q₁ (Q₂.tensor T))).comp
      (Word.assoc P m (Q₁.tensor (Q₂.tensor T)))).comp ((Word.whiskerL P (Word.whiskerR ws (Q₁.tensor (Q₂.tensor T)))).comp D')).braids)
    (h₂' : ((((A.comp (Word.assoc ((P.tensor m).tensor Q₁) Q₂ T)).comp (Word.assoc (P.tensor m) Q₁ (Q₂.tensor T))).comp
      (Word.assoc P m (Q₁.tensor (Q₂.tensor T)))).comp ((Word.whiskerL P (Word.whiskerR wt (Q₁.tensor (Q₂.tensor T)))).comp D')).braids =
      y.braids) :
    rebrConj x y (ctxIso A (trW (trW (trW (tlW P η) Q₁) Q₂) T)
        ((Word.assoc ((P.tensor n).tensor Q₁) Q₂ T).comp ((Word.assoc (P.tensor n) Q₁ (Q₂.tensor T)).comp
          ((Word.assoc P n (Q₁.tensor (Q₂.tensor T))).comp D')))) h₁ h₂ =
      rebrConj x y (ctxIso (((A.comp (Word.assoc ((P.tensor m).tensor Q₁) Q₂ T)).comp (Word.assoc (P.tensor m) Q₁ (Q₂.tensor T))).comp
          (Word.assoc P m (Q₁.tensor (Q₂.tensor T)))) (tlW P (trW η (Q₁.tensor (Q₂.tensor T)))) D') h₁' h₂' := by
  rw [rebrConj_tr_tr_assoc, rebrConj_tr_tr_assoc, rebrConj_tl_tr_swap]

end KillShape

end TwoDualizableData
end Cattrace
