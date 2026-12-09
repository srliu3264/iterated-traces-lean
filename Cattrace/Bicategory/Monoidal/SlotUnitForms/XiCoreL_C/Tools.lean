import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_C.Bridge

/-!
# `XiCoreL_C`: generic braids facts and the kill-shape law with derived side conditions (G1)

The braids equalities that `ic_kill_free` (XiKillTools), the re-contexting of its kills and `xcLC_kill_shape` need, stated once over word
variables (one `simp` on small generic words) so that their instances on the ten-strand chains cost nothing; `xcLC_kill_shape'`
is `xcLC_kill_shape` with its two side conditions derived from `h₁`, `h₂`.
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
section Braids
variable {B : Type u} {a b s m t t' : Obj B} (pre : Word a (s.tensor t)) (u₁ : Word s m) (u₂ : Word m s) (v : Word t t') (post : Word (s.tensor t') b)
  (w : Word s s)

theorem xcLC_br_k₂ : (pre.comp ((icSrc u₁ v).comp ((Word.whiskerR u₂ t').comp post))).braids =
    ((pre.comp (Word.whiskerL s v)).comp ((Word.whiskerR (u₁.comp u₂) t').comp post)).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append]

theorem xcLC_br_hw₂ (hw : w.braids = []) : (icTgt w v).braids = (icSrc w v).braids := by
  have hw' : w.braidsAux [] = [] := hw
  simp only [Word.braids, Word.braidsAux, List.nil_append, List.append_nil, hw']

theorem xcLC_br_hw₃ (hw : w.braids = []) :
    (pre.comp ((Word.whiskerR w t).comp ((Word.whiskerL s v).comp post))).braids =
      ((pre.comp (Word.whiskerL s v)).comp ((Word.whiskerR w t').comp post)).braids := by
  have hw' : w.braidsAux [] = [] := hw
  simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, hw']

end Braids

section KillCtx
variable {B : Type u} (P nAB Q₁ Q₂ T : Obj B) {z b : Obj B} (M₂ : Word (((P.tensor nAB).tensor Q₁).tensor Q₂) z) (rest : Word (z.tensor T) b)

/-- The three associators forward and back, inserted before a right-whiskered word: bookkeeping. -/
theorem xcLC_br_ctxK : ((Word.whiskerR M₂ T).comp rest).braids =
    ((Word.assoc ((P.tensor nAB).tensor Q₁) Q₂ T).comp ((Word.assoc (P.tensor nAB) Q₁ (Q₂.tensor T)).comp
      ((Word.assoc P nAB (Q₁.tensor (Q₂.tensor T))).comp
        ((Word.assocInv P nAB (Q₁.tensor (Q₂.tensor T))).comp ((Word.assocInv (P.tensor nAB) Q₁ (Q₂.tensor T)).comp
          ((Word.assocInv ((P.tensor nAB).tensor Q₁) Q₂ T).comp ((Word.whiskerR M₂ T).comp rest))))))).braids := by
  simp only [Word.braids, Word.braidsAux, List.nil_append]

end KillCtx

section KillShapeWords
variable {B : Type u} {m n : Obj B} (P Q₁ Q₂ T : Obj B) {a b : Obj B}
  (A : Word a ((((P.tensor m).tensor Q₁).tensor Q₂).tensor T)) (D' : Word (P.tensor (n.tensor (Q₁.tensor (Q₂.tensor T)))) b)

theorem xcLC_br_ks (w : Word m n) :
    (A.comp ((Word.whiskerR (Word.whiskerR (Word.whiskerR (Word.whiskerL P w) Q₁) Q₂) T).comp
      ((Word.assoc ((P.tensor n).tensor Q₁) Q₂ T).comp ((Word.assoc (P.tensor n) Q₁ (Q₂.tensor T)).comp
        ((Word.assoc P n (Q₁.tensor (Q₂.tensor T))).comp D'))))).braids =
    ((((A.comp (Word.assoc ((P.tensor m).tensor Q₁) Q₂ T)).comp (Word.assoc (P.tensor m) Q₁ (Q₂.tensor T))).comp
      (Word.assoc P m (Q₁.tensor (Q₂.tensor T)))).comp ((Word.whiskerL P (Word.whiskerR w (Q₁.tensor (Q₂.tensor T)))).comp D')).braids := by
  simp only [Word.braids, Word.braidsAux, List.nil_append, List.append_nil]

end KillShapeWords

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

section KillShape
variable {m n : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval) (P Q₁ Q₂ T : Obj B) {a b : Obj B}
  (A : Word a ((((P.tensor m).tensor Q₁).tensor Q₂).tensor T)) (D' : Word (P.tensor (n.tensor (Q₁.tensor (Q₂.tensor T)))) b)

/-- `xcLC_kill_shape` with its side conditions derived. -/
theorem xcLC_kill_shape' {x y : Word a b}
    (h₁ : x.braids = (A.comp ((Word.whiskerR (Word.whiskerR (Word.whiskerR (Word.whiskerL P ws) Q₁) Q₂) T).comp
      ((Word.assoc ((P.tensor n).tensor Q₁) Q₂ T).comp ((Word.assoc (P.tensor n) Q₁ (Q₂.tensor T)).comp
        ((Word.assoc P n (Q₁.tensor (Q₂.tensor T))).comp D'))))).braids)
    (h₂ : (A.comp ((Word.whiskerR (Word.whiskerR (Word.whiskerR (Word.whiskerL P wt) Q₁) Q₂) T).comp
      ((Word.assoc ((P.tensor n).tensor Q₁) Q₂ T).comp ((Word.assoc (P.tensor n) Q₁ (Q₂.tensor T)).comp
        ((Word.assoc P n (Q₁.tensor (Q₂.tensor T))).comp D'))))).braids = y.braids) :
    rebrConj x y (ctxIso A (trW (trW (trW (tlW P η) Q₁) Q₂) T)
        ((Word.assoc ((P.tensor n).tensor Q₁) Q₂ T).comp ((Word.assoc (P.tensor n) Q₁ (Q₂.tensor T)).comp
          ((Word.assoc P n (Q₁.tensor (Q₂.tensor T))).comp D')))) h₁ h₂ =
      rebrConj x y (ctxIso (((A.comp (Word.assoc ((P.tensor m).tensor Q₁) Q₂ T)).comp (Word.assoc (P.tensor m) Q₁ (Q₂.tensor T))).comp
          (Word.assoc P m (Q₁.tensor (Q₂.tensor T)))) (tlW P (trW η (Q₁.tensor (Q₂.tensor T)))) D')
        (h₁.trans (xcLC_br_ks P Q₁ Q₂ T A D' ws)) ((xcLC_br_ks P Q₁ Q₂ T A D' wt).symm.trans h₂) :=
  xcLC_kill_shape η P Q₁ Q₂ T A D' h₁ h₂ _ _

end KillShape

end TwoDualizableData
end Cattrace
