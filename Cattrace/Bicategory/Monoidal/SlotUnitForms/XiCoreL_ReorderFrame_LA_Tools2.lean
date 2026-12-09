import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_ReorderFrame_LA_Tools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiIcLeftTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiIcCongrTools

/-! # `XiCoreL_ReorderFrame_LA_Tools2`: the right whisker by a re-bracketed object (layer A, `xL_rf_B2_1` factor 4)

G2 worker aed0 (layer A), 2026-10-27; side goals of `xL_rfLA_tr_rebr₂` fixed by the successor hand 2026-10-30. One refined atom whiskers on the right by the bundle as a tensor factor,
`trW η ((P₁ ⊗ (P₂ ⊗ P₃)) ⊗ R)`, its ten-strand twin by the right-nested strands `trW η (P₁ ⊗ (P₂ ⊗ (P₃ ⊗ R)))`. In a `rebrConj`
context the two agree up to the braids of the contexts (`xL_rfLA_tr_rebr`, for any braid-free re-bracketing `ρ : Word Q Q'`): the
interchange of the cell with the braid-free `ρ` is bookkeeping (`rebrConj_icW'_braidfree_right`, XiIcCongrTools) and natural in the cell
(`icW'_natural_left_rebrConj`, XiIcLeftTools); the contexts then differ by `ρ` only (`rebrConj_ctx'`). No `sorry`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

omit [Bicategory B] [SymmetricMonoidalBicategory B] in
/-- A braid-free word has no braids at any position (`Word.braidsAux_shift`): the form the braids side conditions of lifted
contexts need. -/
theorem xL_rfLA_braidsAux_nil {s t : Obj B} {w : Word s t} (h : w.braids = []) (pre : List B) : w.braidsAux pre = [] := by
  rw [Word.braidsAux_shift]; rw [show w.braidsAux [] = [] from h]; rfl

/-- **A right whisker by a re-bracketed object**: `trW η Q` and `trW η Q'` agree in braids-equal contexts, for any braid-free
`ρ : Word Q Q'` (the whiskers of `ρ` by the cell's endpoints are braid-free too, `hρm hρn`; `hcs hct`: the interchange braids of
the cell's words with `ρ`). -/
theorem xL_rfLA_tr_rebr {a b m n Q Q' : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval) (ρ : Word Q Q') (hρ : ρ.braids = [])
    (hcs : (icSrc ws ρ).braids = (icTgt ws ρ).braids) (hct : (icSrc wt ρ).braids = (icTgt wt ρ).braids)
    (hρm : (Word.whiskerL m ρ).braids = []) (hρn : (Word.whiskerL n ρ).braids = [])
    (pre₀ : Word a (m.tensor Q)) (post₀ : Word (n.tensor Q) b) (pre' : Word a (m.tensor Q')) (post' : Word (n.tensor Q') b)
    (hp : pre'.braids = pre₀.braids) (hq : post'.braids = post₀.braids) {x y : Word a b}
    (h₁ : x.braids = (pre₀.comp ((Word.whiskerR ws Q).comp post₀)).braids)
    (h₂ : (pre₀.comp ((Word.whiskerR wt Q).comp post₀)).braids = y.braids)
    (h₁' : x.braids = (pre'.comp ((Word.whiskerR ws Q').comp post')).braids)
    (h₂' : (pre'.comp ((Word.whiskerR wt Q').comp post')).braids = y.braids) :
    rebrConj x y (ctxIso pre₀ (trW η Q) post₀) h₁ h₂ = rebrConj x y (ctxIso pre' (trW η Q') post') h₁' h₂' := by
  have bc : ∀ {p q r : Obj B} (f : Word p q) (g : Word q r), (f.comp g).braids = f.braids ++ g.braids := fun _ _ => rfl
  have bR : ∀ (w : Word m n) (P : Obj B), (Word.whiskerR w P).braids = w.braids := fun _ _ => rfl
  have e₁ : x.braids = ((pre₀.comp (Word.whiskerL m ρ)).comp ((Word.whiskerR ws Q').comp post')).braids := by
    rw [h₁]; simp only [bc, bR, hρm, hq, List.append_nil]
  have e₂ : ((pre₀.comp (Word.whiskerL m ρ)).comp ((Word.whiskerR wt Q').comp post')).braids =
      (pre₀.comp ((icSrc wt ρ).comp post')).braids := by
    simp only [icSrc, bc, bR, List.append_assoc]
  have e₄ : (pre₀.comp ((icTgt wt ρ).comp post')).braids = y.braids := by
    rw [← h₂]; simp only [icTgt, bc, bR, hρn, hq, List.append_nil]
  have e₃ : (pre₀.comp ((icTgt ws ρ).comp post')).braids = (pre₀.comp ((Word.whiskerR ws Q).comp ((Word.whiskerL n ρ).comp post'))).braids := by
    simp only [icTgt, bc, bR, List.append_assoc]
  have N := icW'_natural_left_rebrConj pre₀ (w := ws) (w' := wt) η ρ post' (A := x) (M := pre₀.comp ((icSrc wt ρ).comp post'))
    (M' := pre₀.comp ((icTgt ws ρ).comp post')) (C := y) e₁ e₂ rfl e₄ rfl e₃
  rw [rebrConj_icW'_braidfree_right pre₀ wt ρ post' hρ hct, rebrConj_icW'_braidfree_right pre₀ ws ρ post' hρ hcs,
    rebrConj_trans_rebr, rebr_trans_rebrConj] at N
  have hq' : post₀.braids = ((Word.whiskerL n ρ).comp post').braids := by
    simp only [bc, hρn, hq, List.nil_append]
  have hp' : (pre₀.comp (Word.whiskerL m ρ)).braids = pre'.braids := by
    simp only [bc, hρm, hp, List.append_nil]
  rw [rebrConj_ctx' (trW η Q) pre₀ ((Word.whiskerL n ρ).comp post') rfl hq', ← N]
  exact rebrConj_ctx' _ _ _ hp' rfl _ _

set_option linter.unusedSimpArgs false in
/-- `xL_rfLA_tr_rebr` at depth 2 of a `tlW` chain (lifted twice by `rebrConj_tlW_under`). -/
theorem xL_rfLA_tr_rebr₂ (Q₁ Q₂ : Obj B) {a b m n Q Q' : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval) (ρ : Word Q Q')
    (hρ : ρ.braids = []) (hcs : (icSrc ws ρ).braids = (icTgt ws ρ).braids) (hct : (icSrc wt ρ).braids = (icTgt wt ρ).braids)
    (hρm : (Word.whiskerL m ρ).braids = []) (hρn : (Word.whiskerL n ρ).braids = [])
    (pre : Word a (Q₁.tensor (Q₂.tensor (m.tensor Q)))) (post : Word (Q₁.tensor (Q₂.tensor (n.tensor Q))) b)
    (pre' : Word a (Q₁.tensor (Q₂.tensor (m.tensor Q')))) (post' : Word (Q₁.tensor (Q₂.tensor (n.tensor Q'))) b)
    (hp : pre'.braids = pre.braids) (hq : post'.braids = post.braids) {x y : Word a b}
    (h₁ : x.braids = (pre.comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerR ws Q))).comp post)).braids)
    (h₂ : (pre.comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerR wt Q))).comp post)).braids = y.braids)
    (h₁' : x.braids = (pre'.comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerR ws Q'))).comp post')).braids)
    (h₂' : (pre'.comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerR wt Q'))).comp post')).braids = y.braids) :
    rebrConj x y (ctxIso pre (tlW Q₁ (tlW Q₂ (trW η Q))) post) h₁ h₂ =
      rebrConj x y (ctxIso pre' (tlW Q₁ (tlW Q₂ (trW η Q'))) post') h₁' h₂' := by
  have E₀ := xL_rfLA_tr_rebr η ρ hρ hcs hct hρm hρn (Word.id (m.tensor Q)) (Word.whiskerL n ρ) (Word.whiskerL m ρ)
    (Word.id (n.tensor Q')) (hρm.trans rfl) (Eq.trans rfl hρn.symm)
    (x := (Word.id (m.tensor Q)).comp ((Word.whiskerR ws Q).comp (Word.whiskerL n ρ)))
    (y := (Word.id (m.tensor Q)).comp ((Word.whiskerR wt Q).comp (Word.whiskerL n ρ)))
    rfl rfl (by simp only [Word.braids, Word.braidsAux, List.nil_append, List.append_nil] at hρm hρn ⊢; simp only [hρm, hρn, List.nil_append, List.append_nil])
    (by simp only [Word.braids, Word.braidsAux, List.nil_append, List.append_nil] at hρm hρn ⊢; simp only [hρm, hρn, List.nil_append, List.append_nil])
  have E₁ := rebrConj_tlW_under Q₂ E₀ (Word.id (Q₂.tensor (m.tensor Q))) (Word.id (Q₂.tensor (n.tensor Q')))
    (x := ((Word.id (Q₂.tensor (m.tensor Q))).comp (Word.whiskerL Q₂ (Word.id (m.tensor Q)))).comp
      ((Word.whiskerL Q₂ (Word.whiskerR ws Q)).comp
        ((Word.whiskerL Q₂ (Word.whiskerL n ρ)).comp (Word.id (Q₂.tensor (n.tensor Q'))))))
    (y := ((Word.id (Q₂.tensor (m.tensor Q))).comp (Word.whiskerL Q₂ (Word.id (m.tensor Q)))).comp
      ((Word.whiskerL Q₂ (Word.whiskerR wt Q)).comp
        ((Word.whiskerL Q₂ (Word.whiskerL n ρ)).comp (Word.id (Q₂.tensor (n.tensor Q'))))))
    rfl rfl (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.append_assoc, xL_rfLA_braidsAux_nil hρ])
    (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.append_assoc, xL_rfLA_braidsAux_nil hρ])
  have E₂ := rebrConj_tlW_under Q₁ E₁ pre post' (x := x) (y := y)
    (by rw [h₁]; simp only [Word.braids] at hq ⊢; simp only [Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.append_assoc, xL_rfLA_braidsAux_nil hρ] at hq ⊢; simp only [hq])
    (by rw [← h₂]; simp only [Word.braids] at hq ⊢; simp only [Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.append_assoc, xL_rfLA_braidsAux_nil hρ] at hq ⊢; simp only [hq])
    (by rw [h₁]; simp only [Word.braids] at hq ⊢; simp only [Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.append_assoc, xL_rfLA_braidsAux_nil hρ] at hq ⊢; simp only [hq])
    (by rw [← h₂]; simp only [Word.braids] at hq ⊢; simp only [Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.append_assoc, xL_rfLA_braidsAux_nil hρ] at hq ⊢; simp only [hq])
  rw [rebrConj_ctx' _ (pre.comp (Word.whiskerL Q₁ ((Word.id (Q₂.tensor (m.tensor Q))).comp (Word.whiskerL Q₂ (Word.id (m.tensor Q))))))
      ((Word.whiskerL Q₁ ((Word.whiskerL Q₂ (Word.whiskerL n ρ)).comp (Word.id (Q₂.tensor (n.tensor Q'))))).comp post')
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.append_assoc])
      (by simp only [Word.braids] at hq ⊢; simp only [Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.append_assoc, xL_rfLA_braidsAux_nil hρ] at hq ⊢; simp only [hq]), E₂]
  exact rebrConj_ctx' _ _ _
    (by simp only [Word.braids] at hp ⊢; simp only [Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.append_assoc, xL_rfLA_braidsAux_nil hρ] at hp ⊢; simp only [hp])
    (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.append_assoc]) _ _

end TwoDualizableData

end Cattrace
