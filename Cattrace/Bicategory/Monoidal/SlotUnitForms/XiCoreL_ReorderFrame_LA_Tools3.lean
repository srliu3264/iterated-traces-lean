import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_ReorderFrame_LA_Tools2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiKillTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreK1bIC

/-! # `XiCoreL_ReorderFrame_LA_Tools3`: the bundle inside the right block of an interchange (layer A, `xL_rf_B1_4` factor 1)

G2 worker (layer A, successor of aed0), 2026-10-30. One refined atom is an interchange `icW' u v` whose right block carries the
bundle as a tensor factor, `v : Word (Zb ⊗ t) (Zb ⊗ t')` with `Zb = P₁ ⊗ (P₂ ⊗ P₃)`; its ten-strand twin has the right block on the
right-nested strands, `v' : Word (P₁ ⊗ (P₂ ⊗ (P₃ ⊗ t))) …`. In a `rebrConj` context the two agree up to the braids of the contexts,
for braid-free re-bracketings `ρ₁ ρ₂` of the two ends, when `v` and `v'` have the same braids (`xL_rfLA_icW'_right_rebr`): the
interchange at a composite right block is the two interchanges (`icW'_comp_right_rebrConj`), the one at the braid-free `ρ ▷ t` is
bookkeeping (`rebrConj_icW'_braidfree_right`), and the transported interchange depends on its right block only through its braids
(`rebrConj_icW'_congr_right`). No `sorry`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- **The right block of an interchange, re-bracketed**: `icW' u v` and `icW' u v'` agree in braids-equal contexts when the right
blocks have the same braids (`hv`) and their ends differ by braid-free words `ρ₁ ρ₂` (for the bundle: `v : Word (Zb ⊗ t) (Zb ⊗ t')`,
`v'` on the right-nested strands `P₁ ⊗ (P₂ ⊗ (P₃ ⊗ t))`, `ρᵢ` the two associators). -/
theorem xL_rfLA_icW'_right_rebr {a b s s' t₀ t₀' m' n' : Obj B} (u : Word s s') (v : Word t₀ t₀') (v' : Word m' n')
    (ρ₁ : Word t₀ m') (ρ₂ : Word t₀' n') (hρ₁ : ρ₁.braids = []) (hρ₂ : ρ₂.braids = []) (hv : v.braids = v'.braids)
    (pre : Word a (s.tensor t₀)) (post : Word (s'.tensor t₀') b) (pre' : Word a (s.tensor m')) (post' : Word (s'.tensor n') b)
    (hp : pre'.braids = pre.braids) (hq : post'.braids = post.braids) {x y : Word a b}
    (h₁ : x.braids = (pre.comp ((icSrc u v).comp post)).braids) (h₂ : (pre.comp ((icTgt u v).comp post)).braids = y.braids)
    (h₁' : x.braids = (pre'.comp ((icSrc u v').comp post')).braids) (h₂' : (pre'.comp ((icTgt u v').comp post')).braids = y.braids) :
    rebrConj x y (ctxIso pre (icW' u v) post) h₁ h₂ = rebrConj x y (ctxIso pre' (icW' u v') post') h₁' h₂' := by
  have hρ₁' : ∀ p : List B, ρ₁.braidsAux p = [] := xL_rfLA_braidsAux_nil hρ₁
  have hρ₂' : ∀ p : List B, ρ₂.braidsAux p = [] := xL_rfLA_braidsAux_nil hρ₂
  have hvv : ∀ p : List B, v.braidsAux p = v'.braidsAux p := fun p => by
    rw [Word.braidsAux_shift v, Word.braidsAux_shift v', show v.braidsAux [] = v'.braidsAux [] from hv]
  have hc : (icSrc u ρ₂).braids = (icTgt u ρ₂).braids := xcK1bIC_br_free_right u _ hρ₂'
  have hc' : (icSrc u ρ₁).braids = (icTgt u ρ₁).braids := xcK1bIC_br_free_right u _ hρ₁'
  simp only [Word.braids] at hp hq h₁ h₂
  have hv₂ : (v.comp ρ₂).braids = (ρ₁.comp v').braids := by
    simp only [Word.braids, Word.braidsAux, hρ₁', hρ₂', hvv, List.append_nil, List.nil_append]
  have k₁ : x.braids = (pre.comp ((icSrc u (v.comp ρ₂)).comp post')).braids := by
    simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil, hρ₂', hvv, hq, h₁]
  have k₂ : (pre.comp ((icTgt u (v.comp ρ₂)).comp post')).braids = y.braids := by
    simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil, hρ₂', hvv, hq, ← h₂]
  have k₃ : x.braids = (pre.comp ((icSrc u (ρ₁.comp v')).comp post')).braids := by
    simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, hρ₁', hvv, hq, h₁]
  have k₄ : (pre.comp ((icTgt u (ρ₁.comp v')).comp post')).braids = y.braids := by
    simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, hρ₁', hvv, hq, ← h₂]
  have HQ : post.braids = ((Word.whiskerL s' ρ₂).comp post').braids := by
    simp only [Word.braids, Word.braidsAux, List.nil_append, hρ₂', hq]
  have HP : pre'.braids = (pre.comp (Word.whiskerL s ρ₁)).braids := by
    simp only [Word.braids, Word.braidsAux, List.nil_append, List.append_nil, hρ₁', hp]
  have I := icW'_comp_right_rebrConj pre u v ρ₂ post' (A := x) (C := y) (M := icSrcR₂ pre u v ρ₂ post') k₁ k₂
    (braids_icTgtR₁ pre u v ρ₂ post') rfl
  rw [rebrConj_icW'_braidfree_right (pre.comp (Word.whiskerL s v)) u ρ₂ post' hρ₂ hc, rebr_trans_rebrConj] at I
  have II := icW'_comp_right_rebrConj pre u ρ₁ v' post' (A := x) (C := y) (M := icSrcR₂ pre u ρ₁ v' post') k₃ k₄
    (braids_icTgtR₁ pre u ρ₁ v' post') rfl
  rw [rebrConj_icW'_braidfree_right pre u ρ₁ ((Word.whiskerL s' v').comp post') hρ₁ hc', rebrConj_trans_rebr] at II
  have III := rebrConj_icW'_congr_right pre u hv₂ post' (A := x) (C := y) k₁ k₂ k₃ k₄
  rw [rebrConj_ctx' (icW' u v) pre ((Word.whiskerL s' ρ₂).comp post') rfl HQ h₁ h₂,
    rebrConj_ctx' (icW' u v') (pre.comp (Word.whiskerL s ρ₁)) post' HP rfl h₁' h₂']
  exact I.symm.trans (III.trans II)

end TwoDualizableData

end Cattrace
