import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiKillTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.IcBlockShift
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiExchangeTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRestationTools
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_AlignTools2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiIcLeftTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiLiftTools

/-! # `XiCoreL_ReorderParts_RD1ta.Tools`: generic helpers for the (R) bridges of F4

Module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_ReorderParts_RD1ta.Tools` (G1 worker D, 2026-10-27). Generic lemmas (no
reference to the bridges' words) used by the proofs of `xL_reorderParts_RD1ta` and `xL_reorderParts_RD1tb`:

* `xL_rpRD1ta_tl_merge`: a whiskered framed cell `tlW P (ctxIso bkL hx bkR)` in a context is the bare cell `tlW P hx` with the frame
  absorbed into the context (`tlW_ctx_eq`, `ctxIso_rebrConj`, `rebrConj_conj`, `rebrConj_ctx_nest`): the merge cells of the bridges
  (`hexSVar₁W … .symm` framed by bookkeeping) in the form the naturality laws take them.
* `xL_rpRD1ta_natR_symm`, `xL_rpRD1ta_compR_symm`: the inverse-interchange forms of `icW'_natural_right_rebrConj` and
  `icW'_comp_right_rebrConj` (both sides `.symm`, `Iso.trans_symm`, `rebrConj_symm`, `ctxIso_symm`, `tlW_symm`): the bridges' inverse
  interchanges `(icW' u v).symm` with a merged right block. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

section Merge

variable {a b m₀ n₀ m n : Obj B} {ws wt : Word m n}

/-- A whiskered framed cell in a context is the bare whiskered cell with the frame in the context. -/
theorem xL_rpRD1ta_tl_merge (P : Obj B) (pre : Word a (P.tensor m₀)) (post : Word (P.tensor n₀) b) (bkL : Word m₀ m)
    (hx : ws.eval ≅ wt.eval) (bkR : Word n n₀) {x y : Word a b}
    (h₁ : x.braids = (pre.comp ((Word.whiskerL P (bkL.comp (ws.comp bkR))).comp post)).braids)
    (h₂ : (pre.comp ((Word.whiskerL P (bkL.comp (wt.comp bkR))).comp post)).braids = y.braids)
    (k₁ : x.braids = ((pre.comp (Word.whiskerL P bkL)).comp ((Word.whiskerL P ws).comp ((Word.whiskerL P bkR).comp post))).braids)
    (k₂ : ((pre.comp (Word.whiskerL P bkL)).comp ((Word.whiskerL P wt).comp ((Word.whiskerL P bkR).comp post))).braids = y.braids) :
    rebrConj x y (ctxIso pre (tlW P (ctxIso bkL hx bkR)) post) h₁ h₂ =
      rebrConj x y (ctxIso (pre.comp (Word.whiskerL P bkL)) (tlW P hx) ((Word.whiskerL P bkR).comp post)) k₁ k₂ := by
  rw [tlW_ctx_eq, ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]

end Merge

section Right

variable {a b s s' t t' : Obj B} (pre : Word a (s.tensor t)) (u : Word s s') {v v' : Word t t'} (post : Word (s'.tensor t') b)

/-- `icW'_natural_right_rebrConj` for the inverse interchange: a cell `θ` on the right block before `(icW' u v).symm` (under `s'`,
after `u`) is the cell after it (under `s`, before `u`). -/
theorem xL_rpRD1ta_natR_symm {A M M' C : Word a b} (θ : v'.eval ≅ v.eval)
    (hC : C.braids = ((pre.comp (Word.whiskerR u t)).comp ((Word.whiskerL s' v').comp post)).braids)
    (hM : ((pre.comp (Word.whiskerR u t)).comp ((Word.whiskerL s' v).comp post)).braids = M.braids)
    (hM₂ : M.braids = (pre.comp ((icTgt u v).comp post)).braids) (hA : (pre.comp ((icSrc u v).comp post)).braids = A.braids)
    (kC : C.braids = (pre.comp ((icTgt u v').comp post)).braids) (kM' : (pre.comp ((icSrc u v').comp post)).braids = M'.braids)
    (kM'₂ : M'.braids = (pre.comp ((Word.whiskerL s v').comp ((Word.whiskerR u t').comp post))).braids)
    (kA : (pre.comp ((Word.whiskerL s v).comp ((Word.whiskerR u t').comp post))).braids = A.braids) :
    rebrConj C M (ctxIso (pre.comp (Word.whiskerR u t)) (tlW s' θ) post) hC hM ≪≫
        rebrConj M A (ctxIso pre (icW' u v).symm post) hM₂ hA =
      rebrConj C M' (ctxIso pre (icW' u v').symm post) kC kM' ≪≫
        rebrConj M' A (ctxIso pre (tlW s θ) ((Word.whiskerR u t').comp post)) kM'₂ kA := by
  have H := icW'_natural_right_rebrConj pre u θ.symm post hA.symm hM₂.symm hM.symm hC.symm kM'₂.symm kM'.symm
  have H' := congrArg Iso.symm H
  simp only [Iso.trans_symm, rebrConj_symm, ctxIso_symm, tlW_symm, Iso.symm_symm_eq] at H'
  exact H'

end Right

section RightComp

variable {a b s s' t t' t'' : Obj B} (pre : Word a (s.tensor t)) (u : Word s s') (v₁ : Word t t') (v₂ : Word t' t'')
  (post : Word (s'.tensor t'') b)

/-- `icW'_comp_right_rebrConj` for the inverse interchange: the inverse interchange at a composite right block is the two inverse
interchanges, the earlier letter first. -/
theorem xL_rpRD1ta_compR_symm {A M C : Word a b} (hC : C.braids = (pre.comp ((icTgt u (v₁.comp v₂)).comp post)).braids)
    (hA : (pre.comp ((icSrc u (v₁.comp v₂)).comp post)).braids = A.braids)
    (q₁ : C.braids = (pre.comp ((icTgt u v₁).comp ((Word.whiskerL s' v₂).comp post))).braids)
    (q₂ : (icSrcR₂ pre u v₁ v₂ post).braids = M.braids) (q₃ : M.braids = (icTgtR₁ pre u v₁ v₂ post).braids)
    (q₄ : ((pre.comp (Word.whiskerL s v₁)).comp ((icSrc u v₂).comp post)).braids = A.braids) :
    rebrConj C A (ctxIso pre (icW' u (v₁.comp v₂)).symm post) hC hA =
      rebrConj C M (ctxIso pre (icW' u v₁).symm ((Word.whiskerL s' v₂).comp post)) q₁ q₂ ≪≫
        rebrConj M A (ctxIso (pre.comp (Word.whiskerL s v₁)) (icW' u v₂).symm post) q₃ q₄ := by
  have H := icW'_comp_right_rebrConj pre u v₁ v₂ post hA.symm hC.symm q₃.symm q₂.symm
  have H' := congrArg Iso.symm H
  simp only [Iso.trans_symm, rebrConj_symm, ctxIso_symm] at H'
  exact H'

end RightComp

section BlocksSymm

variable {s s' t t' : Obj B} {u u' : Word s s'} {v v' : Word t t'}

/-- `xLal_ctx_icW'_rebr_blocks` for the inverse interchange: braids-equal blocks give the same factor. -/
theorem xL_rpRD1ta_rebr_blocks_symm (hu : u.braids = u'.braids) (hv : v.braids = v'.braids) {a b : Obj B} (pre : Word a (s.tensor t))
    (post : Word (s'.tensor t') b) {x y : Word a b} (h₁ : x.braids = (pre.comp ((icTgt u v).comp post)).braids)
    (h₂ : (pre.comp ((icSrc u v).comp post)).braids = y.braids) (k₁ : x.braids = (pre.comp ((icTgt u' v').comp post)).braids)
    (k₂ : (pre.comp ((icSrc u' v').comp post)).braids = y.braids) :
    rebrConj x y (ctxIso pre (icW' u v).symm post) h₁ h₂ = rebrConj x y (ctxIso pre (icW' u' v').symm post) k₁ k₂ := by
  have H := congrArg Iso.symm (xLal_ctx_icW'_rebr_blocks hu hv pre post (x := y) (y := x) h₂.symm h₁.symm)
  simp only [rebrConj_symm, ctxIso_symm] at H
  exact H

end BlocksSymm

section MergeBraids

variable {a b m₀ n₀ m n : Obj B}

/-- The braids of a whiskered framed word equal those with the frame moved to the context. -/
theorem xL_rpRD1ta_braids_tl_merge (P : Obj B) (pre : Word a (P.tensor m₀)) (post : Word (P.tensor n₀) b) (bkL : Word m₀ m) (w : Word m n)
    (bkR : Word n n₀) :
    (pre.comp ((Word.whiskerL P (bkL.comp (w.comp bkR))).comp post)).braids =
      ((pre.comp (Word.whiskerL P bkL)).comp ((Word.whiskerL P w).comp ((Word.whiskerL P bkR).comp post))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

end MergeBraids

section Nest4

variable (P1 P2 P3 P4 : Obj B) {a b m₀ n₀ m n : Obj B} (pre : Word a ((P1.tensor (P2.tensor (P3.tensor P4))).tensor m₀)) (post : Word ((P1.tensor (P2.tensor (P3.tensor P4))).tensor n₀) b)
  (bkL : Word m₀ m) {ws wt : Word m n} (bkR : Word n n₀) (pre' : Word a (P1.tensor (P2.tensor (P3.tensor (P4.tensor m))))) (post' : Word (P1.tensor (P2.tensor (P3.tensor (P4.tensor n)))) b)

/-- The braids of the merge cell's word in its context equal those of the nested word in the re-associated context. -/
theorem xL_rpRD1ta_braids_nest4 (w : Word m n) (hp : (((((pre.comp (Word.whiskerL (P1.tensor (P2.tensor (P3.tensor P4))) bkL)).comp (Word.assoc P1 (P2.tensor (P3.tensor P4)) m)).comp (Word.whiskerL P1 (Word.assoc P2 (P3.tensor P4) m))).comp (Word.whiskerL P1 (Word.whiskerL P2 (Word.assoc P3 P4 m))))).braids = pre'.braids) (hq : (((Word.whiskerL P1 (Word.whiskerL P2 (Word.assocInv P3 P4 n))).comp ((Word.whiskerL P1 (Word.assocInv P2 (P3.tensor P4) n)).comp ((Word.assocInv P1 (P2.tensor (P3.tensor P4)) n).comp ((Word.whiskerL (P1.tensor (P2.tensor (P3.tensor P4))) bkR).comp post))))).braids = post'.braids) :
    (pre.comp ((Word.whiskerL (P1.tensor (P2.tensor (P3.tensor P4))) (bkL.comp (w.comp bkR))).comp post)).braids =
      (pre'.comp (((Word.whiskerL P1 (Word.whiskerL P2 (Word.whiskerL P3 (Word.whiskerL P4 w))))).comp post')).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] at hp hq ⊢
  rw [← hp, ← hq]; simp only [List.append_assoc]

/-- A merge cell `tlW (P₁⊗…) (ctxIso bkL hx bkR)` in a context is the fully nested whiskered cell with the frame and the association
bookkeeping in the contexts (`xL_rpRD1ta_tl_merge`, `xLal_tl_split₀…`, `rebrConj_ctx'`). -/
theorem xL_rpRD1ta_nest4 (hx : ws.eval ≅ wt.eval) (hp : (((((pre.comp (Word.whiskerL (P1.tensor (P2.tensor (P3.tensor P4))) bkL)).comp (Word.assoc P1 (P2.tensor (P3.tensor P4)) m)).comp (Word.whiskerL P1 (Word.assoc P2 (P3.tensor P4) m))).comp (Word.whiskerL P1 (Word.whiskerL P2 (Word.assoc P3 P4 m))))).braids = pre'.braids) (hq : (((Word.whiskerL P1 (Word.whiskerL P2 (Word.assocInv P3 P4 n))).comp ((Word.whiskerL P1 (Word.assocInv P2 (P3.tensor P4) n)).comp ((Word.assocInv P1 (P2.tensor (P3.tensor P4)) n).comp ((Word.whiskerL (P1.tensor (P2.tensor (P3.tensor P4))) bkR).comp post))))).braids = post'.braids)
    {x y : Word a b} (k₁ : x.braids = (pre'.comp (((Word.whiskerL P1 (Word.whiskerL P2 (Word.whiskerL P3 (Word.whiskerL P4 ws))))).comp post')).braids)
    (k₂ : (pre'.comp (((Word.whiskerL P1 (Word.whiskerL P2 (Word.whiskerL P3 (Word.whiskerL P4 wt))))).comp post')).braids = y.braids) :
    rebrConj x y (ctxIso pre (tlW (P1.tensor (P2.tensor (P3.tensor P4))) (ctxIso bkL hx bkR)) post)
        (k₁.trans (xL_rpRD1ta_braids_nest4 P1 P2 P3 P4 pre post bkL bkR pre' post' ws hp hq).symm)
        ((xL_rpRD1ta_braids_nest4 P1 P2 P3 P4 pre post bkL bkR pre' post' wt hp hq).trans k₂) =
      rebrConj x y (ctxIso pre' ((tlW P1 (tlW P2 (tlW P3 (tlW P4 hx))))) post') k₁ k₂ := by
  rw [xL_rpRD1ta_tl_merge (k₁ := (k₁.trans (xL_rpRD1ta_braids_nest4 P1 P2 P3 P4 pre post bkL bkR pre' post' ws hp hq).symm).trans
        (xL_rpRD1ta_braids_tl_merge (P1.tensor (P2.tensor (P3.tensor P4))) pre post bkL ws bkR))
      (k₂ := (xL_rpRD1ta_braids_tl_merge (P1.tensor (P2.tensor (P3.tensor P4))) pre post bkL wt bkR).symm.trans
        ((xL_rpRD1ta_braids_nest4 P1 P2 P3 P4 pre post bkL bkR pre' post' wt hp hq).trans k₂))]
  rw [xLal_tl_split₀, xLal_tl_split₁, xLal_tl_split₂]
  rw [rebrConj_ctx' _ pre' post' hp hq]

end Nest4

section Nest6

variable (P1 P2 P3 P4 P5 P6 : Obj B) {a b m₀ n₀ m n : Obj B} (pre : Word a ((P1.tensor (P2.tensor (P3.tensor (P4.tensor (P5.tensor P6))))).tensor m₀)) (post : Word ((P1.tensor (P2.tensor (P3.tensor (P4.tensor (P5.tensor P6))))).tensor n₀) b)
  (bkL : Word m₀ m) {ws wt : Word m n} (bkR : Word n n₀) (pre' : Word a (P1.tensor (P2.tensor (P3.tensor (P4.tensor (P5.tensor (P6.tensor m))))))) (post' : Word (P1.tensor (P2.tensor (P3.tensor (P4.tensor (P5.tensor (P6.tensor n)))))) b)

/-- The braids of the merge cell's word in its context equal those of the nested word in the re-associated context. -/
theorem xL_rpRD1ta_braids_nest6 (w : Word m n) (hp : (((((((pre.comp (Word.whiskerL (P1.tensor (P2.tensor (P3.tensor (P4.tensor (P5.tensor P6))))) bkL)).comp (Word.assoc P1 (P2.tensor (P3.tensor (P4.tensor (P5.tensor P6)))) m)).comp (Word.whiskerL P1 (Word.assoc P2 (P3.tensor (P4.tensor (P5.tensor P6))) m))).comp (Word.whiskerL P1 (Word.whiskerL P2 (Word.assoc P3 (P4.tensor (P5.tensor P6)) m)))).comp (Word.whiskerL P1 (Word.whiskerL P2 (Word.whiskerL P3 (Word.assoc P4 (P5.tensor P6) m))))).comp (Word.whiskerL P1 (Word.whiskerL P2 (Word.whiskerL P3 (Word.whiskerL P4 (Word.assoc P5 P6 m))))))).braids = pre'.braids) (hq : (((Word.whiskerL P1 (Word.whiskerL P2 (Word.whiskerL P3 (Word.whiskerL P4 (Word.assocInv P5 P6 n))))).comp ((Word.whiskerL P1 (Word.whiskerL P2 (Word.whiskerL P3 (Word.assocInv P4 (P5.tensor P6) n)))).comp ((Word.whiskerL P1 (Word.whiskerL P2 (Word.assocInv P3 (P4.tensor (P5.tensor P6)) n))).comp ((Word.whiskerL P1 (Word.assocInv P2 (P3.tensor (P4.tensor (P5.tensor P6))) n)).comp ((Word.assocInv P1 (P2.tensor (P3.tensor (P4.tensor (P5.tensor P6)))) n).comp ((Word.whiskerL (P1.tensor (P2.tensor (P3.tensor (P4.tensor (P5.tensor P6))))) bkR).comp post))))))).braids = post'.braids) :
    (pre.comp ((Word.whiskerL (P1.tensor (P2.tensor (P3.tensor (P4.tensor (P5.tensor P6))))) (bkL.comp (w.comp bkR))).comp post)).braids =
      (pre'.comp (((Word.whiskerL P1 (Word.whiskerL P2 (Word.whiskerL P3 (Word.whiskerL P4 (Word.whiskerL P5 (Word.whiskerL P6 w))))))).comp post')).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] at hp hq ⊢
  rw [← hp, ← hq]; simp only [List.append_assoc]

/-- A merge cell `tlW (P₁⊗…) (ctxIso bkL hx bkR)` in a context is the fully nested whiskered cell with the frame and the association
bookkeeping in the contexts (`xL_rpRD1ta_tl_merge`, `xLal_tl_split₀…`, `rebrConj_ctx'`). -/
theorem xL_rpRD1ta_nest6 (hx : ws.eval ≅ wt.eval) (hp : (((((((pre.comp (Word.whiskerL (P1.tensor (P2.tensor (P3.tensor (P4.tensor (P5.tensor P6))))) bkL)).comp (Word.assoc P1 (P2.tensor (P3.tensor (P4.tensor (P5.tensor P6)))) m)).comp (Word.whiskerL P1 (Word.assoc P2 (P3.tensor (P4.tensor (P5.tensor P6))) m))).comp (Word.whiskerL P1 (Word.whiskerL P2 (Word.assoc P3 (P4.tensor (P5.tensor P6)) m)))).comp (Word.whiskerL P1 (Word.whiskerL P2 (Word.whiskerL P3 (Word.assoc P4 (P5.tensor P6) m))))).comp (Word.whiskerL P1 (Word.whiskerL P2 (Word.whiskerL P3 (Word.whiskerL P4 (Word.assoc P5 P6 m))))))).braids = pre'.braids) (hq : (((Word.whiskerL P1 (Word.whiskerL P2 (Word.whiskerL P3 (Word.whiskerL P4 (Word.assocInv P5 P6 n))))).comp ((Word.whiskerL P1 (Word.whiskerL P2 (Word.whiskerL P3 (Word.assocInv P4 (P5.tensor P6) n)))).comp ((Word.whiskerL P1 (Word.whiskerL P2 (Word.assocInv P3 (P4.tensor (P5.tensor P6)) n))).comp ((Word.whiskerL P1 (Word.assocInv P2 (P3.tensor (P4.tensor (P5.tensor P6))) n)).comp ((Word.assocInv P1 (P2.tensor (P3.tensor (P4.tensor (P5.tensor P6)))) n).comp ((Word.whiskerL (P1.tensor (P2.tensor (P3.tensor (P4.tensor (P5.tensor P6))))) bkR).comp post))))))).braids = post'.braids)
    {x y : Word a b} (k₁ : x.braids = (pre'.comp (((Word.whiskerL P1 (Word.whiskerL P2 (Word.whiskerL P3 (Word.whiskerL P4 (Word.whiskerL P5 (Word.whiskerL P6 ws))))))).comp post')).braids)
    (k₂ : (pre'.comp (((Word.whiskerL P1 (Word.whiskerL P2 (Word.whiskerL P3 (Word.whiskerL P4 (Word.whiskerL P5 (Word.whiskerL P6 wt))))))).comp post')).braids = y.braids) :
    rebrConj x y (ctxIso pre (tlW (P1.tensor (P2.tensor (P3.tensor (P4.tensor (P5.tensor P6))))) (ctxIso bkL hx bkR)) post)
        (k₁.trans (xL_rpRD1ta_braids_nest6 P1 P2 P3 P4 P5 P6 pre post bkL bkR pre' post' ws hp hq).symm)
        ((xL_rpRD1ta_braids_nest6 P1 P2 P3 P4 P5 P6 pre post bkL bkR pre' post' wt hp hq).trans k₂) =
      rebrConj x y (ctxIso pre' ((tlW P1 (tlW P2 (tlW P3 (tlW P4 (tlW P5 (tlW P6 hx))))))) post') k₁ k₂ := by
  rw [xL_rpRD1ta_tl_merge (k₁ := (k₁.trans (xL_rpRD1ta_braids_nest6 P1 P2 P3 P4 P5 P6 pre post bkL bkR pre' post' ws hp hq).symm).trans
        (xL_rpRD1ta_braids_tl_merge (P1.tensor (P2.tensor (P3.tensor (P4.tensor (P5.tensor P6))))) pre post bkL ws bkR))
      (k₂ := (xL_rpRD1ta_braids_tl_merge (P1.tensor (P2.tensor (P3.tensor (P4.tensor (P5.tensor P6))))) pre post bkL wt bkR).symm.trans
        ((xL_rpRD1ta_braids_nest6 P1 P2 P3 P4 P5 P6 pre post bkL bkR pre' post' wt hp hq).trans k₂))]
  rw [xLal_tl_split₀, xLal_tl_split₁, xLal_tl_split₂, xLal_tl_split₃, xLal_tl_split₄]
  rw [rebrConj_ctx' _ pre' post' hp hq]

end Nest6

section TrMerge

variable {a b m₀ n₀ m n : Obj B} {ws wt : Word m n}

/-- A right-whiskered framed cell in a context is the bare whiskered cell with the frame in the context. -/
theorem xL_rpRD1ta_tr_merge (Q : Obj B) (pre : Word a (m₀.tensor Q)) (post : Word (n₀.tensor Q) b) (bkL : Word m₀ m)
    (hx : ws.eval ≅ wt.eval) (bkR : Word n n₀) {x y : Word a b}
    (h₁ : x.braids = (pre.comp ((Word.whiskerR (bkL.comp (ws.comp bkR)) Q).comp post)).braids)
    (h₂ : (pre.comp ((Word.whiskerR (bkL.comp (wt.comp bkR)) Q).comp post)).braids = y.braids)
    (k₁ : x.braids = ((pre.comp (Word.whiskerR bkL Q)).comp ((Word.whiskerR ws Q).comp ((Word.whiskerR bkR Q).comp post))).braids)
    (k₂ : ((pre.comp (Word.whiskerR bkL Q)).comp ((Word.whiskerR wt Q).comp ((Word.whiskerR bkR Q).comp post))).braids = y.braids) :
    rebrConj x y (ctxIso pre (trW (ctxIso bkL hx bkR) Q) post) h₁ h₂ =
      rebrConj x y (ctxIso (pre.comp (Word.whiskerR bkL Q)) (trW hx Q) ((Word.whiskerR bkR Q).comp post)) k₁ k₂ := by
  rw [trW_ctx_eq, ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]

/-- A right-whiskered `rebrConj`-valued cell in a context is its cell (the stations are bookkeeping). -/
theorem xL_rpRD1ta_trW_rebrConj (Q : Obj B) (w w' : Word m n) (θ : ws.eval ≅ wt.eval) (p : w.braids = ws.braids)
    (q : wt.braids = w'.braids) (pre : Word a (m.tensor Q)) (post : Word (n.tensor Q) b) {x y : Word a b}
    (h₁ : x.braids = (pre.comp ((Word.whiskerR w Q).comp post)).braids) (h₂ : (pre.comp ((Word.whiskerR w' Q).comp post)).braids = y.braids)
    (k₁ : x.braids = (pre.comp ((Word.whiskerR ws Q).comp post)).braids) (k₂ : (pre.comp ((Word.whiskerR wt Q).comp post)).braids = y.braids) :
    rebrConj x y (ctxIso pre (trW (rebrConj w w' θ p q) Q) post) h₁ h₂ = rebrConj x y (ctxIso pre (trW θ Q) post) k₁ k₂ := by
  rw [rebrConj_trW, ctxIso_rebrConj, rebrConj_conj]

end TrMerge

section Swaps

variable {m n : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval)

/-- `rebrConj_tl_tr_swap` with free (braids-equal) contexts. -/
theorem xL_rpRD1ta_swap₀ (P Q : Obj B) {a b : Obj B} (pre : Word a ((P.tensor m).tensor Q)) (post : Word ((P.tensor n).tensor Q) b)
    (pre' : Word a (P.tensor (m.tensor Q))) (post' : Word (P.tensor (n.tensor Q)) b) (hp : pre.braids = pre'.braids)
    (hq : post.braids = post'.braids) {x y : Word a b} (h₁ : x.braids = (pre.comp ((Word.whiskerR (Word.whiskerL P ws) Q).comp post)).braids)
    (h₂ : (pre.comp ((Word.whiskerR (Word.whiskerL P wt) Q).comp post)).braids = y.braids)
    (k₁ : x.braids = (pre'.comp ((Word.whiskerL P (Word.whiskerR ws Q)).comp post')).braids)
    (k₂ : (pre'.comp ((Word.whiskerL P (Word.whiskerR wt Q)).comp post')).braids = y.braids) :
    rebrConj x y (ctxIso pre (trW (tlW P η) Q) post) h₁ h₂ = rebrConj x y (ctxIso pre' (tlW P (trW η Q)) post') k₁ k₂ := by
  rw [rebrConj_ctx' _ pre ((Word.assoc P n Q).comp ((Word.assocInv P n Q).comp post)) rfl (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]), rebrConj_tl_tr_swap,
    rebrConj_ctx' _ pre' post' (by simpa only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] using hp) (by simpa only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] using hq)]

/-- `rebrConj_tl_tr_swap_under` with free (braids-equal) contexts: the swap under one whisker `P₀`. -/
theorem xL_rpRD1ta_swap₁ (P₀ P Q : Obj B) {a b : Obj B} (pre : Word a (P₀.tensor ((P.tensor m).tensor Q)))
    (post : Word (P₀.tensor ((P.tensor n).tensor Q)) b) (pre' : Word a (P₀.tensor (P.tensor (m.tensor Q))))
    (post' : Word (P₀.tensor (P.tensor (n.tensor Q))) b) (hp : pre.braids = pre'.braids) (hq : post.braids = post'.braids) {x y : Word a b}
    (h₁ : x.braids = (pre.comp ((Word.whiskerL P₀ (Word.whiskerR (Word.whiskerL P ws) Q)).comp post)).braids)
    (h₂ : (pre.comp ((Word.whiskerL P₀ (Word.whiskerR (Word.whiskerL P wt) Q)).comp post)).braids = y.braids)
    (k₁ : x.braids = (pre'.comp ((Word.whiskerL P₀ (Word.whiskerL P (Word.whiskerR ws Q))).comp post')).braids)
    (k₂ : (pre'.comp ((Word.whiskerL P₀ (Word.whiskerL P (Word.whiskerR wt Q))).comp post')).braids = y.braids) :
    rebrConj x y (ctxIso pre (tlW P₀ (trW (tlW P η) Q)) post) h₁ h₂ = rebrConj x y (ctxIso pre' (tlW P₀ (tlW P (trW η Q))) post') k₁ k₂ := by
  rw [rebrConj_ctx' _ (pre.comp (Word.whiskerL P₀ (Word.id ((P.tensor m).tensor Q))))
      ((Word.whiskerL P₀ ((Word.assoc P n Q).comp (Word.assocInv P n Q))).comp post) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]),
    rebrConj_tl_tr_swap_under, rebrConj_ctx' _ pre' post' (by simpa only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] using hp) (by simpa only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] using hq)]

/-- The swap under 2 whiskers (lifted from the swap under 1). -/
theorem xL_rpRD1ta_swap₂ (P2 P1 P Q : Obj B) {a b : Obj B} (pre : Word a (P2.tensor (P1.tensor ((P.tensor m).tensor Q))))
    (post : Word (P2.tensor (P1.tensor ((P.tensor n).tensor Q))) b) (pre' : Word a (P2.tensor (P1.tensor (P.tensor (m.tensor Q))))) (post' : Word (P2.tensor (P1.tensor (P.tensor (n.tensor Q)))) b)
    (hp : pre.braids = pre'.braids) (hq : post.braids = post'.braids) {x y : Word a b}
    (h₁ : x.braids = (pre.comp (((Word.whiskerL P2 (Word.whiskerL P1 (Word.whiskerR (Word.whiskerL P ws) Q)))).comp post)).braids) (h₂ : (pre.comp (((Word.whiskerL P2 (Word.whiskerL P1 (Word.whiskerR (Word.whiskerL P wt) Q)))).comp post)).braids = y.braids)
    (k₁ : x.braids = (pre'.comp (((Word.whiskerL P2 (Word.whiskerL P1 (Word.whiskerL P (Word.whiskerR ws Q))))).comp post')).braids) (k₂ : (pre'.comp (((Word.whiskerL P2 (Word.whiskerL P1 (Word.whiskerL P (Word.whiskerR wt Q))))).comp post')).braids = y.braids) :
    rebrConj x y (ctxIso pre ((tlW P2 (tlW P1 (trW (tlW P η) Q)))) post) h₁ h₂ =
      rebrConj x y (ctxIso pre' ((tlW P2 (tlW P1 (tlW P (trW η Q))))) post') k₁ k₂ := by
  rw [rebrConj_ctx' _ (pre.comp (Word.whiskerL P2 (Word.id (P1.tensor ((P.tensor m).tensor Q))))) ((Word.whiskerL P2 (Word.id (P1.tensor ((P.tensor n).tensor Q)))).comp post) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])]
  rw [rebrConj_lift_tlW P2 ((tlW P1 (trW (tlW P η) Q))) (Word.id (P1.tensor ((P.tensor m).tensor Q))) (Word.id (P1.tensor ((P.tensor n).tensor Q))) pre post ((tlW P1 (tlW P (trW η Q)))) (Word.whiskerL P1 (Word.assoc P m Q)) (Word.whiskerL P1 (Word.assocInv P n Q))
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])
      (xL_rpRD1ta_swap₁ η P1 P Q (Word.id (P1.tensor ((P.tensor m).tensor Q))) (Word.id (P1.tensor ((P.tensor n).tensor Q))) (Word.whiskerL P1 (Word.assoc P m Q)) (Word.whiskerL P1 (Word.assocInv P n Q)) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])
        (x := (Word.id (P1.tensor ((P.tensor m).tensor Q))).comp (((Word.whiskerL P1 (Word.whiskerR (Word.whiskerL P ws) Q))).comp (Word.id (P1.tensor ((P.tensor n).tensor Q)))))
        (y := (Word.id (P1.tensor ((P.tensor m).tensor Q))).comp (((Word.whiskerL P1 (Word.whiskerR (Word.whiskerL P wt) Q))).comp (Word.id (P1.tensor ((P.tensor n).tensor Q))))) (id rfl) (id rfl) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]))
      _ _ (by simpa only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] using h₁) (by simpa only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] using h₂)]
  rw [rebrConj_ctx' _ pre' post' (by simpa only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] using hp) (by simpa only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] using hq)]

/-- The swap under 3 whiskers (lifted from the swap under 2). -/
theorem xL_rpRD1ta_swap₃ (P3 P2 P1 P Q : Obj B) {a b : Obj B} (pre : Word a (P3.tensor (P2.tensor (P1.tensor ((P.tensor m).tensor Q)))))
    (post : Word (P3.tensor (P2.tensor (P1.tensor ((P.tensor n).tensor Q)))) b) (pre' : Word a (P3.tensor (P2.tensor (P1.tensor (P.tensor (m.tensor Q)))))) (post' : Word (P3.tensor (P2.tensor (P1.tensor (P.tensor (n.tensor Q))))) b)
    (hp : pre.braids = pre'.braids) (hq : post.braids = post'.braids) {x y : Word a b}
    (h₁ : x.braids = (pre.comp (((Word.whiskerL P3 (Word.whiskerL P2 (Word.whiskerL P1 (Word.whiskerR (Word.whiskerL P ws) Q))))).comp post)).braids) (h₂ : (pre.comp (((Word.whiskerL P3 (Word.whiskerL P2 (Word.whiskerL P1 (Word.whiskerR (Word.whiskerL P wt) Q))))).comp post)).braids = y.braids)
    (k₁ : x.braids = (pre'.comp (((Word.whiskerL P3 (Word.whiskerL P2 (Word.whiskerL P1 (Word.whiskerL P (Word.whiskerR ws Q)))))).comp post')).braids) (k₂ : (pre'.comp (((Word.whiskerL P3 (Word.whiskerL P2 (Word.whiskerL P1 (Word.whiskerL P (Word.whiskerR wt Q)))))).comp post')).braids = y.braids) :
    rebrConj x y (ctxIso pre ((tlW P3 (tlW P2 (tlW P1 (trW (tlW P η) Q))))) post) h₁ h₂ =
      rebrConj x y (ctxIso pre' ((tlW P3 (tlW P2 (tlW P1 (tlW P (trW η Q)))))) post') k₁ k₂ := by
  rw [rebrConj_ctx' _ (pre.comp (Word.whiskerL P3 (Word.id (P2.tensor (P1.tensor ((P.tensor m).tensor Q)))))) ((Word.whiskerL P3 (Word.id (P2.tensor (P1.tensor ((P.tensor n).tensor Q))))).comp post) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])]
  rw [rebrConj_lift_tlW P3 ((tlW P2 (tlW P1 (trW (tlW P η) Q)))) (Word.id (P2.tensor (P1.tensor ((P.tensor m).tensor Q)))) (Word.id (P2.tensor (P1.tensor ((P.tensor n).tensor Q)))) pre post ((tlW P2 (tlW P1 (tlW P (trW η Q))))) (Word.whiskerL P2 (Word.whiskerL P1 (Word.assoc P m Q))) (Word.whiskerL P2 (Word.whiskerL P1 (Word.assocInv P n Q)))
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])
      (xL_rpRD1ta_swap₂ η P2 P1 P Q (Word.id (P2.tensor (P1.tensor ((P.tensor m).tensor Q)))) (Word.id (P2.tensor (P1.tensor ((P.tensor n).tensor Q)))) (Word.whiskerL P2 (Word.whiskerL P1 (Word.assoc P m Q))) (Word.whiskerL P2 (Word.whiskerL P1 (Word.assocInv P n Q))) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])
        (x := (Word.id (P2.tensor (P1.tensor ((P.tensor m).tensor Q)))).comp (((Word.whiskerL P2 (Word.whiskerL P1 (Word.whiskerR (Word.whiskerL P ws) Q)))).comp (Word.id (P2.tensor (P1.tensor ((P.tensor n).tensor Q))))))
        (y := (Word.id (P2.tensor (P1.tensor ((P.tensor m).tensor Q)))).comp (((Word.whiskerL P2 (Word.whiskerL P1 (Word.whiskerR (Word.whiskerL P wt) Q)))).comp (Word.id (P2.tensor (P1.tensor ((P.tensor n).tensor Q)))))) (id rfl) (id rfl) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]))
      _ _ (by simpa only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] using h₁) (by simpa only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] using h₂)]
  rw [rebrConj_ctx' _ pre' post' (by simpa only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] using hp) (by simpa only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] using hq)]

/-- The swap under 4 whiskers (lifted from the swap under 3). -/
theorem xL_rpRD1ta_swap₄ (P4 P3 P2 P1 P Q : Obj B) {a b : Obj B} (pre : Word a (P4.tensor (P3.tensor (P2.tensor (P1.tensor ((P.tensor m).tensor Q))))))
    (post : Word (P4.tensor (P3.tensor (P2.tensor (P1.tensor ((P.tensor n).tensor Q))))) b) (pre' : Word a (P4.tensor (P3.tensor (P2.tensor (P1.tensor (P.tensor (m.tensor Q))))))) (post' : Word (P4.tensor (P3.tensor (P2.tensor (P1.tensor (P.tensor (n.tensor Q)))))) b)
    (hp : pre.braids = pre'.braids) (hq : post.braids = post'.braids) {x y : Word a b}
    (h₁ : x.braids = (pre.comp (((Word.whiskerL P4 (Word.whiskerL P3 (Word.whiskerL P2 (Word.whiskerL P1 (Word.whiskerR (Word.whiskerL P ws) Q)))))).comp post)).braids) (h₂ : (pre.comp (((Word.whiskerL P4 (Word.whiskerL P3 (Word.whiskerL P2 (Word.whiskerL P1 (Word.whiskerR (Word.whiskerL P wt) Q)))))).comp post)).braids = y.braids)
    (k₁ : x.braids = (pre'.comp (((Word.whiskerL P4 (Word.whiskerL P3 (Word.whiskerL P2 (Word.whiskerL P1 (Word.whiskerL P (Word.whiskerR ws Q))))))).comp post')).braids) (k₂ : (pre'.comp (((Word.whiskerL P4 (Word.whiskerL P3 (Word.whiskerL P2 (Word.whiskerL P1 (Word.whiskerL P (Word.whiskerR wt Q))))))).comp post')).braids = y.braids) :
    rebrConj x y (ctxIso pre ((tlW P4 (tlW P3 (tlW P2 (tlW P1 (trW (tlW P η) Q)))))) post) h₁ h₂ =
      rebrConj x y (ctxIso pre' ((tlW P4 (tlW P3 (tlW P2 (tlW P1 (tlW P (trW η Q))))))) post') k₁ k₂ := by
  rw [rebrConj_ctx' _ (pre.comp (Word.whiskerL P4 (Word.id (P3.tensor (P2.tensor (P1.tensor ((P.tensor m).tensor Q))))))) ((Word.whiskerL P4 (Word.id (P3.tensor (P2.tensor (P1.tensor ((P.tensor n).tensor Q)))))).comp post) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])]
  rw [rebrConj_lift_tlW P4 ((tlW P3 (tlW P2 (tlW P1 (trW (tlW P η) Q))))) (Word.id (P3.tensor (P2.tensor (P1.tensor ((P.tensor m).tensor Q))))) (Word.id (P3.tensor (P2.tensor (P1.tensor ((P.tensor n).tensor Q))))) pre post ((tlW P3 (tlW P2 (tlW P1 (tlW P (trW η Q)))))) (Word.whiskerL P3 (Word.whiskerL P2 (Word.whiskerL P1 (Word.assoc P m Q)))) (Word.whiskerL P3 (Word.whiskerL P2 (Word.whiskerL P1 (Word.assocInv P n Q))))
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])
      (xL_rpRD1ta_swap₃ η P3 P2 P1 P Q (Word.id (P3.tensor (P2.tensor (P1.tensor ((P.tensor m).tensor Q))))) (Word.id (P3.tensor (P2.tensor (P1.tensor ((P.tensor n).tensor Q))))) (Word.whiskerL P3 (Word.whiskerL P2 (Word.whiskerL P1 (Word.assoc P m Q)))) (Word.whiskerL P3 (Word.whiskerL P2 (Word.whiskerL P1 (Word.assocInv P n Q)))) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])
        (x := (Word.id (P3.tensor (P2.tensor (P1.tensor ((P.tensor m).tensor Q))))).comp (((Word.whiskerL P3 (Word.whiskerL P2 (Word.whiskerL P1 (Word.whiskerR (Word.whiskerL P ws) Q))))).comp (Word.id (P3.tensor (P2.tensor (P1.tensor ((P.tensor n).tensor Q)))))))
        (y := (Word.id (P3.tensor (P2.tensor (P1.tensor ((P.tensor m).tensor Q))))).comp (((Word.whiskerL P3 (Word.whiskerL P2 (Word.whiskerL P1 (Word.whiskerR (Word.whiskerL P wt) Q))))).comp (Word.id (P3.tensor (P2.tensor (P1.tensor ((P.tensor n).tensor Q))))))) (id rfl) (id rfl) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]))
      _ _ (by simpa only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] using h₁) (by simpa only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] using h₂)]
  rw [rebrConj_ctx' _ pre' post' (by simpa only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] using hp) (by simpa only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] using hq)]

end Swaps

section TrNest5

variable (P1 P2 P3 P4 P5 Q : Obj B) {a b m₀ n₀ m n : Obj B} {ws wt : Word m n} (pre : Word a (m₀.tensor Q)) (post : Word (n₀.tensor Q) b)
  (bkL : Word m₀ (P1.tensor (P2.tensor (P3.tensor (P4.tensor (P5.tensor m)))))) (bkR : Word (P1.tensor (P2.tensor (P3.tensor (P4.tensor (P5.tensor n))))) n₀) (pre' : Word a (P1.tensor (P2.tensor (P3.tensor (P4.tensor (P5.tensor (m.tensor Q))))))) (post' : Word (P1.tensor (P2.tensor (P3.tensor (P4.tensor (P5.tensor (n.tensor Q)))))) b)

/-- A right-whiskered framed nested-`tlW` cell in a context is the fully nested cell (the frame and the association bookkeeping in
braids-equal contexts): `xL_rpRD1ta_tr_merge`, then the swaps `xL_rpRD1ta_swap₀ … swap₄`, then `rebrConj_ctx'`. -/
theorem xL_rpRD1ta_trnest5 (hx : ws.eval ≅ wt.eval) (hp : (pre.comp (Word.whiskerR bkL Q)).braids = pre'.braids)
    (hq : ((Word.whiskerR bkR Q).comp post).braids = post'.braids) {x y : Word a b}
    (h₁ : x.braids = (pre.comp ((Word.whiskerR (bkL.comp (((Word.whiskerL P1 (Word.whiskerL P2 (Word.whiskerL P3 (Word.whiskerL P4 (Word.whiskerL P5 ws)))))).comp bkR)) Q).comp post)).braids)
    (h₂ : (pre.comp ((Word.whiskerR (bkL.comp (((Word.whiskerL P1 (Word.whiskerL P2 (Word.whiskerL P3 (Word.whiskerL P4 (Word.whiskerL P5 wt)))))).comp bkR)) Q).comp post)).braids = y.braids)
    (k₁ : x.braids = (pre'.comp (((Word.whiskerL P1 (Word.whiskerL P2 (Word.whiskerL P3 (Word.whiskerL P4 (Word.whiskerL P5 (Word.whiskerR ws Q))))))).comp post')).braids)
    (k₂ : (pre'.comp (((Word.whiskerL P1 (Word.whiskerL P2 (Word.whiskerL P3 (Word.whiskerL P4 (Word.whiskerL P5 (Word.whiskerR wt Q))))))).comp post')).braids = y.braids) :
    rebrConj x y (ctxIso pre (trW (ctxIso bkL ((tlW P1 (tlW P2 (tlW P3 (tlW P4 (tlW P5 hx)))))) bkR) Q) post) h₁ h₂ =
      rebrConj x y (ctxIso pre' ((tlW P1 (tlW P2 (tlW P3 (tlW P4 (tlW P5 (trW hx Q))))))) post') k₁ k₂ := by
  rw [xL_rpRD1ta_tr_merge Q pre post bkL ((tlW P1 (tlW P2 (tlW P3 (tlW P4 (tlW P5 hx)))))) bkR h₁ h₂ (by simpa only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] using h₁) (by simpa only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] using h₂)]
  rw [xL_rpRD1ta_swap₀ ((tlW P2 (tlW P3 (tlW P4 (tlW P5 hx))))) P1 Q (pre.comp (Word.whiskerR bkL Q)) ((Word.whiskerR bkR Q).comp post) ((pre.comp (Word.whiskerR bkL Q)).comp (Word.assoc P1 (P2.tensor (P3.tensor (P4.tensor (P5.tensor m)))) Q)) ((Word.assocInv P1 (P2.tensor (P3.tensor (P4.tensor (P5.tensor n)))) Q).comp ((Word.whiskerR bkR Q).comp post)) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) _ _ (by simpa only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] using h₁) (by simpa only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] using h₂)]
  rw [xL_rpRD1ta_swap₁ ((tlW P3 (tlW P4 (tlW P5 hx)))) P1 P2 Q ((pre.comp (Word.whiskerR bkL Q)).comp (Word.assoc P1 (P2.tensor (P3.tensor (P4.tensor (P5.tensor m)))) Q)) ((Word.assocInv P1 (P2.tensor (P3.tensor (P4.tensor (P5.tensor n)))) Q).comp ((Word.whiskerR bkR Q).comp post)) (((pre.comp (Word.whiskerR bkL Q)).comp (Word.assoc P1 (P2.tensor (P3.tensor (P4.tensor (P5.tensor m)))) Q)).comp (Word.whiskerL P1 (Word.assoc P2 (P3.tensor (P4.tensor (P5.tensor m))) Q))) ((Word.whiskerL P1 (Word.assocInv P2 (P3.tensor (P4.tensor (P5.tensor n))) Q)).comp ((Word.assocInv P1 (P2.tensor (P3.tensor (P4.tensor (P5.tensor n)))) Q).comp ((Word.whiskerR bkR Q).comp post))) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) _ _ (by simpa only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] using h₁) (by simpa only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] using h₂)]
  rw [xL_rpRD1ta_swap₂ ((tlW P4 (tlW P5 hx))) P1 P2 P3 Q (((pre.comp (Word.whiskerR bkL Q)).comp (Word.assoc P1 (P2.tensor (P3.tensor (P4.tensor (P5.tensor m)))) Q)).comp (Word.whiskerL P1 (Word.assoc P2 (P3.tensor (P4.tensor (P5.tensor m))) Q))) ((Word.whiskerL P1 (Word.assocInv P2 (P3.tensor (P4.tensor (P5.tensor n))) Q)).comp ((Word.assocInv P1 (P2.tensor (P3.tensor (P4.tensor (P5.tensor n)))) Q).comp ((Word.whiskerR bkR Q).comp post))) ((((pre.comp (Word.whiskerR bkL Q)).comp (Word.assoc P1 (P2.tensor (P3.tensor (P4.tensor (P5.tensor m)))) Q)).comp (Word.whiskerL P1 (Word.assoc P2 (P3.tensor (P4.tensor (P5.tensor m))) Q))).comp (Word.whiskerL P1 (Word.whiskerL P2 (Word.assoc P3 (P4.tensor (P5.tensor m)) Q)))) ((Word.whiskerL P1 (Word.whiskerL P2 (Word.assocInv P3 (P4.tensor (P5.tensor n)) Q))).comp ((Word.whiskerL P1 (Word.assocInv P2 (P3.tensor (P4.tensor (P5.tensor n))) Q)).comp ((Word.assocInv P1 (P2.tensor (P3.tensor (P4.tensor (P5.tensor n)))) Q).comp ((Word.whiskerR bkR Q).comp post)))) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) _ _ (by simpa only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] using h₁) (by simpa only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] using h₂)]
  rw [xL_rpRD1ta_swap₃ ((tlW P5 hx)) P1 P2 P3 P4 Q ((((pre.comp (Word.whiskerR bkL Q)).comp (Word.assoc P1 (P2.tensor (P3.tensor (P4.tensor (P5.tensor m)))) Q)).comp (Word.whiskerL P1 (Word.assoc P2 (P3.tensor (P4.tensor (P5.tensor m))) Q))).comp (Word.whiskerL P1 (Word.whiskerL P2 (Word.assoc P3 (P4.tensor (P5.tensor m)) Q)))) ((Word.whiskerL P1 (Word.whiskerL P2 (Word.assocInv P3 (P4.tensor (P5.tensor n)) Q))).comp ((Word.whiskerL P1 (Word.assocInv P2 (P3.tensor (P4.tensor (P5.tensor n))) Q)).comp ((Word.assocInv P1 (P2.tensor (P3.tensor (P4.tensor (P5.tensor n)))) Q).comp ((Word.whiskerR bkR Q).comp post)))) (((((pre.comp (Word.whiskerR bkL Q)).comp (Word.assoc P1 (P2.tensor (P3.tensor (P4.tensor (P5.tensor m)))) Q)).comp (Word.whiskerL P1 (Word.assoc P2 (P3.tensor (P4.tensor (P5.tensor m))) Q))).comp (Word.whiskerL P1 (Word.whiskerL P2 (Word.assoc P3 (P4.tensor (P5.tensor m)) Q)))).comp (Word.whiskerL P1 (Word.whiskerL P2 (Word.whiskerL P3 (Word.assoc P4 (P5.tensor m) Q))))) ((Word.whiskerL P1 (Word.whiskerL P2 (Word.whiskerL P3 (Word.assocInv P4 (P5.tensor n) Q)))).comp ((Word.whiskerL P1 (Word.whiskerL P2 (Word.assocInv P3 (P4.tensor (P5.tensor n)) Q))).comp ((Word.whiskerL P1 (Word.assocInv P2 (P3.tensor (P4.tensor (P5.tensor n))) Q)).comp ((Word.assocInv P1 (P2.tensor (P3.tensor (P4.tensor (P5.tensor n)))) Q).comp ((Word.whiskerR bkR Q).comp post))))) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) _ _ (by simpa only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] using h₁) (by simpa only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] using h₂)]
  rw [xL_rpRD1ta_swap₄ (hx) P1 P2 P3 P4 P5 Q (((((pre.comp (Word.whiskerR bkL Q)).comp (Word.assoc P1 (P2.tensor (P3.tensor (P4.tensor (P5.tensor m)))) Q)).comp (Word.whiskerL P1 (Word.assoc P2 (P3.tensor (P4.tensor (P5.tensor m))) Q))).comp (Word.whiskerL P1 (Word.whiskerL P2 (Word.assoc P3 (P4.tensor (P5.tensor m)) Q)))).comp (Word.whiskerL P1 (Word.whiskerL P2 (Word.whiskerL P3 (Word.assoc P4 (P5.tensor m) Q))))) ((Word.whiskerL P1 (Word.whiskerL P2 (Word.whiskerL P3 (Word.assocInv P4 (P5.tensor n) Q)))).comp ((Word.whiskerL P1 (Word.whiskerL P2 (Word.assocInv P3 (P4.tensor (P5.tensor n)) Q))).comp ((Word.whiskerL P1 (Word.assocInv P2 (P3.tensor (P4.tensor (P5.tensor n))) Q)).comp ((Word.assocInv P1 (P2.tensor (P3.tensor (P4.tensor (P5.tensor n)))) Q).comp ((Word.whiskerR bkR Q).comp post))))) ((((((pre.comp (Word.whiskerR bkL Q)).comp (Word.assoc P1 (P2.tensor (P3.tensor (P4.tensor (P5.tensor m)))) Q)).comp (Word.whiskerL P1 (Word.assoc P2 (P3.tensor (P4.tensor (P5.tensor m))) Q))).comp (Word.whiskerL P1 (Word.whiskerL P2 (Word.assoc P3 (P4.tensor (P5.tensor m)) Q)))).comp (Word.whiskerL P1 (Word.whiskerL P2 (Word.whiskerL P3 (Word.assoc P4 (P5.tensor m) Q))))).comp (Word.whiskerL P1 (Word.whiskerL P2 (Word.whiskerL P3 (Word.whiskerL P4 (Word.assoc P5 m Q)))))) ((Word.whiskerL P1 (Word.whiskerL P2 (Word.whiskerL P3 (Word.whiskerL P4 (Word.assocInv P5 n Q))))).comp ((Word.whiskerL P1 (Word.whiskerL P2 (Word.whiskerL P3 (Word.assocInv P4 (P5.tensor n) Q)))).comp ((Word.whiskerL P1 (Word.whiskerL P2 (Word.assocInv P3 (P4.tensor (P5.tensor n)) Q))).comp ((Word.whiskerL P1 (Word.assocInv P2 (P3.tensor (P4.tensor (P5.tensor n))) Q)).comp ((Word.assocInv P1 (P2.tensor (P3.tensor (P4.tensor (P5.tensor n)))) Q).comp ((Word.whiskerR bkR Q).comp post)))))) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) _ _ (by simpa only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] using h₁) (by simpa only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] using h₂)]
  rw [rebrConj_ctx' _ pre' post' (by simpa only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] using hp) (by simpa only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] using hq)]

end TrNest5

end TwoDualizableData

end Cattrace
