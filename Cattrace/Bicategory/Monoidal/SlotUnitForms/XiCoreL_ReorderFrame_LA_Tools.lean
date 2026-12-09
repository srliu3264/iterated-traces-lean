import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_ReorderFrame_A3_1_H3
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_AlignTools2

/-! # `XiCoreL_ReorderFrame_LA_Tools`: the shared machinery of the 24 layer-A refinement statements `xL_rf_<P>_<k>`

G2 worker aed0 (owner of layer A after `xL_rf_A3_1`), 2026-10-27. Generalizes `xL_rfA3_1_factor` (H3) to any atom and to the direct
(B) parts, and separates the per-factor work into three generic steps, so that each statement's proof is emitted mechanically:
1. `xL_rfLA_core_symm` / `xL_rfLA_core`: the whiskered hole factor (inverted / direct) is `cast⁻¹ ≪≫ (the factor on the REFINED words,
   with the context `rIn ⊙ fill A (p.subst σ₃)`, `fill A (q.subst σ₃) ⊙ rOut`) ≪≫ cast`, for any atom `θ` whose refined twin `θ'` is given
   (`hθ : HEq θ θ'`, `HEq.rfl` at the instances: the atoms are the same 2-cell up to `Obj.eval`; `θ'` is typed on its own words
   `ws' wt'`, equal to the refined hole words by `rfl`, so that the `tlW`/`trW` laws rewrite it syntactically).
2. `xL_rfLA_glueFactor`: with the station bridges it is the glue shape `cast⁻¹ ≪≫ rebr ≪≫ (ten-strand factor) ≪≫ rebr ≪≫ cast`, once the
   refined factor is identified with the ten-strand factor (`E`): one atom law in context.
3. The atom laws: the refined atom carries the bundle as ONE strand (a flat whisker `tlW (A ⊗ (A* ⊗ A)) ·` / `Word.whiskerL (A ⊗ (A* ⊗ A)) ·`,
   a braid strand, a tensor factor), the ten-strand atom as three (`xL_rfLA_tl_nest₃₀/₁/₂`: a flat `tlW` at depth 0/1/2 of a `tlW` chain;
   `xL_rfLA_icW'_nest₃₁/₂`: inside the left block of an interchange at depth 1/2, depth 0 is `xL_rfA3_1_icW'_nest₃`) or re-bracketed by
   associator letters next to a braid of the bundle (`xL_rfLA_post_free_ctx`, `xL_rfLA_pre_free_ctx`: the letters move to the context,
   `rebrConj_icW'_post_free/pre_free`); atoms that carry the bundle only as a tensor factor coincide (`rebrConj_ctx'`). Inverse atoms:
   `xL_rfLA_symm_congr`. All generic in the words; no `sorry`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

section Generic

/-- Step 2: a factor equation in the glue shape from the core equation and the identification of the refined factor with the
ten-strand factor (the station `rebr`s absorb into the factor). -/
theorem xL_rfLA_glueFactor {s t : Obj B} {x y S S' : Word s t} {Z Z' : s.eval ⟶ t.eval} {c : x.eval ≅ Z} {c' : y.eval ≅ Z'} {L : Z ≅ Z'}
    {M : x.eval ≅ y.eval} (core : L = c.symm ≪≫ (M ≪≫ c')) {m n : Obj B} {p' : Word s m} {q' : Word n t} {ws wt : Word m n}
    {θ : ws.eval ≅ wt.eval} {k₁ : S.braids = (p'.comp (ws.comp q')).braids} {k₂ : (p'.comp (wt.comp q')).braids = S'.braids}
    (hS : x.braids = S.braids) (hS' : S'.braids = y.braids) (E : M = rebrConj x y (ctxIso p' θ q') (hS.trans k₁) (k₂.trans hS')) :
    L = c.symm ≪≫ (rebr x S hS : _ ≅ _) ≪≫ rebrConj S S' (ctxIso p' θ q') k₁ k₂ ≪≫ (rebr S' y hS' : _ ≅ _) ≪≫ c' := by
  rw [core, E, rebrConj_trans_rebr_assoc, rebr_trans_rebrConj_assoc]

/-- An atom law for inverse atoms from the law for the atoms. -/
theorem xL_rfLA_symm_congr {s t m n m' n' : Obj B} {x y : Word s t} {pre : Word s m} {post : Word n t} {ws wt : Word m n}
    {θ : ws.eval ≅ wt.eval} {pre' : Word s m'} {post' : Word n' t} {ws' wt' : Word m' n'} {θ' : ws'.eval ≅ wt'.eval}
    {h₁ : x.braids = (pre.comp (wt.comp post)).braids} {h₂ : (pre.comp (ws.comp post)).braids = y.braids}
    {h₁' : x.braids = (pre'.comp (wt'.comp post')).braids} {h₂' : (pre'.comp (ws'.comp post')).braids = y.braids}
    (E : rebrConj y x (ctxIso pre θ post) h₂.symm h₁.symm = rebrConj y x (ctxIso pre' θ' post') h₂'.symm h₁'.symm) :
    rebrConj x y (ctxIso pre θ.symm post) h₁ h₂ = rebrConj x y (ctxIso pre' θ'.symm post') h₁' h₂' := by
  have E' := congrArg Iso.symm E
  simpa only [rebrConj_symm, ctxIso_symm] using E'

set_option linter.unusedSimpArgs false in
/-- Flat bundle whisker at depth 0 of a `tlW` chain is the three nested whiskers (braids-equal contexts). -/
theorem xL_rfLA_tl_nest₃₀ (P₁ P₂ P₃ : Obj B) {m n : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval) {a b : Obj B}
    (pre : Word a ((P₁.tensor (P₂.tensor P₃)).tensor m)) (post : Word ((P₁.tensor (P₂.tensor P₃)).tensor n) b)
    (pre' : Word a (P₁.tensor (P₂.tensor (P₃.tensor m)))) (post' : Word (P₁.tensor (P₂.tensor (P₃.tensor n))) b)
    (hp : pre'.braids = pre.braids) (hq : post'.braids = post.braids) {x y : Word a b}
    (h₁ : x.braids = (pre.comp ((Word.whiskerL (P₁.tensor (P₂.tensor P₃)) ws).comp post)).braids)
    (h₂ : (pre.comp ((Word.whiskerL (P₁.tensor (P₂.tensor P₃)) wt).comp post)).braids = y.braids)
    (h₁' : x.braids = (pre'.comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ ws))).comp post')).braids)
    (h₂' : (pre'.comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ wt))).comp post')).braids = y.braids) :
    rebrConj x y (ctxIso pre (tlW (P₁.tensor (P₂.tensor P₃)) η) post) h₁ h₂ =
      rebrConj x y (ctxIso pre' (tlW P₁ (tlW P₂ (tlW P₃ η))) post') h₁' h₂' := by
  rw [xLal_tl_split₀, xLal_tl_split₁]
  refine rebrConj_ctx' _ _ _ ?_ ?_ _ _
  · simp only [Word.braids] at hp ⊢
    simp only [Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, hp]
  · simp only [Word.braids] at hq ⊢
    simp only [Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, hq]

set_option linter.unusedSimpArgs false in
/-- Flat bundle whisker at depth 1 of a `tlW` chain. -/
theorem xL_rfLA_tl_nest₃₁ (Q₁ P₁ P₂ P₃ : Obj B) {m n : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval) {a b : Obj B}
    (pre : Word a (Q₁.tensor ((P₁.tensor (P₂.tensor P₃)).tensor m))) (post : Word (Q₁.tensor ((P₁.tensor (P₂.tensor P₃)).tensor n)) b)
    (pre' : Word a (Q₁.tensor (P₁.tensor (P₂.tensor (P₃.tensor m))))) (post' : Word (Q₁.tensor (P₁.tensor (P₂.tensor (P₃.tensor n)))) b)
    (hp : pre'.braids = pre.braids) (hq : post'.braids = post.braids) {x y : Word a b}
    (h₁ : x.braids = (pre.comp ((Word.whiskerL Q₁ (Word.whiskerL (P₁.tensor (P₂.tensor P₃)) ws)).comp post)).braids)
    (h₂ : (pre.comp ((Word.whiskerL Q₁ (Word.whiskerL (P₁.tensor (P₂.tensor P₃)) wt)).comp post)).braids = y.braids)
    (h₁' : x.braids = (pre'.comp ((Word.whiskerL Q₁ (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ ws)))).comp post')).braids)
    (h₂' : (pre'.comp ((Word.whiskerL Q₁ (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ wt)))).comp post')).braids = y.braids) :
    rebrConj x y (ctxIso pre (tlW Q₁ (tlW (P₁.tensor (P₂.tensor P₃)) η)) post) h₁ h₂ =
      rebrConj x y (ctxIso pre' (tlW Q₁ (tlW P₁ (tlW P₂ (tlW P₃ η)))) post') h₁' h₂' := by
  rw [xLal_tl_split₁, xLal_tl_split₂]
  refine rebrConj_ctx' _ _ _ ?_ ?_ _ _
  · simp only [Word.braids] at hp ⊢
    simp only [Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, hp]
  · simp only [Word.braids] at hq ⊢
    simp only [Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, hq]

set_option linter.unusedSimpArgs false in
/-- Flat bundle whisker at depth 2 of a `tlW` chain. -/
theorem xL_rfLA_tl_nest₃₂ (Q₁ Q₂ P₁ P₂ P₃ : Obj B) {m n : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval) {a b : Obj B}
    (pre : Word a (Q₁.tensor (Q₂.tensor ((P₁.tensor (P₂.tensor P₃)).tensor m))))
    (post : Word (Q₁.tensor (Q₂.tensor ((P₁.tensor (P₂.tensor P₃)).tensor n))) b)
    (pre' : Word a (Q₁.tensor (Q₂.tensor (P₁.tensor (P₂.tensor (P₃.tensor m))))))
    (post' : Word (Q₁.tensor (Q₂.tensor (P₁.tensor (P₂.tensor (P₃.tensor n))))) b)
    (hp : pre'.braids = pre.braids) (hq : post'.braids = post.braids) {x y : Word a b}
    (h₁ : x.braids = (pre.comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL (P₁.tensor (P₂.tensor P₃)) ws))).comp post)).braids)
    (h₂ : (pre.comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL (P₁.tensor (P₂.tensor P₃)) wt))).comp post)).braids = y.braids)
    (h₁' : x.braids = (pre'.comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ ws))))).comp
      post')).braids)
    (h₂' : (pre'.comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ wt))))).comp
      post')).braids = y.braids) :
    rebrConj x y (ctxIso pre (tlW Q₁ (tlW Q₂ (tlW (P₁.tensor (P₂.tensor P₃)) η))) post) h₁ h₂ =
      rebrConj x y (ctxIso pre' (tlW Q₁ (tlW Q₂ (tlW P₁ (tlW P₂ (tlW P₃ η))))) post') h₁' h₂' := by
  rw [xLal_tl_split₂, xLal_tl_split₃]
  refine rebrConj_ctx' _ _ _ ?_ ?_ _ _
  · simp only [Word.braids] at hp ⊢
    simp only [Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, hp]
  · simp only [Word.braids] at hq ⊢
    simp only [Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, hq]

set_option linter.unusedSimpArgs false in
/-- Flat bundle whisker at depth 1 inside the left block of an interchange. -/
theorem xL_rfLA_icW'_nest₃₁ (Q₁ P₁ P₂ P₃ : Obj B) {a a' b b' x₀ y₀ : Obj B} (u : Word a a') (v : Word b b')
    (pre : Word x₀ ((Q₁.tensor ((P₁.tensor (P₂.tensor P₃)).tensor a)).tensor b))
    (post : Word ((Q₁.tensor ((P₁.tensor (P₂.tensor P₃)).tensor a')).tensor b') y₀)
    (pre' : Word x₀ ((Q₁.tensor (P₁.tensor (P₂.tensor (P₃.tensor a)))).tensor b))
    (post' : Word ((Q₁.tensor (P₁.tensor (P₂.tensor (P₃.tensor a')))).tensor b') y₀)
    (hp : pre'.braids = pre.braids) (hq : post'.braids = post.braids) {x y : Word x₀ y₀}
    (h₁ : x.braids = (pre.comp ((icSrc (Word.whiskerL Q₁ (Word.whiskerL (P₁.tensor (P₂.tensor P₃)) u)) v).comp post)).braids)
    (h₂ : (pre.comp ((icTgt (Word.whiskerL Q₁ (Word.whiskerL (P₁.tensor (P₂.tensor P₃)) u)) v).comp post)).braids = y.braids)
    (h₁' : x.braids = (pre'.comp ((icSrc (Word.whiskerL Q₁ (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ u)))) v).comp
      post')).braids)
    (h₂' : (pre'.comp ((icTgt (Word.whiskerL Q₁ (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ u)))) v).comp post')).braids =
      y.braids) :
    rebrConj x y (ctxIso pre (icW' (Word.whiskerL Q₁ (Word.whiskerL (P₁.tensor (P₂.tensor P₃)) u)) v) post) h₁ h₂ =
      rebrConj x y (ctxIso pre' (icW' (Word.whiskerL Q₁ (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ u)))) v) post') h₁' h₂' := by
  rw [icW'_rest_left Q₁ (Word.whiskerL (P₁.tensor (P₂.tensor P₃)) u) v (xcK1bIC_br_rl₁ _ _ v) (xcK1bIC_br_rl₂ _ _ v),
    icW'_rest_left (P₁.tensor (P₂.tensor P₃)) u v (xcK1bIC_br_rl₁ _ u v) (xcK1bIC_br_rl₂ _ u v),
    icW'_rest_left Q₁ (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ u))) v (xcK1bIC_br_rl₁ _ _ v) (xcK1bIC_br_rl₂ _ _ v),
    icW'_rest_left P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ u)) v (xcK1bIC_br_rl₁ _ _ v) (xcK1bIC_br_rl₂ _ _ v),
    icW'_rest_left P₂ (Word.whiskerL P₃ u) v (xcK1bIC_br_rl₁ _ _ v) (xcK1bIC_br_rl₂ _ _ v),
    icW'_rest_left P₃ u v (xcK1bIC_br_rl₁ _ u v) (xcK1bIC_br_rl₂ _ u v)]
  simp only [rebrConj_tlW, tlW_ctx_eq, ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]
  rw [xLal_tl_split₁, xLal_tl_split₂]
  refine rebrConj_ctx' _ _ _ ?_ ?_ _ _
  · simp only [Word.braids] at hp ⊢
    simp only [Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, hp]
  · simp only [Word.braids] at hq ⊢
    simp only [Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, hq]

set_option linter.unusedSimpArgs false in
/-- Flat bundle whisker at depth 2 inside the left block of an interchange. -/
theorem xL_rfLA_icW'_nest₃₂ (Q₁ Q₂ P₁ P₂ P₃ : Obj B) {a a' b b' x₀ y₀ : Obj B} (u : Word a a') (v : Word b b')
    (pre : Word x₀ ((Q₁.tensor (Q₂.tensor ((P₁.tensor (P₂.tensor P₃)).tensor a))).tensor b))
    (post : Word ((Q₁.tensor (Q₂.tensor ((P₁.tensor (P₂.tensor P₃)).tensor a'))).tensor b') y₀)
    (pre' : Word x₀ ((Q₁.tensor (Q₂.tensor (P₁.tensor (P₂.tensor (P₃.tensor a))))).tensor b))
    (post' : Word ((Q₁.tensor (Q₂.tensor (P₁.tensor (P₂.tensor (P₃.tensor a'))))).tensor b') y₀)
    (hp : pre'.braids = pre.braids) (hq : post'.braids = post.braids) {x y : Word x₀ y₀}
    (h₁ : x.braids = (pre.comp ((icSrc (Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL (P₁.tensor (P₂.tensor P₃)) u))) v).comp
      post)).braids)
    (h₂ : (pre.comp ((icTgt (Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL (P₁.tensor (P₂.tensor P₃)) u))) v).comp post)).braids =
      y.braids)
    (h₁' : x.braids = (pre'.comp ((icSrc (Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ u)))))
      v).comp post')).braids)
    (h₂' : (pre'.comp ((icTgt (Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ u))))) v).comp
      post')).braids = y.braids) :
    rebrConj x y (ctxIso pre (icW' (Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL (P₁.tensor (P₂.tensor P₃)) u))) v) post) h₁ h₂ =
      rebrConj x y (ctxIso pre' (icW' (Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ u))))) v)
        post') h₁' h₂' := by
  rw [icW'_rest_left Q₁ (Word.whiskerL Q₂ (Word.whiskerL (P₁.tensor (P₂.tensor P₃)) u)) v (xcK1bIC_br_rl₁ _ _ v)
      (xcK1bIC_br_rl₂ _ _ v),
    icW'_rest_left Q₂ (Word.whiskerL (P₁.tensor (P₂.tensor P₃)) u) v (xcK1bIC_br_rl₁ _ _ v) (xcK1bIC_br_rl₂ _ _ v),
    icW'_rest_left (P₁.tensor (P₂.tensor P₃)) u v (xcK1bIC_br_rl₁ _ u v) (xcK1bIC_br_rl₂ _ u v),
    icW'_rest_left Q₁ (Word.whiskerL Q₂ (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ u)))) v (xcK1bIC_br_rl₁ _ _ v)
      (xcK1bIC_br_rl₂ _ _ v),
    icW'_rest_left Q₂ (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ u))) v (xcK1bIC_br_rl₁ _ _ v) (xcK1bIC_br_rl₂ _ _ v),
    icW'_rest_left P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ u)) v (xcK1bIC_br_rl₁ _ _ v) (xcK1bIC_br_rl₂ _ _ v),
    icW'_rest_left P₂ (Word.whiskerL P₃ u) v (xcK1bIC_br_rl₁ _ _ v) (xcK1bIC_br_rl₂ _ _ v),
    icW'_rest_left P₃ u v (xcK1bIC_br_rl₁ _ u v) (xcK1bIC_br_rl₂ _ u v)]
  simp only [rebrConj_tlW, tlW_ctx_eq, ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]
  rw [xLal_tl_split₂, xLal_tl_split₃]
  refine rebrConj_ctx' _ _ _ ?_ ?_ _ _
  · simp only [Word.braids] at hp ⊢
    simp only [Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, hp]
  · simp only [Word.braids] at hq ⊢
    simp only [Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, hq]

/-- A braid-free tail of the left block (the associator letters that re-bracket the bundle after a braid) belongs to the context. -/
theorem xL_rfLA_post_free_ctx {a b s s' s'' t t' : Obj B} (u : Word s s') (A' : Word s' s'') (v : Word t t') (pre : Word a (s.tensor t))
    (post : Word (s'.tensor t') b) (pre' : Word a (s.tensor t)) (post' : Word (s''.tensor t') b) (hA : A'.braids = [])
    (hc : (icSrc A' v).braids = (icTgt A' v).braids) (hp : pre'.braids = pre.braids)
    (hq : ((Word.whiskerR A' t').comp post').braids = post.braids) {x y : Word a b}
    (h₁ : x.braids = (pre.comp ((icSrc u v).comp post)).braids) (h₂ : (pre.comp ((icTgt u v).comp post)).braids = y.braids)
    (h₁' : x.braids = (pre'.comp ((icSrc (u.comp A') v).comp post')).braids)
    (h₂' : (pre'.comp ((icTgt (u.comp A') v).comp post')).braids = y.braids) :
    rebrConj x y (ctxIso pre (icW' u v) post) h₁ h₂ = rebrConj x y (ctxIso pre' (icW' (u.comp A') v) post') h₁' h₂' := by
  rw [rebrConj_icW'_post_free pre' u A' v post' hA hc]
  exact rebrConj_ctx' _ _ _ hp.symm hq.symm _ _

/-- A braid-free head of the left block (the associator letters that re-bracket the bundle before a braid) belongs to the context. -/
theorem xL_rfLA_pre_free_ctx {a b s₀ s s' t t' : Obj B} (A₀ : Word s₀ s) (u : Word s s') (v : Word t t') (pre : Word a (s.tensor t))
    (post : Word (s'.tensor t') b) (pre' : Word a (s₀.tensor t)) (post' : Word (s'.tensor t') b) (hA : A₀.braids = [])
    (hc : (icSrc A₀ v).braids = (icTgt A₀ v).braids) (hp : (pre'.comp (Word.whiskerR A₀ t)).braids = pre.braids)
    (hq : post'.braids = post.braids) {x y : Word a b}
    (h₁ : x.braids = (pre.comp ((icSrc u v).comp post)).braids) (h₂ : (pre.comp ((icTgt u v).comp post)).braids = y.braids)
    (h₁' : x.braids = (pre'.comp ((icSrc (A₀.comp u) v).comp post')).braids)
    (h₂' : (pre'.comp ((icTgt (A₀.comp u) v).comp post')).braids = y.braids) :
    rebrConj x y (ctxIso pre (icW' u v) post) h₁ h₂ = rebrConj x y (ctxIso pre' (icW' (A₀.comp u) v) post') h₁' h₂' := by
  rw [rebrConj_icW'_pre_free pre' A₀ u v post' hA hc]
  exact rebrConj_ctx' _ _ _ hp.symm hq.symm _ _

end Generic

section Frame

variable {A : B}

noncomputable section

/-- Step 1, inverted parts: the whiskered inverse of a hole factor, with any atom `θ` and its refined twin `θ'`, is the refined factor
between the casts. -/
theorem xL_rfLA_core_symm (d : TwoDualizableData A) {m n : Obj (Option B)} {W W' : Word (xL_rfA3_1_sH d) (xL_rfA3_1_tH d)}
    {p : Word (xL_rfA3_1_sH d) m} {q : Word n (xL_rfA3_1_tH d)} (ws wt : Word m n)
    {θ : (ws.fill (A ⊗ (d.dual ⊗ A))).eval ≅ (wt.fill (A ⊗ (d.dual ⊗ A))).eval}
    {ws' wt' : Word (xL_rfA3_1_refO d m) (xL_rfA3_1_refO d n)} (θ' : ws'.eval ≅ wt'.eval)
    (hws : ws' = xL_rfA3_1_ref d ws) (hwt : wt' = xL_rfA3_1_ref d wt) (hθ : HEq θ θ')
    {h₁ : (Word.fill (A ⊗ (d.dual ⊗ A)) W).braids =
      ((Word.fill (A ⊗ (d.dual ⊗ A)) p).comp ((ws.fill (A ⊗ (d.dual ⊗ A))).comp (Word.fill (A ⊗ (d.dual ⊗ A)) q))).braids}
    {h₂ : ((Word.fill (A ⊗ (d.dual ⊗ A)) p).comp ((wt.fill (A ⊗ (d.dual ⊗ A))).comp (Word.fill (A ⊗ (d.dual ⊗ A)) q))).braids =
      (Word.fill (A ⊗ (d.dual ⊗ A)) W').braids}
    (h₁' : (xL_rfA3_1_ref d W).braids = ((xL_rfA3_1_ref d p).comp (ws'.comp (xL_rfA3_1_ref d q))).braids)
    (h₂' : ((xL_rfA3_1_ref d p).comp (wt'.comp (xL_rfA3_1_ref d q))).braids = (xL_rfA3_1_ref d W').braids) :
    whiskerLeftIso (xL_rfA3_1_rIn d).eval
        (whiskerRightIso (rebrConj (Word.fill (A ⊗ (d.dual ⊗ A)) W) (Word.fill (A ⊗ (d.dual ⊗ A)) W')
          (ctxIso (Word.fill (A ⊗ (d.dual ⊗ A)) p) θ (Word.fill (A ⊗ (d.dual ⊗ A)) q)) h₁ h₂).symm (xL_rfA3_1_rOut d).eval) =
      (eqToIso (xL_rfA3_1_castEq d W')).symm ≪≫
        (rebrConj (xL_rfA3_1_hole d W') (xL_rfA3_1_hole d W)
          (ctxIso ((xL_rfA3_1_rIn d).comp (xL_rfA3_1_ref d p)) θ'.symm ((xL_rfA3_1_ref d q).comp (xL_rfA3_1_rOut d)))
          ((braids_compL (xL_rfA3_1_rIn d) (braids_compR h₂'.symm (xL_rfA3_1_rOut d))).trans
            (braids_nest (xL_rfA3_1_rIn d) (xL_rfA3_1_ref d p) wt' (xL_rfA3_1_ref d q) (xL_rfA3_1_rOut d)))
          ((braids_nest (xL_rfA3_1_rIn d) (xL_rfA3_1_ref d p) ws' (xL_rfA3_1_ref d q) (xL_rfA3_1_rOut d)).symm.trans
            (braids_compL (xL_rfA3_1_rIn d) (braids_compR h₁'.symm (xL_rfA3_1_rOut d)))) ≪≫
        eqToIso (xL_rfA3_1_castEq d W)) := by
  subst hws hwt
  refine xL_rfA3_1_eq_conj_eqToIso_of_heq _ _ ?_
  refine HEq.trans (xL_rfA3_1_heq_whisker (xL_rfA3_1_rIn d).eval (xL_rfA3_1_rOut d).eval
    (eq_of_heq (tbc_eval_fill_subst (xL_rf_sigma d) A W').symm) (eq_of_heq (tbc_eval_fill_subst (xL_rf_sigma d) A W).symm)
    (tbc_heq_isoSymm (Obj.eval_fill_subst (xL_rf_sigma d) A _).symm (Obj.eval_fill_subst (xL_rf_sigma d) A _).symm
      (tbc_eval_fill_subst (xL_rf_sigma d) A W).symm (tbc_eval_fill_subst (xL_rf_sigma d) A W').symm
      (xL_rfA3_1_rebrConj_fill_subst_heq (xL_rf_sigma d) A W W' p q (ws := ws) (wt := wt) hθ h₁ h₂ h₁' h₂'))) ?_
  refine heq_of_eq ?_
  erw [rebrConj_symm, ctxIso_symm, rebrConj_whiskerRight, rebrConj_whiskerLeft, xL_rfA3_1_wlIso_wrIso, rebrConj_ctx_nest]

/-- Step 1, direct parts: the whiskered hole factor is the refined factor between the casts. -/
theorem xL_rfLA_core (d : TwoDualizableData A) {m n : Obj (Option B)} {W W' : Word (xL_rfA3_1_sH d) (xL_rfA3_1_tH d)}
    {p : Word (xL_rfA3_1_sH d) m} {q : Word n (xL_rfA3_1_tH d)} (ws wt : Word m n)
    {θ : (ws.fill (A ⊗ (d.dual ⊗ A))).eval ≅ (wt.fill (A ⊗ (d.dual ⊗ A))).eval}
    {ws' wt' : Word (xL_rfA3_1_refO d m) (xL_rfA3_1_refO d n)} (θ' : ws'.eval ≅ wt'.eval)
    (hws : ws' = xL_rfA3_1_ref d ws) (hwt : wt' = xL_rfA3_1_ref d wt) (hθ : HEq θ θ')
    {h₁ : (Word.fill (A ⊗ (d.dual ⊗ A)) W).braids =
      ((Word.fill (A ⊗ (d.dual ⊗ A)) p).comp ((ws.fill (A ⊗ (d.dual ⊗ A))).comp (Word.fill (A ⊗ (d.dual ⊗ A)) q))).braids}
    {h₂ : ((Word.fill (A ⊗ (d.dual ⊗ A)) p).comp ((wt.fill (A ⊗ (d.dual ⊗ A))).comp (Word.fill (A ⊗ (d.dual ⊗ A)) q))).braids =
      (Word.fill (A ⊗ (d.dual ⊗ A)) W').braids}
    (h₁' : (xL_rfA3_1_ref d W).braids = ((xL_rfA3_1_ref d p).comp (ws'.comp (xL_rfA3_1_ref d q))).braids)
    (h₂' : ((xL_rfA3_1_ref d p).comp (wt'.comp (xL_rfA3_1_ref d q))).braids = (xL_rfA3_1_ref d W').braids) :
    whiskerLeftIso (xL_rfA3_1_rIn d).eval
        (whiskerRightIso (rebrConj (Word.fill (A ⊗ (d.dual ⊗ A)) W) (Word.fill (A ⊗ (d.dual ⊗ A)) W')
          (ctxIso (Word.fill (A ⊗ (d.dual ⊗ A)) p) θ (Word.fill (A ⊗ (d.dual ⊗ A)) q)) h₁ h₂) (xL_rfA3_1_rOut d).eval) =
      (eqToIso (xL_rfA3_1_castEq d W)).symm ≪≫
        (rebrConj (xL_rfA3_1_hole d W) (xL_rfA3_1_hole d W')
          (ctxIso ((xL_rfA3_1_rIn d).comp (xL_rfA3_1_ref d p)) θ' ((xL_rfA3_1_ref d q).comp (xL_rfA3_1_rOut d)))
          ((braids_compL (xL_rfA3_1_rIn d) (braids_compR h₁' (xL_rfA3_1_rOut d))).trans
            (braids_nest (xL_rfA3_1_rIn d) (xL_rfA3_1_ref d p) ws' (xL_rfA3_1_ref d q) (xL_rfA3_1_rOut d)))
          ((braids_nest (xL_rfA3_1_rIn d) (xL_rfA3_1_ref d p) wt' (xL_rfA3_1_ref d q) (xL_rfA3_1_rOut d)).symm.trans
            (braids_compL (xL_rfA3_1_rIn d) (braids_compR h₂' (xL_rfA3_1_rOut d)))) ≪≫
        eqToIso (xL_rfA3_1_castEq d W')) := by
  subst hws hwt
  refine xL_rfA3_1_eq_conj_eqToIso_of_heq _ _ ?_
  refine HEq.trans (xL_rfA3_1_heq_whisker (xL_rfA3_1_rIn d).eval (xL_rfA3_1_rOut d).eval
    (eq_of_heq (tbc_eval_fill_subst (xL_rf_sigma d) A W).symm) (eq_of_heq (tbc_eval_fill_subst (xL_rf_sigma d) A W').symm)
    (xL_rfA3_1_rebrConj_fill_subst_heq (xL_rf_sigma d) A W W' p q (ws := ws) (wt := wt) hθ h₁ h₂ h₁' h₂')) ?_
  refine heq_of_eq ?_
  erw [rebrConj_whiskerRight, rebrConj_whiskerLeft, xL_rfA3_1_wlIso_wrIso, rebrConj_ctx_nest]

end

end Frame

end TwoDualizableData

end Cattrace
