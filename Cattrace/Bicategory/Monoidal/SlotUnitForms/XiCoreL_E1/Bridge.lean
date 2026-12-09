import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_WordsE
import Cattrace.Bicategory.Monoidal.SlotUnitForms.MergeAssocStacked
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiKillTools

/-! # `XiCoreL_E1` bridge (G1): the interchange in its RIGHT block, and nested left whiskers

Generic laws (free in the objects and words) that the core `xcLE1_core` needs and the library lacks:
* `xcLE1_icW_comp_right_rebrConj`: the interchange `icW u (v₁ ⊙ v₂)` is the two interchanges in their contexts (the twin of
  `icW_comp_left_rebrConj`, from `blockInterchange_comp_right`; the tensorators `tensorLeftComp` are `Cell.whiskerLComp`).
* `xcLE1_icW_free_right_rebrConj`: the interchange with a braiding-free right block is bookkeeping (`Cell.interchange`).
* chain forms (`xcLE1_mid_assoc`, `xcLE1_cancel_assoc`, `xcLE1_exchange_assoc`, `xcLE1_tr*_congr`) of the station, cancellation
  and exchange laws under a right-nested continuation, for `rw` on `≪≫`-chains.
The right-block naturality and the nested-whisker law (C9) are `IcBlockShift.icW_natural_right_rebrConj` and
`XiKillTools.rebrConj_tl_tl_assoc`; the `icW'` twins of the composite law are in `XiKillTools`. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

section FreeRight

/-- The interchange with a braiding-free right block is bookkeeping (`Cell.interchange`). -/
theorem xcLE1_icW_free_right {s s' t t' : Obj B} (u : Word s s') (r : Word t t') (hr : r.braids = [])
    (h : (icTgt u r).braids = (icSrc u r).braids) : icW u r = rebr (icTgt u r) (icSrc u r) h := by
  rw [rebr_eq_cell (Cell.interchange u r (Or.inr hr)) h]; rfl

/-- The interchange with a braiding-free right block, in a context and transported, is one bookkeeping cell. -/
theorem xcLE1_icW_free_right_rebrConj {a b s s' t t' : Obj B} (pre : Word a (s.tensor t)) (u : Word s s') (r : Word t t')
    (post : Word (s'.tensor t') b) (hr : r.braids = []) (h : (icTgt u r).braids = (icSrc u r).braids) {A C : Word a b}
    (h₁ : A.braids = (pre.comp ((icTgt u r).comp post)).braids) (h₂ : (pre.comp ((icSrc u r).comp post)).braids = C.braids) :
    rebrConj A C (ctxIso pre (icW u r) post) h₁ h₂ = rebr A C ((h₁.trans (braids_compL pre (braids_compR h post))).trans h₂) := by
  rw [xcLE1_icW_free_right u r hr h, ctxIso_rebr]
  exact rebrConj_eq_rebr _ _ rfl h₁ h₂

end FreeRight

section CompRight

variable {a b s s' t t' t'' : Obj B} (pre : Word a (s.tensor t)) (u : Word s s') (v₁ : Word t t') (v₂ : Word t' t'')
  (post : Word (s'.tensor t'') b)

/-- The words around the two pieces of the interchange at a composite right block. -/
abbrev xcLE1_icrSrc₁ : Word a b := pre.comp ((icTgt u v₁).comp ((Word.whiskerL s' v₂).comp post))
abbrev xcLE1_icrTgt₁ : Word a b := pre.comp ((icSrc u v₁).comp ((Word.whiskerL s' v₂).comp post))
abbrev xcLE1_icrSrc₂ : Word a b := (pre.comp (Word.whiskerL s v₁)).comp ((icTgt u v₂).comp post)
abbrev xcLE1_icrTgt₂ : Word a b := (pre.comp (Word.whiskerL s v₁)).comp ((icSrc u v₂).comp post)

omit [Bicategory B] [BraidedMonoidalBicategory B] in
theorem xcLE1_braids_icrSrc₁ :
    (pre.comp ((icTgt u (v₁.comp v₂)).comp post)).braids = (xcLE1_icrSrc₁ pre u v₁ v₂ post).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc]
omit [Bicategory B] [BraidedMonoidalBicategory B] in
theorem xcLE1_braids_icrTgt₁ : (xcLE1_icrTgt₁ pre u v₁ v₂ post).braids = (xcLE1_icrSrc₂ pre u v₁ v₂ post).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc]
omit [Bicategory B] [BraidedMonoidalBicategory B] in
theorem xcLE1_braids_icrTgt₂ :
    (xcLE1_icrTgt₂ pre u v₁ v₂ post).braids = (pre.comp ((icSrc u (v₁.comp v₂)).comp post)).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc]

/-- **The interchange at a composite right block is the two interchanges in their contexts** (`blockInterchange_comp_right`;
the tensorators `tensorLeftComp` are `Cell.whiskerLComp`, hence bookkeeping). -/
theorem xcLE1_icW_comp_right_rebrConj {A M C : Word a b} (h₁ : A.braids = (pre.comp ((icTgt u (v₁.comp v₂)).comp post)).braids)
    (h₂ : (pre.comp ((icSrc u (v₁.comp v₂)).comp post)).braids = C.braids)
    (k₂ : (xcLE1_icrTgt₁ pre u v₁ v₂ post).braids = M.braids) (k₃ : M.braids = (xcLE1_icrSrc₂ pre u v₁ v₂ post).braids) :
    rebrConj A C (ctxIso pre (icW u (v₁.comp v₂)) post) h₁ h₂ =
      rebrConj A M (ctxIso pre (icW u v₁) ((Word.whiskerL s' v₂).comp post)) (h₁.trans (xcLE1_braids_icrSrc₁ pre u v₁ v₂ post)) k₂ ≪≫
        rebrConj M C (ctxIso (pre.comp (Word.whiskerL s v₁)) (icW u v₂) post) k₃ ((xcLE1_braids_icrTgt₂ pre u v₁ v₂ post).trans h₂) := by
  ext
  simp only [Iso.trans_hom, rebrConj_hom, Category.assoc]
  rw [rebr_hom_trans_assoc, ← rebr_hom_trans_assoc A _ _ h₁ (xcLE1_braids_icrSrc₁ pre u v₁ v₂ post),
    ← rebr_hom_trans _ _ _ (xcLE1_braids_icrTgt₂ pre u v₁ v₂ post) h₂]
  rw [cancel_epi]
  erw [rebr_eq_cell (Cell.compL pre (Cell.trans (Cell.compR (Cell.trans (Cell.compL (Word.whiskerR u t) (Cell.symm (Cell.whiskerLComp s' v₁ v₂)))
        (Cell.symm (Cell.compAssoc (Word.whiskerR u t) (Word.whiskerL s' v₁) (Word.whiskerL s' v₂)))) post)
      (Cell.compAssoc ((Word.whiskerR u t).comp (Word.whiskerL s' v₁)) (Word.whiskerL s' v₂) post))) _,
    rebr_eq_cell (Cell.trans (Cell.compL pre (Cell.trans (Cell.compAssoc (Word.whiskerL s v₁) (Word.whiskerR u t') ((Word.whiskerL s' v₂).comp post))
        (Cell.compL (Word.whiskerL s v₁) (Cell.symm (Cell.compAssoc (Word.whiskerR u t') (Word.whiskerL s' v₂) post)))))
      (Cell.symm (Cell.compAssoc pre (Word.whiskerL s v₁) (((Word.whiskerR u t').comp (Word.whiskerL s' v₂)).comp post)))) _,
    rebr_eq_cell (Cell.trans (Cell.compAssoc pre (Word.whiskerL s v₁) (((Word.whiskerL s v₂).comp (Word.whiskerR u t'')).comp post))
      (Cell.compL pre (Cell.trans (Cell.compL (Word.whiskerL s v₁) (Cell.compAssoc (Word.whiskerL s v₂) (Word.whiskerR u t'') post))
        (Cell.trans (Cell.symm (Cell.compAssoc (Word.whiskerL s v₁) (Word.whiskerL s v₂) ((Word.whiskerR u t'').comp post)))
          (Cell.trans (Cell.compR (Cell.whiskerLComp s v₁ v₂) ((Word.whiskerR u t'').comp post))
            (Cell.symm (Cell.compAssoc (Word.whiskerL s (v₁.comp v₂)) (Word.whiskerR u t'') post))))))) _]
  simp only [Cell.eval, ctxIso, icW, Word.eval, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc]
  rw [blockInterchange_comp_right]
  dsimp only [squarePaste, Iso.trans, Iso.symm, whiskerLeftIso, whiskerRightIso]
  bicategory

end CompRight



section FreeLeft

/-- The interchange with a braiding-free LEFT block, in a context and transported, is one bookkeeping cell
(`Cell.interchange`, the left twin of `xcLE1_icW_free_right_rebrConj`). -/
theorem xcLE1_icW_free_left_rebrConj {a b s s' t t' : Obj B} (pre : Word a (s.tensor t)) (w : Word s s') (v : Word t t')
    (post : Word (s'.tensor t') b) (hw : w.braids = []) (h : (icTgt w v).braids = (icSrc w v).braids) {A C : Word a b}
    (h₁ : A.braids = (pre.comp ((icTgt w v).comp post)).braids) (h₂ : (pre.comp ((icSrc w v).comp post)).braids = C.braids) :
    rebrConj A C (ctxIso pre (icW w v) post) h₁ h₂ = rebr A C ((h₁.trans (braids_compL pre (braids_compR h post))).trans h₂) := by
  have e : icW w v = rebr (icTgt w v) (icSrc w v) h := by rw [rebr_eq_cell (Cell.interchange w v (Or.inl hw)) h]; rfl
  rw [e, ctxIso_rebr]
  exact rebrConj_eq_rebr _ _ rfl h₁ h₂

end FreeLeft

section Chain

/-! Chain forms of the station/exchange/cancellation laws, under a right-nested continuation `R` (for `rw` on `≪≫`-chains). -/

variable {s t : Obj B}

theorem xcLE1_mid_assoc {a b b' c : Word s t} {w₁ w₂ v₁ v₂ : Word s t} (η : w₁.eval ≅ w₂.eval) (θ : v₁.eval ≅ v₂.eval)
    (h₁ : a.braids = w₁.braids) (h₂ : w₂.braids = b.braids) (h₁' : b.braids = v₁.braids) (h₂' : v₂.braids = c.braids)
    (k₂ : w₂.braids = b'.braids) (k₁' : b'.braids = v₁.braids) {Z : s.eval ⟶ t.eval} (R : c.eval ≅ Z) :
    rebrConj a b η h₁ h₂ ≪≫ (rebrConj b c θ h₁' h₂' ≪≫ R) = rebrConj a b' η h₁ k₂ ≪≫ (rebrConj b' c θ k₁' h₂' ≪≫ R) := by
  rw [← Iso.trans_assoc, rebrConj_trans_rebrConj_mid η θ h₁ h₂ h₁' h₂' k₂ k₁', Iso.trans_assoc]

theorem xcLE1_cancel_assoc {a b c : Word s t} {m n : Obj B} (pre : Word s m) {ws wt : Word m n} (η₁ : ws.eval ≅ wt.eval)
    (η₂ : wt.eval ≅ ws.eval) (e : η₂ = η₁.symm) (post : Word n t)
    (h₁ : a.braids = (pre.comp (wt.comp post)).braids) (h₂ : (pre.comp (ws.comp post)).braids = b.braids)
    (h₁' : b.braids = (pre.comp (ws.comp post)).braids) (h₂' : (pre.comp (wt.comp post)).braids = c.braids) {Z : s.eval ⟶ t.eval} (R : c.eval ≅ Z) :
    rebrConj a b (ctxIso pre η₂ post) h₁ h₂ ≪≫ (rebrConj b c (ctxIso pre η₁ post) h₁' h₂' ≪≫ R) = rebr a c (h₁.trans h₂') ≪≫ R := by
  subst e; rw [← ctxIso_symm, ← Iso.trans_assoc, rebrConj_trans_symm_self (ctxIso pre η₁ post) h₁ h₂ h₁' h₂']

theorem xcLE1_cancel_end {a b c : Word s t} {m n : Obj B} (pre : Word s m) {ws wt : Word m n} (η₁ : ws.eval ≅ wt.eval)
    (η₂ : wt.eval ≅ ws.eval) (e : η₂ = η₁.symm) (post : Word n t)
    (h₁ : a.braids = (pre.comp (wt.comp post)).braids) (h₂ : (pre.comp (ws.comp post)).braids = b.braids)
    (h₁' : b.braids = (pre.comp (ws.comp post)).braids) (h₂' : (pre.comp (wt.comp post)).braids = c.braids) :
    rebrConj a b (ctxIso pre η₂ post) h₁ h₂ ≪≫ rebrConj b c (ctxIso pre η₁ post) h₁' h₂' = rebr a c (h₁.trans h₂') := by
  subst e; rw [← ctxIso_symm, rebrConj_trans_symm_self (ctxIso pre η₁ post) h₁ h₂ h₁' h₂']

theorem xcLE1_cancel'_assoc {a b c : Word s t} {m n : Obj B} (pre : Word s m) {ws wt : Word m n} (η₁ : ws.eval ≅ wt.eval)
    (η₂ : wt.eval ≅ ws.eval) (e : η₂ = η₁.symm) (post : Word n t)
    (h₁ : a.braids = (pre.comp (ws.comp post)).braids) (h₂ : (pre.comp (wt.comp post)).braids = b.braids)
    (h₁' : b.braids = (pre.comp (wt.comp post)).braids) (h₂' : (pre.comp (ws.comp post)).braids = c.braids) {Z : s.eval ⟶ t.eval} (R : c.eval ≅ Z) :
    rebrConj a b (ctxIso pre η₁ post) h₁ h₂ ≪≫ (rebrConj b c (ctxIso pre η₂ post) h₁' h₂' ≪≫ R) = rebr a c (h₁.trans h₂') ≪≫ R := by
  subst e; rw [← ctxIso_symm, ← Iso.trans_assoc, rebrConj_trans_self_symm (ctxIso pre η₁ post) h₁ h₂ h₁' h₂']

theorem xcLE1_cancel'_end {a b c : Word s t} {m n : Obj B} (pre : Word s m) {ws wt : Word m n} (η₁ : ws.eval ≅ wt.eval)
    (η₂ : wt.eval ≅ ws.eval) (e : η₂ = η₁.symm) (post : Word n t)
    (h₁ : a.braids = (pre.comp (ws.comp post)).braids) (h₂ : (pre.comp (wt.comp post)).braids = b.braids)
    (h₁' : b.braids = (pre.comp (wt.comp post)).braids) (h₂' : (pre.comp (ws.comp post)).braids = c.braids) :
    rebrConj a b (ctxIso pre η₁ post) h₁ h₂ ≪≫ rebrConj b c (ctxIso pre η₂ post) h₁' h₂' = rebr a c (h₁.trans h₂') := by
  subst e; rw [← ctxIso_symm, rebrConj_trans_self_symm (ctxIso pre η₁ post) h₁ h₂ h₁' h₂']

/-- A two-factor identity under a continuation. -/
theorem xcLE1_tr2_congr {X Y Y' Z W : s.eval ⟶ t.eval} {α₁ : X ≅ Y} {α₂ : Y ≅ Z} {β₁ : X ≅ Y'} {β₂ : Y' ≅ Z}
    (H : α₁ ≪≫ α₂ = β₁ ≪≫ β₂) (R : Z ≅ W) : α₁ ≪≫ (α₂ ≪≫ R) = β₁ ≪≫ (β₂ ≪≫ R) := by
  rw [← Iso.trans_assoc, H, Iso.trans_assoc]

/-- A one-to-two-factor identity under a continuation. -/
theorem xcLE1_tr12_congr {X Y' Z W : s.eval ⟶ t.eval} {α : X ≅ Z} {β₁ : X ≅ Y'} {β₂ : Y' ≅ Z}
    (H : α = β₁ ≪≫ β₂) (R : Z ≅ W) : α ≪≫ R = β₁ ≪≫ (β₂ ≪≫ R) := by
  rw [H, Iso.trans_assoc]

/-- A three-to-four-factor identity under a continuation. -/
theorem xcLE1_tr34_congr {X Y₁ Y₂ Z Y₁' Y₂' Y₃' W : s.eval ⟶ t.eval} {α₁ : X ≅ Y₁} {α₂ : Y₁ ≅ Y₂} {α₃ : Y₂ ≅ Z}
    {β₁ : X ≅ Y₁'} {β₂ : Y₁' ≅ Y₂'} {β₃ : Y₂' ≅ Y₃'} {β₄ : Y₃' ≅ Z}
    (H : α₁ ≪≫ α₂ ≪≫ α₃ = β₁ ≪≫ β₂ ≪≫ β₃ ≪≫ β₄) (R : Z ≅ W) :
    α₁ ≪≫ (α₂ ≪≫ (α₃ ≪≫ R)) = β₁ ≪≫ (β₂ ≪≫ (β₃ ≪≫ (β₄ ≪≫ R))) := by
  have e := congrArg (fun z => z ≪≫ R) H
  simpa only [Iso.trans_assoc] using e

end Chain

section ExchangeChain

variable {a m n m' n' b : Obj B} (pre : Word a m) {u u' : Word m n} (η : u.eval ≅ u'.eval) (mid : Word n m') {v v' : Word m' n'}
  (θ : v.eval ≅ v'.eval) (post : Word n' b)

/-- `rebrConj_exchange` under a right-nested continuation. -/
theorem xcLE1_exchange_assoc {A M' C : Word a b} (h₁ : A.braids = (exS1' pre u mid v post).braids)
    (k₂ : (exM pre u mid v' post).braids = M'.braids) (k₂' : M'.braids = (exS2' pre u mid v' post).braids)
    (h₂ : (exT2' pre u' mid v' post).braids = C.braids) {Z : a.eval ⟶ b.eval} (R : C.eval ≅ Z) :
    rebrConj A (exT1 pre u' mid v post) (ctxIso pre η (mid.comp (v.comp post))) (h₁.trans (braids_exW0_S1' pre u mid v post).symm) (id rfl) ≪≫
      (rebrConj (exT1 pre u' mid v post) C (ctxIso (pre.comp (u'.comp mid)) θ post) (braids_exT1_S2 pre u' mid v post)
        ((braids_exT2'_Wn pre u' mid v' post).symm.trans h₂) ≪≫ R) =
    rebrConj A M' (ctxIso (pre.comp (u.comp mid)) θ post) h₁ k₂ ≪≫
      (rebrConj M' C (ctxIso pre η (mid.comp (v'.comp post))) k₂' h₂ ≪≫ R) := by
  rw [← Iso.trans_assoc, rebrConj_exchange pre η mid θ post h₁ k₂ k₂' h₂, Iso.trans_assoc]

end ExchangeChain

section ExchangeFree

variable {a m n m' n' b : Obj B} (pre : Word a m) {u u' : Word m n} (η : u.eval ≅ u'.eval) (mid : Word n m') {v v' : Word m' n'}
  (θ : v.eval ≅ v'.eval) (post : Word n' b)

/-- `rebrConj_exchange` with the two atoms in any braid-equal contexts `p₁/q₁`, `p₂/q₂` and any stations, under a continuation:
one rewrite per exchange. -/
theorem xcLE1_exchange_free_assoc {A B C M' : Word a b} {p₁ : Word a m} {q₁ : Word n b} {p₂ : Word a m'} {q₂ : Word n' b}
    (hp₁ : p₁.braids = pre.braids) (hq₁ : q₁.braids = (mid.comp (v.comp post)).braids)
    (hp₂ : p₂.braids = (pre.comp (u'.comp mid)).braids) (hq₂ : q₂.braids = post.braids)
    (h₁ : A.braids = (p₁.comp (u.comp q₁)).braids) (h₂ : (p₁.comp (u'.comp q₁)).braids = B.braids)
    (h₁' : B.braids = (p₂.comp (v.comp q₂)).braids) (h₂' : (p₂.comp (v'.comp q₂)).braids = C.braids)
    (H₁ : A.braids = (exS1' pre u mid v post).braids) (k₂ : (exM pre u mid v' post).braids = M'.braids)
    (k₂' : M'.braids = (exS2' pre u mid v' post).braids) (H₂ : (exT2' pre u' mid v' post).braids = C.braids)
    {Z : a.eval ⟶ b.eval} (R : C.eval ≅ Z) :
    rebrConj A B (ctxIso p₁ η q₁) h₁ h₂ ≪≫ (rebrConj B C (ctxIso p₂ θ q₂) h₁' h₂' ≪≫ R) =
      rebrConj A M' (ctxIso (pre.comp (u.comp mid)) θ post) H₁ k₂ ≪≫
        (rebrConj M' C (ctxIso pre η (mid.comp (v'.comp post))) k₂' H₂ ≪≫ R) := by
  rw [rebrConj_ctx' η pre (mid.comp (v.comp post)) hp₁ hq₁, rebrConj_ctx' θ (pre.comp (u'.comp mid)) post hp₂ hq₂,
    xcLE1_mid_assoc (b' := exT1 pre u' mid v post) _ _ _ _ _ _ (id rfl) (braids_exT1_S2 pre u' mid v post),
    xcLE1_exchange_assoc pre η mid θ post H₁ k₂ k₂' H₂]

theorem xcLE1_exchange_free_end {A B C M' : Word a b} {p₁ : Word a m} {q₁ : Word n b} {p₂ : Word a m'} {q₂ : Word n' b}
    (hp₁ : p₁.braids = pre.braids) (hq₁ : q₁.braids = (mid.comp (v.comp post)).braids)
    (hp₂ : p₂.braids = (pre.comp (u'.comp mid)).braids) (hq₂ : q₂.braids = post.braids)
    (h₁ : A.braids = (p₁.comp (u.comp q₁)).braids) (h₂ : (p₁.comp (u'.comp q₁)).braids = B.braids)
    (h₁' : B.braids = (p₂.comp (v.comp q₂)).braids) (h₂' : (p₂.comp (v'.comp q₂)).braids = C.braids)
    (H₁ : A.braids = (exS1' pre u mid v post).braids) (k₂ : (exM pre u mid v' post).braids = M'.braids)
    (k₂' : M'.braids = (exS2' pre u mid v' post).braids) (H₂ : (exT2' pre u' mid v' post).braids = C.braids) :
    rebrConj A B (ctxIso p₁ η q₁) h₁ h₂ ≪≫ rebrConj B C (ctxIso p₂ θ q₂) h₁' h₂' =
      rebrConj A M' (ctxIso (pre.comp (u.comp mid)) θ post) H₁ k₂ ≪≫ rebrConj M' C (ctxIso pre η (mid.comp (v'.comp post))) k₂' H₂ := by
  rw [rebrConj_ctx' η pre (mid.comp (v.comp post)) hp₁ hq₁, rebrConj_ctx' θ (pre.comp (u'.comp mid)) post hp₂ hq₂,
    rebrConj_trans_rebrConj_mid (b' := exT1 pre u' mid v post) _ _ _ _ _ _ (id rfl) (braids_exT1_S2 pre u' mid v post),
    rebrConj_exchange pre η mid θ post H₁ k₂ k₂' H₂]

/-- The mirrored free exchange: `θ` (later segment) then `η` (earlier) in any braid-equal contexts, to `η` then `θ` in the
canonical contexts, under a continuation. -/
theorem xcLE1_exchange_free'_assoc {A B C : Word a b} {p₁ : Word a m'} {q₁ : Word n' b} {p₂ : Word a m} {q₂ : Word n b}
    (hp₁ : p₁.braids = (pre.comp (u.comp mid)).braids) (hq₁ : q₁.braids = post.braids)
    (hp₂ : p₂.braids = pre.braids) (hq₂ : q₂.braids = (mid.comp (v'.comp post)).braids)
    (h₁ : A.braids = (p₁.comp (v.comp q₁)).braids) (h₂ : (p₁.comp (v'.comp q₁)).braids = B.braids)
    (h₁' : B.braids = (p₂.comp (u.comp q₂)).braids) (h₂' : (p₂.comp (u'.comp q₂)).braids = C.braids)
    (H₁ : A.braids = (exS1' pre u mid v post).braids) (H₂ : (exT2' pre u' mid v' post).braids = C.braids)
    {Z : a.eval ⟶ b.eval} (R : C.eval ≅ Z) :
    rebrConj A B (ctxIso p₁ θ q₁) h₁ h₂ ≪≫ (rebrConj B C (ctxIso p₂ η q₂) h₁' h₂' ≪≫ R) =
      rebrConj A (exT1 pre u' mid v post) (ctxIso pre η (mid.comp (v.comp post))) (H₁.trans (braids_exW0_S1' pre u mid v post).symm) (id rfl) ≪≫
        (rebrConj (exT1 pre u' mid v post) C (ctxIso (pre.comp (u'.comp mid)) θ post) (braids_exT1_S2 pre u' mid v post)
          ((braids_exT2'_Wn pre u' mid v' post).symm.trans H₂) ≪≫ R) := by
  rw [rebrConj_ctx' θ (pre.comp (u.comp mid)) post hp₁ hq₁, rebrConj_ctx' η pre (mid.comp (v'.comp post)) hp₂ hq₂,
    xcLE1_mid_assoc (b' := exM pre u mid v' post) _ _ _ _ _ _ (id rfl) (braids_exM_S2' pre u mid v' post),
    ← xcLE1_exchange_assoc pre η mid θ post H₁ (id rfl) (braids_exM_S2' pre u mid v' post) H₂]

theorem xcLE1_exchange_free'_end {A B C : Word a b} {p₁ : Word a m'} {q₁ : Word n' b} {p₂ : Word a m} {q₂ : Word n b}
    (hp₁ : p₁.braids = (pre.comp (u.comp mid)).braids) (hq₁ : q₁.braids = post.braids)
    (hp₂ : p₂.braids = pre.braids) (hq₂ : q₂.braids = (mid.comp (v'.comp post)).braids)
    (h₁ : A.braids = (p₁.comp (v.comp q₁)).braids) (h₂ : (p₁.comp (v'.comp q₁)).braids = B.braids)
    (h₁' : B.braids = (p₂.comp (u.comp q₂)).braids) (h₂' : (p₂.comp (u'.comp q₂)).braids = C.braids)
    (H₁ : A.braids = (exS1' pre u mid v post).braids) (H₂ : (exT2' pre u' mid v' post).braids = C.braids) :
    rebrConj A B (ctxIso p₁ θ q₁) h₁ h₂ ≪≫ rebrConj B C (ctxIso p₂ η q₂) h₁' h₂' =
      rebrConj A (exT1 pre u' mid v post) (ctxIso pre η (mid.comp (v.comp post))) (H₁.trans (braids_exW0_S1' pre u mid v post).symm) (id rfl) ≪≫
        rebrConj (exT1 pre u' mid v post) C (ctxIso (pre.comp (u'.comp mid)) θ post) (braids_exT1_S2 pre u' mid v post)
          ((braids_exT2'_Wn pre u' mid v' post).symm.trans H₂) := by
  rw [rebrConj_ctx' θ (pre.comp (u.comp mid)) post hp₁ hq₁, rebrConj_ctx' η pre (mid.comp (v'.comp post)) hp₂ hq₂,
    rebrConj_trans_rebrConj_mid (b' := exM pre u mid v' post) _ _ _ _ _ _ (id rfl) (braids_exM_S2' pre u mid v' post),
    ← rebrConj_exchange pre η mid θ post H₁ (id rfl) (braids_exM_S2' pre u mid v' post) H₂]

end ExchangeFree

/-- A transport identity between two cells, moved to any braid-equal stations. -/
theorem xcLE1_restation {s t : Obj B} {X₀ Y₀ x y : Word s t} {w₁ w₂ v₁ v₂ : Word s t} {θ₁ : w₁.eval ≅ w₂.eval} {θ₂ : v₁.eval ≅ v₂.eval}
    {p₁ : X₀.braids = w₁.braids} {q₁ : w₂.braids = Y₀.braids} {p₂ : X₀.braids = v₁.braids} {q₂ : v₂.braids = Y₀.braids}
    (e : rebrConj X₀ Y₀ θ₁ p₁ q₁ = rebrConj X₀ Y₀ θ₂ p₂ q₂) (hx : x.braids = X₀.braids) (hy : Y₀.braids = y.braids) :
    rebrConj x y θ₁ (hx.trans p₁) (q₁.trans hy) = rebrConj x y θ₂ (hx.trans p₂) (q₂.trans hy) := by
  rw [← rebrConj_conj θ₁ p₁ q₁ hx hy, e, rebrConj_conj]

section Depth2

variable {m n : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval)

/-- (C8) under two left whiskers: `(η ⊗ U_R) ⊗ U_Q` inside `U_{P₁} ⊗ (U_{P₂} ⊗ _)` is `η ⊗ U_{R ⊗ Q}` across the whiskered associator. -/
theorem xcLE1_tl2_tr_tr (P₁ P₂ R Q : Obj B) {a b : Obj B} (A : Word a (P₁.tensor (P₂.tensor ((m.tensor R).tensor Q))))
    (D' : Word (P₁.tensor (P₂.tensor (n.tensor (R.tensor Q)))) b) {x y : Word a b}
    (h₁ : x.braids = (A.comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR (Word.whiskerR ws R) Q))).comp
      ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.assoc n R Q))).comp D'))).braids)
    (h₂ : (A.comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR (Word.whiskerR wt R) Q))).comp
      ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.assoc n R Q))).comp D'))).braids = y.braids)
    (h₁' : x.braids = ((A.comp (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.assoc m R Q)))).comp
      ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR ws (R.tensor Q)))).comp D')).braids)
    (h₂' : ((A.comp (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.assoc m R Q)))).comp
      ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR wt (R.tensor Q)))).comp D')).braids = y.braids) :
    rebrConj x y (ctxIso A (tlW P₁ (tlW P₂ (trW (trW η R) Q))) ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.assoc n R Q))).comp D')) h₁ h₂ =
      rebrConj x y (ctxIso (A.comp (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.assoc m R Q)))) (tlW P₁ (tlW P₂ (trW η (R.tensor Q)))) D') h₁' h₂' := by
  have h := rebrConj_tr_tr_assoc η R Q (Word.id ((m.tensor R).tensor Q)) (Word.id (n.tensor (R.tensor Q)))
    (x := (Word.id ((m.tensor R).tensor Q)).comp ((Word.whiskerR (Word.whiskerR ws R) Q).comp ((Word.assoc n R Q).comp (Word.id (n.tensor (R.tensor Q))))))
    (y := (Word.id ((m.tensor R).tensor Q)).comp ((Word.whiskerR (Word.whiskerR wt R) Q).comp ((Word.assoc n R Q).comp (Word.id (n.tensor (R.tensor Q)))))) (id rfl) (id rfl)
  have h' := congrArg (fun e => ctxIso A (tlW P₁ (tlW P₂ e)) D') h
  simp only [rebrConj_tlW, tlW_ctx_eq, ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest] at h'
  rw [rebrConj_ctx' (tlW P₁ (tlW P₂ (trW (trW η R) Q))) (A.comp (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.id ((m.tensor R).tensor Q)))))
      ((Word.whiskerL P₁ (Word.whiskerL P₂ ((Word.assoc n R Q).comp (Word.id (n.tensor (R.tensor Q)))))).comp D')
      (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil])
      (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]),
    rebrConj_ctx' (tlW P₁ (tlW P₂ (trW η (R.tensor Q)))) (A.comp (Word.whiskerL P₁ (Word.whiskerL P₂ ((Word.id ((m.tensor R).tensor Q)).comp (Word.assoc m R Q)))))
      ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.id (n.tensor (R.tensor Q))))).comp D')
      (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil])
      (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil])]
  refine xcLE1_restation h' (h₁.trans ?_) (Eq.trans ?_ h₂)
  all_goals simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]

/-- (C7) under two left whiskers: `(U_P ⊗ η) ⊗ U_Q` inside `U_{P₁} ⊗ (U_{P₂} ⊗ _)` is `U_P ⊗ (η ⊗ U_Q)` across the whiskered associator. -/
theorem xcLE1_tl2_tl_tr (P₁ P₂ P Q : Obj B) {a b : Obj B} (A : Word a (P₁.tensor (P₂.tensor ((P.tensor m).tensor Q)))) (D' : Word (P₁.tensor (P₂.tensor (P.tensor (n.tensor Q)))) b) {x y : Word a b}
    (h₁ : x.braids = (A.comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR (Word.whiskerL P ws) Q))).comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.assoc P n Q))).comp D'))).braids)
    (h₂ : (A.comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR (Word.whiskerL P wt) Q))).comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.assoc P n Q))).comp D'))).braids = y.braids)
    (h₁' : x.braids = ((A.comp (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.assoc P m Q)))).comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P (Word.whiskerR ws Q)))).comp D')).braids)
    (h₂' : ((A.comp (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.assoc P m Q)))).comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P (Word.whiskerR wt Q)))).comp D')).braids = y.braids) :
    rebrConj x y (ctxIso A (tlW P₁ (tlW P₂ (trW (tlW P η) Q))) ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.assoc P n Q))).comp D')) h₁ h₂ =
      rebrConj x y (ctxIso (A.comp (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.assoc P m Q)))) (tlW P₁ (tlW P₂ (tlW P (trW η Q)))) D') h₁' h₂' := by
  have h := rebrConj_tl_tr_swap η P Q (Word.id ((P.tensor m).tensor Q)) (Word.id (P.tensor (n.tensor Q)))
    (x := (Word.id ((P.tensor m).tensor Q)).comp ((Word.whiskerR (Word.whiskerL P ws) Q).comp ((Word.assoc P n Q).comp (Word.id (P.tensor (n.tensor Q))))))
    (y := (Word.id ((P.tensor m).tensor Q)).comp ((Word.whiskerR (Word.whiskerL P wt) Q).comp ((Word.assoc P n Q).comp (Word.id (P.tensor (n.tensor Q)))))) (id rfl) (id rfl)
  have h' := congrArg (fun e => ctxIso A (tlW P₁ (tlW P₂ (e))) D') h
  simp only [rebrConj_tlW, tlW_ctx_eq, ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest] at h'
  rw [rebrConj_ctx' (tlW P₁ (tlW P₂ (trW (tlW P η) Q))) (A.comp (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.id ((P.tensor m).tensor Q))))) ((Word.whiskerL P₁ (Word.whiskerL P₂ ((Word.assoc P n Q).comp (Word.id (P.tensor (n.tensor Q)))))).comp D')
      (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]),
    rebrConj_ctx' (tlW P₁ (tlW P₂ (tlW P (trW η Q)))) (A.comp (Word.whiskerL P₁ (Word.whiskerL P₂ ((Word.id ((P.tensor m).tensor Q)).comp (Word.assoc P m Q))))) ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.id (P.tensor (n.tensor Q))))).comp D')
      (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil])]
  refine xcLE1_restation h' (h₁.trans ?_) (Eq.trans ?_ h₂)
  all_goals simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]

/-- (C9) under 1 left whisker(s): `U_{P ⊗ P'} ⊗ η` inside the tower is `U_P ⊗ (U_P' ⊗ η)` across the whiskered associator. -/
theorem xcLE1_tl1_tl_tl (P₁ P P' : Obj B) {a b : Obj B} (A : Word a (P₁.tensor ((P.tensor P').tensor m))) (D' : Word (P₁.tensor (P.tensor (P'.tensor n))) b) {x y : Word a b}
    (h₁ : x.braids = (A.comp ((Word.whiskerL P₁ (Word.whiskerL (P.tensor P') ws)).comp ((Word.whiskerL P₁ (Word.assoc P P' n)).comp D'))).braids)
    (h₂ : (A.comp ((Word.whiskerL P₁ (Word.whiskerL (P.tensor P') wt)).comp ((Word.whiskerL P₁ (Word.assoc P P' n)).comp D'))).braids = y.braids)
    (h₁' : x.braids = ((A.comp (Word.whiskerL P₁ (Word.assoc P P' m))).comp ((Word.whiskerL P₁ (Word.whiskerL P (Word.whiskerL P' ws))).comp D')).braids)
    (h₂' : ((A.comp (Word.whiskerL P₁ (Word.assoc P P' m))).comp ((Word.whiskerL P₁ (Word.whiskerL P (Word.whiskerL P' wt))).comp D')).braids = y.braids) :
    rebrConj x y (ctxIso A (tlW P₁ (tlW (P.tensor P') η)) ((Word.whiskerL P₁ (Word.assoc P P' n)).comp D')) h₁ h₂ =
      rebrConj x y (ctxIso (A.comp (Word.whiskerL P₁ (Word.assoc P P' m))) (tlW P₁ (tlW P (tlW P' η))) D') h₁' h₂' := by
  have h := rebrConj_tl_tl_assoc η P P' (Word.id ((P.tensor P').tensor m)) (Word.id (P.tensor (P'.tensor n)))
    (x := (Word.id ((P.tensor P').tensor m)).comp ((Word.whiskerL (P.tensor P') ws).comp ((Word.assoc P P' n).comp (Word.id (P.tensor (P'.tensor n))))))
    (y := (Word.id ((P.tensor P').tensor m)).comp ((Word.whiskerL (P.tensor P') wt).comp ((Word.assoc P P' n).comp (Word.id (P.tensor (P'.tensor n)))))) (id rfl) (id rfl)
  have h' := congrArg (fun e => ctxIso A (tlW P₁ (e)) D') h
  simp only [rebrConj_tlW, tlW_ctx_eq, ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest] at h'
  rw [rebrConj_ctx' (tlW P₁ (tlW (P.tensor P') η)) (A.comp (Word.whiskerL P₁ (Word.id ((P.tensor P').tensor m)))) ((Word.whiskerL P₁ ((Word.assoc P P' n).comp (Word.id (P.tensor (P'.tensor n))))).comp D')
      (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]),
    rebrConj_ctx' (tlW P₁ (tlW P (tlW P' η))) (A.comp (Word.whiskerL P₁ ((Word.id ((P.tensor P').tensor m)).comp (Word.assoc P P' m)))) ((Word.whiskerL P₁ (Word.id (P.tensor (P'.tensor n)))).comp D')
      (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil])]
  refine xcLE1_restation h' (h₁.trans ?_) (Eq.trans ?_ h₂)
  all_goals simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]

/-- (C9) under 2 left whisker(s): `U_{P ⊗ P'} ⊗ η` inside the tower is `U_P ⊗ (U_P' ⊗ η)` across the whiskered associator. -/
theorem xcLE1_tl2_tl_tl (P₁ P₂ P P' : Obj B) {a b : Obj B} (A : Word a (P₁.tensor (P₂.tensor ((P.tensor P').tensor m)))) (D' : Word (P₁.tensor (P₂.tensor (P.tensor (P'.tensor n)))) b) {x y : Word a b}
    (h₁ : x.braids = (A.comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL (P.tensor P') ws))).comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.assoc P P' n))).comp D'))).braids)
    (h₂ : (A.comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL (P.tensor P') wt))).comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.assoc P P' n))).comp D'))).braids = y.braids)
    (h₁' : x.braids = ((A.comp (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.assoc P P' m)))).comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P (Word.whiskerL P' ws)))).comp D')).braids)
    (h₂' : ((A.comp (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.assoc P P' m)))).comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P (Word.whiskerL P' wt)))).comp D')).braids = y.braids) :
    rebrConj x y (ctxIso A (tlW P₁ (tlW P₂ (tlW (P.tensor P') η))) ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.assoc P P' n))).comp D')) h₁ h₂ =
      rebrConj x y (ctxIso (A.comp (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.assoc P P' m)))) (tlW P₁ (tlW P₂ (tlW P (tlW P' η)))) D') h₁' h₂' := by
  have h := rebrConj_tl_tl_assoc η P P' (Word.id ((P.tensor P').tensor m)) (Word.id (P.tensor (P'.tensor n)))
    (x := (Word.id ((P.tensor P').tensor m)).comp ((Word.whiskerL (P.tensor P') ws).comp ((Word.assoc P P' n).comp (Word.id (P.tensor (P'.tensor n))))))
    (y := (Word.id ((P.tensor P').tensor m)).comp ((Word.whiskerL (P.tensor P') wt).comp ((Word.assoc P P' n).comp (Word.id (P.tensor (P'.tensor n)))))) (id rfl) (id rfl)
  have h' := congrArg (fun e => ctxIso A (tlW P₁ (tlW P₂ (e))) D') h
  simp only [rebrConj_tlW, tlW_ctx_eq, ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest] at h'
  rw [rebrConj_ctx' (tlW P₁ (tlW P₂ (tlW (P.tensor P') η))) (A.comp (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.id ((P.tensor P').tensor m))))) ((Word.whiskerL P₁ (Word.whiskerL P₂ ((Word.assoc P P' n).comp (Word.id (P.tensor (P'.tensor n)))))).comp D')
      (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]),
    rebrConj_ctx' (tlW P₁ (tlW P₂ (tlW P (tlW P' η)))) (A.comp (Word.whiskerL P₁ (Word.whiskerL P₂ ((Word.id ((P.tensor P').tensor m)).comp (Word.assoc P P' m))))) ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.id (P.tensor (P'.tensor n))))).comp D')
      (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil])]
  refine xcLE1_restation h' (h₁.trans ?_) (Eq.trans ?_ h₂)
  all_goals simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]

/-- (C9) under 3 left whisker(s): `U_{P ⊗ P'} ⊗ η` inside the tower is `U_P ⊗ (U_P' ⊗ η)` across the whiskered associator. -/
theorem xcLE1_tl3_tl_tl (P₁ P₂ P₃ P P' : Obj B) {a b : Obj B} (A : Word a (P₁.tensor (P₂.tensor (P₃.tensor ((P.tensor P').tensor m))))) (D' : Word (P₁.tensor (P₂.tensor (P₃.tensor (P.tensor (P'.tensor n))))) b) {x y : Word a b}
    (h₁ : x.braids = (A.comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ (Word.whiskerL (P.tensor P') ws)))).comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ (Word.assoc P P' n)))).comp D'))).braids)
    (h₂ : (A.comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ (Word.whiskerL (P.tensor P') wt)))).comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ (Word.assoc P P' n)))).comp D'))).braids = y.braids)
    (h₁' : x.braids = ((A.comp (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ (Word.assoc P P' m))))).comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ (Word.whiskerL P (Word.whiskerL P' ws))))).comp D')).braids)
    (h₂' : ((A.comp (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ (Word.assoc P P' m))))).comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ (Word.whiskerL P (Word.whiskerL P' wt))))).comp D')).braids = y.braids) :
    rebrConj x y (ctxIso A (tlW P₁ (tlW P₂ (tlW P₃ (tlW (P.tensor P') η)))) ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ (Word.assoc P P' n)))).comp D')) h₁ h₂ =
      rebrConj x y (ctxIso (A.comp (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ (Word.assoc P P' m))))) (tlW P₁ (tlW P₂ (tlW P₃ (tlW P (tlW P' η))))) D') h₁' h₂' := by
  have h := rebrConj_tl_tl_assoc η P P' (Word.id ((P.tensor P').tensor m)) (Word.id (P.tensor (P'.tensor n)))
    (x := (Word.id ((P.tensor P').tensor m)).comp ((Word.whiskerL (P.tensor P') ws).comp ((Word.assoc P P' n).comp (Word.id (P.tensor (P'.tensor n))))))
    (y := (Word.id ((P.tensor P').tensor m)).comp ((Word.whiskerL (P.tensor P') wt).comp ((Word.assoc P P' n).comp (Word.id (P.tensor (P'.tensor n)))))) (id rfl) (id rfl)
  have h' := congrArg (fun e => ctxIso A (tlW P₁ (tlW P₂ (tlW P₃ (e)))) D') h
  simp only [rebrConj_tlW, tlW_ctx_eq, ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest] at h'
  rw [rebrConj_ctx' (tlW P₁ (tlW P₂ (tlW P₃ (tlW (P.tensor P') η)))) (A.comp (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ (Word.id ((P.tensor P').tensor m)))))) ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ ((Word.assoc P P' n).comp (Word.id (P.tensor (P'.tensor n))))))).comp D')
      (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]),
    rebrConj_ctx' (tlW P₁ (tlW P₂ (tlW P₃ (tlW P (tlW P' η))))) (A.comp (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ ((Word.id ((P.tensor P').tensor m)).comp (Word.assoc P P' m)))))) ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ (Word.id (P.tensor (P'.tensor n)))))).comp D')
      (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil])]
  refine xcLE1_restation h' (h₁.trans ?_) (Eq.trans ?_ h₂)
  all_goals simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]

end Depth2

end TwoDualizableData
end Cattrace
