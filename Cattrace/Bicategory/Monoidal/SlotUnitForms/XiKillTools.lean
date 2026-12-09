import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiNormalForm
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiYangBaxter
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiYangBaxterZam
import Cattrace.Bicategory.Monoidal.SlotGenericCellsGamma1

/-!
# Kill tools: the interchange/kill bridges and the whisker-nest law `U_P ⊗ (U_{P'} ⊗ η) = U_{P⊗P'} ⊗ η`

Generic tools for the Ξ cores (G1, workers of `XiCoreL_A` and `XiCoreL_C`), gathered for the group.

* **The right-slot interchange laws** (twins of `icW_comp_left_rebrConj`, `icW_natural_left_rebrConj`, `icW_id_left_eq_rebr` of
  `XiNormalForm`, from `blockInterchange_comp_right`, `blockInterchange_natural_right`, `blockInterchange_id_right`), and
  **the right-slot kill bridge** `ic_kill_right`: `icW' u v₁` then the kill `η : v₁ ⊙ v₂ ≅ U_t` after `u ▷ t` equals `icW u v₂`
  then the kill before `u ▷ t` (the twin of a36fb's `l2a_ic_kill`, `NbBetaL2a/Bridge.lean`, for a moving letter in the right slot).
* **The left-slot kill bridge at a braid-free kill** `ic_kill_free` (aa36163, `XiCoreL_C`): `l2a_ic_kill` with the kill target
  `Word.id s` generalized to any braid-free word `w`.
* **The whisker-nest law** `rebrConj_tl_tl_assoc`: `U_P ⊗ (U_{P'} ⊗ η)` in a context is `U_{P ⊗ P'} ⊗ η` in the context moved across
  the associator (the twin of `rebrConj_tr_tr_assoc` of `MergeAssocStacked`; the naturality `assocNat_natural` of the associator
  at `(U_P, U_{P'}, η)` with the unit constraint `tensorIdLeft_natural`, as the `Cell.assocNatR` bookkeeping).

**Sorries.** None here; `#print axioms` shows `sorryAx` inherited through `rebr` (`Cell.eval_unique`, the Words coherence node).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section InterchangeRightWords

variable {B : Type u} {a b s s' t t' t'' : Obj B} (pre : Word a (s.tensor t)) (u : Word s s') (v₁ : Word t t') (v₂ : Word t' t'')
  (post : Word (s'.tensor t'') b)

/-- The words around the two pieces of the interchange at a composite right block. -/
abbrev icSrcR₁ : Word a b := (pre.comp (Word.whiskerL s v₁)).comp ((icSrc u v₂).comp post)
abbrev icTgtR₁ : Word a b := (pre.comp (Word.whiskerL s v₁)).comp ((icTgt u v₂).comp post)
abbrev icSrcR₂ : Word a b := pre.comp ((icSrc u v₁).comp ((Word.whiskerL s' v₂).comp post))
abbrev icTgtR₂ : Word a b := pre.comp ((icTgt u v₁).comp ((Word.whiskerL s' v₂).comp post))

theorem braids_icSrcR₁ : (pre.comp ((icSrc u (v₁.comp v₂)).comp post)).braids = (icSrcR₁ pre u v₁ v₂ post).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc]
theorem braids_icTgtR₁ : (icTgtR₁ pre u v₁ v₂ post).braids = (icSrcR₂ pre u v₁ v₂ post).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc]
theorem braids_icTgtR₂ : (icTgtR₂ pre u v₁ v₂ post).braids = (pre.comp ((icTgt u (v₁.comp v₂)).comp post)).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc]

end InterchangeRightWords

section InterchangeRightWords2

variable {B : Type u} {a b s s' t t' : Obj B} (pre : Word a (s.tensor t)) (u : Word s s') (post : Word (s'.tensor t') b)

theorem braids_natR_src (v : Word t t') :
    (pre.comp ((icSrc u v).comp post)).braids = (pre.comp ((Word.whiskerL s v).comp ((Word.whiskerR u t').comp post))).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc]
theorem braids_natR_tgt (v : Word t t') :
    (pre.comp ((icTgt u v).comp post)).braids = ((pre.comp (Word.whiskerR u t)).comp ((Word.whiskerL s' v).comp post)).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc]

end InterchangeRightWords2

theorem braids_icW'_id {B : Type u} {s s' : Obj B} (u : Word s s') (t : Obj B) :
    (icSrc u (Word.id t)).braids = (icTgt u (Word.id t)).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_nil, List.nil_append]

section InterchangeRight

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- **The unit law of the interchange, identity in the right block**: `icW' u U_t` is bookkeeping (`blockInterchange_id_right`). -/
theorem icW'_id_right_eq_rebr {s s' : Obj B} (u : Word s s') (t : Obj B) :
    icW' u (Word.id t) = rebr (icSrc u (Word.id t)) (icTgt u (Word.id t)) (braids_icW'_id u t) := by
  rw [rebr_eq_cell (Cell.trans (Cell.compR (Cell.whiskerLId s t) (Word.whiskerR u t)) (Cell.trans (Cell.idComp (Word.whiskerR u t))
    (Cell.trans (Cell.symm (Cell.compId (Word.whiskerR u t))) (Cell.compL (Word.whiskerR u t) (Cell.symm (Cell.whiskerLId s' t))))))
    (braids_icW'_id u t)]
  show blockInterchange u.eval (𝟙 t.eval) = _
  rw [blockInterchange_id_right]
  ext
  simp only [unitSwapIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  rfl

section CompRight

variable {a b s s' t t' t'' : Obj B} (pre : Word a (s.tensor t)) (u : Word s s') (v₁ : Word t t') (v₂ : Word t' t'')
  (post : Word (s'.tensor t'') b)

/-- **The interchange at a composite right block is the two interchanges in their contexts** (`blockInterchange_comp_right`; the
tensorators `tensorLeftComp` are `Cell.whiskerLComp`, hence bookkeeping). -/
theorem icW'_comp_right_rebrConj {A M C : Word a b} (h₁ : A.braids = (pre.comp ((icSrc u (v₁.comp v₂)).comp post)).braids)
    (h₂ : (pre.comp ((icTgt u (v₁.comp v₂)).comp post)).braids = C.braids)
    (k₂ : (icTgtR₁ pre u v₁ v₂ post).braids = M.braids) (k₃ : M.braids = (icSrcR₂ pre u v₁ v₂ post).braids) :
    rebrConj A C (ctxIso pre (icW' u (v₁.comp v₂)) post) h₁ h₂ =
      rebrConj A M (ctxIso (pre.comp (Word.whiskerL s v₁)) (icW' u v₂) post) (h₁.trans (braids_icSrcR₁ pre u v₁ v₂ post)) k₂ ≪≫
        rebrConj M C (ctxIso pre (icW' u v₁) ((Word.whiskerL s' v₂).comp post)) k₃ ((braids_icTgtR₂ pre u v₁ v₂ post).trans h₂) := by
  ext
  simp only [Iso.trans_hom, rebrConj_hom, Category.assoc]
  rw [rebr_hom_trans_assoc, ← rebr_hom_trans_assoc A _ _ h₁ (braids_icSrcR₁ pre u v₁ v₂ post),
    ← rebr_hom_trans _ _ _ (braids_icTgtR₂ pre u v₁ v₂ post) h₂]
  rw [cancel_epi]
  erw [rebr_eq_cell (Cell.trans (Cell.compL pre (Cell.compR (Cell.compR (Cell.symm (Cell.whiskerLComp s v₁ v₂)) (Word.whiskerR u t'')) post))
      (Cell.trans (Cell.compL pre (Cell.compR (Cell.compAssoc (Word.whiskerL s v₁) (Word.whiskerL s v₂) (Word.whiskerR u t'')) post))
      (Cell.trans (Cell.compL pre (Cell.compAssoc (Word.whiskerL s v₁) ((Word.whiskerL s v₂).comp (Word.whiskerR u t'')) post))
      (Cell.symm (Cell.compAssoc pre (Word.whiskerL s v₁) (((Word.whiskerL s v₂).comp (Word.whiskerR u t'')).comp post)))))) _,
    rebr_eq_cell (Cell.trans (Cell.compAssoc pre (Word.whiskerL s v₁) (((Word.whiskerR u t').comp (Word.whiskerL s' v₂)).comp post))
      (Cell.trans (Cell.compL pre (Cell.compL (Word.whiskerL s v₁) (Cell.compAssoc (Word.whiskerR u t') (Word.whiskerL s' v₂) post)))
      (Cell.compL pre (Cell.symm (Cell.compAssoc (Word.whiskerL s v₁) (Word.whiskerR u t') ((Word.whiskerL s' v₂).comp post)))))) _,
    rebr_eq_cell (Cell.trans (Cell.compL pre (Cell.symm (Cell.compAssoc ((Word.whiskerR u t).comp (Word.whiskerL s' v₁)) (Word.whiskerL s' v₂) post)))
      (Cell.trans (Cell.compL pre (Cell.compR (Cell.compAssoc (Word.whiskerR u t) (Word.whiskerL s' v₁) (Word.whiskerL s' v₂)) post))
      (Cell.compL pre (Cell.compR (Cell.compL (Word.whiskerR u t) (Cell.whiskerLComp s' v₁ v₂)) post)))) _]
  simp only [Cell.eval, ctxIso, icW', Word.eval, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc]
  rw [blockInterchange_comp_right]
  dsimp only [squarePaste, Iso.trans, Iso.symm, whiskerLeftIso, whiskerRightIso]
  bicategory

end CompRight

section NaturalRight

variable {a b s s' t t' : Obj B} (pre : Word a (s.tensor t)) (u : Word s s') {v v' : Word t t'} (η : v.eval ≅ v'.eval)
  (post : Word (s'.tensor t') b)

/-- The hom form of the naturality of the interchange in its right block, on the raw cells. -/
theorem icW'_natural_right_hom :
    (tlIso s.eval η).hom ▷ (u.eval ⊗ₘ 𝟙 t'.eval) ≫ (blockInterchange u.eval v'.eval).hom =
      (blockInterchange u.eval v.eval).hom ≫ (u.eval ⊗ₘ 𝟙 t.eval) ◁ (tlIso s'.eval η).hom :=
  blockInterchange_natural_right u.eval η.hom

/-- **The interchange is natural in its right block, in context**: a cell `η` on the right block after the interchange is the
cell before it (`blockInterchange_natural_right`). -/
theorem icW'_natural_right_rebrConj {A M M' C : Word a b} (h₁ : A.braids = (pre.comp ((icSrc u v).comp post)).braids)
    (h₂ : (pre.comp ((icTgt u v).comp post)).braids = M.braids)
    (h₃ : M.braids = ((pre.comp (Word.whiskerR u t)).comp ((Word.whiskerL s' v).comp post)).braids)
    (h₄ : ((pre.comp (Word.whiskerR u t)).comp ((Word.whiskerL s' v').comp post)).braids = C.braids)
    (k₂ : (pre.comp ((Word.whiskerL s v').comp ((Word.whiskerR u t').comp post))).braids = M'.braids)
    (k₃ : M'.braids = (pre.comp ((icSrc u v').comp post)).braids) :
    rebrConj A M (ctxIso pre (icW' u v) post) h₁ h₂ ≪≫
        rebrConj M C (ctxIso (pre.comp (Word.whiskerR u t)) (tlW s' η) post) h₃ h₄ =
      rebrConj A M' (ctxIso pre (tlW s η) ((Word.whiskerR u t').comp post)) (h₁.trans (braids_natR_src pre u post v)) k₂ ≪≫
        rebrConj M' C (ctxIso pre (icW' u v') post) k₃ ((braids_natR_tgt pre u post v').trans h₄) := by
  ext
  simp only [Iso.trans_hom, rebrConj_hom, Category.assoc]
  rw [rebr_hom_trans_assoc, rebr_hom_trans_assoc, ← rebr_hom_trans_assoc A _ _ h₁ (braids_natR_src pre u post v),
    ← rebr_hom_trans _ _ _ (braids_natR_tgt pre u post v') h₄]
  rw [cancel_epi]
  erw [rebr_eq_cell (Cell.trans (Cell.compL pre (Cell.compAssoc (Word.whiskerR u t) (Word.whiskerL s' v) post))
      (Cell.symm (Cell.compAssoc pre (Word.whiskerR u t) ((Word.whiskerL s' v).comp post)))) _,
    rebr_eq_cell (Cell.compL pre (Cell.compAssoc (Word.whiskerL s v) (Word.whiskerR u t') post)) _,
    rebr_eq_cell (Cell.compL pre (Cell.symm (Cell.compAssoc (Word.whiskerL s v') (Word.whiskerR u t') post))) _,
    rebr_eq_cell (Cell.trans (Cell.compL pre (Cell.compAssoc (Word.whiskerR u t) (Word.whiskerL s' v') post))
      (Cell.symm (Cell.compAssoc pre (Word.whiskerR u t) ((Word.whiskerL s' v').comp post)))) _]
  simp only [Cell.eval, ctxIso, icW', tlW, Word.eval, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc]
  dsimp only [Iso.trans, Iso.symm, whiskerLeftIso, whiskerRightIso]
  calc _ = pre.eval ◁ (((blockInterchange u.eval v.eval).hom ≫ (u.eval ⊗ₘ 𝟙 t.eval) ◁ (tlIso s'.eval η).hom) ▷ post.eval) ≫
          pre.eval ◁ (α_ (u.eval ⊗ₘ 𝟙 t.eval) (𝟙 s'.eval ⊗ₘ v'.eval) post.eval).hom ≫
          (α_ pre.eval (u.eval ⊗ₘ 𝟙 t.eval) ((𝟙 s'.eval ⊗ₘ v'.eval) ≫ post.eval)).inv ≫
          (rebr ((pre.comp (Word.whiskerR u t)).comp ((Word.whiskerL s' v').comp post)) C h₄).hom := by
        bicategory
    _ = _ := by
        rw [← icW'_natural_right_hom]
        bicategory

end NaturalRight

end InterchangeRight

section BridgeRightWords

variable {B : Type u} {a b s s' t t' : Obj B} (pre : Word a (s.tensor t)) (u : Word s s') (v₁ : Word t t') (v₂ : Word t' t)
  (post : Word (s'.tensor t) b)

theorem kill_right_br₁ : (pre.comp ((icSrc u v₁).comp ((Word.whiskerL s' v₂).comp post))).braids =
    ((pre.comp (Word.whiskerL s v₁)).comp ((icTgt u v₂).comp post)).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]
theorem kill_right_br₂ : (icSrcR₁ pre u v₁ v₂ post).braids =
    (pre.comp ((Word.whiskerL s (v₁.comp v₂)).comp ((Word.whiskerR u t).comp post))).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]
theorem kill_right_br₃ : (pre.comp ((Word.whiskerL s (Word.id t)).comp ((Word.whiskerR u t).comp post))).braids =
    ((pre.comp (Word.whiskerR u t)).comp ((Word.whiskerL s' (Word.id t)).comp post)).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]

end BridgeRightWords

section BridgeRight

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]
variable {a b s s' t t' : Obj B} (pre : Word a (s.tensor t)) (u : Word s s') (v₁ : Word t t') (v₂ : Word t' t)
  (post : Word (s'.tensor t) b)

/-- **The interchange/kill bridge, right slot**: moving the right block `v₁` past `u` (`icW' u v₁`) and then killing
`v₁ ⊙ v₂` after `u ▷ t` equals moving `v₂` back past `u` (`icW u v₂`) and killing `v₁ ⊙ v₂` before `u ▷ t`
(`icW'_comp_right_rebrConj`, `icW'_natural_right_rebrConj`, `icW'_id_right_eq_rebr`; the twin of `l2a_ic_kill` for the right slot). -/
theorem ic_kill_right (η : (v₁.comp v₂).eval ≅ (Word.id t).eval) {A M C : Word a b}
    (h₁ : A.braids = (pre.comp ((icSrc u v₁).comp ((Word.whiskerL s' v₂).comp post))).braids)
    (k₁ : (pre.comp ((icTgt u v₁).comp ((Word.whiskerL s' v₂).comp post))).braids = M.braids)
    (k₂ : M.braids = ((pre.comp (Word.whiskerR u t)).comp ((Word.whiskerL s' (v₁.comp v₂)).comp post)).braids)
    (h₂ : ((pre.comp (Word.whiskerR u t)).comp ((Word.whiskerL s' (Word.id t)).comp post)).braids = C.braids) :
    rebrConj A M (ctxIso pre (icW' u v₁) ((Word.whiskerL s' v₂).comp post)) h₁ k₁ ≪≫
      rebrConj M C (ctxIso (pre.comp (Word.whiskerR u t)) (tlW s' η) post) k₂ h₂ =
    rebrConj A (icSrcR₁ pre u v₁ v₂ post) (ctxIso (pre.comp (Word.whiskerL s v₁)) (icW u v₂) post)
        (h₁.trans (kill_right_br₁ pre u v₁ v₂ post)) rfl ≪≫
      rebrConj (icSrcR₁ pre u v₁ v₂ post) (pre.comp ((Word.whiskerL s (Word.id t)).comp ((Word.whiskerR u t).comp post)))
        (ctxIso pre (tlW s η) ((Word.whiskerR u t).comp post)) (kill_right_br₂ pre u v₁ v₂ post) rfl ≪≫
      rebr (pre.comp ((Word.whiskerL s (Word.id t)).comp ((Word.whiskerR u t).comp post))) C
        ((kill_right_br₃ pre u post).trans h₂) := by
  ext
  simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_hom_trans_assoc, rebr_hom_self, Category.id_comp]
  -- insert `icW u v₂ ; icW' u v₂` at the leading bookkeeping
  rw [insert_pair_free' (icW u v₂) (pre.comp (Word.whiskerL s v₁)) post A _ _ ?_]
  swap; · rw [h₁]; simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]
  rw [icW_symm]
  -- `icW' u v₂ ; icW' u v₁` is the interchange at the composite right block
  have hc := congrArg Iso.hom (icW'_comp_right_rebrConj pre u v₁ v₂ post (A := icSrcR₁ pre u v₁ v₂ post)
    (M := icTgtR₁ pre u v₁ v₂ post) (C := pre.comp ((icTgt u v₁).comp ((Word.whiskerL s' v₂).comp post)))
    (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]) rfl (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]))
  simp only [Iso.trans_hom, rebrConj_hom, rebr_hom_self, Category.id_comp, Category.comp_id, Category.assoc,
    rebr_hom_trans_assoc] at hc
  erw [← reassoc_of% hc]
  simp only [Category.assoc, rebr_hom_trans_assoc]
  -- the kill passes the interchange of the composite block
  have hn := congrArg Iso.hom (icW'_natural_right_rebrConj pre u η post
    (A := pre.comp ((icSrc u (v₁.comp v₂)).comp post))
    (M := (pre.comp (Word.whiskerR u t)).comp ((Word.whiskerL s' (v₁.comp v₂)).comp post))
    (C := (pre.comp (Word.whiskerR u t)).comp ((Word.whiskerL s' (Word.id t)).comp post))
    (M' := pre.comp ((Word.whiskerL s (Word.id t)).comp ((Word.whiskerR u t).comp post)))
    rfl (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]) rfl rfl rfl (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]))
  simp only [Iso.trans_hom, rebrConj_hom, rebr_hom_self, Category.id_comp, Category.comp_id, Category.assoc,
    rebr_hom_trans_assoc] at hn
  erw [reassoc_of% hn]
  -- the interchange at the identity block is bookkeeping
  rw [icW'_id_right_eq_rebr, ctxIso_rebr]
  erw [rebrConj_hom]
  simp only [Category.assoc, rebr_hom_trans_assoc, rebr_hom_trans]
  erw [rebr_hom_trans]

end BridgeRight

section TlTlWords

variable {B : Type u} {m n : Obj B}

theorem braids_assoc_tl_tl {P P' a b : Obj B} (A : Word a ((P.tensor P').tensor m)) (w : Word m n)
    (D' : Word (P.tensor (P'.tensor n)) b) :
    (A.comp ((Word.whiskerL (P.tensor P') w).comp ((Word.assoc P P' n).comp D'))).braids =
      ((A.comp (Word.assoc P P' m)).comp ((Word.whiskerL P (Word.whiskerL P' w)).comp D')).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_nil, List.nil_append, List.append_assoc]

end TlTlWords

section TlTl

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]
variable {m n : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval)

/-- The naturality of the associator at `(U_P, U_{P'}, η)`, with the unit constraint `U_P ⊗ U_{P'} ≅ U_{P ⊗ P'}`
(the twin of `sq_tr_tr`). -/
theorem sq_tl_tl (P P' : Obj B) :
    (tlIso (P.tensor P').eval η).hom ▷ assoc P.eval P'.eval n.eval =
      (tensorIsoL ((tensorFun B).mapId (P.eval, P'.eval)).symm ws.eval).hom ▷ assoc P.eval P'.eval n.eval ≫
        (assocNat (𝟙 P.eval) (𝟙 P'.eval) ws.eval).hom ≫
        assoc P.eval P'.eval m.eval ◁ (tlIso P.eval (tlIso P'.eval η)).hom ≫
        (assocNat (𝟙 P.eval) (𝟙 P'.eval) wt.eval).inv ≫
        (tensorIsoL ((tensorFun B).mapId (P.eval, P'.eval)).symm wt.eval).inv ▷ assoc P.eval P'.eval n.eval := by
  change (tlIso (P.eval ⊗ P'.eval) η).hom ▷ assoc P.eval P'.eval n.eval =
      (tensorIsoL ((tensorFun B).mapId (P.eval, P'.eval)).symm ws.eval).hom ▷ assoc P.eval P'.eval n.eval ≫
        (assocNat (𝟙 P.eval) (𝟙 P'.eval) ws.eval).hom ≫
        assoc P.eval P'.eval m.eval ◁ (tlIso P.eval (tlIso P'.eval η)).hom ≫
        (assocNat (𝟙 P.eval) (𝟙 P'.eval) wt.eval).inv ≫
        (tensorIsoL ((tensorFun B).mapId (P.eval, P'.eval)).symm wt.eval).inv ▷ assoc P.eval P'.eval n.eval
  have e_s : (tensorIsoL ((tensorFun B).mapId (P.eval, P'.eval)).symm ws.eval).hom = (tensorIdLeft P.eval P'.eval ws.eval).inv := rfl
  have e_t : (tensorIsoL ((tensorFun B).mapId (P.eval, P'.eval)).symm wt.eval).inv = (tensorIdLeft P.eval P'.eval wt.eval).hom := rfl
  rw [e_s, e_t]
  have hid : (tensorFun B).map₂ (𝟙 (𝟙 P.eval) ×ₘ 𝟙 (𝟙 P'.eval)) = 𝟙 (𝟙 P.eval ⊗ₘ 𝟙 P'.eval) := by
    simp only [← prod_id]; exact (tensorFun B).map₂_id _
  have h1 := assocNat_natural (𝟙 (𝟙 P.eval)) (𝟙 (𝟙 P'.eval)) η.hom
  rw [hid] at h1
  have h2 := tensorIdLeft_natural P.eval P'.eval η.hom
  have h3 : (tlIso (P.eval ⊗ P'.eval) η).hom =
      (tensorIdLeft P.eval P'.eval ws.eval).inv ≫ ((tensorFun B).map₂ (𝟙 (𝟙 P.eval ⊗ₘ 𝟙 P'.eval) ×ₘ η.hom) ≫
        (tensorIdLeft P.eval P'.eval wt.eval).hom) := by
    rw [Iso.eq_inv_comp]; exact h2.symm
  have h4 : (tensorFun B).map₂ (𝟙 (𝟙 P.eval ⊗ₘ 𝟙 P'.eval) ×ₘ η.hom) ▷ assoc P.eval P'.eval n.eval =
      ((assocNat (𝟙 P.eval) (𝟙 P'.eval) ws.eval).hom ≫ assoc P.eval P'.eval m.eval ◁ (tlIso P.eval (tlIso P'.eval η)).hom) ≫
        (assocNat (𝟙 P.eval) (𝟙 P'.eval) wt.eval).inv := by
    rw [Iso.eq_comp_inv]; exact h1
  rw [h3, comp_whiskerRight, comp_whiskerRight, h4]
  simp only [Category.assoc]


/-- (C8') `U_P ⊗ (U_{P'} ⊗ η)` in a context is `U_{P ⊗ P'} ⊗ η` in the context moved across the associator (the twin of
`rebrConj_tr_tr_assoc`: the naturality square `sq_tl_tl` of the associator at `(U_P, U_{P'}, η)`, as "the transport of the
atom in context is unchanged"). -/
theorem rebrConj_tl_tl_assoc (P P' : Obj B) {a b : Obj B} (A : Word a ((P.tensor P').tensor m)) (D' : Word (P.tensor (P'.tensor n)) b)
    {x y : Word a b} (h₁ : x.braids = (A.comp ((Word.whiskerL (P.tensor P') ws).comp ((Word.assoc P P' n).comp D'))).braids)
    (h₂ : (A.comp ((Word.whiskerL (P.tensor P') wt).comp ((Word.assoc P P' n).comp D'))).braids = y.braids) :
    rebrConj x y (ctxIso A (tlW (P.tensor P') η) ((Word.assoc P P' n).comp D')) h₁ h₂ =
      rebrConj x y (ctxIso (A.comp (Word.assoc P P' m)) (tlW P (tlW P' η)) D') (h₁.trans (braids_assoc_tl_tl A ws D'))
        ((braids_assoc_tl_tl A wt D').symm.trans h₂) := by
  refine rebrConj_congr_of_iso _ _ (braids_assoc_tl_tl A ws D') (braids_assoc_tl_tl A wt D').symm ?_ h₁ h₂
  rw [rebr_eq_cell (Cell.trans (Cell.compL A (Cell.symm (Cell.compAssoc (Word.whiskerL (P.tensor P') ws) (Word.assoc P P' n) D')))
      (Cell.trans (Cell.compL A (Cell.compR (Cell.assocNatR P P' ws) D'))
        (Cell.trans (Cell.compL A (Cell.compAssoc (Word.assoc P P' m) (Word.whiskerL P (Word.whiskerL P' ws)) D'))
          (Cell.symm (Cell.compAssoc A (Word.assoc P P' m) _))))),
    rebr_eq_cell (Cell.symm (Cell.trans (Cell.compL A (Cell.symm (Cell.compAssoc (Word.whiskerL (P.tensor P') wt) (Word.assoc P P' n) D')))
      (Cell.trans (Cell.compL A (Cell.compR (Cell.assocNatR P P' wt) D'))
        (Cell.trans (Cell.compL A (Cell.compAssoc (Word.assoc P P' m) (Word.whiskerL P (Word.whiskerL P' wt)) D'))
          (Cell.symm (Cell.compAssoc A (Word.assoc P P' m) _))))))]
  ext
  dsimp only [Cell.eval, ctxIso, Word.eval, whiskerLeftIso, whiskerRightIso, Iso.trans, Iso.symm, Iso.refl]
  erw [Bicategory.whiskerRight_comp, sq_tl_tl η P P']
  bicategory

end TlTl

section BridgeFreeVars

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- The first bookkeeping of `ic_kill_free`, with the general block `u₂ : Word m s'` (the twin of `l2a_br₁`, where `u₂ : Word m s`). -/
theorem kill_free_br₁ {a b s m s' t t' : Obj B} (pre : Word a (s.tensor t)) (u₁ : Word s m) (u₂ : Word m s') (v : Word t t')
    (post : Word (s'.tensor t') b) :
    (pre.comp ((icTgt u₁ v).comp ((Word.whiskerR u₂ t').comp post))).braids =
      ((pre.comp (Word.whiskerR u₁ t)).comp ((icSrc u₂ v).comp post)).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]

section BridgeFree
variable {a b s m s' t t' : Obj B} (pre : Word a (s.tensor t)) (u₁ : Word s m) (u₂ : Word m s') (v : Word t t')
  (post : Word (s'.tensor t') b) (w : Word s s')

theorem kill_free_br₂ : (icSrc₁ pre u₁ u₂ v post).braids =
    (pre.comp ((Word.whiskerR (u₁.comp u₂) t).comp ((Word.whiskerL s' v).comp post))).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]

/-- The interchange at a braid-free left block is bookkeeping (`Cell.interchange`); by aa36163 (G1, `XiCoreL_C`). -/
theorem icW_braidfree_eq_rebr (hw : w.braids = []) (h : (icTgt w v).braids = (icSrc w v).braids) :
    icW w v = rebr (icTgt w v) (icSrc w v) h := by
  rw [rebr_eq_cell (Cell.interchange w v (Or.inl hw)) h]; rfl

/-- **The interchange/kill bridge at a braid-free kill**: `icW u₁ v` then the kill `η : u₁ ⊙ u₂ ≅ w` after `v` equals `icW' u₂ v`
then the kill before `v`, up to bookkeeping (`l2a_ic_kill` with `Word.id s` generalized to `w`). By aa36163 (G1, `XiCoreL_C`), the kill target `Word.id s` of `l2a_ic_kill` generalized to any braid-free `w`. -/
theorem ic_kill_free (η : (u₁.comp u₂).eval ≅ w.eval) (hw : w.braids = []) {A M C : Word a b}
    (h₁ : A.braids = (pre.comp ((icTgt u₁ v).comp ((Word.whiskerR u₂ t').comp post))).braids)
    (k₁ : (pre.comp ((icSrc u₁ v).comp ((Word.whiskerR u₂ t').comp post))).braids = M.braids)
    (k₂ : M.braids = ((pre.comp (Word.whiskerL s v)).comp ((Word.whiskerR (u₁.comp u₂) t').comp post)).braids)
    (h₂ : ((pre.comp (Word.whiskerL s v)).comp ((Word.whiskerR w t').comp post)).braids = C.braids)
    (hw₂ : (icTgt w v).braids = (icSrc w v).braids)
    (hw₃ : (pre.comp ((Word.whiskerR w t).comp ((Word.whiskerL s' v).comp post))).braids =
      ((pre.comp (Word.whiskerL s v)).comp ((Word.whiskerR w t').comp post)).braids) :
    rebrConj A M (ctxIso pre (icW u₁ v) ((Word.whiskerR u₂ t').comp post)) h₁ k₁ ≪≫
      rebrConj M C (ctxIso (pre.comp (Word.whiskerL s v)) (trW η t') post) k₂ h₂ =
    rebrConj A (icSrc₁ pre u₁ u₂ v post) (ctxIso (pre.comp (Word.whiskerR u₁ t)) (icW' u₂ v) post)
        (h₁.trans (kill_free_br₁ pre u₁ u₂ v post)) rfl ≪≫
      rebrConj (icSrc₁ pre u₁ u₂ v post) (pre.comp ((Word.whiskerR w t).comp ((Word.whiskerL s' v).comp post)))
        (ctxIso pre (trW η t) ((Word.whiskerL s' v).comp post)) (kill_free_br₂ pre u₁ u₂ v post) rfl ≪≫
      rebr (pre.comp ((Word.whiskerR w t).comp ((Word.whiskerL s' v).comp post))) C (hw₃.trans h₂) := by
  ext
  simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_hom_trans_assoc, rebr_hom_self, Category.id_comp]
  -- insert `icW' u₂ v ; icW u₂ v` at the leading bookkeeping
  rw [insert_pair_free (icW u₂ v) (pre.comp (Word.whiskerR u₁ t)) post A _ _ ?_]
  swap; · rw [h₁]; simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]
  rw [icW_symm]
  -- `icW u₂ v ; icW u₁ v` is the interchange at the composite block
  have hc := congrArg Iso.hom (icW_comp_left_rebrConj pre u₁ u₂ v post (A := icSrc₁ pre u₁ u₂ v post)
    (M := icTgt₁ pre u₁ u₂ v post) (C := pre.comp ((icSrc u₁ v).comp ((Word.whiskerR u₂ t').comp post)))
    (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil])
    (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]) rfl
    (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]))
  simp only [Iso.trans_hom, rebrConj_hom, rebr_hom_self, Category.id_comp, Category.comp_id, Category.assoc,
    rebr_hom_trans_assoc] at hc
  erw [← reassoc_of% hc]
  simp only [Category.assoc, rebr_hom_trans_assoc]
  -- the kill passes the interchange of the composite block
  have hn := congrArg Iso.hom (icW_natural_left_rebrConj pre η v post
    (A := pre.comp ((icTgt (u₁.comp u₂) v).comp post))
    (M := (pre.comp (Word.whiskerL s v)).comp ((Word.whiskerR (u₁.comp u₂) t').comp post))
    (C := (pre.comp (Word.whiskerL s v)).comp ((Word.whiskerR w t').comp post))
    (M' := pre.comp ((Word.whiskerR w t).comp ((Word.whiskerL s' v).comp post)))
    rfl (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]) rfl rfl rfl
    (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]))
  simp only [Iso.trans_hom, rebrConj_hom, rebr_hom_self, Category.id_comp, Category.comp_id, Category.assoc,
    rebr_hom_trans_assoc] at hn
  erw [reassoc_of% hn]
  -- the interchange at the braid-free block is bookkeeping
  rw [icW_braidfree_eq_rebr v w hw hw₂, ctxIso_rebr]
  erw [rebrConj_hom]
  simp only [Category.assoc, rebr_hom_trans_assoc, rebr_hom_trans]
  erw [rebr_hom_trans]

end BridgeFree

end BridgeFreeVars

end TwoDualizableData
end Cattrace
