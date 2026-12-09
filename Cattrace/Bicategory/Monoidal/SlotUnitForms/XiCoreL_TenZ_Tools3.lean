import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ_Tools2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiIcCongrTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreK1bIC

/-! # `XiCoreL_TenZ_Tools3`: the outer-whisker law for the in-block swaps of the TenZ squares (G2 a652, 2026-10-27)

**Source.** The TenZ in-block swap letters D1.7, D1.8, E2.3, E2.5 (and the γ side of the boundary letter E2.6), whose atom is an
interchange `icW' (X₅ ◁ (X₆ ◁ (X₁ ◁ u))) v` of the whole strand block with `v`, or its inverse `(icW' …).symm`: the three inert strands
sit INSIDE the left block, so acfe's N-site script (`tenz_steps.n_site` with `xL_tenZ_blockIn`, `xL_tenZ_natR_hom`, `xL_tenZ_blockOut`
of XiCoreL_TenZ_Tools, which expect the nested atom `U_{X₅} ⊗ (U_{X₆} ⊗ (U_{X₁} ⊗ η₀))`) cannot factor it. Also Reorder's nested
interchanges.

**The law.** `icW' (P ◁ u) v` is `U_P ⊗ icW' u v` between the associators `a_{P,s,t}`, `a•_{P,s',t'}` (aed0's `icW'_rest_left`,
XiIcCongrTools; in a context `rebrConj_icW'_rest_left`). Here it is lifted under one and two `tlW`s (`xL_tenZ_icW'_whiskerL₁`,
`xL_tenZ_icW'_whiskerL₂`, by `rebrConj_tlW_rebrConj_ctx` of XiLiftTools), applied three times (`xL_tenZ_icW'_wl3`: the swap atom in its
context is the nested atom `U_{P₁} ⊗ (U_{P₂} ⊗ (U_{P₃} ⊗ icW' u v))` in the canonical context `xL_tenZ_wl3Pre`/`xL_tenZ_wl3Post`), and read at
the hom level with a continuation (`xL_tenZ_atom_hom`), forwards (`xL_tenZ_icW'_wl3_hom`) and backwards from any braid-equal context
(`xL_tenZ_icW'_wl3_hom'`: the frame-Z re-fold); the same for the inverse letters `(icW' …).symm` (`xL_tenZ_icW'_wl3_symm`, `_symm_hom`,
`_symm_hom'`), whose nested atom is `U_{P₁} ⊗ (U_{P₂} ⊗ (U_{P₃} ⊗ (icW' u v).symm))`. The braids facts are the named theorems
`xL_tenZ_wl0_brS`/`_brT` (one whisker), `xL_tenZ_wl1_*` (under one `tlW`), `xL_tenZ_wl2_*` (under two), `xL_tenZ_wl3_*` (three whiskers).

**Application recipe** (the N-site script for a swap letter, hom level, after the exchange past the merge):
`rw [xL_tenZ_icW'_wl3_hom X₅ X₆ X₁ u v pre post]` (`xL_tenZ_icW'_wl3_symm_hom` for a `.symm` letter), merge the `rebr`s; then
`xL_tenZ_blockIn X₅ X₆ X₁ (icW' u v) …`, `xL_tenZ_natR_hom`, `xL_tenZ_blockOut X₁ X₅ X₆ …` and the exchanges past `⟦1▷Zb⟧`'s and
`⟦2▷Zb⟧`'s splits verbatim; in place of the final alignment of the letter,
`rw [xL_tenZ_icW'_wl3_hom' X₁ X₅ X₆ u v preZ postZ _ _ (by SIMP) (by SIMP)]` with `preZ`/`postZ` the Z-side letter's contexts, then merge.
A left block that the whiskers split (D1.7: `(X₅ ◁ (X₆ ◁ (X₁ ◁ … a•))) ⬝ (X₅ ◁ (X₆ ◁ (X₁ ◁ … b)))`) is first made
`X₅ ◁ (X₆ ◁ (X₁ ◁ (… ⬝ …)))` by `rebrConj_icW'_congr_left` (XiIcCongrTools) through `xL_tenZ_atom_hom`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section WhiskerL

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
variable {a b s s' t t' : Obj B}

section Depth0

variable (P : Obj B) (u : Word s s') (v : Word t t') (pre : Word a ((P.tensor s).tensor t)) (post : Word ((P.tensor s').tensor t') b)

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
/-- Braids: the source of `icW' (P ◁ u) v` in a context, and the source of `U_P ⊗ icW' u v` in the context moved across the associators. -/
theorem xL_tenZ_wl0_brS :
    (pre.comp ((icSrc (Word.whiskerL P u) v).comp post)).braids =
      ((pre.comp (Word.assoc P s t)).comp ((Word.whiskerL P (icSrc u v)).comp ((Word.assocInv P s' t').comp post))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
/-- Braids: the targets, read back. -/
theorem xL_tenZ_wl0_brT :
    ((pre.comp (Word.assoc P s t)).comp ((Word.whiskerL P (icTgt u v)).comp ((Word.assocInv P s' t').comp post))).braids =
      (pre.comp ((icTgt (Word.whiskerL P u) v).comp post)).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

end Depth0

section Depth1

variable (P₁ P : Obj B) (u : Word s s') (v : Word t t') (A : Word a (P₁.tensor ((P.tensor s).tensor t)))
  (D : Word (P₁.tensor ((P.tensor s').tensor t')) b)

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
/-- Braids of `xL_tenZ_icW'_whiskerL₁`, sources. -/
theorem xL_tenZ_wl1_brS :
    (A.comp ((Word.whiskerL P₁ (icSrc (Word.whiskerL P u) v)).comp D)).braids =
      ((A.comp (Word.whiskerL P₁ (Word.assoc P s t))).comp
        ((Word.whiskerL P₁ (Word.whiskerL P (icSrc u v))).comp ((Word.whiskerL P₁ (Word.assocInv P s' t')).comp D))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
/-- Braids of `xL_tenZ_icW'_whiskerL₁`, targets. -/
theorem xL_tenZ_wl1_brT :
    ((A.comp (Word.whiskerL P₁ (Word.assoc P s t))).comp
        ((Word.whiskerL P₁ (Word.whiskerL P (icTgt u v))).comp ((Word.whiskerL P₁ (Word.assocInv P s' t')).comp D))).braids =
      (A.comp ((Word.whiskerL P₁ (icTgt (Word.whiskerL P u) v)).comp D)).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-- **The outer-whisker law under one `tlW`**: `U_{P₁} ⊗ icW' (P ◁ u) v` in a context is `U_{P₁} ⊗ (U_P ⊗ icW' u v)` in the context moved
across the whiskered associators (`icW'_rest_left`, lifted by `rebrConj_tlW_rebrConj_ctx`). -/
theorem xL_tenZ_icW'_whiskerL₁ {x y : Word a b}
    (h₁ : x.braids = (A.comp ((Word.whiskerL P₁ (icSrc (Word.whiskerL P u) v)).comp D)).braids)
    (h₂ : (A.comp ((Word.whiskerL P₁ (icTgt (Word.whiskerL P u) v)).comp D)).braids = y.braids) :
    rebrConj x y (ctxIso A (tlW P₁ (icW' (Word.whiskerL P u) v)) D) h₁ h₂ =
      rebrConj x y (ctxIso (A.comp (Word.whiskerL P₁ (Word.assoc P s t))) (tlW P₁ (tlW P (icW' u v)))
          ((Word.whiskerL P₁ (Word.assocInv P s' t')).comp D))
        (h₁.trans (xL_tenZ_wl1_brS P₁ P u v A D)) ((xL_tenZ_wl1_brT P₁ P u v A D).trans h₂) := by
  rw [icW'_rest_left P u v (xcK1bIC_br_rl₁ P u v) (xcK1bIC_br_rl₂ P u v), rebrConj_tlW_rebrConj_ctx]

end Depth1

section Depth2

variable (P₁ P₂ P : Obj B) (u : Word s s') (v : Word t t') (A : Word a (P₁.tensor (P₂.tensor ((P.tensor s).tensor t))))
  (D : Word (P₁.tensor (P₂.tensor ((P.tensor s').tensor t'))) b)

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
/-- Braids of `xL_tenZ_icW'_whiskerL₂`, sources. -/
theorem xL_tenZ_wl2_brS :
    (A.comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (icSrc (Word.whiskerL P u) v))).comp D)).braids =
      ((A.comp (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.assoc P s t)))).comp
        ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P (icSrc u v)))).comp
          ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.assocInv P s' t'))).comp D))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
/-- Braids of `xL_tenZ_icW'_whiskerL₂`, targets. -/
theorem xL_tenZ_wl2_brT :
    ((A.comp (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.assoc P s t)))).comp
        ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P (icTgt u v)))).comp
          ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.assocInv P s' t'))).comp D))).braids =
      (A.comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (icTgt (Word.whiskerL P u) v))).comp D)).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-- **The outer-whisker law under two `tlW`s** (`icW'_rest_left`; `rebrConj_tlW`, `tlW_ctx_eq`, `rebrConj_conj` under the inner one,
`rebrConj_tlW_rebrConj_ctx` for the outer one). -/
theorem xL_tenZ_icW'_whiskerL₂ {x y : Word a b}
    (h₁ : x.braids = (A.comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (icSrc (Word.whiskerL P u) v))).comp D)).braids)
    (h₂ : (A.comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (icTgt (Word.whiskerL P u) v))).comp D)).braids = y.braids) :
    rebrConj x y (ctxIso A (tlW P₁ (tlW P₂ (icW' (Word.whiskerL P u) v))) D) h₁ h₂ =
      rebrConj x y (ctxIso (A.comp (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.assoc P s t)))) (tlW P₁ (tlW P₂ (tlW P (icW' u v))))
          ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.assocInv P s' t'))).comp D))
        (h₁.trans (xL_tenZ_wl2_brS P₁ P₂ P u v A D)) ((xL_tenZ_wl2_brT P₁ P₂ P u v A D).trans h₂) := by
  rw [icW'_rest_left P u v (xcK1bIC_br_rl₁ P u v) (xcK1bIC_br_rl₂ P u v), rebrConj_tlW, tlW_ctx_eq, rebrConj_conj,
    rebrConj_tlW_rebrConj_ctx]

end Depth2

section Three

variable (P₁ P₂ P₃ : Obj B) (u : Word s s') (v : Word t t') (pre : Word a ((P₁.tensor (P₂.tensor (P₃.tensor s))).tensor t))
  (post : Word ((P₁.tensor (P₂.tensor (P₃.tensor s'))).tensor t') b)

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
/-- The canonical context of the nested atom, before: the three associators join the context. -/
abbrev xL_tenZ_wl3Pre : Word a (P₁.tensor (P₂.tensor (P₃.tensor (s.tensor t)))) :=
  ((pre.comp (Word.assoc P₁ (P₂.tensor (P₃.tensor s)) t)).comp (Word.whiskerL P₁ (Word.assoc P₂ (P₃.tensor s) t))).comp
    (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.assoc P₃ s t)))

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
/-- The canonical context of the nested atom, after. -/
abbrev xL_tenZ_wl3Post : Word (P₁.tensor (P₂.tensor (P₃.tensor (s'.tensor t')))) b :=
  (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.assocInv P₃ s' t'))).comp
    ((Word.whiskerL P₁ (Word.assocInv P₂ (P₃.tensor s') t')).comp ((Word.assocInv P₁ (P₂.tensor (P₃.tensor s')) t').comp post))

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
/-- Braids: the source of the swap atom in its context and of the nested atom in the canonical context. -/
theorem xL_tenZ_wl3_brS :
    (pre.comp ((icSrc (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ u))) v).comp post)).braids =
      ((xL_tenZ_wl3Pre P₁ P₂ P₃ pre).comp
        ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ (icSrc u v)))).comp (xL_tenZ_wl3Post P₁ P₂ P₃ post))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
/-- Braids: the targets, read back. -/
theorem xL_tenZ_wl3_brT :
    ((xL_tenZ_wl3Pre P₁ P₂ P₃ pre).comp
        ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ (icTgt u v)))).comp (xL_tenZ_wl3Post P₁ P₂ P₃ post))).braids =
      (pre.comp ((icTgt (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ u))) v).comp post)).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-- **The outer-whisker law, three whiskers** (`rebrConj_icW'_rest_left`, then `xL_tenZ_icW'_whiskerL₁`, `xL_tenZ_icW'_whiskerL₂`): the swap
atom `icW' (P₁ ◁ (P₂ ◁ (P₃ ◁ u))) v` in its context is the nested atom `U_{P₁} ⊗ (U_{P₂} ⊗ (U_{P₃} ⊗ icW' u v))` in the canonical context. -/
theorem xL_tenZ_icW'_wl3 {x y : Word a b}
    (h₁ : x.braids = (pre.comp ((icSrc (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ u))) v).comp post)).braids)
    (h₂ : (pre.comp ((icTgt (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ u))) v).comp post)).braids = y.braids) :
    rebrConj x y (ctxIso pre (icW' (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ u))) v) post) h₁ h₂ =
      rebrConj x y (ctxIso (xL_tenZ_wl3Pre P₁ P₂ P₃ pre) (tlW P₁ (tlW P₂ (tlW P₃ (icW' u v)))) (xL_tenZ_wl3Post P₁ P₂ P₃ post))
        (h₁.trans (xL_tenZ_wl3_brS P₁ P₂ P₃ u v pre post)) ((xL_tenZ_wl3_brT P₁ P₂ P₃ u v pre post).trans h₂) := by
  rw [rebrConj_icW'_rest_left P₁ pre (Word.whiskerL P₂ (Word.whiskerL P₃ u)) v post (xcK1bIC_br_rl₁ _ _ _) (xcK1bIC_br_rl₂ _ _ _) h₁ h₂
      (h₁.trans (xL_tenZ_wl0_brS P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ u)) v pre post))
      ((xL_tenZ_wl0_brT P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ u)) v pre post).trans h₂),
    xL_tenZ_icW'_whiskerL₁, xL_tenZ_icW'_whiskerL₂]

/-- The law at the hom level, forwards: the swap atom in its context, with a continuation. -/
theorem xL_tenZ_icW'_wl3_hom {Ω : a.eval ⟶ b.eval}
    (f : (pre.comp ((icTgt (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ u))) v).comp post)).eval ⟶ Ω) :
    (ctxIso pre (icW' (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ u))) v) post).hom ≫ f =
      (rebr _ _ (xL_tenZ_wl3_brS P₁ P₂ P₃ u v pre post)).hom ≫
        (ctxIso (xL_tenZ_wl3Pre P₁ P₂ P₃ pre) (tlW P₁ (tlW P₂ (tlW P₃ (icW' u v)))) (xL_tenZ_wl3Post P₁ P₂ P₃ post)).hom ≫
        (rebr _ _ (xL_tenZ_wl3_brT P₁ P₂ P₃ u v pre post)).hom ≫ f :=
  xL_tenZ_atom_hom _ pre post _ _ _ _ _ (xL_tenZ_icW'_wl3 P₁ P₂ P₃ u v pre post (id rfl) (id rfl)) f

/-- The law at the hom level, backwards: the nested atom in any braid-equal context becomes the swap atom in the given context
(the frame-Z re-fold). -/
theorem xL_tenZ_icW'_wl3_hom' (p₁ : Word a (P₁.tensor (P₂.tensor (P₃.tensor (s.tensor t)))))
    (q₁ : Word (P₁.tensor (P₂.tensor (P₃.tensor (s'.tensor t')))) b)
    (hp : p₁.braids = (xL_tenZ_wl3Pre P₁ P₂ P₃ pre).braids) (hq : q₁.braids = (xL_tenZ_wl3Post P₁ P₂ P₃ post).braids)
    {Ω : a.eval ⟶ b.eval} (f : (p₁.comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ (icTgt u v)))).comp q₁)).eval ⟶ Ω) :
    (ctxIso p₁ (tlW P₁ (tlW P₂ (tlW P₃ (icW' u v)))) q₁).hom ≫ f =
      (rebr _ _ ((braids_ctx _ hp hq).trans (xL_tenZ_wl3_brS P₁ P₂ P₃ u v pre post).symm)).hom ≫
        (ctxIso pre (icW' (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ u))) v) post).hom ≫
        (rebr _ _ ((xL_tenZ_wl3_brT P₁ P₂ P₃ u v pre post).symm.trans (braids_ctx _ hp hq).symm)).hom ≫ f := by
  rw [ctxIso_hom_align_assoc p₁ (xL_tenZ_wl3Pre P₁ P₂ P₃ pre) (tlW P₁ (tlW P₂ (tlW P₃ (icW' u v)))) q₁ (xL_tenZ_wl3Post P₁ P₂ P₃ post) hp hq,
    xL_tenZ_atom_hom _ _ _ _ pre post _ _
      (xL_tenZ_icW'_wl3 P₁ P₂ P₃ u v pre post (xL_tenZ_wl3_brS P₁ P₂ P₃ u v pre post).symm
        (xL_tenZ_wl3_brT P₁ P₂ P₃ u v pre post).symm).symm]
  simp only [rebr_hom_trans_assoc]

/-- **The law for the inverse letters**: `(icW' (P₁ ◁ (P₂ ◁ (P₃ ◁ u))) v).symm` in its context is the nested atom
`U_{P₁} ⊗ (U_{P₂} ⊗ (U_{P₃} ⊗ (icW' u v).symm))` in the canonical context (`xL_tenZ_icW'_wl3` read backwards). -/
theorem xL_tenZ_icW'_wl3_symm {x y : Word a b}
    (h₁ : x.braids = (pre.comp ((icTgt (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ u))) v).comp post)).braids)
    (h₂ : (pre.comp ((icSrc (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ u))) v).comp post)).braids = y.braids) :
    rebrConj x y (ctxIso pre (icW' (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ u))) v).symm post) h₁ h₂ =
      rebrConj x y (ctxIso (xL_tenZ_wl3Pre P₁ P₂ P₃ pre) (tlW P₁ (tlW P₂ (tlW P₃ (icW' u v).symm))) (xL_tenZ_wl3Post P₁ P₂ P₃ post))
        (h₁.trans (xL_tenZ_wl3_brT P₁ P₂ P₃ u v pre post).symm) ((xL_tenZ_wl3_brS P₁ P₂ P₃ u v pre post).symm.trans h₂) := by
  have h := congrArg Iso.symm (xL_tenZ_icW'_wl3 P₁ P₂ P₃ u v pre post h₂.symm h₁.symm)
  simp only [rebrConj_symm, ctxIso_symm, tlW_symm] at h
  exact h

/-- The inverse letters' law at the hom level, forwards. -/
theorem xL_tenZ_icW'_wl3_symm_hom {Ω : a.eval ⟶ b.eval}
    (f : (pre.comp ((icSrc (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ u))) v).comp post)).eval ⟶ Ω) :
    (ctxIso pre (icW' (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ u))) v).symm post).hom ≫ f =
      (rebr _ _ (xL_tenZ_wl3_brT P₁ P₂ P₃ u v pre post).symm).hom ≫
        (ctxIso (xL_tenZ_wl3Pre P₁ P₂ P₃ pre) (tlW P₁ (tlW P₂ (tlW P₃ (icW' u v).symm))) (xL_tenZ_wl3Post P₁ P₂ P₃ post)).hom ≫
        (rebr _ _ (xL_tenZ_wl3_brS P₁ P₂ P₃ u v pre post).symm).hom ≫ f :=
  xL_tenZ_atom_hom _ pre post _ _ _ _ _ (xL_tenZ_icW'_wl3_symm P₁ P₂ P₃ u v pre post (id rfl) (id rfl)) f

/-- The inverse letters' law at the hom level, backwards (the frame-Z re-fold). -/
theorem xL_tenZ_icW'_wl3_symm_hom' (p₁ : Word a (P₁.tensor (P₂.tensor (P₃.tensor (s.tensor t)))))
    (q₁ : Word (P₁.tensor (P₂.tensor (P₃.tensor (s'.tensor t')))) b)
    (hp : p₁.braids = (xL_tenZ_wl3Pre P₁ P₂ P₃ pre).braids) (hq : q₁.braids = (xL_tenZ_wl3Post P₁ P₂ P₃ post).braids)
    {Ω : a.eval ⟶ b.eval} (f : (p₁.comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ (icSrc u v)))).comp q₁)).eval ⟶ Ω) :
    (ctxIso p₁ (tlW P₁ (tlW P₂ (tlW P₃ (icW' u v).symm))) q₁).hom ≫ f =
      (rebr _ _ ((braids_ctx _ hp hq).trans (xL_tenZ_wl3_brT P₁ P₂ P₃ u v pre post))).hom ≫
        (ctxIso pre (icW' (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ u))) v).symm post).hom ≫
        (rebr _ _ ((xL_tenZ_wl3_brS P₁ P₂ P₃ u v pre post).trans (braids_ctx _ hp hq).symm)).hom ≫ f := by
  rw [ctxIso_hom_align_assoc p₁ (xL_tenZ_wl3Pre P₁ P₂ P₃ pre) (tlW P₁ (tlW P₂ (tlW P₃ (icW' u v).symm))) q₁ (xL_tenZ_wl3Post P₁ P₂ P₃ post)
      hp hq,
    xL_tenZ_atom_hom _ _ _ _ pre post _ _
      (xL_tenZ_icW'_wl3_symm P₁ P₂ P₃ u v pre post (xL_tenZ_wl3_brT P₁ P₂ P₃ u v pre post)
        (xL_tenZ_wl3_brS P₁ P₂ P₃ u v pre post)).symm]
  simp only [rebr_hom_trans_assoc]

end Three

end WhiskerL

end TwoDualizableData

end Cattrace
