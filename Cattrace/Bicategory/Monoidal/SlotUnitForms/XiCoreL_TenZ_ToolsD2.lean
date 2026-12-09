import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ_ToolsD

/-! # `XiCoreL_TenZ_ToolsD2`: the `icW'`-direction twins of ToolsD (G2 acfe, 2026-10-27)

For the s1-passing pair steps in which the LEFT blocks move left past the part letter (D2.5+6: s1 and ⟦2▷7⟧ pass `⟦8▷9⟧`, in frame Z
`X₁ ◁ ⟦2▷Zb⟧` passes it; xiL/tenz/notes/PLAN.md §9.2). All generic, hom level, free contexts:
* `xL_tenZ_natL'_hom` / `xL_tenZ_natL'_hom'`: `icW'_natural_left_rebrConj` (XiIcLeftTools) forwards and backwards — a cell on the left
  block before the interchange (the block in second place) is the cell after it (the block in first place);
* `xL_tenZ_natR_hom'`: `icW'_natural_right_rebrConj` read backwards (the twin of `xL_tenZ_natR_hom`, Tools);
* `xL_tenZ_icW'_hexS_split`: the left block `wS₁Tgt X Y Z` of `icW'` split into its two braided letters, `X ◁ b_{Y,Z}` first
  (the twin of ToolsD's `xL_tenZ_icW_hexS_split`);
* `xL_tenZ_icW'_hexR_split_wl`: ToolsC's `xL_tenZ_icW'_hexR_split` for the left block `Q ◁ wR₁Tgt X Y Z` (the whiskered split). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section NatLPrimed

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
variable {a b s s' t t' : Obj B} (pre : Word a (s.tensor t)) {w w' : Word s s'} (ζ : w.eval ≅ w'.eval) (v : Word t t')
  (post : Word (s'.tensor t') b)

/-- `icW'_natural_left_rebrConj` at the hom level, forwards, free contexts: `ζ` on the left block before the interchange (the block in
second place, after `v`) and then `icW' w' v` is `icW' w v` and then `ζ` after it (the block in first place). -/
theorem xL_tenZ_natL'_hom (p₁ : Word a (s.tensor t')) (q₁ : Word (s'.tensor t') b) (p₂ : Word a (s.tensor t)) (q₂ : Word (s'.tensor t') b)
    (hp₁ : p₁.braids = (pre.comp (Word.whiskerL s v)).braids) (hq₁ : q₁.braids = post.braids) (hp₂ : p₂.braids = pre.braids)
    (hq₂ : q₂.braids = post.braids) {Ω : a.eval ⟶ b.eval} (f : (p₂.comp ((icTgt w' v).comp q₂)).eval ⟶ Ω) :
    (ctxIso p₁ (trW ζ t') q₁).hom ≫
      (rebr (p₁.comp ((Word.whiskerR w' t').comp q₁)) (p₂.comp ((icSrc w' v).comp q₂))
        ((braids_ctx (Word.whiskerR w' t') hp₁ hq₁).trans
          ((braids_nat_tgt pre v post w').symm.trans (braids_ctx (icSrc w' v) hp₂ hq₂).symm))).hom ≫
      (ctxIso p₂ (icW' w' v) q₂).hom ≫ f =
    (rebr (p₁.comp ((Word.whiskerR w t').comp q₁)) (pre.comp ((icSrc w v).comp post))
        ((braids_ctx (Word.whiskerR w t') hp₁ hq₁).trans (braids_nat_tgt pre v post w).symm)).hom ≫
      (ctxIso pre (icW' w v) post).hom ≫
      (rebr (pre.comp ((icTgt w v).comp post)) (pre.comp ((Word.whiskerR w t).comp ((Word.whiskerL s' v).comp post)))
        (braids_nat_src pre v post w)).hom ≫
      (ctxIso pre (trW ζ t) ((Word.whiskerL s' v).comp post)).hom ≫
      (rebr (pre.comp ((Word.whiskerR w' t).comp ((Word.whiskerL s' v).comp post))) (p₂.comp ((icTgt w' v).comp q₂))
        ((braids_nat_src pre v post w').symm.trans (braids_ctx (icTgt w' v) hp₂ hq₂).symm)).hom ≫ f := by
  rw [ctxIso_hom_align_assoc p₁ (pre.comp (Word.whiskerL s v)) (trW ζ t') q₁ post hp₁ hq₁,
    ctxIso_hom_align_assoc p₂ pre (icW' w' v) q₂ post hp₂ hq₂]
  simp only [rebr_hom_trans_assoc]
  have h := congrArg Iso.hom (icW'_natural_left_rebrConj pre ζ v post (A := p₁.comp ((Word.whiskerR w t').comp q₁))
    (M := pre.comp ((icSrc w' v).comp post)) (M' := pre.comp ((Word.whiskerR w t).comp ((Word.whiskerL s' v).comp post)))
    (C := p₂.comp ((icTgt w' v).comp q₂)) (braids_ctx (Word.whiskerR w t') hp₁ hq₁) (braids_nat_tgt pre v post w').symm rfl
    (braids_ctx (icTgt w' v) hp₂ hq₂).symm (braids_nat_src pre v post w) rfl)
  simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_refl, Iso.refl_hom, Category.id_comp] at h
  rw [reassoc_of% h]

/-- `icW'_natural_left_rebrConj` at the hom level, backwards, free contexts: `icW' w v` and then `ζ` on the left block (in first place)
is `ζ` before the interchange (the block in second place) and then `icW' w' v`. -/
theorem xL_tenZ_natL'_hom' (p₁ : Word a (s.tensor t)) (q₁ : Word (s'.tensor t') b) (p₂ : Word a (s.tensor t)) (q₂ : Word (s'.tensor t) b)
    (hp₁ : p₁.braids = pre.braids) (hq₁ : q₁.braids = post.braids) (hp₂ : p₂.braids = pre.braids)
    (hq₂ : q₂.braids = ((Word.whiskerL s' v).comp post).braids) {Ω : a.eval ⟶ b.eval}
    (f : (p₂.comp ((Word.whiskerR w' t).comp q₂)).eval ⟶ Ω) :
    (ctxIso p₁ (icW' w v) q₁).hom ≫
      (rebr (p₁.comp ((icTgt w v).comp q₁)) (p₂.comp ((Word.whiskerR w t).comp q₂))
        ((braids_ctx (icTgt w v) hp₁ hq₁).trans ((braids_nat_src pre v post w).trans (braids_ctx (Word.whiskerR w t) hp₂ hq₂).symm))).hom ≫
      (ctxIso p₂ (trW ζ t) q₂).hom ≫ f =
    (rebr (p₁.comp ((icSrc w v).comp q₁)) ((pre.comp (Word.whiskerL s v)).comp ((Word.whiskerR w t').comp post))
        ((braids_ctx (icSrc w v) hp₁ hq₁).trans (braids_nat_tgt pre v post w))).hom ≫
      (ctxIso (pre.comp (Word.whiskerL s v)) (trW ζ t') post).hom ≫
      (rebr ((pre.comp (Word.whiskerL s v)).comp ((Word.whiskerR w' t').comp post)) (pre.comp ((icSrc w' v).comp post))
        (braids_nat_tgt pre v post w').symm).hom ≫
      (ctxIso pre (icW' w' v) post).hom ≫
      (rebr (pre.comp ((icTgt w' v).comp post)) (p₂.comp ((Word.whiskerR w' t).comp q₂))
        ((braids_nat_src pre v post w').trans (braids_ctx (Word.whiskerR w' t) hp₂ hq₂).symm)).hom ≫ f := by
  rw [ctxIso_hom_align_assoc p₁ pre (icW' w v) q₁ post hp₁ hq₁,
    ctxIso_hom_align_assoc p₂ pre (trW ζ t) q₂ ((Word.whiskerL s' v).comp post) hp₂ hq₂]
  simp only [rebr_hom_trans_assoc]
  have h := congrArg Iso.hom (icW'_natural_left_rebrConj pre ζ v post (A := p₁.comp ((icSrc w v).comp q₁))
    (M := pre.comp ((icSrc w' v).comp post)) (M' := pre.comp ((Word.whiskerR w t).comp ((Word.whiskerL s' v).comp post)))
    (C := p₂.comp ((Word.whiskerR w' t).comp q₂))
    ((braids_ctx (icSrc w v) hp₁ hq₁).trans (braids_nat_tgt pre v post w)) (braids_nat_tgt pre v post w').symm rfl
    ((braids_nat_src pre v post w').trans (braids_ctx (Word.whiskerR w' t) hp₂ hq₂).symm) (braids_nat_src pre v post w) rfl)
  simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_refl, Iso.refl_hom, Category.id_comp] at h
  rw [reassoc_of% h]

end NatLPrimed

section NatRPrimedBackwards

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
variable {a b s s' t t' : Obj B} (pre : Word a (s.tensor t)) (u : Word s s') {v v' : Word t t'} (η : v.eval ≅ v'.eval)
  (post : Word (s'.tensor t') b)

/-- `icW'_natural_right_rebrConj` at the hom level, backwards, free contexts: `η` on the right block before the interchange and then
`icW' u v'` is `icW' u v` and then `η` after it (the twin of `xL_tenZ_natR_hom`). -/
theorem xL_tenZ_natR_hom' (p₁ : Word a (s.tensor t)) (q₁ : Word (s.tensor t') b) (p₂ : Word a (s.tensor t)) (q₂ : Word (s'.tensor t') b)
    (hp₁ : p₁.braids = pre.braids) (hq₁ : q₁.braids = ((Word.whiskerR u t').comp post).braids) (hp₂ : p₂.braids = pre.braids)
    (hq₂ : q₂.braids = post.braids) {Ω : a.eval ⟶ b.eval} (f : (p₂.comp ((icTgt u v').comp q₂)).eval ⟶ Ω) :
    (ctxIso p₁ (tlW s η) q₁).hom ≫
      (rebr (p₁.comp ((Word.whiskerL s v').comp q₁)) (p₂.comp ((icSrc u v').comp q₂))
        ((braids_ctx (Word.whiskerL s v') hp₁ hq₁).trans
          ((braids_natR_src pre u post v').symm.trans (braids_ctx (icSrc u v') hp₂ hq₂).symm))).hom ≫
      (ctxIso p₂ (icW' u v') q₂).hom ≫ f =
    (rebr (p₁.comp ((Word.whiskerL s v).comp q₁)) (pre.comp ((icSrc u v).comp post))
        ((braids_ctx (Word.whiskerL s v) hp₁ hq₁).trans (braids_natR_src pre u post v).symm)).hom ≫
      (ctxIso pre (icW' u v) post).hom ≫
      (rebr (pre.comp ((icTgt u v).comp post)) ((pre.comp (Word.whiskerR u t)).comp ((Word.whiskerL s' v).comp post))
        (braids_natR_tgt pre u post v)).hom ≫
      (ctxIso (pre.comp (Word.whiskerR u t)) (tlW s' η) post).hom ≫
      (rebr ((pre.comp (Word.whiskerR u t)).comp ((Word.whiskerL s' v').comp post)) (p₂.comp ((icTgt u v').comp q₂))
        ((braids_natR_tgt pre u post v').symm.trans (braids_ctx (icTgt u v') hp₂ hq₂).symm)).hom ≫ f := by
  rw [ctxIso_hom_align_assoc p₁ pre (tlW s η) q₁ ((Word.whiskerR u t').comp post) hp₁ hq₁,
    ctxIso_hom_align_assoc p₂ pre (icW' u v') q₂ post hp₂ hq₂]
  simp only [rebr_hom_trans_assoc]
  have h := congrArg Iso.hom (icW'_natural_right_rebrConj pre u η post (A := p₁.comp ((Word.whiskerL s v).comp q₁))
    (M := (pre.comp (Word.whiskerR u t)).comp ((Word.whiskerL s' v).comp post)) (M' := pre.comp ((icSrc u v').comp post))
    (C := p₂.comp ((icTgt u v').comp q₂))
    ((braids_ctx (Word.whiskerL s v) hp₁ hq₁).trans (braids_natR_src pre u post v).symm) (braids_natR_tgt pre u post v) rfl
    ((braids_natR_tgt pre u post v').symm.trans (braids_ctx (icTgt u v') hp₂ hq₂).symm) (braids_natR_src pre u post v').symm rfl)
  simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_refl, Iso.refl_hom, Category.id_comp] at h
  rw [reassoc_of% h]

end NatRPrimedBackwards

section HexSSplitPrimed

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
variable (X Y Z : Obj B) {a b t t' : Obj B} (v : Word t t') (p : Word a (((X.tensor Y).tensor Z).tensor t))
  (q : Word ((Z.tensor (X.tensor Y)).tensor t') b)

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xL_tenZ_hexSsplit'_bf₁ : (icSrc (Word.assoc X Y Z) v).braids = (icTgt (Word.assoc X Y Z) v).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xL_tenZ_hexSsplit'_bf₂ : (icSrc (Word.assocInv X Z Y) v).braids = (icTgt (Word.assocInv X Z Y) v).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xL_tenZ_hexSsplit'_bf₃ : (icSrc (Word.assoc Z X Y) v).braids = (icTgt (Word.assoc Z X Y) v).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xL_tenZ_hexSsplit'_br₁ :
    (p.comp ((icSrc (wS₁Tgt X Y Z) v).comp q)).braids =
      ((p.comp (Word.whiskerR (Word.assoc X Y Z) t)).comp ((icSrc (Word.whiskerL X (Word.braid Y Z)) v).comp
        ((Word.whiskerR ((Word.assocInv X Z Y).comp ((Word.whiskerR (Word.braid X Z) Y).comp (Word.assoc Z X Y))) t').comp q))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xL_tenZ_hexSsplit'_br₂ :
    ((p.comp (Word.whiskerR (Word.assoc X Y Z) t)).comp ((icTgt (Word.whiskerL X (Word.braid Y Z)) v).comp
        ((Word.whiskerR ((Word.assocInv X Z Y).comp ((Word.whiskerR (Word.braid X Z) Y).comp (Word.assoc Z X Y))) t').comp q))).braids =
      ((((p.comp (Word.whiskerR (Word.assoc X Y Z) t)).comp (Word.whiskerR (Word.whiskerL X (Word.braid Y Z)) t)).comp
          (Word.whiskerR (Word.assocInv X Z Y) t)).comp
        ((icSrc (Word.whiskerR (Word.braid X Z) Y) v).comp ((Word.whiskerR (Word.assoc Z X Y) t').comp q))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xL_tenZ_hexSsplit'_br₃ :
    ((((p.comp (Word.whiskerR (Word.assoc X Y Z) t)).comp (Word.whiskerR (Word.whiskerL X (Word.braid Y Z)) t)).comp
          (Word.whiskerR (Word.assocInv X Z Y) t)).comp
        ((icTgt (Word.whiskerR (Word.braid X Z) Y) v).comp ((Word.whiskerR (Word.assoc Z X Y) t').comp q))).braids =
      (p.comp ((icTgt (wS₁Tgt X Y Z) v).comp q)).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-- **The hexagon target `wS₁Tgt X Y Z` as the left block of `icW'` splits into its two braided letters**: the block left past `v` is
`X ◁ b_{Y,Z}` left past `v`, then `b_{X,Z} ▷ Y` left past `v`, the three associator moves in the contexts. -/
theorem xL_tenZ_icW'_hexS_split {Ω : a.eval ⟶ b.eval} (f : (p.comp ((icTgt (wS₁Tgt X Y Z) v).comp q)).eval ⟶ Ω) :
    (ctxIso p (icW' (wS₁Tgt X Y Z) v) q).hom ≫ f =
      (rebr _ _ (xL_tenZ_hexSsplit'_br₁ X Y Z v p q)).hom ≫
      (ctxIso (p.comp (Word.whiskerR (Word.assoc X Y Z) t)) (icW' (Word.whiskerL X (Word.braid Y Z)) v)
        ((Word.whiskerR ((Word.assocInv X Z Y).comp ((Word.whiskerR (Word.braid X Z) Y).comp (Word.assoc Z X Y))) t').comp q)).hom ≫
      (rebr _ _ (xL_tenZ_hexSsplit'_br₂ X Y Z v p q)).hom ≫
      (ctxIso (((p.comp (Word.whiskerR (Word.assoc X Y Z) t)).comp (Word.whiskerR (Word.whiskerL X (Word.braid Y Z)) t)).comp
          (Word.whiskerR (Word.assocInv X Z Y) t)) (icW' (Word.whiskerR (Word.braid X Z) Y) v) ((Word.whiskerR (Word.assoc Z X Y) t').comp q)).hom ≫
      (rebr _ _ (xL_tenZ_hexSsplit'_br₃ X Y Z v p q)).hom ≫ f := by
  rw [xL_tenZ_splitL'_hom p (Word.assoc X Y Z) _ v q]
  rw [icW'_braidfree_eq_rebr (Word.assoc X Y Z) v rfl (xL_tenZ_hexSsplit'_bf₁ X Y Z v), ctxIso_rebr]
  rw [xL_tenZ_splitL'_hom (p.comp (Word.whiskerR (Word.assoc X Y Z) t)) (Word.whiskerL X (Word.braid Y Z)) _ v q]
  rw [xL_tenZ_splitL'_hom ((p.comp (Word.whiskerR (Word.assoc X Y Z) t)).comp (Word.whiskerR (Word.whiskerL X (Word.braid Y Z)) t))
    (Word.assocInv X Z Y) _ v q]
  rw [icW'_braidfree_eq_rebr (Word.assocInv X Z Y) v rfl (xL_tenZ_hexSsplit'_bf₂ X Y Z v), ctxIso_rebr]
  rw [xL_tenZ_splitL'_hom (((p.comp (Word.whiskerR (Word.assoc X Y Z) t)).comp (Word.whiskerR (Word.whiskerL X (Word.braid Y Z)) t)).comp
    (Word.whiskerR (Word.assocInv X Z Y) t)) (Word.whiskerR (Word.braid X Z) Y) (Word.assoc Z X Y) v q]
  rw [icW'_braidfree_eq_rebr (Word.assoc Z X Y) v rfl (xL_tenZ_hexSsplit'_bf₃ X Y Z v), ctxIso_rebr]
  simp only [Category.assoc, rebr_hom_trans_assoc]

end HexSSplitPrimed

section HexRSplitPrimedWhiskered

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
variable (Q X Y Z : Obj B) {a b t t' : Obj B} (v : Word t t') (p : Word a ((Q.tensor (X.tensor (Y.tensor Z))).tensor t))
  (q : Word ((Q.tensor ((Y.tensor Z).tensor X)).tensor t') b)

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xL_tenZ_hexRwl'_hs :
    (p.comp ((icSrc (Word.whiskerL Q (wR₁Tgt X Y Z)) v).comp q)).braids = (p.comp ((icSrc (xL_tenZ_hexRwl_U Q X Y Z) v).comp q)).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xL_tenZ_hexRwl'_ht :
    (p.comp ((icTgt (xL_tenZ_hexRwl_U Q X Y Z) v).comp q)).braids = (p.comp ((icTgt (Word.whiskerL Q (wR₁Tgt X Y Z)) v).comp q)).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xL_tenZ_hexRwl'_bf₁ :
    (icSrc (Word.whiskerL Q (Word.assocInv X Y Z)) v).braids = (icTgt (Word.whiskerL Q (Word.assocInv X Y Z)) v).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xL_tenZ_hexRwl'_bf₂ :
    (icSrc (Word.whiskerL Q (Word.assoc Y X Z)) v).braids = (icTgt (Word.whiskerL Q (Word.assoc Y X Z)) v).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xL_tenZ_hexRwl'_bf₃ :
    (icSrc (Word.whiskerL Q (Word.assocInv Y Z X)) v).braids = (icTgt (Word.whiskerL Q (Word.assocInv Y Z X)) v).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xL_tenZ_hexRwl'_br₁ :
    (p.comp ((icSrc (Word.whiskerL Q (wR₁Tgt X Y Z)) v).comp q)).braids =
      ((p.comp (Word.whiskerR (Word.whiskerL Q (Word.assocInv X Y Z)) t)).comp
        ((icSrc (Word.whiskerL Q (Word.whiskerR (Word.braid X Y) Z)) v).comp
          ((Word.whiskerR ((Word.whiskerL Q (Word.assoc Y X Z)).comp ((Word.whiskerL Q (Word.whiskerL Y (Word.braid X Z))).comp
            (Word.whiskerL Q (Word.assocInv Y Z X)))) t').comp q))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xL_tenZ_hexRwl'_br₂ :
    ((p.comp (Word.whiskerR (Word.whiskerL Q (Word.assocInv X Y Z)) t)).comp
        ((icTgt (Word.whiskerL Q (Word.whiskerR (Word.braid X Y) Z)) v).comp
          ((Word.whiskerR ((Word.whiskerL Q (Word.assoc Y X Z)).comp ((Word.whiskerL Q (Word.whiskerL Y (Word.braid X Z))).comp
            (Word.whiskerL Q (Word.assocInv Y Z X)))) t').comp q))).braids =
      ((((p.comp (Word.whiskerR (Word.whiskerL Q (Word.assocInv X Y Z)) t)).comp
          (Word.whiskerR (Word.whiskerL Q (Word.whiskerR (Word.braid X Y) Z)) t)).comp
          (Word.whiskerR (Word.whiskerL Q (Word.assoc Y X Z)) t)).comp
        ((icSrc (Word.whiskerL Q (Word.whiskerL Y (Word.braid X Z))) v).comp
          ((Word.whiskerR (Word.whiskerL Q (Word.assocInv Y Z X)) t').comp q))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xL_tenZ_hexRwl'_br₃ :
    ((((p.comp (Word.whiskerR (Word.whiskerL Q (Word.assocInv X Y Z)) t)).comp
          (Word.whiskerR (Word.whiskerL Q (Word.whiskerR (Word.braid X Y) Z)) t)).comp
          (Word.whiskerR (Word.whiskerL Q (Word.assoc Y X Z)) t)).comp
        ((icTgt (Word.whiskerL Q (Word.whiskerL Y (Word.braid X Z))) v).comp
          ((Word.whiskerR (Word.whiskerL Q (Word.assocInv Y Z X)) t').comp q))).braids =
      (p.comp ((icTgt (Word.whiskerL Q (wR₁Tgt X Y Z)) v).comp q)).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-- **The whiskered hexagon target `Q ◁ wR₁Tgt X Y Z` as the left block of `icW'` splits into its two braided letters**: the block left
past `v` is `Q ◁ (b_{X,Y} ▷ Z)` left past `v`, then `Q ◁ (Y ◁ b_{X,Z})` left past `v`, the three whiskered associator moves in the
contexts (`rebrConj_icW'_congr_left` distributes the whisker, then as `xL_tenZ_icW'_hexR_split`). -/
theorem xL_tenZ_icW'_hexR_split_wl {Ω : a.eval ⟶ b.eval} (f : (p.comp ((icTgt (Word.whiskerL Q (wR₁Tgt X Y Z)) v).comp q)).eval ⟶ Ω) :
    (ctxIso p (icW' (Word.whiskerL Q (wR₁Tgt X Y Z)) v) q).hom ≫ f =
      (rebr _ _ (xL_tenZ_hexRwl'_br₁ Q X Y Z v p q)).hom ≫
      (ctxIso (p.comp (Word.whiskerR (Word.whiskerL Q (Word.assocInv X Y Z)) t)) (icW' (Word.whiskerL Q (Word.whiskerR (Word.braid X Y) Z)) v)
        ((Word.whiskerR ((Word.whiskerL Q (Word.assoc Y X Z)).comp ((Word.whiskerL Q (Word.whiskerL Y (Word.braid X Z))).comp
          (Word.whiskerL Q (Word.assocInv Y Z X)))) t').comp q)).hom ≫
      (rebr _ _ (xL_tenZ_hexRwl'_br₂ Q X Y Z v p q)).hom ≫
      (ctxIso (((p.comp (Word.whiskerR (Word.whiskerL Q (Word.assocInv X Y Z)) t)).comp
          (Word.whiskerR (Word.whiskerL Q (Word.whiskerR (Word.braid X Y) Z)) t)).comp
          (Word.whiskerR (Word.whiskerL Q (Word.assoc Y X Z)) t))
        (icW' (Word.whiskerL Q (Word.whiskerL Y (Word.braid X Z))) v)
        ((Word.whiskerR (Word.whiskerL Q (Word.assocInv Y Z X)) t').comp q)).hom ≫
      (rebr _ _ (xL_tenZ_hexRwl'_br₃ Q X Y Z v p q)).hom ≫ f := by
  rw [xL_tenZ_atom_hom (icW' (Word.whiskerL Q (wR₁Tgt X Y Z)) v) p q (icW' (xL_tenZ_hexRwl_U Q X Y Z) v) p q
    (xL_tenZ_hexRwl'_hs Q X Y Z v p q) (xL_tenZ_hexRwl'_ht Q X Y Z v p q)
    (rebrConj_icW'_congr_left p (xL_tenZ_hexRwl_hu Q X Y Z) v q (id rfl) (id rfl)
      (xL_tenZ_hexRwl'_hs Q X Y Z v p q) (xL_tenZ_hexRwl'_ht Q X Y Z v p q))]
  rw [xL_tenZ_splitL'_hom p (Word.whiskerL Q (Word.assocInv X Y Z)) _ v q]
  rw [icW'_braidfree_eq_rebr (Word.whiskerL Q (Word.assocInv X Y Z)) v rfl (xL_tenZ_hexRwl'_bf₁ Q X Y Z v), ctxIso_rebr]
  rw [xL_tenZ_splitL'_hom (p.comp (Word.whiskerR (Word.whiskerL Q (Word.assocInv X Y Z)) t)) (Word.whiskerL Q (Word.whiskerR (Word.braid X Y) Z)) _ v q]
  rw [xL_tenZ_splitL'_hom ((p.comp (Word.whiskerR (Word.whiskerL Q (Word.assocInv X Y Z)) t)).comp
    (Word.whiskerR (Word.whiskerL Q (Word.whiskerR (Word.braid X Y) Z)) t)) (Word.whiskerL Q (Word.assoc Y X Z)) _ v q]
  rw [icW'_braidfree_eq_rebr (Word.whiskerL Q (Word.assoc Y X Z)) v rfl (xL_tenZ_hexRwl'_bf₂ Q X Y Z v), ctxIso_rebr]
  rw [xL_tenZ_splitL'_hom (((p.comp (Word.whiskerR (Word.whiskerL Q (Word.assocInv X Y Z)) t)).comp
    (Word.whiskerR (Word.whiskerL Q (Word.whiskerR (Word.braid X Y) Z)) t)).comp (Word.whiskerR (Word.whiskerL Q (Word.assoc Y X Z)) t))
    (Word.whiskerL Q (Word.whiskerL Y (Word.braid X Z))) (Word.whiskerL Q (Word.assocInv Y Z X)) v q]
  rw [icW'_braidfree_eq_rebr (Word.whiskerL Q (Word.assocInv Y Z X)) v rfl (xL_tenZ_hexRwl'_bf₃ Q X Y Z v), ctxIso_rebr]
  simp only [Category.assoc, rebr_hom_trans_assoc]

end HexRSplitPrimedWhiskered

end TwoDualizableData

end Cattrace
