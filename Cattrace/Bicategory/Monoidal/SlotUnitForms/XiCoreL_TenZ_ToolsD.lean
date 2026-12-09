import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ_ToolsC
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ_Tools3

/-! # `XiCoreL_TenZ_ToolsD`: the laws of the s1-passing pair steps (G2 acfe, 2026-10-27)

For the TenZ squares where a part letter passes `⟦2▷7⟧` and then the s1 letter `⟦12▷u⟧` (E1.5+6, E2.6+7; D2.5+6 mirrored),
which in frame Z is one passing of `X₁ ◁ ⟦2▷Zb⟧` (xiL/tenz/notes/PLAN.md §9). All generic, all at the hom level:
* `xL_tenZ_natL_hom'`: `icW_natural_left_rebrConj` read backwards with free contexts — `η` on the left block and then `icW u' v`
  is `icW u v` and then `η` after `v` (the twin of `xL_tenZ_natL_hom`, Tools2);
* `xL_tenZ_icW_hexS_split`: the left block `wS₁Tgt X Y Z` of `icW` split into its two braided letters, `b_{X,Z} ▷ Y` first
  (the twin of `xL_tenZ_icW_hexR_split`, ToolsB);
* `xL_tenZ_icW_hexR_split_wl`: `xL_tenZ_icW_hexR_split` for the left block `Q ◁ wR₁Tgt X Y Z` (the whiskered split);
* `xL_tenZ_tl_tr_swap_hom`, `xL_tenZ_tl_tr_swap_hom'`: (C7) `rebrConj_tl_tr_swap` at the hom level in both directions, free contexts;
* `xL_tenZ_icW_wl3_hom`: a652's `xL_tenZ_icW'_wl3_symm_hom` (Tools3) stated with `icW`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section NatLBackwards

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- `icW_natural_left_rebrConj` at the hom level read backwards, with free contexts: `η` on the left block (before `v`) and then
`icW u' v` is `icW u v` and then `η` after `v`. The contexts `p₁ q₁ p₂ q₂` are any braid-equal ones (as in `exchange_free`). -/
theorem xL_tenZ_natL_hom' {a b s s' t t' : Obj B} (pre : Word a (s.tensor t)) {u u' : Word s s'} (η : u.eval ≅ u'.eval) (v : Word t t')
    (post : Word (s'.tensor t') b) (p₁ : Word a (s.tensor t)) (q₁ : Word (s'.tensor t) b) (p₂ : Word a (s.tensor t))
    (q₂ : Word (s'.tensor t') b) (hp₁ : p₁.braids = pre.braids) (hq₁ : q₁.braids = ((Word.whiskerL s' v).comp post).braids)
    (hp₂ : p₂.braids = pre.braids) (hq₂ : q₂.braids = post.braids) {Ω : a.eval ⟶ b.eval}
    (f : (p₂.comp ((icSrc u' v).comp q₂)).eval ⟶ Ω) :
    (ctxIso p₁ (trW η t) q₁).hom ≫
      (rebr (p₁.comp ((Word.whiskerR u' t).comp q₁)) (p₂.comp ((icTgt u' v).comp q₂))
        ((braids_ctx (Word.whiskerR u' t) hp₁ hq₁).trans
          ((braids_nat_src pre v post u').symm.trans (braids_ctx (icTgt u' v) hp₂ hq₂).symm))).hom ≫
      (ctxIso p₂ (icW u' v) q₂).hom ≫ f =
    (rebr (p₁.comp ((Word.whiskerR u t).comp q₁)) (pre.comp ((icTgt u v).comp post))
        ((braids_ctx (Word.whiskerR u t) hp₁ hq₁).trans (braids_nat_src pre v post u).symm)).hom ≫
      (ctxIso pre (icW u v) post).hom ≫
      (rebr (pre.comp ((icSrc u v).comp post)) ((pre.comp (Word.whiskerL s v)).comp ((Word.whiskerR u t').comp post))
        (braids_nat_tgt pre v post u)).hom ≫
      (ctxIso (pre.comp (Word.whiskerL s v)) (trW η t') post).hom ≫
      (rebr ((pre.comp (Word.whiskerL s v)).comp ((Word.whiskerR u' t').comp post)) (p₂.comp ((icSrc u' v).comp q₂))
        ((braids_nat_tgt pre v post u').symm.trans (braids_ctx (icSrc u' v) hp₂ hq₂).symm)).hom ≫ f := by
  rw [ctxIso_hom_align_assoc p₁ pre (trW η t) q₁ ((Word.whiskerL s' v).comp post) hp₁ hq₁,
    ctxIso_hom_align_assoc p₂ pre (icW u' v) q₂ post hp₂ hq₂]
  simp only [rebr_hom_trans_assoc]
  have h := congrArg Iso.hom (icW_natural_left_rebrConj pre η v post (A := p₁.comp ((Word.whiskerR u t).comp q₁))
    (M := (pre.comp (Word.whiskerL s v)).comp ((Word.whiskerR u t').comp post)) (M' := pre.comp ((icTgt u' v).comp post))
    (C := p₂.comp ((icSrc u' v).comp q₂))
    ((braids_ctx (Word.whiskerR u t) hp₁ hq₁).trans (braids_nat_src pre v post u).symm) (braids_nat_tgt pre v post u) rfl
    ((braids_nat_tgt pre v post u').symm.trans (braids_ctx (icSrc u' v) hp₂ hq₂).symm) (braids_nat_src pre v post u').symm rfl)
  simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_refl, Iso.refl_hom, Category.id_comp] at h
  rw [reassoc_of% h]

end NatLBackwards

section HexSSplit

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
variable (X Y Z : Obj B) {a b t t' : Obj B} (v : Word t t') (p : Word a (((X.tensor Y).tensor Z).tensor t))
  (q : Word ((Z.tensor (X.tensor Y)).tensor t') b)

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
/-- Braids for `xL_tenZ_icW_hexS_split`: the `wS₁Tgt` left block split into its two braided letters, the three moves in the context. -/
theorem xL_tenZ_hexSsplit_br₁ :
    (p.comp ((icTgt (wS₁Tgt X Y Z) v).comp q)).braids =
      ((((p.comp (Word.whiskerR (Word.assoc X Y Z) t)).comp (Word.whiskerR (Word.whiskerL X (Word.braid Y Z)) t)).comp
          (Word.whiskerR (Word.assocInv X Z Y) t)).comp
        ((icTgt (Word.whiskerR (Word.braid X Z) Y) v).comp ((Word.whiskerR (Word.assoc Z X Y) t').comp q))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xL_tenZ_hexSsplit_br₂ :
    ((((p.comp (Word.whiskerR (Word.assoc X Y Z) t)).comp (Word.whiskerR (Word.whiskerL X (Word.braid Y Z)) t)).comp
          (Word.whiskerR (Word.assocInv X Z Y) t)).comp
        ((icSrc (Word.whiskerR (Word.braid X Z) Y) v).comp ((Word.whiskerR (Word.assoc Z X Y) t').comp q))).braids =
      ((p.comp (Word.whiskerR (Word.assoc X Y Z) t)).comp ((icTgt (Word.whiskerL X (Word.braid Y Z)) v).comp
        ((Word.whiskerR ((Word.assocInv X Z Y).comp ((Word.whiskerR (Word.braid X Z) Y).comp (Word.assoc Z X Y))) t').comp q))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xL_tenZ_hexSsplit_br₃ :
    ((p.comp (Word.whiskerR (Word.assoc X Y Z) t)).comp ((icSrc (Word.whiskerL X (Word.braid Y Z)) v).comp
        ((Word.whiskerR ((Word.assocInv X Z Y).comp ((Word.whiskerR (Word.braid X Z) Y).comp (Word.assoc Z X Y))) t').comp q))).braids =
      (p.comp ((icSrc (wS₁Tgt X Y Z) v).comp q)).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
/-- The three associator moves of `wS₁Tgt X Y Z` are braid-free left blocks of an interchange. -/
theorem xL_tenZ_hexSsplit_bf₁ : (icTgt (Word.assoc X Y Z) v).braids = (icSrc (Word.assoc X Y Z) v).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xL_tenZ_hexSsplit_bf₂ : (icTgt (Word.assocInv X Z Y) v).braids = (icSrc (Word.assocInv X Z Y) v).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xL_tenZ_hexSsplit_bf₃ : (icTgt (Word.assoc Z X Y) v).braids = (icSrc (Word.assoc Z X Y) v).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-- **The hexagon target `wS₁Tgt X Y Z` as the left block of an interchange splits into its two braided letters**: `v` left past
`wS₁Tgt X Y Z` is `v` left past `b_{X,Z} ▷ Y` and then past `X ◁ b_{Y,Z}`, the three associator moves in the contexts
(`icW_comp_left` four times, the braid-free pieces bookkeeping; the twin of `xL_tenZ_icW_hexR_split`). -/
theorem xL_tenZ_icW_hexS_split {Ω : a.eval ⟶ b.eval} (f : (p.comp ((icSrc (wS₁Tgt X Y Z) v).comp q)).eval ⟶ Ω) :
    (ctxIso p (icW (wS₁Tgt X Y Z) v) q).hom ≫ f =
      (rebr _ _ (xL_tenZ_hexSsplit_br₁ X Y Z v p q)).hom ≫
      (ctxIso (((p.comp (Word.whiskerR (Word.assoc X Y Z) t)).comp (Word.whiskerR (Word.whiskerL X (Word.braid Y Z)) t)).comp
          (Word.whiskerR (Word.assocInv X Z Y) t)) (icW (Word.whiskerR (Word.braid X Z) Y) v) ((Word.whiskerR (Word.assoc Z X Y) t').comp q)).hom ≫
      (rebr _ _ (xL_tenZ_hexSsplit_br₂ X Y Z v p q)).hom ≫
      (ctxIso (p.comp (Word.whiskerR (Word.assoc X Y Z) t)) (icW (Word.whiskerL X (Word.braid Y Z)) v)
        ((Word.whiskerR ((Word.assocInv X Z Y).comp ((Word.whiskerR (Word.braid X Z) Y).comp (Word.assoc Z X Y))) t').comp q)).hom ≫
      (rebr _ _ (xL_tenZ_hexSsplit_br₃ X Y Z v p q)).hom ≫ f := by
  rw [xL_tenZ_compL_hom p (Word.assoc X Y Z) _ v q]
  rw [icW_braidfree_eq_rebr v (Word.assoc X Y Z) rfl (xL_tenZ_hexSsplit_bf₁ X Y Z v), ctxIso_rebr]
  rw [xL_tenZ_compL_hom (p.comp (Word.whiskerR (Word.assoc X Y Z) t)) (Word.whiskerL X (Word.braid Y Z)) _ v q]
  rw [xL_tenZ_compL_hom ((p.comp (Word.whiskerR (Word.assoc X Y Z) t)).comp (Word.whiskerR (Word.whiskerL X (Word.braid Y Z)) t))
    (Word.assocInv X Z Y) _ v q]
  rw [icW_braidfree_eq_rebr v (Word.assocInv X Z Y) rfl (xL_tenZ_hexSsplit_bf₂ X Y Z v), ctxIso_rebr]
  rw [xL_tenZ_compL_hom (((p.comp (Word.whiskerR (Word.assoc X Y Z) t)).comp (Word.whiskerR (Word.whiskerL X (Word.braid Y Z)) t)).comp
    (Word.whiskerR (Word.assocInv X Z Y) t)) (Word.whiskerR (Word.braid X Z) Y) (Word.assoc Z X Y) v q]
  rw [icW_braidfree_eq_rebr v (Word.assoc Z X Y) rfl (xL_tenZ_hexSsplit_bf₃ X Y Z v), ctxIso_rebr]
  simp only [Category.assoc, rebr_hom_trans_assoc]

end HexSSplit

section HexRSplitWhiskered

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
variable (Q X Y Z : Obj B) {a b t t' : Obj B} (v : Word t t') (p : Word a ((Q.tensor (X.tensor (Y.tensor Z))).tensor t))
  (q : Word ((Q.tensor ((Y.tensor Z).tensor X)).tensor t') b)

/-- The left block `Q ◁ wR₁Tgt X Y Z` with the whisker distributed over its five letters. -/
abbrev xL_tenZ_hexRwl_U : Word (Q.tensor (X.tensor (Y.tensor Z))) (Q.tensor ((Y.tensor Z).tensor X)) :=
  (Word.whiskerL Q (Word.assocInv X Y Z)).comp ((Word.whiskerL Q (Word.whiskerR (Word.braid X Y) Z)).comp
    ((Word.whiskerL Q (Word.assoc Y X Z)).comp ((Word.whiskerL Q (Word.whiskerL Y (Word.braid X Z))).comp
      (Word.whiskerL Q (Word.assocInv Y Z X)))))

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xL_tenZ_hexRwl_hu : (Word.whiskerL Q (wR₁Tgt X Y Z)).braids = (xL_tenZ_hexRwl_U Q X Y Z).braids := by
  simp only [Word.braids, Word.braidsAux, List.nil_append, List.append_nil]
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xL_tenZ_hexRwl_hs :
    (p.comp ((icTgt (Word.whiskerL Q (wR₁Tgt X Y Z)) v).comp q)).braids = (p.comp ((icTgt (xL_tenZ_hexRwl_U Q X Y Z) v).comp q)).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xL_tenZ_hexRwl_ht :
    (p.comp ((icSrc (xL_tenZ_hexRwl_U Q X Y Z) v).comp q)).braids = (p.comp ((icSrc (Word.whiskerL Q (wR₁Tgt X Y Z)) v).comp q)).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
/-- Braids for `xL_tenZ_icW_hexR_split_wl`. -/
theorem xL_tenZ_hexRwl_br₁ :
    (p.comp ((icTgt (Word.whiskerL Q (wR₁Tgt X Y Z)) v).comp q)).braids =
      ((((p.comp (Word.whiskerR (Word.whiskerL Q (Word.assocInv X Y Z)) t)).comp
          (Word.whiskerR (Word.whiskerL Q (Word.whiskerR (Word.braid X Y) Z)) t)).comp
          (Word.whiskerR (Word.whiskerL Q (Word.assoc Y X Z)) t)).comp
        ((icTgt (Word.whiskerL Q (Word.whiskerL Y (Word.braid X Z))) v).comp
          ((Word.whiskerR (Word.whiskerL Q (Word.assocInv Y Z X)) t').comp q))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xL_tenZ_hexRwl_br₂ :
    ((((p.comp (Word.whiskerR (Word.whiskerL Q (Word.assocInv X Y Z)) t)).comp
          (Word.whiskerR (Word.whiskerL Q (Word.whiskerR (Word.braid X Y) Z)) t)).comp
          (Word.whiskerR (Word.whiskerL Q (Word.assoc Y X Z)) t)).comp
        ((icSrc (Word.whiskerL Q (Word.whiskerL Y (Word.braid X Z))) v).comp
          ((Word.whiskerR (Word.whiskerL Q (Word.assocInv Y Z X)) t').comp q))).braids =
      ((p.comp (Word.whiskerR (Word.whiskerL Q (Word.assocInv X Y Z)) t)).comp
        ((icTgt (Word.whiskerL Q (Word.whiskerR (Word.braid X Y) Z)) v).comp
          ((Word.whiskerR ((Word.whiskerL Q (Word.assoc Y X Z)).comp ((Word.whiskerL Q (Word.whiskerL Y (Word.braid X Z))).comp
            (Word.whiskerL Q (Word.assocInv Y Z X)))) t').comp q))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xL_tenZ_hexRwl_br₃ :
    ((p.comp (Word.whiskerR (Word.whiskerL Q (Word.assocInv X Y Z)) t)).comp
        ((icSrc (Word.whiskerL Q (Word.whiskerR (Word.braid X Y) Z)) v).comp
          ((Word.whiskerR ((Word.whiskerL Q (Word.assoc Y X Z)).comp ((Word.whiskerL Q (Word.whiskerL Y (Word.braid X Z))).comp
            (Word.whiskerL Q (Word.assocInv Y Z X)))) t').comp q))).braids =
      (p.comp ((icSrc (Word.whiskerL Q (wR₁Tgt X Y Z)) v).comp q)).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
/-- The three whiskered associator moves are braid-free left blocks of an interchange. -/
theorem xL_tenZ_hexRwl_bf₁ :
    (icTgt (Word.whiskerL Q (Word.assocInv X Y Z)) v).braids = (icSrc (Word.whiskerL Q (Word.assocInv X Y Z)) v).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xL_tenZ_hexRwl_bf₂ :
    (icTgt (Word.whiskerL Q (Word.assoc Y X Z)) v).braids = (icSrc (Word.whiskerL Q (Word.assoc Y X Z)) v).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xL_tenZ_hexRwl_bf₃ :
    (icTgt (Word.whiskerL Q (Word.assocInv Y Z X)) v).braids = (icSrc (Word.whiskerL Q (Word.assocInv Y Z X)) v).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-- **The whiskered hexagon target `Q ◁ wR₁Tgt X Y Z` as the left block of an interchange splits into its two braided letters**:
`v` left past `Q ◁ wR₁Tgt X Y Z` is `v` left past `Q ◁ (Y ◁ b_{X,Z})` and then past `Q ◁ (b_{X,Y} ▷ Z)`, the three whiskered
associator moves in the contexts (`xL_tenZ_icW_congrL` distributes the whisker, then as `xL_tenZ_icW_hexR_split`). -/
theorem xL_tenZ_icW_hexR_split_wl {Ω : a.eval ⟶ b.eval} (f : (p.comp ((icSrc (Word.whiskerL Q (wR₁Tgt X Y Z)) v).comp q)).eval ⟶ Ω) :
    (ctxIso p (icW (Word.whiskerL Q (wR₁Tgt X Y Z)) v) q).hom ≫ f =
      (rebr _ _ (xL_tenZ_hexRwl_br₁ Q X Y Z v p q)).hom ≫
      (ctxIso (((p.comp (Word.whiskerR (Word.whiskerL Q (Word.assocInv X Y Z)) t)).comp
          (Word.whiskerR (Word.whiskerL Q (Word.whiskerR (Word.braid X Y) Z)) t)).comp
          (Word.whiskerR (Word.whiskerL Q (Word.assoc Y X Z)) t))
        (icW (Word.whiskerL Q (Word.whiskerL Y (Word.braid X Z))) v)
        ((Word.whiskerR (Word.whiskerL Q (Word.assocInv Y Z X)) t').comp q)).hom ≫
      (rebr _ _ (xL_tenZ_hexRwl_br₂ Q X Y Z v p q)).hom ≫
      (ctxIso (p.comp (Word.whiskerR (Word.whiskerL Q (Word.assocInv X Y Z)) t)) (icW (Word.whiskerL Q (Word.whiskerR (Word.braid X Y) Z)) v)
        ((Word.whiskerR ((Word.whiskerL Q (Word.assoc Y X Z)).comp ((Word.whiskerL Q (Word.whiskerL Y (Word.braid X Z))).comp
          (Word.whiskerL Q (Word.assocInv Y Z X)))) t').comp q)).hom ≫
      (rebr _ _ (xL_tenZ_hexRwl_br₃ Q X Y Z v p q)).hom ≫ f := by
  rw [xL_tenZ_atom_hom (icW (Word.whiskerL Q (wR₁Tgt X Y Z)) v) p q (icW (xL_tenZ_hexRwl_U Q X Y Z) v) p q
    (xL_tenZ_hexRwl_hs Q X Y Z v p q) (xL_tenZ_hexRwl_ht Q X Y Z v p q)
    (xL_tenZ_icW_congrL p (Word.whiskerL Q (wR₁Tgt X Y Z)) (xL_tenZ_hexRwl_U Q X Y Z) v q (xL_tenZ_hexRwl_hu Q X Y Z) (id rfl) (id rfl)
      (xL_tenZ_hexRwl_hs Q X Y Z v p q) (xL_tenZ_hexRwl_ht Q X Y Z v p q))]
  rw [xL_tenZ_compL_hom p (Word.whiskerL Q (Word.assocInv X Y Z)) _ v q]
  rw [icW_braidfree_eq_rebr v (Word.whiskerL Q (Word.assocInv X Y Z)) rfl (xL_tenZ_hexRwl_bf₁ Q X Y Z v), ctxIso_rebr]
  rw [xL_tenZ_compL_hom (p.comp (Word.whiskerR (Word.whiskerL Q (Word.assocInv X Y Z)) t)) (Word.whiskerL Q (Word.whiskerR (Word.braid X Y) Z)) _ v q]
  rw [xL_tenZ_compL_hom ((p.comp (Word.whiskerR (Word.whiskerL Q (Word.assocInv X Y Z)) t)).comp
    (Word.whiskerR (Word.whiskerL Q (Word.whiskerR (Word.braid X Y) Z)) t)) (Word.whiskerL Q (Word.assoc Y X Z)) _ v q]
  rw [icW_braidfree_eq_rebr v (Word.whiskerL Q (Word.assoc Y X Z)) rfl (xL_tenZ_hexRwl_bf₂ Q X Y Z v), ctxIso_rebr]
  rw [xL_tenZ_compL_hom (((p.comp (Word.whiskerR (Word.whiskerL Q (Word.assocInv X Y Z)) t)).comp
    (Word.whiskerR (Word.whiskerL Q (Word.whiskerR (Word.braid X Y) Z)) t)).comp (Word.whiskerR (Word.whiskerL Q (Word.assoc Y X Z)) t))
    (Word.whiskerL Q (Word.whiskerL Y (Word.braid X Z))) (Word.whiskerL Q (Word.assocInv Y Z X)) v q]
  rw [icW_braidfree_eq_rebr v (Word.whiskerL Q (Word.assocInv Y Z X)) rfl (xL_tenZ_hexRwl_bf₃ Q X Y Z v), ctxIso_rebr]
  simp only [Category.assoc, rebr_hom_trans_assoc]

end HexRSplitWhiskered

section TlTrSwapHom

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
variable (P Q : Obj B) {a b m n : Obj B}

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xL_tenZ_tltr_brq (q : Word ((P.tensor n).tensor Q) b) :
    q.braids = ((Word.assoc P n Q).comp ((Word.assocInv P n Q).comp q)).braids := by
  simp only [Word.braids, Word.braidsAux, List.nil_append]
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xL_tenZ_tltr_brp (p : Word a (P.tensor (m.tensor Q))) :
    p.braids = ((p.comp (Word.assocInv P m Q)).comp (Word.assoc P m Q)).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_nil]
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xL_tenZ_tltr_br₁ (w : Word m n) (p : Word a ((P.tensor m).tensor Q)) (q : Word ((P.tensor n).tensor Q) b) :
    (p.comp ((Word.whiskerR (Word.whiskerL P w) Q).comp q)).braids =
      ((p.comp (Word.assoc P m Q)).comp ((Word.whiskerL P (Word.whiskerR w Q)).comp ((Word.assocInv P n Q).comp q))).braids := by
  simp only [Word.braids, Word.braidsAux, List.nil_append, List.append_nil]
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xL_tenZ_tltr_br₂ (w : Word m n) (p : Word a ((P.tensor m).tensor Q)) (q : Word ((P.tensor n).tensor Q) b) :
    ((p.comp (Word.assoc P m Q)).comp ((Word.whiskerL P (Word.whiskerR w Q)).comp ((Word.assocInv P n Q).comp q))).braids =
      (p.comp ((Word.whiskerR (Word.whiskerL P w) Q).comp q)).braids := by
  simp only [Word.braids, Word.braidsAux, List.nil_append, List.append_nil]
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xL_tenZ_tltr_br₁' (w : Word m n) (p : Word a (P.tensor (m.tensor Q))) (q : Word (P.tensor (n.tensor Q)) b) :
    (p.comp ((Word.whiskerL P (Word.whiskerR w Q)).comp q)).braids =
      ((p.comp (Word.assocInv P m Q)).comp ((Word.whiskerR (Word.whiskerL P w) Q).comp ((Word.assoc P n Q).comp q))).braids := by
  simp only [Word.braids, Word.braidsAux, List.nil_append, List.append_nil]
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xL_tenZ_tltr_br₂' (w : Word m n) (p : Word a (P.tensor (m.tensor Q))) (q : Word (P.tensor (n.tensor Q)) b) :
    ((p.comp (Word.assocInv P m Q)).comp ((Word.whiskerR (Word.whiskerL P w) Q).comp ((Word.assoc P n Q).comp q))).braids =
      (p.comp ((Word.whiskerL P (Word.whiskerR w Q)).comp q)).braids := by
  simp only [Word.braids, Word.braidsAux, List.nil_append, List.append_nil]

variable {ws wt : Word m n} (η : ws.eval ≅ wt.eval)

/-- (C7) at the hom level, forwards: `(U_P ⊗ η) ⊗ U_Q` in any context is `U_P ⊗ (η ⊗ U_Q)` in the context moved across the
associators (`rebrConj_tl_tr_swap` with the inverse associator pair inserted into the context). -/
theorem xL_tenZ_tl_tr_swap_hom (p : Word a ((P.tensor m).tensor Q)) (q : Word ((P.tensor n).tensor Q) b) {Ω : a.eval ⟶ b.eval}
    (f : (p.comp ((Word.whiskerR (Word.whiskerL P wt) Q).comp q)).eval ⟶ Ω) :
    (ctxIso p (trW (tlW P η) Q) q).hom ≫ f =
      (rebr _ _ (xL_tenZ_tltr_br₁ P Q ws p q)).hom ≫
      (ctxIso (p.comp (Word.assoc P m Q)) (tlW P (trW η Q)) ((Word.assocInv P n Q).comp q)).hom ≫
      (rebr _ _ (xL_tenZ_tltr_br₂ P Q wt p q)).hom ≫ f := by
  rw [ctxIso_hom_align_assoc p p (trW (tlW P η) Q) q ((Word.assoc P n Q).comp ((Word.assocInv P n Q).comp q)) rfl
    (xL_tenZ_tltr_brq P Q q)]
  rw [xL_tenZ_atom_hom (trW (tlW P η) Q) p ((Word.assoc P n Q).comp ((Word.assocInv P n Q).comp q)) (tlW P (trW η Q))
    (p.comp (Word.assoc P m Q)) ((Word.assocInv P n Q).comp q) _ _
    (rebrConj_tl_tr_swap η P Q p ((Word.assocInv P n Q).comp q) (id rfl) (id rfl))]
  simp only [rebr_hom_trans_assoc]

/-- (C7) at the hom level, backwards: `U_P ⊗ (η ⊗ U_Q)` in any context is `(U_P ⊗ η) ⊗ U_Q` in the context moved across the
associators. -/
theorem xL_tenZ_tl_tr_swap_hom' (p : Word a (P.tensor (m.tensor Q))) (q : Word (P.tensor (n.tensor Q)) b) {Ω : a.eval ⟶ b.eval}
    (f : (p.comp ((Word.whiskerL P (Word.whiskerR wt Q)).comp q)).eval ⟶ Ω) :
    (ctxIso p (tlW P (trW η Q)) q).hom ≫ f =
      (rebr _ _ (xL_tenZ_tltr_br₁' P Q ws p q)).hom ≫
      (ctxIso (p.comp (Word.assocInv P m Q)) (trW (tlW P η) Q) ((Word.assoc P n Q).comp q)).hom ≫
      (rebr _ _ (xL_tenZ_tltr_br₂' P Q wt p q)).hom ≫ f := by
  rw [ctxIso_hom_align_assoc p ((p.comp (Word.assocInv P m Q)).comp (Word.assoc P m Q)) (tlW P (trW η Q)) q q
    (xL_tenZ_tltr_brp P Q p) rfl]
  rw [xL_tenZ_atom_hom (tlW P (trW η Q)) ((p.comp (Word.assocInv P m Q)).comp (Word.assoc P m Q)) q (trW (tlW P η) Q)
    (p.comp (Word.assocInv P m Q)) ((Word.assoc P n Q).comp q) _ _
    (rebrConj_tl_tr_swap η P Q (p.comp (Word.assocInv P m Q)) q (braids_swap_tl_tr _ ws q).symm (braids_swap_tl_tr _ wt q)).symm]
  simp only [rebr_hom_trans_assoc]

end TlTrSwapHom

section Wl3

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
variable {a b s s' t t' : Obj B} (P₁ P₂ P₃ : Obj B) (u : Word s s') (v : Word t t')
  (pre : Word a ((P₁.tensor (P₂.tensor (P₃.tensor s))).tensor t)) (post : Word ((P₁.tensor (P₂.tensor (P₃.tensor s'))).tensor t') b)

/-- a652's outer-whisker law for the inverse letters (`xL_tenZ_icW'_wl3_symm_hom`, Tools3) stated with `icW`: the swap atom
`icW (P₁ ◁ (P₂ ◁ (P₃ ◁ u))) v` in its context is the nested atom `U_{P₁} ⊗ (U_{P₂} ⊗ (U_{P₃} ⊗ icW u v))` in the canonical context. -/
theorem xL_tenZ_icW_wl3_hom {Ω : a.eval ⟶ b.eval}
    (f : (pre.comp ((icSrc (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ u))) v).comp post)).eval ⟶ Ω) :
    (ctxIso pre (icW (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ u))) v) post).hom ≫ f =
      (rebr _ _ (xL_tenZ_wl3_brT P₁ P₂ P₃ u v pre post).symm).hom ≫
        (ctxIso (xL_tenZ_wl3Pre P₁ P₂ P₃ pre) (tlW P₁ (tlW P₂ (tlW P₃ (icW u v)))) (xL_tenZ_wl3Post P₁ P₂ P₃ post)).hom ≫
        (rebr _ _ (xL_tenZ_wl3_brS P₁ P₂ P₃ u v pre post).symm).hom ≫ f := by
  have h := xL_tenZ_icW'_wl3_symm_hom P₁ P₂ P₃ u v pre post f
  simp only [icW'_symm] at h
  exact h

end Wl3

end TwoDualizableData

end Cattrace
