import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ_Tools2

/-! # `XiCoreL_TenZ_ToolsB`: the hom form of aed0's left-block splitting of `icW'` (G2 acfe, 2026-10-27)

`xL_tenZ_splitL'_hom`: `icW'_split_left_rebrConj` (XiIcLeftTools) at the hom level on its own stations — the mover `u₁ ⊙ u₂` of a
block interchange passes the block as `u₁` then `u₂`. Used at the boundary sites of the TenZ squares to peel the braid-free move
off the conversion's mover `⟦1▷u⟧ = b_{X₁,u} ⊙ a_{X₅,X₆,X₁}`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section SplitLeftPrimed

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

theorem xL_tenZ_splitL'_hom {a b s s' s'' t t' : Obj B} (pre : Word a (s.tensor t)) (u₁ : Word s s') (u₂ : Word s' s'') (v : Word t t')
    (post : Word (s''.tensor t') b) :
    (ctxIso pre (icW' (u₁.comp u₂) v) post).hom =
      (rebr (pre.comp ((icSrc (u₁.comp u₂) v).comp post)) (icTgt₂ pre u₁ u₂ v post) (braids_icTgt₂ pre u₁ u₂ v post).symm).hom ≫
        (ctxIso pre (icW' u₁ v) ((Word.whiskerR u₂ t').comp post)).hom ≫
        (rebr (icSrc₂ pre u₁ u₂ v post) (icTgt₁ pre u₁ u₂ v post) (braids_icTgt₁ pre u₁ u₂ v post).symm).hom ≫
        (ctxIso (pre.comp (Word.whiskerR u₁ t)) (icW' u₂ v) post).hom ≫
        (rebr (icSrc₁ pre u₁ u₂ v post) (pre.comp ((icTgt (u₁.comp u₂) v).comp post)) (braids_icSrc₁ pre u₁ u₂ v post).symm).hom := by
  have h := congrArg Iso.hom (icW'_split_left_rebrConj pre u₁ u₂ v post (A := pre.comp ((icSrc (u₁.comp u₂) v).comp post))
    (M := icSrc₂ pre u₁ u₂ v post) (C := pre.comp ((icTgt (u₁.comp u₂) v).comp post)) rfl rfl rfl (braids_icTgt₁ pre u₁ u₂ v post).symm)
  simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_refl, Iso.refl_hom, Category.id_comp, Category.comp_id] at h
  exact h

end SplitLeftPrimed

section RebrackLeft

variable {B : Type u}
variable {a b s s₁ s₂ s' t t' : Obj B} (m₁ : Word s s₁) (c : Word s₁ s₂) (m₂ : Word s₂ s') (u' : Word s s') (v : Word t t')
  (p₁ : Word a (s.tensor t)) (q₁ : Word (s'.tensor t') b)

/-- Braids: the left block `u'` of an interchange replaced by `m₁ ⊙ c ⊙ m₂` with `m₁`, `m₂` braid-free and `u' ≈ m₁ ⊙ c ⊙ m₂`,
the moves going into the context — the `icTgt` side. -/
theorem xL_tenZ_rebrackL_br₁ (hm₁ : m₁.braids = []) (hm₂ : m₂.braids = []) (e₁ : (icTgt m₁ v).braids = (icSrc m₁ v).braids)
    (e₂ : (icTgt m₂ v).braids = (icSrc m₂ v).braids) (hu : u'.braids = (m₁.comp (c.comp m₂)).braids) :
    (p₁.comp ((icTgt u' v).comp q₁)).braids =
      ((p₁.comp (Word.whiskerR m₁ t)).comp ((icTgt c v).comp ((Word.whiskerR m₂ t').comp q₁))).braids := by
  have hm₁' : m₁.braidsAux [] = [] := hm₁
  have hm₂' : m₂.braidsAux [] = [] := hm₂
  have hv₂ : v.braidsAux s'.strands = v.braidsAux s₂.strands := by
    simpa only [Word.braids, Word.braidsAux, hm₂', List.nil_append, List.append_nil] using e₂
  have hu' : u'.braidsAux [] = (m₁.comp (c.comp m₂)).braidsAux [] := hu
  simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil, hm₁', hm₂', hv₂, hu']

/-- The same on the `icSrc` side. -/
theorem xL_tenZ_rebrackL_br₂ (hm₁ : m₁.braids = []) (hm₂ : m₂.braids = []) (e₁ : (icTgt m₁ v).braids = (icSrc m₁ v).braids)
    (e₂ : (icTgt m₂ v).braids = (icSrc m₂ v).braids) (hu : u'.braids = (m₁.comp (c.comp m₂)).braids) :
    ((p₁.comp (Word.whiskerR m₁ t)).comp ((icSrc c v).comp ((Word.whiskerR m₂ t').comp q₁))).braids =
      (p₁.comp ((icSrc u' v).comp q₁)).braids := by
  have hm₁' : m₁.braidsAux [] = [] := hm₁
  have hm₂' : m₂.braidsAux [] = [] := hm₂
  have hv₁ : v.braidsAux s₁.strands = v.braidsAux s.strands := by
    simpa only [Word.braids, Word.braidsAux, hm₁', List.nil_append, List.append_nil] using e₁
  have hu' : u'.braidsAux [] = (m₁.comp (c.comp m₂)).braidsAux [] := hu
  simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil, hm₁', hm₂', hv₁, hu']

end RebrackLeft

section RebrackLeftHom

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
variable {a b s s₁ s₂ s' t t' : Obj B} (m₁ : Word s s₁) (c : Word s₁ s₂) (m₂ : Word s₂ s') (u' : Word s s') (v : Word t t')
  (p₁ : Word a (s.tensor t)) (q₁ : Word (s'.tensor t') b)

/-- **Re-bracketing the left block of an interchange, long to short**: `icW u' v` in any context, where `u' ≈ m₁ ⊙ c ⊙ m₂` with
braid-free moves `m₁`, `m₂`, is `icW c v` in the context extended by the moves (the output context is built from the input one:
no new words). -/
theorem xL_tenZ_rebrackL_long (hm₁ : m₁.braids = []) (hm₂ : m₂.braids = []) (e₁ : (icTgt m₁ v).braids = (icSrc m₁ v).braids)
    (e₂ : (icTgt m₂ v).braids = (icSrc m₂ v).braids) (hu : u'.braids = (m₁.comp (c.comp m₂)).braids)
    {Ω : a.eval ⟶ b.eval} (f : (p₁.comp ((icSrc u' v).comp q₁)).eval ⟶ Ω) :
    (ctxIso p₁ (icW u' v) q₁).hom ≫ f =
      (rebr _ _ (xL_tenZ_rebrackL_br₁ m₁ c m₂ u' v p₁ q₁ hm₁ hm₂ e₁ e₂ hu)).hom ≫
      (ctxIso (p₁.comp (Word.whiskerR m₁ t)) (icW c v) ((Word.whiskerR m₂ t').comp q₁)).hom ≫
      (rebr _ _ (xL_tenZ_rebrackL_br₂ m₁ c m₂ u' v p₁ q₁ hm₁ hm₂ e₁ e₂ hu)).hom ≫ f := by
  have hs : (p₁.comp ((icTgt u' v).comp q₁)).braids = (p₁.comp ((icTgt (m₁.comp (c.comp m₂)) v).comp q₁)).braids := by
    have hu' : u'.braidsAux [] = (m₁.comp (c.comp m₂)).braidsAux [] := hu
    simp only [Word.braids, Word.braidsAux, List.append_assoc, hu']
  have ht : (p₁.comp ((icSrc (m₁.comp (c.comp m₂)) v).comp q₁)).braids = (p₁.comp ((icSrc u' v).comp q₁)).braids := by
    have hu' : u'.braidsAux [] = (m₁.comp (c.comp m₂)).braidsAux [] := hu
    simp only [Word.braids, Word.braidsAux, List.append_assoc, hu']
  rw [xL_tenZ_atom_hom (icW u' v) p₁ q₁ (icW (m₁.comp (c.comp m₂)) v) p₁ q₁ hs ht
      (xL_tenZ_icW_congrL p₁ u' (m₁.comp (c.comp m₂)) v q₁ hu rfl rfl hs ht)]
  rw [xL_tenZ_atom_hom (icW (m₁.comp (c.comp m₂)) v) p₁ q₁ (icW c v) (p₁.comp (Word.whiskerR m₁ t)) ((Word.whiskerR m₂ t').comp q₁)
      (hs.symm.trans (xL_tenZ_rebrackL_br₁ m₁ c m₂ u' v p₁ q₁ hm₁ hm₂ e₁ e₂ hu))
      ((xL_tenZ_rebrackL_br₂ m₁ c m₂ u' v p₁ q₁ hm₁ hm₂ e₁ e₂ hu).trans ht.symm)
      (xL_tenZ_icW_moves p₁ m₁ c m₂ v q₁ hm₁ hm₂ e₁ e₂ rfl rfl _ _)]
  simp only [Category.assoc, rebr_hom_trans_assoc]

end RebrackLeftHom

section RebrackShort

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
variable {a b s s₁ s₂ s' t t' : Obj B} (m₁ : Word s s₁) (m₁' : Word s₁ s) (c : Word s₁ s₂) (m₂ : Word s₂ s') (m₂' : Word s' s₂) (u' : Word s s')
  (v : Word t t') (p₁ : Word a (s₁.tensor t)) (q₁ : Word (s₂.tensor t') b)

/-- Braids: the context of `icW c v` extended by the inverse moves and the moves. -/
theorem xL_tenZ_rebrackS_br₁ (hm₁ : m₁.braids = []) (hm₁' : m₁'.braids = []) :
    p₁.braids = ((p₁.comp (Word.whiskerR m₁' t)).comp (Word.whiskerR m₁ t)).braids := by
  have h₁ : m₁.braidsAux [] = [] := hm₁
  have h₂ : m₁'.braidsAux [] = [] := hm₁'
  simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil, h₁, h₂]
theorem xL_tenZ_rebrackS_br₂ (hm₂ : m₂.braids = []) (hm₂' : m₂'.braids = []) :
    q₁.braids = ((Word.whiskerR m₂ t').comp ((Word.whiskerR m₂' t').comp q₁)).braids := by
  have h₁ : m₂.braidsAux [] = [] := hm₂
  have h₂ : m₂'.braidsAux [] = [] := hm₂'
  simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil, h₁, h₂]

/-- **Re-bracketing the left block of an interchange, short to long**: `icW c v` in any context is `icW u' v`, `u' ≈ m₁ ⊙ c ⊙ m₂`
with braid-free moves, in the context extended by the inverse moves `m₁'`, `m₂'`. -/
theorem xL_tenZ_rebrackL_short (hm₁ : m₁.braids = []) (hm₁' : m₁'.braids = []) (hm₂ : m₂.braids = []) (hm₂' : m₂'.braids = [])
    (e₁ : (icTgt m₁ v).braids = (icSrc m₁ v).braids) (e₂ : (icTgt m₂ v).braids = (icSrc m₂ v).braids)
    (hu : u'.braids = (m₁.comp (c.comp m₂)).braids) {Ω : a.eval ⟶ b.eval} (f : (p₁.comp ((icSrc c v).comp q₁)).eval ⟶ Ω) :
    (ctxIso p₁ (icW c v) q₁).hom ≫ f =
      (rebr _ _ ((braids_ctx (icTgt c v) (xL_tenZ_rebrackS_br₁ m₁ m₁' p₁ hm₁ hm₁') (xL_tenZ_rebrackS_br₂ m₂ m₂' q₁ hm₂ hm₂')).trans
        (xL_tenZ_rebrackL_br₁ m₁ c m₂ u' v (p₁.comp (Word.whiskerR m₁' t)) ((Word.whiskerR m₂' t').comp q₁) hm₁ hm₂ e₁ e₂ hu).symm)).hom ≫
      (ctxIso (p₁.comp (Word.whiskerR m₁' t)) (icW u' v) ((Word.whiskerR m₂' t').comp q₁)).hom ≫
      (rebr _ _ ((xL_tenZ_rebrackL_br₂ m₁ c m₂ u' v (p₁.comp (Word.whiskerR m₁' t)) ((Word.whiskerR m₂' t').comp q₁) hm₁ hm₂ e₁ e₂ hu).symm.trans
        (braids_ctx (icSrc c v) (xL_tenZ_rebrackS_br₁ m₁ m₁' p₁ hm₁ hm₁') (xL_tenZ_rebrackS_br₂ m₂ m₂' q₁ hm₂ hm₂')).symm)).hom ≫ f := by
  rw [ctxIso_hom_align_assoc p₁ ((p₁.comp (Word.whiskerR m₁' t)).comp (Word.whiskerR m₁ t)) (icW c v) q₁
      ((Word.whiskerR m₂ t').comp ((Word.whiskerR m₂' t').comp q₁)) (xL_tenZ_rebrackS_br₁ m₁ m₁' p₁ hm₁ hm₁') (xL_tenZ_rebrackS_br₂ m₂ m₂' q₁ hm₂ hm₂')]
  have h := xL_tenZ_rebrackL_long m₁ c m₂ u' v (p₁.comp (Word.whiskerR m₁' t)) ((Word.whiskerR m₂' t').comp q₁) hm₁ hm₂ e₁ e₂ hu
    ((rebr _ _ ((xL_tenZ_rebrackL_br₂ m₁ c m₂ u' v (p₁.comp (Word.whiskerR m₁' t)) ((Word.whiskerR m₂' t').comp q₁) hm₁ hm₂ e₁ e₂ hu).symm.trans
        (braids_ctx (icSrc c v) (xL_tenZ_rebrackS_br₁ m₁ m₁' p₁ hm₁ hm₁') (xL_tenZ_rebrackS_br₂ m₂ m₂' q₁ hm₂ hm₂')).symm)).hom ≫ f)
  rw [h]
  simp only [Category.assoc, rebr_hom_trans_assoc]

end RebrackShort

section HexRSplit

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
variable (X Y Z : Obj B) {a b t t' : Obj B} (v : Word t t') (p : Word a ((X.tensor (Y.tensor Z)).tensor t))
  (q : Word (((Y.tensor Z).tensor X).tensor t') b)

/-- Braids for `xL_tenZ_icW_hexR_split`: the `wR₁Tgt` left block split into its two braided letters, the three moves in the context. -/
theorem xL_tenZ_hexRsplit_br₁ :
    (p.comp ((icTgt (wR₁Tgt X Y Z) v).comp q)).braids =
      ((((p.comp (Word.whiskerR (Word.assocInv X Y Z) t)).comp (Word.whiskerR (Word.whiskerR (Word.braid X Y) Z) t)).comp
          (Word.whiskerR (Word.assoc Y X Z) t)).comp
        ((icTgt (Word.whiskerL Y (Word.braid X Z)) v).comp ((Word.whiskerR (Word.assocInv Y Z X) t').comp q))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
theorem xL_tenZ_hexRsplit_br₂ :
    ((((p.comp (Word.whiskerR (Word.assocInv X Y Z) t)).comp (Word.whiskerR (Word.whiskerR (Word.braid X Y) Z) t)).comp
          (Word.whiskerR (Word.assoc Y X Z) t)).comp
        ((icSrc (Word.whiskerL Y (Word.braid X Z)) v).comp ((Word.whiskerR (Word.assocInv Y Z X) t').comp q))).braids =
      ((p.comp (Word.whiskerR (Word.assocInv X Y Z) t)).comp ((icTgt (Word.whiskerR (Word.braid X Y) Z) v).comp
        ((Word.whiskerR ((Word.assoc Y X Z).comp ((Word.whiskerL Y (Word.braid X Z)).comp (Word.assocInv Y Z X))) t').comp q))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
theorem xL_tenZ_hexRsplit_br₃ :
    ((p.comp (Word.whiskerR (Word.assocInv X Y Z) t)).comp ((icSrc (Word.whiskerR (Word.braid X Y) Z) v).comp
        ((Word.whiskerR ((Word.assoc Y X Z).comp ((Word.whiskerL Y (Word.braid X Z)).comp (Word.assocInv Y Z X))) t').comp q))).braids =
      (p.comp ((icSrc (wR₁Tgt X Y Z) v).comp q)).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-- The three associator moves of `wR₁Tgt X Y Z` are braid-free left blocks of an interchange. -/
theorem xL_tenZ_hexRsplit_bf₁ : (icTgt (Word.assocInv X Y Z) v).braids = (icSrc (Word.assocInv X Y Z) v).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
theorem xL_tenZ_hexRsplit_bf₂ : (icTgt (Word.assoc Y X Z) v).braids = (icSrc (Word.assoc Y X Z) v).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
theorem xL_tenZ_hexRsplit_bf₃ : (icTgt (Word.assocInv Y Z X) v).braids = (icSrc (Word.assocInv Y Z X) v).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-- **The hexagon target `wR₁Tgt X Y Z` as the left block of an interchange splits into its two braided letters**: `v` left past
`wR₁Tgt X Y Z` is `v` left past `Y ◁ b_{X,Z}` and then past `b_{X,Y} ▷ Z`, the three associator moves in the contexts
(`icW_comp_left` four times, the braid-free pieces bookkeeping). -/
theorem xL_tenZ_icW_hexR_split {Ω : a.eval ⟶ b.eval} (f : (p.comp ((icSrc (wR₁Tgt X Y Z) v).comp q)).eval ⟶ Ω) :
    (ctxIso p (icW (wR₁Tgt X Y Z) v) q).hom ≫ f =
      (rebr _ _ (xL_tenZ_hexRsplit_br₁ X Y Z v p q)).hom ≫
      (ctxIso (((p.comp (Word.whiskerR (Word.assocInv X Y Z) t)).comp (Word.whiskerR (Word.whiskerR (Word.braid X Y) Z) t)).comp
          (Word.whiskerR (Word.assoc Y X Z) t)) (icW (Word.whiskerL Y (Word.braid X Z)) v) ((Word.whiskerR (Word.assocInv Y Z X) t').comp q)).hom ≫
      (rebr _ _ (xL_tenZ_hexRsplit_br₂ X Y Z v p q)).hom ≫
      (ctxIso (p.comp (Word.whiskerR (Word.assocInv X Y Z) t)) (icW (Word.whiskerR (Word.braid X Y) Z) v)
        ((Word.whiskerR ((Word.assoc Y X Z).comp ((Word.whiskerL Y (Word.braid X Z)).comp (Word.assocInv Y Z X))) t').comp q)).hom ≫
      (rebr _ _ (xL_tenZ_hexRsplit_br₃ X Y Z v p q)).hom ≫ f := by
  rw [xL_tenZ_compL_hom p (Word.assocInv X Y Z) _ v q]
  rw [icW_braidfree_eq_rebr v (Word.assocInv X Y Z) rfl (xL_tenZ_hexRsplit_bf₁ X Y Z v), ctxIso_rebr]
  rw [xL_tenZ_compL_hom (p.comp (Word.whiskerR (Word.assocInv X Y Z) t)) (Word.whiskerR (Word.braid X Y) Z) _ v q]
  rw [xL_tenZ_compL_hom ((p.comp (Word.whiskerR (Word.assocInv X Y Z) t)).comp (Word.whiskerR (Word.whiskerR (Word.braid X Y) Z) t)) (Word.assoc Y X Z) _ v q]
  rw [icW_braidfree_eq_rebr v (Word.assoc Y X Z) rfl (xL_tenZ_hexRsplit_bf₂ X Y Z v), ctxIso_rebr]
  rw [xL_tenZ_compL_hom (((p.comp (Word.whiskerR (Word.assocInv X Y Z) t)).comp (Word.whiskerR (Word.whiskerR (Word.braid X Y) Z) t)).comp (Word.whiskerR (Word.assoc Y X Z) t)) (Word.whiskerL Y (Word.braid X Z)) (Word.assocInv Y Z X) v q]
  rw [icW_braidfree_eq_rebr v (Word.assocInv Y Z X) rfl (xL_tenZ_hexRsplit_bf₃ X Y Z v), ctxIso_rebr]
  simp only [Category.assoc, rebr_hom_trans_assoc]

end HexRSplit

end TwoDualizableData

end Cattrace
