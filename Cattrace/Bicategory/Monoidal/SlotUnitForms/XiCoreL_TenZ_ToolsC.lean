import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ_ToolsB
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiIcCongrTools

/-! # `XiCoreL_TenZ_ToolsC`: the `icW'`-direction twins of ToolsB (G2 acfe, 2026-10-27)

For the boundary sites where the LEFT block moves left past the right block (`icW'`; a65b's SqE3 `ct1` step, the s1-passings):
* `xL_tenZ_rebrackL'_long` / `_short`: the left block of `icW'` re-bracketed long ↔ short (`u' ≈ m₁ ⊙ c ⊙ m₂`, braid-free moves),
  free context, the output context built from the input one (aed0's `rebrConj_icW'_congr_left`, `_pre_free`, `_post_free`);
* `xL_tenZ_icW'_hexR_split`: `icW' (wR₁Tgt X Y Z) v` into its two braided letters, the three moves in the contexts
  (`xL_tenZ_splitL'_hom` four times, the braid-free pieces by `icW'_braidfree_eq_rebr`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section RebrackLeftPrimed

variable {B : Type u}
variable {a b s s₁ s₂ s' t t' : Obj B} (m₁ : Word s s₁) (c : Word s₁ s₂) (m₂ : Word s₂ s') (u' : Word s s') (v : Word t t')
  (p₁ : Word a (s.tensor t)) (q₁ : Word (s'.tensor t') b)

/-- Braids: the left block `u' ≈ m₁ ⊙ c ⊙ m₂` of `icW'`, the moves into the context — the `icSrc` side. -/
theorem xL_tenZ_rebrackL'_br₁ (hm₁ : m₁.braids = []) (hm₂ : m₂.braids = []) (e₁ : (icSrc m₁ v).braids = (icTgt m₁ v).braids)
    (e₂ : (icSrc m₂ v).braids = (icTgt m₂ v).braids) (hu : u'.braids = (m₁.comp (c.comp m₂)).braids) :
    (p₁.comp ((icSrc u' v).comp q₁)).braids =
      ((p₁.comp (Word.whiskerR m₁ t)).comp ((icSrc c v).comp ((Word.whiskerR m₂ t').comp q₁))).braids := by
  have hm₁' : m₁.braidsAux [] = [] := hm₁
  have hm₂' : m₂.braidsAux [] = [] := hm₂
  have hv₁ : v.braidsAux s.strands = v.braidsAux s₁.strands := by
    simpa only [Word.braids, Word.braidsAux, hm₁', List.nil_append, List.append_nil] using e₁
  have hu' : u'.braidsAux [] = (m₁.comp (c.comp m₂)).braidsAux [] := hu
  simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil, hm₁', hm₂', hv₁, hu']

/-- The same on the `icTgt` side. -/
theorem xL_tenZ_rebrackL'_br₂ (hm₁ : m₁.braids = []) (hm₂ : m₂.braids = []) (e₁ : (icSrc m₁ v).braids = (icTgt m₁ v).braids)
    (e₂ : (icSrc m₂ v).braids = (icTgt m₂ v).braids) (hu : u'.braids = (m₁.comp (c.comp m₂)).braids) :
    ((p₁.comp (Word.whiskerR m₁ t)).comp ((icTgt c v).comp ((Word.whiskerR m₂ t').comp q₁))).braids =
      (p₁.comp ((icTgt u' v).comp q₁)).braids := by
  have hm₁' : m₁.braidsAux [] = [] := hm₁
  have hm₂' : m₂.braidsAux [] = [] := hm₂
  have hv₂ : v.braidsAux s₂.strands = v.braidsAux s'.strands := by
    simpa only [Word.braids, Word.braidsAux, hm₂', List.nil_append, List.append_nil] using e₂
  have hu' : u'.braidsAux [] = (m₁.comp (c.comp m₂)).braidsAux [] := hu
  simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil, hm₁', hm₂', hv₂, hu']

end RebrackLeftPrimed

section RebrackLeftPrimedHom

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
variable {a b s s₁ s₂ s' t t' : Obj B} (m₁ : Word s s₁) (c : Word s₁ s₂) (m₂ : Word s₂ s') (u' : Word s s') (v : Word t t')
  (p₁ : Word a (s.tensor t)) (q₁ : Word (s'.tensor t') b)

/-- **Re-bracketing the left block of `icW'`, long to short**: `icW' u' v` in any context, `u' ≈ m₁ ⊙ c ⊙ m₂` with braid-free moves, is
`icW' c v` in the context extended by the moves. -/
theorem xL_tenZ_rebrackL'_long (hm₁ : m₁.braids = []) (hm₂ : m₂.braids = []) (e₁ : (icSrc m₁ v).braids = (icTgt m₁ v).braids)
    (e₂ : (icSrc m₂ v).braids = (icTgt m₂ v).braids) (hu : u'.braids = (m₁.comp (c.comp m₂)).braids)
    {Ω : a.eval ⟶ b.eval} (f : (p₁.comp ((icTgt u' v).comp q₁)).eval ⟶ Ω) :
    (ctxIso p₁ (icW' u' v) q₁).hom ≫ f =
      (rebr _ _ (xL_tenZ_rebrackL'_br₁ m₁ c m₂ u' v p₁ q₁ hm₁ hm₂ e₁ e₂ hu)).hom ≫
      (ctxIso (p₁.comp (Word.whiskerR m₁ t)) (icW' c v) ((Word.whiskerR m₂ t').comp q₁)).hom ≫
      (rebr _ _ (xL_tenZ_rebrackL'_br₂ m₁ c m₂ u' v p₁ q₁ hm₁ hm₂ e₁ e₂ hu)).hom ≫ f := by
  have hs : (p₁.comp ((icSrc u' v).comp q₁)).braids = (p₁.comp ((icSrc (m₁.comp (c.comp m₂)) v).comp q₁)).braids := by
    have hu' : u'.braidsAux [] = (m₁.comp (c.comp m₂)).braidsAux [] := hu
    simp only [Word.braids, Word.braidsAux, List.append_assoc, hu']
  have ht : (p₁.comp ((icTgt (m₁.comp (c.comp m₂)) v).comp q₁)).braids = (p₁.comp ((icTgt u' v).comp q₁)).braids := by
    have hu' : u'.braidsAux [] = (m₁.comp (c.comp m₂)).braidsAux [] := hu
    simp only [Word.braids, Word.braidsAux, List.append_assoc, hu']
  have H := (rebrConj_icW'_congr_left p₁ hu v q₁ (A := p₁.comp ((icSrc u' v).comp q₁)) (C := p₁.comp ((icTgt u' v).comp q₁)) rfl rfl hs ht).trans
    ((rebrConj_icW'_pre_free p₁ m₁ (c.comp m₂) v q₁ hm₁ e₁ hs ht).trans
      (rebrConj_icW'_post_free (p₁.comp (Word.whiskerR m₁ t)) c m₂ v q₁ hm₂ e₂ _ _))
  rw [xL_tenZ_atom_hom (icW' u' v) p₁ q₁ (icW' c v) (p₁.comp (Word.whiskerR m₁ t)) ((Word.whiskerR m₂ t').comp q₁)
      (xL_tenZ_rebrackL'_br₁ m₁ c m₂ u' v p₁ q₁ hm₁ hm₂ e₁ e₂ hu) (xL_tenZ_rebrackL'_br₂ m₁ c m₂ u' v p₁ q₁ hm₁ hm₂ e₁ e₂ hu) H]

end RebrackLeftPrimedHom

section RebrackShortPrimed

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
variable {a b s s₁ s₂ s' t t' : Obj B} (m₁ : Word s s₁) (m₁' : Word s₁ s) (c : Word s₁ s₂) (m₂ : Word s₂ s') (m₂' : Word s' s₂) (u' : Word s s')
  (v : Word t t') (p₁ : Word a (s₁.tensor t)) (q₁ : Word (s₂.tensor t') b)

/-- **Re-bracketing the left block of `icW'`, short to long**: `icW' c v` in any context is `icW' u' v`, `u' ≈ m₁ ⊙ c ⊙ m₂`, in the
context extended by the inverse moves `m₁'`, `m₂'`. -/
theorem xL_tenZ_rebrackL'_short (hm₁ : m₁.braids = []) (hm₁' : m₁'.braids = []) (hm₂ : m₂.braids = []) (hm₂' : m₂'.braids = [])
    (e₁ : (icSrc m₁ v).braids = (icTgt m₁ v).braids) (e₂ : (icSrc m₂ v).braids = (icTgt m₂ v).braids)
    (hu : u'.braids = (m₁.comp (c.comp m₂)).braids) {Ω : a.eval ⟶ b.eval} (f : (p₁.comp ((icTgt c v).comp q₁)).eval ⟶ Ω) :
    (ctxIso p₁ (icW' c v) q₁).hom ≫ f =
      (rebr _ _ ((braids_ctx (icSrc c v) (xL_tenZ_rebrackS_br₁ m₁ m₁' p₁ hm₁ hm₁') (xL_tenZ_rebrackS_br₂ m₂ m₂' q₁ hm₂ hm₂')).trans
        (xL_tenZ_rebrackL'_br₁ m₁ c m₂ u' v (p₁.comp (Word.whiskerR m₁' t)) ((Word.whiskerR m₂' t').comp q₁) hm₁ hm₂ e₁ e₂ hu).symm)).hom ≫
      (ctxIso (p₁.comp (Word.whiskerR m₁' t)) (icW' u' v) ((Word.whiskerR m₂' t').comp q₁)).hom ≫
      (rebr _ _ ((xL_tenZ_rebrackL'_br₂ m₁ c m₂ u' v (p₁.comp (Word.whiskerR m₁' t)) ((Word.whiskerR m₂' t').comp q₁) hm₁ hm₂ e₁ e₂ hu).symm.trans
        (braids_ctx (icTgt c v) (xL_tenZ_rebrackS_br₁ m₁ m₁' p₁ hm₁ hm₁') (xL_tenZ_rebrackS_br₂ m₂ m₂' q₁ hm₂ hm₂')).symm)).hom ≫ f := by
  rw [ctxIso_hom_align_assoc p₁ ((p₁.comp (Word.whiskerR m₁' t)).comp (Word.whiskerR m₁ t)) (icW' c v) q₁
      ((Word.whiskerR m₂ t').comp ((Word.whiskerR m₂' t').comp q₁)) (xL_tenZ_rebrackS_br₁ m₁ m₁' p₁ hm₁ hm₁') (xL_tenZ_rebrackS_br₂ m₂ m₂' q₁ hm₂ hm₂')]
  have h := xL_tenZ_rebrackL'_long m₁ c m₂ u' v (p₁.comp (Word.whiskerR m₁' t)) ((Word.whiskerR m₂' t').comp q₁) hm₁ hm₂ e₁ e₂ hu
    ((rebr _ _ ((xL_tenZ_rebrackL'_br₂ m₁ c m₂ u' v (p₁.comp (Word.whiskerR m₁' t)) ((Word.whiskerR m₂' t').comp q₁) hm₁ hm₂ e₁ e₂ hu).symm.trans
        (braids_ctx (icTgt c v) (xL_tenZ_rebrackS_br₁ m₁ m₁' p₁ hm₁ hm₁') (xL_tenZ_rebrackS_br₂ m₂ m₂' q₁ hm₂ hm₂')).symm)).hom ≫ f)
  rw [h]
  simp only [Category.assoc, rebr_hom_trans_assoc]

end RebrackShortPrimed

section HexRSplitPrimed

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
variable (X Y Z : Obj B) {a b t t' : Obj B} (v : Word t t') (p : Word a ((X.tensor (Y.tensor Z)).tensor t))
  (q : Word (((Y.tensor Z).tensor X).tensor t') b)

theorem xL_tenZ_hexRsplit'_bf₁ : (icSrc (Word.assocInv X Y Z) v).braids = (icTgt (Word.assocInv X Y Z) v).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
theorem xL_tenZ_hexRsplit'_bf₂ : (icSrc (Word.assoc Y X Z) v).braids = (icTgt (Word.assoc Y X Z) v).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
theorem xL_tenZ_hexRsplit'_bf₃ : (icSrc (Word.assocInv Y Z X) v).braids = (icTgt (Word.assocInv Y Z X) v).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
theorem xL_tenZ_hexRsplit'_br₁ :
    (p.comp ((icSrc (wR₁Tgt X Y Z) v).comp q)).braids =
      ((p.comp (Word.whiskerR (Word.assocInv X Y Z) t)).comp ((icSrc (Word.whiskerR (Word.braid X Y) Z) v).comp
        ((Word.whiskerR ((Word.assoc Y X Z).comp ((Word.whiskerL Y (Word.braid X Z)).comp (Word.assocInv Y Z X))) t').comp q))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
theorem xL_tenZ_hexRsplit'_br₂ :
    ((p.comp (Word.whiskerR (Word.assocInv X Y Z) t)).comp ((icTgt (Word.whiskerR (Word.braid X Y) Z) v).comp
        ((Word.whiskerR ((Word.assoc Y X Z).comp ((Word.whiskerL Y (Word.braid X Z)).comp (Word.assocInv Y Z X))) t').comp q))).braids =
      ((((p.comp (Word.whiskerR (Word.assocInv X Y Z) t)).comp (Word.whiskerR (Word.whiskerR (Word.braid X Y) Z) t)).comp
          (Word.whiskerR (Word.assoc Y X Z) t)).comp
        ((icSrc (Word.whiskerL Y (Word.braid X Z)) v).comp ((Word.whiskerR (Word.assocInv Y Z X) t').comp q))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
theorem xL_tenZ_hexRsplit'_br₃ :
    ((((p.comp (Word.whiskerR (Word.assocInv X Y Z) t)).comp (Word.whiskerR (Word.whiskerR (Word.braid X Y) Z) t)).comp
          (Word.whiskerR (Word.assoc Y X Z) t)).comp
        ((icTgt (Word.whiskerL Y (Word.braid X Z)) v).comp ((Word.whiskerR (Word.assocInv Y Z X) t').comp q))).braids =
      (p.comp ((icTgt (wR₁Tgt X Y Z) v).comp q)).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-- **The hexagon target `wR₁Tgt X Y Z` as the left block of `icW'` splits into its two braided letters**: the block left past `v` is
`b_{X,Y} ▷ Z` left past `v`, then `Y ◁ b_{X,Z}` left past `v`, the three associator moves in the contexts. -/
theorem xL_tenZ_icW'_hexR_split {Ω : a.eval ⟶ b.eval} (f : (p.comp ((icTgt (wR₁Tgt X Y Z) v).comp q)).eval ⟶ Ω) :
    (ctxIso p (icW' (wR₁Tgt X Y Z) v) q).hom ≫ f =
      (rebr _ _ (xL_tenZ_hexRsplit'_br₁ X Y Z v p q)).hom ≫
      (ctxIso (p.comp (Word.whiskerR (Word.assocInv X Y Z) t)) (icW' (Word.whiskerR (Word.braid X Y) Z) v)
        ((Word.whiskerR ((Word.assoc Y X Z).comp ((Word.whiskerL Y (Word.braid X Z)).comp (Word.assocInv Y Z X))) t').comp q)).hom ≫
      (rebr _ _ (xL_tenZ_hexRsplit'_br₂ X Y Z v p q)).hom ≫
      (ctxIso (((p.comp (Word.whiskerR (Word.assocInv X Y Z) t)).comp (Word.whiskerR (Word.whiskerR (Word.braid X Y) Z) t)).comp
          (Word.whiskerR (Word.assoc Y X Z) t)) (icW' (Word.whiskerL Y (Word.braid X Z)) v) ((Word.whiskerR (Word.assocInv Y Z X) t').comp q)).hom ≫
      (rebr _ _ (xL_tenZ_hexRsplit'_br₃ X Y Z v p q)).hom ≫ f := by
  rw [xL_tenZ_splitL'_hom p (Word.assocInv X Y Z) _ v q]
  rw [icW'_braidfree_eq_rebr (Word.assocInv X Y Z) v rfl (xL_tenZ_hexRsplit'_bf₁ X Y Z v), ctxIso_rebr]
  rw [xL_tenZ_splitL'_hom (p.comp (Word.whiskerR (Word.assocInv X Y Z) t)) (Word.whiskerR (Word.braid X Y) Z) _ v q]
  rw [xL_tenZ_splitL'_hom ((p.comp (Word.whiskerR (Word.assocInv X Y Z) t)).comp (Word.whiskerR (Word.whiskerR (Word.braid X Y) Z) t)) (Word.assoc Y X Z) _ v q]
  rw [icW'_braidfree_eq_rebr (Word.assoc Y X Z) v rfl (xL_tenZ_hexRsplit'_bf₂ X Y Z v), ctxIso_rebr]
  rw [xL_tenZ_splitL'_hom (((p.comp (Word.whiskerR (Word.assocInv X Y Z) t)).comp (Word.whiskerR (Word.whiskerR (Word.braid X Y) Z) t)).comp (Word.whiskerR (Word.assoc Y X Z) t)) (Word.whiskerL Y (Word.braid X Z)) (Word.assocInv Y Z X) v q]
  rw [icW'_braidfree_eq_rebr (Word.assocInv Y Z X) v rfl (xL_tenZ_hexRsplit'_bf₃ X Y Z v), ctxIso_rebr]
  simp only [Category.assoc, rebr_hom_trans_assoc]

end HexRSplitPrimed

end TwoDualizableData

end Cattrace
