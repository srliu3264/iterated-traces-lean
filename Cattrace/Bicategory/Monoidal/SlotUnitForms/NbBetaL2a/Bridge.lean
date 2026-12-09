import Cattrace.Bicategory.Monoidal.SlotUnitForms.NbBetaL2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiWhiskeredSplits
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiYbBlock12
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiYangBaxterZam

/-!
# Slice L2a of `nb_beta_eq`: the interchange/kill bridge (G3 → a36fb)

Support for `nb_L2a` (`NbBetaL2a.lean`): moving the block `u₁` past `v` by the interchange and then killing `u₁ ⊙ u₂` after `v`
equals moving `u₂` back past `v` and killing `u₁ ⊙ u₂` before `v` (`l2a_ic_kill`), from `icW_comp_left_rebrConj`,
`icW_natural_left_rebrConj`, `icW_id_left_eq_rebr` and `insert_pair_free`. The stages `NbBetaL2a/Stage1..9` import this file.
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

section Bridge
variable {a b s m t t' : Obj B} (pre : Word a (s.tensor t)) (u₁ : Word s m) (u₂ : Word m s) (v : Word t t') (post : Word (s.tensor t') b)

theorem l2a_br₁ : (pre.comp ((icTgt u₁ v).comp ((Word.whiskerR u₂ t').comp post))).braids =
    ((pre.comp (Word.whiskerR u₁ t)).comp ((icSrc u₂ v).comp post)).braids := by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]
theorem l2a_br₂ : (icSrc₁ pre u₁ u₂ v post).braids =
    (pre.comp ((Word.whiskerR (u₁.comp u₂) t).comp ((Word.whiskerL s v).comp post))).braids := by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]
theorem l2a_br₃ : (pre.comp ((Word.whiskerR (Word.id s) t).comp ((Word.whiskerL s v).comp post))).braids =
    ((pre.comp (Word.whiskerL s v)).comp ((Word.whiskerR (Word.id s) t').comp post)).braids := by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]

/-- **The interchange/kill bridge**: moving the block `u₁` past `v` and then killing `u₁ ⊙ u₂` (after `v`) equals moving `u₂`
back past `v` and killing `u₁ ⊙ u₂` before `v` (`icW_comp_left_rebrConj`, `icW_natural_left_rebrConj`, `icW_id_left_eq_rebr`). -/
theorem l2a_ic_kill (η : (u₁.comp u₂).eval ≅ (Word.id s).eval) {A M C : Word a b}
    (h₁ : A.braids = (pre.comp ((icTgt u₁ v).comp ((Word.whiskerR u₂ t').comp post))).braids)
    (k₁ : (pre.comp ((icSrc u₁ v).comp ((Word.whiskerR u₂ t').comp post))).braids = M.braids)
    (k₂ : M.braids = ((pre.comp (Word.whiskerL s v)).comp ((Word.whiskerR (u₁.comp u₂) t').comp post)).braids)
    (h₂ : ((pre.comp (Word.whiskerL s v)).comp ((Word.whiskerR (Word.id s) t').comp post)).braids = C.braids) :
    rebrConj A M (ctxIso pre (icW u₁ v) ((Word.whiskerR u₂ t').comp post)) h₁ k₁ ≪≫
      rebrConj M C (ctxIso (pre.comp (Word.whiskerL s v)) (trW η t') post) k₂ h₂ =
    rebrConj A (icSrc₁ pre u₁ u₂ v post) (ctxIso (pre.comp (Word.whiskerR u₁ t)) (icW' u₂ v) post)
        (h₁.trans (l2a_br₁ pre u₁ u₂ v post)) rfl ≪≫
      rebrConj (icSrc₁ pre u₁ u₂ v post) (pre.comp ((Word.whiskerR (Word.id s) t).comp ((Word.whiskerL s v).comp post)))
        (ctxIso pre (trW η t) ((Word.whiskerL s v).comp post)) (l2a_br₂ pre u₁ u₂ v post) rfl ≪≫
      rebr (pre.comp ((Word.whiskerR (Word.id s) t).comp ((Word.whiskerL s v).comp post))) C
        ((l2a_br₃ pre v post).trans h₂) := by
  ext
  simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_hom_trans_assoc, rebr_hom_self, Category.id_comp]
  -- insert `icW' u₂ v ; icW u₂ v` at the leading bookkeeping
  rw [insert_pair_free (icW u₂ v) (pre.comp (Word.whiskerR u₁ t)) post A _ _ ?_]
  swap; · rw [h₁]; simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]
  rw [icW_symm]
  -- `icW u₂ v ; icW u₁ v` is the interchange at the composite block
  have hc := congrArg Iso.hom (icW_comp_left_rebrConj pre u₁ u₂ v post (A := icSrc₁ pre u₁ u₂ v post)
    (M := icTgt₁ pre u₁ u₂ v post) (C := pre.comp ((icSrc u₁ v).comp ((Word.whiskerR u₂ t').comp post)))
    (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]) rfl (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]))
  simp only [Iso.trans_hom, rebrConj_hom, rebr_hom_self, Category.id_comp, Category.comp_id, Category.assoc,
    rebr_hom_trans_assoc] at hc
  erw [← reassoc_of% hc]
  simp only [Category.assoc, rebr_hom_trans_assoc]
  -- the kill passes the interchange of the composite block
  have hn := congrArg Iso.hom (icW_natural_left_rebrConj pre η v post
    (A := pre.comp ((icTgt (u₁.comp u₂) v).comp post))
    (M := (pre.comp (Word.whiskerL s v)).comp ((Word.whiskerR (u₁.comp u₂) t').comp post))
    (C := (pre.comp (Word.whiskerL s v)).comp ((Word.whiskerR (Word.id s) t').comp post))
    (M' := pre.comp ((Word.whiskerR (Word.id s) t).comp ((Word.whiskerL s v).comp post)))
    rfl (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]) rfl rfl rfl (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]))
  simp only [Iso.trans_hom, rebrConj_hom, rebr_hom_self, Category.id_comp, Category.comp_id, Category.assoc,
    rebr_hom_trans_assoc] at hn
  erw [reassoc_of% hn]
  -- the interchange at the identity block is bookkeeping
  rw [icW_id_left_eq_rebr, ctxIso_rebr]
  erw [rebrConj_hom]
  simp only [Category.assoc, rebr_hom_trans_assoc, rebr_hom_trans]
  erw [rebr_hom_trans]

end Bridge

end TwoDualizableData
end Cattrace
