import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiKillTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiLiftTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiYangBaxter

/-! # `XiCoreL_TenZ_Tools`: hom-level tools for the TenZ squares (G2 acfe, 2026-10-27)

For the proofs of `xL_tenZ_sq<P>` (XiCoreL_TenZ_Sq*): the conversions `xL_tenZ_K<P>` carry `⟦1▷u⟧` past the block of letters between
it and `⟦2▷u⟧` as ONE interchange `icW' u v`; a part atom acting inside the block (class N of xiL/tenz/notes/PLAN.md §5) passes the
interchange by `icW'_natural_right_rebrConj`. The tools: the three-strand whisker `tlW (P₁ ⊗ (P₂ ⊗ P₃)) η` as the nested per-strand
whiskers `tlW P₁ (tlW P₂ (tlW P₃ η))` (`xL_tenZ_tl3`, from `rebrConj_tl_tl_assoc` twice), and the naturality law at the hom level
(`xL_tenZ_natR_hom`, as `exchange_hom` is to `rebrConj_exchange`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section Tl3

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]
variable {m n : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval)

/-- `U_{P₁ ⊗ (P₂ ⊗ P₃)} ⊗ η` in a context is `U_{P₁} ⊗ (U_{P₂} ⊗ (U_{P₃} ⊗ η))` in the context moved across the two associators
(`rebrConj_tl_tl_assoc` at the outer level and, lifted under `tlW P₁`, at the inner one). -/
theorem xL_tenZ_tl3 (P₁ P₂ P₃ : Obj B) {a b : Obj B} (A : Word a ((P₁.tensor (P₂.tensor P₃)).tensor m))
    (D : Word ((P₁.tensor (P₂.tensor P₃)).tensor n) b) {x y : Word a b}
    (h₁ : x.braids = (A.comp ((Word.whiskerL (P₁.tensor (P₂.tensor P₃)) ws).comp D)).braids)
    (h₂ : (A.comp ((Word.whiskerL (P₁.tensor (P₂.tensor P₃)) wt).comp D)).braids = y.braids) :
    rebrConj x y (ctxIso A (tlW (P₁.tensor (P₂.tensor P₃)) η) D) h₁ h₂ =
      rebrConj x y (ctxIso ((A.comp (Word.assoc P₁ (P₂.tensor P₃) m)).comp (Word.whiskerL P₁ (Word.assoc P₂ P₃ m)))
        (tlW P₁ (tlW P₂ (tlW P₃ η))) ((Word.whiskerL P₁ (Word.assocInv P₂ P₃ n)).comp ((Word.assocInv P₁ (P₂.tensor P₃) n).comp D)))
        (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] at h₁ ⊢; exact h₁)
        (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] at h₂ ⊢; exact h₂) := by
  -- outer level: `tlW (P₁ ⊗ (P₂ ⊗ P₃)) η` → `tlW P₁ (tlW (P₂ ⊗ P₃) η)` across `assoc P₁ (P₂ ⊗ P₃)`
  rw [rebrConj_ctx' (tlW (P₁.tensor (P₂.tensor P₃)) η) A ((Word.assoc P₁ (P₂.tensor P₃) n).comp ((Word.assocInv P₁ (P₂.tensor P₃) n).comp D)) rfl
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]),
    rebrConj_tl_tl_assoc η P₁ (P₂.tensor P₃) A ((Word.assocInv P₁ (P₂.tensor P₃) n).comp D)]
  -- inner level, under `tlW P₁`: the same at `(P₂ ⊗ P₃)`, lifted
  rw [rebrConj_ctx' (tlW P₁ (tlW (P₂.tensor P₃) η)) ((A.comp (Word.assoc P₁ (P₂.tensor P₃) m)).comp (Word.whiskerL P₁ (Word.id _)))
      ((Word.whiskerL P₁ (Word.id _)).comp ((Word.assocInv P₁ (P₂.tensor P₃) n).comp D))
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])]
  rw [rebrConj_lift_tlW P₁ (tlW (P₂.tensor P₃) η) (Word.id _) (Word.id _) (A.comp (Word.assoc P₁ (P₂.tensor P₃) m))
      ((Word.assocInv P₁ (P₂.tensor P₃) n).comp D) (tlW P₂ (tlW P₃ η)) ((Word.id _).comp (Word.assoc P₂ P₃ m))
      ((Word.assocInv P₂ P₃ n).comp (Word.id _))
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])
      (by rw [rebrConj_ctx' (tlW (P₂.tensor P₃) η) (Word.id _) ((Word.assoc P₂ P₃ n).comp ((Word.assocInv P₂ P₃ n).comp (Word.id _))) rfl
            (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]),
          rebrConj_tl_tl_assoc η P₂ P₃ (Word.id _) ((Word.assocInv P₂ P₃ n).comp (Word.id _))])]
  rotate_left
  · exact h₁.trans (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])
  · exact Eq.trans (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) h₂
  -- the identity letters left by the lift
  rw [rebrConj_ctx' (tlW P₁ (tlW P₂ (tlW P₃ η))) ((A.comp (Word.assoc P₁ (P₂.tensor P₃) m)).comp (Word.whiskerL P₁ (Word.assoc P₂ P₃ m)))
      ((Word.whiskerL P₁ (Word.assocInv P₂ P₃ n)).comp ((Word.assocInv P₁ (P₂.tensor P₃) n).comp D))
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])]

end Tl3

section NatR

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]
variable {a b s s' t t' : Obj B} (pre : Word a (s.tensor t)) (u : Word s s') {v v' : Word t t'} (η : v.eval ≅ v'.eval)
  (post : Word (s'.tensor t') b)

/-- `icW'_natural_right_rebrConj` at the hom level, on its own stations. -/
theorem xL_tenZ_natR_hom :
    (ctxIso pre (icW' u v) post).hom ≫
      (rebr (pre.comp ((icTgt u v).comp post)) ((pre.comp (Word.whiskerR u t)).comp ((Word.whiskerL s' v).comp post))
        (braids_natR_tgt pre u post v)).hom ≫
      (ctxIso (pre.comp (Word.whiskerR u t)) (tlW s' η) post).hom =
    (rebr (pre.comp ((icSrc u v).comp post)) (pre.comp ((Word.whiskerL s v).comp ((Word.whiskerR u t').comp post)))
        (braids_natR_src pre u post v)).hom ≫
      (ctxIso pre (tlW s η) ((Word.whiskerR u t').comp post)).hom ≫
      (rebr (pre.comp ((Word.whiskerL s v').comp ((Word.whiskerR u t').comp post))) (pre.comp ((icSrc u v').comp post))
        (braids_natR_src pre u post v').symm).hom ≫
      (ctxIso pre (icW' u v') post).hom ≫
      (rebr (pre.comp ((icTgt u v').comp post)) ((pre.comp (Word.whiskerR u t)).comp ((Word.whiskerL s' v').comp post))
        (braids_natR_tgt pre u post v')).hom := by
  have h := congrArg Iso.hom (icW'_natural_right_rebrConj pre u η post (A := pre.comp ((icSrc u v).comp post))
    (M := (pre.comp (Word.whiskerR u t)).comp ((Word.whiskerL s' v).comp post)) (M' := pre.comp ((icSrc u v').comp post))
    (C := (pre.comp (Word.whiskerR u t)).comp ((Word.whiskerL s' v').comp post)) rfl (braids_natR_tgt pre u post v) rfl rfl
    (braids_natR_src pre u post v').symm rfl)
  simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_refl, Iso.refl_hom, Category.id_comp, Category.comp_id] at h
  exact h

end NatR

section Block

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]
variable (P₁ P₂ P₃ : Obj B) {m n t₀ t₁ : Obj B} {ws wt : Word m n} (η₀ : ws.eval ≅ wt.eval) (v_pre : Word t₀ m) (v_post : Word n t₁)
  {a b : Obj B} (A : Word a ((P₁.tensor (P₂.tensor P₃)).tensor t₀)) (D : Word ((P₁.tensor (P₂.tensor P₃)).tensor t₁) b)
  {p q : Word t₀ t₁} (k₁ : p.braids = (v_pre.comp (ws.comp v_post)).braids) (k₂ : (v_pre.comp (wt.comp v_post)).braids = q.braids)

/-- The canonical context of the nested atom: the block's prefix whiskered by the three strands, then the two associators. -/
abbrev xL_tenZ_blkPre : Word a (P₁.tensor (P₂.tensor (P₃.tensor m))) :=
  ((A.comp (Word.whiskerL (P₁.tensor (P₂.tensor P₃)) v_pre)).comp (Word.assoc P₁ (P₂.tensor P₃) m)).comp (Word.whiskerL P₁ (Word.assoc P₂ P₃ m))
abbrev xL_tenZ_blkPost : Word (P₁.tensor (P₂.tensor (P₃.tensor n))) b :=
  (Word.whiskerL P₁ (Word.assocInv P₂ P₃ n)).comp ((Word.assocInv P₁ (P₂.tensor P₃) n).comp ((Word.whiskerL (P₁.tensor (P₂.tensor P₃)) v_post).comp D))

/-- A block atom `U_{P₁⊗(P₂⊗P₃)} ⊗ (η₀ in the block context, transported to the block words p, q)` in an outer context is the nested
per-strand whiskered atom `U_{P₁} ⊗ (U_{P₂} ⊗ (U_{P₃} ⊗ η₀))` in the canonical context (`rebrConj_tlW_rebrConj_ctx` then `xL_tenZ_tl3`). -/
theorem xL_tenZ_blockIso {x y : Word a b}
    (h₁ : x.braids = (A.comp ((Word.whiskerL (P₁.tensor (P₂.tensor P₃)) p).comp D)).braids)
    (h₂ : (A.comp ((Word.whiskerL (P₁.tensor (P₂.tensor P₃)) q).comp D)).braids = y.braids) :
    rebrConj x y (ctxIso A (tlW (P₁.tensor (P₂.tensor P₃)) (rebrConj p q (ctxIso v_pre η₀ v_post) k₁ k₂)) D) h₁ h₂ =
      rebrConj x y (ctxIso (xL_tenZ_blkPre P₁ P₂ P₃ v_pre A) (tlW P₁ (tlW P₂ (tlW P₃ η₀))) (xL_tenZ_blkPost P₁ P₂ P₃ v_post D))
        (h₁.trans ((braids_compL A (braids_compR (braids_whiskerL _ k₁) D)).trans
          (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])))
        (Eq.trans (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])
          ((braids_compL A (braids_compR (braids_whiskerL _ k₂) D)).trans h₂)) := by
  rw [rebrConj_tlW_rebrConj_ctx, xL_tenZ_tl3]

/-- The nested atom in any braid-equal context, as the block atom: for a part atom INSIDE the conversion's block (class N). -/
theorem xL_tenZ_blockIn (p₁ : Word a (P₁.tensor (P₂.tensor (P₃.tensor m)))) (q₁ : Word (P₁.tensor (P₂.tensor (P₃.tensor n))) b)
    (hp₁ : p₁.braids = (xL_tenZ_blkPre P₁ P₂ P₃ v_pre A).braids) (hq₁ : q₁.braids = (xL_tenZ_blkPost P₁ P₂ P₃ v_post D).braids)
    (e₁ : (p₁.comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ ws))).comp q₁)).braids =
      (A.comp ((Word.whiskerL (P₁.tensor (P₂.tensor P₃)) p).comp D)).braids)
    (e₂ : (A.comp ((Word.whiskerL (P₁.tensor (P₂.tensor P₃)) q).comp D)).braids =
      (p₁.comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ wt))).comp q₁)).braids)
    {Ω : a.eval ⟶ b.eval} (f : (p₁.comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ wt))).comp q₁)).eval ⟶ Ω) :
    (ctxIso p₁ (tlW P₁ (tlW P₂ (tlW P₃ η₀))) q₁).hom ≫ f =
      (rebr _ _ e₁).hom ≫ (ctxIso A (tlW (P₁.tensor (P₂.tensor P₃)) (rebrConj p q (ctxIso v_pre η₀ v_post) k₁ k₂)) D).hom ≫
        (rebr _ _ e₂).hom ≫ f := by
  have h := congrArg Iso.hom (xL_tenZ_blockIso P₁ P₂ P₃ η₀ v_pre v_post A D k₁ k₂ e₁ e₂)
  simp only [rebrConj_hom, Category.assoc] at h
  rw [ctxIso_hom_align_assoc p₁ (xL_tenZ_blkPre P₁ P₂ P₃ v_pre A) (tlW P₁ (tlW P₂ (tlW P₃ η₀))) q₁ (xL_tenZ_blkPost P₁ P₂ P₃ v_post D) hp₁ hq₁,
    ← reassoc_of% h]

/-- The block atom as the nested atom in any braid-equal context (the other direction of `xL_tenZ_blockIn`). -/
theorem xL_tenZ_blockOut (p₁ : Word a (P₁.tensor (P₂.tensor (P₃.tensor m)))) (q₁ : Word (P₁.tensor (P₂.tensor (P₃.tensor n))) b)
    (hp₁ : p₁.braids = (xL_tenZ_blkPre P₁ P₂ P₃ v_pre A).braids) (hq₁ : q₁.braids = (xL_tenZ_blkPost P₁ P₂ P₃ v_post D).braids)
    (e₁ : (A.comp ((Word.whiskerL (P₁.tensor (P₂.tensor P₃)) p).comp D)).braids =
      (p₁.comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ ws))).comp q₁)).braids)
    (e₂ : (p₁.comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ wt))).comp q₁)).braids =
      (A.comp ((Word.whiskerL (P₁.tensor (P₂.tensor P₃)) q).comp D)).braids)
    {Ω : a.eval ⟶ b.eval} (f : (A.comp ((Word.whiskerL (P₁.tensor (P₂.tensor P₃)) q).comp D)).eval ⟶ Ω) :
    (ctxIso A (tlW (P₁.tensor (P₂.tensor P₃)) (rebrConj p q (ctxIso v_pre η₀ v_post) k₁ k₂)) D).hom ≫ f =
      (rebr _ _ e₁).hom ≫ (ctxIso p₁ (tlW P₁ (tlW P₂ (tlW P₃ η₀))) q₁).hom ≫ (rebr _ _ e₂).hom ≫ f := by
  have h := congrArg Iso.hom (xL_tenZ_blockIso P₁ P₂ P₃ η₀ v_pre v_post A D k₁ k₂ (x := A.comp ((Word.whiskerL (P₁.tensor (P₂.tensor P₃)) p).comp D))
    (y := A.comp ((Word.whiskerL (P₁.tensor (P₂.tensor P₃)) q).comp D)) rfl rfl)
  simp only [rebrConj_hom, Category.assoc, rebr_refl, Iso.refl_hom, Category.id_comp, Category.comp_id] at h
  rw [ctxIso_hom_align_assoc p₁ (xL_tenZ_blkPre P₁ P₂ P₃ v_pre A) (tlW P₁ (tlW P₂ (tlW P₃ η₀))) q₁ (xL_tenZ_blkPost P₁ P₂ P₃ v_post D) hp₁ hq₁]
  simp only [Category.assoc, rebr_hom_trans_assoc]
  rw [reassoc_of% h]

end Block

end TwoDualizableData

end Cattrace
