import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ_Tools2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiYangBaxter

/-! # `XiCoreL_TenZ_ToolsE`: the interchange split merged backwards, free contexts

G2 (SqA hand, 2026-10-30): `xL_tenZ_compR_merge_hom` — two consecutive interchanges `u` past `v₂` then `u` past `v₁`, each in any context
braid-equal to the canonical one, are the interchange `u` past the block `v₁ ⊙ v₂` (`xL_tenZ_compR_hom` read right to left, with the
alignment of the two contexts built in). Used where the S1 cell moves `⟦1▷u⟧` past `s3`, `s4`, `s5` one letter at a time while `K_A.10` moves it
past the block `[s3 s4 s5]` at once (square A of TenZ, PLAN.md §5 Part A). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section MergeRight

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
variable {a b s s' t t' t'' : Obj B} (pre : Word a (s.tensor t)) (u : Word s s') (v₁ : Word t t') (v₂ : Word t' t'') (post : Word (s'.tensor t'') b)

/-- `u` past `v₂` then `u` past `v₁`, in braid-equal contexts, is `u` past `v₁ ⊙ v₂` (`xL_tenZ_compR_hom` backwards). -/
theorem xL_tenZ_compR_merge_hom (p₁ : Word a (s.tensor t')) (q₁ : Word (s'.tensor t'') b) (p₂ : Word a (s.tensor t)) (q₂ : Word (s'.tensor t') b)
    {W : Word a b}
    (hp₁ : p₁.braids = (pre.comp (Word.whiskerL s v₁)).braids) (hq₁ : q₁.braids = post.braids)
    (hp₂ : p₂.braids = pre.braids) (hq₂ : q₂.braids = ((Word.whiskerL s' v₂).comp post).braids)
    (h : (p₁.comp ((icTgt u v₂).comp q₁)).braids = (p₂.comp ((icSrc u v₁).comp q₂)).braids)
    (h' : (p₂.comp ((icTgt u v₁).comp q₂)).braids = W.braids)
    (h'' : (p₁.comp ((icSrc u v₂).comp q₁)).braids = (pre.comp ((icSrc u (v₁.comp v₂)).comp post)).braids)
    (h''' : (pre.comp ((icTgt u (v₁.comp v₂)).comp post)).braids = W.braids)
    {Ω : a.eval ⟶ b.eval} (f : W.eval ⟶ Ω) :
    (ctxIso p₁ (icW' u v₂) q₁).hom ≫ (rebr _ _ h).hom ≫ (ctxIso p₂ (icW' u v₁) q₂).hom ≫ (rebr _ W h').hom ≫ f =
      (rebr _ _ h'').hom ≫ (ctxIso pre (icW' u (v₁.comp v₂)) post).hom ≫ (rebr _ W h''').hom ≫ f := by
  rw [ctxIso_hom_align_assoc p₁ (pre.comp (Word.whiskerL s v₁)) (icW' u v₂) q₁ post hp₁ hq₁,
    ctxIso_hom_align_assoc p₂ pre (icW' u v₁) q₂ ((Word.whiskerL s' v₂).comp post) hp₂ hq₂, xL_tenZ_compR_hom pre u v₁ v₂ post]
  simp only [Category.assoc, rebr_hom_trans_assoc]

end MergeRight

end TwoDualizableData

end Cattrace
