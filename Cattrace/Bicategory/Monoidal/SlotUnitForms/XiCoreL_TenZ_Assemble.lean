import Mathlib.CategoryTheory.Iso

/-! # `XiCoreL_TenZ_Assemble`: chaining the TenZ squares (G2 acfe, 2026-10-27)

Two reassociation forms of a square `K ≪≫ t = ct ≪≫ K'` for rewriting inside a right-nested chain `K ≪≫ (t ≪≫ R)`: the part-level
heads `xL_tenZ_sq<P>` are the squares of the part's letters rewritten in order after `simp only [Iso.trans_assoc]`. -/

universe u v

open CategoryTheory

namespace Cattrace

namespace TwoDualizableData

variable {C : Type u} [Category.{v} C]

/-- A square `K ≪≫ t = ct ≪≫ K'` rewrites the right-nested chain `K ≪≫ (t ≪≫ R)`. -/
theorem xL_tenZ_sq_reassoc {a b b' c d : C} {K : a ≅ b} {t : b ≅ c} {ct : a ≅ b'} {K' : b' ≅ c} (h : K ≪≫ t = ct ≪≫ K') (R : c ≅ d) :
    K ≪≫ (t ≪≫ R) = ct ≪≫ (K' ≪≫ R) := by
  rw [← Iso.trans_assoc, h, Iso.trans_assoc]

/-- A pair square `K ≪≫ (t₁ ≪≫ t₂) = ct ≪≫ K'` rewrites the right-nested chain `K ≪≫ (t₁ ≪≫ (t₂ ≪≫ R))`. -/
theorem xL_tenZ_sq2_reassoc {a b b' c c' d : C} {K : a ≅ b} {t₁ : b ≅ c} {t₂ : c ≅ c'} {ct : a ≅ b'} {K' : b' ≅ c'}
    (h : K ≪≫ (t₁ ≪≫ t₂) = ct ≪≫ K') (R : c' ≅ d) : K ≪≫ (t₁ ≪≫ (t₂ ≪≫ R)) = ct ≪≫ (K' ≪≫ R) := by
  rw [← Iso.trans_assoc t₁ t₂ R, ← Iso.trans_assoc, h, Iso.trans_assoc]

end TwoDualizableData

end Cattrace
