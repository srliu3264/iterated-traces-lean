import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRAssemblyGamma1

/-! # XiRAssemblyGamma1b — `rebr tenWordJ PiJ ≪≫ rebr PiJ tenWordJ = 𝟙`, re-typed

G3 worker a0426, 2026-10-27. `xra_rebrJ_rJ` from `rebr_trans`/`rebr_refl` (maxHeartbeats 1600000: the defeq of the re-typed homs unfolds the
`Word.eval` of `gamma1PiJWord`) and its associated form `xra_rebrJ_rJ_assoc`. Axioms: standard + the bookkeeping node. -/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

set_option maxHeartbeats 1600000 in
/-- `rebr tenWordJ PiJ ≪≫ rebr PiJ tenWordJ = rebr tenWordJ tenWordJ = 𝟙` (`rebr_trans`, `rebr_refl`), re-typed. -/
theorem xra_rebrJ_rJ (d : TwoDualizableData A) : xra_rebrJ d ≪≫ xra_rJ d = Iso.refl _ := by
  ext
  have h := congrArg Iso.hom (rebr_trans (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) (gamma1PiJWord d) (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) rfl rfl)
  rw [rebr_refl] at h
  simp only [Iso.trans_hom, Iso.refl_hom] at h ⊢
  exact h

/-- `xra_rebrJ_rJ` in the associated form `simp` meets. -/
theorem xra_rebrJ_rJ_assoc (d : TwoDualizableData A) {Z : xra_tenSrc d ⟶ xra_tenTgt d} (X : xra_ev d (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) ≅ Z) :
    xra_rebrJ d ≪≫ (xra_rJ d ≪≫ X) = X := by
  rw [← Iso.trans_assoc, xra_rebrJ_rJ, Iso.refl_trans]

end

end TwoDualizableData

end Cattrace
