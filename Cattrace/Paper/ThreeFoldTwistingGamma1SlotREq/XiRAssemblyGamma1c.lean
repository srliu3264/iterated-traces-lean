import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRAssemblyGamma1

/-! # XiRAssemblyGamma1c — `(rebr PiPrime tenWordC2).symm = rebr tenWordC2 PiPrime`, re-typed

G3 worker a0426, 2026-10-27. `xra_rC2_symm` from `rebr_symm` (maxHeartbeats 1600000: the `Word.eval` of `gamma1PiPrimeWord`, eleven factors).
Axioms: standard + the bookkeeping node. -/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

set_option maxHeartbeats 1600000 in
/-- `(rebr PiPrime tenWordC2).symm = rebr tenWordC2 PiPrime` (`rebr_symm`), re-typed. -/
theorem xra_rC2_symm (d : TwoDualizableData A) : (xra_rC2 d).symm = xra_rebrC2 d := by
  ext
  have h := congrArg Iso.hom (rebr_symm (gamma1PiPrimeWord d) (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A) rfl)
  simp only [Iso.symm_hom] at h ⊢
  exact h

end

end TwoDualizableData

end Cattrace
