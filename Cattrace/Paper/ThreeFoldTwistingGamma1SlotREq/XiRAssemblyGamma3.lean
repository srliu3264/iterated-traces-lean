import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRAssemblyGamma1

/-! # XiRAssemblyGamma3 — `xiRSigmaA` at `tenWordJ` re-typed

G3 worker a0426, 2026-10-27. `xra_sigmaA'`: a3502's `xiRSigmaA` with its rebr replaced by `xra_rebrJ`; `xra_sigmaA'_eq` by `rfl` after a `dsimp only
[Word.eval, Obj.eval]` normalisation of `gamma1PiJWord`'s eval. -/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- `xiRSigmaA` at `tenWordJ` with its rebr re-typed. -/
def xra_sigmaA' (d : TwoDualizableData A) (M N P : A ⟶ A) : xra_frameOf d M N P (xra_ev d (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A)) ≅ gamma1JWord41 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (xra_rebrJ d) _ ≪≫ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm).symm))))))))

/-- `xiRSigmaA` at `tenWordJ` is its re-typed copy: `rfl` after the `dsimp` normalisation of the `Word.eval` of `gamma1PiJWord`. -/
theorem xra_sigmaA'_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xiRSigmaA d M N P (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) rfl = xra_sigmaA' d M N P := by
  unfold xiRSigmaA xra_sigmaA'
  dsimp only [gamma1PiJWord, Word.eval, Obj.eval]
  rfl

end

end TwoDualizableData

end Cattrace
