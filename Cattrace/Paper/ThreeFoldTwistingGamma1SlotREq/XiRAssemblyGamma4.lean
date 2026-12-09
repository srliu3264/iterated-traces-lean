import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRAssemblyGamma1

/-! # XiRAssemblyGamma4 — `xiRSigmaB` at `tenWordC2` re-typed

G3 worker a0426, 2026-10-27. `xra_sigmaB'`: a3502's `xiRSigmaB` with its rebr replaced by `xra_rebrC2`; `xra_sigmaB'_eq` by `rfl` after a `dsimp only [Word.eval, Obj.eval]`
normalisation of `gamma1PiPrimeWord`'s eval. -/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- `xiRSigmaB` at `tenWordC2` with its rebr re-typed. -/
def xra_sigmaB' (d : TwoDualizableData A) (M N P : A ⟶ A) : xra_frameOf d M N P (xra_ev d (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A)) ≅ gamma1S4Word55 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (xra_rebrC2 d) _ ≪≫ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm).symm))))))))


/-- `xiRSigmaB` at `tenWordC2` is its re-typed copy: `rfl` after the `dsimp` normalisation of the `Word.eval` of `gamma1PiPrimeWord`
(eleven factors; the direct `rfl` took 26 s, this takes 4). -/
theorem xra_sigmaB'_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xiRSigmaB d M N P (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A) rfl = xra_sigmaB' d M N P := by
  unfold xiRSigmaB xra_sigmaB'
  dsimp only [gamma1PiPrimeWord, Word.eval, Obj.eval]
  rfl

end

end TwoDualizableData

end Cattrace
