import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRAssemblyGamma1

/-! # XiRAssemblyGamma2 — `gamma1Xi` re-typed

G3 worker a0426, 2026-10-27. `xra_gammaXi'`: the text of `gamma1Xi` with its braid factor `gamma1PiJ_eq ≪≫ tenStrandBraidCompat ≪≫ gamma1PiPrime_eq⁻¹`
replaced by the explicit-typed `xra_rJ ≪≫ xra_retype tenStrandBraidCompat ≪≫ xra_rC2.symm`; `xra_gammaXi'_eq : gamma1Xi = xra_gammaXi'` by `rfl`
(structure eta and `Obj.eval`). -/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- `gamma1Xi` with its braid factor re-typed (same text otherwise). -/
def xra_gammaXi' (d : TwoDualizableData A) (M N P : A ⟶ A) : gamma1JWord41 d M N P ≅ gamma1S4Word55 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (xra_rJ d ≪≫ xra_retype d (tenStrandBraidCompat A d.dual A d.dual A d.dual A d.dual d.dual A) ≪≫ (xra_rC2 d).symm) _ ≪≫ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm).symm)))))))))

/-- `gamma1Xi` is its re-typed copy (`rfl`: structure eta and `Obj.eval`). -/
theorem xra_gammaXi'_eq (d : TwoDualizableData A) (M N P : A ⟶ A) : gamma1Xi d M N P = xra_gammaXi' d M N P := rfl

end

end TwoDualizableData

end Cattrace
