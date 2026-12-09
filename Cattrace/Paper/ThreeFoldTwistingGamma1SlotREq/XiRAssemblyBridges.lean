import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.SideRA
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.SideRB
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiSigma

/-! # XiRAssemblyBridges — the two openings of the right Ξ factored through the engine's frame

G3 worker a0426, 2026-10-27 (split out of XiRAssembly v1). `xra_bA : NA(Z₁') ≅ xiRWordA tenWordJ := g1eRAOpenNA ≪≫ σ_A⁻¹` and
`xra_bB : NB(Z₁') ≅ xiRWordB tenWordC2 := g1eRBOpenNB ≪≫ σ_B⁻¹` (definitions, no sorry) with `xra_openNA_factor : g1eRAOpenNA = xra_bA ≪≫ σ_A`,
`xra_openNB_factor : g1eRBOpenNB = xra_bB ≪≫ σ_B` (Iso algebra). Consumer: XiRAssembly (`xra_core`, XiR's `gamma1SlotR_xi`). -/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section
/-! ## The bridges: the openings factored through the frame -/

/-- The engine bridge of side A: `g1eRAOpenNA` with `σ_A` removed. -/
def xra_bA (d : TwoDualizableData A) (M N P : A ⟶ A) :
    gamma1SlotRNA d M N P (gamma1SlotRZ1 d) ≅ xiRWordA d M N P (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) :=
  g1eRAOpenNA d M N P ≪≫ (xiRSigmaA d M N P (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) rfl).symm

theorem xra_openNA_factor (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eRAOpenNA d M N P = xra_bA d M N P ≪≫ xiRSigmaA d M N P (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) rfl := by
  simp only [xra_bA, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]

/-- The engine bridge of side B: `g1eRBOpenNB` with `σ_B` removed. -/
def xra_bB (d : TwoDualizableData A) (M N P : A ⟶ A) :
    gamma1SlotRNB d M N P (gamma1SlotRZ1 d) ≅ xiRWordB d M N P (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A) :=
  g1eRBOpenNB d M N P ≪≫ (xiRSigmaB d M N P (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A) rfl).symm

theorem xra_openNB_factor (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eRBOpenNB d M N P = xra_bB d M N P ≪≫ xiRSigmaB d M N P (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A) rfl := by
  simp only [xra_bB, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]

end

end TwoDualizableData

end Cattrace
