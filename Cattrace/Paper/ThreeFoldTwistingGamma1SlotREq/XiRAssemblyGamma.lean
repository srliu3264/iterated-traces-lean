import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRAssemblyGamma1b
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRAssemblyGamma1c
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRAssemblyGamma2
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRAssemblyGamma3
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRAssemblyGamma4

/-! # XiRAssemblyGamma — σ_A ≪≫ gamma1Xi = (tenStrandBraidCompat in the frame) ≪≫ σ_B

G3 worker a0426, 2026-10-27. `xra_sigma_frame'` in the explicit world by one `simp only` (the whiskerings merge, R4⁻¹ ≪≫ R4 cancels, the braid
factors merge, the rebrs cancel, the R11 tails agree) and `xra_sigma_frame` on a3502's terms by the three `rfl` re-typings of XiRAssemblyGamma2, 3, 4 (and the rebr algebra of Gamma1b/1c).
Consumer: XiRAssembly's `xra_gammaXi_frame`. Axioms: standard + the bookkeeping node. -/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- **σ_A ≪≫ gamma1Xi = (the frame iso of tenStrandBraidCompat) ≪≫ σ_B**, in the explicit world: the whiskerings merge (`xra_wL_trans`), the
regrouping R4 cancels against its inverse (`Iso.trans_symm`, `Iso.symm_self_id_assoc`), the braid factors merge (`xra_wR_trans_assoc`) and the
rebrs cancel (`xra_rebrJ_rJ_assoc`, `xra_rC2_symm`); the R11 tails agree. -/
theorem xra_sigma_frame' (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xra_sigmaA' d M N P ≪≫ xra_gammaXi' d M N P =
      xra_frameIso' d M N P (xra_retype d (tenStrandBraidCompat A d.dual A d.dual A d.dual A d.dual d.dual A)) ≪≫ xra_sigmaB' d M N P := by
  simp only [xra_sigmaA', xra_sigmaB', xra_gammaXi', xra_frameIso', xra_wL_trans, Iso.trans_symm, Iso.symm_symm_eq,
    Iso.trans_assoc, Iso.symm_self_id_assoc, Iso.self_symm_id_assoc, xra_wR_trans_assoc, xra_rebrJ_rJ_assoc,
    xra_rC2_symm]

/-- `xra_sigma_frame'` on a3502's terms, by the three `rfl` re-typings. -/
theorem xra_sigma_frame (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xiRSigmaA d M N P (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) rfl ≪≫ gamma1Xi d M N P =
      xra_frameIso d M N P (tenStrandBraidCompat A d.dual A d.dual A d.dual A d.dual d.dual A) ≪≫ xiRSigmaB d M N P (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A) rfl := by
  rw [xra_sigmaA'_eq, xra_sigmaB'_eq, xra_gammaXi'_eq]
  exact xra_sigma_frame' d M N P

end

end TwoDualizableData

end Cattrace
