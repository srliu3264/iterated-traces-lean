import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegAZ

/-! # `XiLAssemblyCoreSegASquares2`: the regrouping squares of SEG-A, carry moves 13–16`

G3 left holder of `gamma1Slot_xi`, 2026-10-30 (prefix `xlc_`; no `sorry`). The regrouping-naturality squares of SEG-A, one per event pass
(moves 13–16: P past C*_7, E*_d, C_a, E_6): G4's step cell on the 17-event word (the braid block = four crossings) followed by the regrouping `xlc_segA_rho_k` equals the regrouping
`xlc_segA_rho_(k-1)` followed by the carry's pass (the factor of `xlc_carryT (xL_A1W0 d)`): shape Q (a pass after the block, `xlc_shQ`) or
shape P (a pass before the rest holding the block, G2's `xlc_passBefore`) under G2's `xlc_wl_sq` at the pass's depth — bicategory naturality, no field. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

set_option maxHeartbeats 4000000 in
/-- square 13 (P past C*_7; shape Q at depth 7): G4's step and the carry's pass are the same cell up to the regrouping -/
theorem xlc_segA_sq13 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eACarry35Step13 d M N P ≪≫ xlc_segA_rho13 d M N P =
      xlc_segA_rho12 d M N P ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).symm) _ ≪≫ α_ _ _ _))))))))))) := by
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_shQ _ _)))))))

set_option maxHeartbeats 4000000 in
/-- square 14 (P past E*_d; shape Q at depth 7): G4's step and the carry's pass are the same cell up to the regrouping -/
theorem xlc_segA_sq14 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eACarry35Step14 d M N P ≪≫ xlc_segA_rho14 d M N P =
      xlc_segA_rho13 d M N P ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange P (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) _ ≪≫ α_ _ _ _)))))))))) := by
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_shQ _ _)))))))

set_option maxHeartbeats 4000000 in
/-- square 15 (P past C_a; shape Q at depth 7): G4's step and the carry's pass are the same cell up to the regrouping -/
theorem xlc_segA_sq15 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eACarry35Step15 d M N P ≪≫ xlc_segA_rho15 d M N P =
      xlc_segA_rho14 d M N P ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange P (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) _ ≪≫ α_ _ _ _))))))))) := by
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_shQ _ _)))))))

set_option maxHeartbeats 4000000 in
/-- square 16 (P past E_6; shape Q at depth 7): G4's step and the carry's pass are the same cell up to the regrouping -/
theorem xlc_segA_sq16 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eACarry35Step16 d M N P ≪≫ xlc_segA_rho16 d M N P =
      xlc_segA_rho15 d M N P ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange P (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) _ ≪≫ α_ _ _ _)))))))) := by
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_shQ _ _)))))))

end

end TwoDualizableData
end Cattrace
