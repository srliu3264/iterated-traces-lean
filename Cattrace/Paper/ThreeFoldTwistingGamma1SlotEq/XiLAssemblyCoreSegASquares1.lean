import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegAZ

/-! # `XiLAssemblyCoreSegASquares1`: the regrouping squares of SEG-A, carry moves 1–3 and 8–12`

G3 left holder of `gamma1Slot_xi`, 2026-10-30 (prefix `xlc_`; no `sorry`). The regrouping-naturality squares of SEG-A, one per event pass
(moves 1–3: E*_8 past E*_d, C_a, E_6; moves 8–12: E*_8 past N, M, C_5, E*_b, C_1): G4's step cell on the 17-event word (the braid block = four crossings) followed by the regrouping `xlc_segA_rho_k` equals the regrouping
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
/-- square 1 (E*_8 past E*_d; shape Q at depth 6): G4's step and the carry's pass are the same cell up to the regrouping -/
theorem xlc_segA_sq1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eACarry35Step1 d M N P ≪≫ xlc_segA_rho1 d M N P =
      xlc_segA_rho0 d M N P ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (srcBottomPast d.evDual (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) _ ≪≫ α_ _ _ _))))))))) := by
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_shQ _ _))))))

set_option maxHeartbeats 4000000 in
/-- square 2 (E*_8 past C_a; shape Q at depth 6): G4's step and the carry's pass are the same cell up to the regrouping -/
theorem xlc_segA_sq2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eACarry35Step2 d M N P ≪≫ xlc_segA_rho2 d M N P =
      xlc_segA_rho1 d M N P ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))))) _ ≪≫ α_ _ _ _)))))))) := by
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_shQ _ _))))))

set_option maxHeartbeats 4000000 in
/-- square 3 (E*_8 past E_6; shape Q at depth 6): G4's step and the carry's pass are the same cell up to the regrouping -/
theorem xlc_segA_sq3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eACarry35Step3 d M N P ≪≫ xlc_segA_rho3 d M N P =
      xlc_segA_rho2 d M N P ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))))))) _ ≪≫ α_ _ _ _))))))) := by
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_shQ _ _))))))

set_option maxHeartbeats 4000000 in
/-- square 8 (E*_8 past N; shape P at depth 5): G4's step and the carry's pass are the same cell up to the regrouping -/
theorem xlc_segA_sq8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eACarry35Step8 d M N P ≪≫ xlc_segA_rho8 d M N P =
      xlc_segA_rho7 d M N P ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N)))))))) _ ≪≫ α_ _ _ _))))) := by
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _)))))

set_option maxHeartbeats 4000000 in
/-- square 9 (E*_8 past M; shape P at depth 4): G4's step and the carry's pass are the same cell up to the regrouping -/
theorem xlc_segA_sq9 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eACarry35Step9 d M N P ≪≫ xlc_segA_rho9 d M N P =
      xlc_segA_rho8 d M N P ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual ((blockInterchange M (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ assoc d.dual A (d.dual ⊗ (d.dual ⊗ A)))))).symm))) _ ≪≫ α_ _ _ _)))) := by
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _))))

set_option maxHeartbeats 4000000 in
/-- square 10 (E*_8 past C_5; shape P at depth 3): G4's step and the carry's pass are the same cell up to the regrouping -/
theorem xlc_segA_sq10 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eACarry35Step10 d M N P ≪≫ xlc_segA_rho10 d M N P =
      xlc_segA_rho9 d M N P ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso ((srcBottomPast d.coev (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))))))).symm) _ ≪≫ α_ _ _ _))) := by
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _)))

set_option maxHeartbeats 4000000 in
/-- square 11 (E*_8 past E*_b; shape P at depth 2): G4's step and the carry's pass are the same cell up to the regrouping -/
theorem xlc_segA_sq11 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eACarry35Step11 d M N P ≪≫ xlc_segA_rho11 d M N P =
      xlc_segA_rho10 d M N P ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.evDual (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)))))) _ ≪≫ α_ _ _ _)) := by
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _))

set_option maxHeartbeats 4000000 in
/-- square 12 (E*_8 past C_1; shape P at depth 1): G4's step and the carry's pass are the same cell up to the regrouping -/
theorem xlc_segA_sq12 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eACarry35Step12 d M N P ≪≫ xlc_segA_rho12 d M N P =
      xlc_segA_rho11 d M N P ≪≫
        whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso ((srcBottomPast d.coev (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))).symm) _ ≪≫ α_ _ _ _) := by
  exact xlc_wl_sq _ (xlc_passBefore _ _)

end

end TwoDualizableData
end Cattrace
