import Cattrace.Paper.CompareThreeShadowsPentagonRightBraid.NormB
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjPentRnBSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.FrameOpen

/-!
# `rcR_conjPentRnB`, the rung casts (G1 hand CRB for G3 RESIDUE_R, 2026-10-31; SCOPE_CONJ.md §2–3)

At every word `k` of the slotted route `pentRnB d M N P (d.coevDual ≫ d.coev)` the slot `Z₀ = C*_7 ⊙ C_1` sits in F-form
`assocInv ≫ (Z₀ ⊗ₘ 𝟙 R) ≫ assoc` at letter 2 (words 0–7), 3 (8–9) or 4 (10–15); its opening by `slotSinkSrc` followed by the associator
to the right-nested word is the opened route's word `o(k)` (`o(k) = k` for `k ≤ 7`, `9, 10` for `k = 8, 9`, `k + 2` for `k ≥ 10`) — by text.
The first and last rung casts are the landed openings `rcR_openPentB0`, `rcR_openBPent` (by `rfl`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

variable (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- The rung cast at word 0: the slot at letter 2 opened into `C*_7`, `C_1`. -/
def rcR_conjPentRnBOpen_0 : pentRnBWord0 d M N P (d.coevDual ≫ d.coev) ≅ rcRpentRnBOpWord0 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (slotSinkSrc d.coevDual d.coev _) _ ≪≫ α_ _ _ _))

/-- The rung cast at word 1: the slot at letter 2 opened into `C*_7`, `C_1`. -/
def rcR_conjPentRnBOpen_1 : pentRnBWord1 d M N P (d.coevDual ≫ d.coev) ≅ rcRpentRnBOpWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (slotSinkSrc d.coevDual d.coev _) _ ≪≫ α_ _ _ _))

/-- The rung cast at word 2: the slot at letter 2 opened into `C*_7`, `C_1`. -/
def rcR_conjPentRnBOpen_2 : pentRnBWord2 d M N P (d.coevDual ≫ d.coev) ≅ rcRpentRnBOpWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (slotSinkSrc d.coevDual d.coev _) _ ≪≫ α_ _ _ _))

/-- The rung cast at word 3: the slot at letter 2 opened into `C*_7`, `C_1`. -/
def rcR_conjPentRnBOpen_3 : pentRnBWord3 d M N P (d.coevDual ≫ d.coev) ≅ rcRpentRnBOpWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (slotSinkSrc d.coevDual d.coev _) _ ≪≫ α_ _ _ _))

/-- The rung cast at word 4: the slot at letter 2 opened into `C*_7`, `C_1`. -/
def rcR_conjPentRnBOpen_4 : pentRnBWord4 d M N P (d.coevDual ≫ d.coev) ≅ rcRpentRnBOpWord4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (slotSinkSrc d.coevDual d.coev _) _ ≪≫ α_ _ _ _))

/-- The rung cast at word 5: the slot at letter 2 opened into `C*_7`, `C_1`. -/
def rcR_conjPentRnBOpen_5 : pentRnBWord5 d M N P (d.coevDual ≫ d.coev) ≅ rcRpentRnBOpWord5 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (slotSinkSrc d.coevDual d.coev _) _ ≪≫ α_ _ _ _))

/-- The rung cast at word 6: the slot at letter 2 opened into `C*_7`, `C_1`. -/
def rcR_conjPentRnBOpen_6 : pentRnBWord6 d M N P (d.coevDual ≫ d.coev) ≅ rcRpentRnBOpWord6 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (slotSinkSrc d.coevDual d.coev _) _ ≪≫ α_ _ _ _))

/-- The rung cast at word 7: the slot at letter 2 opened into `C*_7`, `C_1`. -/
def rcR_conjPentRnBOpen_7 : pentRnBWord7 d M N P (d.coevDual ≫ d.coev) ≅ rcRpentRnBOpWord7 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (slotSinkSrc d.coevDual d.coev _) _ ≪≫ α_ _ _ _))

/-- The rung cast at word 8: the slot at letter 3 opened into `C*_7`, `C_1`. -/
def rcR_conjPentRnBOpen_8 : pentRnBWord8 d M N P (d.coevDual ≫ d.coev) ≅ rcRpentRnBOpWord9 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (slotSinkSrc d.coevDual d.coev _) _ ≪≫ α_ _ _ _)))

/-- The rung cast at word 9: the slot at letter 3 opened into `C*_7`, `C_1`. -/
def rcR_conjPentRnBOpen_9 : pentRnBWord9 d M N P (d.coevDual ≫ d.coev) ≅ rcRpentRnBOpWord10 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (slotSinkSrc d.coevDual d.coev _) _ ≪≫ α_ _ _ _)))

/-- The rung cast at word 10: the slot at letter 4 opened into `C*_7`, `C_1`. -/
def rcR_conjPentRnBOpen_10 : pentRnBWord10 d M N P (d.coevDual ≫ d.coev) ≅ rcRpentRnBOpWord12 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (slotSinkSrc d.coevDual d.coev _) _ ≪≫ α_ _ _ _))))

/-- The rung cast at word 11: the slot at letter 4 opened into `C*_7`, `C_1`. -/
def rcR_conjPentRnBOpen_11 : pentRnBWord11 d M N P (d.coevDual ≫ d.coev) ≅ rcRpentRnBOpWord13 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (slotSinkSrc d.coevDual d.coev _) _ ≪≫ α_ _ _ _))))

/-- The rung cast at word 12: the slot at letter 4 opened into `C*_7`, `C_1`. -/
def rcR_conjPentRnBOpen_12 : pentRnBWord12 d M N P (d.coevDual ≫ d.coev) ≅ rcRpentRnBOpWord14 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (slotSinkSrc d.coevDual d.coev _) _ ≪≫ α_ _ _ _))))

/-- The rung cast at word 13: the slot at letter 4 opened into `C*_7`, `C_1`. -/
def rcR_conjPentRnBOpen_13 : pentRnBWord13 d M N P (d.coevDual ≫ d.coev) ≅ rcRpentRnBOpWord15 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (slotSinkSrc d.coevDual d.coev _) _ ≪≫ α_ _ _ _))))

/-- The rung cast at word 14: the slot at letter 4 opened into `C*_7`, `C_1`. -/
def rcR_conjPentRnBOpen_14 : pentRnBWord14 d M N P (d.coevDual ≫ d.coev) ≅ rcRpentRnBOpWord16 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (slotSinkSrc d.coevDual d.coev _) _ ≪≫ α_ _ _ _))))

/-- The rung cast at word 15: the slot at letter 4 opened into `C*_7`, `C_1`. -/
def rcR_conjPentRnBOpen_15 : pentRnBWord15 d M N P (d.coevDual ≫ d.coev) ≅ rcRpentRnBOpWord17 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (slotSinkSrc d.coevDual d.coev _) _ ≪≫ α_ _ _ _))))

/-- The first rung cast is the landed start opening. -/
theorem rcR_conjPentRnB_h0 : rcR_conjPentRnBOpen_0 d M N P = rcR_openPentB0 d M N P := rfl

/-- The last rung cast is the landed end opening. -/
theorem rcR_conjPentRnB_hN : rcR_conjPentRnBOpen_15 d M N P = rcR_openBPent d M N P := rfl

end

end TwoDualizableData

end Cattrace
