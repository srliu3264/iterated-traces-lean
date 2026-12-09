import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.J.J1.Runs.W10
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.J.J1.Runs.W12
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.J.J1.Chain
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.MN.Exch
import Cattrace.Bicategory.Monoidal.NecklaceSrcTop

/-!
# lcj1s7: part P1 of the generated module chain (G4 emitter)
Generated cells, words and squares; estimated 1 s.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-! ### (MN⁺) of segment 7 of lcj1 (cells 11-12) -/

/-- The normalizer's run on the old word (83 steps). -/
noncomputable def lcj1s7A (d : TwoDualizableData A) (M N P : A ⟶ A) : lcj1CWord10 d M N P ≅ lcj1w10Word83 d M N P :=
  lcj1w10Step1 d M N P ≪≫
    lcj1w10Step2 d M N P ≪≫
    lcj1w10Step3 d M N P ≪≫
    lcj1w10Step4 d M N P ≪≫
    lcj1w10Step5 d M N P ≪≫
    lcj1w10Step6 d M N P ≪≫
    lcj1w10Step7 d M N P ≪≫
    lcj1w10Step8 d M N P ≪≫
    lcj1w10Step9 d M N P ≪≫
    lcj1w10Step10 d M N P ≪≫
    lcj1w10Step11 d M N P ≪≫
    lcj1w10Step12 d M N P ≪≫
    lcj1w10Step13 d M N P ≪≫
    lcj1w10Step14 d M N P ≪≫
    lcj1w10Step15 d M N P ≪≫
    lcj1w10Step16 d M N P ≪≫
    lcj1w10Step17 d M N P ≪≫
    lcj1w10Step18 d M N P ≪≫
    lcj1w10Step19 d M N P ≪≫
    lcj1w10Step20 d M N P ≪≫
    lcj1w10Step21 d M N P ≪≫
    lcj1w10Step22 d M N P ≪≫
    lcj1w10Step23 d M N P ≪≫
    lcj1w10Step24 d M N P ≪≫
    lcj1w10Step25 d M N P ≪≫
    lcj1w10Step26 d M N P ≪≫
    lcj1w10Step27 d M N P ≪≫
    lcj1w10Step28 d M N P ≪≫
    lcj1w10Step29 d M N P ≪≫
    lcj1w10Step30 d M N P ≪≫
    lcj1w10Step31 d M N P ≪≫
    lcj1w10Step32 d M N P ≪≫
    lcj1w10Step33 d M N P ≪≫
    lcj1w10Step34 d M N P ≪≫
    lcj1w10Step35 d M N P ≪≫
    lcj1w10Step36 d M N P ≪≫
    lcj1w10Step37 d M N P ≪≫
    lcj1w10Step38 d M N P ≪≫
    lcj1w10Step39 d M N P ≪≫
    lcj1w10Step40 d M N P ≪≫
    lcj1w10Step41 d M N P ≪≫
    lcj1w10Step42 d M N P ≪≫
    lcj1w10Step43 d M N P ≪≫
    lcj1w10Step44 d M N P ≪≫
    lcj1w10Step45 d M N P ≪≫
    lcj1w10Step46 d M N P ≪≫
    lcj1w10Step47 d M N P ≪≫
    lcj1w10Step48 d M N P ≪≫
    lcj1w10Step49 d M N P ≪≫
    lcj1w10Step50 d M N P ≪≫
    lcj1w10Step51 d M N P ≪≫
    lcj1w10Step52 d M N P ≪≫
    lcj1w10Step53 d M N P ≪≫
    lcj1w10Step54 d M N P ≪≫
    lcj1w10Step55 d M N P ≪≫
    lcj1w10Step56 d M N P ≪≫
    lcj1w10Step57 d M N P ≪≫
    lcj1w10Step58 d M N P ≪≫
    lcj1w10Step59 d M N P ≪≫
    lcj1w10Step60 d M N P ≪≫
    lcj1w10Step61 d M N P ≪≫
    lcj1w10Step62 d M N P ≪≫
    lcj1w10Step63 d M N P ≪≫
    lcj1w10Step64 d M N P ≪≫
    lcj1w10Step65 d M N P ≪≫
    lcj1w10Step66 d M N P ≪≫
    lcj1w10Step67 d M N P ≪≫
    lcj1w10Step68 d M N P ≪≫
    lcj1w10Step69 d M N P ≪≫
    lcj1w10Step70 d M N P ≪≫
    lcj1w10Step71 d M N P ≪≫
    lcj1w10Step72 d M N P ≪≫
    lcj1w10Step73 d M N P ≪≫
    lcj1w10Step74 d M N P ≪≫
    lcj1w10Step75 d M N P ≪≫
    lcj1w10Step76 d M N P ≪≫
    lcj1w10Step77 d M N P ≪≫
    lcj1w10Step78 d M N P ≪≫
    lcj1w10Step79 d M N P ≪≫
    lcj1w10Step80 d M N P ≪≫
    lcj1w10Step81 d M N P ≪≫
    lcj1w10Step82 d M N P ≪≫
    lcj1w10Step83 d M N P

/-- A word of the transported chain: `E8, bp, P, C1, nrmjC1_1, Cc, M, E6, Eb, Ca, N, Ed, b, Ex`. -/
abbrev lcj1s7NW2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.coev ⊗ₘ 𝟙 d.dual) ≫ assoc A d.dual d.dual)) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (braid A d.dual) ≫ d.ev

/-- the residual's move 1 after the brick: `Cc` past `M`. -/
noncomputable def lcj1s7NC3 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcj1w10Word1 d M N P ≅ lcj1s7NW2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast d.coev (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))) _ ≪≫ α_ _ _ _))))))

/-- A word of the transported chain: `E8, bp, P, C1, Cc, nrmjC1_1, M, E6, Eb, Ca, N, Ed, b, Ex`. -/
abbrev lcj1s7NW4 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.coev ⊗ₘ 𝟙 d.dual) ≫ assoc A d.dual d.dual)) ≫ (lunitInv (A ⊗ (A ⊗ (d.dual ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (A ⊗ (d.dual ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (A ⊗ (d.dual ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (braid A d.dual) ≫ d.ev

/-- the residual's move 2 after the brick: `Cc` past `nrmjC1_1`. -/
noncomputable def lcj1s7NC5 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcj1s7NW2 d M N P ≅ lcj1s7NW4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast d.coev (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))) _ ≪≫ α_ _ _ _)))))

/-- the residual's move 3 after the brick: `Cc` past `C1`. -/
noncomputable def lcj1s7NC6 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcj1s7NW4 d M N P ≅ lcj1w12Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast d.coev (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.coev ⊗ₘ 𝟙 d.dual) ≫ assoc A d.dual d.dual))) _ ≪≫ α_ _ _ _))))

end

end TwoDualizableData

end Cattrace
