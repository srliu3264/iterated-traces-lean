import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.J.J1.Runs.W14
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.J.J1.Runs.W16
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.J.J1.Chain
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.MN.Exch
import Cattrace.Bicategory.Monoidal.NecklaceSrcTop

/-!
# lcj1s9: part P1 of the generated module chain (G4 emitter)
Generated cells, words and squares; estimated 7 s.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-! ### (MN⁺) of segment 9 of lcj1 (cells 15-16) -/

/-- The normalizer's run on the old word (77 steps). -/
noncomputable def lcj1s9A (d : TwoDualizableData A) (M N P : A ⟶ A) : lcj1CWord14 d M N P ≅ lcj1w14Word77 d M N P :=
  lcj1w14Step1 d M N P ≪≫
    lcj1w14Step2 d M N P ≪≫
    lcj1w14Step3 d M N P ≪≫
    lcj1w14Step4 d M N P ≪≫
    lcj1w14Step5 d M N P ≪≫
    lcj1w14Step6 d M N P ≪≫
    lcj1w14Step7 d M N P ≪≫
    lcj1w14Step8 d M N P ≪≫
    lcj1w14Step9 d M N P ≪≫
    lcj1w14Step10 d M N P ≪≫
    lcj1w14Step11 d M N P ≪≫
    lcj1w14Step12 d M N P ≪≫
    lcj1w14Step13 d M N P ≪≫
    lcj1w14Step14 d M N P ≪≫
    lcj1w14Step15 d M N P ≪≫
    lcj1w14Step16 d M N P ≪≫
    lcj1w14Step17 d M N P ≪≫
    lcj1w14Step18 d M N P ≪≫
    lcj1w14Step19 d M N P ≪≫
    lcj1w14Step20 d M N P ≪≫
    lcj1w14Step21 d M N P ≪≫
    lcj1w14Step22 d M N P ≪≫
    lcj1w14Step23 d M N P ≪≫
    lcj1w14Step24 d M N P ≪≫
    lcj1w14Step25 d M N P ≪≫
    lcj1w14Step26 d M N P ≪≫
    lcj1w14Step27 d M N P ≪≫
    lcj1w14Step28 d M N P ≪≫
    lcj1w14Step29 d M N P ≪≫
    lcj1w14Step30 d M N P ≪≫
    lcj1w14Step31 d M N P ≪≫
    lcj1w14Step32 d M N P ≪≫
    lcj1w14Step33 d M N P ≪≫
    lcj1w14Step34 d M N P ≪≫
    lcj1w14Step35 d M N P ≪≫
    lcj1w14Step36 d M N P ≪≫
    lcj1w14Step37 d M N P ≪≫
    lcj1w14Step38 d M N P ≪≫
    lcj1w14Step39 d M N P ≪≫
    lcj1w14Step40 d M N P ≪≫
    lcj1w14Step41 d M N P ≪≫
    lcj1w14Step42 d M N P ≪≫
    lcj1w14Step43 d M N P ≪≫
    lcj1w14Step44 d M N P ≪≫
    lcj1w14Step45 d M N P ≪≫
    lcj1w14Step46 d M N P ≪≫
    lcj1w14Step47 d M N P ≪≫
    lcj1w14Step48 d M N P ≪≫
    lcj1w14Step49 d M N P ≪≫
    lcj1w14Step50 d M N P ≪≫
    lcj1w14Step51 d M N P ≪≫
    lcj1w14Step52 d M N P ≪≫
    lcj1w14Step53 d M N P ≪≫
    lcj1w14Step54 d M N P ≪≫
    lcj1w14Step55 d M N P ≪≫
    lcj1w14Step56 d M N P ≪≫
    lcj1w14Step57 d M N P ≪≫
    lcj1w14Step58 d M N P ≪≫
    lcj1w14Step59 d M N P ≪≫
    lcj1w14Step60 d M N P ≪≫
    lcj1w14Step61 d M N P ≪≫
    lcj1w14Step62 d M N P ≪≫
    lcj1w14Step63 d M N P ≪≫
    lcj1w14Step64 d M N P ≪≫
    lcj1w14Step65 d M N P ≪≫
    lcj1w14Step66 d M N P ≪≫
    lcj1w14Step67 d M N P ≪≫
    lcj1w14Step68 d M N P ≪≫
    lcj1w14Step69 d M N P ≪≫
    lcj1w14Step70 d M N P ≪≫
    lcj1w14Step71 d M N P ≪≫
    lcj1w14Step72 d M N P ≪≫
    lcj1w14Step73 d M N P ≪≫
    lcj1w14Step74 d M N P ≪≫
    lcj1w14Step75 d M N P ≪≫
    lcj1w14Step76 d M N P ≪≫
    lcj1w14Step77 d M N P

/-- A word of the transported chain: `Cc, E8, bp, P, C1, nrmjC1_1, M, E6, Eb, Ca, N, Ed, b, Ex`. -/
abbrev lcj1s9NW1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.coev ⊗ₘ 𝟙 d.dual) ≫ assoc A d.dual d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (braid A d.dual) ≫ d.ev

/-- the run's step 1 moved before the chain's move 2: `C1` jumps under `e8A*`. -/
noncomputable def lcj1s9NC2 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcj1CWord15 d M N P ≅ lcj1s9NW1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (jumpUnderTop d.dual d.coev)))) _ ≪≫ α_ _ _ _)))))

/-- the chain's move 1 after the run's step 1: `Cc` past `E8`, both inserted at the top of the empty stacking (`srcEmptyPast`). -/
noncomputable def lcj1s9NC3 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcj1w14Word1 d M N P ≅ lcj1s9NW1 d M N P :=
  ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcEmptyPast d.evDual d.coev) _ ≪≫ α_ _ _ _)

/-- the chain's move 2 after the run's step 1: `Eb` jumps over `c1A*`. -/
noncomputable def lcj1s9NC4 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcj1s9NW1 d M N P ≅ lcj1w16Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (jumpOverTop d.dual d.evDual)))) _ ≪≫ α_ _ _ _)))))))))

/-- Interchange: the chain's move 2 past the run's step 1. -/
theorem lcj1s9NS5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (lcj1CStep16 d M N P).hom ≫ (lcj1w16Step1 d M N P).hom = (lcj1s9NC2 d M N P).hom ≫ (lcj1s9NC4 d M N P).hom := by
  simp only [lcj1CStep16, lcj1w16Step1, lcj1s9NC2, lcj1s9NC4, Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ◁ (z))))) (dtExch12 _ _).symm

/-- Interchange: the chain's move 1 past the run's step 1. -/
theorem lcj1s9NS6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (lcj1CStep15 d M N P).hom ≫ (lcj1s9NC2 d M N P).hom = (lcj1w14Step1 d M N P).hom ≫ (lcj1s9NC3 d M N P).hom := by
  simp only [lcj1CStep15, lcj1s9NC2, lcj1w14Step1, lcj1s9NC3, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  exact congrArg (fun z => z) (dtExch22 _ _)

/-- A word of the transported chain: `Cc, E8, bp, P, C1, nrmjC1_2, nrmjC1_1, M, E6, Eb, Ca, N, Ed, b, Ex`. -/
abbrev lcj1s9NW7 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (braid A d.dual) ≫ d.ev

/-- the run's step 2 moved before the chain's move 2: `C1` jumps under `pA`. -/
noncomputable def lcj1s9NC8 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcj1s9NW1 d M N P ≅ lcj1s9NW7 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (jumpUnderStrand A d.dual d.coev))) _ ≪≫ α_ _ _ _)))))

/-- the chain's move 1 after the run's step 2: `Cc` past `E8`, both inserted at the top of the empty stacking (`srcEmptyPast`). -/
noncomputable def lcj1s9NC9 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcj1w14Word2 d M N P ≅ lcj1s9NW7 d M N P :=
  ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcEmptyPast d.evDual d.coev) _ ≪≫ α_ _ _ _)

/-- the chain's move 2 after the run's step 2: `Eb` jumps over `c1A*`. -/
noncomputable def lcj1s9NC10 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcj1s9NW7 d M N P ≅ lcj1w16Word2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (jumpOverTop d.dual d.evDual)))) _ ≪≫ α_ _ _ _))))))))))

/-- Interchange: the chain's move 2 past the run's step 2. -/
theorem lcj1s9NS11 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (lcj1s9NC4 d M N P).hom ≫ (lcj1w16Step2 d M N P).hom = (lcj1s9NC8 d M N P).hom ≫ (lcj1s9NC10 d M N P).hom := by
  simp only [lcj1s9NC4, lcj1w16Step2, lcj1s9NC8, lcj1s9NC10, Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ◁ (z))))) (dtExch12 _ _).symm

/-- Interchange: the chain's move 1 past the run's step 2. -/
theorem lcj1s9NS12 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (lcj1s9NC3 d M N P).hom ≫ (lcj1s9NC8 d M N P).hom = (lcj1w14Step2 d M N P).hom ≫ (lcj1s9NC9 d M N P).hom := by
  simp only [lcj1s9NC3, lcj1s9NC8, lcj1w14Step2, lcj1s9NC9, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  exact congrArg (fun z => z) (dtExch22 _ _)

/-- A word of the transported chain: `Cc, E8, bp, P, C1, nrmjC1_3, nrmjC1_2, nrmjC1_1, M, E6, Eb, Ca, N, Ed, b, Ex`. -/
abbrev lcj1s9NW13 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (braid A d.dual) ≫ d.ev

/-- the run's step 3 moved before the chain's move 2: `C1` jumps under `ccA*`. -/
noncomputable def lcj1s9NC14 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcj1s9NW7 d M N P ≅ lcj1s9NW13 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (jumpUnderStrand d.dual (A ⊗ d.dual) d.coev)) _ ≪≫ α_ _ _ _)))))

/-- the chain's move 1 after the run's step 3: `Cc` past `E8`, both inserted at the top of the empty stacking (`srcEmptyPast`). -/
noncomputable def lcj1s9NC15 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcj1w14Word3 d M N P ≅ lcj1s9NW13 d M N P :=
  ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcEmptyPast d.evDual d.coev) _ ≪≫ α_ _ _ _)

/-- the chain's move 2 after the run's step 3: `Eb` jumps over `c1A*`. -/
noncomputable def lcj1s9NC16 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcj1s9NW13 d M N P ≅ lcj1w16Word3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (jumpOverTop d.dual d.evDual)))) _ ≪≫ α_ _ _ _)))))))))))

/-- Interchange: the chain's move 2 past the run's step 3. -/
theorem lcj1s9NS17 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (lcj1s9NC10 d M N P).hom ≫ (lcj1w16Step3 d M N P).hom = (lcj1s9NC14 d M N P).hom ≫ (lcj1s9NC16 d M N P).hom := by
  simp only [lcj1s9NC10, lcj1w16Step3, lcj1s9NC14, lcj1s9NC16, Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ◁ (z))))) (dtExch12 _ _).symm

/-- Interchange: the chain's move 1 past the run's step 3. -/
theorem lcj1s9NS18 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (lcj1s9NC9 d M N P).hom ≫ (lcj1s9NC14 d M N P).hom = (lcj1w14Step3 d M N P).hom ≫ (lcj1s9NC15 d M N P).hom := by
  simp only [lcj1s9NC9, lcj1s9NC14, lcj1w14Step3, lcj1s9NC15, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  exact congrArg (fun z => z) (dtExch22 _ _)

/-- A word of the transported chain: `Cc, E8, bp, P, C1, nrmjC1_4, nrmjC1_3, nrmjC1_2, nrmjC1_1, M, E6, Eb, Ca, N, Ed, b, Ex`. -/
abbrev lcj1s9NW19 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (braid A d.dual) ≫ d.ev

/-- the run's step 4 moved before the chain's move 2: `C1` jumps under `ccA`. -/
noncomputable def lcj1s9NC20 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcj1s9NW13 d M N P ≅ lcj1s9NW19 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (jumpUnderStrand A (d.dual ⊗ (A ⊗ d.dual)) d.coev) _ ≪≫ α_ _ _ _)))))

/-- the chain's move 1 after the run's step 4: `Cc` past `E8`, both inserted at the top of the empty stacking (`srcEmptyPast`). -/
noncomputable def lcj1s9NC21 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcj1w14Word4 d M N P ≅ lcj1s9NW19 d M N P :=
  ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcEmptyPast d.evDual d.coev) _ ≪≫ α_ _ _ _)

/-- the chain's move 2 after the run's step 4: `Eb` jumps over `c1A*`. -/
noncomputable def lcj1s9NC22 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcj1s9NW19 d M N P ≅ lcj1w16Word4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (jumpOverTop d.dual d.evDual)))) _ ≪≫ α_ _ _ _))))))))))))

/-- Interchange: the chain's move 2 past the run's step 4. -/
theorem lcj1s9NS23 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (lcj1s9NC16 d M N P).hom ≫ (lcj1w16Step4 d M N P).hom = (lcj1s9NC20 d M N P).hom ≫ (lcj1s9NC22 d M N P).hom := by
  simp only [lcj1s9NC16, lcj1w16Step4, lcj1s9NC20, lcj1s9NC22, Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ◁ (z))))) (dtExch12 _ _).symm

/-- Interchange: the chain's move 1 past the run's step 4. -/
theorem lcj1s9NS24 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (lcj1s9NC15 d M N P).hom ≫ (lcj1s9NC20 d M N P).hom = (lcj1w14Step4 d M N P).hom ≫ (lcj1s9NC21 d M N P).hom := by
  simp only [lcj1s9NC15, lcj1s9NC20, lcj1w14Step4, lcj1s9NC21, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  exact congrArg (fun z => z) (dtExch22 _ _)

end

end TwoDualizableData

end Cattrace
