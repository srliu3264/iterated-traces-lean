import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.J.J1.Runs.W30
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.J.J1.Runs.W32
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.J.J1.Chain
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.MN.Exch
import Cattrace.Bicategory.Monoidal.NecklaceSrcTop

/-!
# lcj1s17: part P1 of the generated module chain (G4 emitter)
Generated cells, words and squares; estimated 4 s.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-! ### (MN⁺) of segment 17 of lcj1 (cells 31-32) -/

/-- The normalizer's run on the old word (52 steps). -/
noncomputable def lcj1s17A (d : TwoDualizableData A) (M N P : A ⟶ A) : lcj1CWord30 d M N P ≅ lcj1w30Word52 d M N P :=
  lcj1w30Step1 d M N P ≪≫
    lcj1w30Step2 d M N P ≪≫
    lcj1w30Step3 d M N P ≪≫
    lcj1w30Step4 d M N P ≪≫
    lcj1w30Step5 d M N P ≪≫
    lcj1w30Step6 d M N P ≪≫
    lcj1w30Step7 d M N P ≪≫
    lcj1w30Step8 d M N P ≪≫
    lcj1w30Step9 d M N P ≪≫
    lcj1w30Step10 d M N P ≪≫
    lcj1w30Step11 d M N P ≪≫
    lcj1w30Step12 d M N P ≪≫
    lcj1w30Step13 d M N P ≪≫
    lcj1w30Step14 d M N P ≪≫
    lcj1w30Step15 d M N P ≪≫
    lcj1w30Step16 d M N P ≪≫
    lcj1w30Step17 d M N P ≪≫
    lcj1w30Step18 d M N P ≪≫
    lcj1w30Step19 d M N P ≪≫
    lcj1w30Step20 d M N P ≪≫
    lcj1w30Step21 d M N P ≪≫
    lcj1w30Step22 d M N P ≪≫
    lcj1w30Step23 d M N P ≪≫
    lcj1w30Step24 d M N P ≪≫
    lcj1w30Step25 d M N P ≪≫
    lcj1w30Step26 d M N P ≪≫
    lcj1w30Step27 d M N P ≪≫
    lcj1w30Step28 d M N P ≪≫
    lcj1w30Step29 d M N P ≪≫
    lcj1w30Step30 d M N P ≪≫
    lcj1w30Step31 d M N P ≪≫
    lcj1w30Step32 d M N P ≪≫
    lcj1w30Step33 d M N P ≪≫
    lcj1w30Step34 d M N P ≪≫
    lcj1w30Step35 d M N P ≪≫
    lcj1w30Step36 d M N P ≪≫
    lcj1w30Step37 d M N P ≪≫
    lcj1w30Step38 d M N P ≪≫
    lcj1w30Step39 d M N P ≪≫
    lcj1w30Step40 d M N P ≪≫
    lcj1w30Step41 d M N P ≪≫
    lcj1w30Step42 d M N P ≪≫
    lcj1w30Step43 d M N P ≪≫
    lcj1w30Step44 d M N P ≪≫
    lcj1w30Step45 d M N P ≪≫
    lcj1w30Step46 d M N P ≪≫
    lcj1w30Step47 d M N P ≪≫
    lcj1w30Step48 d M N P ≪≫
    lcj1w30Step49 d M N P ≪≫
    lcj1w30Step50 d M N P ≪≫
    lcj1w30Step51 d M N P ≪≫
    lcj1w30Step52 d M N P

/-- A word of the transported chain: `Cc, C1, E8, jE8, bp, P, M, jC1, E6, Eb, X1, Ca, N, Ed, b, Ex`. -/
abbrev lcj1s17NW1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))))) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (braid A d.dual) ≫ d.ev

noncomputable def lcj1s17NX2Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((M ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ (𝟙 d.dual)))))) ≫ ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual))))))))) ≅ (((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))) ≫ ((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (M ⊗ₘ (𝟙 d.dual))))))) :=
  Word.transport M (Word.comp (Word.assocInv (Obj.atom (none : Option B)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual)))))) (Word.comp (Word.braid (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))) (Obj.tensor (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual)))))) (Word.comp (Word.assoc (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual)))) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual)))) (Word.whiskerL (Obj.atom (some A)) (Word.comp (Word.assoc (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual))) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual)))) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some A)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))))))))))

/-- the run's step 1 moved before the chain's move 2: `M` across `jC1` (its strand braided). -/
noncomputable def lcj1s17NC2 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcj1CWord31 d M N P ≅ lcj1s17NW1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((lcj1s17NX2Aux1 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))))).symm ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual))))))))) _ ≪≫ α_ _ _ _)))))))

noncomputable def lcj1s17NX3Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ d.dual))))))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A (A ⊗ d.dual)) ≫ ((braid (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (assoc A d.dual (d.dual ⊗ A)))))) ≅ ((assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((assocInv (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ ((𝟙 d.dual ⊗ₘ (braid (d.dual ⊗ A) (A ⊗ d.dual))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A)))))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))) :=
  rebr (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))))) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))))

/-- the chain's move 1 after the run's step 1: hexagon merge of `k3`, `jE8`. -/
noncomputable def lcj1s17NC3 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcj1w30Word1 d M N P ≅ lcj1s17NW1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₁ A ((lcj1s17NX3Aux1 d M N P) ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) (whiskerRightIso ((hexRVar₁ (d.dual ⊗ A) d.dual (A ⊗ d.dual)).symm) ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))) _))))

/-- the chain's move 2 after the run's step 1: `Eb` past `E6`. -/
noncomputable def lcj1s17NC4 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcj1s17NW1 d M N P ≅ lcj1w32Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A ((sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))).symm)))) _ ≪≫ α_ _ _ _)))))))))

/-- Interchange: the chain's move 2 past the run's step 1. -/
theorem lcj1s17NS5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (lcj1CStep32 d M N P).hom ≫ (lcj1w32Step1 d M N P).hom = (lcj1s17NC2 d M N P).hom ≫ (lcj1s17NC4 d M N P).hom := by
  simp only [lcj1CStep32, lcj1w32Step1, lcj1s17NC2, lcj1s17NC4, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.coev ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ ((assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))))) ◁ (z))))))) (dtExch22 _ _).symm

/-- Interchange: the chain's move 1 past the run's step 1. -/
theorem lcj1s17NS6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (lcj1CStep31 d M N P).hom ≫ (lcj1s17NC2 d M N P).hom = (lcj1w30Step1 d M N P).hom ≫ (lcj1s17NC3 d M N P).hom := by
  simp only [lcj1CStep31, lcj1s17NC2, lcj1w30Step1, lcj1s17NC3, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.coev ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))) ◁ (z)))) (dtExch21 _ _)

/-- A word of the transported chain: `Cc, C1, E8, k3+jE8, bp, P, M, jC1, nrmlE6_1, Eb, E6, X1, Ca, N, Ed, b, Ex`. -/
abbrev lcj1s17NW8 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))))) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (braid A d.dual) ≫ d.ev

noncomputable def lcj1s17NX9Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ d.dual))))))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A (A ⊗ d.dual)) ≫ ((braid (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (assoc A d.dual (d.dual ⊗ A)))))) ≅ ((assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((assocInv (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ ((𝟙 d.dual ⊗ₘ (braid (d.dual ⊗ A) (A ⊗ d.dual))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A)))))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))) :=
  rebr (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))))) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))))

/-- the residual's move 1 after the brick: hexagon merge of `k3`, `jE8`. -/
noncomputable def lcj1s17NC9 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcj1w30Word3 d M N P ≅ lcj1s17NW8 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₁ A ((lcj1s17NX9Aux1 d M N P) ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) (whiskerRightIso ((hexRVar₁ (d.dual ⊗ A) d.dual (A ⊗ d.dual)).symm) ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))) _))))

/-- A word of the transported chain: `Cc, C1, E8, k3+jE8, bp, P, M, jC1, Eb, nrmlE6_1, E6, X1, Ca, N, Ed, b, Ex`. -/
abbrev lcj1s17NW10 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))))) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (braid A d.dual) ≫ d.ev

noncomputable def lcj1s17NX11Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual)) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A))))) ≅ (((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))) ≫ ((((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))))) :=
  rebr (Word.comp (Word.whiskerR (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual))) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))) (Word.comp (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))))

/-- the residual's move 2 after the brick: the top insertion `Eb` carried before `nrmlE6_1`. -/
noncomputable def lcj1s17NC11 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcj1s17NW8 d M N P ≅ lcj1s17NW10 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (whiskerLeftIso ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual)) (tlWhisk d.dual (topInsertUnnest d.dual A d.evDual) ≪≫ tlComp₁₂ d.dual (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual (d.dual ⊗ A) d.evDual) (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (d.dual ⊗ A))) (α_ _ _ _)) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual))) ((𝟙 (d.dual ⊗ (d.dual ⊗ A)) ⊗ₘ d.evDual) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A))))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ d.dual))) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual)) d.evDual).symm ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ d.evDual) (lcj1s17NX11Aux1 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (tlWhisk d.dual (topInsertUnnest A d.dual d.evDual) ≪≫ tlComp₁₂ d.dual (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual (A ⊗ d.dual) d.evDual) (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ d.dual))) (α_ _ _ _)).symm ((((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A))))))))) _ ≪≫ α_ _ _ _)))))))))

/-- the residual's move 3 after the brick: (B5)⁻¹ the sink `E6` absorbs `nrmlE6_1` (slide back over `c1A*`). -/
noncomputable def lcj1s17NC12 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcj1s17NW10 d M N P ≅ lcj1w32Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (slideOverT d.ev d.dual (d.dual ⊗ A))))).symm) _))))))))))

end

end TwoDualizableData

end Cattrace
