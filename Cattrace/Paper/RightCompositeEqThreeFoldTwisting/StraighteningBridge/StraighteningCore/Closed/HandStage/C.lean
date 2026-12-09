import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningCells
import Cattrace.Bicategory.Monoidal.NecklaceSlotMoves
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words
import Cattrace.Paper.ThreeFoldTwistingMap

/-!
# Part H': the right hand program's block C' as engine moves

Block C' (`(rcrKappaPre dU dU P N)⁻¹ = (k17°)⁻¹ … (k1°)⁻¹`), the engine steps in the hand's order of its content rows: `(k14°)⁻¹` the sink `C2`
back across `⟦e8A* ▷ (pA eyA* eyA)⟧` whose bundle shrinks to `eyA` (hexagon split, the swap past `⟦e8A* ▷ eyA⟧`, the slide absorbed under
`e8A*`), `(k13°)⁻¹` the box block split with `P` before `N` (the interchange, a swap), `(k10°)⁻¹` `N` past the sink `C2`, `(k7°)⁻¹…(k4°)⁻¹` the
source block split into the events `E8`, `Ey` (`srcEmptyPast`), `(k3°)⁻¹` `P` past the source `Ey`, `(k1°)⁻¹` the pair `(Ey, C2)` closed into the
triangle on `pA` read as `T*_A` (the carried `T' = dU.T` as `d.TStar`: `pentRTStar` is absorbed in the reading); the other rows are bookkeeping.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false

noncomputable section

/-- The event word after RB (`hsRBWord3`): the word before the first step of RC. -/
abbrev hsRCWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- A bookkeeping cell of step 1 (`rebr`). -/
noncomputable def hsRCAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≅ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ ((braid d.dual ((A ⊗ d.dual) ⊗ A)) ≫ ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual))))) :=
  rebr (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))

/-- A bookkeeping cell of step 1 (`rebr`). -/
noncomputable def hsRCAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (((assocInv d.dual (A ⊗ d.dual) A) ≫ (((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ (braid d.dual A)) ≫ (assocInv (A ⊗ d.dual) A d.dual))))) ≫ ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual))))) ≅ (((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A)))) :=
  rebr (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Word.comp (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom A)) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A)) (Word.comp (Word.whiskerL (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Word.braid (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)))))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom A))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.atom d.dual) (Obj.atom A)))))

/-- The word after step 1: `Ey, E8, N, P, cyc2a, cyc2b, C2, M, b, E6`. -/
abbrev hsRCWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 1: hexagon split (HR) of `cyc2`: its bundle under `(pA eyA*)` first. -/
noncomputable def hsRCStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCWord0 d M N P ≅ hsRCWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso ((hsRCAux1 d M N P) ≪≫ whiskerLeftIso (𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) (whiskerRightIso (hexRVar₁ d.dual (A ⊗ d.dual) A) ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≪≫ (hsRCAux2 d M N P)) _ ≪≫ α_ _ _ _)))))

/-- The word after step 2: `Ey, E8, N, P, cyc2a, C2, bp, M, b, E6`. -/
abbrev hsRCWord2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (assocInv A d.dual (d.dual ⊗ A) ≫ (d.coevDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)) ≫ (braid d.dual A) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 2: `C2` past `cyc2b`. -/
noncomputable def hsRCStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCWord1 d M N P ≅ hsRCWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast d.coevDual (braid d.dual A)) _ ≪≫ α_ _ _ _))))))

/-- The word after step 3: `Ey, E8, N, P, C2, bp, M, b, E6`. -/
abbrev hsRCWord3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (braid d.dual A) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 3: (B5)⁻¹ the sink `C2` absorbs `cyc2a` (slide back under `e8A*`). -/
noncomputable def hsRCStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCWord2 d M N P ≅ hsRCWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((slideUnderT d.coevDual d.dual A).symm) _)))))

/-- The word after step 4: `Ey, E8, P, N, C2, bp, M, b, E6`. -/
abbrev hsRCWord4 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (braid d.dual A) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 4: `P` past `N`. -/
noncomputable def hsRCStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCWord3 d M N P ≅ hsRCWord4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (blockInterchange P (𝟙 d.dual ⊗ₘ N))) _ ≪≫ α_ _ _ _)))

/-- The word after step 5: `Ey, E8, P, C2, N, bp, M, b, E6`. -/
abbrev hsRCWord5 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (braid d.dual A) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 5: `C2` past `N`. -/
noncomputable def hsRCStep5 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCWord4 d M N P ≅ hsRCWord5 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (sinkBottomPast d.coevDual N)) _ ≪≫ α_ _ _ _))))

/-- The word after step 6: `E8, Ey, P, C2, N, bp, M, b, E6`. -/
abbrev hsRCWord6 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (braid d.dual A) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 6: `E8` past `Ey`. -/
noncomputable def hsRCStep6 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCWord5 d M N P ≅ hsRCWord6 d M N P :=
  ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcEmptyPast d.evDual d.evDual) _ ≪≫ α_ _ _ _)

/-- The word after step 7: `E8, P, Ey, C2, N, bp, M, b, E6`. -/
abbrev hsRCWord7 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (braid d.dual A) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 7: the top box `P` past `Ey` (inserted above its strand `pA`; `runitInvNaturality`, `blockInterchange`). -/
noncomputable def hsRCStep7 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCWord6 d M N P ≅ hsRCWord7 d M N P :=
  whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((tlComp₂₂ d.dual ((α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality P) (𝟙 A ⊗ₘ d.evDual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv A) (blockInterchange P d.evDual).symm ≪≫ (α_ _ _ _).symm)).symm) _ ≪≫ α_ _ _ _))

/-- The word after step 8: `E8, P, Tstar, N, bp, M, b, E6`. -/
abbrev hsRCWord8 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (braid d.dual A) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 8: the pair `Ey`, `C2` closed into the triangle `Tstar` (`d.TStar`, at the top). -/
noncomputable def hsRCStep8 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCWord7 d M N P ≅ hsRCWord8 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((tlComp₁₂ d.dual ((α_ _ _ _ ≪≫ α_ _ _ _ : d.TStar ≅ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))).symm) _)))

/-- The right hand program's block(s) C' as engine moves: the composite of the 8 steps. -/
noncomputable def hsRC (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCWord0 d M N P ≅ hsRCWord8 d M N P :=
  hsRCStep1 d M N P ≪≫
    hsRCStep2 d M N P ≪≫
    hsRCStep3 d M N P ≪≫
    hsRCStep4 d M N P ≪≫
    hsRCStep5 d M N P ≪≫
    hsRCStep6 d M N P ≪≫
    hsRCStep7 d M N P ≪≫
    hsRCStep8 d M N P

end

end TwoDualizableData

end Cattrace
