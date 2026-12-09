import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningCells
import Cattrace.Bicategory.Monoidal.NecklaceSlotMoves
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words
import Cattrace.Paper.ThreeFoldTwistingMap
import Cattrace.Paper.ThreeFoldTwistingGamma2SlotR.Stage2

/-!
# Part H': the right hand program's E'-phase as engine moves, ending at `gamma2SlotRS2Word0 d M N P d.TStar`

`pentREshT` (the box splits, the carried `T'` read as `T*_A`, `T*_A` inserted after the slot box and `T_A` after `N`) then the two cells of
`gamma2SlotROpen d.TStar` (RIGHT_HAND.md §1.3, §3): the insertions from the identity (`twistTStarRemove`, `twistTRemove`), then the boxes
unfolded into the pairs `(Eb, Ca)`, `(Cc, Ed)`; the splits are bookkeeping. The last word is the generated side's `gamma2SlotRS2Word0` at
`Z = d.TStar` (`hsREWord4_eq_gamma2SlotRS2Word0`, by `rfl`).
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

/-- The event word after RD (`hsRDWord2`): the word before the first step of RE. -/
abbrev hsREWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev

/-- The word after step 1: `E8, P, Tstar, TStar2, N, M, E6`. -/
abbrev hsREWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev

/-- Step 1: the box `TStar2` (`d.TStar`) inserted after `Tstar` (`twistTStarRemove d`). -/
noncomputable def hsREStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsREWord0 d M N P ≅ hsREWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso (twistTStarRemove d).symm _))))

/-- The word after step 2: `E8, P, Tstar, TStar2, N, Tn, M, E6`. -/
abbrev hsREWord2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev

/-- Step 2: the box `Tn` (`d.T`) inserted after `N` (`twistTRemove d`). -/
noncomputable def hsREStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsREWord1 d M N P ≅ hsREWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso (twistTRemove d).symm _))))))

/-- The word after step 3: `E8, P, Tstar, Eb, Ca, N, Tn, M, E6`. -/
abbrev hsREWord3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev

/-- Step 3: the triangle `TStar2` at the top unfolded into `Eb`, `Ca` (`gamma2SlotOpen`). -/
noncomputable def hsREStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsREWord2 d M N P ≅ hsREWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual ((α_ _ _ _ ≪≫ α_ _ _ _ : d.TStar ≅ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) _ ≪≫ α_ _ _ _))))

/-- The word after step 4: `E8, P, Tstar, Eb, Ca, N, Cc, Ed, M, E6`. -/
abbrev hsREWord4 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev

/-- Step 4: the triangle `Tn` at the top unfolded into `Cc`, `Ed` (`gamma2SlotOpen`). -/
noncomputable def hsREStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsREWord3 d M N P ≅ hsREWord4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual ((whiskerLeftIso (lunitInv A) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm : d.T ≅ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A) ≫ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) _ ≪≫ α_ _ _ _)))))))

/-- The right hand program's block(s) E' as engine moves: the composite of the 4 steps. -/
noncomputable def hsRE (d : TwoDualizableData A) (M N P : A ⟶ A) : hsREWord0 d M N P ≅ hsREWord4 d M N P :=
  hsREStep1 d M N P ≪≫
    hsREStep2 d M N P ≪≫
    hsREStep3 d M N P ≪≫
    hsREStep4 d M N P

/-- The last word of the right hand program in engine form is the generated side's `gamma2SlotRS2Word0` at `Z = d.TStar` (by
definition of both). -/
theorem hsREWord4_eq_gamma2SlotRS2Word0 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsREWord4 d M N P = gamma2SlotRS2Word0 d M N P d.TStar := rfl

end

end TwoDualizableData

end Cattrace
