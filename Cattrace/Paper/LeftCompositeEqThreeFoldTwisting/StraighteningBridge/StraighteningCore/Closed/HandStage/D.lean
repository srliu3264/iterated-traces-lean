import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningCells
import Cattrace.Bicategory.Monoidal.NecklaceSlotMoves
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words
import Cattrace.Paper.ThreeFoldTwistingMap
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandStage.C

/-!
# Part H: the hand program's phase D as engine moves

Phase D (`lambdaEsh` after [G1], at `Z = 𝟙 X`; rows D1-D5): the four boxes `P`, `N`, `T`, `M` across `bp = ⟦6 ▷ 7⟧` (D3, one `Word.transport`
each) and the syllepsis `⟦6 ▷ 7⟧ ⊙ ⟦7 ▷ 6⟧ ≅ 𝟙` (D4); D1, D2, D5 are bookkeeping (the unit slot dropped, the box merge, `λ_`).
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

/-- The event word after phase C (`hsCWord8`): the word before the first step of phase D. -/
abbrev hsDWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (N ⊗ₘ 𝟙 d.dual) ≫ (d.T ⊗ₘ 𝟙 d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- A bookkeeping cell of step 1 (`Word.transport`). -/
noncomputable def hsDAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 d.dual) ⊗ₘ P) ≫ (braid d.dual A)) ≅ ((braid d.dual A) ≫ (P ⊗ₘ (𝟙 d.dual))) :=
  Word.transport P (Word.braid (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))

/-- The word after step 1: `E8, P, bp, N, T, M, cs2b, E6`. -/
abbrev hsDWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (braid d.dual A) ≫ (N ⊗ₘ 𝟙 d.dual) ≫ (d.T ⊗ₘ 𝟙 d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 1: `P` across `bp` (its strand braided). -/
noncomputable def hsDStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsDWord0 d M N P ≅ hsDWord1 d M N P :=
  whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((hsDAux1 d M N P).symm) _ ≪≫ α_ _ _ _))

/-- A bookkeeping cell of step 2 (`Word.transport`). -/
noncomputable def hsDAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 d.dual) ⊗ₘ N) ≫ (braid d.dual A)) ≅ ((braid d.dual A) ≫ (N ⊗ₘ (𝟙 d.dual))) :=
  Word.transport N (Word.braid (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))

/-- The word after step 2: `E8, P, N, bp, T, M, cs2b, E6`. -/
abbrev hsDWord2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (braid d.dual A) ≫ (d.T ⊗ₘ 𝟙 d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 2: `N` across `bp` (its strand braided). -/
noncomputable def hsDStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsDWord1 d M N P ≅ hsDWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((hsDAux2 d M N P).symm) _ ≪≫ α_ _ _ _)))

/-- A bookkeeping cell of step 3 (`Word.transport`). -/
noncomputable def hsDAux3 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 d.dual) ⊗ₘ d.T) ≫ (braid d.dual A)) ≅ ((braid d.dual A) ≫ (d.T ⊗ₘ (𝟙 d.dual))) :=
  Word.transport d.T (Word.braid (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))

/-- The word after step 3: `E8, P, N, T, bp, M, cs2b, E6`. -/
abbrev hsDWord3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (braid d.dual A) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 3: `T` across `bp` (its strand braided). -/
noncomputable def hsDStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsDWord2 d M N P ≅ hsDWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((hsDAux3 d M N P).symm) _ ≪≫ α_ _ _ _))))

/-- A bookkeeping cell of step 4 (`Word.transport`). -/
noncomputable def hsDAux4 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 d.dual) ⊗ₘ M) ≫ (braid d.dual A)) ≅ ((braid d.dual A) ≫ (M ⊗ₘ (𝟙 d.dual))) :=
  Word.transport M (Word.braid (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))

/-- The word after step 4: `E8, P, N, T, M, bp, cs2b, E6`. -/
abbrev hsDWord4 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ (braid d.dual A) ≫ (braid A d.dual) ≫ d.ev

/-- Step 4: `M` across `bp` (its strand braided). -/
noncomputable def hsDStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsDWord3 d M N P ≅ hsDWord4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((hsDAux4 d M N P).symm) _ ≪≫ α_ _ _ _)))))

/-- A bookkeeping cell of step 5 (`rebr`). -/
noncomputable def hsDAux5 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((braid d.dual A) ≫ (braid A d.dual)) ≅ ((𝟙 (d.dual ⊗ A)) ≫ (((braid d.dual A) ≫ (braid A d.dual)) ≫ (𝟙 (d.dual ⊗ A)))) :=
  rebr (Word.comp (Word.braid (Obj.atom d.dual) (Obj.atom A)) (Word.braid (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.braid (Obj.atom d.dual) (Obj.atom A)) (Word.braid (Obj.atom A) (Obj.atom d.dual))) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))

/-- A bookkeeping cell of step 5 (`rebr`). -/
noncomputable def hsDAux6 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 (d.dual ⊗ A)) ≫ ((𝟙 (d.dual ⊗ A)) ≫ (𝟙 (d.dual ⊗ A)))) ≅ (𝟙 (d.dual ⊗ A)) :=
  rebr (Word.comp (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))

/-- The word after step 5: `E8, P, N, T, M, E6`. -/
abbrev hsDWord5 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev

/-- Step 5: syllepsis (NU): `bp`, `cs2b` cancel. -/
noncomputable def hsDStep5 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsDWord4 d M N P ≅ hsDWord5 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((hsDAux5 d M N P) ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A)) (whiskerRightIso (syllepsis d.dual A) (𝟙 (d.dual ⊗ A))) ≪≫ (hsDAux6 d M N P)) _ ≪≫ λ_ _))))))

/-- The hand program's phase D as engine moves: the composite of the 5 steps. -/
noncomputable def hsD (d : TwoDualizableData A) (M N P : A ⟶ A) : hsDWord0 d M N P ≅ hsDWord5 d M N P :=
  hsDStep1 d M N P ≪≫
    hsDStep2 d M N P ≪≫
    hsDStep3 d M N P ≪≫
    hsDStep4 d M N P ≪≫
    hsDStep5 d M N P

end

end TwoDualizableData

end Cattrace
