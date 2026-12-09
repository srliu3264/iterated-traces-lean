import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningCells
import Cattrace.Bicategory.Monoidal.NecklaceSlotMoves
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words
import Cattrace.Paper.ThreeFoldTwistingMap

/-!
# Part H': the right hand program's blocks D' and [G2]-[G5] as engine moves

Block D' (`rcrBetaPre`: the box `P ⊙ T' ⊙ N` across `b' = ⟦e8A* ▷ pA⟧`) and `lcrLambdaTail`'s [G2]-[G5] (`λ_`, the box merge, the merged box
back across `b'`, the syllepsis `b' ⊙ b`): the net is the box `M` across `b'` (one `Word.transport`) and the syllepsis cancellation (NU);
[G2], [G3], [G6] are bookkeeping.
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

/-- The event word after RC (`hsRCWord8`): the word before the first step of RD. -/
abbrev hsRDWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (braid d.dual A) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- A bookkeeping cell of step 1 (`Word.transport`). -/
noncomputable def hsRDAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 d.dual) ⊗ₘ M) ≫ (braid d.dual A)) ≅ ((braid d.dual A) ≫ (M ⊗ₘ (𝟙 d.dual))) :=
  Word.transport M (Word.braid (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))

/-- The word after step 1: `E8, P, Tstar, N, M, bp, b, E6`. -/
abbrev hsRDWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ M) ≫ (braid d.dual A) ≫ (braid A d.dual) ≫ d.ev

/-- Step 1: `M` across `bp` (its strand braided). -/
noncomputable def hsRDStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRDWord0 d M N P ≅ hsRDWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((hsRDAux1 d M N P).symm) _ ≪≫ α_ _ _ _)))))

/-- A bookkeeping cell of step 2 (`rebr`). -/
noncomputable def hsRDAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((braid d.dual A) ≫ (braid A d.dual)) ≅ ((𝟙 (d.dual ⊗ A)) ≫ (((braid d.dual A) ≫ (braid A d.dual)) ≫ (𝟙 (d.dual ⊗ A)))) :=
  rebr (Word.comp (Word.braid (Obj.atom d.dual) (Obj.atom A)) (Word.braid (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.braid (Obj.atom d.dual) (Obj.atom A)) (Word.braid (Obj.atom A) (Obj.atom d.dual))) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))

/-- A bookkeeping cell of step 2 (`rebr`). -/
noncomputable def hsRDAux3 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 (d.dual ⊗ A)) ≫ ((𝟙 (d.dual ⊗ A)) ≫ (𝟙 (d.dual ⊗ A)))) ≅ (𝟙 (d.dual ⊗ A)) :=
  rebr (Word.comp (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))

/-- The word after step 2: `E8, P, Tstar, N, M, E6`. -/
abbrev hsRDWord2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev

/-- Step 2: syllepsis (NU): `bp`, `b` cancel. -/
noncomputable def hsRDStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRDWord1 d M N P ≅ hsRDWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((hsRDAux2 d M N P) ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A)) (whiskerRightIso (syllepsis d.dual A) (𝟙 (d.dual ⊗ A))) ≪≫ (hsRDAux3 d M N P)) _ ≪≫ λ_ _))))))

/-- The right hand program's block(s) D' as engine moves: the composite of the 2 steps. -/
noncomputable def hsRD (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRDWord0 d M N P ≅ hsRDWord2 d M N P :=
  hsRDStep1 d M N P ≪≫
    hsRDStep2 d M N P

end

end TwoDualizableData

end Cattrace
