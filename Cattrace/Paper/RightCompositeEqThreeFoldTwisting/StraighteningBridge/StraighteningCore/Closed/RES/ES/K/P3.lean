import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.ES.K.P2

/-!
# rcrRES: the κ-runs of the words of both sides, part 3 (G4 erase+sort emitter, es_fold.py)
Every word's κ once; the squares (Sq, Cs) and the fold import the last part.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcrRES

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-- κ of the left word `d.evDual` (u_2). -/
abbrev kL2Word0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((assocInv (d.dual ⊗ A) d.dual A) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ A)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ lunit (A ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ (d.dual ⊗ A)) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- The word after step 1: `E8, Ey, cross_E8_u11, cross_E8_u12, Eb, Ca, N, Cc, Ed, P, cyc, C2, M, b, E6`. -/
abbrev kL2Word1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((assocInv (d.dual ⊗ A) d.dual A) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ A)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ lunit (A ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ (d.dual ⊗ A)) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 1: `E8` past `Ey`, both inserted at the top of the empty stacking (`srcEmptyPast`). -/
noncomputable def kL2Step1 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL2Word0 d M N P ≅ kL2Word1 d M N P :=
  ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcEmptyPast d.evDual d.evDual) _ ≪≫ α_ _ _ _)

/-- The word after step 2: `E8, Ey, cross_E8_u11, cross_E8_u12, Eb, Ca, N, Cc, Ed, P, cyc, M, C2, b, E6`. -/
abbrev kL2Word2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((assocInv (d.dual ⊗ A) d.dual A) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ A)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ lunit (A ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ (d.dual ⊗ A)) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (braid A d.dual) ≫ d.ev

/-- Step 2: `M` past `C2`. -/
noncomputable def kL2Step2 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL2Word1 d M N P ≅ kL2Word2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange M ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) _ ≪≫ α_ _ _ _))))))))))))

/-- A bookkeeping cell of step 3 (`Word.transport`). -/
noncomputable def kL2Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 d.dual) ⊗ₘ (M ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A)))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))) ≅ (((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (M ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ (𝟙 d.dual))))) :=
  Word.transport M (Word.comp (Word.braid (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))))) (Word.comp (Word.assoc (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))) (Obj.atom (some d.dual))) (Word.whiskerL (Obj.atom (none : Option B)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.atom (some d.dual))))))

/-- The word after step 3: `E8, Ey, cross_E8_u11, cross_E8_u12, Eb, Ca, N, Cc, Ed, P, M, cyc, C2, b, E6`. -/
abbrev kL2Word3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((assocInv (d.dual ⊗ A) d.dual A) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ A)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ lunit (A ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ (d.dual ⊗ A)) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (braid A d.dual) ≫ d.ev

/-- Step 3: `M` across `cyc` (its strand braided). -/
noncomputable def kL2Step3 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL2Word2 d M N P ≅ kL2Word3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerLeftIso ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))) ≪≫ (kL2Aux1 d M N P).symm ≪≫ whiskerRightIso (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, A)).symm)))).symm ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))) _ ≪≫ α_ _ _ _)))))))))))

/-- A bookkeeping cell of step 4 (`rebr`). -/
noncomputable def kL2Aux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≅ ((((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.whiskerR (Word.braid (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.whiskerR (Word.braid (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))

/-- The word after step 4: `E8, Ey, cross_E8_u11, cross_E8_u12, Eb, Ca, N, Cc, Ed, P, M, cyc, b, C2, E6`. -/
abbrev kL2Word4 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((assocInv (d.dual ⊗ A) d.dual A) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ A)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ lunit (A ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ (d.dual ⊗ A)) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.coevDual) ≫ runit A)) ≫ d.ev

/-- Step 4: the top pair `C2` carried after `b` (empty rest). -/
noncomputable def kL2Step4 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL2Word3 d M N P ≅ kL2Word4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (kL2Aux2 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm) _ ≪≫ α_ _ _ _)))))))))))))

/-- The word after step 5: `E8, Ey, cross_E8_u11, cross_E8_u12, Eb, Ca, N, Cc, Ed, P, M, cyc, b, E6, C2`. -/
abbrev kL2Word5 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((assocInv (d.dual ⊗ A) d.dual A) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ A)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ lunit (A ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ (d.dual ⊗ A)) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual

/-- Step 5: `E6` past `C2`. -/
noncomputable def kL2Step5 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL2Word4 d M N P ≅ kL2Word5 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((sinkTopEmptyPast d.ev d.coevDual))))))))))))))

/-- The word after step 6: `E8, Ey, cross_E8_u11, cross_E8_u12, Eb, Ca, Cc, N, Ed, P, M, cyc, b, E6, C2`. -/
abbrev kL2Word6 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((assocInv (d.dual ⊗ A) d.dual A) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ A)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ lunit (A ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ (d.dual ⊗ A)) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual

/-- Step 6: `Cc` past `N`. -/
noncomputable def kL2Step6 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL2Word5 d M N P ≅ kL2Word6 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (srcBottomPast d.coev (N ⊗ₘ 𝟙 (d.dual ⊗ A)))) _ ≪≫ α_ _ _ _)))))))

/-- The word after step 7: `E8, Ey, cross_E8_u11, cross_E8_u12, Eb, Cc, Ca, N, Ed, P, M, cyc, b, E6, C2`. -/
abbrev kL2Word7 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((assocInv (d.dual ⊗ A) d.dual A) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ (d.dual ⊗ A)) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual

/-- Step 7: `Cc` (inserted above the pair of `Ca`) past `Ca`. -/
noncomputable def kL2Step7 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL2Word6 d M N P ≅ kL2Word7 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual ((sinkBottomPast d.coevDual (lunitInv (A ⊗ (d.dual ⊗ A)) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ A)))).symm)) _ ≪≫ α_ _ _ _))))))

/-- The word after step 8: `E8, Ey, cross_E8_u11, cross_E8_u12, Eb, Cc, Ca, N, Ed, M, P, cyc, b, E6, C2`. -/
abbrev kL2Word8 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((assocInv (d.dual ⊗ A) d.dual A) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ (d.dual ⊗ A)) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual

/-- Step 8: `M` past `P`. -/
noncomputable def kL2Step8 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL2Word7 d M N P ≅ kL2Word8 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (blockInterchange M (𝟙 d.dual ⊗ₘ P))) _ ≪≫ α_ _ _ _))))))))))

/-- The word after step 9: `E8, Ey, cross_E8_u11, cross_E8_u12, Eb, Cc, Ca, N, M, Ed, P, cyc, b, E6, C2`. -/
abbrev kL2Word9 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((assocInv (d.dual ⊗ A) d.dual A) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ (d.dual ⊗ A)) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual

/-- Step 9: `M` past `Ed`. -/
noncomputable def kL2Step9 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL2Word8 d M N P ≅ kL2Word9 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (blockInterchange M (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))) _ ≪≫ α_ _ _ _)))))))))

/-- The word after step 10: `E8, Ey, cross_E8_u11, cross_E8_u12, Eb, Cc, Ca, M, N, Ed, P, cyc, b, E6, C2`. -/
abbrev kL2Word10 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((assocInv (d.dual ⊗ A) d.dual A) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ (d.dual ⊗ A)) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual

/-- Step 10: `M` past `N`. -/
noncomputable def kL2Step10 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL2Word9 d M N P ≅ kL2Word10 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (blockInterchange M (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))))) _ ≪≫ α_ _ _ _))))))))

/-- The word after step 11: `E8, Ey, cross_E8_u11, cross_E8_u12, Eb, Cc, M, Ca, N, Ed, P, cyc, b, E6, C2`. -/
abbrev kL2Word11 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((assocInv (d.dual ⊗ A) d.dual A) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ (d.dual ⊗ A)) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual

/-- Step 11: `M` past `Ca`. -/
noncomputable def kL2Step11 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL2Word10 d M N P ≅ kL2Word11 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual ((sinkBottomPast d.coevDual (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))).symm)) _ ≪≫ α_ _ _ _)))))))

/-- The word after step 12: `E8, Ey, cross_E8_u11, cross_E8_u12, Eb, Cc, M, N, Ca, Ed, P, cyc, b, E6, C2`. -/
abbrev kL2Word12 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((assocInv (d.dual ⊗ A) d.dual A) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ (d.dual ⊗ A)) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))))))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual

/-- Step 12: `N` past `Ca`. -/
noncomputable def kL2Step12 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL2Word11 d M N P ≅ kL2Word12 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual ((sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))))).symm)) _ ≪≫ α_ _ _ _))))))))

/-- The word after step 13: `E8, Ey, cross_E8_u11, cross_E8_u12, Eb, Cc, M, N, Ca, P, Ed, cyc, b, E6, C2`. -/
abbrev kL2Word13 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((assocInv (d.dual ⊗ A) d.dual A) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ (d.dual ⊗ A)) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))))))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual

/-- Step 13: `P` past `Ed`. -/
noncomputable def kL2Step13 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL2Word12 d M N P ≅ kL2Word13 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (tlComp₂₂ A ((sinkBottomPast d.ev (𝟙 d.dual ⊗ₘ P)).symm))) _ ≪≫ α_ _ _ _))))))))))

/-- The word after step 14: `E8, Ey, cross_E8_u11, cross_E8_u12, Eb, Cc, M, N, P, Ca, Ed, cyc, b, E6, C2`. -/
abbrev kL2Word14 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((assocInv (d.dual ⊗ A) d.dual A) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ (d.dual ⊗ A)) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))))))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual

/-- Step 14: `P` past `Ca`. -/
noncomputable def kL2Step14 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL2Word13 d M N P ≅ kL2Word14 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual ((sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))))).symm)) _ ≪≫ α_ _ _ _)))))))))

/-- The word after step 15: `E8, Ey, cross_E8_u11, cross_E8_u12, Eb, Cc, M, N, P, Ed, Ca, cyc, b, E6, C2`. -/
abbrev kL2Word15 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((assocInv (d.dual ⊗ A) d.dual A) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ (d.dual ⊗ A)) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ A)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ lunit (A ⊗ (d.dual ⊗ A)))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual

/-- Step 15: `Ed` past `Ca`. -/
noncomputable def kL2Step15 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL2Word14 d M N P ≅ kL2Word15 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual ((sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))).symm)) _ ≪≫ α_ _ _ _))))))))))

/-- κ as one iso. -/
noncomputable def kL2C (d : TwoDualizableData A) (M N P : A ⟶ A) : kL2Word0 d M N P ≅ kL2Word15 d M N P :=
  kL2Step1 d M N P ≪≫
    kL2Step2 d M N P ≪≫
    kL2Step3 d M N P ≪≫
    kL2Step4 d M N P ≪≫
    kL2Step5 d M N P ≪≫
    kL2Step6 d M N P ≪≫
    kL2Step7 d M N P ≪≫
    kL2Step8 d M N P ≪≫
    kL2Step9 d M N P ≪≫
    kL2Step10 d M N P ≪≫
    kL2Step11 d M N P ≪≫
    kL2Step12 d M N P ≪≫
    kL2Step13 d M N P ≪≫
    kL2Step14 d M N P ≪≫
    kL2Step15 d M N P


end

end RcrRES

end TwoDualizableData

end Cattrace
