import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.K.P6

/-!
# rcL_sideA_leaf: the κ-runs of the words of both sides, part 7 (G4 erase+sort emitter, es_fold.py)
Every word's κ once; the squares (Sq, Cs) and the fold import the last part.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcLSideALeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-- κ of the left word `d.coev` (u_6). -/
abbrev kL6Word0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (braid A d.dual) ≫ d.ev ≫ d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual

/-- The word after step 1: `C1, C5, Eb, M, N, Cc, E6, Ca, Ed, b, Ex, E8, bp, P, C2`. -/
abbrev kL6Word1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (braid A d.dual) ≫ d.ev ≫ d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual

/-- Step 1: `Cc` past `E6`. -/
noncomputable def kL6Step1 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL6Word0 d M N P ≅ kL6Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast d.coev (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))))) _ ≪≫ α_ _ _ _))))))

/-- The word after step 2: `C1, C5, Eb, M, Cc, N, E6, Ca, Ed, b, Ex, E8, bp, P, C2`. -/
abbrev kL6Word2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (braid A d.dual) ≫ d.ev ≫ d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual

/-- Step 2: `Cc` past `N`. -/
noncomputable def kL6Step2 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL6Word1 d M N P ≅ kL6Word2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast d.coev (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual)))))) _ ≪≫ α_ _ _ _)))))

/-- The word after step 3: `C1, C5, Eb, Cc, M, N, E6, Ca, Ed, b, Ex, E8, bp, P, C2`. -/
abbrev kL6Word3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (braid A d.dual) ≫ d.ev ≫ d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual

/-- Step 3: `Cc` past `M`. -/
noncomputable def kL6Step3 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL6Word2 d M N P ≅ kL6Word3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast d.coev (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))))) _ ≪≫ α_ _ _ _))))

/-- The word after step 4: `C1, C5, Cc, Eb, M, N, E6, Ca, Ed, b, Ex, E8, bp, P, C2`. -/
abbrev kL6Word4 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (braid A d.dual) ≫ d.ev ≫ d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual

/-- Step 4: `Cc` past `Eb`. -/
noncomputable def kL6Step4 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL6Word3 d M N P ≅ kL6Word4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast d.coev (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual))))) _ ≪≫ α_ _ _ _)))

/-- The word after step 5: `C1, Cc, C5, Eb, M, N, E6, Ca, Ed, b, Ex, E8, bp, P, C2`. -/
abbrev kL6Word5 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (braid A d.dual) ≫ d.ev ≫ d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual

/-- Step 5: `Cc` past `C5`. -/
noncomputable def kL6Step5 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL6Word4 d M N P ≅ kL6Word5 d M N P :=
  whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast d.coev (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) _ ≪≫ α_ _ _ _))

/-- The word after step 6: `Cc, C1, C5, Eb, M, N, E6, Ca, Ed, b, Ex, E8, bp, P, C2`. -/
abbrev kL6Word6 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (braid A d.dual) ≫ d.ev ≫ d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual

/-- Step 6: `Cc` past `C1`, both inserted at the top of the empty stacking (`srcEmptyPast`). -/
noncomputable def kL6Step6 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL6Word5 d M N P ≅ kL6Word6 d M N P :=
  ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcEmptyPast d.coev d.coev) _ ≪≫ α_ _ _ _)

/-- The word after step 7: `Cc, C1, C5, Eb, M, N, E6, Ca, Ed, b, E8, Ex, bp, P, C2`. -/
abbrev kL6Word7 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (braid A d.dual) ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual

/-- Step 7: `E8` past `Ex`. -/
noncomputable def kL6Step7 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL6Word6 d M N P ≅ kL6Word7 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkSrcSwapAbove d.ev d.evDual) _ ≪≫ α_ _ _ _)))))))))))

/-- The word after step 8: `Cc, C1, C5, Eb, M, N, E6, Ca, Ed, E8, b, Ex, bp, P, C2`. -/
abbrev kL6Word8 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.evDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc d.dual A (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual

/-- Step 8: `E8` past `b`. -/
noncomputable def kL6Step8 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL6Word7 d M N P ≅ kL6Word8 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast d.evDual (braid A d.dual)) _ ≪≫ α_ _ _ _))))))))))

/-- The word after step 9: `Cc, C1, C5, Eb, M, N, E6, Ca, E8, Ed, b, Ex, bp, P, C2`. -/
abbrev kL6Word9 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.evDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual

/-- Step 9: `E8` past `Ed`. -/
noncomputable def kL6Step9 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL6Word8 d M N P ≅ kL6Word9 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast d.evDual (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) _ ≪≫ α_ _ _ _)))))))))

/-- The word after step 10: `Cc, C1, C5, Eb, M, N, E6, E8, Ca, Ed, b, Ex, bp, P, C2`. -/
abbrev kL6Word10 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (d.evDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual

/-- Step 10: `E8` past `Ca`. -/
noncomputable def kL6Step10 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL6Word9 d M N P ≅ kL6Word10 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast d.evDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))))) _ ≪≫ α_ _ _ _))))))))

/-- The word after step 11: `Cc, C1, C5, Eb, M, N, E8, E6, Ca, Ed, b, Ex, bp, P, C2`. -/
abbrev kL6Word11 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (d.evDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual

/-- Step 11: `E8` past `E6`. -/
noncomputable def kL6Step11 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL6Word10 d M N P ≅ kL6Word11 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast d.evDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))))))) _ ≪≫ α_ _ _ _)))))))

/-- The word after step 12: `Cc, C1, C5, Eb, M, E8, N, E6, Ca, Ed, b, Ex, bp, P, C2`. -/
abbrev kL6Word12 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (d.evDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual

/-- Step 12: `E8` past `N`. -/
noncomputable def kL6Step12 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL6Word11 d M N P ≅ kL6Word12 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast d.evDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual)))))))) _ ≪≫ α_ _ _ _))))))

/-- The word after step 13: `Cc, C1, C5, Eb, E8, M, N, E6, Ca, Ed, b, Ex, bp, P, C2`. -/
abbrev kL6Word13 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (d.evDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual

/-- Step 13: `E8` past `M`. -/
noncomputable def kL6Step13 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL6Word12 d M N P ≅ kL6Word13 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast d.evDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))))))) _ ≪≫ α_ _ _ _)))))

/-- The word after step 14: `Cc, C1, C5, E8, Eb, M, N, E6, Ca, Ed, b, Ex, bp, P, C2`. -/
abbrev kL6Word14 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (d.evDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual

/-- Step 14: `E8` past `Eb`. -/
noncomputable def kL6Step14 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL6Word13 d M N P ≅ kL6Word14 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast d.evDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual))))))) _ ≪≫ α_ _ _ _))))

/-- The word after step 15: `Cc, C1, E8, C5, Eb, M, N, E6, Ca, Ed, b, Ex, bp, P, C2`. -/
abbrev kL6Word15 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.evDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual

/-- Step 15: `E8` past `C5`. -/
noncomputable def kL6Step15 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL6Word14 d M N P ≅ kL6Word15 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast d.evDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))))) _ ≪≫ α_ _ _ _)))

/-- A bookkeeping cell of step 16 (`Word.transport`). -/
noncomputable def kL6Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 d.dual) ⊗ₘ P) ≫ (braid d.dual A)) ≅ ((braid d.dual A) ≫ (P ⊗ₘ (𝟙 d.dual))) :=
  Word.transport P (Word.braid (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))

/-- The word after step 16: `Cc, C1, E8, C5, Eb, M, N, E6, Ca, Ed, b, Ex, P, bp, C2`. -/
abbrev kL6Word16 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.evDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ (𝟙 d.dual ⊗ₘ P) ≫ (braid d.dual A) ≫ d.coevDual

/-- Step 16: `P` across `bp` (its strand braided). -/
noncomputable def kL6Step16 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL6Word15 d M N P ≅ kL6Word16 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((kL6Aux1 d M N P).symm) _ ≪≫ α_ _ _ _)))))))))))))

/-- The word after step 17: `Cc, C1, E8, C5, Eb, M, N, E6, Ca, Ed, b, P, Ex, bp, C2`. -/
abbrev kL6Word17 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.evDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ (braid d.dual A) ≫ d.coevDual

/-- Step 17: the top box `P` past the top pair `Ex` above its strand (`runitNat`, `blockInterchange`). -/
noncomputable def kL6Step17 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL6Word16 d M N P ≅ kL6Word17 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 A ⊗ₘ d.ev) (runitNat P).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange P d.ev) (runit A) ≪≫ α_ _ _ _)) _ ≪≫ α_ _ _ _))))))))))))

/-- The word after step 18: `Cc, C1, E8, C5, Eb, M, N, E6, Ca, Ed, P, b, Ex, bp, C2`. -/
abbrev kL6Word18 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.evDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ (braid d.dual A) ≫ d.coevDual

/-- Step 18: `P` past `b`. -/
noncomputable def kL6Step18 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL6Word17 d M N P ≅ kL6Word18 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (blockInterchange P (braid A d.dual))) _ ≪≫ α_ _ _ _)))))))))))

/-- The word after step 19: `Cc, C1, E8, C5, Eb, M, N, E6, Ca, P, Ed, b, Ex, bp, C2`. -/
abbrev kL6Word19 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.evDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ (braid d.dual A) ≫ d.coevDual

/-- Step 19: `P` past `Ed`. -/
noncomputable def kL6Step19 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL6Word18 d M N P ≅ kL6Word19 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (blockInterchange P (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) _ ≪≫ α_ _ _ _))))))))))

/-- The word after step 20: `Cc, C1, E8, C5, Eb, M, N, E6, P, Ca, Ed, b, Ex, bp, C2`. -/
abbrev kL6Word20 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.evDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ (braid d.dual A) ≫ d.coevDual

/-- Step 20: `P` past `Ca`. -/
noncomputable def kL6Step20 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL6Word19 d M N P ≅ kL6Word20 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (blockInterchange P (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) _ ≪≫ α_ _ _ _)))))))))

/-- The word after step 21: `Cc, C1, E8, C5, Eb, M, N, P, E6, Ca, Ed, b, Ex, bp, C2`. -/
abbrev kL6Word21 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.evDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ (braid d.dual A) ≫ d.coevDual

/-- Step 21: `P` past `E6`. -/
noncomputable def kL6Step21 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL6Word20 d M N P ≅ kL6Word21 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (blockInterchange P (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) _ ≪≫ α_ _ _ _))))))))

/-- A bookkeeping cell of step 22 (`rebr`). -/
noncomputable def kL6Aux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≅ ((((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) ≫ (assocInv A d.dual (d.dual ⊗ A))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))

/-- The word after step 22: `Cc, C1, E8, C5, Eb, M, N, P, E6, Ca, Ed, b, bp, Ex, C2`. -/
abbrev kL6Word22 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.evDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) ≫ d.coevDual

/-- Step 22: the top pair `Ex` carried after `bp` (empty rest). -/
noncomputable def kL6Step22 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL6Word21 d M N P ≅ kL6Word22 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerRightIso (topPairUnnest d.dual A d.ev) (braid d.dual A) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (runitNat (braid d.dual A)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.ev) (runit (A ⊗ d.dual)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (kL6Aux2 d M N P) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ runit (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) (topPairUnnest A d.dual d.ev).symm) _ ≪≫ α_ _ _ _)))))))))))))

/-- κ as one iso. -/
noncomputable def kL6C (d : TwoDualizableData A) (M N P : A ⟶ A) : kL6Word0 d M N P ≅ kL6Word22 d M N P :=
  kL6Step1 d M N P ≪≫
    kL6Step2 d M N P ≪≫
    kL6Step3 d M N P ≪≫
    kL6Step4 d M N P ≪≫
    kL6Step5 d M N P ≪≫
    kL6Step6 d M N P ≪≫
    kL6Step7 d M N P ≪≫
    kL6Step8 d M N P ≪≫
    kL6Step9 d M N P ≪≫
    kL6Step10 d M N P ≪≫
    kL6Step11 d M N P ≪≫
    kL6Step12 d M N P ≪≫
    kL6Step13 d M N P ≪≫
    kL6Step14 d M N P ≪≫
    kL6Step15 d M N P ≪≫
    kL6Step16 d M N P ≪≫
    kL6Step17 d M N P ≪≫
    kL6Step18 d M N P ≪≫
    kL6Step19 d M N P ≪≫
    kL6Step20 d M N P ≪≫
    kL6Step21 d M N P ≪≫
    kL6Step22 d M N P


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
