import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.A.Defs
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.AFrame
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.ABoxes

/-!
# Row s2 of the right block A' (`lem_right_composite_closed_core`, part HandRead.Support.AS2)

The rung `hsR_As2` from the generic `hsRGen_braidNatTensorBoxesSnd` (Support.ABoxes): `hsRADict4` and `hsRADict5` factored through the
prefix conversion `hsRAs2PreIso` (the two sources), the generic dictionaries and the suffix conversion `hsRAs2SufIso` (the sink pieces,
`hsRASufIso2`); `hsRADict5`'s extra zigzag — the unit of `a_{A,A*,X}` inserted before the sink and the counit inside `hsRARebr5` — is a
coherence cell (`hsRAs2Zig_eq`, by `Cell.eval_unique` against the pure regrouping, the `rebr` taken as the formal cell of its definition);
the hand step whiskered into the word is the generic hand cell in the frame (`hsRAs2_hand`), the engine steps are the generic steps
(`hsRAs2_eng`, with `hsRAAux2`, `hsRAAux3` the generic transports by `rfl`); the rung is `hsRGen_rung_of_frame` (two interchanges) around
the generic lemma. G4 worker, gen_s2.py.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section Frame

variable {B : Type u} [Bicategory.{w, v} B]

/-- A rung from its core in a frame with constant prefix and suffix conversions: the hand cell `θ` whiskered into the hand word, the
dictionaries `pre ▷ _ ≫ PE0 ◁ (D ▷ S0) ≫ PE0 ◁ (W ◁ suf)`, the engine cell `σ` whiskered into the engine word; two interchanges. -/
theorem hsRGen_rung_of_frame {I X Y J : B} {P0 PE0 : I ⟶ X} {S0 SE0 : Y ⟶ J} {H0 H1 W0 W2 : X ⟶ Y} (pre : P0 ≅ PE0) (suf : S0 ≅ SE0)
    (θ : H0 ⟶ H1) (D0 : H0 ≅ W0) (D1 : H1 ≅ W2) (σ : W0 ⟶ W2) (G : θ ≫ D1.hom = D0.hom ≫ σ) :
    P0 ◁ (θ ▷ S0) ≫ pre.hom ▷ (H1 ≫ S0) ≫ PE0 ◁ (D1.hom ▷ S0) ≫ PE0 ◁ (W2 ◁ suf.hom) =
      pre.hom ▷ (H0 ≫ S0) ≫ PE0 ◁ (D0.hom ▷ S0) ≫ PE0 ◁ (W0 ◁ suf.hom) ≫ PE0 ◁ (σ ▷ SE0) := by
  rw [← Category.assoc, whisker_exchange, Category.assoc]
  simp only [← whiskerLeft_comp]
  congr 1
  rw [← Category.assoc, ← comp_whiskerRight, G, comp_whiskerRight, Category.assoc, ← whisker_exchange]

end Frame

namespace TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

/-! #### The landed wrappers and transports are the generic ones -/

/-- `(k8°)⁻¹` of the upper datum is the generic `hsRGenK8` at `(A*, A, A* ⊗ A)`. -/
theorem hsRK8_gen (d : TwoDualizableData A) (f : A ⟶ A) : hsRK8 d f = hsRGenK8 d.dual A (d.dual ⊗ A) f := rfl
/-- `(k12°)⁻¹` of the upper datum is the generic `hsRGenK12` at `(A*, A, A*, A)`. -/
theorem hsRK12_gen (d : TwoDualizableData A) (f : A ⟶ A) : hsRK12 d f = hsRGenK12 d.dual A d.dual A f := rfl
/-- The hand step `s2°` in the atoms of `d`: `(braidNat (U ⊗ P) (U ⊗ N))⁻¹` whiskered into the word (the whole row by `rfl`, so that the
whiskers' implicit 1-cells read `d.dual`, not `d.upperShadowDatum.dual`). -/
theorem hsRAHandStep5_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsRAHandStep5 d M N P =
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (d.evDual ⊗ₘ d.evDual)
        ((α_ (braid (d.dual ⊗ A) (d.dual ⊗ A)) ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) _).symm ≪≫
          whiskerRightIso (braidNat (𝟙 d.dual ⊗ₘ P) (𝟙 d.dual ⊗ₘ N)).symm _ ≪≫ α_ _ _ _)) := rfl
/-- Step 4's transport is the generic transport of `N`. -/
theorem hsRAAux2_gen (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRAAux2 d M N P = hsRGenBoxesAux1 d.dual A d.dual A N := rfl
/-- Step 5's transport is the generic transport of `P`. -/
theorem hsRAAux3_gen (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRAAux3 d M N P = hsRGenBoxesAux2 d.dual A d.dual A P := rfl

/-! #### The frame of rows s2: prefix (the two sources), suffix (the cyclic shift and the sink) -/

/-- The hand's prefix before the boxes: `R•_I ⊙ (E* ⊗ E*)`. -/
abbrev hsRAs2P0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ ((d.dual ⊗ A) ⊗ (d.dual ⊗ A)) :=
  (runitInv (unitObj B)) ≫ (d.evDual ⊗ₘ d.evDual)
/-- The engine's prefix before the associator: `Ey ⊙ L• ⊙ (E* ⊗ U)`. -/
abbrev hsRAs2PE0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ ((d.dual ⊗ A) ⊗ (d.dual ⊗ A)) :=
  d.evDual ≫ lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A))
/-- The hand's suffix after the block crossing's associator: the cyclic shift, `a•_{A,A*,X}`, the sink, `M`, `b`, `E6`. -/
abbrev hsRAs2S0 (d : TwoDualizableData A) (M N P : A ⟶ A) : (d.dual ⊗ (A ⊗ (d.dual ⊗ A))) ⟶ unitObj B :=
  (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ hsRASufE1 d M N P
/-- The engine's suffix: the cyclic shift event, then `C2`, `M`, `b`, `E6`. -/
abbrev hsRAs2SE0 (d : TwoDualizableData A) (M N P : A ⟶ A) : (d.dual ⊗ (A ⊗ (d.dual ⊗ A))) ⟶ unitObj B :=
  ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ hsRASufE d M N P

/-- The prefix conversion: `unitBlockMerge⁻¹` on the two sources, `R•_I = L•_I`, the naturality of `L•` at `E*`. -/
def hsRAs2PreIso (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRAs2P0 d M N P ≅ hsRAs2PE0 d M N P :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (unitBlockMerge d.evDual d.evDual).symm ≪⊗≫
    whiskerRightIso (whiskerRightIso Swallowtail.lunitInvIsoRunitInv.symm (𝟙 (unitObj B) ⊗ₘ d.evDual) ≪≫ DualPair.lunitInvNat d.evDual)
      (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≪⊗≫ Iso.refl _
/-- The suffix conversion: the sink pieces (`hsRASufIso2`) after the cyclic shift. -/
def hsRAs2SufIso (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRAs2S0 d M N P ≅ hsRAs2SE0 d M N P :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)) (hsRASufIso2 d M N P) ≪⊗≫ Iso.refl _
/-- The hand word at checkpoint 4 as prefix, generic hand segment, suffix. -/
def hsRAs2GlueH4 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRAHand4 d M N P ≅ hsRAs2P0 d M N P ≫ hsRGenBoxesHand0 d.dual A d.dual A P N ≫ hsRAs2S0 d M N P := Iso.refl _ ≪⊗≫ Iso.refl _
/-- The hand word at checkpoint 5 as prefix, generic hand segment, suffix. -/
def hsRAs2GlueH5 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRAHand5 d M N P ≅ hsRAs2P0 d M N P ≫ hsRGenBoxesHand1 d.dual A d.dual A P N ≫ hsRAs2S0 d M N P := Iso.refl _ ≪⊗≫ Iso.refl _
/-- The engine word at checkpoint 3 as prefix, associator and generic segment, suffix. -/
def hsRAs2GlueE4 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRAs2PE0 d M N P ≫ (assoc d.dual A (d.dual ⊗ A) ≫ hsRGenBoxesWord0 d.dual A d.dual A P N) ≫ hsRAs2SE0 d M N P ≅ hsRAWord3 d M N P := Iso.refl _ ≪⊗≫ Iso.refl _
/-- The engine word at checkpoint 5 as prefix, associator and generic segment, suffix. -/
def hsRAs2GlueE5 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRAs2PE0 d M N P ≫ (assoc d.dual A (d.dual ⊗ A) ≫ hsRGenBoxesWord2 d.dual A d.dual A P N) ≫ hsRAs2SE0 d M N P ≅ hsRAWord5 d M N P := Iso.refl _ ≪⊗≫ Iso.refl _

/-! #### The zigzag of `hsRADict5`: the unit of `a_{A,A*,X}` and the counit inside `hsRARebr5` -/

/-- The zigzag: the unit inserted after the hand's `a•_{A,A*,X}`, the regrouping, `hsRARebr5` (which cancels `a• ⊙ a`); a coherence cell
from the hand's flat braid segment to the engine's bracket followed by `a•_{A,A*,X}`. -/
def hsRAs2Zig (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ ((assoc d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ ((𝟙 A ⊗ₘ (assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual)))))))) ≅ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))) ≫ assocInv A d.dual (A ⊗ d.dual) :=
  (ρ_ _).symm ≪≫ whiskerLeftIso (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ ((assoc d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ ((𝟙 A ⊗ₘ (assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual))))))))) (assocUnit A d.dual (A ⊗ d.dual)) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (((α_ (assocInv d.dual A (d.dual ⊗ A)) ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ ((assoc d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ ((𝟙 A ⊗ₘ (assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual))))))) (assoc A d.dual (A ⊗ d.dual))) ≪≫ (whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) ((α_ (braid (d.dual ⊗ A) (d.dual ⊗ A)) ((assoc d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ ((𝟙 A ⊗ₘ (assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual)))))) (assoc A d.dual (A ⊗ d.dual))) ≪≫ (whiskerLeftIso (braid (d.dual ⊗ A) (d.dual ⊗ A)) ((α_ (assoc d.dual A (d.dual ⊗ A)) ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ ((𝟙 A ⊗ₘ (assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual))))) (assoc A d.dual (A ⊗ d.dual))) ≪≫ (whiskerLeftIso (assoc d.dual A (d.dual ⊗ A)) ((α_ (braid d.dual (A ⊗ (d.dual ⊗ A))) ((assoc A (d.dual ⊗ A) d.dual) ≫ ((𝟙 A ⊗ₘ (assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual)))) (assoc A d.dual (A ⊗ d.dual))) ≪≫ (whiskerLeftIso (braid d.dual (A ⊗ (d.dual ⊗ A))) ((α_ (assoc A (d.dual ⊗ A) d.dual) ((𝟙 A ⊗ₘ (assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual))) (assoc A d.dual (A ⊗ d.dual))) ≪≫ (whiskerLeftIso (assoc A (d.dual ⊗ A) d.dual) ((α_ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)) (assocInv A d.dual (A ⊗ d.dual)) (assoc A d.dual (A ⊗ d.dual))) ≪≫ (whiskerLeftIso (𝟙 A ⊗ₘ (assoc d.dual A d.dual)) (whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (Iso.refl (assoc A d.dual (A ⊗ d.dual)))))))))))))))) ≪≫ hsRARebr5 d M N P) (assocInv A d.dual (A ⊗ d.dual))

/-- The zigzag is the pure regrouping (`Cell.eval_unique`: both are formal cells between the same words). -/
theorem hsRAs2Zig_eq (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRAs2Zig d M N P = (((α_ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) (assocInv A d.dual (A ⊗ d.dual))) ≪≫ ((α_ (assocInv d.dual A (d.dual ⊗ A)) ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A))) (((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual)))) ≪≫ (whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) ((α_ (braid (d.dual ⊗ A) (d.dual ⊗ A)) (assoc d.dual A (d.dual ⊗ A)) (((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual)))) ≪≫ (whiskerLeftIso (braid (d.dual ⊗ A) (d.dual ⊗ A)) (whiskerLeftIso (assoc d.dual A (d.dual ⊗ A)) ((α_ (braid d.dual (A ⊗ (d.dual ⊗ A))) ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))) (assocInv A d.dual (A ⊗ d.dual))) ≪≫ (whiskerLeftIso (braid d.dual (A ⊗ (d.dual ⊗ A))) ((α_ (assoc A (d.dual ⊗ A) d.dual) (𝟙 A ⊗ₘ (assoc d.dual A d.dual)) (assocInv A d.dual (A ⊗ d.dual))) ≪≫ (whiskerLeftIso (assoc A (d.dual ⊗ A) d.dual) (whiskerLeftIso (𝟙 A ⊗ₘ (assoc d.dual A d.dual)) (Iso.refl (assocInv A d.dual (A ⊗ d.dual))))))))))))))).symm := by
  have h := Cell.eval_unique (Cell.trans (Cell.symm (Cell.compId (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))))))) (Cell.trans (Cell.compL (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))))) (Cell.assocUnit (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Cell.trans (Cell.symm (Cell.compAssoc (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Cell.compR (Cell.trans (Cell.trans (Cell.compAssoc (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Cell.compL (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Cell.trans (Cell.compAssoc (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Cell.compL (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Cell.trans (Cell.compAssoc (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Cell.compL (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Cell.trans (Cell.compAssoc (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Cell.compL (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Cell.trans (Cell.compAssoc (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Cell.compL (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Cell.trans (Cell.compAssoc (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Cell.compL (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))) (Cell.compL (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Cell.refl (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))))))))))))) (threeFoldBraid_quasistrictBookkeeping (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))))))) (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)))))) (by rfl)).some) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Cell.symm (Cell.trans (Cell.compAssoc (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Cell.trans (Cell.compAssoc (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Cell.compL (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Cell.trans (Cell.compAssoc (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Cell.compL (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Cell.compL (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Cell.trans (Cell.compAssoc (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Cell.compL (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Cell.trans (Cell.compAssoc (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Cell.compL (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Cell.compL (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))) (Cell.refl (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))))))))))))
  simp only [Cell.eval, Word.eval, Obj.eval] at h
  unfold hsRAs2Zig hsRARebr5 rebr
  exact h

/-! #### The two dictionaries through the frame -/

/-- `hsRADict4` through the frame: the prefix conversion, the generic dictionary before `s2°`, the suffix conversion. -/
theorem hsRAs2Dict4_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsRADict4 d M N P =
      hsRAs2GlueH4 d M N P ≪≫ whiskerRightIso (hsRAs2PreIso d M N P) (hsRGenBoxesHand0 d.dual A d.dual A P N ≫ hsRAs2S0 d M N P) ≪≫
        whiskerLeftIso (hsRAs2PE0 d M N P) (whiskerRightIso (hsRGenBoxesDict0 d.dual A d.dual A P N) (hsRAs2S0 d M N P)) ≪≫
        whiskerLeftIso (hsRAs2PE0 d M N P) (whiskerLeftIso (assoc d.dual A (d.dual ⊗ A) ≫ hsRGenBoxesWord0 d.dual A d.dual A P N) (hsRAs2SufIso d M N P)) ≪≫ hsRAs2GlueE4 d M N P := by
  ext
  simp only [hsRADict4, hsRAs2GlueH4, hsRAs2GlueE4, hsRAs2PreIso, hsRAs2SufIso, hsRGenBoxesDict0, hsRASufIso2, hsRK8_gen, hsRK12_gen, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id]
  bicategory

/-- `hsRADict5` through the frame, with its zigzag: the prefix conversion, the generic dictionary after `s2°`, the zigzag, the sink pieces. -/
theorem hsRAs2Dict5_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsRADict5 d M N P =
      hsRAs2GlueH5 d M N P ≪≫ whiskerRightIso (hsRAs2PreIso d M N P) (hsRGenBoxesHand1 d.dual A d.dual A P N ≫ hsRAs2S0 d M N P) ≪≫
        whiskerLeftIso (hsRAs2PE0 d M N P) (whiskerRightIso (hsRGenBoxesDict1 d.dual A d.dual A P N) (hsRAs2S0 d M N P)) ≪≫ Iso.refl _ ≪⊗≫
        whiskerLeftIso (hsRAs2PE0 d M N P ≫ assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A)))) (whiskerRightIso (hsRAs2Zig d M N P) (hsRAHandSuf d M N P)) ≪⊗≫
        whiskerLeftIso (hsRAs2PE0 d M N P ≫ assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A)))) (whiskerLeftIso ((((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))))) (hsRASufIso2 d M N P)) ≪⊗≫ Iso.refl _ := by
  ext
  simp only [hsRADict5, hsRAs2GlueH5, hsRAs2PreIso, hsRAs2Zig, hsRGenBoxesDict1, hsRASufIso2, hsRK8_gen, hsRK12_gen, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id]
  bicategory

/-- `hsRADict5` through the frame, the zigzag absorbed: the prefix conversion, the generic dictionary after `s2°`, the suffix conversion. -/
theorem hsRAs2Dict5_eq' (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsRADict5 d M N P =
      hsRAs2GlueH5 d M N P ≪≫ whiskerRightIso (hsRAs2PreIso d M N P) (hsRGenBoxesHand1 d.dual A d.dual A P N ≫ hsRAs2S0 d M N P) ≪≫
        whiskerLeftIso (hsRAs2PE0 d M N P) (whiskerRightIso (hsRGenBoxesDict1 d.dual A d.dual A P N) (hsRAs2S0 d M N P)) ≪≫
        whiskerLeftIso (hsRAs2PE0 d M N P) (whiskerLeftIso (assoc d.dual A (d.dual ⊗ A) ≫ hsRGenBoxesWord2 d.dual A d.dual A P N) (hsRAs2SufIso d M N P)) ≪≫ hsRAs2GlueE5 d M N P := by
  rw [hsRAs2Dict5_eq, hsRAs2Zig_eq]
  ext
  simp only [hsRAs2GlueE5, hsRAs2SufIso, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id]
  bicategory

/-! #### The two halves -/

/-- The hand half: the hand step `s2°` whiskered into the word is the generic hand cell in the frame. -/
theorem hsRAs2_hand (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep5 d M N P).hom ≫ (hsRAs2GlueH5 d M N P).hom =
      (hsRAs2GlueH4 d M N P).hom ≫ hsRAs2P0 d M N P ◁ ((hsRGenBoxesHand d.dual A d.dual A P N).hom ▷ hsRAs2S0 d M N P) := by
  simp only [hsRAHandStep5_eq, hsRGenBoxesHand, hsRAs2GlueH4, hsRAs2GlueH5, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id]
  bicategory

/-- The engine half: steps 4, 5 whiskered into the word are the generic steps in the frame. -/
theorem hsRAs2_eng (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAs2GlueE4 d M N P).hom ≫ (hsRAStep4 d M N P ≪≫ hsRAStep5 d M N P).hom =
      hsRAs2PE0 d M N P ◁ ((assoc d.dual A (d.dual ⊗ A) ◁ (hsRGenBoxesStep1 d.dual A d.dual A P N ≪≫ hsRGenBoxesStep2 d.dual A d.dual A P N).hom) ▷ hsRAs2SE0 d M N P) ≫ (hsRAs2GlueE5 d M N P).hom := by
  simp only [hsRAStep4, hsRAStep5, hsRAAux2_gen, hsRAAux3_gen, hsRGenBoxesStep1, hsRGenBoxesStep2, hsRAs2GlueE4, hsRAs2GlueE5, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id]
  bicategory

end

end TwoDualizableData

end Cattrace
