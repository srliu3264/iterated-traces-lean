import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningCells
import Cattrace.Bicategory.Monoidal.NecklaceSlotMoves
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Inserts
import Cattrace.Bicategory.Monoidal.SlotUnitForms.HandStage
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkWalk
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit
import Cattrace.Bicategory.Monoidal.SlotUnitForms.FuseLift
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkCrossNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Jump
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitMates
import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeft
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpNaturality
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkSlideCore
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkAcrossCore
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiYangBaxter
import Cattrace.Bicategory.Monoidal.BraidingNatRunit
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkSlideHelpers
import Cattrace.Bicategory.Monoidal.SlotUnitForms.ZsOpen

/-!
# Part H: the generic lemmas of the hand-stage rungs — the definitions

The words `hsGen*Word_k`, steps `hsGen*Step_k`, hoisted cells `hsGen*Aux_k`, hand cells and dictionaries of the seven cube lemmas
(the texts of `GENERIC_LEMMAS.lean`, frozen), with the single file's full import list, so that the import closure of `GenericLemmas` is
unchanged. The theorems are in the modules `GenericLemmas.<Name>`; `GenericLemmas` imports them all.
-/

universe u v w

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option linter.unusedVariables false

noncomputable section

/-- The engine's word: the sink `E` on `(Y₁, Y₂)` above the strand `X`, then the box `f` on `X`. -/
abbrev hsGenSwapWord0 (X Y₁ Y₂ T : B) (f : X ⟶ X) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) : (X ⊗ (Y₁ ⊗ (Y₂ ⊗ T))) ⟶ (X ⊗ T) :=
  (𝟙 X ⊗ₘ (assocInv Y₁ Y₂ T ≫ (E ⊗ₘ 𝟙 T) ≫ lunit T)) ≫ (f ⊗ₘ 𝟙 T)

/-- The word after step 1: `f, E`. -/
abbrev hsGenSwapWord1 (X Y₁ Y₂ T : B) (f : X ⟶ X) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) : (X ⊗ (Y₁ ⊗ (Y₂ ⊗ T))) ⟶ (X ⊗ T) :=
  (f ⊗ₘ 𝟙 (Y₁ ⊗ (Y₂ ⊗ T))) ≫ (𝟙 X ⊗ₘ (assocInv Y₁ Y₂ T ≫ (E ⊗ₘ 𝟙 T) ≫ lunit T))

/-- Step 1: `f` past `E`. -/
noncomputable def hsGenSwapStep1 (X Y₁ Y₂ T : B) (f : X ⟶ X) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) : hsGenSwapWord0 X Y₁ Y₂ T f E ≅ hsGenSwapWord1 X Y₁ Y₂ T f E :=
  (blockInterchange f (assocInv Y₁ Y₂ T ≫ (E ⊗ₘ 𝟙 T) ≫ lunit T))

/-- The hand's `− ⊗ U`-frame form of a sink `E` on the pair `(Y₁, Y₂)` above the strand `X`, with the rest `T` and its associator. -/
abbrev hsGenSwapHandSink (X Y₁ Y₂ T : B) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) : X ⊗ (Y₁ ⊗ (Y₂ ⊗ T)) ⟶ X ⊗ T :=
  (𝟙 X ⊗ₘ assocInv Y₁ Y₂ T) ≫ assocInv X (Y₁ ⊗ Y₂) T ≫ ((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 T) ≫ (runit X ⊗ₘ 𝟙 T)

/-- The dictionary from the hand's sink form to the engine's sink event (the pieces c4, c5 and the merge of `connHead`). -/
noncomputable def hsGenSwapSinkDict (X Y₁ Y₂ T : B) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) :
    hsGenSwapHandSink X Y₁ Y₂ T E ≅ 𝟙 X ⊗ₘ (assocInv Y₁ Y₂ T ≫ (E ⊗ₘ 𝟙 T) ≫ lunit T) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (𝟙 X ⊗ₘ assocInv Y₁ Y₂ T) (whiskerRightIso (assocInvNat (𝟙 X) E (𝟙 T)).symm (runit X ⊗ₘ 𝟙 T)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assocInv Y₁ Y₂ T) ≫ (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 T))) (whiskerLeftIso (assocInv X (unitObj B) T) (middleTwoUnitor X T) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (assocCounit X (unitObj B) T) (𝟙 X ⊗ₘ lunit T) ≪≫ λ_ _) ≪⊗≫
    tensorLeftComp₃ X (assocInv Y₁ Y₂ T) (E ⊗ₘ 𝟙 T) (lunit T) ≪⊗≫ Iso.refl _

/-- The hand's moves of the box `f` leftwards through its sink form: `k9` (`runitNat f` under `− ⊗ U`), `k10` (`blockInterchange f E`
under `− ⊗ U`), the associator move (`k12`-type: `assocInvNat f`, `tensorIdRight`) and the interchange with the inner associator. -/
noncomputable def hsGenSwapHand (X Y₁ Y₂ T : B) (f : X ⟶ X) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) :
    hsGenSwapHandSink X Y₁ Y₂ T E ≫ (f ⊗ₘ 𝟙 T) ≅ (f ⊗ₘ 𝟙 (Y₁ ⊗ (Y₂ ⊗ T))) ≫ hsGenSwapHandSink X Y₁ Y₂ T E :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assocInv Y₁ Y₂ T) ≫ assocInv X (Y₁ ⊗ Y₂) T ≫ ((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 T))
      (tensorRightComp (runit X) f T ≪≫ (tensorFun B).map₂Iso (Iso.prod (runitNat f).symm (Iso.refl (𝟙 T))) ≪≫ (tensorRightComp (f ⊗ₘ 𝟙 (unitObj B)) (runit X) T).symm) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assocInv Y₁ Y₂ T) ≫ assocInv X (Y₁ ⊗ Y₂) T)
      (whiskerRightIso (tensorRightComp (𝟙 X ⊗ₘ E) (f ⊗ₘ 𝟙 (unitObj B)) T ≪≫ (tensorFun B).map₂Iso (Iso.prod (blockInterchange f E) (Iso.refl (𝟙 T))) ≪≫
        (tensorRightComp (f ⊗ₘ 𝟙 (Y₁ ⊗ Y₂)) (𝟙 X ⊗ₘ E) T).symm) (runit X ⊗ₘ 𝟙 T)) ≪⊗≫
    whiskerLeftIso (𝟙 X ⊗ₘ assocInv Y₁ Y₂ T) (whiskerRightIso ((assocInvNat f (𝟙 (Y₁ ⊗ Y₂)) (𝟙 T)).symm ≪≫ whiskerRightIso (tensorIdRight f (Y₁ ⊗ Y₂) T) _)
      (((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 T) ≫ (runit X ⊗ₘ 𝟙 T))) ≪⊗≫
    whiskerRightIso (blockInterchange f (assocInv Y₁ Y₂ T)) (assocInv X (Y₁ ⊗ Y₂) T ≫ ((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 T) ≫ (runit X ⊗ₘ 𝟙 T)) ≪⊗≫ Iso.refl _

/-- A bookkeeping cell of the engine side (`rebr`). -/
noncomputable def hsGenAcrossAux1 (X Y₁ Y₂ Z : B) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) : ((assocInv X Z (Y₁ ⊗ Y₂)) ≫ ((braid X Z) ⊗ₘ 𝟙 (Y₁ ⊗ Y₂))) ≅ ((((assocInv X Z (Y₁ ⊗ Y₂)) ≫ ((braid X Z) ⊗ₘ 𝟙 (Y₁ ⊗ Y₂))) ≫ (assoc Z X (Y₁ ⊗ Y₂))) ≫ (assocInv Z X (Y₁ ⊗ Y₂))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom X) (Obj.atom Z) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂))) (Word.whiskerR (Word.braid (Obj.atom X) (Obj.atom Z)) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)))) (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom X) (Obj.atom Z) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂))) (Word.whiskerR (Word.braid (Obj.atom X) (Obj.atom Z)) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)))) (Word.assoc (Obj.atom Z) (Obj.atom X) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)))) (Word.assocInv (Obj.atom Z) (Obj.atom X) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂))))

/-- A bookkeeping cell of the engine side (`rebr`). -/
noncomputable def hsGenAcrossAux2 (X Y₁ Y₂ Z : B) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) : ((𝟙 X ⊗ₘ ((assocInv Y₁ Y₂ Z) ≫ (braid (Y₁ ⊗ Y₂) Z))) ≫ (((assocInv X Z (Y₁ ⊗ Y₂)) ≫ ((braid X Z) ⊗ₘ 𝟙 (Y₁ ⊗ Y₂))) ≫ (assoc Z X (Y₁ ⊗ Y₂)))) ≅ (((𝟙 X ⊗ₘ (assocInv Y₁ Y₂ Z)) ≫ (assocInv X (Y₁ ⊗ Y₂) Z)) ≫ (((assoc X (Y₁ ⊗ Y₂) Z) ≫ ((𝟙 X ⊗ₘ (braid (Y₁ ⊗ Y₂) Z)) ≫ ((assocInv X Z (Y₁ ⊗ Y₂)) ≫ (((braid X Z) ⊗ₘ 𝟙 (Y₁ ⊗ Y₂)) ≫ (assoc Z X (Y₁ ⊗ Y₂)))))) ≫ (𝟙 (Z ⊗ (X ⊗ (Y₁ ⊗ Y₂)))))) :=
  rebr (Word.comp (Word.whiskerL (Obj.atom X) (Word.comp (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom Z)) (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom Z)))) (Word.comp (Word.comp (Word.assocInv (Obj.atom X) (Obj.atom Z) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂))) (Word.whiskerR (Word.braid (Obj.atom X) (Obj.atom Z)) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)))) (Word.assoc (Obj.atom Z) (Obj.atom X) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂))))) (Word.comp (Word.comp (Word.whiskerL (Obj.atom X) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom Z))) (Word.assocInv (Obj.atom X) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom Z))) (Word.comp (Word.comp (Word.assoc (Obj.atom X) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom Z)) (Word.comp (Word.whiskerL (Obj.atom X) (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom Z))) (Word.comp (Word.assocInv (Obj.atom X) (Obj.atom Z) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂))) (Word.comp (Word.whiskerR (Word.braid (Obj.atom X) (Obj.atom Z)) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂))) (Word.assoc (Obj.atom Z) (Obj.atom X) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂))))))) (Word.id (Obj.tensor (Obj.atom Z) (Obj.tensor (Obj.atom X) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)))))))

/-- The engine's word: the sink `E` on the top pair `(Y₁, Y₂)` above the strand `X`, then the crossing `⟦X ▷ Z⟧`. -/
abbrev hsGenAcrossWord0 (X Y₁ Y₂ Z : B) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) : (X ⊗ (Y₁ ⊗ (Y₂ ⊗ Z))) ⟶ (Z ⊗ X) :=
  (𝟙 X ⊗ₘ (assocInv Y₁ Y₂ Z ≫ (E ⊗ₘ 𝟙 Z) ≫ lunit Z)) ≫ (braid X Z)

/-- The word after step 1: `c, E, b`. -/
abbrev hsGenAcrossWord1 (X Y₁ Y₂ Z : B) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) : (X ⊗ (Y₁ ⊗ (Y₂ ⊗ Z))) ⟶ (Z ⊗ X) :=
  (𝟙 X ⊗ₘ ((assocInv Y₁ Y₂ Z) ≫ (braid (Y₁ ⊗ Y₂) Z))) ≫ (𝟙 X ⊗ₘ ((𝟙 Z ⊗ₘ E) ≫ runit Z)) ≫ (braid X Z)

/-- Step 1: (B5) the sink `E` slides over the top strand `Z`. -/
noncomputable def hsGenAcrossStep1 (X Y₁ Y₂ Z : B) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) : hsGenAcrossWord0 X Y₁ Y₂ Z E ≅ hsGenAcrossWord1 X Y₁ Y₂ Z E :=
  (whiskerRightIso (tlComp₁₂ X (slideOverTop E Z)) _ ≪≫ α_ _ _ _)

/-- The word after step 2: `c, b, E`. -/
abbrev hsGenAcrossWord2 (X Y₁ Y₂ Z : B) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) : (X ⊗ (Y₁ ⊗ (Y₂ ⊗ Z))) ⟶ (Z ⊗ X) :=
  (𝟙 X ⊗ₘ ((assocInv Y₁ Y₂ Z) ≫ (braid (Y₁ ⊗ Y₂) Z))) ≫ (((assocInv X Z (Y₁ ⊗ Y₂)) ≫ ((braid X Z) ⊗ₘ 𝟙 (Y₁ ⊗ Y₂))) ≫ (assoc Z X (Y₁ ⊗ Y₂))) ≫ (𝟙 Z ⊗ₘ ((𝟙 X ⊗ₘ E) ≫ runit X))

/-- Step 2: the top pair `E` carried after `b` (empty rest). -/
noncomputable def hsGenAcrossStep2 (X Y₁ Y₂ Z : B) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) : hsGenAcrossWord1 X Y₁ Y₂ Z E ≅ hsGenAcrossWord2 X Y₁ Y₂ Z E :=
  whiskerLeftIso _ ((whiskerRightIso (topPairUnnest X Z E) (braid X Z) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv X Z (Y₁ ⊗ Y₂)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (X ⊗ Z) ⊗ₘ E) (runitNat (braid X Z)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid X Z) E) (runit (Z ⊗ X)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (hsGenAcrossAux1 X Y₁ Y₂ Z E) ((𝟙 (Z ⊗ X) ⊗ₘ E) ≫ runit (Z ⊗ X)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv X Z (Y₁ ⊗ Y₂)) ≫ ((braid X Z) ⊗ₘ 𝟙 (Y₁ ⊗ Y₂))) ≫ (assoc Z X (Y₁ ⊗ Y₂))) (topPairUnnest Z X E).symm))

/-- The word after step 3: `c+b, E`. -/
abbrev hsGenAcrossWord3 (X Y₁ Y₂ Z : B) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) : (X ⊗ (Y₁ ⊗ (Y₂ ⊗ Z))) ⟶ (Z ⊗ X) :=
  (((𝟙 X ⊗ₘ (assocInv Y₁ Y₂ Z)) ≫ (assocInv X (Y₁ ⊗ Y₂) Z)) ≫ ((braid (X ⊗ (Y₁ ⊗ Y₂)) Z) ≫ (𝟙 (Z ⊗ (X ⊗ (Y₁ ⊗ Y₂)))))) ≫ (𝟙 Z ⊗ₘ ((𝟙 X ⊗ₘ E) ≫ runit X))

/-- Step 3: hexagon merge of `c`, `b`. -/
noncomputable def hsGenAcrossStep3 (X Y₁ Y₂ Z : B) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) : hsGenAcrossWord2 X Y₁ Y₂ Z E ≅ hsGenAcrossWord3 X Y₁ Y₂ Z E :=
  ((α_ _ _ _).symm ≪≫ whiskerRightIso ((hsGenAcrossAux2 X Y₁ Y₂ Z E) ≪≫ whiskerLeftIso ((𝟙 X ⊗ₘ (assocInv Y₁ Y₂ Z)) ≫ (assocInv X (Y₁ ⊗ Y₂) Z)) (whiskerRightIso ((hexSVar₁ X (Y₁ ⊗ Y₂) Z).symm) (𝟙 (Z ⊗ (X ⊗ (Y₁ ⊗ Y₂)))))) _)

/-- The hand's word before `k14`: the pair-of-pairs stacking `((X ⊗ Y₁) ⊗ Y₂) ⊗ Z` reached from the engine's by two associators, the sink `E`
in the `− ⊗ U` frame, then the crossing `⟦X ▷ Z⟧`. -/
abbrev hsGenAcrossHand0 (X Y₁ Y₂ Z : B) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) : X ⊗ (Y₁ ⊗ (Y₂ ⊗ Z)) ⟶ Z ⊗ X :=
  assocInv X Y₁ (Y₂ ⊗ Z) ≫ assocInv (X ⊗ Y₁) Y₂ Z ≫ (assoc X Y₁ Y₂ ⊗ₘ 𝟙 Z) ≫ ((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 Z) ≫ (runit X ⊗ₘ 𝟙 Z) ≫ braid X Z

/-- The hand's word after `k14`: the crossing `⟦(X Y₁ Y₂) ▷ Z⟧` in the pair-of-pairs bracketing, then the sink under `𝟙 Z ⊗ −`. -/
abbrev hsGenAcrossHand1 (X Y₁ Y₂ Z : B) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) : X ⊗ (Y₁ ⊗ (Y₂ ⊗ Z)) ⟶ Z ⊗ X :=
  assocInv X Y₁ (Y₂ ⊗ Z) ≫ assocInv (X ⊗ Y₁) Y₂ Z ≫ braid ((X ⊗ Y₁) ⊗ Y₂) Z ≫ (𝟙 Z ⊗ₘ assoc X Y₁ Y₂) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ E)) ≫ (𝟙 Z ⊗ₘ runit X)

/-- The hand cell `k14`: `braidNat (a ≫ (U_X ⊗ E) ≫ R_X) (𝟙 Z)` with the tensorators `tensorRightComp₃`, `tensorLeftComp₃`. -/
noncomputable def hsGenAcrossHand (X Y₁ Y₂ Z : B) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) : hsGenAcrossHand0 X Y₁ Y₂ Z E ≅ hsGenAcrossHand1 X Y₁ Y₂ Z E :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv X Y₁ (Y₂ ⊗ Z) ≫ assocInv (X ⊗ Y₁) Y₂ Z)
    (whiskerRightIso (tensorRightComp₃ (assoc X Y₁ Y₂) (𝟙 X ⊗ₘ E) (runit X) Z) (braid X Z) ≪⊗≫
      braidNat (assoc X Y₁ Y₂ ≫ (𝟙 X ⊗ₘ E) ≫ runit X) (𝟙 Z) ≪⊗≫
      whiskerLeftIso (braid ((X ⊗ Y₁) ⊗ Y₂) Z) (tensorLeftComp₃ Z (assoc X Y₁ Y₂) (𝟙 X ⊗ₘ E) (runit X)).symm) ≪⊗≫ Iso.refl _

/-- The pentagon bookkeeping between the hand's associators and the engine's (`connPent`), as `rebr`. -/
noncomputable def hsGenAcrossPent (X Y₁ Y₂ Z : B) :
    (assocInv X Y₁ (Y₂ ⊗ Z) ≫ assocInv (X ⊗ Y₁) Y₂ Z ≫ (assoc X Y₁ Y₂ ⊗ₘ 𝟙 Z)) ≅ ((𝟙 X ⊗ₘ assocInv Y₁ Y₂ Z) ≫ assocInv X (Y₁ ⊗ Y₂) Z) :=
  rebr (Word.comp (Word.assocInv (Obj.atom X) (Obj.atom Y₁) (Obj.tensor (Obj.atom Y₂) (Obj.atom Z))) (Word.comp (Word.assocInv (Obj.tensor (Obj.atom X) (Obj.atom Y₁)) (Obj.atom Y₂) (Obj.atom Z)) (Word.whiskerR (Word.assoc (Obj.atom X) (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom Z)))) (Word.comp (Word.whiskerL (Obj.atom X) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom Z))) (Word.assocInv (Obj.atom X) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom Z)))

/-- The dictionary before: the hand's word `hsGenAcrossHand0` to the engine's `hsGenAcrossWord0` (the pentagon, then the sink dictionary
`hsGenSwapSinkDict` whose rest is `Z`). -/
noncomputable def hsGenAcrossDict0 (X Y₁ Y₂ Z : B) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) : hsGenAcrossHand0 X Y₁ Y₂ Z E ≅ hsGenAcrossWord0 X Y₁ Y₂ Z E :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (hsGenAcrossPent X Y₁ Y₂ Z) (((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 Z) ≫ (runit X ⊗ₘ 𝟙 Z) ≫ braid X Z) ≪⊗≫
    whiskerRightIso (hsGenSwapSinkDict X Y₁ Y₂ Z E) (braid X Z) ≪⊗≫ Iso.refl _

/-- The braid bookkeeping after: the hand's `a• ⊙ a• ⊙ ⟦((X Y₁) Y₂) ▷ Z⟧ ⊙ (Z ⊗ a)` and the engine's crossing word `⟦(X Y₁ Y₂) ▷ Z⟧`, as `rebr`. -/
noncomputable def hsGenAcrossRebr (X Y₁ Y₂ Z : B) :
    (assocInv X Y₁ (Y₂ ⊗ Z) ≫ assocInv (X ⊗ Y₁) Y₂ Z ≫ braid ((X ⊗ Y₁) ⊗ Y₂) Z ≫ (𝟙 Z ⊗ₘ assoc X Y₁ Y₂)) ≅ (((𝟙 X ⊗ₘ (assocInv Y₁ Y₂ Z)) ≫ (assocInv X (Y₁ ⊗ Y₂) Z)) ≫ ((braid (X ⊗ (Y₁ ⊗ Y₂)) Z) ≫ (𝟙 (Z ⊗ (X ⊗ (Y₁ ⊗ Y₂)))))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom X) (Obj.atom Y₁) (Obj.tensor (Obj.atom Y₂) (Obj.atom Z))) (Word.comp (Word.assocInv (Obj.tensor (Obj.atom X) (Obj.atom Y₁)) (Obj.atom Y₂) (Obj.atom Z)) (Word.comp (Word.braid (Obj.tensor (Obj.tensor (Obj.atom X) (Obj.atom Y₁)) (Obj.atom Y₂)) (Obj.atom Z)) (Word.whiskerL (Obj.atom Z) (Word.assoc (Obj.atom X) (Obj.atom Y₁) (Obj.atom Y₂)))))) (Word.comp (Word.comp (Word.whiskerL (Obj.atom X) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom Z))) (Word.assocInv (Obj.atom X) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom Z))) (Word.comp (Word.braid (Obj.tensor (Obj.atom X) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂))) (Obj.atom Z)) (Word.id (Obj.tensor (Obj.atom Z) (Obj.tensor (Obj.atom X) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)))))))

/-- The dictionary after: `hsGenAcrossHand1` to the engine's `hsGenAcrossWord3`. -/
noncomputable def hsGenAcrossDict1 (X Y₁ Y₂ Z : B) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) : hsGenAcrossHand1 X Y₁ Y₂ Z E ≅ hsGenAcrossWord3 X Y₁ Y₂ Z E :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (hsGenAcrossRebr X Y₁ Y₂ Z) ((𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ E)) ≫ (𝟙 Z ⊗ₘ runit X)) ≪⊗≫
    whiskerLeftIso ((((𝟙 X ⊗ₘ (assocInv Y₁ Y₂ Z)) ≫ (assocInv X (Y₁ ⊗ Y₂) Z)) ≫ ((braid (X ⊗ (Y₁ ⊗ Y₂)) Z) ≫ (𝟙 (Z ⊗ (X ⊗ (Y₁ ⊗ Y₂))))))) (tensorLeftComp Z (𝟙 X ⊗ₘ E) (runit X)) ≪⊗≫ Iso.refl _

/-- A bookkeeping cell of the engine side (`rebr`). -/
noncomputable def hsGenJumpAux1 (W₁ W₂ Z₁ Z₂ : B) (S : unitObj B ⟶ Z₁ ⊗ Z₂) : (((assocInv Z₁ Z₂ (W₁ ⊗ W₂)) ≫ ((assocInv (Z₁ ⊗ Z₂) W₁ W₂) ≫ (((braid (Z₁ ⊗ Z₂) W₁) ⊗ₘ 𝟙 W₂) ≫ ((assoc W₁ (Z₁ ⊗ Z₂) W₂) ≫ (𝟙 W₁ ⊗ₘ (assoc Z₁ Z₂ W₂)))))) ≫ (𝟙 W₁ ⊗ₘ ((assocInv Z₁ Z₂ W₂) ≫ (braid (Z₁ ⊗ Z₂) W₂)))) ≅ ((assocInv Z₁ Z₂ (W₁ ⊗ W₂)) ≫ (((assocInv (Z₁ ⊗ Z₂) W₁ W₂) ≫ (((braid (Z₁ ⊗ Z₂) W₁) ⊗ₘ 𝟙 W₂) ≫ ((assoc W₁ (Z₁ ⊗ Z₂) W₂) ≫ ((𝟙 W₁ ⊗ₘ (braid (Z₁ ⊗ Z₂) W₂)) ≫ (assocInv W₁ W₂ (Z₁ ⊗ Z₂)))))) ≫ (assoc W₁ W₂ (Z₁ ⊗ Z₂)))) :=
  rebr (Word.comp (Word.comp (Word.assocInv (Obj.atom Z₁) (Obj.atom Z₂) (Obj.tensor (Obj.atom W₁) (Obj.atom W₂))) (Word.comp (Word.assocInv (Obj.tensor (Obj.atom Z₁) (Obj.atom Z₂)) (Obj.atom W₁) (Obj.atom W₂)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom Z₁) (Obj.atom Z₂)) (Obj.atom W₁)) (Obj.atom W₂)) (Word.comp (Word.assoc (Obj.atom W₁) (Obj.tensor (Obj.atom Z₁) (Obj.atom Z₂)) (Obj.atom W₂)) (Word.whiskerL (Obj.atom W₁) (Word.assoc (Obj.atom Z₁) (Obj.atom Z₂) (Obj.atom W₂))))))) (Word.whiskerL (Obj.atom W₁) (Word.comp (Word.assocInv (Obj.atom Z₁) (Obj.atom Z₂) (Obj.atom W₂)) (Word.braid (Obj.tensor (Obj.atom Z₁) (Obj.atom Z₂)) (Obj.atom W₂))))) (Word.comp (Word.assocInv (Obj.atom Z₁) (Obj.atom Z₂) (Obj.tensor (Obj.atom W₁) (Obj.atom W₂))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom Z₁) (Obj.atom Z₂)) (Obj.atom W₁) (Obj.atom W₂)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom Z₁) (Obj.atom Z₂)) (Obj.atom W₁)) (Obj.atom W₂)) (Word.comp (Word.assoc (Obj.atom W₁) (Obj.tensor (Obj.atom Z₁) (Obj.atom Z₂)) (Obj.atom W₂)) (Word.comp (Word.whiskerL (Obj.atom W₁) (Word.braid (Obj.tensor (Obj.atom Z₁) (Obj.atom Z₂)) (Obj.atom W₂))) (Word.assocInv (Obj.atom W₁) (Obj.atom W₂) (Obj.tensor (Obj.atom Z₁) (Obj.atom Z₂))))))) (Word.assoc (Obj.atom W₁) (Obj.atom W₂) (Obj.tensor (Obj.atom Z₁) (Obj.atom Z₂)))))

/-- The engine's word: the source `S` of the pair `(Z₁, Z₂)` inserted at the top of the stacking `(W₁, W₂)`. -/
abbrev hsGenJumpWord0 (W₁ W₂ Z₁ Z₂ : B) (S : unitObj B ⟶ Z₁ ⊗ Z₂) : (W₁ ⊗ W₂) ⟶ (W₁ ⊗ (W₂ ⊗ (Z₁ ⊗ Z₂))) :=
  (𝟙 W₁ ⊗ₘ (runitInv W₂ ≫ (𝟙 W₂ ⊗ₘ S)))

/-- The word after step 1: `S, cross_S_u207`. -/
abbrev hsGenJumpWord1 (W₁ W₂ Z₁ Z₂ : B) (S : unitObj B ⟶ Z₁ ⊗ Z₂) : (W₁ ⊗ W₂) ⟶ (W₁ ⊗ (W₂ ⊗ (Z₁ ⊗ Z₂))) :=
  (𝟙 W₁ ⊗ₘ (lunitInv W₂ ≫ (S ⊗ₘ 𝟙 W₂) ≫ assoc Z₁ Z₂ W₂)) ≫ (𝟙 W₁ ⊗ₘ ((assocInv Z₁ Z₂ W₂) ≫ (braid (Z₁ ⊗ Z₂) W₂)))

/-- Step 1: `S` jumps under `W₂`. -/
noncomputable def hsGenJumpStep1 (W₁ W₂ Z₁ Z₂ : B) (S : unitObj B ⟶ Z₁ ⊗ Z₂) : hsGenJumpWord0 W₁ W₂ Z₁ Z₂ S ≅ hsGenJumpWord1 W₁ W₂ Z₁ Z₂ S :=
  (tlComp₁₂ W₁ (jumpUnderTop W₂ S))

/-- The word after step 2: `S, cross_S_u206, cross_S_u207`. -/
abbrev hsGenJumpWord2 (W₁ W₂ Z₁ Z₂ : B) (S : unitObj B ⟶ Z₁ ⊗ Z₂) : (W₁ ⊗ W₂) ⟶ (W₁ ⊗ (W₂ ⊗ (Z₁ ⊗ Z₂))) :=
  (lunitInv (W₁ ⊗ W₂) ≫ (S ⊗ₘ 𝟙 (W₁ ⊗ W₂)) ≫ assoc Z₁ Z₂ (W₁ ⊗ W₂)) ≫ ((assocInv Z₁ Z₂ (W₁ ⊗ W₂)) ≫ ((assocInv (Z₁ ⊗ Z₂) W₁ W₂) ≫ (((braid (Z₁ ⊗ Z₂) W₁) ⊗ₘ 𝟙 W₂) ≫ ((assoc W₁ (Z₁ ⊗ Z₂) W₂) ≫ (𝟙 W₁ ⊗ₘ (assoc Z₁ Z₂ W₂)))))) ≫ (𝟙 W₁ ⊗ₘ ((assocInv Z₁ Z₂ W₂) ≫ (braid (Z₁ ⊗ Z₂) W₂)))

/-- Step 2: `S` jumps under `W₁`. -/
noncomputable def hsGenJumpStep2 (W₁ W₂ Z₁ Z₂ : B) (S : unitObj B ⟶ Z₁ ⊗ Z₂) : hsGenJumpWord1 W₁ W₂ Z₁ Z₂ S ≅ hsGenJumpWord2 W₁ W₂ Z₁ Z₂ S :=
  (whiskerRightIso (jumpUnderStrand W₁ W₂ S) _ ≪≫ α_ _ _ _)

/-- The word after step 3: `S, cross_S_u206+cross_S_u207`. -/
abbrev hsGenJumpWord3 (W₁ W₂ Z₁ Z₂ : B) (S : unitObj B ⟶ Z₁ ⊗ Z₂) : (W₁ ⊗ W₂) ⟶ (W₁ ⊗ (W₂ ⊗ (Z₁ ⊗ Z₂))) :=
  (lunitInv (W₁ ⊗ W₂) ≫ (S ⊗ₘ 𝟙 (W₁ ⊗ W₂)) ≫ assoc Z₁ Z₂ (W₁ ⊗ W₂)) ≫ ((assocInv Z₁ Z₂ (W₁ ⊗ W₂)) ≫ ((braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂)) ≫ (assoc W₁ W₂ (Z₁ ⊗ Z₂))))

/-- Step 3: hexagon merge of `cross_S_u206`, `cross_S_u207`. -/
noncomputable def hsGenJumpStep3 (W₁ W₂ Z₁ Z₂ : B) (S : unitObj B ⟶ Z₁ ⊗ Z₂) : hsGenJumpWord2 W₁ W₂ Z₁ Z₂ S ≅ hsGenJumpWord3 W₁ W₂ Z₁ Z₂ S :=
  whiskerLeftIso _ (((hsGenJumpAux1 W₁ W₂ Z₁ Z₂ S) ≪≫ whiskerLeftIso (assocInv Z₁ Z₂ (W₁ ⊗ W₂)) (whiskerRightIso ((hexRVar₁ (Z₁ ⊗ Z₂) W₁ W₂).symm) (assoc W₁ W₂ (Z₁ ⊗ Z₂)))))

/-- The hand's word before B1: the source above the pair `(W₁, W₂)` read as one strand `X = W₁ ⊗ W₂`, `R•_X ⊙ (U_X ⊗ S)`, with the
associator to the engine's stacking. -/
abbrev hsGenJumpHand0 (W₁ W₂ Z₁ Z₂ : B) (S : unitObj B ⟶ Z₁ ⊗ Z₂) : W₁ ⊗ W₂ ⟶ W₁ ⊗ (W₂ ⊗ (Z₁ ⊗ Z₂)) :=
  runitInv (W₁ ⊗ W₂) ≫ (𝟙 (W₁ ⊗ W₂) ⊗ₘ S) ≫ assoc W₁ W₂ (Z₁ ⊗ Z₂)

/-- The hand's word after B1b: `L•_X ⊙ (S ⊗ U_X) ⊙ ⟦(Z₁ Z₂) ▷ X⟧`. -/
abbrev hsGenJumpHand2 (W₁ W₂ Z₁ Z₂ : B) (S : unitObj B ⟶ Z₁ ⊗ Z₂) : W₁ ⊗ W₂ ⟶ W₁ ⊗ (W₂ ⊗ (Z₁ ⊗ Z₂)) :=
  lunitInv (W₁ ⊗ W₂) ≫ (S ⊗ₘ 𝟙 (W₁ ⊗ W₂)) ≫ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) ≫ assoc W₁ W₂ (Z₁ ⊗ Z₂)

/-- The hand cells B1a (`runitInv_iso_lunitInv_braidUnit`: the braiding–unit law) and B1b (`(braidNat S (𝟙 X)).symm`). -/
noncomputable def hsGenJumpHand (W₁ W₂ Z₁ Z₂ : B) (S : unitObj B ⟶ Z₁ ⊗ Z₂) : hsGenJumpHand0 W₁ W₂ Z₁ Z₂ S ≅ hsGenJumpHand2 W₁ W₂ Z₁ Z₂ S :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (runitInv_iso_lunitInv_braidUnit (W₁ ⊗ W₂)) ((𝟙 (W₁ ⊗ W₂) ⊗ₘ S) ≫ assoc W₁ W₂ (Z₁ ⊗ Z₂)) ≪⊗≫
    whiskerLeftIso (lunitInv (W₁ ⊗ W₂)) (whiskerRightIso (braidNat S (𝟙 (W₁ ⊗ W₂))).symm (assoc W₁ W₂ (Z₁ ⊗ Z₂))) ≪⊗≫ Iso.refl _

/-- The dictionary before: the engine's nested top source to the hand's one-strand form (`topInsertUnnest`). -/
noncomputable def hsGenJumpDict0 (W₁ W₂ Z₁ Z₂ : B) (S : unitObj B ⟶ Z₁ ⊗ Z₂) : hsGenJumpWord0 W₁ W₂ Z₁ Z₂ S ≅ hsGenJumpHand0 W₁ W₂ Z₁ Z₂ S :=
  topInsertUnnest W₁ W₂ S

/-- The dictionary after: the hand's `⟦(Z₁ Z₂) ▷ X⟧ ⊙ a` to the engine's source at the bottom and its crossing word (`assocUnit`). -/
noncomputable def hsGenJumpDict2 (W₁ W₂ Z₁ Z₂ : B) (S : unitObj B ⟶ Z₁ ⊗ Z₂) : hsGenJumpHand2 W₁ W₂ Z₁ Z₂ S ≅ hsGenJumpWord3 W₁ W₂ Z₁ Z₂ S :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (lunitInv (W₁ ⊗ W₂) ≫ (S ⊗ₘ 𝟙 (W₁ ⊗ W₂))) ((λ_ _).symm ≪≫ whiskerRightIso (assocUnit Z₁ Z₂ (W₁ ⊗ W₂))
    (braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) ≫ assoc W₁ W₂ (Z₁ ⊗ Z₂))) ≪⊗≫ Iso.refl _

/-- A bookkeeping cell of the engine side (`Word.transport`). -/
noncomputable def hsGenBoxesAux1 (Z₁ Z₂ W₁ W₂ : B) (f : Z₁ ⟶ Z₁) (g : W₁ ⟶ W₁) : ((f ⊗ₘ ((𝟙 Z₂) ⊗ₘ ((𝟙 W₁) ⊗ₘ (𝟙 W₂)))) ≫ (((assocInv Z₁ Z₂ (W₁ ⊗ W₂)) ≫ (braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂))) ≫ (assoc W₁ W₂ (Z₁ ⊗ Z₂)))) ≅ ((((assocInv Z₁ Z₂ (W₁ ⊗ W₂)) ≫ (braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂))) ≫ (assoc W₁ W₂ (Z₁ ⊗ Z₂))) ≫ ((𝟙 W₁) ⊗ₘ ((𝟙 W₂) ⊗ₘ (f ⊗ₘ (𝟙 Z₂))))) :=
  Word.transport f (Word.comp (Word.comp (Word.assocInv (Obj.atom (none : Option B)) (Obj.atom (some Z₂)) (Obj.tensor (Obj.atom (some W₁)) (Obj.atom (some W₂)))) (Word.braid (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some Z₂))) (Obj.tensor (Obj.atom (some W₁)) (Obj.atom (some W₂))))) (Word.assoc (Obj.atom (some W₁)) (Obj.atom (some W₂)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some Z₂)))))

/-- A bookkeeping cell of the engine side (`Word.transport`). -/
noncomputable def hsGenBoxesAux2 (Z₁ Z₂ W₁ W₂ : B) (f : Z₁ ⟶ Z₁) (g : W₁ ⟶ W₁) : (((𝟙 Z₁) ⊗ₘ ((𝟙 Z₂) ⊗ₘ (g ⊗ₘ (𝟙 W₂)))) ≫ (((assocInv Z₁ Z₂ (W₁ ⊗ W₂)) ≫ (braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂))) ≫ (assoc W₁ W₂ (Z₁ ⊗ Z₂)))) ≅ ((((assocInv Z₁ Z₂ (W₁ ⊗ W₂)) ≫ (braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂))) ≫ (assoc W₁ W₂ (Z₁ ⊗ Z₂))) ≫ (g ⊗ₘ ((𝟙 W₂) ⊗ₘ ((𝟙 Z₁) ⊗ₘ (𝟙 Z₂))))) :=
  Word.transport g (Word.comp (Word.comp (Word.assocInv (Obj.atom (some Z₁)) (Obj.atom (some Z₂)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some W₂)))) (Word.braid (Obj.tensor (Obj.atom (some Z₁)) (Obj.atom (some Z₂))) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some W₂))))) (Word.assoc (Obj.atom (none : Option B)) (Obj.atom (some W₂)) (Obj.tensor (Obj.atom (some Z₁)) (Obj.atom (some Z₂)))))

/-- The engine's word: the crossing `⟦(Z₁ Z₂) ▷ (W₁ W₂)⟧`, then the boxes `f` on `Z₁` and `g` on `W₁`. -/
abbrev hsGenBoxesWord0 (Z₁ Z₂ W₁ W₂ : B) (f : Z₁ ⟶ Z₁) (g : W₁ ⟶ W₁) : (Z₁ ⊗ (Z₂ ⊗ (W₁ ⊗ W₂))) ⟶ (W₁ ⊗ (W₂ ⊗ (Z₁ ⊗ Z₂))) :=
  (((assocInv Z₁ Z₂ (W₁ ⊗ W₂)) ≫ (braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂))) ≫ (assoc W₁ W₂ (Z₁ ⊗ Z₂))) ≫ (𝟙 W₁ ⊗ₘ (𝟙 W₂ ⊗ₘ (f ⊗ₘ 𝟙 Z₂))) ≫ (g ⊗ₘ 𝟙 (W₂ ⊗ (Z₁ ⊗ Z₂)))

/-- The word after step 1: `f, bx, g`. -/
abbrev hsGenBoxesWord1 (Z₁ Z₂ W₁ W₂ : B) (f : Z₁ ⟶ Z₁) (g : W₁ ⟶ W₁) : (Z₁ ⊗ (Z₂ ⊗ (W₁ ⊗ W₂))) ⟶ (W₁ ⊗ (W₂ ⊗ (Z₁ ⊗ Z₂))) :=
  (f ⊗ₘ 𝟙 (Z₂ ⊗ (W₁ ⊗ W₂))) ≫ (((assocInv Z₁ Z₂ (W₁ ⊗ W₂)) ≫ (braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂))) ≫ (assoc W₁ W₂ (Z₁ ⊗ Z₂))) ≫ (g ⊗ₘ 𝟙 (W₂ ⊗ (Z₁ ⊗ Z₂)))

/-- Step 1: `f` across `bx` (its strand braided). -/
noncomputable def hsGenBoxesStep1 (Z₁ Z₂ W₁ W₂ : B) (f : Z₁ ⟶ Z₁) (g : W₁ ⟶ W₁) : hsGenBoxesWord0 Z₁ Z₂ W₁ W₂ f g ≅ hsGenBoxesWord1 Z₁ Z₂ W₁ W₂ f g :=
  ((α_ _ _ _).symm ≪≫ whiskerRightIso ((hsGenBoxesAux1 Z₁ Z₂ W₁ W₂ f g).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) (((tensorFun B).mapId (Z₂, (W₁ ⊗ W₂))).symm ≪≫ tlWhisk Z₂ (((tensorFun B).mapId (W₁, W₂)).symm)))).symm (((assocInv Z₁ Z₂ (W₁ ⊗ W₂)) ≫ (braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂))) ≫ (assoc W₁ W₂ (Z₁ ⊗ Z₂)))) _ ≪≫ α_ _ _ _)

/-- The word after step 2: `f, g, bx`. -/
abbrev hsGenBoxesWord2 (Z₁ Z₂ W₁ W₂ : B) (f : Z₁ ⟶ Z₁) (g : W₁ ⟶ W₁) : (Z₁ ⊗ (Z₂ ⊗ (W₁ ⊗ W₂))) ⟶ (W₁ ⊗ (W₂ ⊗ (Z₁ ⊗ Z₂))) :=
  (f ⊗ₘ 𝟙 (Z₂ ⊗ (W₁ ⊗ W₂))) ≫ (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (g ⊗ₘ 𝟙 W₂))) ≫ (((assocInv Z₁ Z₂ (W₁ ⊗ W₂)) ≫ (braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂))) ≫ (assoc W₁ W₂ (Z₁ ⊗ Z₂)))

/-- Step 2: `g` across `bx` (its strand braided). -/
noncomputable def hsGenBoxesStep2 (Z₁ Z₂ W₁ W₂ : B) (f : Z₁ ⟶ Z₁) (g : W₁ ⟶ W₁) : hsGenBoxesWord1 Z₁ Z₂ W₁ W₂ f g ≅ hsGenBoxesWord2 Z₁ Z₂ W₁ W₂ f g :=
  whiskerLeftIso _ ((whiskerLeftIso (((assocInv Z₁ Z₂ (W₁ ⊗ W₂)) ≫ (braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂))) ≫ (assoc W₁ W₂ (Z₁ ⊗ Z₂))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl g) (((tensorFun B).mapId (W₂, (Z₁ ⊗ Z₂))).symm ≪≫ tlWhisk W₂ (((tensorFun B).mapId (Z₁, Z₂)).symm)))) ≪≫ (hsGenBoxesAux2 Z₁ Z₂ W₁ W₂ f g).symm))

/-- The hand's word before `s2`: the block `(g ⊗ U) ⊗ (f ⊗ U)` of the two boxes after the braiding, in the engine's associator frame. -/
abbrev hsGenBoxesHand0 (Z₁ Z₂ W₁ W₂ : B) (f : Z₁ ⟶ Z₁) (g : W₁ ⟶ W₁) : Z₁ ⊗ (Z₂ ⊗ (W₁ ⊗ W₂)) ⟶ W₁ ⊗ (W₂ ⊗ (Z₁ ⊗ Z₂)) :=
  assocInv Z₁ Z₂ (W₁ ⊗ W₂) ≫ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) ≫ ((g ⊗ₘ 𝟙 W₂) ⊗ₘ (f ⊗ₘ 𝟙 Z₂)) ≫ assoc W₁ W₂ (Z₁ ⊗ Z₂)

/-- The hand's word after `s2`: the block `(f ⊗ U) ⊗ (g ⊗ U)` before the braiding. -/
abbrev hsGenBoxesHand1 (Z₁ Z₂ W₁ W₂ : B) (f : Z₁ ⟶ Z₁) (g : W₁ ⟶ W₁) : Z₁ ⊗ (Z₂ ⊗ (W₁ ⊗ W₂)) ⟶ W₁ ⊗ (W₂ ⊗ (Z₁ ⊗ Z₂)) :=
  assocInv Z₁ Z₂ (W₁ ⊗ W₂) ≫ ((f ⊗ₘ 𝟙 Z₂) ⊗ₘ (g ⊗ₘ 𝟙 W₂)) ≫ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) ≫ assoc W₁ W₂ (Z₁ ⊗ Z₂)

/-- The hand cell `s2 = (braidNat (f ⊗ U) (g ⊗ U)).symm`. -/
noncomputable def hsGenBoxesHand (Z₁ Z₂ W₁ W₂ : B) (f : Z₁ ⟶ Z₁) (g : W₁ ⟶ W₁) : hsGenBoxesHand0 Z₁ Z₂ W₁ W₂ f g ≅ hsGenBoxesHand1 Z₁ Z₂ W₁ W₂ f g :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv Z₁ Z₂ (W₁ ⊗ W₂)) (whiskerRightIso (braidNat (f ⊗ₘ 𝟙 Z₂) (g ⊗ₘ 𝟙 W₂)).symm (assoc W₁ W₂ (Z₁ ⊗ Z₂))) ≪⊗≫ Iso.refl _

/-- The dictionary before: the block after the braiding carried through the associator and split into the engine's two box events. -/
noncomputable def hsGenBoxesDict0 (Z₁ Z₂ W₁ W₂ : B) (f : Z₁ ⟶ Z₁) (g : W₁ ⟶ W₁) : hsGenBoxesHand0 Z₁ Z₂ W₁ W₂ f g ≅ hsGenBoxesWord0 Z₁ Z₂ W₁ W₂ f g :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv Z₁ Z₂ (W₁ ⊗ W₂) ≫ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂)) (assocNat g (𝟙 W₂) (f ⊗ₘ 𝟙 Z₂)) ≪⊗≫
    whiskerLeftIso (assocInv Z₁ Z₂ (W₁ ⊗ W₂) ≫ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) ≫ assoc W₁ W₂ (Z₁ ⊗ Z₂)) (unitBlockMerge g (𝟙 W₂ ⊗ₘ (f ⊗ₘ 𝟙 Z₂))).symm ≪⊗≫ Iso.refl _

/-- The dictionary after: the block before the braiding carried through the associator and split into the engine's two box events. -/
noncomputable def hsGenBoxesDict1 (Z₁ Z₂ W₁ W₂ : B) (f : Z₁ ⟶ Z₁) (g : W₁ ⟶ W₁) : hsGenBoxesHand1 Z₁ Z₂ W₁ W₂ f g ≅ hsGenBoxesWord2 Z₁ Z₂ W₁ W₂ f g :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (assocInvNat f (𝟙 Z₂) (g ⊗ₘ 𝟙 W₂)).symm (braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) ≫ assoc W₁ W₂ (Z₁ ⊗ Z₂)) ≪⊗≫
    whiskerRightIso (blockUnitMerge f (𝟙 Z₂ ⊗ₘ (g ⊗ₘ 𝟙 W₂))).symm (assocInv Z₁ Z₂ (W₁ ⊗ W₂) ≫ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) ≫ assoc W₁ W₂ (Z₁ ⊗ Z₂)) ≪⊗≫ Iso.refl _

/-- A bookkeeping cell of the engine side (`Word.transport`). -/
noncomputable def hsGenCompAux1 (V X : B) (p q : X ⟶ X) : (((𝟙 V) ⊗ₘ p) ≫ (braid V X)) ≅ ((braid V X) ≫ (p ⊗ₘ (𝟙 V))) :=
  Word.transport p (Word.braid (Obj.atom (some V)) (Obj.atom (none : Option B)))

/-- A bookkeeping cell of the engine side (`Word.transport`). -/
noncomputable def hsGenCompAux2 (V X : B) (p q : X ⟶ X) : (((𝟙 V) ⊗ₘ q) ≫ (braid V X)) ≅ ((braid V X) ≫ (q ⊗ₘ (𝟙 V))) :=
  Word.transport q (Word.braid (Obj.atom (some V)) (Obj.atom (none : Option B)))

/-- The engine's word: the crossing `⟦V ▷ X⟧ = braid V X`, then the boxes `p`, `q` on `X`. -/
abbrev hsGenCompWord0 (V X : B) (p q : X ⟶ X) : (V ⊗ X) ⟶ (X ⊗ V) :=
  (braid V X) ≫ (p ⊗ₘ 𝟙 V) ≫ (q ⊗ₘ 𝟙 V)

/-- The word after step 1: `p, bp, q`. -/
abbrev hsGenCompWord1 (V X : B) (p q : X ⟶ X) : (V ⊗ X) ⟶ (X ⊗ V) :=
  (𝟙 V ⊗ₘ p) ≫ (braid V X) ≫ (q ⊗ₘ 𝟙 V)

/-- Step 1: `p` across `bp` (its strand braided). -/
noncomputable def hsGenCompStep1 (V X : B) (p q : X ⟶ X) : hsGenCompWord0 V X p q ≅ hsGenCompWord1 V X p q :=
  ((α_ _ _ _).symm ≪≫ whiskerRightIso ((hsGenCompAux1 V X p q).symm) _ ≪≫ α_ _ _ _)

/-- The word after step 2: `p, q, bp`. -/
abbrev hsGenCompWord2 (V X : B) (p q : X ⟶ X) : (V ⊗ X) ⟶ (X ⊗ V) :=
  (𝟙 V ⊗ₘ p) ≫ (𝟙 V ⊗ₘ q) ≫ (braid V X)

/-- Step 2: `q` across `bp` (its strand braided). -/
noncomputable def hsGenCompStep2 (V X : B) (p q : X ⟶ X) : hsGenCompWord1 V X p q ≅ hsGenCompWord2 V X p q :=
  whiskerLeftIso _ (((hsGenCompAux2 V X p q).symm))

/-- The hand cell D3 `(braidNat (𝟙 V) (p ≫ q)).symm` with the merged box, and the tensorators `tensorRightComp`, `tensorLeftComp` of the
engine's two boxes. -/
noncomputable def hsGenCompHand (V X : B) (p q : X ⟶ X) : hsGenCompWord0 V X p q ≅ hsGenCompWord2 V X p q :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (braid V X) (tensorRightComp p q V) ≪⊗≫ (braidNat (𝟙 V) (p ≫ q)).symm ≪⊗≫
    whiskerRightIso (tensorLeftComp V p q).symm (braid V X) ≪⊗≫ Iso.refl _

/-- A bookkeeping cell of the engine side (`rebr`). -/
noncomputable def hsGenUnslideAux1 (Y₁ Y₂ W₁ W₂ : B) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) (F : W₁ ⊗ W₂ ⟶ unitObj B) : (((assocInv Y₁ Y₂ (W₁ ⊗ W₂)) ≫ (braid (Y₁ ⊗ Y₂) (W₁ ⊗ W₂))) ≫ (assoc W₁ W₂ (Y₁ ⊗ Y₂))) ≅ ((assocInv Y₁ Y₂ (W₁ ⊗ W₂)) ≫ ((braid (Y₁ ⊗ Y₂) (W₁ ⊗ W₂)) ≫ (assoc W₁ W₂ (Y₁ ⊗ Y₂)))) :=
  rebr (Word.comp (Word.comp (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) (Obj.tensor (Obj.atom W₁) (Obj.atom W₂))) (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.tensor (Obj.atom W₁) (Obj.atom W₂)))) (Word.assoc (Obj.atom W₁) (Obj.atom W₂) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)))) (Word.comp (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) (Obj.tensor (Obj.atom W₁) (Obj.atom W₂))) (Word.comp (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.tensor (Obj.atom W₁) (Obj.atom W₂))) (Word.assoc (Obj.atom W₁) (Obj.atom W₂) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)))))

/-- A bookkeeping cell of the engine side (`rebr`). -/
noncomputable def hsGenUnslideAux2 (Y₁ Y₂ W₁ W₂ : B) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) (F : W₁ ⊗ W₂ ⟶ unitObj B) : ((assocInv Y₁ Y₂ (W₁ ⊗ W₂)) ≫ (((assocInv (Y₁ ⊗ Y₂) W₁ W₂) ≫ (((braid (Y₁ ⊗ Y₂) W₁) ⊗ₘ 𝟙 W₂) ≫ ((assoc W₁ (Y₁ ⊗ Y₂) W₂) ≫ ((𝟙 W₁ ⊗ₘ (braid (Y₁ ⊗ Y₂) W₂)) ≫ (assocInv W₁ W₂ (Y₁ ⊗ Y₂)))))) ≫ (assoc W₁ W₂ (Y₁ ⊗ Y₂)))) ≅ (((((assocInv Y₁ Y₂ (W₁ ⊗ W₂)) ≫ (assocInv (Y₁ ⊗ Y₂) W₁ W₂)) ≫ ((braid (Y₁ ⊗ Y₂) W₁) ⊗ₘ 𝟙 W₂)) ≫ ((assoc W₁ (Y₁ ⊗ Y₂) W₂) ≫ (𝟙 W₁ ⊗ₘ (assoc Y₁ Y₂ W₂)))) ≫ (𝟙 W₁ ⊗ₘ ((assocInv Y₁ Y₂ W₂) ≫ (braid (Y₁ ⊗ Y₂) W₂)))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) (Obj.tensor (Obj.atom W₁) (Obj.atom W₂))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₁) (Obj.atom W₂)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₁)) (Obj.atom W₂)) (Word.comp (Word.assoc (Obj.atom W₁) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₂)) (Word.comp (Word.whiskerL (Obj.atom W₁) (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₂))) (Word.assocInv (Obj.atom W₁) (Obj.atom W₂) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂))))))) (Word.assoc (Obj.atom W₁) (Obj.atom W₂) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) (Obj.tensor (Obj.atom W₁) (Obj.atom W₂))) (Word.assocInv (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₁) (Obj.atom W₂))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₁)) (Obj.atom W₂))) (Word.comp (Word.assoc (Obj.atom W₁) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₂)) (Word.whiskerL (Obj.atom W₁) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom W₂))))) (Word.whiskerL (Obj.atom W₁) (Word.comp (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom W₂)) (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₂)))))

/-- The engine's word: the crossing `⟦(Y₁ Y₂) ▷ (W₁ W₂)⟧`, the sink `E` on the top pair `(Y₁, Y₂)`, the sink `F` on `(W₁, W₂)`. -/
abbrev hsGenUnslideWord0 (Y₁ Y₂ W₁ W₂ : B) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) (F : W₁ ⊗ W₂ ⟶ unitObj B) : (Y₁ ⊗ (Y₂ ⊗ (W₁ ⊗ W₂))) ⟶ (unitObj B) :=
  (((assocInv Y₁ Y₂ (W₁ ⊗ W₂)) ≫ (braid (Y₁ ⊗ Y₂) (W₁ ⊗ W₂))) ≫ (assoc W₁ W₂ (Y₁ ⊗ Y₂))) ≫ (𝟙 W₁ ⊗ₘ ((𝟙 W₂ ⊗ₘ E) ≫ runit W₂)) ≫ F

/-- The word after step 1: `bva, bvb, E, F`. -/
abbrev hsGenUnslideWord1 (Y₁ Y₂ W₁ W₂ : B) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) (F : W₁ ⊗ W₂ ⟶ unitObj B) : (Y₁ ⊗ (Y₂ ⊗ (W₁ ⊗ W₂))) ⟶ (unitObj B) :=
  ((((assocInv Y₁ Y₂ (W₁ ⊗ W₂)) ≫ (assocInv (Y₁ ⊗ Y₂) W₁ W₂)) ≫ ((braid (Y₁ ⊗ Y₂) W₁) ⊗ₘ 𝟙 W₂)) ≫ ((assoc W₁ (Y₁ ⊗ Y₂) W₂) ≫ (𝟙 W₁ ⊗ₘ (assoc Y₁ Y₂ W₂)))) ≫ (𝟙 W₁ ⊗ₘ ((assocInv Y₁ Y₂ W₂) ≫ (braid (Y₁ ⊗ Y₂) W₂))) ≫ (𝟙 W₁ ⊗ₘ ((𝟙 W₂ ⊗ₘ E) ≫ runit W₂)) ≫ F

/-- Step 1: hexagon split (HR) of `bv`: its bundle under `(W₁)` first. -/
noncomputable def hsGenUnslideStep1 (Y₁ Y₂ W₁ W₂ : B) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) (F : W₁ ⊗ W₂ ⟶ unitObj B) : hsGenUnslideWord0 Y₁ Y₂ W₁ W₂ E F ≅ hsGenUnslideWord1 Y₁ Y₂ W₁ W₂ E F :=
  (whiskerRightIso ((hsGenUnslideAux1 Y₁ Y₂ W₁ W₂ E F) ≪≫ whiskerLeftIso (assocInv Y₁ Y₂ (W₁ ⊗ W₂)) (whiskerRightIso (hexRVar₁ (Y₁ ⊗ Y₂) W₁ W₂) (assoc W₁ W₂ (Y₁ ⊗ Y₂))) ≪≫ (hsGenUnslideAux2 Y₁ Y₂ W₁ W₂ E F)) _ ≪≫ α_ _ _ _)

/-- The word after step 2: `bva, E, F`. -/
abbrev hsGenUnslideWord2 (Y₁ Y₂ W₁ W₂ : B) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) (F : W₁ ⊗ W₂ ⟶ unitObj B) : (Y₁ ⊗ (Y₂ ⊗ (W₁ ⊗ W₂))) ⟶ (unitObj B) :=
  ((((assocInv Y₁ Y₂ (W₁ ⊗ W₂)) ≫ (assocInv (Y₁ ⊗ Y₂) W₁ W₂)) ≫ ((braid (Y₁ ⊗ Y₂) W₁) ⊗ₘ 𝟙 W₂)) ≫ ((assoc W₁ (Y₁ ⊗ Y₂) W₂) ≫ (𝟙 W₁ ⊗ₘ (assoc Y₁ Y₂ W₂)))) ≫ (𝟙 W₁ ⊗ₘ (assocInv Y₁ Y₂ W₂ ≫ (E ⊗ₘ 𝟙 W₂) ≫ lunit W₂)) ≫ F

/-- Step 2: (B5)⁻¹ the sink `E` absorbs `bvb` (slide back over `W₂`). -/
noncomputable def hsGenUnslideStep2 (Y₁ Y₂ W₁ W₂ : B) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) (F : W₁ ⊗ W₂ ⟶ unitObj B) : hsGenUnslideWord1 Y₁ Y₂ W₁ W₂ E F ≅ hsGenUnslideWord2 Y₁ Y₂ W₁ W₂ E F :=
  whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((tlComp₁₂ W₁ (slideOverTop E W₂)).symm) _))

/-- The word after step 3: `E, F`. -/
abbrev hsGenUnslideWord3 (Y₁ Y₂ W₁ W₂ : B) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) (F : W₁ ⊗ W₂ ⟶ unitObj B) : (Y₁ ⊗ (Y₂ ⊗ (W₁ ⊗ W₂))) ⟶ (unitObj B) :=
  (assocInv Y₁ Y₂ (W₁ ⊗ W₂) ≫ (E ⊗ₘ 𝟙 (W₁ ⊗ W₂)) ≫ lunit (W₁ ⊗ W₂)) ≫ F

/-- Step 3: (B5)⁻¹ the sink `E` absorbs `bva` (slide back over `W₁`). -/
noncomputable def hsGenUnslideStep3 (Y₁ Y₂ W₁ W₂ : B) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) (F : W₁ ⊗ W₂ ⟶ unitObj B) : hsGenUnslideWord2 Y₁ Y₂ W₁ W₂ E F ≅ hsGenUnslideWord3 Y₁ Y₂ W₁ W₂ E F :=
  ((α_ _ _ _).symm ≪≫ whiskerRightIso ((slideOverT E W₁ W₂).symm) _)

/-- The hand's word before `s4`: the braiding of the two pairs, the sink block `F ⊗ E`, `L_I` (the engine's associator in front). -/
abbrev hsGenUnslideHand0 (Y₁ Y₂ W₁ W₂ : B) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) (F : W₁ ⊗ W₂ ⟶ unitObj B) : Y₁ ⊗ (Y₂ ⊗ (W₁ ⊗ W₂)) ⟶ unitObj B :=
  assocInv Y₁ Y₂ (W₁ ⊗ W₂) ≫ braid (Y₁ ⊗ Y₂) (W₁ ⊗ W₂) ≫ (F ⊗ₘ E) ≫ lunit (unitObj B)

/-- The hand's word after `s4`: the sink block `E ⊗ F`, `L_I`. -/
abbrev hsGenUnslideHand1 (Y₁ Y₂ W₁ W₂ : B) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) (F : W₁ ⊗ W₂ ⟶ unitObj B) : Y₁ ⊗ (Y₂ ⊗ (W₁ ⊗ W₂)) ⟶ unitObj B :=
  assocInv Y₁ Y₂ (W₁ ⊗ W₂) ≫ (E ⊗ₘ F) ≫ lunit (unitObj B)

/-- The hand cell `s4`: `(braidNat E F).symm` and the braiding–unit law `braidUnitLunitIso`. -/
noncomputable def hsGenUnslideHand (Y₁ Y₂ W₁ W₂ : B) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) (F : W₁ ⊗ W₂ ⟶ unitObj B) :
    hsGenUnslideHand0 Y₁ Y₂ W₁ W₂ E F ≅ hsGenUnslideHand1 Y₁ Y₂ W₁ W₂ E F :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv Y₁ Y₂ (W₁ ⊗ W₂)) (whiskerRightIso (braidNat E F).symm (lunit (unitObj B)) ≪⊗≫ whiskerLeftIso (E ⊗ₘ F) braidUnitLunitIso) ≪⊗≫ Iso.refl _

/-- The dictionary before: the hand's sink block after the braiding to the engine's two sink events (`E` on top, then `F`). -/
noncomputable def hsGenUnslideDict0 (Y₁ Y₂ W₁ W₂ : B) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) (F : W₁ ⊗ W₂ ⟶ unitObj B) :
    hsGenUnslideHand0 Y₁ Y₂ W₁ W₂ E F ≅ hsGenUnslideWord0 Y₁ Y₂ W₁ W₂ E F :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv Y₁ Y₂ (W₁ ⊗ W₂) ≫ braid (Y₁ ⊗ Y₂) (W₁ ⊗ W₂)) (whiskerRightIso (unitBlockMerge F E).symm (lunit (unitObj B))) ≪⊗≫
    whiskerLeftIso (assocInv Y₁ Y₂ (W₁ ⊗ W₂) ≫ braid (Y₁ ⊗ Y₂) (W₁ ⊗ W₂) ≫ (𝟙 (W₁ ⊗ W₂) ⊗ₘ E)) (whiskerLeftIso _ (unitorsAgreeIso (B := B)) ≪≫ runitNat F) ≪⊗≫
    whiskerLeftIso (assocInv Y₁ Y₂ (W₁ ⊗ W₂) ≫ braid (Y₁ ⊗ Y₂) (W₁ ⊗ W₂)) (whiskerRightIso (whiskerRightIso (tensorIdLeft W₁ W₂ E).symm _ ≪≫ whiskerLeftIso _ (rightTwoUnitor W₁ W₂) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (assocNat (𝟙 W₁) (𝟙 W₂) E) _ ≪≫ α_ _ _ _) F) ≪⊗≫
    whiskerLeftIso (assocInv Y₁ Y₂ (W₁ ⊗ W₂) ≫ braid (Y₁ ⊗ Y₂) (W₁ ⊗ W₂) ≫ assoc W₁ W₂ (Y₁ ⊗ Y₂)) (whiskerRightIso (tensorLeftComp W₁ (𝟙 W₂ ⊗ₘ E) (runit W₂)) F) ≪⊗≫ Iso.refl _

/-- The dictionary after: the hand's sink block to the engine's sink `E` at the bottom, then `F`. -/
noncomputable def hsGenUnslideDict1 (Y₁ Y₂ W₁ W₂ : B) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) (F : W₁ ⊗ W₂ ⟶ unitObj B) :
    hsGenUnslideHand1 Y₁ Y₂ W₁ W₂ E F ≅ hsGenUnslideWord3 Y₁ Y₂ W₁ W₂ E F :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv Y₁ Y₂ (W₁ ⊗ W₂)) (whiskerRightIso (blockUnitMerge E F).symm (lunit (unitObj B))) ≪⊗≫
    whiskerLeftIso (assocInv Y₁ Y₂ (W₁ ⊗ W₂) ≫ (E ⊗ₘ 𝟙 (W₁ ⊗ W₂))) (lunitNat F) ≪⊗≫ Iso.refl _

/-- The five `− ⊗ U` factors of `d.T ⊗ U_R` merged by `tensorRightComp` (the inner part of `k1`; `d.T` unfolds to the composite). -/
noncomputable def hsGenMergeT {A : B} (d : TwoDualizableData A) (R : B) :
    (lunitInv A ⊗ₘ 𝟙 R) ≫ ((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 R) ≫ (assoc A d.dual A ⊗ₘ 𝟙 R) ≫ ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 R) ≫ (runit A ⊗ₘ 𝟙 R) ≅ d.T ⊗ₘ 𝟙 R :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (tensorRightComp (𝟙 A ⊗ₘ d.ev) (runit A) R))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (tensorRightComp (assoc A d.dual A) ((𝟙 A ⊗ₘ d.ev) ≫ runit A) R)) ≪≫
    whiskerLeftIso _ (tensorRightComp (d.coev ⊗ₘ 𝟙 A) (assoc A d.dual A ≫ (𝟙 A ⊗ₘ d.ev) ≫ runit A) R) ≪≫
    tensorRightComp (lunitInv A) ((d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A ≫ (𝟙 A ⊗ₘ d.ev) ≫ runit A) R

/-- The hand's `k1⁻¹` shape: the seven `− ⊗ U` factors `u, T_A (five), w` merged into the box `(u ≫ (d.T ≫ w)) ⊗ U_R`
(`tensorRightComp u (d.T ≫ w) R` after `tensorRightComp d.T w R` after the inner merge). -/
noncomputable def hsGenTriangleMergeHand {A : B} (d : TwoDualizableData A) (u w : A ⟶ A) (R : B) :
    (u ⊗ₘ 𝟙 R) ≫ (lunitInv A ⊗ₘ 𝟙 R) ≫ ((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 R) ≫ (assoc A d.dual A ⊗ₘ 𝟙 R) ≫ ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 R) ≫ (runit A ⊗ₘ 𝟙 R) ≫ (w ⊗ₘ 𝟙 R) ≅
      (u ≫ (d.T ≫ w)) ⊗ₘ 𝟙 R :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (u ⊗ₘ 𝟙 R) (whiskerRightIso (hsGenMergeT d R) (w ⊗ₘ 𝟙 R) ≪⊗≫ tensorRightComp d.T w R) ≪⊗≫ tensorRightComp u (d.T ≫ w) R

/-- The inner merge alone, between the hand's seven factors and the engine's three boxes. -/
noncomputable def hsGenTriangleMergeEngine {A : B} (d : TwoDualizableData A) (u w : A ⟶ A) (R : B) :
    (u ⊗ₘ 𝟙 R) ≫ (lunitInv A ⊗ₘ 𝟙 R) ≫ ((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 R) ≫ (assoc A d.dual A ⊗ₘ 𝟙 R) ≫ ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 R) ≫ (runit A ⊗ₘ 𝟙 R) ≫ (w ⊗ₘ 𝟙 R) ≅
      (u ⊗ₘ 𝟙 R) ≫ (d.T ⊗ₘ 𝟙 R) ≫ (w ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (u ⊗ₘ 𝟙 R) (whiskerRightIso (hsGenMergeT d R) (w ⊗ₘ 𝟙 R)) ≪⊗≫ Iso.refl _

end

end TwoDualizableData

end Cattrace
