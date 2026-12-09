import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Reduction.SlotCells
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.Bridges
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.CoherentDualPair
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Paper.ThreeFoldTwistingMap
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.D
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandStage.D
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.C

/-!
# Part H' (phase RD): the hand words of block D' and [G2]-[G5] and the cells whiskered into them

RIGHT_HAND.md §1.1 row D' (`rcrBetaPre`) and §1.2 (`lcrLambdaTail`), the dictionaries to `HandStage.D` and the reading lemmas `hsR_D*`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

/-- The hand word before block D' (= `hsRCHand17`: the source of `rcrKappaPre dU dU P N`, then `𝟙 X ⊙ Pi'`; `rcrStr0`'s target up to D'). -/
abbrev hsRDHand0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (P ≫ (d.upperShadowDatum.T ≫ N))) ≫ (braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- The hand word after row D. -/
abbrev hsRDHand1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ ((P ≫ (d.upperShadowDatum.T ≫ N)) ⊗ₘ 𝟙 d.dual) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Row D: `braidNat (𝟙 d.upperShadowDatum.dual) (P ≫ (d.upperShadowDatum.T ≫ N))` (block D', `rcrBetaPre`: the merged box across `b'`), whiskered into the word (factors 1..2). -/
noncomputable def hsRDHandStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRDHand0 d M N P ≅ hsRDHand1 d M N P :=
  whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (braidNat (𝟙 d.upperShadowDatum.dual) (P ≫ (d.upperShadowDatum.T ≫ N))) _ ≪≫ ((α_ _ _ _).symm).symm))

/-- The hand word after row G2. -/
abbrev hsRDHand2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ ((P ≫ (d.upperShadowDatum.T ≫ N)) ⊗ₘ 𝟙 d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Row G2: `λ_ _` ([G2] of `lcrLambdaTail`: the unit slot removed), whiskered into the word (factor 3). -/
noncomputable def hsRDHandStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRDHand1 d M N P ≅ hsRDHand2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (λ_ _)))

/-- The hand word after row G3. -/
abbrev hsRDHand3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (((P ≫ (d.upperShadowDatum.T ≫ N)) ≫ M) ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Row G3: `tensorRightComp (P ≫ (d.upperShadowDatum.T ≫ N)) M d.dual` ([G3]: the boxes merged; `tensorRightMerge = (tensorRightComp _ _ _).hom`), whiskered into the word (factors 2..3). -/
noncomputable def hsRDHandStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRDHand2 d M N P ≅ hsRDHand3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tensorRightComp (P ≫ (d.upperShadowDatum.T ≫ N)) M d.dual) _)))

/-- The hand word after row G4. -/
abbrev hsRDHand4 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ ((P ≫ (d.upperShadowDatum.T ≫ N)) ≫ M)) ≫ (braid d.dual A) ≫ (braid A d.dual) ≫ d.ev

/-- Row G4: `(braidNat (𝟙 d.dual) ((P ≫ (d.upperShadowDatum.T ≫ N)) ≫ M)).symm` ([G4]: the merged box back across `b'`), whiskered into the word (factors 1..2). -/
noncomputable def hsRDHandStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRDHand3 d M N P ≅ hsRDHand4 d M N P :=
  whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((braidNat (𝟙 d.dual) ((P ≫ (d.upperShadowDatum.T ≫ N)) ≫ M)).symm) _ ≪≫ ((α_ _ _ _).symm).symm))

/-- The hand word after row G5. -/
abbrev hsRDHand5 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ ((P ≫ (d.upperShadowDatum.T ≫ N)) ≫ M)) ≫ d.ev

/-- Row G5: `syllepsis d.dual A` ([G5]: the syllepsis; [G6]'s `λ_` is the splice's), whiskered into the word (factors 2..3). -/
noncomputable def hsRDHandStep5 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRDHand4 d M N P ≅ hsRDHand5 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (syllepsis d.dual A) _ ≪≫ λ_ _)))

/-- The dictionary before block D' (`hsRDHand0 = hsRCHand17`): the end dictionary of block C' (`hsRCDict17`) regenerated. -/
noncomputable def hsRDDict0 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRDHand0 d M N P ≅ hsRDWord0 d M N P :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (d.evDual) (whiskerRightIso ((tensorLeftComp d.dual P (d.upperShadowDatum.T ≫ N)).symm) ((braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (𝟙 d.dual ⊗ₘ P)) (whiskerRightIso ((tensorLeftComp d.dual d.upperShadowDatum.T N).symm) ((braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (𝟙 d.dual ⊗ₘ P)) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 d.dual)) (pentRTStar d))) ((𝟙 d.dual ⊗ₘ N) ≫ (braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (braid d.dual A)) (whiskerRightIso (Iso.refl (𝟙 (A ⊗ d.dual))) ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev) ≪≫ λ_ _) ≪⊗≫ Iso.refl _

/-- The dictionary from the hand word after row G4 (`hsRDHand4`) to the engine word `hsRDWord1` (bookkeeping only). -/
noncomputable def hsRDDict4 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRDHand4 d M N P ≅ hsRDWord1 d M N P :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (d.evDual) (whiskerRightIso ((tensorLeftComp d.dual (P ≫ (d.upperShadowDatum.T ≫ N)) M).symm) ((braid d.dual A) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual) (whiskerRightIso ((tensorLeftComp d.dual P (d.upperShadowDatum.T ≫ N)).symm) ((𝟙 d.dual ⊗ₘ M) ≫ (braid d.dual A) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (𝟙 d.dual ⊗ₘ P)) (whiskerRightIso ((tensorLeftComp d.dual d.upperShadowDatum.T N).symm) ((𝟙 d.dual ⊗ₘ M) ≫ (braid d.dual A) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (𝟙 d.dual ⊗ₘ P)) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 d.dual)) (pentRTStar d))) ((𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ M) ≫ (braid d.dual A) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫ Iso.refl _

/-- The dictionary from the hand word after row G5 (`hsRDHand5`) to the engine word `hsRDWord2` (bookkeeping only). -/
noncomputable def hsRDDict5 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRDHand5 d M N P ≅ hsRDWord2 d M N P :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (d.evDual) (whiskerRightIso ((tensorLeftComp d.dual (P ≫ (d.upperShadowDatum.T ≫ N)) M).symm) (d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual) (whiskerRightIso ((tensorLeftComp d.dual P (d.upperShadowDatum.T ≫ N)).symm) ((𝟙 d.dual ⊗ₘ M) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (𝟙 d.dual ⊗ₘ P)) (whiskerRightIso ((tensorLeftComp d.dual d.upperShadowDatum.T N).symm) ((𝟙 d.dual ⊗ₘ M) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (𝟙 d.dual ⊗ₘ P)) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 d.dual)) (pentRTStar d))) ((𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev)) ≪⊗≫ Iso.refl _

/-- Rows D', [G2], [G3], [G4] (`rcrBetaPre`: the merged box `P ⊙ T' ⊙ N` across `b'`; the unit slot dropped; the boxes merged with `M` (`tensorRightComp`); the merged box back across `b'`, `(braidNat (𝟙 A*) ((P ⊙ T' ⊙ N) ⊙ M))⁻¹`) read as the engine's box `M` across `bp` (`Word.transport`, `hsRDStep1`). Proof (the mirror of the left's `hsL_D3`): the pseudonaturality of `b` at `(U_{A*}, f ⊙ g)` is the composite of its pseudonaturalities at `f` and at `g` (`braidNat` and `mapComp` of the braiding's strong transformation, `tensorLeftComp`/`tensorRightComp` on the boxes), so `β_f ; merge ; β_{f ⊙ g}⁻¹ = β_g⁻¹` on `M`, which is the engine's transport of `M` across `bp`; the dictionaries split `U ⊗ (P ⊙ T' ⊙ N)` into the events and read `T'` as `T*_A` on both sides. -/
theorem hsR_DG4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRDHandStep1 d M N P ≪≫ hsRDHandStep2 d M N P ≪≫ hsRDHandStep3 d M N P ≪≫ hsRDHandStep4 d M N P).hom ≫ (hsRDDict4 d M N P).hom =
      (hsRDDict0 d M N P).hom ≫ (hsRDStep1 d M N P).hom := by
  have e1 : hsRDHandStep1 d M N P = whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (braidNat (𝟙 d.dual) (P ≫ (d.upperShadowDatum.T ≫ N))) _ ≪≫ ((α_ _ _ _).symm).symm)) := rfl
  have e3 : hsRDHandStep3 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tensorRightComp (P ≫ (d.upperShadowDatum.T ≫ N)) M d.dual) _))) := rfl
  have e4 : hsRDHandStep4 d M N P = whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((braidNat (𝟙 d.dual) ((P ≫ (d.upperShadowDatum.T ≫ N)) ≫ M)).symm) _ ≪≫ ((α_ _ _ _).symm).symm)) := rfl
  have h1 : hsRDAux1 d M N P = braidNat (𝟙 d.dual) M := rfl
  calc _ = (⊗𝟙 : hsRDHand0 d M N P ≅ d.evDual ≫ ((((𝟙 d.dual ⊗ₘ (P ≫ (d.upperShadowDatum.T ≫ N))) ≫ braid d.dual A) ≫ (M ⊗ₘ 𝟙 d.dual)) ≫ (braid A d.dual ≫ d.ev))).hom ≫
          d.evDual ◁ (hsRGenMergeL d.dual A (P ≫ (d.upperShadowDatum.T ≫ N)) M (hsRDSplit d N P) ▷ (braid A d.dual ≫ d.ev)) ≫
          (⊗𝟙 : d.evDual ≫ ((((𝟙 d.dual ⊗ₘ P) ≫ ((𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N))) ≫ ((𝟙 d.dual ⊗ₘ M) ≫ braid d.dual A)) ≫ (braid A d.dual ≫ d.ev)) ≅ hsRDWord1 d M N P).hom := by
        simp only [e1, hsRDHandStep2, e3, e4, hsRDDict4, hsRGenMergeL, hsRDSplit]
        try dsimp only [upperShadowDatum_dual, upperShadowDatum_coev, upperShadowDatum_ev]
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
        bicategory
    _ = (⊗𝟙 : hsRDHand0 d M N P ≅ d.evDual ≫ ((((𝟙 d.dual ⊗ₘ (P ≫ (d.upperShadowDatum.T ≫ N))) ≫ braid d.dual A) ≫ (M ⊗ₘ 𝟙 d.dual)) ≫ (braid A d.dual ≫ d.ev))).hom ≫
          d.evDual ◁ (hsRGenMergeR d.dual A (P ≫ (d.upperShadowDatum.T ≫ N)) M (hsRDSplit d N P) ▷ (braid A d.dual ≫ d.ev)) ≫
          (⊗𝟙 : d.evDual ≫ ((((𝟙 d.dual ⊗ₘ P) ≫ ((𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N))) ≫ ((𝟙 d.dual ⊗ₘ M) ≫ braid d.dual A)) ≫ (braid A d.dual ≫ d.ev)) ≅ hsRDWord1 d M N P).hom := by
        rw [hsRGen_mergeBox_exchange]
    _ = _ := by
        simp only [hsRDDict0, hsRDStep1, h1, hsRGenMergeR, hsRDSplit]
        try dsimp only [upperShadowDatum_dual, upperShadowDatum_coev, upperShadowDatum_ev]
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
        bicategory

/-- Row [G5] (the syllepsis `ν_{A*,A} : b' ⊙ b ≅ 𝟙`; [G6]'s `λ_` is the splice's) read as the engine's syllepsis cancellation `bp ⊙ b ≅ 𝟙` (NU, `hsRDStep2`): the same cell under the same whiskers; the dictionaries act on the prefix only. -/
theorem hsR_DG5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRDHandStep5 d M N P).hom ≫ (hsRDDict5 d M N P).hom =
      (hsRDDict4 d M N P).hom ≫ (hsRDStep2 d M N P).hom := by
  have h2 : (hsRDAux2 d M N P).hom = (ρ_ (braid d.dual A ≫ braid A d.dual)).inv ≫ (λ_ ((braid d.dual A ≫ braid A d.dual) ≫ 𝟙 (d.dual ⊗ A))).inv := by
    rw [show hsRDAux2 d M N P = (Cell.symm (Cell.trans (Cell.idComp (Word.comp (Word.comp (Word.braid (Obj.atom d.dual) (Obj.atom A)) (Word.braid (Obj.atom A) (Obj.atom d.dual))) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Cell.compId (Word.comp (Word.braid (Obj.atom d.dual) (Obj.atom A)) (Word.braid (Obj.atom A) (Obj.atom d.dual)))))).eval from rebr_eq_cell _ _]
    rfl
  have h3 : (hsRDAux3 d M N P).hom = (λ_ (𝟙 (d.dual ⊗ A) ≫ 𝟙 (d.dual ⊗ A))).hom ≫ (λ_ (𝟙 (d.dual ⊗ A))).hom := by
    rw [show hsRDAux3 d M N P = (Cell.trans (Cell.idComp (Word.comp (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Cell.idComp (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))).eval from rebr_eq_cell _ _]
    rfl
  calc _ = (𝟙 _ ⊗≫ (d.evDual ◁ ((𝟙 d.dual ⊗ₘ ((P ≫ (d.upperShadowDatum.T ≫ N)) ≫ M)) ◁ ((syllepsis d.dual A).hom ▷ d.ev) ≫ ((tensorLeftComp d.dual (P ≫ (d.upperShadowDatum.T ≫ N)) M).inv ≫ hsRDSplit d N P ▷ (𝟙 d.dual ⊗ₘ M)) ▷ (𝟙 (d.dual ⊗ A) ≫ d.ev))) ⊗≫ 𝟙 _ :
            hsRDHand4 d M N P ⟶ hsRDWord2 d M N P) := by
        simp only [hsRDHandStep5, hsRDDict5, hsRDSplit, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
        bicategory
    _ = (𝟙 _ ⊗≫ (d.evDual ◁ (((tensorLeftComp d.dual (P ≫ (d.upperShadowDatum.T ≫ N)) M).inv ≫ hsRDSplit d N P ▷ (𝟙 d.dual ⊗ₘ M)) ▷ ((braid d.dual A ≫ braid A d.dual) ≫ d.ev) ≫ (((𝟙 d.dual ⊗ₘ P) ≫ ((𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ M)) ◁ ((syllepsis d.dual A).hom ▷ d.ev))) ⊗≫ 𝟙 _) := by
        rw [whisker_exchange]
    _ = _ := by
        simp only [hsRDDict4, hsRDStep2, hsRDSplit, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id, h2, h3]
        bicategory

/-- Block D' and [G2]-[G6] as a whole through the dictionaries at both ends. -/
theorem hsR_D (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRDHandStep1 d M N P ≪≫ hsRDHandStep2 d M N P ≪≫ hsRDHandStep3 d M N P ≪≫ hsRDHandStep4 d M N P ≪≫ hsRDHandStep5 d M N P).hom ≫ (hsRDDict5 d M N P).hom =
      (hsRDDict0 d M N P).hom ≫ (hsRD d M N P).hom := by
  have h4 := hsR_DG4 d M N P
  have h5 := hsR_DG5 d M N P
  simp only [Iso.trans_hom, Category.assoc] at h4 h5 ⊢
  simp only [hsRD, Iso.trans_hom, Category.assoc]
  rw [h5, reassoc_of% h4]

end

end TwoDualizableData

end Cattrace
