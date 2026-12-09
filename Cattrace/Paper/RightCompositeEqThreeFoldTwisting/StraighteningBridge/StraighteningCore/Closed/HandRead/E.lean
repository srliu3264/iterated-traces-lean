import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Reduction.SlotCells
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.Bridges
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.CoherentDualPair
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Paper.ThreeFoldTwistingMap
import Cattrace.Paper.ThreeFoldTwistingGamma2SlotR.Stage2
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandStage.E
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.D

/-!
# Part H' (phase RE): the hand words of `pentREshT` and `gamma2SlotROpen d.TStar` and the cells whiskered into them

RIGHT_HAND.md §1.3 and §3 (the box splits, `pentRTStar`, the two insertions, the two openings), the dictionaries to `HandStage.E` and the reading lemmas `hsR_E*`; the last hand word is `gamma2SlotRS2Word0 d M N P d.TStar`.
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

/-- The hand word before E' (= `hsRDHand5` = `d.esh.obj ((P ≫ (T' ≫ N)) ≫ M)` written out; `eqToIso esh_obj` is `rfl`). -/
abbrev hsREHand0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ ((P ≫ (d.upperShadowDatum.T ≫ N)) ≫ M)) ≫ d.ev

/-- The hand word after row E2. -/
abbrev hsREHand1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (P ≫ (d.upperShadowDatum.T ≫ N))) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev

/-- Row E2: `(tensorLeftComp d.dual (P ≫ (d.upperShadowDatum.T ≫ N)) M).symm` (`pentREshT`: the first box split; E1 = `eqToIso esh_obj` is `rfl`), whiskered into the word (factor 1). -/
noncomputable def hsREHandStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsREHand0 d M N P ≅ hsREHand1 d M N P :=
  whiskerLeftIso _ ((whiskerRightIso ((tensorLeftComp d.dual (P ≫ (d.upperShadowDatum.T ≫ N)) M).symm) _ ≪≫ ((α_ _ _ _).symm).symm))

/-- The hand word after row E3. -/
abbrev hsREHand2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ (d.upperShadowDatum.T ≫ N)) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev

/-- Row E3: `(tensorLeftComp d.dual P (d.upperShadowDatum.T ≫ N)).symm` (the second box split), whiskered into the word (factor 1). -/
noncomputable def hsREHandStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsREHand1 d M N P ≅ hsREHand2 d M N P :=
  whiskerLeftIso _ ((whiskerRightIso ((tensorLeftComp d.dual P (d.upperShadowDatum.T ≫ N)).symm) _ ≪≫ ((α_ _ _ _).symm).symm))

/-- The hand word after row E4. -/
abbrev hsREHand3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.upperShadowDatum.T) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev

/-- Row E4: `(tensorLeftComp d.dual d.upperShadowDatum.T N).symm` (the third box split), whiskered into the word (factor 2). -/
noncomputable def hsREHandStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsREHand2 d M N P ≅ hsREHand3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso ((tensorLeftComp d.dual d.upperShadowDatum.T N).symm) _ ≪≫ ((α_ _ _ _).symm).symm)))

/-- The hand word after row E5. -/
abbrev hsREHand4 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev

/-- Row E5: `(tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 d.dual)) (pentRTStar d))` (the carried `T'` read as `T*_A`), whiskered into the word (factor 2). -/
noncomputable def hsREHandStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsREHand3 d M N P ≅ hsREHand4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 d.dual)) (pentRTStar d))) _)))

/-- The hand word after row E6. -/
abbrev hsREHand5 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev

/-- Row E6: `(ρ_ (𝟙 d.dual ⊗ₘ d.TStar)).symm ≪≫ whiskerLeftIso (𝟙 d.dual ⊗ₘ d.TStar) (twistTStarRemove d).symm` (`T*_A` inserted after the slot box, ρ-form), whiskered into the word (factor 2). -/
noncomputable def hsREHandStep5 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsREHand4 d M N P ≅ hsREHand5 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso ((ρ_ (𝟙 d.dual ⊗ₘ d.TStar)).symm ≪≫ whiskerLeftIso (𝟙 d.dual ⊗ₘ d.TStar) (twistTStarRemove d).symm) _ ≪≫ ((α_ _ _ _).symm).symm)))

/-- The hand word after row E7. -/
abbrev hsREHand6 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev

/-- Row E7: `(twistTRemove d).symm` (`T_A` inserted after `N`, λ-form), whiskered into the word (inserted before factor 5). -/
noncomputable def hsREHandStep6 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsREHand5 d M N P ≅ hsREHand6 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((twistTRemove d).symm) _))))))

/-- The hand word after row O1. -/
abbrev hsREHand7 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev

/-- Row O1: `tlComp₁₂ d.dual (α_ _ _ _ ≪≫ α_ _ _ _ : d.TStar ≅ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A))` (the first cell of `gamma2SlotROpen d.TStar`), whiskered into the word (factor 3). -/
noncomputable def hsREHandStep7 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsREHand6 d M N P ≅ hsREHand7 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual (α_ _ _ _ ≪≫ α_ _ _ _ : d.TStar ≅ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A))) _ ≪≫ ((α_ _ _ _).symm).symm))))

/-- The hand word after row O2. -/
abbrev hsREHand8 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev

/-- Row O2: `tlComp₁₂ d.dual (whiskerLeftIso (lunitInv A) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm : d.T ≅ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A) ≫ ((𝟙 A ⊗ₘ d.ev) ≫ runit A))` (the second cell of `gamma2SlotROpen d.TStar`), whiskered into the word (factor 6). -/
noncomputable def hsREHandStep8 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsREHand7 d M N P ≅ hsREHand8 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual (whiskerLeftIso (lunitInv A) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm : d.T ≅ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A) ≫ ((𝟙 A ⊗ₘ d.ev) ≫ runit A))) _ ≪≫ ((α_ _ _ _).symm).symm)))))))

/-- The dictionary after row E5 (the carried `T'` read as `T*_A`): the identity — the hand word is the engine word `hsREWord0` literally. -/
noncomputable def hsREDict4 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsREHand4 d M N P ≅ hsREWord0 d M N P :=
  Iso.refl _

/-- The dictionary after row E6: the identity (the hand word is `hsREWord1` literally). -/
noncomputable def hsREDict5 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsREHand5 d M N P ≅ hsREWord1 d M N P :=
  Iso.refl _

/-- The dictionary after row E7: the identity (the hand word is `hsREWord2` literally). -/
noncomputable def hsREDict6 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsREHand6 d M N P ≅ hsREWord2 d M N P :=
  Iso.refl _

/-- The dictionary after row O1: the identity (the hand word is `hsREWord3` literally). -/
noncomputable def hsREDict7 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsREHand7 d M N P ≅ hsREWord3 d M N P :=
  Iso.refl _

/-- The dictionary after row O2: the identity (the hand word is `hsREWord4` literally). -/
noncomputable def hsREDict8 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsREHand8 d M N P ≅ hsREWord4 d M N P :=
  Iso.refl _

/-- The dictionary before E' (`hsREHand0 = hsRDHand5 = d.esh.obj ((P ⊙ T' ⊙ N) ⊙ M)`): the bookkeeping rows E2-E5 forwards (the three box splits and `pentRTStar`), then the identity. -/
noncomputable def hsREDict0 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsREHand0 d M N P ≅ hsREWord0 d M N P :=
  hsREHandStep1 d M N P ≪≫ hsREHandStep2 d M N P ≪≫ hsREHandStep3 d M N P ≪≫ hsREHandStep4 d M N P ≪≫ hsREDict4 d M N P

/-- Rows E2-E5 (`pentREshT`'s three `(tensorLeftComp d.dual _ _)⁻¹` and `(tensorFun B).map₂Iso (Iso.prod (Iso.refl _) (pentRTStar d))`; E1 = `eqToIso esh_obj` is `rfl`): bookkeeping, no engine move (`hsREDict0` is these rows followed by the identity `hsREDict4`). -/
theorem hsR_EE5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsREHandStep1 d M N P ≪≫ hsREHandStep2 d M N P ≪≫ hsREHandStep3 d M N P ≪≫ hsREHandStep4 d M N P).hom ≫ (hsREDict4 d M N P).hom =
      (hsREDict0 d M N P).hom := by
  simp only [hsREDict0, Iso.trans_hom, Category.assoc]

/-- Row E6 (`(ρ_ (U ⊗ T*))⁻¹ ; (U ⊗ T*) ◁ twistTStarRemove⁻¹`: `Y_{T*}` inserted after the slot box) = the engine's `box_insert` of `TStar2` after `Tstar` (`hsREStep1`). Proof: the engine's cell is `(λ_ _)⁻¹ ; twistTStarRemove⁻¹ ▷ _` at the same place (the λ-form); the two forms of inserting an identity-isomorphic box between two factors agree by the triangle identity of the unitors with the associator (`bicategory`); the dictionaries are identities. -/
theorem hsR_EE6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsREHandStep5 d M N P).hom ≫ (hsREDict5 d M N P).hom =
      (hsREDict4 d M N P).hom ≫ (hsREStep1 d M N P).hom := by
  simp only [hsREHandStep5, hsREDict4, hsREDict5, hsREStep1, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- Row E7 (`(λ_ _)⁻¹ ; twistTRemove⁻¹ ▷ _`: `Y_T` inserted after `Y_N`) = the engine's `box_insert` of `Tn` after `N` (`hsREStep2`): the same cell (λ-form) under the same whiskers; the dictionaries are identities. -/
theorem hsR_EE7 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsREHandStep6 d M N P).hom ≫ (hsREDict6 d M N P).hom =
      (hsREDict5 d M N P).hom ≫ (hsREStep2 d M N P).hom := by
  simp only [hsREHandStep6, hsREDict5, hsREDict6, hsREStep2, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]

/-- Row O1 (the first cell of `gamma2SlotROpen d.TStar`: the inserted `Y_{T*}` unfolded into `Eb`, `Ca` by `tlComp₁₂`) = the engine's `box_open_top` of `TStar2` (`hsREStep3`): the same cell (`gamma2SlotROpen`'s text) under the same whiskers. -/
theorem hsR_EO1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsREHandStep7 d M N P).hom ≫ (hsREDict7 d M N P).hom =
      (hsREDict6 d M N P).hom ≫ (hsREStep3 d M N P).hom := by
  simp only [hsREHandStep7, hsREDict6, hsREDict7, hsREStep3, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]

/-- Row O2 (the second cell of `gamma2SlotROpen d.TStar`: `Y_T` unfolded into `Cc`, `Ed`) = the engine's `box_open_top` of `Tn` (`hsREStep4`): the same cell under the same whiskers. -/
theorem hsR_EO2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsREHandStep8 d M N P).hom ≫ (hsREDict8 d M N P).hom =
      (hsREDict7 d M N P).hom ≫ (hsREStep4 d M N P).hom := by
  simp only [hsREHandStep8, hsREDict7, hsREDict8, hsREStep4, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]

/-- E' as a whole (with the two opening cells): `pentREshT ≫ gamma2SlotROpen d.TStar` equals the engine program `hsRE` through the dictionaries at both ends; the last word is `gamma2SlotRS2Word0 d M N P d.TStar` (`hsREWord4_eq_gamma2SlotRS2Word0`). -/
theorem hsR_E (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsREHandStep1 d M N P ≪≫ hsREHandStep2 d M N P ≪≫ hsREHandStep3 d M N P ≪≫ hsREHandStep4 d M N P ≪≫ hsREHandStep5 d M N P ≪≫ hsREHandStep6 d M N P ≪≫ hsREHandStep7 d M N P ≪≫ hsREHandStep8 d M N P).hom ≫ (hsREDict8 d M N P).hom =
      (hsREDict0 d M N P).hom ≫ (hsRE d M N P).hom := by
  have h5 := hsR_EE5 d M N P
  simp only [Iso.trans_hom, Category.assoc] at h5 ⊢
  simp only [hsRE, Iso.trans_hom, Category.assoc]
  rw [hsR_EO2, reassoc_of% (hsR_EO1 d M N P), reassoc_of% (hsR_EE7 d M N P), reassoc_of% (hsR_EE6 d M N P), reassoc_of% h5]

end

end TwoDualizableData

end Cattrace
