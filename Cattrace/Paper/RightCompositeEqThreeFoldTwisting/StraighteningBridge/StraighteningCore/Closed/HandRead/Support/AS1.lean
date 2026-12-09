import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.A.Defs
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.AS2
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.ASrc

/-!
# Rows s1a, s1b of the right block A' (`lem_right_composite_closed_core`, part HandRead.Support.AS1)

The rung `hsR_As1` from the generic `hsRGen_srcPair` (Support.ASrc): the frame has no prefix; its suffix `hsRAs1S0` (the boxes
`(U ⊗ N) ⊗ (U ⊗ P)`, the associator, the cyclic shift and the sink) is converted by the boxes' K-pieces `hsRAs1Kp` (`blockUnitMerge⁻¹`,
`k12°`, `k8°`, which move the associator in front, where the generic lemma borrows it) and the sink pieces `hsRAs1Suf` (`hsRAs2SufIso`);
`hsRADict2` and `hsRADict4` factor through it and the generic dictionaries (`hsRAs1Dict2_eq`, `hsRAs1Dict4_eq`); the hand steps whiskered
into the word are the generic hand cell in the frame (`hsRAs1_hand`), the engine steps the generic steps (`hsRAs1_eng`, with `hsRAAux1`
the generic `rebr` by `rfl`); the rung is `hsRGen_rung_of_sufFrame` (three interchanges) around the generic lemma. G4 worker, gen_s1.py.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section Frame

variable {B : Type u} [Bicategory.{w, v} B]

/-- A rung from its core in a frame with no prefix and a suffix conversion that moves a 1-cell `a` (the borrowed associator) to its front:
the hand cell `θ` whiskered by the suffix `S0`, the dictionary after `D1 ▷ S0 ≫ H1' ◁ kp ≫ H1' ◁ (a ◁ suf)`, the dictionary before
`H0 ◁ kp ≫ a⁻¹ ≫ D0 ▷ S1 ≫ W0 ◁ suf`, the engine cell `σ` whiskered by `S1'`, the regrouping `g`; the core `G` has `θ`, `D1`, `g`
whiskered by `a`. Three interchanges. -/
theorem hsRGen_rung_of_sufFrame {I X Y J : B} {H0 H1 H1' : I ⟶ X} {a : X ⟶ Y} {S0 : X ⟶ J} {S1 S1' : Y ⟶ J} {W0 W2 : I ⟶ Y}
    (kp : S0 ≅ a ≫ S1) (suf : S1 ≅ S1') (θ : H0 ⟶ H1) (D1 : H1 ≅ H1') (g : H1' ≫ a ≅ W2) (D0 : H0 ≫ a ≅ W0) (σ : W0 ⟶ W2)
    (G : θ ▷ a ≫ D1.hom ▷ a ≫ g.hom = D0.hom ≫ σ) :
    θ ▷ S0 ≫ D1.hom ▷ S0 ≫ H1' ◁ kp.hom ≫ H1' ◁ (a ◁ suf.hom) =
      H0 ◁ kp.hom ≫ (α_ H0 a S1).inv ≫ D0.hom ▷ S1 ≫ W0 ◁ suf.hom ≫ σ ▷ S1' ≫ g.inv ▷ S1' ≫ (α_ H1' a S1').hom := by
  have G' : θ ▷ a ≫ D1.hom ▷ a = (D0.hom ≫ σ) ≫ g.inv := (Iso.eq_comp_inv _).mpr (by rw [Category.assoc]; exact G)
  calc θ ▷ S0 ≫ D1.hom ▷ S0 ≫ H1' ◁ kp.hom ≫ H1' ◁ (a ◁ suf.hom)
      = (θ ≫ D1.hom) ▷ S0 ≫ H1' ◁ kp.hom ≫ H1' ◁ (a ◁ suf.hom) := by rw [comp_whiskerRight, Category.assoc]
    _ = H0 ◁ kp.hom ≫ (θ ≫ D1.hom) ▷ (a ≫ S1) ≫ H1' ◁ (a ◁ suf.hom) := by rw [← whisker_exchange_assoc]
    _ = H0 ◁ kp.hom ≫ (α_ H0 a S1).inv ≫ (θ ▷ a ≫ D1.hom ▷ a) ▷ S1 ≫ (α_ H1' a S1).hom ≫ H1' ◁ (a ◁ suf.hom) := by
        rw [whiskerRight_comp, comp_whiskerRight]; simp only [Category.assoc]
    _ = H0 ◁ kp.hom ≫ (α_ H0 a S1).inv ≫ ((D0.hom ≫ σ) ≫ g.inv) ▷ S1 ≫ (H1' ≫ a) ◁ suf.hom ≫ (α_ H1' a S1').hom := by
        rw [G', associator_naturality_right]
    _ = _ := by
        simp only [comp_whiskerRight, Category.assoc]
        rw [← whisker_exchange_assoc g.inv suf.hom, ← whisker_exchange_assoc σ suf.hom]

end Frame

namespace TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

/-! #### The landed wrappers and steps are the generic ones -/

/-- `(k5°)⁻¹` of the upper datum is `R•`'s naturality at `E*`, inverted. -/
theorem hsRK5_gen (d : TwoDualizableData A) : hsRK5 d = (runitInvNatIso d.evDual).symm := rfl
/-- `(k6°)⁻¹` of the upper datum is the generic `(assocNat U U E*)⁻¹ ; tensorIdLeft ▷ a`, inverted. -/
theorem hsRK6_gen (d : TwoDualizableData A) :
    hsRK6 d = ((assocNat (𝟙 d.dual) (𝟙 A) d.evDual).symm ≪≫ whiskerRightIso (tensorIdLeft d.dual A d.evDual) (assoc d.dual A (d.dual ⊗ A))).symm := rfl
/-- Step 3's `rebr` is the generic one. -/
theorem hsRAAux1_gen (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRAAux1 d M N P = hsGenJumpAux1 d.dual A d.dual A d.evDual := rfl
/-- The hand step s1b in the atoms of `d`: `(braidNat E* E*)⁻¹` whiskered into the word (the whole row by `rfl`, so that the whiskers'
implicit 1-cells read `d.dual`, not `d.upperShadowDatum.dual`). -/
theorem hsRAHandStep4_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsRAHandStep4 d M N P =
      whiskerLeftIso (runitInv (unitObj B)) ((α_ (braid (unitObj B) (unitObj B)) (d.evDual ⊗ₘ d.evDual) _).symm ≪≫
        whiskerRightIso (braidNat d.evDual d.evDual).symm _ ≪≫ α_ _ _ _) := rfl

/-! #### The frame of rows s1a, s1b: no prefix; the suffix with the boxes, the associator, the cyclic shift and the sink -/

/-- The hand's suffix after the two sources: the boxes, the associator, the cyclic shift, the sink (`hsRAs2S0`). -/
abbrev hsRAs1S0 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((d.dual ⊗ A) ⊗ (d.dual ⊗ A)) ⟶ unitObj B :=
  ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ assoc d.dual A (d.dual ⊗ A) ≫ hsRAs2S0 d M N P
/-- The suffix after the borrowed associator: the engine's boxes `N`, `P`, then the cyclic shift and the sink. -/
abbrev hsRAs1S1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (d.dual ⊗ (A ⊗ (d.dual ⊗ A))) ⟶ unitObj B :=
  (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ hsRAs2S0 d M N P
/-- The engine's suffix: the boxes `N`, `P`, the cyclic shift event, `C2`, `M`, `b`, `E6`. -/
abbrev hsRAs1S1' (d : TwoDualizableData A) (M N P : A ⟶ A) : (d.dual ⊗ (A ⊗ (d.dual ⊗ A))) ⟶ unitObj B :=
  (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ hsRAs2SE0 d M N P

/-- The K-pieces of the dictionaries (`blockUnitMerge⁻¹` on the boxes, `k12°`, `k8°`): they move the associator to the front of the suffix. -/
def hsRAs1Kp (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRAs1S0 d M N P ≅ assoc d.dual A (d.dual ⊗ A) ≫ hsRAs1S1 d M N P :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (blockUnitMerge (𝟙 d.dual ⊗ₘ N) (𝟙 d.dual ⊗ₘ P)).symm (assoc d.dual A (d.dual ⊗ A) ≫ hsRAs2S0 d M N P) ≪⊗≫
    whiskerLeftIso ((𝟙 d.dual ⊗ₘ N) ⊗ₘ 𝟙 (d.dual ⊗ A)) (whiskerRightIso (hsRK12 d P) (hsRAs2S0 d M N P)) ≪⊗≫
    whiskerRightIso (hsRK8 d N) ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ hsRAs2S0 d M N P) ≪⊗≫ Iso.refl _
/-- The sink pieces under the boxes (`hsRAs2SufIso`). -/
def hsRAs1Suf (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRAs1S1 d M N P ≅ hsRAs1S1' d M N P :=
  whiskerLeftIso (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) (whiskerLeftIso (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) (hsRAs2SufIso d M N P))
/-- The hand word at checkpoint 2 as generic hand segment and suffix. -/
def hsRAs1GlueH2 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRAHand2 d M N P ≅ hsRGenSrcH0 d.dual A d.dual A d.evDual d.evDual ≫ hsRAs1S0 d M N P := Iso.refl _ ≪⊗≫ Iso.refl _
/-- The hand word at checkpoint 4 as generic hand segment and suffix. -/
def hsRAs1GlueH4 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRAHand4 d M N P ≅ hsRGenSrcH1 d.dual A d.dual A d.evDual d.evDual ≫ hsRAs1S0 d M N P := Iso.refl _ ≪⊗≫ Iso.refl _
/-- The engine word at checkpoint 0 as `E*` and the generic word, then the suffix. -/
def hsRAs1GlueE0 (d : TwoDualizableData A) (M N P : A ⟶ A) : (d.evDual ≫ hsGenJumpWord0 d.dual A d.dual A d.evDual) ≫ hsRAs1S1' d M N P ≅ hsRAWord0 d M N P := Iso.refl _ ≪⊗≫ Iso.refl _
/-- The engine word at checkpoint 3 as the engine's reading of the hand segment, the borrowed associator, the suffix. -/
def hsRAs1GlueE3 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRGenSrcH1' d.dual A d.dual A d.evDual d.evDual ≫ (assoc d.dual A (d.dual ⊗ A) ≫ hsRAs1S1' d M N P) ≅ hsRAWord3 d M N P := Iso.refl _ ≪⊗≫ Iso.refl _

/-! #### The two dictionaries through the frame -/

/-- `hsRADict2` through the frame: the K-pieces, the generic dictionary before s1a with the borrowed associator, the sink pieces. -/
theorem hsRAs1Dict2_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsRADict2 d M N P =
      hsRAs1GlueH2 d M N P ≪≫ whiskerLeftIso (hsRGenSrcH0 d.dual A d.dual A d.evDual d.evDual) (hsRAs1Kp d M N P) ≪≫ (α_ (hsRGenSrcH0 d.dual A d.dual A d.evDual d.evDual) (assoc d.dual A (d.dual ⊗ A)) (hsRAs1S1 d M N P)).symm ≪≫
        whiskerRightIso (hsRGenSrcDict0 d.dual A d.dual A d.evDual d.evDual) (hsRAs1S1 d M N P) ≪≫ whiskerLeftIso (d.evDual ≫ hsGenJumpWord0 d.dual A d.dual A d.evDual) (hsRAs1Suf d M N P) ≪≫ hsRAs1GlueE0 d M N P := by
  ext
  simp only [hsRADict2, hsRAs1GlueH2, hsRAs1GlueE0, hsRAs1Kp, hsRAs1Suf, hsRGenSrcDict0, hsGenJumpDict0, topInsertUnnest, hsRAs2SufIso, hsRASufIso2, hsRK5_gen, hsRK6_gen, hsRK8_gen, hsRK12_gen, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id]
  bicategory

/-- `hsRADict4` through the frame: the generic dictionary after s1b, the K-pieces, the sink pieces. -/
theorem hsRAs1Dict4_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsRADict4 d M N P =
      hsRAs1GlueH4 d M N P ≪≫ whiskerRightIso (hsRGenSrcDict1 d.dual A d.dual A d.evDual d.evDual) (hsRAs1S0 d M N P) ≪≫ whiskerLeftIso (hsRGenSrcH1' d.dual A d.dual A d.evDual d.evDual) (hsRAs1Kp d M N P) ≪≫
        whiskerLeftIso (hsRGenSrcH1' d.dual A d.dual A d.evDual d.evDual) (whiskerLeftIso (assoc d.dual A (d.dual ⊗ A)) (hsRAs1Suf d M N P)) ≪≫ hsRAs1GlueE3 d M N P := by
  ext
  simp only [hsRADict4, hsRAs1GlueH4, hsRAs1GlueE3, hsRAs1Kp, hsRAs1Suf, hsRGenSrcDict1, hsRAs2SufIso, hsRASufIso2, hsRK8_gen, hsRK12_gen, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id]
  bicategory

/-! #### The two halves -/

/-- The hand half: the hand steps s1a, s1b whiskered into the word are the generic hand cell in the frame. -/
theorem hsRAs1_hand (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep3 d M N P ≪≫ hsRAHandStep4 d M N P).hom ≫ (hsRAs1GlueH4 d M N P).hom =
      (hsRAs1GlueH2 d M N P).hom ≫ (hsRGenSrcHand d.dual A d.dual A d.evDual d.evDual).hom ▷ hsRAs1S0 d M N P := by
  simp only [hsRAHandStep3, hsRAHandStep4_eq, hsRGenSrcHand, hsRAs1GlueH2, hsRAs1GlueH4, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id]
  bicategory

/-- The engine half: steps 1–3 whiskered into the word are `E* ◁` the generic steps in the frame, with the regrouping. -/
theorem hsRAs1_eng (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAs1GlueE0 d M N P).hom ≫ (hsRAStep1 d M N P ≪≫ hsRAStep2 d M N P ≪≫ hsRAStep3 d M N P).hom =
      (d.evDual ◁ (hsGenJumpStep1 d.dual A d.dual A d.evDual ≪≫ hsGenJumpStep2 d.dual A d.dual A d.evDual ≪≫ hsGenJumpStep3 d.dual A d.dual A d.evDual).hom) ▷ hsRAs1S1' d M N P ≫ (hsRGenSrcGlue d.dual A d.dual A d.evDual d.evDual).inv ▷ hsRAs1S1' d M N P ≫ (α_ (hsRGenSrcH1' d.dual A d.dual A d.evDual d.evDual) (assoc d.dual A (d.dual ⊗ A)) (hsRAs1S1' d M N P)).hom ≫ (hsRAs1GlueE3 d M N P).hom := by
  simp only [hsRAStep1, hsRAStep2, hsRAStep3, hsRAAux1_gen, hsGenJumpStep1, hsGenJumpStep2, hsGenJumpStep3, hsRGenSrcGlue, hsRAs1GlueE0, hsRAs1GlueE3, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id]
  bicategory

end

end TwoDualizableData

end Cattrace
