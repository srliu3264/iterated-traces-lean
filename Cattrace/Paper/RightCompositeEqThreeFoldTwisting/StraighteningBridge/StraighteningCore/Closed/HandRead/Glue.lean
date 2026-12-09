import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Assembly
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.Boundaries
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Paper.ShadowTriangleRotation

/-!
# `lem_right_composite_closed_core`, part: the hand glue (`rcrHand ≫ pentREshT ≫ gamma2SlotROpen d.TStar` read as the engine program)

The right twin of `…LeftComposite….StraighteningCore.Closed.HandRead.Glue`. The block-by-block identity `rcrHand ≫ (pentREshT).hom ≫
(gamma2SlotROpen d.TStar).hom = (hsRAssemblyStart).hom ≫ (57 hand cells).hom` is the landed `hsR_assembly` (`HandRead.Assembly`); the
start conversion `hsRAssemblyStart` is a pure re-bracketing of `openFrameR (𝟙 X)` into the hand's flat word `hsRAHand0` (the slot `𝟙 X`
stays in the hand words; its removal is the hand's own rows B3', B4'), and the end word `hsREHand8` is `gamma2SlotRS2Word0 d M N P d.TStar`
by `rfl`. With the rungs `hsR_A`-`hsR_E` and the dictionary joints, `rcrHand_read'` reads the hand side as the engine program
`hsRA ≪≫ hsRB ≪≫ hsRC ≪≫ hsRD ≪≫ hsRE` between `hsRADict0` and `hsREDict8⁻¹`; `rcrHand_read` is the same with the end boundary in the
form `rcrEshSplit ≫ rcrInsertOpenTStar ≫ rcrInsertOpenT` of `Closed.Boundaries` (`rcr_end_boundary`).

The joints: A/B (`hsRBDict0 = hsRADict23`) and C/D (`hsRDDict0 = hsRCDict17`) are `rfl` (identical bodies; the A/B bookkeeping cells
`hsRARebr23`, `hsRBRebr0` are the same `rebr`); D/E (`hsREDict0`, the four bookkeeping rows E2-E5 forwards, against `hsRDDict5`, the
same four cells `⊗≫`-glued) is a coherence identity. B/C is not: `hsRBDict4 = (B4')⁻¹ ≫ (B3')⁻¹ ≫ hsRBDict2` carries the hand's unit-slot
rows B3' (`(blockUnitMerge C*_2 (𝟙 X))⁻¹`, the tensorator at the unit) and B4' (`lunitNat (𝟙 X)`, `L_{(U_X)}`), while `hsRCDict0`
carries the bare slot through the same five dictionary cells and removes it by `λ_` at the end. The two unit-input laws (`lunitNat_id`:
`L_{(U_X)}` is the unit swap of `U_I ⊗ U_X` past `L_X` through `ι_{I,X}`; `rightUnitor_inv_mapId_blockUnitMerge_id`: the merge with
`U_X` is `ι_{I,X}` and `ρ_`) make rows `(B4')⁻¹ ; (B3')⁻¹` the removal of `𝟙 X` by `λ_` (`unitSwap_inv_remove`: the two `ι`-cells cancel,
the rest is coherence; `hsRB_unitSlot_law`), and the removal passes the dictionary's prefix conversion `hsRBPreIso` by the interchange
law (`hsRBDict2_eq` factors `hsRBDict2` through it; `hsRCDict0_hom_eq_hsRBDict4`). The glue is `sorry`-free; `rcrHand_read'` inherits
`sorryAx` through the rungs and the dictionary cells only (`rebr`, node `lem_3_fold_braid_compat_assoc_bookkeeping`, and the Support
modules' sources).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Plain
variable {B : Type u} [Bicategory.{w, v} B]

/-- The unit swap of an identity-isomorphic box `e` past `g` (`unitSwapIso ι (Iso.refl _) g`, the shape of `lunitNat (𝟙 X)`), read
backwards, followed by the removal of `e` through `ι` on the factor before (`W ◁ ι ≫ ρ_`, the shape of `(blockUnitMerge f (𝟙 X)).hom`),
is the removal of the identity `𝟙 c` after `g` by `λ_`: the two `ι`-cells cancel and the rest is coherence. -/
theorem unitSwap_inv_remove {a b c z : B} (W : a ⟶ b) {e : b ⟶ b} (ι : e ≅ 𝟙 b) (g : b ⟶ c) (S : c ⟶ z) :
    W ◁ ((α_ g (𝟙 c) S).inv ≫ (unitSwapIso ι (Iso.refl (𝟙 c)) g).inv ▷ S ≫ (α_ e g S).hom) ≫
      ((α_ W e (g ≫ S)).inv ≫ (W ◁ ι.hom ≫ (ρ_ W).hom) ▷ (g ≫ S)) =
    W ◁ (g ◁ (λ_ S).hom) := by
  simp only [unitSwapIso_inv, Iso.refl_hom, whiskerLeft_id, Category.id_comp, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  have h1 : W ◁ ((ι.inv ▷ g) ▷ S) ≫ W ◁ (α_ e g S).hom ≫ (α_ W e (g ≫ S)).inv ≫ (W ◁ ι.hom) ▷ (g ≫ S) =
      W ◁ ((ι.inv ▷ g) ▷ S) ≫ W ◁ ((ι.hom ▷ g) ▷ S) ≫ W ◁ (α_ (𝟙 b) g S).hom ≫ (α_ W (𝟙 b) (g ≫ S)).inv := by
    bicategory
  rw [reassoc_of% h1]
  slice_lhs 4 5 => rw [← whiskerLeft_comp, ← comp_whiskerRight, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
    id_whiskerRight, whiskerLeft_id]
  bicategory

end Plain

section Mon
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- `blockUnitMerge f (𝟙 Y) = (f ⊗ U_Y) ◁ ι_{X',Y} ; r_{f ⊗ U_Y}` (`rightUnitor_inv_mapId_blockUnitMerge_id` solved for the merge). -/
theorem blockUnitMerge_id_right_hom {X X' Y : B} (f : X ⟶ X') :
    (blockUnitMerge f (𝟙 Y)).hom = (f ⊗ₘ 𝟙 Y) ◁ ((tensorFun B).mapId (X', Y)).hom ≫ (ρ_ (f ⊗ₘ 𝟙 Y)).hom := by
  have h := rightUnitor_inv_mapId_blockUnitMerge_id (Y := Y) f
  rw [← cancel_epi ((ρ_ (f ⊗ₘ 𝟙 Y)).inv ≫ (f ⊗ₘ 𝟙 Y) ◁ ((tensorFun B).mapId (X', Y)).inv), Category.assoc, h]
  simp only [Category.assoc]
  rw [← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]

end Mon

end Cattrace.MonoidalBicategory

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

/-- The dictionary joint A/B: `hsRBDict0` and `hsRADict23` are the same cell (their bookkeeping cells `hsRBRebr0`, `hsRARebr23` are the
same `rebr`) on the same words `hsRAHand23 = hsRBHand0`, `hsRAWord15 = hsRBWord0`. -/
theorem hsRBDict0_eq_hsRADict23 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRBDict0 d M N P = hsRADict23 d M N P := rfl

/-- The dictionary joint C/D: `hsRDDict0` and `hsRCDict17` are the same cell on the same words. -/
theorem hsRDDict0_eq_hsRCDict17 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRDDict0 d M N P = hsRCDict17 d M N P := rfl

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 10000 in
/-- The dictionary joint D/E: `hsREDict0` (rows E2-E5 forwards, then the identity) is `hsRDDict5` (the same four cells, `⊗≫`-glued): a
coherence identity. -/
theorem hsREDict0_hom_eq_hsRDDict5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsREDict0 d M N P).hom = (hsRDDict5 d M N P).hom := by
  delta hsREDict0 hsRDDict5 hsREHandStep1 hsREHandStep2 hsREHandStep3 hsREHandStep4 hsREDict4
  delta Iso.trans Iso.symm Iso.refl whiskerLeftIso whiskerRightIso bicategoricalIsoComp bicategoricalComp
  dsimp only
  bicategory

/-- **The unit-slot law of rows B3', B4'**: `(B4')⁻¹ ; (B3')⁻¹` (`lunitNat (𝟙 X)` backwards, then `blockUnitMerge C*_2 (𝟙 X)`) is the removal
of the bare slot `𝟙 X` after `L_X` by `λ_` (`unitSwap_inv_remove` at `ι = ι_{I,X}`, through `lunitNat_id` and
`blockUnitMerge_id_right_hom`). -/
theorem hsRB_unitSlot_law (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRBHandStep4 d M N P).inv ≫ (hsRBHandStep3 d M N P).inv =
      (whiskerLeft _ (whiskerLeft _ (whiskerLeft _ (whiskerLeft _ (whiskerLeft _ (whiskerLeft _ (whiskerLeft _ (whiskerLeft _ (whiskerLeft _ (whiskerLeft _ (λ_ _).hom))))))))) : hsRBHand4 d M N P ⟶ hsRBHand2 d M N P) := by
  delta hsRBHandStep3 hsRBHandStep4
  rw [lunitNat_id]
  delta Iso.trans Iso.symm whiskerLeftIso whiskerRightIso
  dsimp only
  rw [blockUnitMerge_id_right_hom]
  dsimp only [upperShadowDatum_ev, upperShadowDatum_coev, upperShadowDatum_dual]
  simp only [← whiskerLeft_comp, Category.assoc]
  erw [unitSwap_inv_remove]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 10000 in
/-- The dictionary joint B/C: `hsRCDict0` (the five dictionary cells with the bare slot carried, then `λ_`) is `hsRBDict4` (rows B4', B3'
backwards, then `hsRBDict2`): `hsRBDict2` factors through the prefix conversion `hsRBPreIso` (`hsRBDict2_eq`), so does `hsRCDict0`
(coherence), the slot removal passes the prefix conversion by the interchange law, and rows `(B4')⁻¹ ; (B3')⁻¹` are the slot removal
(`hsRB_unitSlot_law`). -/
theorem hsRCDict0_hom_eq_hsRBDict4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRCDict0 d M N P).hom = (hsRBDict4 d M N P).hom := by
  have H := hsRB_unitSlot_law d M N P
  have F : (hsRCDict0 d M N P).hom =
      ((whiskerLeft _ (whiskerLeft _ (whiskerLeft _ (whiskerLeft _ (whiskerLeft _ (whiskerLeft _ (whiskerLeft _ (whiskerLeft _ (whiskerLeft _ (whiskerLeft _ (λ_ _).hom))))))))) : hsRBHand4 d M N P ⟶ hsRBHand2 d M N P) ≫ (hsRBGlueH2 d M N P).hom ≫
          hsRBPre d M N P ◁ (hsRGenAbsorbW1 A d.dual A d.dual d.coevDual ◁ (λ_ (hsRBSuf d M N P)).inv)) ≫
        (hsRBPreIso d M N P).hom ▷ (hsRGenAbsorbW1 A d.dual A d.dual d.coevDual ≫ 𝟙 (A ⊗ d.dual) ≫ hsRBSuf d M N P) ≫
        hsRBPreE d M N P ◁ (hsRGenAbsorbW1 A d.dual A d.dual d.coevDual ◁ (λ_ (hsRBSuf d M N P)).hom) ≫ (hsRBGlueE3 d M N P).hom := by
    delta hsRCDict0 hsRBGlueH2 hsRBPreIso hsRBGlueE3
    delta Iso.trans Iso.symm Iso.refl whiskerLeftIso whiskerRightIso bicategoricalIsoComp bicategoricalComp
    dsimp only
    bicategory
  have D4 : (hsRBDict4 d M N P).hom = (hsRBHandStep4 d M N P).inv ≫ (hsRBHandStep3 d M N P).inv ≫ (hsRBDict2 d M N P).hom := by
    simp only [hsRBDict4, hsRBDict3, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [F, D4, reassoc_of% H, hsRBDict2_eq, Iso.trans_hom, Iso.trans_hom, whiskerRightIso_hom]
  simp only [Category.assoc]
  slice_lhs 3 4 => rw [whisker_exchange]
  slice_lhs 4 5 => rw [← whiskerLeft_comp, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, whiskerLeft_id]
  simp only [Category.id_comp, Category.assoc]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 10000 in
/-- **The hand side of the right closed core, read as the engine program** (the frozen core's form): `rcrHand` followed by `pentREshT`
and `gamma2SlotROpen d.TStar` is the re-bracketing `hsRAssemblyStart` of the frame `openFrameR (𝟙 X)` into the hand's flat word, the start
dictionary `hsRADict0`, the engine program `P_H' = hsRA ≪≫ hsRB ≪≫ hsRC ≪≫ hsRD ≪≫ hsRE` (the 57 hand cells read through the rungs
`hsR_A`-`hsR_E`, the dictionaries cancelling at the phase joints) and the end dictionary `hsREDict8⁻¹` (an identity:
`hsREHand8 = hsREWord4 = gamma2SlotRS2Word0 d M N P d.TStar`). -/
theorem rcrHand_read' (d : TwoDualizableData A) (M N P : A ⟶ A) :
    rcrHand d M N P ≫ (pentREshT d M N P).hom ≫ (gamma2SlotROpen d M N P d.TStar).hom =
      (hsRAssemblyStart d M N P).hom ≫ (hsRADict0 d M N P).hom ≫
        (hsRA d M N P ≪≫ hsRB d M N P ≪≫ hsRC d M N P ≪≫ hsRD d M N P ≪≫ hsRE d M N P).hom ≫ (hsREDict8 d M N P).inv := by
  rw [← hsR_assembly]
  have hA := hsR_A d M N P
  have hB := hsR_B d M N P
  have hC := hsR_C d M N P
  have hD := hsR_D d M N P
  have hE := hsR_E d M N P
  simp only [Iso.trans_hom, Category.assoc] at hA hB hC hD hE ⊢
  rw [← reassoc_of% hA, ← hsRBDict0_eq_hsRADict23, ← reassoc_of% hB, ← hsRCDict0_hom_eq_hsRBDict4, ← reassoc_of% hC,
    ← hsRDDict0_eq_hsRCDict17, ← reassoc_of% hD, ← hsREDict0_hom_eq_hsRDDict5, ← reassoc_of% hE, Iso.hom_inv_id, Category.comp_id]

/-- `rcrHand_read'` with the end boundary in the form of `Closed.Boundaries` (`rcr_end_boundary`). -/
theorem rcrHand_read (d : TwoDualizableData A) (M N P : A ⟶ A) :
    rcrHand d M N P ≫ (rcrEshSplit d M N P).hom ≫ rcrInsertOpenTStar d M N P ≫ rcrInsertOpenT d M N P =
      (hsRAssemblyStart d M N P).hom ≫ (hsRADict0 d M N P).hom ≫
        (hsRA d M N P ≪≫ hsRB d M N P ≪≫ hsRC d M N P ≪≫ hsRD d M N P ≪≫ hsRE d M N P).hom ≫ (hsREDict8 d M N P).inv := by
  rw [← rcr_end_boundary]
  exact rcrHand_read' d M N P

end

end TwoDualizableData

end Cattrace
