import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.GenericLemmas
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningHeart.C5Move
import Cattrace.Bicategory.Monoidal.BraidingUnitNaturality
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper

/-!
# The two sources across the unit braiding (`lem_right_composite_closed_core`, part HandRead.Support.ASrc)

The generic lemma behind the right block A''s rows s1a, s1b (`hsR_As1`): the hand's `R•_I ⊙ (T ⊗ S)` with the unit braiding `b_{I,I}`
inserted after `R•_I` (`braidUnitRunitInvIso⁻¹`) and the two sources taken across it (`(braidNat S T)⁻¹`), read through the dictionaries
(`blockUnitMerge⁻¹`, `R•`'s naturality at `T`; `unitBlockMerge⁻¹`, `L•_I = R•_I`, `L•`'s naturality at `T`, the unit of `a`) as `T` followed
by the engine's jump of `S` under the strand `W₁ ⊗ W₂` (`hsGen_jumpTopSource`: `jumpUnderTop`, `jumpUnderStrand`, the hexagon merge).
Proof: `braidNat S T` splits at `S = U ⊙ S`, `T = T ⊙ U` into `braidNat U T` and `braidNat S U` with the two merges as tensorators
(`braidNat_split`); the unit core is (U1) `runitInv_iso_lunitInv_braidUnit_natural` at `T` with (U2) `lunitInvIsoRunitInv_comp_braidUnitInv`
(`hsRGenSrc_mI`: `m_I = (R• ◁ β ; r°)⁻¹ ; υ•⁻¹ ▷ b_{I,I}`); two interchanges. G4 worker.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option linter.unusedSimpArgs false

noncomputable section

/-! #### The unit core -/

/-- `m_I : R•_I ≅ L•_I ⊙ b_{I,I}` is `(R•_I ◁ β_I ; r°)⁻¹` followed by `υ•_I⁻¹ ▷ b_{I,I}`: (U2) with the unitors' naturality and one
interchange. -/
theorem hsRGenSrc_mI :
    (runitInv_iso_lunitInv_braidUnit (unitObj B)).hom =
      (braidUnitRunitInvIso (B := B)).inv ≫
        (Cattrace.MonoidalBicategory.lunitInvIsoRunitInv (B := B)).inv ▷ braid (unitObj B) (unitObj B) := by
  have h := lunitInvIsoRunitInv_comp_braidUnitInv (B := B)
  rw [(Iso.eq_inv_comp _).mpr h]
  simp only [braidUnitLunitInvIso, braidUnitRunitInvIso, Iso.trans_inv, whiskerLeftIso_inv, Category.assoc]
  rw [whisker_exchange, rightUnitor_inv_naturality_assoc]

/-- The unit core at `T : I → W`: `(R• ◁ β ; r°)⁻¹ ▷ (T ⊗ U)`, `R•_I ◁ (braidNat U T)⁻¹`, `υ•⁻¹ ▷ (U ⊗ T) ▷ b_{I,W}`, `L•`'s naturality
at `T` equal `R•`'s naturality at `T` followed by `T ◁ m_W` ((U1) and `hsRGenSrc_mI`, one interchange). -/
theorem hsRGenSrc_unitCore {W : B} (T : unitObj B ⟶ W) :
    (braidUnitRunitInvIso (B := B)).inv ▷ (T ⊗ₘ 𝟙 (unitObj B)) ≫
        (α_ (runitInv (unitObj B)) (braid (unitObj B) (unitObj B)) (T ⊗ₘ 𝟙 (unitObj B))).hom ≫
        runitInv (unitObj B) ◁ (braidNat (𝟙 (unitObj B)) T).inv ≫
        (α_ (runitInv (unitObj B)) (𝟙 (unitObj B) ⊗ₘ T) (braid (unitObj B) W)).inv ≫
        ((Cattrace.MonoidalBicategory.lunitInvIsoRunitInv (B := B)).inv ▷ (𝟙 (unitObj B) ⊗ₘ T)) ▷ braid (unitObj B) W ≫
        (DualPair.lunitInvNat T).hom ▷ braid (unitObj B) W ≫ (α_ T (lunitInv W) (braid (unitObj B) W)).hom =
      (runitInvNatIso T).inv ≫ T ◁ (runitInv_iso_lunitInv_braidUnit W).hom := by
  have U1 := runitInv_iso_lunitInv_braidUnit_natural T
  rw [hsRGenSrc_mI] at U1
  rw [(Iso.eq_comp_inv _).mpr U1]
  have e : (lunitInvNatIso T).inv = (DualPair.lunitInvNat T).hom := rfl
  simp only [compNat, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, Iso.inv_hom_id_assoc, e]
  calc _ = (braidUnitRunitInvIso (B := B)).inv ▷ (T ⊗ₘ 𝟙 (unitObj B)) ≫
        (α_ (runitInv (unitObj B)) (braid (unitObj B) (unitObj B)) (T ⊗ₘ 𝟙 (unitObj B))).hom ≫
        (runitInv (unitObj B) ◁ (braidNat (𝟙 (unitObj B)) T).inv ≫
          (Cattrace.MonoidalBicategory.lunitInvIsoRunitInv (B := B)).inv ▷ ((𝟙 (unitObj B) ⊗ₘ T) ≫ braid (unitObj B) W)) ≫
        (α_ (lunitInv (unitObj B)) (𝟙 (unitObj B) ⊗ₘ T) (braid (unitObj B) W)).inv ≫
        (DualPair.lunitInvNat T).hom ▷ braid (unitObj B) W ≫ (α_ T (lunitInv W) (braid (unitObj B) W)).hom := by
          bicategory
    _ = _ := by
          rw [whisker_exchange]
          bicategory

/-! #### The words, the hand cells, the dictionaries -/

variable (W₁ W₂ Z₁ Z₂ : B) (T : unitObj B ⟶ W₁ ⊗ W₂) (S : unitObj B ⟶ Z₁ ⊗ Z₂)

/-- The hand's two sources at the top: `R•_I ⊙ (T ⊗ S)`. -/
abbrev hsRGenSrcH0 : unitObj B ⟶ (W₁ ⊗ W₂) ⊗ (Z₁ ⊗ Z₂) := runitInv (unitObj B) ≫ (T ⊗ₘ S)
/-- After rows s1a, s1b: `R•_I ⊙ (S ⊗ T) ⊙ b_{Z,W}`. -/
abbrev hsRGenSrcH1 : unitObj B ⟶ (W₁ ⊗ W₂) ⊗ (Z₁ ⊗ Z₂) := runitInv (unitObj B) ≫ (S ⊗ₘ T) ≫ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂)
/-- The engine's reading of `hsRGenSrcH1` before the borrowed associator: `T ⊙ L•_W ⊙ (S ⊗ U) ⊙ (a ⊙ a•) ⊙ b_{Z,W}`. -/
abbrev hsRGenSrcH1' : unitObj B ⟶ (W₁ ⊗ W₂) ⊗ (Z₁ ⊗ Z₂) :=
  T ≫ lunitInv (W₁ ⊗ W₂) ≫ (S ⊗ₘ 𝟙 (W₁ ⊗ W₂)) ≫ assoc Z₁ Z₂ (W₁ ⊗ W₂) ≫ assocInv Z₁ Z₂ (W₁ ⊗ W₂) ≫ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂)

/-- Rows s1a, s1b: `b_{I,I}` inserted after `R•_I` (`braidUnitRunitInvIso⁻¹`), the two sources across it (`(braidNat S T)⁻¹`). -/
def hsRGenSrcHand : hsRGenSrcH0 W₁ W₂ Z₁ Z₂ T S ≅ hsRGenSrcH1 W₁ W₂ Z₁ Z₂ T S :=
  whiskerRightIso (braidUnitRunitInvIso (B := B)).symm (T ⊗ₘ S) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (unitObj B)) (braidNat S T).symm

/-- The dictionary after s1b (the right block's `hsRADict4`, pieces 1–3): `unitBlockMerge⁻¹`, `L•_I = R•_I` with `L•`'s naturality at
`T`, the unit of `a_{Z₁,Z₂,W}`. -/
def hsRGenSrcDict1 : hsRGenSrcH1 W₁ W₂ Z₁ Z₂ T S ≅ hsRGenSrcH1' W₁ W₂ Z₁ Z₂ T S :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (unitBlockMerge S T).symm (braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂))) ≪⊗≫
    whiskerRightIso (whiskerRightIso (Swallowtail.lunitInvIsoRunitInv (B := B)).symm (𝟙 (unitObj B) ⊗ₘ T) ≪≫ DualPair.lunitInvNat T) ((S ⊗ₘ 𝟙 (W₁ ⊗ W₂)) ≫ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂)) ≪⊗≫
    whiskerLeftIso (T ≫ lunitInv (W₁ ⊗ W₂) ≫ (S ⊗ₘ 𝟙 (W₁ ⊗ W₂))) ((λ_ _).symm ≪≫ whiskerRightIso (assocUnit Z₁ Z₂ (W₁ ⊗ W₂)) (braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂))) ≪⊗≫ Iso.refl _
/-- `hsRGenSrcDict1` without the unit of `a`. -/
def hsRGenSrcDict1Pre : hsRGenSrcH1 W₁ W₂ Z₁ Z₂ T S ≅ T ≫ (lunitInv (W₁ ⊗ W₂) ≫ (S ⊗ₘ 𝟙 (W₁ ⊗ W₂)) ≫ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂)) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (unitBlockMerge S T).symm (braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂))) ≪⊗≫
    whiskerRightIso (whiskerRightIso (Swallowtail.lunitInvIsoRunitInv (B := B)).symm (𝟙 (unitObj B) ⊗ₘ T) ≪≫ DualPair.lunitInvNat T) ((S ⊗ₘ 𝟙 (W₁ ⊗ W₂)) ≫ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂)) ≪⊗≫
    Iso.refl _
/-- The dictionary before s1a with the borrowed associator (the right block's `hsRADict2`, pieces 4–8): `blockUnitMerge⁻¹`, `R•`'s
naturality at `T`, the engine's nested top source (`topInsertUnnest⁻¹`). -/
def hsRGenSrcDict0 : hsRGenSrcH0 W₁ W₂ Z₁ Z₂ T S ≫ assoc W₁ W₂ (Z₁ ⊗ Z₂) ≅ T ≫ hsGenJumpWord0 W₁ W₂ Z₁ Z₂ S :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockUnitMerge T S).symm (assoc W₁ W₂ (Z₁ ⊗ Z₂))) ≪⊗≫
    whiskerRightIso (runitInvNatIso T).symm ((𝟙 (W₁ ⊗ W₂) ⊗ₘ S) ≫ assoc W₁ W₂ (Z₁ ⊗ Z₂)) ≪⊗≫ whiskerLeftIso T (hsGenJumpDict0 W₁ W₂ Z₁ Z₂ S).symm ≪⊗≫ Iso.refl _
/-- `hsRGenSrcDict0` without the associator and the nesting. -/
def hsRGenSrcDict0Pre : hsRGenSrcH0 W₁ W₂ Z₁ Z₂ T S ≅ T ≫ (runitInv (W₁ ⊗ W₂) ≫ (𝟙 (W₁ ⊗ W₂) ⊗ₘ S)) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (blockUnitMerge T S).symm ≪⊗≫ whiskerRightIso (runitInvNatIso T).symm (𝟙 (W₁ ⊗ W₂) ⊗ₘ S) ≪⊗≫ Iso.refl _
/-- The engine's jump of `S` under the strand `W` without the associator: `m_W`, `(braidNat S U)⁻¹`. -/
def hsRGenSrcJumpPre : runitInv (W₁ ⊗ W₂) ≫ (𝟙 (W₁ ⊗ W₂) ⊗ₘ S) ≅ lunitInv (W₁ ⊗ W₂) ≫ (S ⊗ₘ 𝟙 (W₁ ⊗ W₂)) ≫ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) :=
  whiskerRightIso (runitInv_iso_lunitInv_braidUnit (W₁ ⊗ W₂)) (𝟙 (W₁ ⊗ W₂) ⊗ₘ S) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (lunitInv (W₁ ⊗ W₂)) (braidNat S (𝟙 (W₁ ⊗ W₂))).symm
/-- The regrouping of `T ⊙ (L•_W ⊙ (S ⊗ U) ⊙ b) ⊙ a` to `T ⊙ hsGenJumpHand2`. -/
def hsRGenSrcGlue2 : (T ≫ (lunitInv (W₁ ⊗ W₂) ≫ (S ⊗ₘ 𝟙 (W₁ ⊗ W₂)) ≫ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂))) ≫ assoc W₁ W₂ (Z₁ ⊗ Z₂) ≅
    T ≫ hsGenJumpHand2 W₁ W₂ Z₁ Z₂ S := Iso.refl _ ≪⊗≫ Iso.refl _
/-- The regrouping from the engine's reading with the borrowed associator to `T ⊙ hsGenJumpWord3`. -/
def hsRGenSrcGlue : hsRGenSrcH1' W₁ W₂ Z₁ Z₂ T S ≫ assoc W₁ W₂ (Z₁ ⊗ Z₂) ≅ T ≫ hsGenJumpWord3 W₁ W₂ Z₁ Z₂ S := Iso.refl _ ≪⊗≫ Iso.refl _

/-! #### The core -/

/-- `braidNat S T` split at `S = U ⊙ S`, `T = T ⊙ U` (`braidNat_split`): its inverse followed by `unitBlockMerge⁻¹ ▷ b` is
`b_{I,I} ◁ blockUnitMerge⁻¹` followed by the pasted inverse of `braidNat U T`, `braidNat S U`. -/
theorem hsRGenSrc_split :
    (braidNat S T).inv ≫ (unitBlockMerge S T).inv ▷ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) = braid (unitObj B) (unitObj B) ◁ (blockUnitMerge T S).inv ≫ (squarePaste (braidNat (𝟙 (unitObj B)) T) (braidNat S (𝟙 (W₁ ⊗ W₂)))).inv := by
  have e1 : (tensorFun B).map₂Iso (Iso.prod (λ_ S).symm (ρ_ T).symm) ≪≫ (tensorFun B).mapComp (𝟙 (unitObj B) ×ₘ T) (S ×ₘ 𝟙 (W₁ ⊗ W₂)) =
      (unitBlockMerge S T).symm := by
    ext; simp [unitBlockMerge]
  have e2 : (tensorFun B).map₂Iso (Iso.prod (ρ_ T).symm (λ_ S).symm) ≪≫ (tensorFun B).mapComp (T ×ₘ 𝟙 (unitObj B)) (𝟙 (W₁ ⊗ W₂) ×ₘ S) =
      (blockUnitMerge T S).symm := by
    ext; simp [blockUnitMerge]
  rw [braidNat_split (λ_ S).symm (ρ_ T).symm, e1, e2]
  simp only [Iso.trans_inv, Iso.symm_inv, Iso.symm_symm_eq, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc,
    hom_inv_whiskerRight, Category.comp_id]

/-- **The core of rows s1a, s1b**: the hand cells followed by the dictionary after (without the unit of `a`) equal the dictionary before
(without the associator) followed by `T ◁` the engine's jump cells (without the associator): `braidNat_split`, two interchanges, the unit
core `hsRGenSrc_unitCore`. -/
theorem hsRGenSrc_core :
    (hsRGenSrcHand W₁ W₂ Z₁ Z₂ T S).hom ≫ (hsRGenSrcDict1Pre W₁ W₂ Z₁ Z₂ T S).hom =
      (hsRGenSrcDict0Pre W₁ W₂ Z₁ Z₂ T S).hom ≫ T ◁ (hsRGenSrcJumpPre W₁ W₂ Z₁ Z₂ S).hom := by
  have UC := hsRGenSrc_unitCore (B := B) T
  calc (hsRGenSrcHand W₁ W₂ Z₁ Z₂ T S).hom ≫ (hsRGenSrcDict1Pre W₁ W₂ Z₁ Z₂ T S).hom
      = (braidUnitRunitInvIso (B := B)).inv ▷ (T ⊗ₘ S) ≫ (α_ (runitInv (unitObj B)) (braid (unitObj B) (unitObj B)) (T ⊗ₘ S)).hom ≫ runitInv (unitObj B) ◁ ((braidNat S T).inv ≫ (unitBlockMerge S T).inv ▷ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂)) ≫ (α_ (runitInv (unitObj B)) ((𝟙 (unitObj B) ⊗ₘ T) ≫ (S ⊗ₘ 𝟙 (W₁ ⊗ W₂))) (braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂))).inv ≫ (α_ (runitInv (unitObj B)) (𝟙 (unitObj B) ⊗ₘ T) (S ⊗ₘ 𝟙 (W₁ ⊗ W₂))).inv ▷ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) ≫ (((Swallowtail.lunitInvIsoRunitInv (B := B)).inv ▷ (𝟙 (unitObj B) ⊗ₘ T)) ▷ (S ⊗ₘ 𝟙 (W₁ ⊗ W₂))) ▷ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) ≫ ((DualPair.lunitInvNat T).hom ▷ (S ⊗ₘ 𝟙 (W₁ ⊗ W₂))) ▷ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) ≫ (α_ T (lunitInv (W₁ ⊗ W₂)) (S ⊗ₘ 𝟙 (W₁ ⊗ W₂))).hom ▷ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) ≫ (α_ T (lunitInv (W₁ ⊗ W₂) ≫ (S ⊗ₘ 𝟙 (W₁ ⊗ W₂))) (braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂))).hom ≫ T ◁ (α_ (lunitInv (W₁ ⊗ W₂)) (S ⊗ₘ 𝟙 (W₁ ⊗ W₂)) (braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂))).hom := by
        simp only [hsRGenSrcHand, hsRGenSrcDict1Pre, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id]
        bicategory
    _ = (braidUnitRunitInvIso (B := B)).inv ▷ (T ⊗ₘ S) ≫ (runitInv (unitObj B) ≫ braid (unitObj B) (unitObj B)) ◁ (blockUnitMerge T S).inv ≫ (α_ (runitInv (unitObj B)) (braid (unitObj B) (unitObj B)) ((T ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (W₁ ⊗ W₂) ⊗ₘ S))).hom ≫ runitInv (unitObj B) ◁ (squarePaste (braidNat (𝟙 (unitObj B)) T) (braidNat S (𝟙 (W₁ ⊗ W₂)))).inv ≫ (α_ (runitInv (unitObj B)) ((𝟙 (unitObj B) ⊗ₘ T) ≫ (S ⊗ₘ 𝟙 (W₁ ⊗ W₂))) (braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂))).inv ≫ (α_ (runitInv (unitObj B)) (𝟙 (unitObj B) ⊗ₘ T) (S ⊗ₘ 𝟙 (W₁ ⊗ W₂))).inv ▷ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) ≫ (((Swallowtail.lunitInvIsoRunitInv (B := B)).inv ▷ (𝟙 (unitObj B) ⊗ₘ T)) ▷ (S ⊗ₘ 𝟙 (W₁ ⊗ W₂))) ▷ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) ≫ ((DualPair.lunitInvNat T).hom ▷ (S ⊗ₘ 𝟙 (W₁ ⊗ W₂))) ▷ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) ≫ (α_ T (lunitInv (W₁ ⊗ W₂)) (S ⊗ₘ 𝟙 (W₁ ⊗ W₂))).hom ▷ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) ≫ (α_ T (lunitInv (W₁ ⊗ W₂) ≫ (S ⊗ₘ 𝟙 (W₁ ⊗ W₂))) (braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂))).hom ≫ T ◁ (α_ (lunitInv (W₁ ⊗ W₂)) (S ⊗ₘ 𝟙 (W₁ ⊗ W₂)) (braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂))).hom := by
        rw [hsRGenSrc_split]
        bicategory
    _ = runitInv (unitObj B) ◁ (blockUnitMerge T S).inv ≫ (braidUnitRunitInvIso (B := B)).inv ▷ ((T ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (W₁ ⊗ W₂) ⊗ₘ S)) ≫ (α_ (runitInv (unitObj B)) (braid (unitObj B) (unitObj B)) ((T ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (W₁ ⊗ W₂) ⊗ₘ S))).hom ≫ runitInv (unitObj B) ◁ (α_ (braid (unitObj B) (unitObj B)) (T ⊗ₘ 𝟙 (unitObj B)) (𝟙 (W₁ ⊗ W₂) ⊗ₘ S)).inv ≫ runitInv (unitObj B) ◁ ((braidNat (𝟙 (unitObj B)) T).inv ▷ (𝟙 (W₁ ⊗ W₂) ⊗ₘ S)) ≫ runitInv (unitObj B) ◁ (α_ (𝟙 (unitObj B) ⊗ₘ T) (braid (unitObj B) (W₁ ⊗ W₂)) (𝟙 (W₁ ⊗ W₂) ⊗ₘ S)).hom ≫ (α_ (runitInv (unitObj B)) (𝟙 (unitObj B) ⊗ₘ T) (braid (unitObj B) (W₁ ⊗ W₂) ≫ (𝟙 (W₁ ⊗ W₂) ⊗ₘ S))).inv ≫ ((runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ T)) ◁ (braidNat S (𝟙 (W₁ ⊗ W₂))).inv ≫ ((Swallowtail.lunitInvIsoRunitInv (B := B)).inv ▷ (𝟙 (unitObj B) ⊗ₘ T) ≫ (DualPair.lunitInvNat T).hom) ▷ ((S ⊗ₘ 𝟙 (W₁ ⊗ W₂)) ≫ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂))) ≫ (α_ T (lunitInv (W₁ ⊗ W₂)) ((S ⊗ₘ 𝟙 (W₁ ⊗ W₂)) ≫ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂))).hom := by
        rw [← whisker_exchange_assoc (braidUnitRunitInvIso (B := B)).inv (blockUnitMerge T S).inv]
        simp only [squarePaste, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
        bicategory
    _ = runitInv (unitObj B) ◁ (blockUnitMerge T S).inv ≫ (braidUnitRunitInvIso (B := B)).inv ▷ ((T ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (W₁ ⊗ W₂) ⊗ₘ S)) ≫ (α_ (runitInv (unitObj B)) (braid (unitObj B) (unitObj B)) ((T ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (W₁ ⊗ W₂) ⊗ₘ S))).hom ≫ runitInv (unitObj B) ◁ (α_ (braid (unitObj B) (unitObj B)) (T ⊗ₘ 𝟙 (unitObj B)) (𝟙 (W₁ ⊗ W₂) ⊗ₘ S)).inv ≫ runitInv (unitObj B) ◁ ((braidNat (𝟙 (unitObj B)) T).inv ▷ (𝟙 (W₁ ⊗ W₂) ⊗ₘ S)) ≫ runitInv (unitObj B) ◁ (α_ (𝟙 (unitObj B) ⊗ₘ T) (braid (unitObj B) (W₁ ⊗ W₂)) (𝟙 (W₁ ⊗ W₂) ⊗ₘ S)).hom ≫ (α_ (runitInv (unitObj B)) (𝟙 (unitObj B) ⊗ₘ T) (braid (unitObj B) (W₁ ⊗ W₂) ≫ (𝟙 (W₁ ⊗ W₂) ⊗ₘ S))).inv ≫ (((Swallowtail.lunitInvIsoRunitInv (B := B)).inv ▷ (𝟙 (unitObj B) ⊗ₘ T) ≫ (DualPair.lunitInvNat T).hom) ▷ (braid (unitObj B) (W₁ ⊗ W₂) ≫ (𝟙 (W₁ ⊗ W₂) ⊗ₘ S)) ≫ (T ≫ lunitInv (W₁ ⊗ W₂)) ◁ (braidNat S (𝟙 (W₁ ⊗ W₂))).inv) ≫ (α_ T (lunitInv (W₁ ⊗ W₂)) ((S ⊗ₘ 𝟙 (W₁ ⊗ W₂)) ≫ braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂))).hom := by
        rw [whisker_exchange ((Swallowtail.lunitInvIsoRunitInv (B := B)).inv ▷ (𝟙 (unitObj B) ⊗ₘ T) ≫ (DualPair.lunitInvNat T).hom) (braidNat S (𝟙 (W₁ ⊗ W₂))).inv]
    _ = runitInv (unitObj B) ◁ (blockUnitMerge T S).inv ≫ (α_ (runitInv (unitObj B)) (T ⊗ₘ 𝟙 (unitObj B)) (𝟙 (W₁ ⊗ W₂) ⊗ₘ S)).inv ≫ ((braidUnitRunitInvIso (B := B)).inv ▷ (T ⊗ₘ 𝟙 (unitObj B)) ≫ (α_ (runitInv (unitObj B)) (braid (unitObj B) (unitObj B)) (T ⊗ₘ 𝟙 (unitObj B))).hom ≫ runitInv (unitObj B) ◁ (braidNat (𝟙 (unitObj B)) T).inv ≫ (α_ (runitInv (unitObj B)) (𝟙 (unitObj B) ⊗ₘ T) (braid (unitObj B) (W₁ ⊗ W₂))).inv ≫ ((Cattrace.MonoidalBicategory.lunitInvIsoRunitInv (B := B)).inv ▷ (𝟙 (unitObj B) ⊗ₘ T)) ▷ braid (unitObj B) (W₁ ⊗ W₂) ≫ (DualPair.lunitInvNat T).hom ▷ braid (unitObj B) (W₁ ⊗ W₂) ≫ (α_ T (lunitInv (W₁ ⊗ W₂)) (braid (unitObj B) (W₁ ⊗ W₂))).hom) ▷ (𝟙 (W₁ ⊗ W₂) ⊗ₘ S) ≫ (α_ T (lunitInv (W₁ ⊗ W₂) ≫ braid (unitObj B) (W₁ ⊗ W₂)) (𝟙 (W₁ ⊗ W₂) ⊗ₘ S)).hom ≫ T ◁ ((α_ (lunitInv (W₁ ⊗ W₂)) (braid (unitObj B) (W₁ ⊗ W₂)) (𝟙 (W₁ ⊗ W₂) ⊗ₘ S)).hom ≫ lunitInv (W₁ ⊗ W₂) ◁ (braidNat S (𝟙 (W₁ ⊗ W₂))).inv) := by
        rw [Cattrace.MonoidalBicategory.swallowtail_lunitInvIsoRunitInv_eq]
        bicategory
    _ = (hsRGenSrcDict0Pre W₁ W₂ Z₁ Z₂ T S).hom ≫ T ◁ (hsRGenSrcJumpPre W₁ W₂ Z₁ Z₂ S).hom := by
        rw [UC]
        simp only [hsRGenSrcDict0Pre, hsRGenSrcJumpPre, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id]
        bicategory

/-- **Two sources across the unit braiding = the jump of one under the other's strand** (rows s1a, s1b of the right block A'): the hand
cells `hsRGenSrcHand` whiskered by the borrowed associator, through the dictionaries, are `T ◁` the engine's `jumpUnderTop`,
`jumpUnderStrand` and hexagon merge (`hsGen_jumpTopSource`). -/
theorem hsRGen_srcPair :
    (hsRGenSrcHand W₁ W₂ Z₁ Z₂ T S).hom ▷ assoc W₁ W₂ (Z₁ ⊗ Z₂) ≫ (hsRGenSrcDict1 W₁ W₂ Z₁ Z₂ T S).hom ▷ assoc W₁ W₂ (Z₁ ⊗ Z₂) ≫ (hsRGenSrcGlue W₁ W₂ Z₁ Z₂ T S).hom =
      (hsRGenSrcDict0 W₁ W₂ Z₁ Z₂ T S).hom ≫
        T ◁ (hsGenJumpStep1 W₁ W₂ Z₁ Z₂ S ≪≫ hsGenJumpStep2 W₁ W₂ Z₁ Z₂ S ≪≫ hsGenJumpStep3 W₁ W₂ Z₁ Z₂ S).hom := by
  rw [← hsGen_jumpTopSource]
  calc (hsRGenSrcHand W₁ W₂ Z₁ Z₂ T S).hom ▷ assoc W₁ W₂ (Z₁ ⊗ Z₂) ≫ (hsRGenSrcDict1 W₁ W₂ Z₁ Z₂ T S).hom ▷ assoc W₁ W₂ (Z₁ ⊗ Z₂) ≫ (hsRGenSrcGlue W₁ W₂ Z₁ Z₂ T S).hom
      = ((hsRGenSrcHand W₁ W₂ Z₁ Z₂ T S).hom ≫ (hsRGenSrcDict1Pre W₁ W₂ Z₁ Z₂ T S).hom) ▷ assoc W₁ W₂ (Z₁ ⊗ Z₂) ≫ (hsRGenSrcGlue2 W₁ W₂ Z₁ Z₂ T S).hom ≫ T ◁ (hsGenJumpDict2 W₁ W₂ Z₁ Z₂ S).hom := by
        simp only [hsRGenSrcDict1, hsRGenSrcDict1Pre, hsRGenSrcGlue, hsRGenSrcGlue2, hsGenJumpDict2, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id]
        bicategory
    _ = ((hsRGenSrcDict0Pre W₁ W₂ Z₁ Z₂ T S).hom ≫ T ◁ (hsRGenSrcJumpPre W₁ W₂ Z₁ Z₂ S).hom) ▷ assoc W₁ W₂ (Z₁ ⊗ Z₂) ≫ (hsRGenSrcGlue2 W₁ W₂ Z₁ Z₂ T S).hom ≫ T ◁ (hsGenJumpDict2 W₁ W₂ Z₁ Z₂ S).hom := by
        rw [hsRGenSrc_core]
    _ = (hsRGenSrcDict0 W₁ W₂ Z₁ Z₂ T S).hom ≫
          T ◁ ((hsGenJumpDict0 W₁ W₂ Z₁ Z₂ S).hom ≫ (hsGenJumpHand W₁ W₂ Z₁ Z₂ S).hom ≫ (hsGenJumpDict2 W₁ W₂ Z₁ Z₂ S).hom) := by
        simp only [hsRGenSrcDict0, hsRGenSrcDict0Pre, hsRGenSrcJumpPre, hsRGenSrcGlue2, hsGenJumpHand, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id, whiskerLeft_inv_hom_assoc]
        bicategory

end

end TwoDualizableData

end Cattrace
