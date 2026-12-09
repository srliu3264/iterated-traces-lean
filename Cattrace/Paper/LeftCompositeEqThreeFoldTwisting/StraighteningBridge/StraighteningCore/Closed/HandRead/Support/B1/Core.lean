import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.B2
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.GenericLemmas
import Cattrace.Bicategory.Monoidal.SlotUnitForms.TriangleCoherence

/-!
# Rows B1a, B1b of the hand-stage reading (part P-H): the pieces

The engine steps 1-3 of phase B as the generic (3) whiskered (`hsBSteps123_homB1`), the hand's two cells as one (`hsB1HandG0`),
the dictionary of the `C1` suffix `hsB1Tau` with `hsBDict2` in its frame (`hsBDict2_homB1`), the sinks of rows A9-A13 as `hsBSufIso` (`hsB1Sig8_eq`),
the mate relation `assocNat_insert_demate`, and the block-and-tail bridge `hsB1Beta_eq` between the readings of `hsADict8` and `hsBDict2`.
From the G4 sandbox file `proofs/b1/B1.lean.in`.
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

set_option linter.unusedSimpArgs false

/-! ## Rows B1a, B1b: the engine side is the generic (3) at `(A, A*, A, A*, C_A)` -/

theorem hsBAux1_eq_gen (d : TwoDualizableData A) (M N P : A ⟶ A) : hsBAux1 d M N P = hsGenJumpAux1 A d.dual A d.dual d.coev := rfl
theorem hsADict8Rebr_eq_hsBRebr2b (d : TwoDualizableData A) (M N P : A ⟶ A) : hsADict8Rebr d = hsBRebr2b d M N P := rfl

/-- The prefix `E8, bp, P` of the words of rows B1a, B1b. -/
abbrev hsB1Pre (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ (A ⊗ d.dual) := d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual)
/-- The hand's suffix after the inserted `C1`: the block, `a•`, the braid tail, the sinks. -/
abbrev hsB1SufH (d : TwoDualizableData A) (M N : A ⟶ A) : ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ⟶ unitObj B := hsB2bl' d M N ≫ hsB2HandSuf d
/-- The engine's suffix after `C1`: the box events `M, N`, `c63+b, E6, Ex`. -/
abbrev hsB1SufE (d : TwoDualizableData A) (M N : A ⟶ A) : (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⟶ unitObj B := hsB2W0t d M N ≫ hsB2SufE d

/-- The engine steps 1-3 of phase B are the generic (3)'s three steps whiskered. -/
theorem hsBSteps123_homB1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsBStep1 d M N P ≪≫ hsBStep2 d M N P ≪≫ hsBStep3 d M N P).hom =
      𝟙 _ ⊗≫ hsB1Pre d M N P ◁ ((hsGenJumpStep1 A d.dual A d.dual d.coev ≪≫ hsGenJumpStep2 A d.dual A d.dual d.coev ≪≫ hsGenJumpStep3 A d.dual A d.dual d.coev).hom ▷ hsB1SufE d M N) ⊗≫ 𝟙 _ := by
  simp only [hsBStep1, hsBStep2, hsBStep3, hsBAux1_eq_gen, hsGenJumpStep1, hsGenJumpStep2, hsGenJumpStep3, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- The hand's two cells of rows B1a, B1b on the inserted `C1` alone (the generic (3)'s `hsGenJumpHand` without the trailing `a`). -/
noncomputable def hsB1HandG0 (d : TwoDualizableData A) :
    runitInv (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≅ lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ braid (A ⊗ d.dual) (A ⊗ d.dual) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (runitInv_iso_lunitInv_braidUnit (X := (A ⊗ d.dual))) (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≪⊗≫
    whiskerLeftIso (lunitInv (A ⊗ d.dual)) (braidNat d.coev (𝟙 (A ⊗ d.dual))).symm ≪⊗≫ Iso.refl _

theorem hsGenJumpHand_homB1 (d : TwoDualizableData A) :
    (hsGenJumpHand A d.dual A d.dual d.coev).hom = 𝟙 _ ⊗≫ (hsB1HandG0 d).hom ▷ assoc A d.dual (A ⊗ d.dual) ⊗≫ 𝟙 _ := by
  simp only [bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight, hsGenJumpHand, hsB1HandG0]
  bicategory

theorem hsBHandSteps12_homB1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsBHandStep1 d M N P ≪≫ hsBHandStep2 d M N P).hom = 𝟙 _ ⊗≫ hsB1Pre d M N P ◁ ((hsB1HandG0 d).hom ▷ hsB1SufH d M N) ⊗≫ 𝟙 _ := by
  simp only [bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight, hsBHandStep1, hsBHandStep2, hsB1HandG0]
  bicategory

/-! ### The dictionary of the `C1` suffix -/

/-- The hand's `C1` before row B1a: `R•_X ⊙ (U_X ⊗ C1)`. -/
abbrev hsB1Hand0 (d : TwoDualizableData A) : (A ⊗ d.dual) ⟶ ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) := runitInv (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev)
/-- The hand's `C1` after row B1b: `L•_X ⊙ (C1 ⊗ U_X) ⊙ b_{X,X}`. -/
abbrev hsB1Hand2 (d : TwoDualizableData A) : (A ⊗ d.dual) ⟶ ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) := lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ braid (A ⊗ d.dual) (A ⊗ d.dual)
/-- The inserted `C1` of the engine's words: `L•_X ⊙ (C1 ⊗ U_X)`. -/
abbrev hsB1C1 (d : TwoDualizableData A) : (A ⊗ d.dual) ⟶ ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) := lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual))

/-- The dictionary of the `C1` suffix, as `hsBDict2` has it: the braid tail and the sinks by `hsB2SufIso`, the block through `a` by `hsB2Zeta0`. -/
noncomputable def hsB1Tau (d : TwoDualizableData A) (M N P : A ⟶ A) : hsB1SufH d M N ⟶ hsBaX d ≫ hsB1SufE d M N :=
  𝟙 _ ⊗≫ hsB2bl' d M N ◁ (hsB2SufIso d M N P).hom ⊗≫ hsB2Zeta0 d M N ▷ hsB2SufE d ⊗≫ 𝟙 _

/-- `hsBDict2` in the frame of rows B1a, B1b: the suffix dictionary after the hand's `C1`, then the generic (3)'s `hsGenJumpDict2`. -/
theorem hsBDict2_homB1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsBDict2 d M N P).hom =
      𝟙 _ ⊗≫ hsB1Pre d M N P ◁ (hsB1Hand2 d ◁ hsB1Tau d M N P) ⊗≫
        hsB1Pre d M N P ◁ ((hsGenJumpDict2 A d.dual A d.dual d.coev).hom ▷ hsB1SufE d M N) ⊗≫ 𝟙 _ := by
  rw [hsBDict2_homB2, hsB2Frame_hom, hsGenBoxesDict0_hom]
  calc _ = 𝟙 _ ⊗≫ (hsB1Pre d M N P ≫ hsB1C1 d) ◁ ((assocUnit A d.dual (A ⊗ d.dual)).hom ▷ (hsB2br d ≫ hsB1SufH d M N) ≫
            (hsBaX d ≫ hsBaIX d) ◁ (hsB2br d ◁ hsB1Tau d M N P)) ⊗≫ 𝟙 _ := by
        simp only [hsB2PreIso, hsB1Tau, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = 𝟙 _ ⊗≫ (hsB1Pre d M N P ≫ hsB1C1 d) ◁ (𝟙 _ ◁ (hsB2br d ◁ hsB1Tau d M N P) ≫
            (assocUnit A d.dual (A ⊗ d.dual)).hom ▷ (hsB2br d ≫ (hsBaX d ≫ hsB1SufE d M N))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (assocUnit A d.dual (A ⊗ d.dual)).hom (hsB2br d ◁ hsB1Tau d M N P)]
    _ = _ := by
        simp only [hsGenJumpDict2, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
        bicategory

/-! ### The sinks: rows A9-A13 backwards are `hsBSufIso` -/

/-- Row A9 with its cell `k16` written with the dual explicit (`assocNat`, `tensorIdLeft`). -/
theorem hsAHandStep9_eq (d : TwoDualizableData A) (M N P : A ⟶ A) : hsAHandStep9 d M N P =
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (((assocNat (𝟙 d.dual) (𝟙 A) d.ev).symm ≪≫ whiskerRightIso (tensorIdLeft d.dual A d.ev) (assoc d.dual A (unitObj B)))) _ ≪≫ α_ _ _ _)))))))))))) := rfl
/-- Row A11 with its cell `k18` written with the dual explicit (`runitNat`). -/
theorem hsAHandStep11_eq (d : TwoDualizableData A) (M N P : A ⟶ A) : hsAHandStep11 d M N P =
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((runitNat d.ev).symm))))))))))))) := rfl

/-- The sinks of `hsAHand13` to those of `hsAHand8`: rows A13, A12, A11, A10, A9 backwards, as cells on the suffix. -/
noncomputable def hsB1Sig8 (d : TwoDualizableData A) : hsBHandSuf d ⟶ hsBaW d ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.ev)) ≫ (𝟙 d.dual ⊗ₘ runit A) ≫ d.ev) :=
  𝟙 _ ⊗≫ (d.ev ⊗ₘ d.ev) ◁ (unitorsAgreeIso (B := B)).hom ⊗≫ (unitBlockMerge d.ev d.ev).inv ▷ runit (unitObj B) ⊗≫
    (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) ◁ (runitNat d.ev).hom ⊗≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) ◁ ((rightTwoUnitor d.dual A).hom ▷ d.ev) ⊗≫
    ((tensorIdLeft d.dual A d.ev).inv ▷ assoc d.dual A (unitObj B) ≫ (assocNat (𝟙 d.dual) (𝟙 A) d.ev).hom) ▷ ((𝟙 d.dual ⊗ₘ runit A) ≫ d.ev) ⊗≫ 𝟙 _

/-- Rows A13-A9 backwards, then `tensorLeftComp` on the sinks (the last piece of `hsADict8`), is `hsBSufIso`. -/
theorem hsB1Sig8_eq (d : TwoDualizableData A) :
    𝟙 (hsBHandSuf d) ⊗≫ hsB1Sig8 d ⊗≫ hsBaW d ◁ ((tensorLeftComp d.dual (𝟙 A ⊗ₘ d.ev) (runit A)).hom ▷ d.ev) ⊗≫ 𝟙 (hsBaW d ≫ hsBSufE d) = (hsBSufIso d).hom := by
  calc _ = 𝟙 _ ⊗≫ ((d.ev ⊗ₘ d.ev) ◁ (unitorsAgreeIso (B := B)).hom ≫ (unitBlockMerge d.ev d.ev).inv ▷ runit (unitObj B)) ⊗≫
            (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) ◁ (runitNat d.ev).hom ⊗≫
            ((𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) ◁ (rightTwoUnitor d.dual A).hom ≫ (tensorIdLeft d.dual A d.ev).inv ▷ (assoc d.dual A (unitObj B) ≫ (𝟙 d.dual ⊗ₘ runit A))) ▷ d.ev ⊗≫
            (assocNat (𝟙 d.dual) (𝟙 A) d.ev).hom ▷ ((𝟙 d.dual ⊗ₘ runit A) ≫ d.ev) ⊗≫ hsBaW d ◁ ((tensorLeftComp d.dual (𝟙 A ⊗ₘ d.ev) (runit A)).hom ▷ d.ev) ⊗≫ 𝟙 _ := by
        simp only [hsB1Sig8, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = 𝟙 _ ⊗≫ ((unitBlockMerge d.ev d.ev).inv ▷ lunit (unitObj B) ≫ ((𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) ≫ (d.ev ⊗ₘ 𝟙 (unitObj B))) ◁ (unitorsAgreeIso (B := B)).hom) ⊗≫
            (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) ◁ (runitNat d.ev).hom ⊗≫
            ((tensorIdLeft d.dual A d.ev).inv ▷ runit (d.dual ⊗ A) ≫ ((𝟙 d.dual ⊗ₘ 𝟙 A) ⊗ₘ d.ev) ◁ (rightTwoUnitor d.dual A).hom) ▷ d.ev ⊗≫
            (assocNat (𝟙 d.dual) (𝟙 A) d.ev).hom ▷ ((𝟙 d.dual ⊗ₘ runit A) ≫ d.ev) ⊗≫ hsBaW d ◁ ((tensorLeftComp d.dual (𝟙 A ⊗ₘ d.ev) (runit A)).hom ▷ d.ev) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (unitBlockMerge d.ev d.ev).inv (unitorsAgreeIso (B := B)).hom, whisker_exchange (tensorIdLeft d.dual A d.ev).inv (rightTwoUnitor d.dual A).hom]
    _ = _ := by
        simp only [hsBSufIso, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
        bicategory

/-! ### The block: `N` through `a•` by `assocInvNat⁻¹` is `N` through an inserted `a` by `assocNat` -/

/-- Moving `(f ⊗ g) ⊗ h` through an `a ⊙ a•` inserted after it by `assocNat` equals inserting `a ⊙ a•` before it and moving it
through `a•` by `assocInvNat⁻¹` (the mate relation of `assocNat`, `assocInvNat` through the adjoint equivalence `a ⊣ a•`). -/
theorem assocNat_insert_demate {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (ρ_ ((f ⊗ₘ g) ⊗ₘ h)).inv ≫ ((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').hom ≫ (α_ _ _ _).inv ≫
        (assocNat f g h).hom ▷ assocInv X' Y' Z' ≫ (α_ _ _ _).hom =
      (λ_ ((f ⊗ₘ g) ⊗ₘ h)).inv ≫ (assocUnit X Y Z).hom ▷ ((f ⊗ₘ g) ⊗ₘ h) ≫ (α_ _ _ _).hom ≫
        assoc X Y Z ◁ (assocInvNat f g h).inv := by
  have T : (assocUnit X Y Z).hom ▷ assoc X Y Z ⊗≫ assoc X Y Z ◁ (assocCounit X Y Z).hom = (λ_ (assoc X Y Z)).hom ≫ (ρ_ (assoc X Y Z)).inv :=
    ((assocEquiv B).app (X, Y, Z)).left_triangle_hom
  have E := whisker_exchange (assocUnit X Y Z).hom ((ρ_ ((f ⊗ₘ g) ⊗ₘ h)).inv ≫ ((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').hom ≫ (α_ _ _ _).inv ≫
        (assocNat f g h).hom ▷ assocInv X' Y' Z' ≫ (α_ _ _ _).hom)
  symm
  calc _ = 𝟙 _ ⊗≫ ((assocUnit X Y Z).hom ▷ ((f ⊗ₘ g) ⊗ₘ h) ≫ (assoc X Y Z ≫ assocInv X Y Z) ◁ ((ρ_ ((f ⊗ₘ g) ⊗ₘ h)).inv ≫ ((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').hom ≫ (α_ _ _ _).inv ≫
            (assocNat f g h).hom ▷ assocInv X' Y' Z' ≫ (α_ _ _ _).hom)) ⊗≫
            assoc X Y Z ◁ ((assocCounit X Y Z).hom ▷ ((f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z')) ⊗≫ 𝟙 _ := by
        rw [assocInvNat_inv_eq]
        simp only [bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ ((ρ_ ((f ⊗ₘ g) ⊗ₘ h)).inv ≫ ((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').hom ≫ (α_ _ _ _).inv ≫
            (assocNat f g h).hom ▷ assocInv X' Y' Z' ≫ (α_ _ _ _).hom) ≫ (assocUnit X Y Z).hom ▷ (assoc X Y Z ≫ ((f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z'))) ⊗≫
            assoc X Y Z ◁ ((assocCounit X Y Z).hom ▷ ((f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z')) ⊗≫ 𝟙 _ := by
        rw [← E]
    _ = 𝟙 _ ⊗≫ ((ρ_ ((f ⊗ₘ g) ⊗ₘ h)).inv ≫ ((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').hom ≫ (α_ _ _ _).inv ≫
            (assocNat f g h).hom ▷ assocInv X' Y' Z' ≫ (α_ _ _ _).hom) ⊗≫
            ((assocUnit X Y Z).hom ▷ assoc X Y Z ⊗≫ assoc X Y Z ◁ (assocCounit X Y Z).hom) ▷ ((f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z') ⊗≫ 𝟙 _ := by
        simp only [bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = 𝟙 _ ⊗≫ ((ρ_ ((f ⊗ₘ g) ⊗ₘ h)).inv ≫ ((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').hom ≫ (α_ _ _ _).inv ≫
            (assocNat f g h).hom ▷ assocInv X' Y' Z' ≫ (α_ _ _ _).hom) ⊗≫
            ((λ_ (assoc X Y Z)).hom ≫ (ρ_ (assoc X Y Z)).inv) ▷ ((f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z') ⊗≫ 𝟙 _ := by
        rw [T]
    _ = _ := by
        simp only [bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
        bicategory

/-- The block and the braid tail as `hsADict8` reads them: `unitBlockMerge⁻¹`, `M` through an inserted `a ⊙ a•` (the piece c2), `N` through
`a•` by `assocInvNat⁻¹` and `tensorIdRight`, then `hsADict8Rebr`. -/
noncomputable def hsB1Beta0 (d : TwoDualizableData A) (M N : A ⟶ A) : hsB2bl' d M N ≫ hsB2T d ≫ hsBaW d ⟶ hsBaX d ≫ hsB2W0t d M N ≫ hsB2C63 d :=
  𝟙 _ ⊗≫ (unitBlockMerge (N ⊗ₘ 𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).inv ▷ (hsB2T d ≫ hsBaW d) ⊗≫
    (((tensorIdLeft A d.dual (M ⊗ₘ 𝟙 d.dual)).inv ≫ (ρ_ _).inv ≫ _ ◁ (assocUnit A d.dual (A ⊗ d.dual)).hom ≫ (α_ _ _ _).inv ≫
      (assocNat (𝟙 A) (𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).hom ▷ hsBaIX d) ▷ ((N ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ▷ (hsB2T d ≫ hsBaW d) ⊗≫
    (hsBaX d ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))) ◁ (((assocInvNat N (𝟙 d.dual) (𝟙 (A ⊗ d.dual))).inv ≫ (tensorIdRight N d.dual (A ⊗ d.dual)).hom ▷ hsBaIX d) ▷ (hsB2T d ≫ hsBaW d)) ⊗≫
    (hsBaX d ≫ hsB2W0t d M N) ◁ (hsADict8Rebr d).hom ⊗≫ 𝟙 _

/-- The same as `hsBDict2` reads them: `a ⊙ a•` inserted after the block, `hsBRebr2b`, the block through `a` (`hsB2Zeta0`). -/
noncomputable def hsB1Beta2 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsB2bl' d M N ≫ hsB2T d ≫ hsBaW d ⟶ hsBaX d ≫ hsB2W0t d M N ≫ hsB2C63 d :=
  𝟙 _ ⊗≫ hsB2bl' d M N ◁ ((assocUnit A d.dual (A ⊗ d.dual)).hom ▷ (hsB2T d ≫ hsBaW d)) ⊗≫
    (hsB2bl' d M N ≫ hsBaX d) ◁ (hsBRebr2b d M N P).hom ⊗≫ hsB2Zeta0 d M N ▷ hsB2C63 d ⊗≫ 𝟙 _

set_option maxHeartbeats 400000 in
/-- The two readings agree: `assocNat_insert_demate` for `N`, `hsB2Split` for the block, four interchanges. -/
theorem hsB1Beta_eq (d : TwoDualizableData A) (M N P : A ⟶ A) : hsB1Beta0 d M N = hsB1Beta2 d M N P := by
  have D := assocNat_insert_demate N (𝟙 d.dual) (𝟙 (A ⊗ d.dual))
  calc hsB1Beta0 d M N
      = 𝟙 _ ⊗≫ (unitBlockMerge (N ⊗ₘ 𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).inv ▷ (hsB2T d ≫ hsBaW d) ⊗≫
          (tensorIdLeft A d.dual (M ⊗ₘ 𝟙 d.dual)).inv ▷ (((N ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ hsB2T d ≫ hsBaW d) ⊗≫
          ((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ◁ ((assocUnit A d.dual (A ⊗ d.dual)).hom ▷ (((N ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ hsB2T d ≫ hsBaW d)) ⊗≫
          ((assocNat (𝟙 A) (𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).hom ▷ (hsBaIX d ≫ ((N ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫
            (hsBaX d ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))) ◁ ((assocInvNat N (𝟙 d.dual) (𝟙 (A ⊗ d.dual))).inv ≫ (tensorIdRight N d.dual (A ⊗ d.dual)).hom ▷ hsBaIX d)) ▷ (hsB2T d ≫ hsBaW d) ⊗≫
          (hsBaX d ≫ hsB2W0t d M N) ◁ (hsBRebr2b d M N P).hom ⊗≫ 𝟙 _ := by
        simp only [hsB1Beta0, hsADict8Rebr_eq_hsBRebr2b d M N P, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = 𝟙 _ ⊗≫ (unitBlockMerge (N ⊗ₘ 𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).inv ▷ (hsB2T d ≫ hsBaW d) ⊗≫
          (tensorIdLeft A d.dual (M ⊗ₘ 𝟙 d.dual)).inv ▷ (((N ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ hsB2T d ≫ hsBaW d) ⊗≫
          ((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ◁ ((assocUnit A d.dual (A ⊗ d.dual)).hom ▷ (((N ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ hsB2T d ≫ hsBaW d)) ⊗≫
          ((((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ hsBaX d) ◁ ((assocInvNat N (𝟙 d.dual) (𝟙 (A ⊗ d.dual))).inv ≫ (tensorIdRight N d.dual (A ⊗ d.dual)).hom ▷ hsBaIX d) ≫
            (assocNat (𝟙 A) (𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).hom ▷ ((N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ hsBaIX d)) ▷ (hsB2T d ≫ hsBaW d) ⊗≫
          (hsBaX d ≫ hsB2W0t d M N) ◁ (hsBRebr2b d M N P).hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (assocNat (𝟙 A) (𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).hom ((assocInvNat N (𝟙 d.dual) (𝟙 (A ⊗ d.dual))).inv ≫ (tensorIdRight N d.dual (A ⊗ d.dual)).hom ▷ hsBaIX d)]
    _ = 𝟙 _ ⊗≫ (unitBlockMerge (N ⊗ₘ 𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).inv ▷ (hsB2T d ≫ hsBaW d) ⊗≫
          (tensorIdLeft A d.dual (M ⊗ₘ 𝟙 d.dual)).inv ▷ (((N ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ hsB2T d ≫ hsBaW d) ⊗≫
          ((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ◁ (((λ_ ((N ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))).inv ≫ (assocUnit A d.dual (A ⊗ d.dual)).hom ▷ ((N ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ (α_ _ _ _).hom ≫
            assoc A d.dual (A ⊗ d.dual) ◁ (assocInvNat N (𝟙 d.dual) (𝟙 (A ⊗ d.dual))).inv) ▷ (hsB2T d ≫ hsBaW d)) ⊗≫
          (((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ hsBaX d) ◁ (((tensorIdRight N d.dual (A ⊗ d.dual)).hom ▷ hsBaIX d) ▷ (hsB2T d ≫ hsBaW d)) ⊗≫
          (assocNat (𝟙 A) (𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).hom ▷ ((N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ hsBaIX d ≫ hsB2T d ≫ hsBaW d) ⊗≫
          (hsBaX d ≫ hsB2W0t d M N) ◁ (hsBRebr2b d M N P).hom ⊗≫ 𝟙 _ := by
        simp only [bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = 𝟙 _ ⊗≫ (unitBlockMerge (N ⊗ₘ 𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).inv ▷ (hsB2T d ≫ hsBaW d) ⊗≫
          (tensorIdLeft A d.dual (M ⊗ₘ 𝟙 d.dual)).inv ▷ (((N ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ hsB2T d ≫ hsBaW d) ⊗≫
          ((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ◁ (((ρ_ ((N ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))).inv ≫ ((N ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ◁ (assocUnit A d.dual (A ⊗ d.dual)).hom ≫ (α_ _ _ _).inv ≫
            (assocNat N (𝟙 d.dual) (𝟙 (A ⊗ d.dual))).hom ▷ assocInv A d.dual (A ⊗ d.dual) ≫ (α_ _ _ _).hom) ▷ (hsB2T d ≫ hsBaW d)) ⊗≫
          (((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ hsBaX d) ◁ (((tensorIdRight N d.dual (A ⊗ d.dual)).hom ▷ hsBaIX d) ▷ (hsB2T d ≫ hsBaW d)) ⊗≫
          (assocNat (𝟙 A) (𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).hom ▷ ((N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ hsBaIX d ≫ hsB2T d ≫ hsBaW d) ⊗≫
          (hsBaX d ≫ hsB2W0t d M N) ◁ (hsBRebr2b d M N P).hom ⊗≫ 𝟙 _ := by
        rw [← D]
    _ = 𝟙 _ ⊗≫ (unitBlockMerge (N ⊗ₘ 𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).inv ▷ (hsB2T d ≫ hsBaW d) ⊗≫
          ((tensorIdLeft A d.dual (M ⊗ₘ 𝟙 d.dual)).inv ▷ (((N ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ hsB2T d ≫ hsBaW d) ≫
            ((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ◁ (((ρ_ ((N ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))).inv ≫ ((N ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ◁ (assocUnit A d.dual (A ⊗ d.dual)).hom ≫ (α_ _ _ _).inv ≫
              (assocNat N (𝟙 d.dual) (𝟙 (A ⊗ d.dual))).hom ▷ hsBaIX d ≫ (α_ _ _ _).hom ≫ hsBaX d ◁ ((tensorIdRight N d.dual (A ⊗ d.dual)).hom ▷ hsBaIX d)) ▷ (hsB2T d ≫ hsBaW d))) ⊗≫
          (assocNat (𝟙 A) (𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).hom ▷ ((N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ hsBaIX d ≫ hsB2T d ≫ hsBaW d) ⊗≫
          (hsBaX d ≫ hsB2W0t d M N) ◁ (hsBRebr2b d M N P).hom ⊗≫ 𝟙 _ := by
        simp only [bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = 𝟙 _ ⊗≫ (unitBlockMerge (N ⊗ₘ 𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).inv ▷ (hsB2T d ≫ hsBaW d) ⊗≫
          ((𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ◁ (((ρ_ ((N ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))).inv ≫ ((N ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ◁ (assocUnit A d.dual (A ⊗ d.dual)).hom ≫ (α_ _ _ _).inv ≫
              (assocNat N (𝟙 d.dual) (𝟙 (A ⊗ d.dual))).hom ▷ hsBaIX d ≫ (α_ _ _ _).hom ≫ hsBaX d ◁ ((tensorIdRight N d.dual (A ⊗ d.dual)).hom ▷ hsBaIX d)) ▷ (hsB2T d ≫ hsBaW d)) ≫
            (tensorIdLeft A d.dual (M ⊗ₘ 𝟙 d.dual)).inv ▷ ((hsBaX d ≫ ((N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ hsBaIX d)) ≫ hsB2T d ≫ hsBaW d)) ⊗≫
          (assocNat (𝟙 A) (𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).hom ▷ ((N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ hsBaIX d ≫ hsB2T d ≫ hsBaW d) ⊗≫
          (hsBaX d ≫ hsB2W0t d M N) ◁ (hsBRebr2b d M N P).hom ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((unitBlockMerge (N ⊗ₘ 𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).inv ▷ (hsB2T d ≫ hsBaW d) ≫
            ((𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ ((N ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ◁ ((λ_ (hsB2T d ≫ hsBaW d)).inv ≫ (assocUnit A d.dual (A ⊗ d.dual)).hom ▷ (hsB2T d ≫ hsBaW d))) ⊗≫
          (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ◁ ((assocNat N (𝟙 d.dual) (𝟙 (A ⊗ d.dual))).hom ▷ (hsBaIX d ≫ hsB2T d ≫ hsBaW d)) ⊗≫
          ((𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ hsBaX d) ◁ (((tensorIdRight N d.dual (A ⊗ d.dual)).hom ▷ hsBaIX d) ▷ (hsB2T d ≫ hsBaW d)) ⊗≫
          (tensorIdLeft A d.dual (M ⊗ₘ 𝟙 d.dual)).inv ▷ (hsBaX d ≫ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ hsBaIX d ≫ hsB2T d ≫ hsBaW d) ⊗≫
          (assocNat (𝟙 A) (𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).hom ▷ ((N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ hsBaIX d ≫ hsB2T d ≫ hsBaW d) ⊗≫
          (hsBaX d ≫ hsB2W0t d M N) ◁ (hsBRebr2b d M N P).hom ⊗≫ 𝟙 _ := by
        simp only [bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = 𝟙 _ ⊗≫ (hsB2bl' d M N ◁ ((λ_ (hsB2T d ≫ hsBaW d)).inv ≫ (assocUnit A d.dual (A ⊗ d.dual)).hom ▷ (hsB2T d ≫ hsBaW d)) ≫
            (unitBlockMerge (N ⊗ₘ 𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).inv ▷ ((hsBaX d ≫ hsBaIX d) ≫ (hsB2T d ≫ hsBaW d))) ⊗≫
          (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ◁ ((assocNat N (𝟙 d.dual) (𝟙 (A ⊗ d.dual))).hom ▷ (hsBaIX d ≫ hsB2T d ≫ hsBaW d)) ⊗≫
          ((𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ hsBaX d) ◁ (((tensorIdRight N d.dual (A ⊗ d.dual)).hom ▷ hsBaIX d) ▷ (hsB2T d ≫ hsBaW d)) ⊗≫
          (tensorIdLeft A d.dual (M ⊗ₘ 𝟙 d.dual)).inv ▷ (hsBaX d ≫ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ hsBaIX d ≫ hsB2T d ≫ hsBaW d) ⊗≫
          (assocNat (𝟙 A) (𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).hom ▷ ((N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ hsBaIX d ≫ hsB2T d ≫ hsBaW d) ⊗≫
          (hsBaX d ≫ hsB2W0t d M N) ◁ (hsBRebr2b d M N P).hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (unitBlockMerge (N ⊗ₘ 𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).inv ((λ_ (hsB2T d ≫ hsBaW d)).inv ≫ (assocUnit A d.dual (A ⊗ d.dual)).hom ▷ (hsB2T d ≫ hsBaW d))]
    _ = 𝟙 _ ⊗≫ hsB2bl' d M N ◁ ((λ_ (hsB2T d ≫ hsBaW d)).inv ≫ (assocUnit A d.dual (A ⊗ d.dual)).hom ▷ (hsB2T d ≫ hsBaW d)) ⊗≫
          (hsB2SplitL d M N ▷ ((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual) ≫ (braid ((A ⊗ d.dual) ⊗ A) d.dual) ≫ (assocInv d.dual (A ⊗ d.dual) A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A))) ≫
            (hsBaX d ≫ hsB2W0t d M N) ◁ (hsBRebr2b d M N P).hom) ⊗≫ 𝟙 _ := by
        simp only [hsB2SplitL, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = 𝟙 _ ⊗≫ hsB2bl' d M N ◁ ((λ_ (hsB2T d ≫ hsBaW d)).inv ≫ (assocUnit A d.dual (A ⊗ d.dual)).hom ▷ (hsB2T d ≫ hsBaW d)) ⊗≫
          ((hsB2bl' d M N ≫ hsBaX d) ◁ (hsBRebr2b d M N P).hom ≫ hsB2SplitL d M N ▷ hsB2C63 d) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (hsB2SplitL d M N) (hsBRebr2b d M N P).hom]
    _ = _ := by
        rw [hsB2Split]
        simp only [hsB1Beta2, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
        bicategory

/-- `hsB1Tau` with the sinks first: `hsBSufIso` on the sinks, then `hsB1Beta2`. -/
theorem hsB1Tau_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsB1Tau d M N P = 𝟙 _ ⊗≫ (hsB2bl' d M N ≫ hsB2T d) ◁ (hsBSufIso d).hom ⊗≫ hsB1Beta2 d M N P ▷ hsBSufE d ⊗≫ 𝟙 _ := by
  calc hsB1Tau d M N P
      = 𝟙 _ ⊗≫ hsB2bl' d M N ◁ ((assocUnit A d.dual (A ⊗ d.dual)).hom ▷ (hsB2T d ≫ hsBHandSuf d) ≫ (hsBaX d ≫ hsBaIX d) ◁ (hsB2T d ◁ (hsBSufIso d).hom)) ⊗≫
          (hsB2bl' d M N ≫ hsBaX d) ◁ ((hsBRebr2b d M N P).hom ▷ hsBSufE d) ⊗≫ hsB2Zeta0 d M N ▷ hsB2SufE d ⊗≫ 𝟙 _ := by
        simp only [hsB1Tau, hsB2SufIso, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = 𝟙 _ ⊗≫ hsB2bl' d M N ◁ (𝟙 _ ◁ (hsB2T d ◁ (hsBSufIso d).hom) ≫ (assocUnit A d.dual (A ⊗ d.dual)).hom ▷ (hsB2T d ≫ (hsBaW d ≫ hsBSufE d))) ⊗≫
          (hsB2bl' d M N ≫ hsBaX d) ◁ ((hsBRebr2b d M N P).hom ▷ hsBSufE d) ⊗≫ hsB2Zeta0 d M N ▷ hsB2SufE d ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (assocUnit A d.dual (A ⊗ d.dual)).hom (hsB2T d ◁ (hsBSufIso d).hom)]
    _ = _ := by
        simp only [hsB1Beta2, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
        bicategory

end

end TwoDualizableData

end Cattrace
