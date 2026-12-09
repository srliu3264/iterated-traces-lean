import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.B.Defs
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.Generic
import Cattrace.Bicategory.Monoidal.SlotUnitForms.MergeAssoc
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Jump
import Cattrace.Bicategory.Monoidal.SlotGenericCells

/-!
# The phase-B frame of the hand-stage reading (part P-H)

The hand's prefix/suffix and the engine's as functors of the braid segment (`hsBHandFrameF`, `hsBEngFrameF`), the frame
dictionary natural in the segment (`hsBFrameNat`, `hsBFrame`, `hsB_rung_of_core`), and the dictionaries `hsBDict3 … hsBDict21`
factored through it (`hsBDict_j_eq`). From the G4 sandbox file `proofs/ProofB.lean` (gen_proofB.py); `ctx_change_hom` is in `Support.Generic`.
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

/-! ## The phase-B frame: the hand's prefix/suffix and the engine's, as functors of the braid segment -/

/-- The hand's prefix of the braid segment during B2-B4: the frame, the source `C1`, the box block. -/
abbrev hsBHandPre (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (lunitInv (A ⊗ d.dual)) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((M ⊗ₘ 𝟙 d.dual) ⊗ₘ (N ⊗ₘ 𝟙 d.dual))
/-- The hand's suffix: the sink block and `L_I`. -/
abbrev hsBHandSuf (d : TwoDualizableData A) : ((d.dual ⊗ A) ⊗ (d.dual ⊗ A)) ⟶ unitObj B :=
  (d.ev ⊗ₘ d.ev) ≫ lunit (unitObj B)
/-- The engine's prefix: the events `E8, bp, P, C1, M, N`. -/
abbrev hsBPreE (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual)))
/-- The engine's suffix: the events `E6, Ex`. -/
abbrev hsBSufE (d : TwoDualizableData A) : (d.dual ⊗ (A ⊗ (d.dual ⊗ A))) ⟶ unitObj B :=
  (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev
/-- The associators between the hand's pair-of-pairs stacking and the engine's right-nested one. -/
abbrev hsBaIX (d : TwoDualizableData A) : (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⟶ ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) := (assocInv A d.dual (A ⊗ d.dual))
abbrev hsBaW (d : TwoDualizableData A) : ((d.dual ⊗ A) ⊗ (d.dual ⊗ A)) ⟶ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))) := (assoc d.dual A (d.dual ⊗ A))

/-- The hand's prefix to the engine's prefix followed by `a•` (the pieces `assocUnit`, `assocNat`, `blockUnitMerge` of the dictionaries). -/
noncomputable def hsBPreIso (d : TwoDualizableData A) (M N P : A ⟶ A) : hsBHandPre d M N P ≅ hsBPreE d M N P ≫ hsBaIX d :=
  (ρ_ _).symm ≪≫ whiskerLeftIso _ (assocUnit A d.dual (A ⊗ d.dual)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (lunitInv (A ⊗ d.dual)) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual))) (whiskerRightIso (assocNat M (𝟙 d.dual) (N ⊗ₘ 𝟙 d.dual)) (assocInv A d.dual (A ⊗ d.dual))) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (lunitInv (A ⊗ d.dual)) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) (whiskerRightIso (blockUnitMerge M (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))).symm (assocInv A d.dual (A ⊗ d.dual))) ≪⊗≫ Iso.refl _

/-- The hand's suffix to `a` followed by the engine's suffix (the sink pieces of the dictionaries). -/
noncomputable def hsBSufIso (d : TwoDualizableData A) : hsBHandSuf d ≅ hsBaW d ≫ hsBSufE d :=
  whiskerRightIso (unitBlockMerge d.ev d.ev).symm (lunit (unitObj B)) ≪⊗≫
    whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) (whiskerLeftIso _ (unitorsAgreeIso (B := B)) ≪≫ runitNat d.ev) ≪⊗≫
    whiskerRightIso (whiskerRightIso (tensorIdLeft d.dual A d.ev).symm _ ≪≫ whiskerLeftIso _ (rightTwoUnitor d.dual A) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (assocNat (𝟙 d.dual) (𝟙 A) d.ev) _ ≪≫ α_ _ _ _) d.ev ≪⊗≫
    whiskerLeftIso (assoc d.dual A (d.dual ⊗ A)) (whiskerRightIso (tensorLeftComp d.dual (𝟙 A ⊗ₘ d.ev) (runit A)) d.ev) ≪⊗≫ Iso.refl _

/-- The hand frame as a functor of the braid segment. -/
noncomputable def hsBHandFrameF (d : TwoDualizableData A) (M N P : A ⟶ A) : (((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ⟶ ((d.dual ⊗ A) ⊗ (d.dual ⊗ A))) ⥤ (unitObj B ⟶ unitObj B) :=
  compPairF (constF ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ((d.dual ⊗ A) ⊗ (d.dual ⊗ A)) (hsBHandPre d M N P)) (compPairF (𝟭 _) (constF ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ((d.dual ⊗ A) ⊗ (d.dual ⊗ A)) (hsBHandSuf d)))
/-- The engine frame as a functor of the (hand's) braid segment. -/
noncomputable def hsBEngFrameF (d : TwoDualizableData A) (M N P : A ⟶ A) : (((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ⟶ ((d.dual ⊗ A) ⊗ (d.dual ⊗ A))) ⥤ (unitObj B ⟶ unitObj B) :=
  compPairF (constF ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ((d.dual ⊗ A) ⊗ (d.dual ⊗ A)) (hsBPreE d M N P))
    (compPairF (compPairF (constF ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ((d.dual ⊗ A) ⊗ (d.dual ⊗ A)) (hsBaIX d)) (compPairF (𝟭 _) (constF ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ((d.dual ⊗ A) ⊗ (d.dual ⊗ A)) (hsBaW d))))
      (constF ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ((d.dual ⊗ A) ⊗ (d.dual ⊗ A)) (hsBSufE d)))
/-- The frame dictionary, natural in the braid segment. -/
noncomputable def hsBFrameNat (d : TwoDualizableData A) (M N P : A ⟶ A) : hsBHandFrameF d M N P ≅ hsBEngFrameF d M N P :=
  compPairNatIsoLeft (constSplitNatIso (hsBPreIso d M N P)) _ ≪≫ assocNatIso _ _ _ ≪≫
    compPairNatIsoRight _ (compPairNatIsoRight _ (compPairNatIsoRight _ (constSplitNatIso (hsBSufIso d)) ≪≫ (assocNatIso _ _ _).symm) ≪≫
      (assocNatIso _ _ _).symm)

/-- The frame natural iso on a 2-cell of the segment, written out. -/
theorem hsBFrameNat_naturality (d : TwoDualizableData A) (M N P : A ⟶ A) {t t' : ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ⟶ ((d.dual ⊗ A) ⊗ (d.dual ⊗ A))} (η : t ⟶ t') :
    hsBHandPre d M N P ◁ (η ▷ hsBHandSuf d) ≫ ((hsBFrameNat d M N P).app t').hom =
      ((hsBFrameNat d M N P).app t).hom ≫ hsBPreE d M N P ◁ ((hsBaIX d ◁ (η ▷ hsBaW d)) ▷ hsBSufE d) := by
  have h := (hsBFrameNat d M N P).hom.naturality η
  simp only [hsBHandFrameF, hsBEngFrameF, compPairF_map, compPairF_obj, Functor.id_obj, Functor.id_map, constF, Iso.app_hom,
    id_whiskerRight, whiskerLeft_id, Category.comp_id, Category.id_comp] at h
  exact h

/-- The frame dictionary at a segment, with explicit endpoints. -/
noncomputable def hsBFrame (d : TwoDualizableData A) (M N P : A ⟶ A) (t : ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ⟶ ((d.dual ⊗ A) ⊗ (d.dual ⊗ A))) :
    hsBHandPre d M N P ≫ t ≫ hsBHandSuf d ≅ hsBPreE d M N P ≫ ((hsBaIX d ≫ t ≫ hsBaW d) ≫ hsBSufE d) :=
  (hsBFrameNat d M N P).app t

/-- The frame dictionary written out: the prefix iso, the associator, the suffix iso under the prefix and the segment. -/
theorem hsBFrame_hom (d : TwoDualizableData A) (M N P : A ⟶ A) (t : ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ⟶ ((d.dual ⊗ A) ⊗ (d.dual ⊗ A))) :
    (hsBFrame d M N P t).hom =
      (hsBPreIso d M N P).hom ▷ (t ≫ hsBHandSuf d) ≫ (α_ (hsBPreE d M N P) (hsBaIX d) (t ≫ hsBHandSuf d)).hom ≫
        hsBPreE d M N P ◁ (hsBaIX d ◁ (t ◁ (hsBSufIso d).hom ≫ (α_ t (hsBaW d) (hsBSufE d)).inv) ≫ (α_ (hsBaIX d) (t ≫ hsBaW d) (hsBSufE d)).inv) :=
  rfl

theorem hsBFrame_natural (d : TwoDualizableData A) (M N P : A ⟶ A) {t t' : ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ⟶ ((d.dual ⊗ A) ⊗ (d.dual ⊗ A))} (η : t ⟶ t') :
    hsBHandPre d M N P ◁ (η ▷ hsBHandSuf d) ≫ (hsBFrame d M N P t').hom =
      (hsBFrame d M N P t).hom ≫ hsBPreE d M N P ◁ ((hsBaIX d ◁ (η ▷ hsBaW d)) ▷ hsBSufE d) :=
  hsBFrameNat_naturality d M N P η

/-- A rung of phase B from its core equation on the braid segment. -/
theorem hsB_rung_of_core (d : TwoDualizableData A) (M N P : A ⟶ A) {t t' : ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ⟶ ((d.dual ⊗ A) ⊗ (d.dual ⊗ A))} {c c' : (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⟶ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))} (η : t ⟶ t')
    (R : hsBaIX d ≫ t ≫ hsBaW d ≅ c) (R' : hsBaIX d ≫ t' ≫ hsBaW d ≅ c') (κ : c ⟶ c')
    (core : hsBaIX d ◁ (η ▷ hsBaW d) ≫ R'.hom = R.hom ≫ κ) :
    hsBHandPre d M N P ◁ (η ▷ hsBHandSuf d) ≫ (hsBFrame d M N P t').hom ≫ hsBPreE d M N P ◁ (R'.hom ▷ hsBSufE d) =
      (hsBFrame d M N P t).hom ≫ hsBPreE d M N P ◁ (R.hom ▷ hsBSufE d) ≫ hsBPreE d M N P ◁ (κ ▷ hsBSufE d) := by
  rw [← Category.assoc, hsBFrame_natural, Category.assoc, ← whiskerLeft_comp, ← comp_whiskerRight, core, comp_whiskerRight,
    whiskerLeft_comp]

/-- `hsBDict3` factored through the frame dictionary and its `rebr` piece. -/
theorem hsBDict3_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsBDict3 d M N P =
      (⊗𝟙 : hsBHand3 d M N P ≅ hsBHandPre d M N P ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual) ≫ (braid ((A ⊗ d.dual) ⊗ A) d.dual) ≫ (assocInv d.dual (A ⊗ d.dual) A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≫ hsBHandSuf d) ≪≫ hsBFrame d M N P ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual) ≫ (braid ((A ⊗ d.dual) ⊗ A) d.dual) ≫ (assocInv d.dual (A ⊗ d.dual) A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≪≫
        (⊗𝟙 : hsBPreE d M N P ≫ ((hsBaIX d ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual) ≫ (braid ((A ⊗ d.dual) ⊗ A) d.dual) ≫ (assocInv d.dual (A ⊗ d.dual) A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≫ hsBaW d) ≫ hsBSufE d) ≅ hsBPreE d M N P ≫ ((((assocInv A d.dual (A ⊗ d.dual))) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual) ≫ (braid ((A ⊗ d.dual) ⊗ A) d.dual) ≫ (assocInv d.dual (A ⊗ d.dual) A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A) ≫ ((assoc d.dual A (d.dual ⊗ A)))) ≫ hsBSufE d)) ≪≫
        whiskerLeftIso (hsBPreE d M N P) (whiskerRightIso (hsBRebr3 d M N P) (hsBSufE d)) ≪≫
        (⊗𝟙 : hsBPreE d M N P ≫ ((((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ (assocInv A (d.dual ⊗ A) d.dual)) ≫ ((braid (A ⊗ (d.dual ⊗ A)) d.dual) ≫ (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) ≫ hsBSufE d) ≅ hsBWord5 d M N P) := by
  ext
  simp only [hsBDict3, hsBFrame_hom, hsBPreIso, hsBSufIso, Iso.trans_hom, Iso.symm_hom, bicategoricalIsoComp, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- `hsBDict4` factored through the frame dictionary and its `rebr` piece. -/
theorem hsBDict4_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsBDict4 d M N P =
      (⊗𝟙 : hsBHand4 d M N P ≅ hsBHandPre d M N P ≫ ((assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ braid d.dual (A ⊗ d.dual)) ≫ (assocInv A (A ⊗ d.dual) d.dual) ≫ (braid A (A ⊗ d.dual) ⊗ₘ 𝟙 d.dual) ≫ (braid ((A ⊗ d.dual) ⊗ A) d.dual) ≫ (assocInv d.dual (A ⊗ d.dual) A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≫ hsBHandSuf d) ≪≫ hsBFrame d M N P ((assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ braid d.dual (A ⊗ d.dual)) ≫ (assocInv A (A ⊗ d.dual) d.dual) ≫ (braid A (A ⊗ d.dual) ⊗ₘ 𝟙 d.dual) ≫ (braid ((A ⊗ d.dual) ⊗ A) d.dual) ≫ (assocInv d.dual (A ⊗ d.dual) A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≪≫
        (⊗𝟙 : hsBPreE d M N P ≫ ((hsBaIX d ≫ ((assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ braid d.dual (A ⊗ d.dual)) ≫ (assocInv A (A ⊗ d.dual) d.dual) ≫ (braid A (A ⊗ d.dual) ⊗ₘ 𝟙 d.dual) ≫ (braid ((A ⊗ d.dual) ⊗ A) d.dual) ≫ (assocInv d.dual (A ⊗ d.dual) A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≫ hsBaW d) ≫ hsBSufE d) ≅ hsBPreE d M N P ≫ ((((assocInv A d.dual (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ braid d.dual (A ⊗ d.dual)) ≫ (assocInv A (A ⊗ d.dual) d.dual) ≫ (braid A (A ⊗ d.dual) ⊗ₘ 𝟙 d.dual) ≫ (braid ((A ⊗ d.dual) ⊗ A) d.dual) ≫ (assocInv d.dual (A ⊗ d.dual) A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A) ≫ ((assoc d.dual A (d.dual ⊗ A)))) ≫ hsBSufE d)) ≪≫
        whiskerLeftIso (hsBPreE d M N P) (whiskerRightIso (hsBRebr4 d M N P) (hsBSufE d)) ≪≫
        (⊗𝟙 : hsBPreE d M N P ≫ (((𝟙 A ⊗ₘ ((braid d.dual (A ⊗ d.dual)) ≫ (assoc A d.dual d.dual))) ≫ ((((𝟙 A ⊗ₘ (assocInv A d.dual d.dual)) ≫ (assocInv A (A ⊗ d.dual) d.dual)) ≫ ((braid A (A ⊗ d.dual)) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ (assocInv A (d.dual ⊗ A) d.dual)) ≫ ((braid (A ⊗ (d.dual ⊗ A)) d.dual) ≫ (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) ≫ hsBSufE d) ≅ hsBWord6 d M N P) := by
  ext
  simp only [hsBDict4, hsBFrame_hom, hsBPreIso, hsBSufIso, Iso.trans_hom, Iso.symm_hom, bicategoricalIsoComp, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- `hsBDict5` factored through the frame dictionary and its `rebr` piece. -/
theorem hsBDict5_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsBDict5 d M N P =
      (⊗𝟙 : hsBHand5 d M N P ≅ hsBHandPre d M N P ≫ ((assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ braid d.dual (A ⊗ d.dual)) ≫ (assocInv A (A ⊗ d.dual) d.dual) ≫ (braid A (A ⊗ d.dual) ⊗ₘ 𝟙 d.dual) ≫ (assoc (A ⊗ d.dual) A d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ braid A d.dual) ≫ (assocInv (A ⊗ d.dual) d.dual A) ≫ (braid (A ⊗ d.dual) d.dual ⊗ₘ 𝟙 A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≫ hsBHandSuf d) ≪≫ hsBFrame d M N P ((assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ braid d.dual (A ⊗ d.dual)) ≫ (assocInv A (A ⊗ d.dual) d.dual) ≫ (braid A (A ⊗ d.dual) ⊗ₘ 𝟙 d.dual) ≫ (assoc (A ⊗ d.dual) A d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ braid A d.dual) ≫ (assocInv (A ⊗ d.dual) d.dual A) ≫ (braid (A ⊗ d.dual) d.dual ⊗ₘ 𝟙 A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≪≫
        (⊗𝟙 : hsBPreE d M N P ≫ ((hsBaIX d ≫ ((assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ braid d.dual (A ⊗ d.dual)) ≫ (assocInv A (A ⊗ d.dual) d.dual) ≫ (braid A (A ⊗ d.dual) ⊗ₘ 𝟙 d.dual) ≫ (assoc (A ⊗ d.dual) A d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ braid A d.dual) ≫ (assocInv (A ⊗ d.dual) d.dual A) ≫ (braid (A ⊗ d.dual) d.dual ⊗ₘ 𝟙 A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≫ hsBaW d) ≫ hsBSufE d) ≅ hsBPreE d M N P ≫ ((((assocInv A d.dual (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ braid d.dual (A ⊗ d.dual)) ≫ (assocInv A (A ⊗ d.dual) d.dual) ≫ (braid A (A ⊗ d.dual) ⊗ₘ 𝟙 d.dual) ≫ (assoc (A ⊗ d.dual) A d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ braid A d.dual) ≫ (assocInv (A ⊗ d.dual) d.dual A) ≫ (braid (A ⊗ d.dual) d.dual ⊗ₘ 𝟙 A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A) ≫ ((assoc d.dual A (d.dual ⊗ A)))) ≫ hsBSufE d)) ≪≫
        whiskerLeftIso (hsBPreE d M N P) (whiskerRightIso (hsBRebr5 d M N P) (hsBSufE d)) ≪≫
        (⊗𝟙 : hsBPreE d M N P ≫ (((𝟙 A ⊗ₘ ((braid d.dual (A ⊗ d.dual)) ≫ (assoc A d.dual d.dual))) ≫ ((((𝟙 A ⊗ₘ (assocInv A d.dual d.dual)) ≫ (assocInv A (A ⊗ d.dual) d.dual)) ≫ ((braid A (A ⊗ d.dual)) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ≫ ((((assocInv A d.dual (d.dual ⊗ A)) ≫ (assocInv (A ⊗ d.dual) d.dual A)) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))) ≫ hsBSufE d) ≅ hsBWord7 d M N P) := by
  ext
  simp only [hsBDict5, hsBFrame_hom, hsBPreIso, hsBSufIso, Iso.trans_hom, Iso.symm_hom, bicategoricalIsoComp, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- `hsBDict6` factored through the frame dictionary and its `rebr` piece. -/
theorem hsBDict6_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsBDict6 d M N P =
      (⊗𝟙 : hsBHand6 d M N P ≅ hsBHandPre d M N P ≫ ((assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ braid d.dual (A ⊗ d.dual)) ≫ (assocInv A (A ⊗ d.dual) d.dual) ≫ (assoc A (A ⊗ d.dual) d.dual) ≫ (braid A ((A ⊗ d.dual) ⊗ d.dual)) ≫ (assoc (A ⊗ d.dual) d.dual A) ≫ (assocInv (A ⊗ d.dual) d.dual A) ≫ (braid (A ⊗ d.dual) d.dual ⊗ₘ 𝟙 A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≫ hsBHandSuf d) ≪≫ hsBFrame d M N P ((assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ braid d.dual (A ⊗ d.dual)) ≫ (assocInv A (A ⊗ d.dual) d.dual) ≫ (assoc A (A ⊗ d.dual) d.dual) ≫ (braid A ((A ⊗ d.dual) ⊗ d.dual)) ≫ (assoc (A ⊗ d.dual) d.dual A) ≫ (assocInv (A ⊗ d.dual) d.dual A) ≫ (braid (A ⊗ d.dual) d.dual ⊗ₘ 𝟙 A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≪≫
        (⊗𝟙 : hsBPreE d M N P ≫ ((hsBaIX d ≫ ((assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ braid d.dual (A ⊗ d.dual)) ≫ (assocInv A (A ⊗ d.dual) d.dual) ≫ (assoc A (A ⊗ d.dual) d.dual) ≫ (braid A ((A ⊗ d.dual) ⊗ d.dual)) ≫ (assoc (A ⊗ d.dual) d.dual A) ≫ (assocInv (A ⊗ d.dual) d.dual A) ≫ (braid (A ⊗ d.dual) d.dual ⊗ₘ 𝟙 A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≫ hsBaW d) ≫ hsBSufE d) ≅ hsBPreE d M N P ≫ ((((assocInv A d.dual (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ braid d.dual (A ⊗ d.dual)) ≫ (assocInv A (A ⊗ d.dual) d.dual) ≫ (assoc A (A ⊗ d.dual) d.dual) ≫ (braid A ((A ⊗ d.dual) ⊗ d.dual)) ≫ (assoc (A ⊗ d.dual) d.dual A) ≫ (assocInv (A ⊗ d.dual) d.dual A) ≫ (braid (A ⊗ d.dual) d.dual ⊗ₘ 𝟙 A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A) ≫ ((assoc d.dual A (d.dual ⊗ A)))) ≫ hsBSufE d)) ≪≫
        whiskerLeftIso (hsBPreE d M N P) (whiskerRightIso (hsBRebr6 d M N P) (hsBSufE d)) ≪≫
        (⊗𝟙 : hsBPreE d M N P ≫ (((𝟙 A ⊗ₘ ((braid d.dual (A ⊗ d.dual)) ≫ (assoc A d.dual d.dual))) ≫ ((braid A (A ⊗ (d.dual ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ d.dual) A) ≫ (𝟙 A ⊗ₘ (assoc d.dual d.dual A)))) ≫ ((((assocInv A d.dual (d.dual ⊗ A)) ≫ (assocInv (A ⊗ d.dual) d.dual A)) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))) ≫ hsBSufE d) ≅ hsBWord8 d M N P) := by
  ext
  simp only [hsBDict6, hsBFrame_hom, hsBPreIso, hsBSufIso, Iso.trans_hom, Iso.symm_hom, bicategoricalIsoComp, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- `hsBDict7` factored through the frame dictionary and its `rebr` piece. -/
theorem hsBDict7_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsBDict7 d M N P =
      (⊗𝟙 : hsBHand7 d M N P ≅ hsBHandPre d M N P ≫ ((assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ braid d.dual (A ⊗ d.dual)) ≫ (braid A ((A ⊗ d.dual) ⊗ d.dual)) ≫ (assoc (A ⊗ d.dual) d.dual A) ≫ (assocInv (A ⊗ d.dual) d.dual A) ≫ (braid (A ⊗ d.dual) d.dual ⊗ₘ 𝟙 A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≫ hsBHandSuf d) ≪≫ hsBFrame d M N P ((assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ braid d.dual (A ⊗ d.dual)) ≫ (braid A ((A ⊗ d.dual) ⊗ d.dual)) ≫ (assoc (A ⊗ d.dual) d.dual A) ≫ (assocInv (A ⊗ d.dual) d.dual A) ≫ (braid (A ⊗ d.dual) d.dual ⊗ₘ 𝟙 A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≪≫
        (⊗𝟙 : hsBPreE d M N P ≫ ((hsBaIX d ≫ ((assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ braid d.dual (A ⊗ d.dual)) ≫ (braid A ((A ⊗ d.dual) ⊗ d.dual)) ≫ (assoc (A ⊗ d.dual) d.dual A) ≫ (assocInv (A ⊗ d.dual) d.dual A) ≫ (braid (A ⊗ d.dual) d.dual ⊗ₘ 𝟙 A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≫ hsBaW d) ≫ hsBSufE d) ≅ hsBPreE d M N P ≫ ((((assocInv A d.dual (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ braid d.dual (A ⊗ d.dual)) ≫ (braid A ((A ⊗ d.dual) ⊗ d.dual)) ≫ (assoc (A ⊗ d.dual) d.dual A) ≫ (assocInv (A ⊗ d.dual) d.dual A) ≫ (braid (A ⊗ d.dual) d.dual ⊗ₘ 𝟙 A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A) ≫ ((assoc d.dual A (d.dual ⊗ A)))) ≫ hsBSufE d)) ≪≫
        whiskerLeftIso (hsBPreE d M N P) (whiskerRightIso (hsBRebr7 d M N P) (hsBSufE d)) ≪≫
        (⊗𝟙 : hsBPreE d M N P ≫ (((𝟙 A ⊗ₘ ((braid d.dual (A ⊗ d.dual)) ≫ (assoc A d.dual d.dual))) ≫ ((braid A (A ⊗ (d.dual ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ d.dual) A) ≫ (𝟙 A ⊗ₘ (assoc d.dual d.dual A)))) ≫ ((((assocInv A d.dual (d.dual ⊗ A)) ≫ (assocInv (A ⊗ d.dual) d.dual A)) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))) ≫ hsBSufE d) ≅ hsBWord8 d M N P) := by
  ext
  simp only [hsBDict7, hsBFrame_hom, hsBPreIso, hsBSufIso, Iso.trans_hom, Iso.symm_hom, bicategoricalIsoComp, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- `hsBDict8` factored through the frame dictionary and its `rebr` piece. -/
theorem hsBDict8_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsBDict8 d M N P =
      (⊗𝟙 : hsBHand8 d M N P ≅ hsBHandPre d M N P ≫ ((assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ braid d.dual (A ⊗ d.dual)) ≫ (braid A ((A ⊗ d.dual) ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) d.dual ⊗ₘ 𝟙 A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≫ hsBHandSuf d) ≪≫ hsBFrame d M N P ((assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ braid d.dual (A ⊗ d.dual)) ≫ (braid A ((A ⊗ d.dual) ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) d.dual ⊗ₘ 𝟙 A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≪≫
        (⊗𝟙 : hsBPreE d M N P ≫ ((hsBaIX d ≫ ((assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ braid d.dual (A ⊗ d.dual)) ≫ (braid A ((A ⊗ d.dual) ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) d.dual ⊗ₘ 𝟙 A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≫ hsBaW d) ≫ hsBSufE d) ≅ hsBPreE d M N P ≫ ((((assocInv A d.dual (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ braid d.dual (A ⊗ d.dual)) ≫ (braid A ((A ⊗ d.dual) ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) d.dual ⊗ₘ 𝟙 A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A) ≫ ((assoc d.dual A (d.dual ⊗ A)))) ≫ hsBSufE d)) ≪≫
        whiskerLeftIso (hsBPreE d M N P) (whiskerRightIso (hsBRebr8 d M N P) (hsBSufE d)) ≪≫
        (⊗𝟙 : hsBPreE d M N P ≫ (((𝟙 A ⊗ₘ ((braid d.dual (A ⊗ d.dual)) ≫ (assoc A d.dual d.dual))) ≫ ((braid A (A ⊗ (d.dual ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ d.dual) A) ≫ (𝟙 A ⊗ₘ (assoc d.dual d.dual A)))) ≫ ((((assocInv A d.dual (d.dual ⊗ A)) ≫ (assocInv (A ⊗ d.dual) d.dual A)) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))) ≫ hsBSufE d) ≅ hsBWord8 d M N P) := by
  ext
  simp only [hsBDict8, hsBFrame_hom, hsBPreIso, hsBSufIso, Iso.trans_hom, Iso.symm_hom, bicategoricalIsoComp, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- `hsBDict9` factored through the frame dictionary and its `rebr` piece. -/
theorem hsBDict9_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsBDict9 d M N P =
      (⊗𝟙 : hsBHand9 d M N P ≅ hsBHandPre d M N P ≫ ((assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ braid d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ braid (A ⊗ d.dual) d.dual) ≫ (braid A (d.dual ⊗ (A ⊗ d.dual))) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≫ hsBHandSuf d) ≪≫ hsBFrame d M N P ((assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ braid d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ braid (A ⊗ d.dual) d.dual) ≫ (braid A (d.dual ⊗ (A ⊗ d.dual))) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≪≫
        (⊗𝟙 : hsBPreE d M N P ≫ ((hsBaIX d ≫ ((assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ braid d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ braid (A ⊗ d.dual) d.dual) ≫ (braid A (d.dual ⊗ (A ⊗ d.dual))) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≫ hsBaW d) ≫ hsBSufE d) ≅ hsBPreE d M N P ≫ ((((assocInv A d.dual (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ braid d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ braid (A ⊗ d.dual) d.dual) ≫ (braid A (d.dual ⊗ (A ⊗ d.dual))) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A) ≫ ((assoc d.dual A (d.dual ⊗ A)))) ≫ hsBSufE d)) ≪≫
        whiskerLeftIso (hsBPreE d M N P) (whiskerRightIso (hsBRebr9 d M N P) (hsBSufE d)) ≪≫
        (⊗𝟙 : hsBPreE d M N P ≫ (((𝟙 A ⊗ₘ ((braid d.dual (A ⊗ d.dual)) ≫ (assoc A d.dual d.dual))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) ≫ ((braid A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))) ≫ hsBSufE d) ≅ hsBWord9 d M N P) := by
  ext
  simp only [hsBDict9, hsBFrame_hom, hsBPreIso, hsBSufIso, Iso.trans_hom, Iso.symm_hom, bicategoricalIsoComp, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- `hsBDict10` factored through the frame dictionary and its `rebr` piece. -/
theorem hsBDict10_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsBDict10 d M N P =
      (⊗𝟙 : hsBHand10 d M N P ≅ hsBHandPre d M N P ≫ ((assoc A d.dual (A ⊗ d.dual)) ≫ (braid A (d.dual ⊗ (A ⊗ d.dual))) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≫ hsBHandSuf d) ≪≫ hsBFrame d M N P ((assoc A d.dual (A ⊗ d.dual)) ≫ (braid A (d.dual ⊗ (A ⊗ d.dual))) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≪≫
        (⊗𝟙 : hsBPreE d M N P ≫ ((hsBaIX d ≫ ((assoc A d.dual (A ⊗ d.dual)) ≫ (braid A (d.dual ⊗ (A ⊗ d.dual))) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≫ hsBaW d) ≫ hsBSufE d) ≅ hsBPreE d M N P ≫ ((((assocInv A d.dual (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)) ≫ (braid A (d.dual ⊗ (A ⊗ d.dual))) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A) ≫ ((assoc d.dual A (d.dual ⊗ A)))) ≫ hsBSufE d)) ≪≫
        whiskerLeftIso (hsBPreE d M N P) (whiskerRightIso (hsBRebr10 d M N P) (hsBSufE d)) ≪≫
        (⊗𝟙 : hsBPreE d M N P ≫ ((((braid A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))) ≫ hsBSufE d) ≅ hsBWord10 d M N P) := by
  ext
  simp only [hsBDict10, hsBFrame_hom, hsBPreIso, hsBSufIso, Iso.trans_hom, Iso.symm_hom, bicategoricalIsoComp, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- `hsBDict11` factored through the frame dictionary and its `rebr` piece. -/
theorem hsBDict11_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsBDict11 d M N P =
      (⊗𝟙 : hsBHand11 d M N P ≅ hsBHandPre d M N P ≫ ((assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ (braid A ((d.dual ⊗ A) ⊗ d.dual)) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≫ hsBHandSuf d) ≪≫ hsBFrame d M N P ((assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ (braid A ((d.dual ⊗ A) ⊗ d.dual)) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≪≫
        (⊗𝟙 : hsBPreE d M N P ≫ ((hsBaIX d ≫ ((assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ (braid A ((d.dual ⊗ A) ⊗ d.dual)) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≫ hsBaW d) ≫ hsBSufE d) ≅ hsBPreE d M N P ≫ ((((assocInv A d.dual (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ (braid A ((d.dual ⊗ A) ⊗ d.dual)) ≫ (assoc (d.dual ⊗ A) d.dual A) ≫ ((assoc d.dual A (d.dual ⊗ A)))) ≫ hsBSufE d)) ≪≫
        whiskerLeftIso (hsBPreE d M N P) (whiskerRightIso (hsBRebr11 d M N P) (hsBSufE d)) ≪≫
        (⊗𝟙 : hsBPreE d M N P ≫ ((((braid A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))) ≫ hsBSufE d) ≅ hsBWord10 d M N P) := by
  ext
  simp only [hsBDict11, hsBFrame_hom, hsBPreIso, hsBSufIso, Iso.trans_hom, Iso.symm_hom, bicategoricalIsoComp, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- `hsBDict12` factored through the frame dictionary and its `rebr` piece. -/
theorem hsBDict12_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsBDict12 d M N P =
      (⊗𝟙 : hsBHand12 d M N P ≅ hsBHandPre d M N P ≫ ((assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ (𝟙 A ⊗ₘ braid (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (braid A ((d.dual ⊗ A) ⊗ d.dual)) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≫ hsBHandSuf d) ≪≫ hsBFrame d M N P ((assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ (𝟙 A ⊗ₘ braid (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (braid A ((d.dual ⊗ A) ⊗ d.dual)) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≪≫
        (⊗𝟙 : hsBPreE d M N P ≫ ((hsBaIX d ≫ ((assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ (𝟙 A ⊗ₘ braid (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (braid A ((d.dual ⊗ A) ⊗ d.dual)) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≫ hsBaW d) ≫ hsBSufE d) ≅ hsBPreE d M N P ≫ ((((assocInv A d.dual (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ (𝟙 A ⊗ₘ braid (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (braid A ((d.dual ⊗ A) ⊗ d.dual)) ≫ (assoc (d.dual ⊗ A) d.dual A) ≫ ((assoc d.dual A (d.dual ⊗ A)))) ≫ hsBSufE d)) ≪≫
        whiskerLeftIso (hsBPreE d M N P) (whiskerRightIso (hsBRebr12 d M N P) (hsBSufE d)) ≪≫
        (⊗𝟙 : hsBPreE d M N P ≫ (((𝟙 A ⊗ₘ ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual))) ≫ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) ≫ ((braid A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))) ≫ hsBSufE d) ≅ hsBWord11 d M N P) := by
  ext
  simp only [hsBDict12, hsBFrame_hom, hsBPreIso, hsBSufIso, Iso.trans_hom, Iso.symm_hom, bicategoricalIsoComp, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- `hsBDict13` factored through the frame dictionary and its `rebr` piece. -/
theorem hsBDict13_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsBDict13 d M N P =
      (⊗𝟙 : hsBHand13 d M N P ≅ hsBHandPre d M N P ≫ ((assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ (𝟙 A ⊗ₘ braid (d.dual ⊗ A) d.dual) ≫ (braid A (d.dual ⊗ (d.dual ⊗ A))) ≫ (braid d.dual (d.dual ⊗ A) ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≫ hsBHandSuf d) ≪≫ hsBFrame d M N P ((assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ (𝟙 A ⊗ₘ braid (d.dual ⊗ A) d.dual) ≫ (braid A (d.dual ⊗ (d.dual ⊗ A))) ≫ (braid d.dual (d.dual ⊗ A) ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≪≫
        (⊗𝟙 : hsBPreE d M N P ≫ ((hsBaIX d ≫ ((assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ (𝟙 A ⊗ₘ braid (d.dual ⊗ A) d.dual) ≫ (braid A (d.dual ⊗ (d.dual ⊗ A))) ≫ (braid d.dual (d.dual ⊗ A) ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≫ hsBaW d) ≫ hsBSufE d) ≅ hsBPreE d M N P ≫ ((((assocInv A d.dual (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ (𝟙 A ⊗ₘ braid (d.dual ⊗ A) d.dual) ≫ (braid A (d.dual ⊗ (d.dual ⊗ A))) ≫ (braid d.dual (d.dual ⊗ A) ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A) ≫ ((assoc d.dual A (d.dual ⊗ A)))) ≫ hsBSufE d)) ≪≫
        whiskerLeftIso (hsBPreE d M N P) (whiskerRightIso (hsBRebr13 d M N P) (hsBSufE d)) ≪≫
        (⊗𝟙 : hsBPreE d M N P ≫ (((𝟙 A ⊗ₘ ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual))) ≫ ((braid A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ ((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 A)) ≫ ((assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A))))) ≫ hsBSufE d) ≅ hsBWord12 d M N P) := by
  ext
  simp only [hsBDict13, hsBFrame_hom, hsBPreIso, hsBSufIso, Iso.trans_hom, Iso.symm_hom, bicategoricalIsoComp, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- `hsBDict14` factored through the frame dictionary and its `rebr` piece. -/
theorem hsBDict14_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsBDict14 d M N P =
      (⊗𝟙 : hsBHand14 d M N P ≅ hsBHandPre d M N P ≫ ((assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ (𝟙 A ⊗ₘ braid (d.dual ⊗ A) d.dual) ≫ (braid A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual (d.dual ⊗ A) A) ≫ (assocInv d.dual (d.dual ⊗ A) A) ≫ (braid d.dual (d.dual ⊗ A) ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≫ hsBHandSuf d) ≪≫ hsBFrame d M N P ((assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ (𝟙 A ⊗ₘ braid (d.dual ⊗ A) d.dual) ≫ (braid A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual (d.dual ⊗ A) A) ≫ (assocInv d.dual (d.dual ⊗ A) A) ≫ (braid d.dual (d.dual ⊗ A) ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≪≫
        (⊗𝟙 : hsBPreE d M N P ≫ ((hsBaIX d ≫ ((assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ (𝟙 A ⊗ₘ braid (d.dual ⊗ A) d.dual) ≫ (braid A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual (d.dual ⊗ A) A) ≫ (assocInv d.dual (d.dual ⊗ A) A) ≫ (braid d.dual (d.dual ⊗ A) ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≫ hsBaW d) ≫ hsBSufE d) ≅ hsBPreE d M N P ≫ ((((assocInv A d.dual (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ (𝟙 A ⊗ₘ braid (d.dual ⊗ A) d.dual) ≫ (braid A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual (d.dual ⊗ A) A) ≫ (assocInv d.dual (d.dual ⊗ A) A) ≫ (braid d.dual (d.dual ⊗ A) ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A) ≫ ((assoc d.dual A (d.dual ⊗ A)))) ≫ hsBSufE d)) ≪≫
        whiskerLeftIso (hsBPreE d M N P) (whiskerRightIso (hsBRebr14 d M N P) (hsBSufE d)) ≪≫
        (⊗𝟙 : hsBPreE d M N P ≫ (((𝟙 A ⊗ₘ ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual))) ≫ ((braid A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ ((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 A)) ≫ ((assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A))))) ≫ hsBSufE d) ≅ hsBWord12 d M N P) := by
  ext
  simp only [hsBDict14, hsBFrame_hom, hsBPreIso, hsBSufIso, Iso.trans_hom, Iso.symm_hom, bicategoricalIsoComp, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- `hsBDict15` factored through the frame dictionary and its `rebr` piece. -/
theorem hsBDict15_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsBDict15 d M N P =
      (⊗𝟙 : hsBHand15 d M N P ≅ hsBHandPre d M N P ≫ ((assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ (𝟙 A ⊗ₘ braid (d.dual ⊗ A) d.dual) ≫ (assocInv A d.dual (d.dual ⊗ A)) ≫ (assoc A d.dual (d.dual ⊗ A)) ≫ (braid A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual (d.dual ⊗ A) A) ≫ (assocInv d.dual (d.dual ⊗ A) A) ≫ (braid d.dual (d.dual ⊗ A) ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≫ hsBHandSuf d) ≪≫ hsBFrame d M N P ((assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ (𝟙 A ⊗ₘ braid (d.dual ⊗ A) d.dual) ≫ (assocInv A d.dual (d.dual ⊗ A)) ≫ (assoc A d.dual (d.dual ⊗ A)) ≫ (braid A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual (d.dual ⊗ A) A) ≫ (assocInv d.dual (d.dual ⊗ A) A) ≫ (braid d.dual (d.dual ⊗ A) ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≪≫
        (⊗𝟙 : hsBPreE d M N P ≫ ((hsBaIX d ≫ ((assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ (𝟙 A ⊗ₘ braid (d.dual ⊗ A) d.dual) ≫ (assocInv A d.dual (d.dual ⊗ A)) ≫ (assoc A d.dual (d.dual ⊗ A)) ≫ (braid A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual (d.dual ⊗ A) A) ≫ (assocInv d.dual (d.dual ⊗ A) A) ≫ (braid d.dual (d.dual ⊗ A) ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≫ hsBaW d) ≫ hsBSufE d) ≅ hsBPreE d M N P ≫ ((((assocInv A d.dual (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ (𝟙 A ⊗ₘ braid (d.dual ⊗ A) d.dual) ≫ (assocInv A d.dual (d.dual ⊗ A)) ≫ (assoc A d.dual (d.dual ⊗ A)) ≫ (braid A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual (d.dual ⊗ A) A) ≫ (assocInv d.dual (d.dual ⊗ A) A) ≫ (braid d.dual (d.dual ⊗ A) ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A) ≫ ((assoc d.dual A (d.dual ⊗ A)))) ≫ hsBSufE d)) ≪≫
        whiskerLeftIso (hsBPreE d M N P) (whiskerRightIso (hsBRebr15 d M N P) (hsBSufE d)) ≪≫
        (⊗𝟙 : hsBPreE d M N P ≫ (((𝟙 A ⊗ₘ ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual))) ≫ ((braid A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ ((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 A)) ≫ ((assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A))))) ≫ hsBSufE d) ≅ hsBWord12 d M N P) := by
  ext
  simp only [hsBDict15, hsBFrame_hom, hsBPreIso, hsBSufIso, Iso.trans_hom, Iso.symm_hom, bicategoricalIsoComp, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- `hsBDict16` factored through the frame dictionary and its `rebr` piece. -/
theorem hsBDict16_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsBDict16 d M N P =
      (⊗𝟙 : hsBHand16 d M N P ≅ hsBHandPre d M N P ≫ ((assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ (𝟙 A ⊗ₘ braid (d.dual ⊗ A) d.dual) ≫ (assocInv A d.dual (d.dual ⊗ A)) ≫ (braid A d.dual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ braid A (d.dual ⊗ A)) ≫ (assocInv d.dual (d.dual ⊗ A) A) ≫ (braid d.dual (d.dual ⊗ A) ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≫ hsBHandSuf d) ≪≫ hsBFrame d M N P ((assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ (𝟙 A ⊗ₘ braid (d.dual ⊗ A) d.dual) ≫ (assocInv A d.dual (d.dual ⊗ A)) ≫ (braid A d.dual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ braid A (d.dual ⊗ A)) ≫ (assocInv d.dual (d.dual ⊗ A) A) ≫ (braid d.dual (d.dual ⊗ A) ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≪≫
        (⊗𝟙 : hsBPreE d M N P ≫ ((hsBaIX d ≫ ((assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ (𝟙 A ⊗ₘ braid (d.dual ⊗ A) d.dual) ≫ (assocInv A d.dual (d.dual ⊗ A)) ≫ (braid A d.dual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ braid A (d.dual ⊗ A)) ≫ (assocInv d.dual (d.dual ⊗ A) A) ≫ (braid d.dual (d.dual ⊗ A) ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A)) ≫ hsBaW d) ≫ hsBSufE d) ≅ hsBPreE d M N P ≫ ((((assocInv A d.dual (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ (𝟙 A ⊗ₘ braid (d.dual ⊗ A) d.dual) ≫ (assocInv A d.dual (d.dual ⊗ A)) ≫ (braid A d.dual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ braid A (d.dual ⊗ A)) ≫ (assocInv d.dual (d.dual ⊗ A) A) ≫ (braid d.dual (d.dual ⊗ A) ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A) ≫ ((assoc d.dual A (d.dual ⊗ A)))) ≫ hsBSufE d)) ≪≫
        whiskerLeftIso (hsBPreE d M N P) (whiskerRightIso (hsBRebr16 d M N P) (hsBSufE d)) ≪≫
        (⊗𝟙 : hsBPreE d M N P ≫ (((𝟙 A ⊗ₘ ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual))) ≫ (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ ((braid A (d.dual ⊗ A)) ≫ (assoc d.dual A A))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ ((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 A)) ≫ ((assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A))))) ≫ hsBSufE d) ≅ hsBWord13 d M N P) := by
  ext
  simp only [hsBDict16, hsBFrame_hom, hsBPreIso, hsBSufIso, Iso.trans_hom, Iso.symm_hom, bicategoricalIsoComp, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- `hsBDict17` factored through the frame dictionary and its `rebr` piece. -/
theorem hsBDict17_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsBDict17 d M N P =
      (⊗𝟙 : hsBHand17 d M N P ≅ hsBHandPre d M N P ≫ ((assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ (𝟙 A ⊗ₘ braid (d.dual ⊗ A) d.dual) ≫ (assocInv A d.dual (d.dual ⊗ A)) ≫ (braid A d.dual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (braid (d.dual ⊗ A) (d.dual ⊗ A))) ≫ hsBHandSuf d) ≪≫ hsBFrame d M N P ((assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ (𝟙 A ⊗ₘ braid (d.dual ⊗ A) d.dual) ≫ (assocInv A d.dual (d.dual ⊗ A)) ≫ (braid A d.dual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (braid (d.dual ⊗ A) (d.dual ⊗ A))) ≪≫
        (⊗𝟙 : hsBPreE d M N P ≫ ((hsBaIX d ≫ ((assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ (𝟙 A ⊗ₘ braid (d.dual ⊗ A) d.dual) ≫ (assocInv A d.dual (d.dual ⊗ A)) ≫ (braid A d.dual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (braid (d.dual ⊗ A) (d.dual ⊗ A))) ≫ hsBaW d) ≫ hsBSufE d) ≅ hsBPreE d M N P ≫ ((((assocInv A d.dual (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ (𝟙 A ⊗ₘ braid (d.dual ⊗ A) d.dual) ≫ (assocInv A d.dual (d.dual ⊗ A)) ≫ (braid A d.dual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ ((assoc d.dual A (d.dual ⊗ A)))) ≫ hsBSufE d)) ≪≫
        whiskerLeftIso (hsBPreE d M N P) (whiskerRightIso (hsBRebr17 d M N P) (hsBSufE d)) ≪≫
        (⊗𝟙 : hsBPreE d M N P ≫ (((𝟙 A ⊗ₘ ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual))) ≫ (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A))) ≫ (((assocInv d.dual A (d.dual ⊗ A)) ≫ (braid (d.dual ⊗ A) (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ hsBSufE d) ≅ hsBWord14 d M N P) := by
  ext
  simp only [hsBDict17, hsBFrame_hom, hsBPreIso, hsBSufIso, Iso.trans_hom, Iso.symm_hom, bicategoricalIsoComp, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- `hsBDict18` factored through the frame dictionary and its `rebr` piece. -/
theorem hsBDict18_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsBDict18 d M N P =
      (⊗𝟙 : hsBHand18 d M N P ≅ hsBHandPre d M N P ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ braid (d.dual ⊗ A) d.dual) ≫ (assocInv A d.dual (d.dual ⊗ A)) ≫ (braid A d.dual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (braid (d.dual ⊗ A) (d.dual ⊗ A))) ≫ hsBHandSuf d) ≪≫ hsBFrame d M N P ((assocInv (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ braid (d.dual ⊗ A) d.dual) ≫ (assocInv A d.dual (d.dual ⊗ A)) ≫ (braid A d.dual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (braid (d.dual ⊗ A) (d.dual ⊗ A))) ≪≫
        (⊗𝟙 : hsBPreE d M N P ≫ ((hsBaIX d ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ braid (d.dual ⊗ A) d.dual) ≫ (assocInv A d.dual (d.dual ⊗ A)) ≫ (braid A d.dual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (braid (d.dual ⊗ A) (d.dual ⊗ A))) ≫ hsBaW d) ≫ hsBSufE d) ≅ hsBPreE d M N P ≫ ((((assocInv A d.dual (A ⊗ d.dual))) ≫ (assocInv (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ braid (d.dual ⊗ A) d.dual) ≫ (assocInv A d.dual (d.dual ⊗ A)) ≫ (braid A d.dual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ ((assoc d.dual A (d.dual ⊗ A)))) ≫ hsBSufE d)) ≪≫
        whiskerLeftIso (hsBPreE d M N P) (whiskerRightIso (hsBRebr18 d M N P) (hsBSufE d)) ≪≫
        (⊗𝟙 : hsBPreE d M N P ≫ (((𝟙 A ⊗ₘ ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual))) ≫ (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A))) ≫ (((assocInv d.dual A (d.dual ⊗ A)) ≫ (braid (d.dual ⊗ A) (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ hsBSufE d) ≅ hsBWord14 d M N P) := by
  ext
  simp only [hsBDict18, hsBFrame_hom, hsBPreIso, hsBSufIso, Iso.trans_hom, Iso.symm_hom, bicategoricalIsoComp, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- `hsBDict19` factored through the frame dictionary and its `rebr` piece. -/
theorem hsBDict19_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsBDict19 d M N P =
      (⊗𝟙 : hsBHand19 d M N P ≅ hsBHandPre d M N P ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫ (braid (A ⊗ (d.dual ⊗ A)) d.dual) ≫ (assocInv d.dual A (d.dual ⊗ A)) ≫ (braid (d.dual ⊗ A) (d.dual ⊗ A))) ≫ hsBHandSuf d) ≪≫ hsBFrame d M N P ((assocInv (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫ (braid (A ⊗ (d.dual ⊗ A)) d.dual) ≫ (assocInv d.dual A (d.dual ⊗ A)) ≫ (braid (d.dual ⊗ A) (d.dual ⊗ A))) ≪≫
        (⊗𝟙 : hsBPreE d M N P ≫ ((hsBaIX d ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫ (braid (A ⊗ (d.dual ⊗ A)) d.dual) ≫ (assocInv d.dual A (d.dual ⊗ A)) ≫ (braid (d.dual ⊗ A) (d.dual ⊗ A))) ≫ hsBaW d) ≫ hsBSufE d) ≅ hsBPreE d M N P ≫ ((((assocInv A d.dual (A ⊗ d.dual))) ≫ (assocInv (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫ (braid (A ⊗ (d.dual ⊗ A)) d.dual) ≫ (assocInv d.dual A (d.dual ⊗ A)) ≫ (braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ ((assoc d.dual A (d.dual ⊗ A)))) ≫ hsBSufE d)) ≪≫
        whiskerLeftIso (hsBPreE d M N P) (whiskerRightIso (hsBRebr19 d M N P) (hsBSufE d)) ≪≫
        (⊗𝟙 : hsBPreE d M N P ≫ (((((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ (assocInv A (d.dual ⊗ A) d.dual)) ≫ (braid (A ⊗ (d.dual ⊗ A)) d.dual)) ≫ (((assocInv d.dual A (d.dual ⊗ A)) ≫ (braid (d.dual ⊗ A) (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ hsBSufE d) ≅ hsBWord15 d M N P) := by
  ext
  simp only [hsBDict19, hsBFrame_hom, hsBPreIso, hsBSufIso, Iso.trans_hom, Iso.symm_hom, bicategoricalIsoComp, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- `hsBDict20` factored through the frame dictionary and its `rebr` piece. -/
theorem hsBDict20_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsBDict20 d M N P =
      (⊗𝟙 : hsBHand20 d M N P ≅ hsBHandPre d M N P ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (braid ((A ⊗ d.dual) ⊗ A) d.dual) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual A) ≫ (assocInv d.dual A (d.dual ⊗ A)) ≫ (braid (d.dual ⊗ A) (d.dual ⊗ A))) ≫ hsBHandSuf d) ≪≫ hsBFrame d M N P ((assocInv (A ⊗ d.dual) A d.dual) ≫ (braid ((A ⊗ d.dual) ⊗ A) d.dual) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual A) ≫ (assocInv d.dual A (d.dual ⊗ A)) ≫ (braid (d.dual ⊗ A) (d.dual ⊗ A))) ≪≫
        (⊗𝟙 : hsBPreE d M N P ≫ ((hsBaIX d ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (braid ((A ⊗ d.dual) ⊗ A) d.dual) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual A) ≫ (assocInv d.dual A (d.dual ⊗ A)) ≫ (braid (d.dual ⊗ A) (d.dual ⊗ A))) ≫ hsBaW d) ≫ hsBSufE d) ≅ hsBPreE d M N P ≫ ((((assocInv A d.dual (A ⊗ d.dual))) ≫ (assocInv (A ⊗ d.dual) A d.dual) ≫ (braid ((A ⊗ d.dual) ⊗ A) d.dual) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual A) ≫ (assocInv d.dual A (d.dual ⊗ A)) ≫ (braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ ((assoc d.dual A (d.dual ⊗ A)))) ≫ hsBSufE d)) ≪≫
        whiskerLeftIso (hsBPreE d M N P) (whiskerRightIso (hsBRebr20 d M N P) (hsBSufE d)) ≪≫
        (⊗𝟙 : hsBPreE d M N P ≫ (((((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ (assocInv A (d.dual ⊗ A) d.dual)) ≫ (braid (A ⊗ (d.dual ⊗ A)) d.dual)) ≫ (((assocInv d.dual A (d.dual ⊗ A)) ≫ (braid (d.dual ⊗ A) (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ hsBSufE d) ≅ hsBWord15 d M N P) := by
  ext
  simp only [hsBDict20, hsBFrame_hom, hsBPreIso, hsBSufIso, Iso.trans_hom, Iso.symm_hom, bicategoricalIsoComp, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- `hsBDict21` factored through the frame dictionary and its `rebr` piece. -/
theorem hsBDict21_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsBDict21 d M N P =
      (⊗𝟙 : hsBHand21 d M N P ≅ hsBHandPre d M N P ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (braid ((A ⊗ d.dual) ⊗ A) d.dual) ≫ (assocInv d.dual (A ⊗ d.dual) A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A) ≫ (braid (d.dual ⊗ A) (d.dual ⊗ A))) ≫ hsBHandSuf d) ≪≫ hsBFrame d M N P ((assocInv (A ⊗ d.dual) A d.dual) ≫ (braid ((A ⊗ d.dual) ⊗ A) d.dual) ≫ (assocInv d.dual (A ⊗ d.dual) A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A) ≫ (braid (d.dual ⊗ A) (d.dual ⊗ A))) ≪≫
        (⊗𝟙 : hsBPreE d M N P ≫ ((hsBaIX d ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (braid ((A ⊗ d.dual) ⊗ A) d.dual) ≫ (assocInv d.dual (A ⊗ d.dual) A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A) ≫ (braid (d.dual ⊗ A) (d.dual ⊗ A))) ≫ hsBaW d) ≫ hsBSufE d) ≅ hsBPreE d M N P ≫ ((((assocInv A d.dual (A ⊗ d.dual))) ≫ (assocInv (A ⊗ d.dual) A d.dual) ≫ (braid ((A ⊗ d.dual) ⊗ A) d.dual) ≫ (assocInv d.dual (A ⊗ d.dual) A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A) ≫ (braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ ((assoc d.dual A (d.dual ⊗ A)))) ≫ hsBSufE d)) ≪≫
        whiskerLeftIso (hsBPreE d M N P) (whiskerRightIso (hsBRebr21 d M N P) (hsBSufE d)) ≪≫
        (⊗𝟙 : hsBPreE d M N P ≫ (((((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ (assocInv A (d.dual ⊗ A) d.dual)) ≫ (braid (A ⊗ (d.dual ⊗ A)) d.dual)) ≫ (((assocInv d.dual A (d.dual ⊗ A)) ≫ (braid (d.dual ⊗ A) (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ hsBSufE d) ≅ hsBWord15 d M N P) := by
  ext
  simp only [hsBDict21, hsBFrame_hom, hsBPreIso, hsBSufIso, Iso.trans_hom, Iso.symm_hom, bicategoricalIsoComp, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

end

end TwoDualizableData

end Cattrace
