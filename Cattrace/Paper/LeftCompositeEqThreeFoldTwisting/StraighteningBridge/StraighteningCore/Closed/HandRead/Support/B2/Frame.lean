import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.Frame
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.GenericLemmas
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.Generic
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.B2.Bridges

/-!
# Row B2 of the hand-stage reading: the frame natural in the block-braid segment

`hsB2Frame` (functorial, `hsB2_rung_of_core`), the segments and the moves of the block (`hsB2MateL = hsB2MateR` by `b2_mate`,
`hsB2Zeta`, `hsB2Zeta0`), `hsGenBoxesDict0/1` in that form, and `hsBRebr3 = hsB2Ins ≪≫ _ ◁ hsBRebr2b` (`Cell.eval_unique`).
From the G4 sandbox file `proofs/b2/B2.lean.in`.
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

/-- The hand's prefix of the segment of row B2: `E8, bp, P, C1` in the pair-of-pairs stacking (`hsBHandPre` without the block). -/
abbrev hsB2HandPre (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (lunitInv (A ⊗ d.dual)) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual))
/-- The hand's braid tail `T`: the braid segment after `b_{X,X}`, to the pair-of-pairs stacking of the sinks. -/
abbrev hsB2T (d : TwoDualizableData A) : ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ⟶ ((d.dual ⊗ A) ⊗ (d.dual ⊗ A)) :=
  (assocInv (A ⊗ d.dual) A d.dual) ≫ (braid ((A ⊗ d.dual) ⊗ A) d.dual) ≫ (assocInv d.dual (A ⊗ d.dual) A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A)
/-- The hand's suffix of row B2: `T`, the sinks, `L_I`. -/
abbrev hsB2HandSuf (d : TwoDualizableData A) : ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ⟶ unitObj B :=
  hsB2T d ≫ hsBHandSuf d
/-- The engine's prefix of row B2: the events `E8, bp, P, C1`. -/
abbrev hsB2PreE (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))
/-- The engine's crossing block `c63+b` (the target of `hsBRebr2b`). -/
abbrev hsB2C63 (d : TwoDualizableData A) : (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⟶ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))) :=
  (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ (assocInv A (d.dual ⊗ A) d.dual)) ≫ ((braid (A ⊗ (d.dual ⊗ A)) d.dual) ≫ (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))
/-- The engine's suffix of row B2: `c63+b, E6, Ex`. -/
abbrev hsB2SufE (d : TwoDualizableData A) : (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⟶ unitObj B :=
  hsB2C63 d ≫ hsBSufE d
/-- The associator `a` of the `C1` bundle. -/
abbrev hsBaX (d : TwoDualizableData A) : ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ⟶ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) := assoc A d.dual (A ⊗ d.dual)

/-- The prefix dictionary of row B2: `assocUnit` after `C1`. -/
noncomputable def hsB2PreIso (d : TwoDualizableData A) (M N P : A ⟶ A) : hsB2HandPre d M N P ≅ hsB2PreE d M N P ≫ hsBaIX d :=
  (ρ_ _).symm ≪≫ whiskerLeftIso _ (assocUnit A d.dual (A ⊗ d.dual)) ≪⊗≫ Iso.refl _
/-- The suffix dictionary of row B2: `assocUnit` before `T`, the sink pieces, `hsBRebr2b`. -/
noncomputable def hsB2SufIso (d : TwoDualizableData A) (M N P : A ⟶ A) : hsB2HandSuf d ≅ hsBaX d ≫ hsB2SufE d :=
  (λ_ _).symm ≪≫ whiskerRightIso (assocUnit A d.dual (A ⊗ d.dual)) _ ≪⊗≫
    whiskerLeftIso (assoc A d.dual (A ⊗ d.dual) ≫ assocInv A d.dual (A ⊗ d.dual) ≫ hsB2T d) (hsBSufIso d) ≪⊗≫
    whiskerLeftIso (assoc A d.dual (A ⊗ d.dual)) (whiskerRightIso (hsBRebr2b d M N P) (hsBSufE d)) ≪⊗≫ Iso.refl _

/-- The hand frame of row B2 as a functor of the segment. -/
noncomputable def hsB2HandFrameF (d : TwoDualizableData A) (M N P : A ⟶ A) : (((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ⟶ ((A ⊗ d.dual) ⊗ (A ⊗ d.dual))) ⥤ (unitObj B ⟶ unitObj B) :=
  compPairF (constF ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) (hsB2HandPre d M N P)) (compPairF (𝟭 _) (constF ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) (hsB2HandSuf d)))
/-- The engine frame of row B2 as a functor of the segment. -/
noncomputable def hsB2EngFrameF (d : TwoDualizableData A) (M N P : A ⟶ A) : (((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ⟶ ((A ⊗ d.dual) ⊗ (A ⊗ d.dual))) ⥤ (unitObj B ⟶ unitObj B) :=
  compPairF (constF ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) (hsB2PreE d M N P))
    (compPairF (compPairF (constF ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) (hsBaIX d)) (compPairF (𝟭 _) (constF ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) (hsBaX d))))
      (constF ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) (hsB2SufE d)))
/-- The frame dictionary of row B2, natural in the segment. -/
noncomputable def hsB2FrameNat (d : TwoDualizableData A) (M N P : A ⟶ A) : hsB2HandFrameF d M N P ≅ hsB2EngFrameF d M N P :=
  compPairNatIsoLeft (constSplitNatIso (hsB2PreIso d M N P)) _ ≪≫ assocNatIso _ _ _ ≪≫
    compPairNatIsoRight _ (compPairNatIsoRight _ (compPairNatIsoRight _ (constSplitNatIso (hsB2SufIso d M N P)) ≪≫ (assocNatIso _ _ _).symm) ≪≫
      (assocNatIso _ _ _).symm)

/-- The frame dictionary of row B2 at a segment. -/
noncomputable def hsB2Frame (d : TwoDualizableData A) (M N P : A ⟶ A) (u : ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ⟶ ((A ⊗ d.dual) ⊗ (A ⊗ d.dual))) :
    hsB2HandPre d M N P ≫ u ≫ hsB2HandSuf d ≅ hsB2PreE d M N P ≫ ((hsBaIX d ≫ u ≫ hsBaX d) ≫ hsB2SufE d) :=
  (hsB2FrameNat d M N P).app u

theorem hsB2Frame_hom (d : TwoDualizableData A) (M N P : A ⟶ A) (u : ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ⟶ ((A ⊗ d.dual) ⊗ (A ⊗ d.dual))) :
    (hsB2Frame d M N P u).hom =
      (hsB2PreIso d M N P).hom ▷ (u ≫ hsB2HandSuf d) ≫ (α_ (hsB2PreE d M N P) (hsBaIX d) (u ≫ hsB2HandSuf d)).hom ≫
        hsB2PreE d M N P ◁ (hsBaIX d ◁ (u ◁ (hsB2SufIso d M N P).hom ≫ (α_ u (hsBaX d) (hsB2SufE d)).inv) ≫ (α_ (hsBaIX d) (u ≫ hsBaX d) (hsB2SufE d)).inv) :=
  rfl

theorem hsB2Frame_natural (d : TwoDualizableData A) (M N P : A ⟶ A) {u u' : ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ⟶ ((A ⊗ d.dual) ⊗ (A ⊗ d.dual))} (η : u ⟶ u') :
    hsB2HandPre d M N P ◁ (η ▷ hsB2HandSuf d) ≫ (hsB2Frame d M N P u').hom =
      (hsB2Frame d M N P u).hom ≫ hsB2PreE d M N P ◁ ((hsBaIX d ◁ (η ▷ hsBaX d)) ▷ hsB2SufE d) := by
  have h := (hsB2FrameNat d M N P).hom.naturality η
  simp only [hsB2HandFrameF, hsB2EngFrameF, compPairF_map, compPairF_obj, Functor.id_obj, Functor.id_map, constF, Iso.app_hom,
    id_whiskerRight, whiskerLeft_id, Category.comp_id, Category.id_comp] at h
  exact h

/-- A rung of row B2 from its core equation on the segment. -/
theorem hsB2_rung_of_core (d : TwoDualizableData A) (M N P : A ⟶ A) {u u' : ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ⟶ ((A ⊗ d.dual) ⊗ (A ⊗ d.dual))}
    {c c' : (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⟶ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))} (η : u ⟶ u')
    (R : hsBaIX d ≫ u ≫ hsBaX d ≅ c) (R' : hsBaIX d ≫ u' ≫ hsBaX d ≅ c') (κ : c ⟶ c')
    (core : hsBaIX d ◁ (η ▷ hsBaX d) ≫ R'.hom = R.hom ≫ κ) :
    hsB2HandPre d M N P ◁ (η ▷ hsB2HandSuf d) ≫ (hsB2Frame d M N P u').hom ≫ hsB2PreE d M N P ◁ (R'.hom ▷ hsB2SufE d) =
      (hsB2Frame d M N P u).hom ≫ hsB2PreE d M N P ◁ (R.hom ▷ hsB2SufE d) ≫ hsB2PreE d M N P ◁ (κ ▷ hsB2SufE d) := by
  rw [← Category.assoc, hsB2Frame_natural, Category.assoc, ← whiskerLeft_comp, ← comp_whiskerRight, core, comp_whiskerRight,
    whiskerLeft_comp]

/-- The block of row B2 after `s2`: `(M ⊗ U) ⊗ (N ⊗ U)`. -/
abbrev hsB2bl (d : TwoDualizableData A) (M N : A ⟶ A) : ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ⟶ ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) :=
  (M ⊗ₘ 𝟙 d.dual) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)
/-- The block of row B2 before `s2`: `(N ⊗ U) ⊗ (M ⊗ U)`. -/
abbrev hsB2bl' (d : TwoDualizableData A) (M N : A ⟶ A) : ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ⟶ ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) :=
  (N ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)
/-- The braiding `b_{X,X}` of the two `C1` pairs. -/
abbrev hsB2br (d : TwoDualizableData A) : ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ⟶ ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) :=
  braid (A ⊗ d.dual) (A ⊗ d.dual)
/-- The engine's box events `M, N` after row B2 (the head of `hsGenBoxesWord2`). -/
abbrev hsB2W2h (d : TwoDualizableData A) (M N : A ⟶ A) : (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⟶ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) :=
  (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual)))
/-- The engine's box events `M, N` before row B2 (the tail of `hsGenBoxesWord0`). -/
abbrev hsB2W0t (d : TwoDualizableData A) (M N : A ⟶ A) : (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⟶ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) :=
  (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual)))

/-- `hsBDict3`'s move of the block: `assocUnit` after it, `assocNat`, `blockUnitMerge⁻¹` (the LHS of `b2_mate`). -/
noncomputable def hsB2MateL (d : TwoDualizableData A) (M N : A ⟶ A) : hsB2bl d M N ≅ hsBaX d ≫ (hsB2W2h d M N ≫ hsBaIX d) :=
  (ρ_ _).symm ≪≫ whiskerLeftIso _ (assocUnit A d.dual (A ⊗ d.dual)) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (assocNat M (𝟙 d.dual) (N ⊗ₘ 𝟙 d.dual)) (hsBaIX d) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (hsBaX d) (whiskerRightIso (blockUnitMerge M (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))).symm (hsBaIX d))
/-- The generic (4)'s move of the block: `assocUnit` before it, `assocInvNat⁻¹`, `blockUnitMerge⁻¹` (the RHS of `b2_mate`). -/
noncomputable def hsB2MateR (d : TwoDualizableData A) (M N : A ⟶ A) : hsB2bl d M N ≅ hsBaX d ≫ (hsB2W2h d M N ≫ hsBaIX d) :=
  (λ_ _).symm ≪≫ whiskerRightIso (assocUnit A d.dual (A ⊗ d.dual)) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (hsBaX d) ((assocInvNat M (𝟙 d.dual) (N ⊗ₘ 𝟙 d.dual)).symm ≪≫
      whiskerRightIso (blockUnitMerge M (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))).symm (hsBaIX d))
/-- The generic (4)'s reading of the block through `a•`: `hsGenBoxesDict1`'s two pieces on `a• ⊙ bl`. -/
abbrev hsB2Zeta (d : TwoDualizableData A) (M N : A ⟶ A) : hsBaIX d ≫ hsB2bl d M N ⟶ hsB2W2h d M N ≫ hsBaIX d :=
  (assocInvNat M (𝟙 d.dual) (N ⊗ₘ 𝟙 d.dual)).inv ≫ (blockUnitMerge M (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))).inv ▷ hsBaIX d
/-- The generic (4)'s reading of the braided block through `a`: `hsGenBoxesDict0`'s two pieces on `bl' ⊙ a`. -/
abbrev hsB2Zeta0 (d : TwoDualizableData A) (M N : A ⟶ A) : hsB2bl' d M N ≫ hsBaX d ⟶ hsBaX d ≫ hsB2W0t d M N :=
  (assocNat N (𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).hom ≫ hsBaX d ◁ (unitBlockMerge N (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))).inv

theorem hsB2Mate (d : TwoDualizableData A) (M N : A ⟶ A) : hsB2MateL d M N = hsB2MateR d M N := by
  ext
  simp only [hsB2MateL, hsB2MateR, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  exact b2_mate d M N

theorem hsB2MateR_hom (d : TwoDualizableData A) (M N : A ⟶ A) :
    (hsB2MateR d M N).hom = (λ_ _).inv ≫ (assocUnit A d.dual (A ⊗ d.dual)).hom ▷ hsB2bl d M N ≫ (α_ _ _ _).hom ≫ hsBaX d ◁ hsB2Zeta d M N := by
  simp only [hsB2MateR, hsB2Zeta, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]

/-- `hsGenBoxesDict1` is `hsB2Zeta` whiskered. -/
theorem hsGenBoxesDict1_hom (d : TwoDualizableData A) (M N : A ⟶ A) :
    (hsGenBoxesDict1 A d.dual A d.dual M N).hom = 𝟙 _ ⊗≫ hsB2Zeta d M N ▷ (hsB2br d ≫ hsBaX d) ⊗≫ 𝟙 _ := by
  simp only [hsGenBoxesDict1, hsB2Zeta, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory
/-- `hsGenBoxesDict0` is `hsB2Zeta0` whiskered. -/
theorem hsGenBoxesDict0_hom (d : TwoDualizableData A) (M N : A ⟶ A) :
    (hsGenBoxesDict0 A d.dual A d.dual M N).hom = 𝟙 _ ⊗≫ (hsBaIX d ≫ hsB2br d) ◁ hsB2Zeta0 d M N ⊗≫ 𝟙 _ := by
  simp only [hsGenBoxesDict0, hsB2Zeta0, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- The word of `hsB2T ⊙ a` (right-nested), the tail of the words of `hsBRebr2b` and `hsBRebr3`. -/
abbrev hsB2Rw (d : TwoDualizableData A) : Word (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) :=
  Word.comp (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.braid (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Word.comp (Word.whiskerR (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Word.comp (Word.assoc (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A)) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))))
abbrev hsB2aIXw (d : TwoDualizableData A) := Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))
abbrev hsB2aXw (d : TwoDualizableData A) := Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))
abbrev hsB2brw (d : TwoDualizableData A) := Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))

/-- The word of the engine's crossing block `c63+b` (the target of `hsBRebr2b`). -/
abbrev hsB2C63w (d : TwoDualizableData A) : Word (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) :=
  Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual))) (Word.comp (Word.braid (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Obj.atom d.dual)) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))

/-- The formal cell inserting `a ⊙ a•` after `b_{X,X}` in the word of `hsBRebr3` and regrouping. -/
def hsB2InsCell (d : TwoDualizableData A) :
    Cell (Word.comp (hsB2aIXw d) (Word.comp (hsB2brw d) (hsB2Rw d))) (Word.comp (Word.comp (hsB2aIXw d) (Word.comp (hsB2brw d) (hsB2aXw d))) (Word.comp (hsB2aIXw d) (hsB2Rw d))) :=
  Cell.trans (Cell.compL (hsB2aIXw d) (Cell.compL (hsB2brw d) (Cell.symm (Cell.idComp (hsB2Rw d)))))
    (Cell.trans (Cell.compL (hsB2aIXw d) (Cell.compL (hsB2brw d) (Cell.compR (Cell.assocUnit (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (hsB2Rw d))))
      (Cell.trans (Cell.compL (hsB2aIXw d) (Cell.compL (hsB2brw d) (Cell.compAssoc (hsB2aXw d) (hsB2aIXw d) (hsB2Rw d))))
        (Cell.trans (Cell.compL (hsB2aIXw d) (Cell.symm (Cell.compAssoc (hsB2brw d) (hsB2aXw d) (Word.comp (hsB2aIXw d) (hsB2Rw d)))))
          (Cell.symm (Cell.compAssoc (hsB2aIXw d) (Word.comp (hsB2brw d) (hsB2aXw d)) (Word.comp (hsB2aIXw d) (hsB2Rw d)))))))

/-- The insertion of `a ⊙ a•` after `b_{X,X}`, as a 2-cell on the hand's braid segment (`hsB2InsCell` evaluated). -/
noncomputable def hsB2Ins (d : TwoDualizableData A) :
    (hsBaIX d ≫ hsB2br d ≫ (assocInv (A ⊗ d.dual) A d.dual) ≫ (braid ((A ⊗ d.dual) ⊗ A) d.dual) ≫ (assocInv d.dual (A ⊗ d.dual) A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A) ≫ hsBaW d) ≅
      ((hsBaIX d ≫ hsB2br d ≫ hsBaX d) ≫ (hsBaIX d ≫ (assocInv (A ⊗ d.dual) A d.dual) ≫ (braid ((A ⊗ d.dual) ⊗ A) d.dual) ≫ (assocInv d.dual (A ⊗ d.dual) A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A) ≫ hsBaW d)) :=
  whiskerLeftIso (hsBaIX d) (whiskerLeftIso (hsB2br d) (λ_ _).symm) ≪≫
    (whiskerLeftIso (hsBaIX d) (whiskerLeftIso (hsB2br d) (whiskerRightIso (assocUnit A d.dual (A ⊗ d.dual)) _)) ≪≫
      (whiskerLeftIso (hsBaIX d) (whiskerLeftIso (hsB2br d) (α_ _ _ _)) ≪≫
        (whiskerLeftIso (hsBaIX d) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm)))

theorem hsB2Ins_eq_cell (d : TwoDualizableData A) : hsB2Ins d = (hsB2InsCell d).eval := rfl

/-- `hsBRebr3` is the insertion of `a ⊙ a•` after `b_{X,X}` followed by `hsBRebr2b` (`Cell.eval_unique`). -/
theorem hsBRebr3_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsBRebr3 d M N P = hsB2Ins d ≪≫ whiskerLeftIso (hsBaIX d ≫ hsB2br d ≫ hsBaX d) (hsBRebr2b d M N P) := by
  unfold hsBRebr3 hsBRebr2b
  rw [hsB2Ins_eq_cell]
  exact (rebr_eq_cell (Cell.trans (hsB2InsCell d) (Cell.compL (Word.comp (hsB2aIXw d) (Word.comp (hsB2brw d) (hsB2aXw d)))
    (threeFoldBraid_quasistrictBookkeeping (Word.comp (hsB2aIXw d) (hsB2Rw d)) (hsB2C63w d) (by rfl)).some)) _).trans rfl

end

end TwoDualizableData

end Cattrace
