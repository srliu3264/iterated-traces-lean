import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.K.P203
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# rcR_sideA_leaf: the bridge of `rcRblockSwapOpStep44` as the J pattern (G4 far-commutation generator, cprime/es_hx_jpat.py; plan (b′) 2026-10-31)
The two κ-ends of the SIGMA step `rcRblockSwapOpStep44` differ as 1-cells; the Bridge is κ(w)'s tail after the 11 shared bricks read backwards, the step's cast
re-spelled at the common words, κ(w′)'s tail after its 11 shared bricks; the hex is PROVED by the faces below (far commutations of the cast past the shared bricks, cast segments).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcRSideALeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

omit [SymmetricMonoidalBicategory B] in
/-- Lifting a commutation of two cells through a common `whiskerLeft` layer (hand J's `aux_lift`). -/
private theorem rcRblockSwapOpStep44_gen_lift {a b c : B} (w : a ⟶ b) {p q r s : b ⟶ c} {x : p ≅ q} {y : q ≅ r} {y' : p ≅ s} {x' : s ≅ r}
    (h : x.hom ≫ y.hom = y'.hom ≫ x'.hom) :
    (whiskerLeftIso w x).hom ≫ (whiskerLeftIso w y).hom = (whiskerLeftIso w y').hom ≫ (whiskerLeftIso w x').hom := by
  simp only [whiskerLeftIso_hom, ← whiskerLeft_comp, h]

omit [SymmetricMonoidalBicategory B] in
/-- Far commutation of a cell on 2 letters (into 2) with any iso of the rest of the word. -/
private theorem rcRblockSwapOpStep44_gen_far_22 {O0 Oa1 Oq Ob1 Ow : B} {f1 : O0 ⟶ Oa1} {f2 : Oa1 ⟶ Oq} {g1 : O0 ⟶ Ob1} {g2 : Ob1 ⟶ Oq} {S S' : Oq ⟶ Ow} (X : f1 ≫ f2 ≅ g1 ≫ g2) (ρ : S ≅ S') :
    ((α_ f1 f2 S).symm ≪≫ whiskerRightIso X S ≪≫ α_ g1 g2 S).hom ≫ (whiskerLeftIso g1 (whiskerLeftIso g2 (ρ))).hom =
      (whiskerLeftIso f1 (whiskerLeftIso f2 (ρ))).hom ≫ ((α_ f1 f2 S').symm ≪≫ whiskerRightIso X S' ≪≫ α_ g1 g2 S').hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  calc _ = (α_ f1 f2 S).inv ≫ (X.hom ▷ S ≫ (g1 ≫ g2) ◁ ρ.hom) ≫ (α_ g1 g2 S').hom := by bicategory
    _ = (α_ f1 f2 S).inv ≫ ((f1 ≫ f2) ◁ ρ.hom ≫ X.hom ▷ S') ≫ (α_ g1 g2 S').hom := by rw [whisker_exchange]
    _ = _ := by bicategory

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 1 and κ(w′)'s brick 1 (the text of `rcRblockSwapOpStep44`, the letters inferred). -/
noncomputable def rcRblockSwapOpStep44_gen_cast1_1 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kR43Word1 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kR44Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((sinkSrcSwapBelow d.coevDual d.coev).symm) _ ≪≫ α_ _ _ _)))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 2 and κ(w′)'s brick 2 (the text of `rcRblockSwapOpStep44`, the letters inferred). -/
noncomputable def rcRblockSwapOpStep44_gen_cast2_2 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kR43Word2 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kR44Word2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((sinkSrcSwapBelow d.coevDual d.coev).symm) _ ≪≫ α_ _ _ _)))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 3 and κ(w′)'s brick 3 (the text of `rcRblockSwapOpStep44`, the letters inferred). -/
noncomputable def rcRblockSwapOpStep44_gen_cast3_3 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kR43Word3 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kR44Word3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((sinkSrcSwapBelow d.coevDual d.coev).symm) _ ≪≫ α_ _ _ _)))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 4 and κ(w′)'s brick 4 (the text of `rcRblockSwapOpStep44`, the letters inferred). -/
noncomputable def rcRblockSwapOpStep44_gen_cast4_4 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kR43Word4 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kR44Word4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((sinkSrcSwapBelow d.coevDual d.coev).symm) _ ≪≫ α_ _ _ _)))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 5 and κ(w′)'s brick 5 (the text of `rcRblockSwapOpStep44`, the letters inferred). -/
noncomputable def rcRblockSwapOpStep44_gen_cast5_5 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kR43Word5 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kR44Word5 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((sinkSrcSwapBelow d.coevDual d.coev).symm) _ ≪≫ α_ _ _ _)))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 6 and κ(w′)'s brick 6 (the text of `rcRblockSwapOpStep44`, the letters inferred). -/
noncomputable def rcRblockSwapOpStep44_gen_cast6_6 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kR43Word6 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kR44Word6 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((sinkSrcSwapBelow d.coevDual d.coev).symm) _ ≪≫ α_ _ _ _)))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 7 and κ(w′)'s brick 7 (the text of `rcRblockSwapOpStep44`, the letters inferred). -/
noncomputable def rcRblockSwapOpStep44_gen_cast7_7 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kR43Word7 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kR44Word7 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((sinkSrcSwapBelow d.coevDual d.coev).symm) _ ≪≫ α_ _ _ _)))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 8 and κ(w′)'s brick 8 (the text of `rcRblockSwapOpStep44`, the letters inferred). -/
noncomputable def rcRblockSwapOpStep44_gen_cast8_8 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kR43Word8 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kR44Word8 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((sinkSrcSwapBelow d.coevDual d.coev).symm) _ ≪≫ α_ _ _ _)))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 9 and κ(w′)'s brick 9 (the text of `rcRblockSwapOpStep44`, the letters inferred). -/
noncomputable def rcRblockSwapOpStep44_gen_cast9_9 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kR43Word9 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kR44Word9 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((sinkSrcSwapBelow d.coevDual d.coev).symm) _ ≪≫ α_ _ _ _)))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 10 and κ(w′)'s brick 10 (the text of `rcRblockSwapOpStep44`, the letters inferred). -/
noncomputable def rcRblockSwapOpStep44_gen_cast10_10 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kR43Word10 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kR44Word10 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((sinkSrcSwapBelow d.coevDual d.coev).symm) _ ≪≫ α_ _ _ _)))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 11 and κ(w′)'s brick 11 (the text of `rcRblockSwapOpStep44`, the letters inferred). -/
noncomputable def rcRblockSwapOpStep44_gen_cast11_11 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kR43Word11 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kR44Word11 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((sinkSrcSwapBelow d.coevDual d.coev).symm) _ ≪≫ α_ _ _ _)))))))))))

set_option maxHeartbeats 4000000 in
/-- Face 1: shared brick RcRSideALeaf.kR43Step1 (before the cast's window). -/
private theorem rcRblockSwapOpStep44_gen_face1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep44 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step1 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step1 d M N P).hom ≫ (rcRblockSwapOpStep44_gen_cast1_1 d M N P).hom := by
  unfold rcRblockSwapOpStep44 rcRblockSwapOpStep44_gen_cast1_1 Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step1 Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step1
  exact rcRblockSwapOpStep44_gen_lift _ (rcRblockSwapOpStep44_gen_lift _ (rcRblockSwapOpStep44_gen_lift _ (rcRblockSwapOpStep44_gen_lift _ ((rcRblockSwapOpStep44_gen_far_22 _ _).symm))))

set_option maxHeartbeats 4000000 in
/-- Face 2: shared brick RcRSideALeaf.kR43Step2 (before the cast's window). -/
private theorem rcRblockSwapOpStep44_gen_face2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep44_gen_cast1_1 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step2 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step2 d M N P).hom ≫ (rcRblockSwapOpStep44_gen_cast2_2 d M N P).hom := by
  unfold rcRblockSwapOpStep44_gen_cast1_1 rcRblockSwapOpStep44_gen_cast2_2 Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step2 Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step2
  exact rcRblockSwapOpStep44_gen_lift _ (rcRblockSwapOpStep44_gen_lift _ (rcRblockSwapOpStep44_gen_lift _ ((rcRblockSwapOpStep44_gen_far_22 _ _).symm)))

set_option maxHeartbeats 4000000 in
/-- Face 3: shared brick RcRSideALeaf.kR43Step3 (before the cast's window). -/
private theorem rcRblockSwapOpStep44_gen_face3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep44_gen_cast2_2 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step3 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step3 d M N P).hom ≫ (rcRblockSwapOpStep44_gen_cast3_3 d M N P).hom := by
  unfold rcRblockSwapOpStep44_gen_cast2_2 rcRblockSwapOpStep44_gen_cast3_3 Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step3 Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step3
  exact rcRblockSwapOpStep44_gen_lift _ (rcRblockSwapOpStep44_gen_lift _ ((rcRblockSwapOpStep44_gen_far_22 _ _).symm))

set_option maxHeartbeats 4000000 in
/-- Face 4: shared brick RcRSideALeaf.kR43Step4 (before the cast's window). -/
private theorem rcRblockSwapOpStep44_gen_face4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep44_gen_cast3_3 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step4 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step4 d M N P).hom ≫ (rcRblockSwapOpStep44_gen_cast4_4 d M N P).hom := by
  unfold rcRblockSwapOpStep44_gen_cast3_3 rcRblockSwapOpStep44_gen_cast4_4 Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step4 Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step4
  exact rcRblockSwapOpStep44_gen_lift _ ((rcRblockSwapOpStep44_gen_far_22 _ _).symm)

set_option maxHeartbeats 4000000 in
/-- Face 5: shared brick RcRSideALeaf.kR43Step5 (before the cast's window). -/
private theorem rcRblockSwapOpStep44_gen_face5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep44_gen_cast4_4 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step5 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step5 d M N P).hom ≫ (rcRblockSwapOpStep44_gen_cast5_5 d M N P).hom := by
  unfold rcRblockSwapOpStep44_gen_cast4_4 rcRblockSwapOpStep44_gen_cast5_5 Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step5 Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step5
  exact (rcRblockSwapOpStep44_gen_far_22 _ _).symm

set_option maxHeartbeats 4000000 in
/-- Face 6: shared brick RcRSideALeaf.kR43Step6 (before the cast's window). -/
private theorem rcRblockSwapOpStep44_gen_face6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep44_gen_cast5_5 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step6 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step6 d M N P).hom ≫ (rcRblockSwapOpStep44_gen_cast6_6 d M N P).hom := by
  unfold rcRblockSwapOpStep44_gen_cast5_5 rcRblockSwapOpStep44_gen_cast6_6 Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step6 Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step6
  exact rcRblockSwapOpStep44_gen_lift _ (rcRblockSwapOpStep44_gen_lift _ (rcRblockSwapOpStep44_gen_lift _ (rcRblockSwapOpStep44_gen_lift _ (rcRblockSwapOpStep44_gen_lift _ (rcRblockSwapOpStep44_gen_lift _ ((rcRblockSwapOpStep44_gen_far_22 _ _).symm))))))

set_option maxHeartbeats 4000000 in
/-- Face 7: shared brick RcRSideALeaf.kR43Step7 (before the cast's window). -/
private theorem rcRblockSwapOpStep44_gen_face7 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep44_gen_cast6_6 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step7 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step7 d M N P).hom ≫ (rcRblockSwapOpStep44_gen_cast7_7 d M N P).hom := by
  unfold rcRblockSwapOpStep44_gen_cast6_6 rcRblockSwapOpStep44_gen_cast7_7 Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step7 Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step7
  exact rcRblockSwapOpStep44_gen_lift _ (rcRblockSwapOpStep44_gen_lift _ (rcRblockSwapOpStep44_gen_lift _ (rcRblockSwapOpStep44_gen_lift _ (rcRblockSwapOpStep44_gen_lift _ ((rcRblockSwapOpStep44_gen_far_22 _ _).symm)))))

set_option maxHeartbeats 4000000 in
/-- Face 8: shared brick RcRSideALeaf.kR43Step8 (before the cast's window). -/
private theorem rcRblockSwapOpStep44_gen_face8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep44_gen_cast7_7 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step8 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step8 d M N P).hom ≫ (rcRblockSwapOpStep44_gen_cast8_8 d M N P).hom := by
  unfold rcRblockSwapOpStep44_gen_cast7_7 rcRblockSwapOpStep44_gen_cast8_8 Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step8 Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step8
  exact rcRblockSwapOpStep44_gen_lift _ (rcRblockSwapOpStep44_gen_lift _ (rcRblockSwapOpStep44_gen_lift _ (rcRblockSwapOpStep44_gen_lift _ ((rcRblockSwapOpStep44_gen_far_22 _ _).symm))))

set_option maxHeartbeats 4000000 in
/-- Face 9: shared brick RcRSideALeaf.kR43Step9 (before the cast's window). -/
private theorem rcRblockSwapOpStep44_gen_face9 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep44_gen_cast8_8 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step9 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step9 d M N P).hom ≫ (rcRblockSwapOpStep44_gen_cast9_9 d M N P).hom := by
  unfold rcRblockSwapOpStep44_gen_cast8_8 rcRblockSwapOpStep44_gen_cast9_9 Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step9 Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step9
  exact rcRblockSwapOpStep44_gen_lift _ (rcRblockSwapOpStep44_gen_lift _ (rcRblockSwapOpStep44_gen_lift _ ((rcRblockSwapOpStep44_gen_far_22 _ _).symm)))

set_option maxHeartbeats 4000000 in
/-- Face 10: shared brick RcRSideALeaf.kR43Step10 (before the cast's window). -/
private theorem rcRblockSwapOpStep44_gen_face10 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep44_gen_cast9_9 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step10 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step10 d M N P).hom ≫ (rcRblockSwapOpStep44_gen_cast10_10 d M N P).hom := by
  unfold rcRblockSwapOpStep44_gen_cast9_9 rcRblockSwapOpStep44_gen_cast10_10 Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step10 Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step10
  exact rcRblockSwapOpStep44_gen_lift _ (rcRblockSwapOpStep44_gen_lift _ ((rcRblockSwapOpStep44_gen_far_22 _ _).symm))

set_option maxHeartbeats 4000000 in
/-- Face 11: shared brick RcRSideALeaf.kR43Step11 (before the cast's window). -/
private theorem rcRblockSwapOpStep44_gen_face11 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep44_gen_cast10_10 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step11 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step11 d M N P).hom ≫ (rcRblockSwapOpStep44_gen_cast11_11 d M N P).hom := by
  unfold rcRblockSwapOpStep44_gen_cast10_10 rcRblockSwapOpStep44_gen_cast11_11 Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step11 Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step11
  exact rcRblockSwapOpStep44_gen_lift _ ((rcRblockSwapOpStep44_gen_far_22 _ _).symm)

/-- **Bridge of `rcRblockSwapOpStep44`** (J pattern, cut (11, 11)): κ(w)'s tail `kR43Step12…kR43Step36` read backwards, the step's cast re-spelled at the common words, κ(w′)'s tail `kR44Step12…kR44Step37` — kit cells of the κ-runs and the step only. -/
noncomputable def Bridge_rcRblockSwapOpStep44 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kR43Word36 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kR44Word37 d M N P :=
  (Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step36 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step35 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step34 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step33 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step32 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step31 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step30 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step29 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step28 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step27 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step26 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step25 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step24 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step23 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step22 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step21 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step20 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step19 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step18 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step17 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step16 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step15 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step14 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step13 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR43Step12 d M N P).symm ≪≫
    rcRblockSwapOpStep44_gen_cast11_11 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step12 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step13 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step14 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step15 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step16 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step17 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step18 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step19 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step20 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step21 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step22 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step23 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step24 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step25 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step26 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step27 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step28 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step29 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step30 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step31 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step32 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step33 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step34 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step35 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step36 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR44Step37 d M N P

set_option maxHeartbeats 4000000 in
/-- **The hex square of `rcRblockSwapOpStep44`**: the step followed by κ(w′) equals κ(w) followed by the Bridge — 11 faces between the shared bricks, then κ(w)'s tail cancels against its inverse. -/
@[reassoc]
theorem hex_rcRblockSwapOpStep44 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcRblockSwapOpStep44 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kR44C d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kR43C d M N P).hom ≫ (Bridge_rcRblockSwapOpStep44 d M N P).hom := by
  unfold Bridge_rcRblockSwapOpStep44 Cattrace.TwoDualizableData.RcRSideALeaf.kR43C Cattrace.TwoDualizableData.RcRSideALeaf.kR44C
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
  first
    | rw [reassoc_of% rcRblockSwapOpStep44_gen_face1]
    | rw [rcRblockSwapOpStep44_gen_face1]
  first
    | rw [reassoc_of% rcRblockSwapOpStep44_gen_face2]
    | rw [rcRblockSwapOpStep44_gen_face2]
  first
    | rw [reassoc_of% rcRblockSwapOpStep44_gen_face3]
    | rw [rcRblockSwapOpStep44_gen_face3]
  first
    | rw [reassoc_of% rcRblockSwapOpStep44_gen_face4]
    | rw [rcRblockSwapOpStep44_gen_face4]
  first
    | rw [reassoc_of% rcRblockSwapOpStep44_gen_face5]
    | rw [rcRblockSwapOpStep44_gen_face5]
  first
    | rw [reassoc_of% rcRblockSwapOpStep44_gen_face6]
    | rw [rcRblockSwapOpStep44_gen_face6]
  first
    | rw [reassoc_of% rcRblockSwapOpStep44_gen_face7]
    | rw [rcRblockSwapOpStep44_gen_face7]
  first
    | rw [reassoc_of% rcRblockSwapOpStep44_gen_face8]
    | rw [rcRblockSwapOpStep44_gen_face8]
  first
    | rw [reassoc_of% rcRblockSwapOpStep44_gen_face9]
    | rw [rcRblockSwapOpStep44_gen_face9]
  first
    | rw [reassoc_of% rcRblockSwapOpStep44_gen_face10]
    | rw [rcRblockSwapOpStep44_gen_face10]
  first
    | rw [reassoc_of% rcRblockSwapOpStep44_gen_face11]
    | rw [rcRblockSwapOpStep44_gen_face11]


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
