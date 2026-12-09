import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.K.P251
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# rcL_sideA_leaf: the bridge of `rcLg1sAOpStep22` as the J pattern (G4 far-commutation generator, cprime/es_hx_jpat.py; plan (b′) 2026-10-31)
The two κ-ends of the CAST step `rcLg1sAOpStep22` differ as 1-cells; the Bridge is κ(w)'s tail after the 9 shared bricks read backwards, the step's cast
re-spelled at the common words, κ(w′)'s tail after its 9 shared bricks; the hex is PROVED by the faces below (far commutations of the cast past the shared bricks, cast segments).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcLSideALeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

omit [SymmetricMonoidalBicategory B] in
/-- Lifting a commutation of two cells through a common `whiskerLeft` layer (hand J's `aux_lift`). -/
private theorem rcLg1sAOpStep22_gen_lift {a b c : B} (w : a ⟶ b) {p q r s : b ⟶ c} {x : p ≅ q} {y : q ≅ r} {y' : p ≅ s} {x' : s ≅ r}
    (h : x.hom ≫ y.hom = y'.hom ≫ x'.hom) :
    (whiskerLeftIso w x).hom ≫ (whiskerLeftIso w y).hom = (whiskerLeftIso w y').hom ≫ (whiskerLeftIso w x').hom := by
  simp only [whiskerLeftIso_hom, ← whiskerLeft_comp, h]

omit [SymmetricMonoidalBicategory B] in
/-- Far commutation of a cell on 1 letter (into 2) with any iso of the rest of the word. -/
private theorem rcLg1sAOpStep22_gen_far_12 {O0 Oq Ob1 Ow : B} {f1 : O0 ⟶ Oq} {g1 : O0 ⟶ Ob1} {g2 : Ob1 ⟶ Oq} {S S' : Oq ⟶ Ow} (X : f1 ≅ g1 ≫ g2) (ρ : S ≅ S') :
    (whiskerRightIso X S ≪≫ α_ g1 g2 S).hom ≫ (whiskerLeftIso g1 (whiskerLeftIso g2 (ρ))).hom =
      (whiskerLeftIso f1 (ρ)).hom ≫ (whiskerRightIso X S' ≪≫ α_ g1 g2 S').hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  calc _ = (X.hom ▷ S ≫ (g1 ≫ g2) ◁ ρ.hom) ≫ (α_ g1 g2 S').hom := by bicategory
    _ = ((f1) ◁ ρ.hom ≫ X.hom ▷ S') ≫ (α_ g1 g2 S').hom := by rw [whisker_exchange]
    _ = _ := by bicategory

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 1 and κ(w′)'s brick 1 (the text of `rcLg1sAOpStep22`, the letters inferred). -/
noncomputable def rcLg1sAOpStep22_gen_cast1_1 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kL21Word1 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kL22Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (jumpOverTop d.dual d.evDual)))))) _ ≪≫ α_ _ _ _))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 2 and κ(w′)'s brick 2 (the text of `rcLg1sAOpStep22`, the letters inferred). -/
noncomputable def rcLg1sAOpStep22_gen_cast2_2 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kL21Word2 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kL22Word2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (jumpOverTop d.dual d.evDual)))))) _ ≪≫ α_ _ _ _))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 3 and κ(w′)'s brick 3 (the text of `rcLg1sAOpStep22`, the letters inferred). -/
noncomputable def rcLg1sAOpStep22_gen_cast3_3 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kL21Word3 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kL22Word3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (jumpOverTop d.dual d.evDual)))))) _ ≪≫ α_ _ _ _))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 4 and κ(w′)'s brick 4 (the text of `rcLg1sAOpStep22`, the letters inferred). -/
noncomputable def rcLg1sAOpStep22_gen_cast4_4 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kL21Word4 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kL22Word4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (jumpOverTop d.dual d.evDual)))))) _ ≪≫ α_ _ _ _))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 5 and κ(w′)'s brick 5 (the text of `rcLg1sAOpStep22`, the letters inferred). -/
noncomputable def rcLg1sAOpStep22_gen_cast5_5 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kL21Word5 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kL22Word5 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (jumpOverTop d.dual d.evDual)))))) _ ≪≫ α_ _ _ _))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 6 and κ(w′)'s brick 6 (the text of `rcLg1sAOpStep22`, the letters inferred). -/
noncomputable def rcLg1sAOpStep22_gen_cast6_6 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kL21Word6 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kL22Word6 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (jumpOverTop d.dual d.evDual)))))) _ ≪≫ α_ _ _ _))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 7 and κ(w′)'s brick 7 (the text of `rcLg1sAOpStep22`, the letters inferred). -/
noncomputable def rcLg1sAOpStep22_gen_cast7_7 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kL21Word7 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kL22Word7 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (jumpOverTop d.dual d.evDual)))))) _ ≪≫ α_ _ _ _))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 8 and κ(w′)'s brick 8 (the text of `rcLg1sAOpStep22`, the letters inferred). -/
noncomputable def rcLg1sAOpStep22_gen_cast8_8 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kL21Word8 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kL22Word8 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (jumpOverTop d.dual d.evDual)))))) _ ≪≫ α_ _ _ _))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 9 and κ(w′)'s brick 9 (the text of `rcLg1sAOpStep22`, the letters inferred). -/
noncomputable def rcLg1sAOpStep22_gen_cast9_9 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kL21Word9 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kL22Word9 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (jumpOverTop d.dual d.evDual)))))) _ ≪≫ α_ _ _ _))))))

set_option maxHeartbeats 4000000 in
/-- Face 1: shared brick RcLSideALeaf.kL21Step1 (after the cast's window). -/
private theorem rcLg1sAOpStep22_gen_face1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLg1sAOpStep22 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step1 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kL21Step1 d M N P).hom ≫ (rcLg1sAOpStep22_gen_cast1_1 d M N P).hom := by
  unfold rcLg1sAOpStep22 rcLg1sAOpStep22_gen_cast1_1 Cattrace.TwoDualizableData.RcLSideALeaf.kL21Step1 Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step1
  exact rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_far_12 _ _)))))

set_option maxHeartbeats 4000000 in
/-- Face 2: shared brick RcLSideALeaf.kL21Step2 (after the cast's window). -/
private theorem rcLg1sAOpStep22_gen_face2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLg1sAOpStep22_gen_cast1_1 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step2 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kL21Step2 d M N P).hom ≫ (rcLg1sAOpStep22_gen_cast2_2 d M N P).hom := by
  unfold rcLg1sAOpStep22_gen_cast1_1 rcLg1sAOpStep22_gen_cast2_2 Cattrace.TwoDualizableData.RcLSideALeaf.kL21Step2 Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step2
  exact rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_far_12 _ _)))))

set_option maxHeartbeats 4000000 in
/-- Face 3: shared brick RcLSideALeaf.kL21Step3 (after the cast's window). -/
private theorem rcLg1sAOpStep22_gen_face3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLg1sAOpStep22_gen_cast2_2 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step3 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kL21Step3 d M N P).hom ≫ (rcLg1sAOpStep22_gen_cast3_3 d M N P).hom := by
  unfold rcLg1sAOpStep22_gen_cast2_2 rcLg1sAOpStep22_gen_cast3_3 Cattrace.TwoDualizableData.RcLSideALeaf.kL21Step3 Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step3
  exact rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_far_12 _ _)))))

set_option maxHeartbeats 4000000 in
/-- Face 4: shared brick RcLSideALeaf.kL21Step4 (after the cast's window). -/
private theorem rcLg1sAOpStep22_gen_face4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLg1sAOpStep22_gen_cast3_3 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step4 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kL21Step4 d M N P).hom ≫ (rcLg1sAOpStep22_gen_cast4_4 d M N P).hom := by
  unfold rcLg1sAOpStep22_gen_cast3_3 rcLg1sAOpStep22_gen_cast4_4 Cattrace.TwoDualizableData.RcLSideALeaf.kL21Step4 Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step4
  exact rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_far_12 _ _)))))

set_option maxHeartbeats 4000000 in
/-- Face 5: shared brick RcLSideALeaf.kL21Step5 (after the cast's window). -/
private theorem rcLg1sAOpStep22_gen_face5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLg1sAOpStep22_gen_cast4_4 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step5 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kL21Step5 d M N P).hom ≫ (rcLg1sAOpStep22_gen_cast5_5 d M N P).hom := by
  unfold rcLg1sAOpStep22_gen_cast4_4 rcLg1sAOpStep22_gen_cast5_5 Cattrace.TwoDualizableData.RcLSideALeaf.kL21Step5 Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step5
  exact rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_far_12 _ _)))))

set_option maxHeartbeats 4000000 in
/-- Face 6: shared brick RcLSideALeaf.kL21Step6 (after the cast's window). -/
private theorem rcLg1sAOpStep22_gen_face6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLg1sAOpStep22_gen_cast5_5 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step6 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kL21Step6 d M N P).hom ≫ (rcLg1sAOpStep22_gen_cast6_6 d M N P).hom := by
  unfold rcLg1sAOpStep22_gen_cast5_5 rcLg1sAOpStep22_gen_cast6_6 Cattrace.TwoDualizableData.RcLSideALeaf.kL21Step6 Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step6
  exact rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_far_12 _ _)))))

set_option maxHeartbeats 4000000 in
/-- Face 7: shared brick RcLSideALeaf.kL21Step7 (after the cast's window). -/
private theorem rcLg1sAOpStep22_gen_face7 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLg1sAOpStep22_gen_cast6_6 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step7 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kL21Step7 d M N P).hom ≫ (rcLg1sAOpStep22_gen_cast7_7 d M N P).hom := by
  unfold rcLg1sAOpStep22_gen_cast6_6 rcLg1sAOpStep22_gen_cast7_7 Cattrace.TwoDualizableData.RcLSideALeaf.kL21Step7 Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step7
  exact rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_far_12 _ _)))))

set_option maxHeartbeats 4000000 in
/-- Face 8: shared brick RcLSideALeaf.kL21Step8 (after the cast's window). -/
private theorem rcLg1sAOpStep22_gen_face8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLg1sAOpStep22_gen_cast7_7 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step8 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kL21Step8 d M N P).hom ≫ (rcLg1sAOpStep22_gen_cast8_8 d M N P).hom := by
  unfold rcLg1sAOpStep22_gen_cast7_7 rcLg1sAOpStep22_gen_cast8_8 Cattrace.TwoDualizableData.RcLSideALeaf.kL21Step8 Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step8
  exact rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_far_12 _ _)))))

set_option maxHeartbeats 4000000 in
/-- Face 9: shared brick RcLSideALeaf.kL21Step9 (after the cast's window). -/
private theorem rcLg1sAOpStep22_gen_face9 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLg1sAOpStep22_gen_cast8_8 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step9 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kL21Step9 d M N P).hom ≫ (rcLg1sAOpStep22_gen_cast9_9 d M N P).hom := by
  unfold rcLg1sAOpStep22_gen_cast8_8 rcLg1sAOpStep22_gen_cast9_9 Cattrace.TwoDualizableData.RcLSideALeaf.kL21Step9 Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step9
  exact rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_lift _ (rcLg1sAOpStep22_gen_far_12 _ _)))))

/-- **Bridge of `rcLg1sAOpStep22`** (J pattern, cut (9, 9)): κ(w)'s tail `kL21Step10…kL21Step30` read backwards, the step's cast re-spelled at the common words, κ(w′)'s tail `kL22Step10…kL22Step39` — kit cells of the κ-runs and the step only. -/
noncomputable def Bridge_rcLg1sAOpStep22 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kL21Word30 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kL22Word39 d M N P :=
  (Cattrace.TwoDualizableData.RcLSideALeaf.kL21Step30 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kL21Step29 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kL21Step28 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kL21Step27 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kL21Step26 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kL21Step25 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kL21Step24 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kL21Step23 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kL21Step22 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kL21Step21 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kL21Step20 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kL21Step19 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kL21Step18 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kL21Step17 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kL21Step16 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kL21Step15 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kL21Step14 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kL21Step13 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kL21Step12 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kL21Step11 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kL21Step10 d M N P).symm ≪≫
    rcLg1sAOpStep22_gen_cast9_9 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step10 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step11 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step12 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step13 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step14 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step15 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step16 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step17 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step18 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step19 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step20 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step21 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step22 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step23 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step24 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step25 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step26 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step27 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step28 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step29 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step30 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step31 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step32 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step33 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step34 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step35 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step36 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step37 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step38 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL22Step39 d M N P

set_option maxHeartbeats 4000000 in
/-- **The hex square of `rcLg1sAOpStep22`**: the step followed by κ(w′) equals κ(w) followed by the Bridge — 9 faces between the shared bricks, then κ(w)'s tail cancels against its inverse. -/
@[reassoc]
theorem hex_rcLg1sAOpStep22 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcLg1sAOpStep22 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kL22C d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kL21C d M N P).hom ≫ (Bridge_rcLg1sAOpStep22 d M N P).hom := by
  unfold Bridge_rcLg1sAOpStep22 Cattrace.TwoDualizableData.RcLSideALeaf.kL21C Cattrace.TwoDualizableData.RcLSideALeaf.kL22C
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
  first
    | rw [reassoc_of% rcLg1sAOpStep22_gen_face1]
    | rw [rcLg1sAOpStep22_gen_face1]
  first
    | rw [reassoc_of% rcLg1sAOpStep22_gen_face2]
    | rw [rcLg1sAOpStep22_gen_face2]
  first
    | rw [reassoc_of% rcLg1sAOpStep22_gen_face3]
    | rw [rcLg1sAOpStep22_gen_face3]
  first
    | rw [reassoc_of% rcLg1sAOpStep22_gen_face4]
    | rw [rcLg1sAOpStep22_gen_face4]
  first
    | rw [reassoc_of% rcLg1sAOpStep22_gen_face5]
    | rw [rcLg1sAOpStep22_gen_face5]
  first
    | rw [reassoc_of% rcLg1sAOpStep22_gen_face6]
    | rw [rcLg1sAOpStep22_gen_face6]
  first
    | rw [reassoc_of% rcLg1sAOpStep22_gen_face7]
    | rw [rcLg1sAOpStep22_gen_face7]
  first
    | rw [reassoc_of% rcLg1sAOpStep22_gen_face8]
    | rw [rcLg1sAOpStep22_gen_face8]
  first
    | rw [reassoc_of% rcLg1sAOpStep22_gen_face9]
    | rw [rcLg1sAOpStep22_gen_face9]


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
