import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.K.P203
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# rcR_sideA_leaf: the bridge of `rcRg1rAOpStep63` as the J pattern (G4 far-commutation generator, cprime/es_hx_jpat.py; plan (b′) 2026-10-31)
The two κ-ends of the SIGMA step `rcRg1rAOpStep63` differ as 1-cells; the Bridge is κ(w)'s tail after the 11 shared bricks read backwards, the step's cast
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
private theorem rcRg1rAOpStep63_gen_lift {a b c : B} (w : a ⟶ b) {p q r s : b ⟶ c} {x : p ≅ q} {y : q ≅ r} {y' : p ≅ s} {x' : s ≅ r}
    (h : x.hom ≫ y.hom = y'.hom ≫ x'.hom) :
    (whiskerLeftIso w x).hom ≫ (whiskerLeftIso w y).hom = (whiskerLeftIso w y').hom ≫ (whiskerLeftIso w x').hom := by
  simp only [whiskerLeftIso_hom, ← whiskerLeft_comp, h]

omit [SymmetricMonoidalBicategory B] in
/-- Far commutation of a cell on 2 letters (into 2) with any iso of the rest of the word. -/
private theorem rcRg1rAOpStep63_gen_far_22 {O0 Oa1 Oq Ob1 Ow : B} {f1 : O0 ⟶ Oa1} {f2 : Oa1 ⟶ Oq} {g1 : O0 ⟶ Ob1} {g2 : Ob1 ⟶ Oq} {S S' : Oq ⟶ Ow} (X : f1 ≫ f2 ≅ g1 ≫ g2) (ρ : S ≅ S') :
    ((α_ f1 f2 S).symm ≪≫ whiskerRightIso X S ≪≫ α_ g1 g2 S).hom ≫ (whiskerLeftIso g1 (whiskerLeftIso g2 (ρ))).hom =
      (whiskerLeftIso f1 (whiskerLeftIso f2 (ρ))).hom ≫ ((α_ f1 f2 S').symm ≪≫ whiskerRightIso X S' ≪≫ α_ g1 g2 S').hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  calc _ = (α_ f1 f2 S).inv ≫ (X.hom ▷ S ≫ (g1 ≫ g2) ◁ ρ.hom) ≫ (α_ g1 g2 S').hom := by bicategory
    _ = (α_ f1 f2 S).inv ≫ ((f1 ≫ f2) ◁ ρ.hom ≫ X.hom ▷ S') ≫ (α_ g1 g2 S').hom := by rw [whisker_exchange]
    _ = _ := by bicategory

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 1 and κ(w′)'s brick 1 (the text of `rcRg1rAOpStep63`, the letters inferred). -/
noncomputable def rcRg1rAOpStep63_gen_cast1_1 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kL62Word1 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kL63Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((sinkTopEmptyPast d.coevDual d.coevDual)))))))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 2 and κ(w′)'s brick 2 (the text of `rcRg1rAOpStep63`, the letters inferred). -/
noncomputable def rcRg1rAOpStep63_gen_cast2_2 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kL62Word2 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kL63Word2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((sinkTopEmptyPast d.coevDual d.coevDual)))))))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 3 and κ(w′)'s brick 3 (the text of `rcRg1rAOpStep63`, the letters inferred). -/
noncomputable def rcRg1rAOpStep63_gen_cast3_3 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kL62Word3 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kL63Word3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((sinkTopEmptyPast d.coevDual d.coevDual)))))))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 4 and κ(w′)'s brick 4 (the text of `rcRg1rAOpStep63`, the letters inferred). -/
noncomputable def rcRg1rAOpStep63_gen_cast4_4 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kL62Word4 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kL63Word4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((sinkTopEmptyPast d.coevDual d.coevDual)))))))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 5 and κ(w′)'s brick 5 (the text of `rcRg1rAOpStep63`, the letters inferred). -/
noncomputable def rcRg1rAOpStep63_gen_cast5_5 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kL62Word5 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kL63Word5 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((sinkTopEmptyPast d.coevDual d.coevDual)))))))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 6 and κ(w′)'s brick 6 (the text of `rcRg1rAOpStep63`, the letters inferred). -/
noncomputable def rcRg1rAOpStep63_gen_cast6_6 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kL62Word6 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kL63Word6 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((sinkTopEmptyPast d.coevDual d.coevDual)))))))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 7 and κ(w′)'s brick 7 (the text of `rcRg1rAOpStep63`, the letters inferred). -/
noncomputable def rcRg1rAOpStep63_gen_cast7_7 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kL62Word7 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kL63Word7 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((sinkTopEmptyPast d.coevDual d.coevDual)))))))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 8 and κ(w′)'s brick 8 (the text of `rcRg1rAOpStep63`, the letters inferred). -/
noncomputable def rcRg1rAOpStep63_gen_cast8_8 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kL62Word8 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kL63Word8 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((sinkTopEmptyPast d.coevDual d.coevDual)))))))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 9 and κ(w′)'s brick 9 (the text of `rcRg1rAOpStep63`, the letters inferred). -/
noncomputable def rcRg1rAOpStep63_gen_cast9_9 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kL62Word9 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kL63Word9 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((sinkTopEmptyPast d.coevDual d.coevDual)))))))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 10 and κ(w′)'s brick 10 (the text of `rcRg1rAOpStep63`, the letters inferred). -/
noncomputable def rcRg1rAOpStep63_gen_cast10_10 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kL62Word10 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kL63Word10 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((sinkTopEmptyPast d.coevDual d.coevDual)))))))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 11 and κ(w′)'s brick 11 (the text of `rcRg1rAOpStep63`, the letters inferred). -/
noncomputable def rcRg1rAOpStep63_gen_cast11_11 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kL62Word11 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kL63Word11 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((sinkTopEmptyPast d.coevDual d.coevDual)))))))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- Face 1: shared brick RcRSideALeaf.kL62Step1 (before the cast's window). -/
private theorem rcRg1rAOpStep63_gen_face1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRg1rAOpStep63 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kL63Step1 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kL62Step1 d M N P).hom ≫ (rcRg1rAOpStep63_gen_cast1_1 d M N P).hom := by
  unfold rcRg1rAOpStep63 rcRg1rAOpStep63_gen_cast1_1 Cattrace.TwoDualizableData.RcRSideALeaf.kL62Step1 Cattrace.TwoDualizableData.RcRSideALeaf.kL63Step1
  exact rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ ((rcRg1rAOpStep63_gen_far_22 _ _).symm))))))))))

set_option maxHeartbeats 4000000 in
/-- Face 2: shared brick RcRSideALeaf.kL62Step2 (before the cast's window). -/
private theorem rcRg1rAOpStep63_gen_face2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRg1rAOpStep63_gen_cast1_1 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kL63Step2 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kL62Step2 d M N P).hom ≫ (rcRg1rAOpStep63_gen_cast2_2 d M N P).hom := by
  unfold rcRg1rAOpStep63_gen_cast1_1 rcRg1rAOpStep63_gen_cast2_2 Cattrace.TwoDualizableData.RcRSideALeaf.kL62Step2 Cattrace.TwoDualizableData.RcRSideALeaf.kL63Step2 Cattrace.TwoDualizableData.RcRSideALeaf.kL62Aux1 Cattrace.TwoDualizableData.RcRSideALeaf.kL63Aux1
  exact rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ ((rcRg1rAOpStep63_gen_far_22 _ _).symm)))))))))

set_option maxHeartbeats 4000000 in
/-- Face 3: shared brick RcRSideALeaf.kL62Step3 (before the cast's window). -/
private theorem rcRg1rAOpStep63_gen_face3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRg1rAOpStep63_gen_cast2_2 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kL63Step3 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kL62Step3 d M N P).hom ≫ (rcRg1rAOpStep63_gen_cast3_3 d M N P).hom := by
  unfold rcRg1rAOpStep63_gen_cast2_2 rcRg1rAOpStep63_gen_cast3_3 Cattrace.TwoDualizableData.RcRSideALeaf.kL62Step3 Cattrace.TwoDualizableData.RcRSideALeaf.kL63Step3
  exact rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ ((rcRg1rAOpStep63_gen_far_22 _ _).symm))

set_option maxHeartbeats 4000000 in
/-- Face 4: shared brick RcRSideALeaf.kL62Step4 (before the cast's window). -/
private theorem rcRg1rAOpStep63_gen_face4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRg1rAOpStep63_gen_cast3_3 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kL63Step4 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kL62Step4 d M N P).hom ≫ (rcRg1rAOpStep63_gen_cast4_4 d M N P).hom := by
  unfold rcRg1rAOpStep63_gen_cast3_3 rcRg1rAOpStep63_gen_cast4_4 Cattrace.TwoDualizableData.RcRSideALeaf.kL62Step4 Cattrace.TwoDualizableData.RcRSideALeaf.kL63Step4
  exact rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ ((rcRg1rAOpStep63_gen_far_22 _ _).symm)))))))))))

set_option maxHeartbeats 4000000 in
/-- Face 5: shared brick RcRSideALeaf.kL62Step5 (before the cast's window). -/
private theorem rcRg1rAOpStep63_gen_face5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRg1rAOpStep63_gen_cast4_4 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kL63Step5 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kL62Step5 d M N P).hom ≫ (rcRg1rAOpStep63_gen_cast5_5 d M N P).hom := by
  unfold rcRg1rAOpStep63_gen_cast4_4 rcRg1rAOpStep63_gen_cast5_5 Cattrace.TwoDualizableData.RcRSideALeaf.kL62Step5 Cattrace.TwoDualizableData.RcRSideALeaf.kL63Step5
  exact rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ ((rcRg1rAOpStep63_gen_far_22 _ _).symm))))))))))))

set_option maxHeartbeats 4000000 in
/-- Face 6: shared brick RcRSideALeaf.kL62Step6 (before the cast's window). -/
private theorem rcRg1rAOpStep63_gen_face6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRg1rAOpStep63_gen_cast5_5 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kL63Step6 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kL62Step6 d M N P).hom ≫ (rcRg1rAOpStep63_gen_cast6_6 d M N P).hom := by
  unfold rcRg1rAOpStep63_gen_cast5_5 rcRg1rAOpStep63_gen_cast6_6 Cattrace.TwoDualizableData.RcRSideALeaf.kL62Step6 Cattrace.TwoDualizableData.RcRSideALeaf.kL63Step6
  exact rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ ((rcRg1rAOpStep63_gen_far_22 _ _).symm)))))))))))))

set_option maxHeartbeats 4000000 in
/-- Face 7: shared brick RcRSideALeaf.kL62Step7 (before the cast's window). -/
private theorem rcRg1rAOpStep63_gen_face7 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRg1rAOpStep63_gen_cast6_6 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kL63Step7 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kL62Step7 d M N P).hom ≫ (rcRg1rAOpStep63_gen_cast7_7 d M N P).hom := by
  unfold rcRg1rAOpStep63_gen_cast6_6 rcRg1rAOpStep63_gen_cast7_7 Cattrace.TwoDualizableData.RcRSideALeaf.kL62Step7 Cattrace.TwoDualizableData.RcRSideALeaf.kL63Step7
  exact rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ ((rcRg1rAOpStep63_gen_far_22 _ _).symm))))))))))))))

set_option maxHeartbeats 4000000 in
/-- Face 8: shared brick RcRSideALeaf.kL62Step8 (before the cast's window). -/
private theorem rcRg1rAOpStep63_gen_face8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRg1rAOpStep63_gen_cast7_7 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kL63Step8 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kL62Step8 d M N P).hom ≫ (rcRg1rAOpStep63_gen_cast8_8 d M N P).hom := by
  unfold rcRg1rAOpStep63_gen_cast7_7 rcRg1rAOpStep63_gen_cast8_8 Cattrace.TwoDualizableData.RcRSideALeaf.kL62Step8 Cattrace.TwoDualizableData.RcRSideALeaf.kL63Step8
  exact rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ ((rcRg1rAOpStep63_gen_far_22 _ _).symm)))))))))))))))

set_option maxHeartbeats 4000000 in
/-- Face 9: shared brick RcRSideALeaf.kL62Step9 (before the cast's window). -/
private theorem rcRg1rAOpStep63_gen_face9 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRg1rAOpStep63_gen_cast8_8 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kL63Step9 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kL62Step9 d M N P).hom ≫ (rcRg1rAOpStep63_gen_cast9_9 d M N P).hom := by
  unfold rcRg1rAOpStep63_gen_cast8_8 rcRg1rAOpStep63_gen_cast9_9 Cattrace.TwoDualizableData.RcRSideALeaf.kL62Step9 Cattrace.TwoDualizableData.RcRSideALeaf.kL63Step9
  exact rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ ((rcRg1rAOpStep63_gen_far_22 _ _).symm))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- Face 10: shared brick RcRSideALeaf.kL62Step10 (before the cast's window). -/
private theorem rcRg1rAOpStep63_gen_face10 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRg1rAOpStep63_gen_cast9_9 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kL63Step10 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kL62Step10 d M N P).hom ≫ (rcRg1rAOpStep63_gen_cast10_10 d M N P).hom := by
  unfold rcRg1rAOpStep63_gen_cast9_9 rcRg1rAOpStep63_gen_cast10_10 Cattrace.TwoDualizableData.RcRSideALeaf.kL62Step10 Cattrace.TwoDualizableData.RcRSideALeaf.kL63Step10
  exact rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ ((rcRg1rAOpStep63_gen_far_22 _ _).symm)))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- Face 11: shared brick RcRSideALeaf.kL62Step11 (before the cast's window). -/
private theorem rcRg1rAOpStep63_gen_face11 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRg1rAOpStep63_gen_cast10_10 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kL63Step11 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kL62Step11 d M N P).hom ≫ (rcRg1rAOpStep63_gen_cast11_11 d M N P).hom := by
  unfold rcRg1rAOpStep63_gen_cast10_10 rcRg1rAOpStep63_gen_cast11_11 Cattrace.TwoDualizableData.RcRSideALeaf.kL62Step11 Cattrace.TwoDualizableData.RcRSideALeaf.kL63Step11
  exact rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ (rcRg1rAOpStep63_gen_lift _ ((rcRg1rAOpStep63_gen_far_22 _ _).symm))))))))))))))))))

/-- **Bridge of `rcRg1rAOpStep63`** (J pattern, cut (11, 11)): κ(w)'s tail `kL62Step12…kL62Step12` read backwards, the step's cast re-spelled at the common words, κ(w′)'s tail `(none)` — kit cells of the κ-runs and the step only. -/
noncomputable def Bridge_rcRg1rAOpStep63 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kL62Word12 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kL63Word11 d M N P :=
  (Cattrace.TwoDualizableData.RcRSideALeaf.kL62Step12 d M N P).symm ≪≫
    rcRg1rAOpStep63_gen_cast11_11 d M N P

set_option maxHeartbeats 4000000 in
/-- **The hex square of `rcRg1rAOpStep63`**: the step followed by κ(w′) equals κ(w) followed by the Bridge — 11 faces between the shared bricks, then κ(w)'s tail cancels against its inverse. -/
@[reassoc]
theorem hex_rcRg1rAOpStep63 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcRg1rAOpStep63 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kL63C d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kL62C d M N P).hom ≫ (Bridge_rcRg1rAOpStep63 d M N P).hom := by
  unfold Bridge_rcRg1rAOpStep63 Cattrace.TwoDualizableData.RcRSideALeaf.kL62C Cattrace.TwoDualizableData.RcRSideALeaf.kL63C
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
  first
    | rw [reassoc_of% rcRg1rAOpStep63_gen_face1]
    | rw [rcRg1rAOpStep63_gen_face1]
  first
    | rw [reassoc_of% rcRg1rAOpStep63_gen_face2]
    | rw [rcRg1rAOpStep63_gen_face2]
  first
    | rw [reassoc_of% rcRg1rAOpStep63_gen_face3]
    | rw [rcRg1rAOpStep63_gen_face3]
  first
    | rw [reassoc_of% rcRg1rAOpStep63_gen_face4]
    | rw [rcRg1rAOpStep63_gen_face4]
  first
    | rw [reassoc_of% rcRg1rAOpStep63_gen_face5]
    | rw [rcRg1rAOpStep63_gen_face5]
  first
    | rw [reassoc_of% rcRg1rAOpStep63_gen_face6]
    | rw [rcRg1rAOpStep63_gen_face6]
  first
    | rw [reassoc_of% rcRg1rAOpStep63_gen_face7]
    | rw [rcRg1rAOpStep63_gen_face7]
  first
    | rw [reassoc_of% rcRg1rAOpStep63_gen_face8]
    | rw [rcRg1rAOpStep63_gen_face8]
  first
    | rw [reassoc_of% rcRg1rAOpStep63_gen_face9]
    | rw [rcRg1rAOpStep63_gen_face9]
  first
    | rw [reassoc_of% rcRg1rAOpStep63_gen_face10]
    | rw [rcRg1rAOpStep63_gen_face10]
  first
    | rw [reassoc_of% rcRg1rAOpStep63_gen_face11]
    | rw [rcRg1rAOpStep63_gen_face11]


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
