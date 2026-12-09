import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.K.P203
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# rcR_sideA_leaf: the bridge of `rcRpentRnAOpStep55` as the J pattern (G4 far-commutation generator, cprime/es_hx_jpat.py; plan (b′) 2026-10-31)
The two κ-ends of the CAST step `rcRpentRnAOpStep55` differ as 1-cells; the Bridge is κ(w)'s tail after the 8 shared bricks read backwards, the step's cast
re-spelled at the common words, κ(w′)'s tail after its 8 shared bricks; the hex is PROVED by the faces below (far commutations of the cast past the shared bricks, cast segments).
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
private theorem rcRpentRnAOpStep55_gen_lift {a b c : B} (w : a ⟶ b) {p q r s : b ⟶ c} {x : p ≅ q} {y : q ≅ r} {y' : p ≅ s} {x' : s ≅ r}
    (h : x.hom ≫ y.hom = y'.hom ≫ x'.hom) :
    (whiskerLeftIso w x).hom ≫ (whiskerLeftIso w y).hom = (whiskerLeftIso w y').hom ≫ (whiskerLeftIso w x').hom := by
  simp only [whiskerLeftIso_hom, ← whiskerLeft_comp, h]

omit [SymmetricMonoidalBicategory B] in
/-- Far commutation of a cell on 2 letters (into 2) with any iso of the rest of the word. -/
private theorem rcRpentRnAOpStep55_gen_far_22 {O0 Oa1 Oq Ob1 Ow : B} {f1 : O0 ⟶ Oa1} {f2 : Oa1 ⟶ Oq} {g1 : O0 ⟶ Ob1} {g2 : Ob1 ⟶ Oq} {S S' : Oq ⟶ Ow} (X : f1 ≫ f2 ≅ g1 ≫ g2) (ρ : S ≅ S') :
    ((α_ f1 f2 S).symm ≪≫ whiskerRightIso X S ≪≫ α_ g1 g2 S).hom ≫ (whiskerLeftIso g1 (whiskerLeftIso g2 (ρ))).hom =
      (whiskerLeftIso f1 (whiskerLeftIso f2 (ρ))).hom ≫ ((α_ f1 f2 S').symm ≪≫ whiskerRightIso X S' ≪≫ α_ g1 g2 S').hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  calc _ = (α_ f1 f2 S).inv ≫ (X.hom ▷ S ≫ (g1 ≫ g2) ◁ ρ.hom) ≫ (α_ g1 g2 S').hom := by bicategory
    _ = (α_ f1 f2 S).inv ≫ ((f1 ≫ f2) ◁ ρ.hom ≫ X.hom ▷ S') ≫ (α_ g1 g2 S').hom := by rw [whisker_exchange]
    _ = _ := by bicategory

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 1 and κ(w′)'s brick 1 (the text of `rcRpentRnAOpStep55`, the letters inferred). -/
noncomputable def rcRpentRnAOpStep55_gen_cast1_1 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kR100Word1 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kR101Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (slideOverT d.ev A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) _ ≪≫ α_ _ _ _))))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 2 and κ(w′)'s brick 2 (the text of `rcRpentRnAOpStep55`, the letters inferred). -/
noncomputable def rcRpentRnAOpStep55_gen_cast2_2 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kR100Word2 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kR101Word2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (slideOverT d.ev A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) _ ≪≫ α_ _ _ _))))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 3 and κ(w′)'s brick 3 (the text of `rcRpentRnAOpStep55`, the letters inferred). -/
noncomputable def rcRpentRnAOpStep55_gen_cast3_3 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kR100Word3 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kR101Word3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (slideOverT d.ev A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) _ ≪≫ α_ _ _ _))))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 4 and κ(w′)'s brick 4 (the text of `rcRpentRnAOpStep55`, the letters inferred). -/
noncomputable def rcRpentRnAOpStep55_gen_cast4_4 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kR100Word4 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kR101Word4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (slideOverT d.ev A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) _ ≪≫ α_ _ _ _))))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 5 and κ(w′)'s brick 5 (the text of `rcRpentRnAOpStep55`, the letters inferred). -/
noncomputable def rcRpentRnAOpStep55_gen_cast5_5 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kR100Word5 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kR101Word5 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (slideOverT d.ev A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) _ ≪≫ α_ _ _ _))))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 6 and κ(w′)'s brick 6 (the text of `rcRpentRnAOpStep55`, the letters inferred). -/
noncomputable def rcRpentRnAOpStep55_gen_cast6_6 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kR100Word6 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kR101Word6 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (slideOverT d.ev A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) _ ≪≫ α_ _ _ _))))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 7 and κ(w′)'s brick 7 (the text of `rcRpentRnAOpStep55`, the letters inferred). -/
noncomputable def rcRpentRnAOpStep55_gen_cast7_7 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kR100Word7 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kR101Word7 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (slideOverT d.ev A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) _ ≪≫ α_ _ _ _))))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 8 and κ(w′)'s brick 8 (the text of `rcRpentRnAOpStep55`, the letters inferred). -/
noncomputable def rcRpentRnAOpStep55_gen_cast8_8 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kR100Word8 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kR101Word8 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (slideOverT d.ev A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) _ ≪≫ α_ _ _ _))))))))))))))

set_option maxHeartbeats 4000000 in
/-- Face 1: shared brick RcRSideALeaf.kR100Step1 (before the cast's window). -/
private theorem rcRpentRnAOpStep55_gen_face1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRpentRnAOpStep55 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kR101Step1 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kR100Step1 d M N P).hom ≫ (rcRpentRnAOpStep55_gen_cast1_1 d M N P).hom := by
  unfold rcRpentRnAOpStep55 rcRpentRnAOpStep55_gen_cast1_1 Cattrace.TwoDualizableData.RcRSideALeaf.kR100Step1 Cattrace.TwoDualizableData.RcRSideALeaf.kR101Step1
  exact rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ ((rcRpentRnAOpStep55_gen_far_22 _ _).symm))))

set_option maxHeartbeats 4000000 in
/-- Face 2: shared brick RcRSideALeaf.kR100Step2 (before the cast's window). -/
private theorem rcRpentRnAOpStep55_gen_face2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRpentRnAOpStep55_gen_cast1_1 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kR101Step2 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kR100Step2 d M N P).hom ≫ (rcRpentRnAOpStep55_gen_cast2_2 d M N P).hom := by
  unfold rcRpentRnAOpStep55_gen_cast1_1 rcRpentRnAOpStep55_gen_cast2_2 Cattrace.TwoDualizableData.RcRSideALeaf.kR100Step2 Cattrace.TwoDualizableData.RcRSideALeaf.kR101Step2
  exact rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ ((rcRpentRnAOpStep55_gen_far_22 _ _).symm)))))

set_option maxHeartbeats 4000000 in
/-- Face 3: shared brick RcRSideALeaf.kR100Step3 (before the cast's window). -/
private theorem rcRpentRnAOpStep55_gen_face3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRpentRnAOpStep55_gen_cast2_2 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kR101Step3 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kR100Step3 d M N P).hom ≫ (rcRpentRnAOpStep55_gen_cast3_3 d M N P).hom := by
  unfold rcRpentRnAOpStep55_gen_cast2_2 rcRpentRnAOpStep55_gen_cast3_3 Cattrace.TwoDualizableData.RcRSideALeaf.kR100Step3 Cattrace.TwoDualizableData.RcRSideALeaf.kR101Step3
  exact rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ ((rcRpentRnAOpStep55_gen_far_22 _ _).symm))))))

set_option maxHeartbeats 4000000 in
/-- Face 4: shared brick RcRSideALeaf.kR100Step4 (before the cast's window). -/
private theorem rcRpentRnAOpStep55_gen_face4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRpentRnAOpStep55_gen_cast3_3 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kR101Step4 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kR100Step4 d M N P).hom ≫ (rcRpentRnAOpStep55_gen_cast4_4 d M N P).hom := by
  unfold rcRpentRnAOpStep55_gen_cast3_3 rcRpentRnAOpStep55_gen_cast4_4 Cattrace.TwoDualizableData.RcRSideALeaf.kR100Step4 Cattrace.TwoDualizableData.RcRSideALeaf.kR101Step4
  exact rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ ((rcRpentRnAOpStep55_gen_far_22 _ _).symm)))))))

set_option maxHeartbeats 4000000 in
/-- Face 5: shared brick RcRSideALeaf.kR100Step5 (before the cast's window). -/
private theorem rcRpentRnAOpStep55_gen_face5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRpentRnAOpStep55_gen_cast4_4 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kR101Step5 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kR100Step5 d M N P).hom ≫ (rcRpentRnAOpStep55_gen_cast5_5 d M N P).hom := by
  unfold rcRpentRnAOpStep55_gen_cast4_4 rcRpentRnAOpStep55_gen_cast5_5 Cattrace.TwoDualizableData.RcRSideALeaf.kR100Step5 Cattrace.TwoDualizableData.RcRSideALeaf.kR101Step5
  exact rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ ((rcRpentRnAOpStep55_gen_far_22 _ _).symm))))))))

set_option maxHeartbeats 4000000 in
/-- Face 6: shared brick RcRSideALeaf.kR100Step6 (before the cast's window). -/
private theorem rcRpentRnAOpStep55_gen_face6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRpentRnAOpStep55_gen_cast5_5 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kR101Step6 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kR100Step6 d M N P).hom ≫ (rcRpentRnAOpStep55_gen_cast6_6 d M N P).hom := by
  unfold rcRpentRnAOpStep55_gen_cast5_5 rcRpentRnAOpStep55_gen_cast6_6 Cattrace.TwoDualizableData.RcRSideALeaf.kR100Step6 Cattrace.TwoDualizableData.RcRSideALeaf.kR101Step6
  exact rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ ((rcRpentRnAOpStep55_gen_far_22 _ _).symm)))))))))

set_option maxHeartbeats 4000000 in
/-- Face 7: shared brick RcRSideALeaf.kR100Step7 (before the cast's window). -/
private theorem rcRpentRnAOpStep55_gen_face7 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRpentRnAOpStep55_gen_cast6_6 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kR101Step7 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kR100Step7 d M N P).hom ≫ (rcRpentRnAOpStep55_gen_cast7_7 d M N P).hom := by
  unfold rcRpentRnAOpStep55_gen_cast6_6 rcRpentRnAOpStep55_gen_cast7_7 Cattrace.TwoDualizableData.RcRSideALeaf.kR100Step7 Cattrace.TwoDualizableData.RcRSideALeaf.kR101Step7
  exact rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ ((rcRpentRnAOpStep55_gen_far_22 _ _).symm))))))))))

set_option maxHeartbeats 4000000 in
/-- Face 8: shared brick RcRSideALeaf.kR100Step8 (before the cast's window). -/
private theorem rcRpentRnAOpStep55_gen_face8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRpentRnAOpStep55_gen_cast7_7 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kR101Step8 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kR100Step8 d M N P).hom ≫ (rcRpentRnAOpStep55_gen_cast8_8 d M N P).hom := by
  unfold rcRpentRnAOpStep55_gen_cast7_7 rcRpentRnAOpStep55_gen_cast8_8 Cattrace.TwoDualizableData.RcRSideALeaf.kR100Step8 Cattrace.TwoDualizableData.RcRSideALeaf.kR101Step8 Cattrace.TwoDualizableData.RcRSideALeaf.kR100Aux1 Cattrace.TwoDualizableData.RcRSideALeaf.kR101Aux1
  exact rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ (rcRpentRnAOpStep55_gen_lift _ ((rcRpentRnAOpStep55_gen_far_22 _ _).symm)))))))))))

/-- **Bridge of `rcRpentRnAOpStep55`** (J pattern, cut (8, 8)): κ(w)'s tail `kR100Step9…kR100Step9` read backwards, the step's cast re-spelled at the common words, κ(w′)'s tail `(none)` — kit cells of the κ-runs and the step only. -/
noncomputable def Bridge_rcRpentRnAOpStep55 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kR100Word9 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kR101Word8 d M N P :=
  (Cattrace.TwoDualizableData.RcRSideALeaf.kR100Step9 d M N P).symm ≪≫
    rcRpentRnAOpStep55_gen_cast8_8 d M N P

set_option maxHeartbeats 4000000 in
/-- **The hex square of `rcRpentRnAOpStep55`**: the step followed by κ(w′) equals κ(w) followed by the Bridge — 8 faces between the shared bricks, then κ(w)'s tail cancels against its inverse. -/
@[reassoc]
theorem hex_rcRpentRnAOpStep55 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcRpentRnAOpStep55 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kR101C d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kR100C d M N P).hom ≫ (Bridge_rcRpentRnAOpStep55 d M N P).hom := by
  unfold Bridge_rcRpentRnAOpStep55 Cattrace.TwoDualizableData.RcRSideALeaf.kR100C Cattrace.TwoDualizableData.RcRSideALeaf.kR101C
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
  first
    | rw [reassoc_of% rcRpentRnAOpStep55_gen_face1]
    | rw [rcRpentRnAOpStep55_gen_face1]
  first
    | rw [reassoc_of% rcRpentRnAOpStep55_gen_face2]
    | rw [rcRpentRnAOpStep55_gen_face2]
  first
    | rw [reassoc_of% rcRpentRnAOpStep55_gen_face3]
    | rw [rcRpentRnAOpStep55_gen_face3]
  first
    | rw [reassoc_of% rcRpentRnAOpStep55_gen_face4]
    | rw [rcRpentRnAOpStep55_gen_face4]
  first
    | rw [reassoc_of% rcRpentRnAOpStep55_gen_face5]
    | rw [rcRpentRnAOpStep55_gen_face5]
  first
    | rw [reassoc_of% rcRpentRnAOpStep55_gen_face6]
    | rw [rcRpentRnAOpStep55_gen_face6]
  first
    | rw [reassoc_of% rcRpentRnAOpStep55_gen_face7]
    | rw [rcRpentRnAOpStep55_gen_face7]
  first
    | rw [reassoc_of% rcRpentRnAOpStep55_gen_face8]
    | rw [rcRpentRnAOpStep55_gen_face8]


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
