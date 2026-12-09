import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.K.P203
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# rcR_sideA_leaf: the bridge of `rcRblockSwapOpStep1` as the J pattern (G4 far-commutation generator, cprime/es_hx_jpat.py; plan (b′) 2026-10-31)
The two κ-ends of the SIGMA step `rcRblockSwapOpStep1` differ as 1-cells; the Bridge is κ(w)'s tail after the 4 shared bricks read backwards, the step's cast
re-spelled at the common words, κ(w′)'s tail after its 4 shared bricks; the hex is PROVED by the faces below (far commutations of the cast past the shared bricks, cast segments).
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
private theorem rcRblockSwapOpStep1_gen_lift {a b c : B} (w : a ⟶ b) {p q r s : b ⟶ c} {x : p ≅ q} {y : q ≅ r} {y' : p ≅ s} {x' : s ≅ r}
    (h : x.hom ≫ y.hom = y'.hom ≫ x'.hom) :
    (whiskerLeftIso w x).hom ≫ (whiskerLeftIso w y).hom = (whiskerLeftIso w y').hom ≫ (whiskerLeftIso w x').hom := by
  simp only [whiskerLeftIso_hom, ← whiskerLeft_comp, h]

omit [SymmetricMonoidalBicategory B] in
/-- Far commutation of a cell on 2 letters (into 2) with any iso of the rest of the word. -/
private theorem rcRblockSwapOpStep1_gen_far_22 {O0 Oa1 Oq Ob1 Ow : B} {f1 : O0 ⟶ Oa1} {f2 : Oa1 ⟶ Oq} {g1 : O0 ⟶ Ob1} {g2 : Ob1 ⟶ Oq} {S S' : Oq ⟶ Ow} (X : f1 ≫ f2 ≅ g1 ≫ g2) (ρ : S ≅ S') :
    ((α_ f1 f2 S).symm ≪≫ whiskerRightIso X S ≪≫ α_ g1 g2 S).hom ≫ (whiskerLeftIso g1 (whiskerLeftIso g2 (ρ))).hom =
      (whiskerLeftIso f1 (whiskerLeftIso f2 (ρ))).hom ≫ ((α_ f1 f2 S').symm ≪≫ whiskerRightIso X S' ≪≫ α_ g1 g2 S').hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  calc _ = (α_ f1 f2 S).inv ≫ (X.hom ▷ S ≫ (g1 ≫ g2) ◁ ρ.hom) ≫ (α_ g1 g2 S').hom := by bicategory
    _ = (α_ f1 f2 S).inv ≫ ((f1 ≫ f2) ◁ ρ.hom ≫ X.hom ▷ S') ≫ (α_ g1 g2 S').hom := by rw [whisker_exchange]
    _ = _ := by bicategory

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 1 and κ(w′)'s brick 1 (the text of `rcRblockSwapOpStep1`, the letters inferred). -/
noncomputable def rcRblockSwapOpStep1_gen_cast1_1 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kL0Word1 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kR1Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkSrcSwapAbove d.ev d.evDual) _ ≪≫ α_ _ _ _))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 2 and κ(w′)'s brick 2 (the text of `rcRblockSwapOpStep1`, the letters inferred). -/
noncomputable def rcRblockSwapOpStep1_gen_cast2_2 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kL0Word2 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kR1Word2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkSrcSwapAbove d.ev d.evDual) _ ≪≫ α_ _ _ _))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 3 and κ(w′)'s brick 3 (the text of `rcRblockSwapOpStep1`, the letters inferred). -/
noncomputable def rcRblockSwapOpStep1_gen_cast3_3 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kL0Word3 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kR1Word3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkSrcSwapAbove d.ev d.evDual) _ ≪≫ α_ _ _ _))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 4 and κ(w′)'s brick 4 (the text of `rcRblockSwapOpStep1`, the letters inferred). -/
noncomputable def rcRblockSwapOpStep1_gen_cast4_4 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kL0Word4 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kR1Word4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkSrcSwapAbove d.ev d.evDual) _ ≪≫ α_ _ _ _))))

set_option maxHeartbeats 4000000 in
/-- Face 1: shared brick RcRSideALeaf.kL0Step1 (after the cast's window). -/
private theorem rcRblockSwapOpStep1_gen_face1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep1 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kR1Step1 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kL0Step1 d M N P).hom ≫ (rcRblockSwapOpStep1_gen_cast1_1 d M N P).hom := by
  unfold rcRblockSwapOpStep1 rcRblockSwapOpStep1_gen_cast1_1 Cattrace.TwoDualizableData.RcRSideALeaf.kL0Step1 Cattrace.TwoDualizableData.RcRSideALeaf.kR1Step1
  exact rcRblockSwapOpStep1_gen_lift _ (rcRblockSwapOpStep1_gen_lift _ (rcRblockSwapOpStep1_gen_lift _ (rcRblockSwapOpStep1_gen_far_22 _ _)))

set_option maxHeartbeats 4000000 in
/-- Face 2: shared brick RcRSideALeaf.kL0Step2 (after the cast's window). -/
private theorem rcRblockSwapOpStep1_gen_face2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep1_gen_cast1_1 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kR1Step2 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kL0Step2 d M N P).hom ≫ (rcRblockSwapOpStep1_gen_cast2_2 d M N P).hom := by
  unfold rcRblockSwapOpStep1_gen_cast1_1 rcRblockSwapOpStep1_gen_cast2_2 Cattrace.TwoDualizableData.RcRSideALeaf.kL0Step2 Cattrace.TwoDualizableData.RcRSideALeaf.kR1Step2
  exact rcRblockSwapOpStep1_gen_lift _ (rcRblockSwapOpStep1_gen_lift _ (rcRblockSwapOpStep1_gen_lift _ (rcRblockSwapOpStep1_gen_far_22 _ _)))

set_option maxHeartbeats 4000000 in
/-- Face 3: shared brick RcRSideALeaf.kL0Step3 (after the cast's window). -/
private theorem rcRblockSwapOpStep1_gen_face3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep1_gen_cast2_2 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kR1Step3 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kL0Step3 d M N P).hom ≫ (rcRblockSwapOpStep1_gen_cast3_3 d M N P).hom := by
  unfold rcRblockSwapOpStep1_gen_cast2_2 rcRblockSwapOpStep1_gen_cast3_3 Cattrace.TwoDualizableData.RcRSideALeaf.kL0Step3 Cattrace.TwoDualizableData.RcRSideALeaf.kR1Step3
  exact rcRblockSwapOpStep1_gen_lift _ (rcRblockSwapOpStep1_gen_lift _ (rcRblockSwapOpStep1_gen_lift _ (rcRblockSwapOpStep1_gen_far_22 _ _)))

set_option maxHeartbeats 4000000 in
/-- Face 4: shared brick RcRSideALeaf.kL0Step4 (after the cast's window). -/
private theorem rcRblockSwapOpStep1_gen_face4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep1_gen_cast3_3 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kR1Step4 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kL0Step4 d M N P).hom ≫ (rcRblockSwapOpStep1_gen_cast4_4 d M N P).hom := by
  unfold rcRblockSwapOpStep1_gen_cast3_3 rcRblockSwapOpStep1_gen_cast4_4 Cattrace.TwoDualizableData.RcRSideALeaf.kL0Step4 Cattrace.TwoDualizableData.RcRSideALeaf.kR1Step4
  exact rcRblockSwapOpStep1_gen_lift _ (rcRblockSwapOpStep1_gen_lift _ (rcRblockSwapOpStep1_gen_lift _ (rcRblockSwapOpStep1_gen_far_22 _ _)))

/-- **Bridge of `rcRblockSwapOpStep1`** (J pattern, cut (4, 4)): κ(w)'s tail `kL0Step5…kL0Step33` read backwards, the step's cast re-spelled at the common words, κ(w′)'s tail `kR1Step5…kR1Step32` — kit cells of the κ-runs and the step only. -/
noncomputable def Bridge_rcRblockSwapOpStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kL0Word33 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kR1Word32 d M N P :=
  (Cattrace.TwoDualizableData.RcRSideALeaf.kL0Step33 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL0Step32 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL0Step31 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL0Step30 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL0Step29 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL0Step28 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL0Step27 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL0Step26 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL0Step25 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL0Step24 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL0Step23 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL0Step22 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL0Step21 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL0Step20 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL0Step19 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL0Step18 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL0Step17 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL0Step16 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL0Step15 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL0Step14 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL0Step13 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL0Step12 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL0Step11 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL0Step10 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL0Step9 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL0Step8 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL0Step7 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL0Step6 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL0Step5 d M N P).symm ≪≫
    rcRblockSwapOpStep1_gen_cast4_4 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR1Step5 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR1Step6 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR1Step7 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR1Step8 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR1Step9 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR1Step10 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR1Step11 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR1Step12 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR1Step13 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR1Step14 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR1Step15 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR1Step16 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR1Step17 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR1Step18 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR1Step19 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR1Step20 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR1Step21 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR1Step22 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR1Step23 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR1Step24 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR1Step25 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR1Step26 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR1Step27 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR1Step28 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR1Step29 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR1Step30 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR1Step31 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR1Step32 d M N P

set_option maxHeartbeats 4000000 in
/-- **The hex square of `rcRblockSwapOpStep1`**: the step followed by κ(w′) equals κ(w) followed by the Bridge — 4 faces between the shared bricks, then κ(w)'s tail cancels against its inverse. -/
@[reassoc]
theorem hex_rcRblockSwapOpStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcRblockSwapOpStep1 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kR1C d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kL0C d M N P).hom ≫ (Bridge_rcRblockSwapOpStep1 d M N P).hom := by
  unfold Bridge_rcRblockSwapOpStep1 Cattrace.TwoDualizableData.RcRSideALeaf.kL0C Cattrace.TwoDualizableData.RcRSideALeaf.kR1C
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
  first
    | rw [reassoc_of% rcRblockSwapOpStep1_gen_face1]
    | rw [rcRblockSwapOpStep1_gen_face1]
  first
    | rw [reassoc_of% rcRblockSwapOpStep1_gen_face2]
    | rw [rcRblockSwapOpStep1_gen_face2]
  first
    | rw [reassoc_of% rcRblockSwapOpStep1_gen_face3]
    | rw [rcRblockSwapOpStep1_gen_face3]
  first
    | rw [reassoc_of% rcRblockSwapOpStep1_gen_face4]
    | rw [rcRblockSwapOpStep1_gen_face4]


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
