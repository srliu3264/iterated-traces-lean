import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.K.P203
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# rcR_sideA_leaf: the bridge of `rcRblockSwapOpStep8` as the J pattern (G4 far-commutation generator, cprime/es_hx_jpat.py; plan (b′) 2026-10-31)
The two κ-ends of the CAST step `rcRblockSwapOpStep8` differ as 1-cells; the Bridge is κ(w)'s tail after the 6 shared bricks read backwards, the step's cast
re-spelled at the common words, κ(w′)'s tail after its 6 shared bricks; the hex is PROVED by the faces below (far commutations of the cast past the shared bricks, cast segments).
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
private theorem rcRblockSwapOpStep8_gen_lift {a b c : B} (w : a ⟶ b) {p q r s : b ⟶ c} {x : p ≅ q} {y : q ≅ r} {y' : p ≅ s} {x' : s ≅ r}
    (h : x.hom ≫ y.hom = y'.hom ≫ x'.hom) :
    (whiskerLeftIso w x).hom ≫ (whiskerLeftIso w y).hom = (whiskerLeftIso w y').hom ≫ (whiskerLeftIso w x').hom := by
  simp only [whiskerLeftIso_hom, ← whiskerLeft_comp, h]

omit [SymmetricMonoidalBicategory B] in
/-- Far commutation of a cell on 2 letters (into 2) with any iso of the rest of the word. -/
private theorem rcRblockSwapOpStep8_gen_far_22 {O0 Oa1 Oq Ob1 Ow : B} {f1 : O0 ⟶ Oa1} {f2 : Oa1 ⟶ Oq} {g1 : O0 ⟶ Ob1} {g2 : Ob1 ⟶ Oq} {S S' : Oq ⟶ Ow} (X : f1 ≫ f2 ≅ g1 ≫ g2) (ρ : S ≅ S') :
    ((α_ f1 f2 S).symm ≪≫ whiskerRightIso X S ≪≫ α_ g1 g2 S).hom ≫ (whiskerLeftIso g1 (whiskerLeftIso g2 (ρ))).hom =
      (whiskerLeftIso f1 (whiskerLeftIso f2 (ρ))).hom ≫ ((α_ f1 f2 S').symm ≪≫ whiskerRightIso X S' ≪≫ α_ g1 g2 S').hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  calc _ = (α_ f1 f2 S).inv ≫ (X.hom ▷ S ≫ (g1 ≫ g2) ◁ ρ.hom) ≫ (α_ g1 g2 S').hom := by bicategory
    _ = (α_ f1 f2 S).inv ≫ ((f1 ≫ f2) ◁ ρ.hom ≫ X.hom ▷ S') ≫ (α_ g1 g2 S').hom := by rw [whisker_exchange]
    _ = _ := by bicategory

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 1 and κ(w′)'s brick 1 (the text of `rcRblockSwapOpStep8`, the letters inferred). -/
noncomputable def rcRblockSwapOpStep8_gen_cast1_1 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kR7Word1 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kR8Word1 d M N P :=
  whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((crossTopInsert ((braid d.dual A)) d.coev).symm) _ ≪≫ α_ _ _ _))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 2 and κ(w′)'s brick 2 (the text of `rcRblockSwapOpStep8`, the letters inferred). -/
noncomputable def rcRblockSwapOpStep8_gen_cast2_2 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kR7Word2 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kR8Word2 d M N P :=
  whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((crossTopInsert ((braid d.dual A)) d.coev).symm) _ ≪≫ α_ _ _ _))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 3 and κ(w′)'s brick 3 (the text of `rcRblockSwapOpStep8`, the letters inferred). -/
noncomputable def rcRblockSwapOpStep8_gen_cast3_3 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kR7Word3 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kR8Word3 d M N P :=
  whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((crossTopInsert ((braid d.dual A)) d.coev).symm) _ ≪≫ α_ _ _ _))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 4 and κ(w′)'s brick 4 (the text of `rcRblockSwapOpStep8`, the letters inferred). -/
noncomputable def rcRblockSwapOpStep8_gen_cast4_4 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kR7Word4 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kR8Word4 d M N P :=
  whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((crossTopInsert ((braid d.dual A)) d.coev).symm) _ ≪≫ α_ _ _ _))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 5 and κ(w′)'s brick 5 (the text of `rcRblockSwapOpStep8`, the letters inferred). -/
noncomputable def rcRblockSwapOpStep8_gen_cast5_5 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kR7Word5 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kR8Word5 d M N P :=
  whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((crossTopInsert ((braid d.dual A)) d.coev).symm) _ ≪≫ α_ _ _ _))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 6 and κ(w′)'s brick 6 (the text of `rcRblockSwapOpStep8`, the letters inferred). -/
noncomputable def rcRblockSwapOpStep8_gen_cast6_6 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kR7Word6 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kR8Word6 d M N P :=
  whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((crossTopInsert ((braid d.dual A)) d.coev).symm) _ ≪≫ α_ _ _ _))

set_option maxHeartbeats 4000000 in
/-- Face 1: shared brick RcRSideALeaf.kR7Step1 (after the cast's window). -/
private theorem rcRblockSwapOpStep8_gen_face1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep8 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kR8Step1 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step1 d M N P).hom ≫ (rcRblockSwapOpStep8_gen_cast1_1 d M N P).hom := by
  unfold rcRblockSwapOpStep8 rcRblockSwapOpStep8_gen_cast1_1 Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step1 Cattrace.TwoDualizableData.RcRSideALeaf.kR8Step1
  exact rcRblockSwapOpStep8_gen_lift _ (rcRblockSwapOpStep8_gen_far_22 _ _)

set_option maxHeartbeats 4000000 in
/-- Face 2: shared brick RcRSideALeaf.kR7Step2 (after the cast's window). -/
private theorem rcRblockSwapOpStep8_gen_face2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep8_gen_cast1_1 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kR8Step2 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step2 d M N P).hom ≫ (rcRblockSwapOpStep8_gen_cast2_2 d M N P).hom := by
  unfold rcRblockSwapOpStep8_gen_cast1_1 rcRblockSwapOpStep8_gen_cast2_2 Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step2 Cattrace.TwoDualizableData.RcRSideALeaf.kR8Step2
  exact rcRblockSwapOpStep8_gen_lift _ (rcRblockSwapOpStep8_gen_far_22 _ _)

set_option maxHeartbeats 4000000 in
/-- Face 3: shared brick RcRSideALeaf.kR7Step3 (after the cast's window). -/
private theorem rcRblockSwapOpStep8_gen_face3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep8_gen_cast2_2 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kR8Step3 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step3 d M N P).hom ≫ (rcRblockSwapOpStep8_gen_cast3_3 d M N P).hom := by
  unfold rcRblockSwapOpStep8_gen_cast2_2 rcRblockSwapOpStep8_gen_cast3_3 Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step3 Cattrace.TwoDualizableData.RcRSideALeaf.kR8Step3
  exact rcRblockSwapOpStep8_gen_lift _ (rcRblockSwapOpStep8_gen_far_22 _ _)

set_option maxHeartbeats 4000000 in
/-- Face 4: shared brick RcRSideALeaf.kR7Step4 (after the cast's window). -/
private theorem rcRblockSwapOpStep8_gen_face4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep8_gen_cast3_3 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kR8Step4 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step4 d M N P).hom ≫ (rcRblockSwapOpStep8_gen_cast4_4 d M N P).hom := by
  unfold rcRblockSwapOpStep8_gen_cast3_3 rcRblockSwapOpStep8_gen_cast4_4 Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step4 Cattrace.TwoDualizableData.RcRSideALeaf.kR8Step4
  exact rcRblockSwapOpStep8_gen_lift _ (rcRblockSwapOpStep8_gen_far_22 _ _)

set_option maxHeartbeats 4000000 in
/-- Face 5: shared brick RcRSideALeaf.kR7Step5 (after the cast's window). -/
private theorem rcRblockSwapOpStep8_gen_face5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep8_gen_cast4_4 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kR8Step5 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step5 d M N P).hom ≫ (rcRblockSwapOpStep8_gen_cast5_5 d M N P).hom := by
  unfold rcRblockSwapOpStep8_gen_cast4_4 rcRblockSwapOpStep8_gen_cast5_5 Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step5 Cattrace.TwoDualizableData.RcRSideALeaf.kR8Step5
  exact rcRblockSwapOpStep8_gen_lift _ (rcRblockSwapOpStep8_gen_far_22 _ _)

set_option maxHeartbeats 4000000 in
/-- Face 6: shared brick RcRSideALeaf.kR7Step6 (after the cast's window). -/
private theorem rcRblockSwapOpStep8_gen_face6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep8_gen_cast5_5 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kR8Step6 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step6 d M N P).hom ≫ (rcRblockSwapOpStep8_gen_cast6_6 d M N P).hom := by
  unfold rcRblockSwapOpStep8_gen_cast5_5 rcRblockSwapOpStep8_gen_cast6_6 Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step6 Cattrace.TwoDualizableData.RcRSideALeaf.kR8Step6
  exact rcRblockSwapOpStep8_gen_lift _ (rcRblockSwapOpStep8_gen_far_22 _ _)

/-- **Bridge of `rcRblockSwapOpStep8`** (J pattern, cut (6, 6)): κ(w)'s tail `kR7Step7…kR7Step32` read backwards, the step's cast re-spelled at the common words, κ(w′)'s tail `kR8Step7…kR8Step33` — kit cells of the κ-runs and the step only. -/
noncomputable def Bridge_rcRblockSwapOpStep8 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kR7Word32 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kR8Word33 d M N P :=
  (Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step32 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step31 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step30 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step29 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step28 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step27 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step26 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step25 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step24 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step23 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step22 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step21 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step20 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step19 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step18 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step17 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step16 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step15 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step14 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step13 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step12 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step11 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step10 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step9 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step8 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kR7Step7 d M N P).symm ≪≫
    rcRblockSwapOpStep8_gen_cast6_6 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR8Step7 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR8Step8 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR8Step9 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR8Step10 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR8Step11 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR8Step12 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR8Step13 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR8Step14 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR8Step15 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR8Step16 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR8Step17 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR8Step18 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR8Step19 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR8Step20 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR8Step21 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR8Step22 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR8Step23 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR8Step24 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR8Step25 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR8Step26 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR8Step27 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR8Step28 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR8Step29 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR8Step30 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR8Step31 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR8Step32 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kR8Step33 d M N P

set_option maxHeartbeats 4000000 in
/-- **The hex square of `rcRblockSwapOpStep8`**: the step followed by κ(w′) equals κ(w) followed by the Bridge — 6 faces between the shared bricks, then κ(w)'s tail cancels against its inverse. -/
@[reassoc]
theorem hex_rcRblockSwapOpStep8 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcRblockSwapOpStep8 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kR8C d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kR7C d M N P).hom ≫ (Bridge_rcRblockSwapOpStep8 d M N P).hom := by
  unfold Bridge_rcRblockSwapOpStep8 Cattrace.TwoDualizableData.RcRSideALeaf.kR7C Cattrace.TwoDualizableData.RcRSideALeaf.kR8C
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
  first
    | rw [reassoc_of% rcRblockSwapOpStep8_gen_face1]
    | rw [rcRblockSwapOpStep8_gen_face1]
  first
    | rw [reassoc_of% rcRblockSwapOpStep8_gen_face2]
    | rw [rcRblockSwapOpStep8_gen_face2]
  first
    | rw [reassoc_of% rcRblockSwapOpStep8_gen_face3]
    | rw [rcRblockSwapOpStep8_gen_face3]
  first
    | rw [reassoc_of% rcRblockSwapOpStep8_gen_face4]
    | rw [rcRblockSwapOpStep8_gen_face4]
  first
    | rw [reassoc_of% rcRblockSwapOpStep8_gen_face5]
    | rw [rcRblockSwapOpStep8_gen_face5]
  first
    | rw [reassoc_of% rcRblockSwapOpStep8_gen_face6]
    | rw [rcRblockSwapOpStep8_gen_face6]


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
