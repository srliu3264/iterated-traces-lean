import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.K.P203
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# rcR_sideA_leaf: the bridge of `rcRg1rAOpStep55` as the J pattern (G4 far-commutation generator, cprime/es_hx_jpat.py; plan (b′) 2026-10-31)
The two κ-ends of the CAST step `rcRg1rAOpStep55` differ as 1-cells; the Bridge is κ(w)'s tail after the 6 shared bricks read backwards, the step's cast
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
private theorem rcRg1rAOpStep55_gen_lift {a b c : B} (w : a ⟶ b) {p q r s : b ⟶ c} {x : p ≅ q} {y : q ≅ r} {y' : p ≅ s} {x' : s ≅ r}
    (h : x.hom ≫ y.hom = y'.hom ≫ x'.hom) :
    (whiskerLeftIso w x).hom ≫ (whiskerLeftIso w y).hom = (whiskerLeftIso w y').hom ≫ (whiskerLeftIso w x').hom := by
  simp only [whiskerLeftIso_hom, ← whiskerLeft_comp, h]

omit [SymmetricMonoidalBicategory B] in
/-- Far commutation of a cell on 2 letters (into 2) with any iso of the rest of the word. -/
private theorem rcRg1rAOpStep55_gen_far_22 {O0 Oa1 Oq Ob1 Ow : B} {f1 : O0 ⟶ Oa1} {f2 : Oa1 ⟶ Oq} {g1 : O0 ⟶ Ob1} {g2 : Ob1 ⟶ Oq} {S S' : Oq ⟶ Ow} (X : f1 ≫ f2 ≅ g1 ≫ g2) (ρ : S ≅ S') :
    ((α_ f1 f2 S).symm ≪≫ whiskerRightIso X S ≪≫ α_ g1 g2 S).hom ≫ (whiskerLeftIso g1 (whiskerLeftIso g2 (ρ))).hom =
      (whiskerLeftIso f1 (whiskerLeftIso f2 (ρ))).hom ≫ ((α_ f1 f2 S').symm ≪≫ whiskerRightIso X S' ≪≫ α_ g1 g2 S').hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  calc _ = (α_ f1 f2 S).inv ≫ (X.hom ▷ S ≫ (g1 ≫ g2) ◁ ρ.hom) ≫ (α_ g1 g2 S').hom := by bicategory
    _ = (α_ f1 f2 S).inv ≫ ((f1 ≫ f2) ◁ ρ.hom ≫ X.hom ▷ S') ≫ (α_ g1 g2 S').hom := by rw [whisker_exchange]
    _ = _ := by bicategory

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 1 and κ(w′)'s brick 1 (the text of `rcRg1rAOpStep55`, the letters inferred). -/
noncomputable def rcRg1rAOpStep55_gen_cast1_1 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kL54Word1 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kL55Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (slideUnderT d.coevDual d.dual (A ⊗ d.dual))))) _ ≪≫ α_ _ _ _))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 2 and κ(w′)'s brick 2 (the text of `rcRg1rAOpStep55`, the letters inferred). -/
noncomputable def rcRg1rAOpStep55_gen_cast2_2 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kL54Word2 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kL55Word2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (slideUnderT d.coevDual d.dual (A ⊗ d.dual))))) _ ≪≫ α_ _ _ _))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 3 and κ(w′)'s brick 3 (the text of `rcRg1rAOpStep55`, the letters inferred). -/
noncomputable def rcRg1rAOpStep55_gen_cast3_3 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kL54Word3 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kL55Word3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (slideUnderT d.coevDual d.dual (A ⊗ d.dual))))) _ ≪≫ α_ _ _ _))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 4 and κ(w′)'s brick 4 (the text of `rcRg1rAOpStep55`, the letters inferred). -/
noncomputable def rcRg1rAOpStep55_gen_cast4_4 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kL54Word4 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kL55Word4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (slideUnderT d.coevDual d.dual (A ⊗ d.dual))))) _ ≪≫ α_ _ _ _))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 5 and κ(w′)'s brick 5 (the text of `rcRg1rAOpStep55`, the letters inferred). -/
noncomputable def rcRg1rAOpStep55_gen_cast5_5 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kL54Word5 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kL55Word5 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (slideUnderT d.coevDual d.dual (A ⊗ d.dual))))) _ ≪≫ α_ _ _ _))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 6 and κ(w′)'s brick 6 (the text of `rcRg1rAOpStep55`, the letters inferred). -/
noncomputable def rcRg1rAOpStep55_gen_cast6_6 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kL54Word6 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kL55Word6 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (slideUnderT d.coevDual d.dual (A ⊗ d.dual))))) _ ≪≫ α_ _ _ _))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- Face 1: shared brick RcRSideALeaf.kL54Step1 (before the cast's window). -/
private theorem rcRg1rAOpStep55_gen_face1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRg1rAOpStep55 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kL55Step1 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kL54Step1 d M N P).hom ≫ (rcRg1rAOpStep55_gen_cast1_1 d M N P).hom := by
  unfold rcRg1rAOpStep55 rcRg1rAOpStep55_gen_cast1_1 Cattrace.TwoDualizableData.RcRSideALeaf.kL54Step1 Cattrace.TwoDualizableData.RcRSideALeaf.kL55Step1
  exact rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ ((rcRg1rAOpStep55_gen_far_22 _ _).symm))))))))))

set_option maxHeartbeats 4000000 in
/-- Face 2: shared brick RcRSideALeaf.kL54Step2 (before the cast's window). -/
private theorem rcRg1rAOpStep55_gen_face2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRg1rAOpStep55_gen_cast1_1 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kL55Step2 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kL54Step2 d M N P).hom ≫ (rcRg1rAOpStep55_gen_cast2_2 d M N P).hom := by
  unfold rcRg1rAOpStep55_gen_cast1_1 rcRg1rAOpStep55_gen_cast2_2 Cattrace.TwoDualizableData.RcRSideALeaf.kL54Step2 Cattrace.TwoDualizableData.RcRSideALeaf.kL55Step2 Cattrace.TwoDualizableData.RcRSideALeaf.kL54Aux1 Cattrace.TwoDualizableData.RcRSideALeaf.kL55Aux1
  exact rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ ((rcRg1rAOpStep55_gen_far_22 _ _).symm)))))))))

set_option maxHeartbeats 4000000 in
/-- Face 3: shared brick RcRSideALeaf.kL54Step3 (before the cast's window). -/
private theorem rcRg1rAOpStep55_gen_face3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRg1rAOpStep55_gen_cast2_2 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kL55Step3 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kL54Step3 d M N P).hom ≫ (rcRg1rAOpStep55_gen_cast3_3 d M N P).hom := by
  unfold rcRg1rAOpStep55_gen_cast2_2 rcRg1rAOpStep55_gen_cast3_3 Cattrace.TwoDualizableData.RcRSideALeaf.kL54Step3 Cattrace.TwoDualizableData.RcRSideALeaf.kL55Step3
  exact rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ ((rcRg1rAOpStep55_gen_far_22 _ _).symm))

set_option maxHeartbeats 4000000 in
/-- Face 4: shared brick RcRSideALeaf.kL54Step4 (before the cast's window). -/
private theorem rcRg1rAOpStep55_gen_face4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRg1rAOpStep55_gen_cast3_3 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kL55Step4 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kL54Step4 d M N P).hom ≫ (rcRg1rAOpStep55_gen_cast4_4 d M N P).hom := by
  unfold rcRg1rAOpStep55_gen_cast3_3 rcRg1rAOpStep55_gen_cast4_4 Cattrace.TwoDualizableData.RcRSideALeaf.kL54Step4 Cattrace.TwoDualizableData.RcRSideALeaf.kL55Step4
  exact rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ ((rcRg1rAOpStep55_gen_far_22 _ _).symm)))))))))))

set_option maxHeartbeats 4000000 in
/-- Face 5: shared brick RcRSideALeaf.kL54Step5 (before the cast's window). -/
private theorem rcRg1rAOpStep55_gen_face5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRg1rAOpStep55_gen_cast4_4 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kL55Step5 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kL54Step5 d M N P).hom ≫ (rcRg1rAOpStep55_gen_cast5_5 d M N P).hom := by
  unfold rcRg1rAOpStep55_gen_cast4_4 rcRg1rAOpStep55_gen_cast5_5 Cattrace.TwoDualizableData.RcRSideALeaf.kL54Step5 Cattrace.TwoDualizableData.RcRSideALeaf.kL55Step5
  exact rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ ((rcRg1rAOpStep55_gen_far_22 _ _).symm))))))))))))

set_option maxHeartbeats 4000000 in
/-- Face 6: shared brick RcRSideALeaf.kL54Step6 (before the cast's window). -/
private theorem rcRg1rAOpStep55_gen_face6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRg1rAOpStep55_gen_cast5_5 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kL55Step6 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kL54Step6 d M N P).hom ≫ (rcRg1rAOpStep55_gen_cast6_6 d M N P).hom := by
  unfold rcRg1rAOpStep55_gen_cast5_5 rcRg1rAOpStep55_gen_cast6_6 Cattrace.TwoDualizableData.RcRSideALeaf.kL54Step6 Cattrace.TwoDualizableData.RcRSideALeaf.kL55Step6
  exact rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ (rcRg1rAOpStep55_gen_lift _ ((rcRg1rAOpStep55_gen_far_22 _ _).symm)))))))))))))

/-- **Bridge of `rcRg1rAOpStep55`** (J pattern, cut (6, 6)): κ(w)'s tail `kL54Step7…kL54Step11` read backwards, the step's cast re-spelled at the common words, κ(w′)'s tail `kL55Step7…kL55Step13` — kit cells of the κ-runs and the step only. -/
noncomputable def Bridge_rcRg1rAOpStep55 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kL54Word11 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kL55Word13 d M N P :=
  (Cattrace.TwoDualizableData.RcRSideALeaf.kL54Step11 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL54Step10 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL54Step9 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL54Step8 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcRSideALeaf.kL54Step7 d M N P).symm ≪≫
    rcRg1rAOpStep55_gen_cast6_6 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kL55Step7 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kL55Step8 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kL55Step9 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kL55Step10 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kL55Step11 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kL55Step12 d M N P ≪≫
    Cattrace.TwoDualizableData.RcRSideALeaf.kL55Step13 d M N P

set_option maxHeartbeats 4000000 in
/-- **The hex square of `rcRg1rAOpStep55`**: the step followed by κ(w′) equals κ(w) followed by the Bridge — 6 faces between the shared bricks, then κ(w)'s tail cancels against its inverse. -/
@[reassoc]
theorem hex_rcRg1rAOpStep55 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcRg1rAOpStep55 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kL55C d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kL54C d M N P).hom ≫ (Bridge_rcRg1rAOpStep55 d M N P).hom := by
  unfold Bridge_rcRg1rAOpStep55 Cattrace.TwoDualizableData.RcRSideALeaf.kL54C Cattrace.TwoDualizableData.RcRSideALeaf.kL55C
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
  first
    | rw [reassoc_of% rcRg1rAOpStep55_gen_face1]
    | rw [rcRg1rAOpStep55_gen_face1]
  first
    | rw [reassoc_of% rcRg1rAOpStep55_gen_face2]
    | rw [rcRg1rAOpStep55_gen_face2]
  first
    | rw [reassoc_of% rcRg1rAOpStep55_gen_face3]
    | rw [rcRg1rAOpStep55_gen_face3]
  first
    | rw [reassoc_of% rcRg1rAOpStep55_gen_face4]
    | rw [rcRg1rAOpStep55_gen_face4]
  first
    | rw [reassoc_of% rcRg1rAOpStep55_gen_face5]
    | rw [rcRg1rAOpStep55_gen_face5]
  first
    | rw [reassoc_of% rcRg1rAOpStep55_gen_face6]
    | rw [rcRg1rAOpStep55_gen_face6]


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
