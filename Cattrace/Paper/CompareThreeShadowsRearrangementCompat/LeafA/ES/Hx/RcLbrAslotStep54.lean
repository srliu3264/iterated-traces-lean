import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.K.P251
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# rcL_sideA_leaf: the bridge of `rcLbrAslotStep54` as the J pattern (G4 far-commutation generator, cprime/es_hx_jpat.py; plan (b′) 2026-10-31)
The two κ-ends of the CAST step `rcLbrAslotStep54` differ as 1-cells; the Bridge is κ(w)'s tail after the 3 shared bricks read backwards, the step's cast
re-spelled at the common words, κ(w′)'s tail after its 3 shared bricks; the hex is PROVED by the faces below (far commutations of the cast past the shared bricks, cast segments).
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
private theorem rcLbrAslotStep54_gen_lift {a b c : B} (w : a ⟶ b) {p q r s : b ⟶ c} {x : p ≅ q} {y : q ≅ r} {y' : p ≅ s} {x' : s ≅ r}
    (h : x.hom ≫ y.hom = y'.hom ≫ x'.hom) :
    (whiskerLeftIso w x).hom ≫ (whiskerLeftIso w y).hom = (whiskerLeftIso w y').hom ≫ (whiskerLeftIso w x').hom := by
  simp only [whiskerLeftIso_hom, ← whiskerLeft_comp, h]

omit [SymmetricMonoidalBicategory B] in
/-- Far commutation of a cell on 1 letter (into 2) with any iso of the rest of the word. -/
private theorem rcLbrAslotStep54_gen_far_12 {O0 Oq Ob1 Ow : B} {f1 : O0 ⟶ Oq} {g1 : O0 ⟶ Ob1} {g2 : Ob1 ⟶ Oq} {S S' : Oq ⟶ Ow} (X : f1 ≅ g1 ≫ g2) (ρ : S ≅ S') :
    (whiskerRightIso X S ≪≫ α_ g1 g2 S).hom ≫ (whiskerLeftIso g1 (whiskerLeftIso g2 (ρ))).hom =
      (whiskerLeftIso f1 (ρ)).hom ≫ (whiskerRightIso X S' ≪≫ α_ g1 g2 S').hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  calc _ = (X.hom ▷ S ≫ (g1 ≫ g2) ◁ ρ.hom) ≫ (α_ g1 g2 S').hom := by bicategory
    _ = ((f1) ◁ ρ.hom ≫ X.hom ▷ S') ≫ (α_ g1 g2 S').hom := by rw [whisker_exchange]
    _ = _ := by bicategory

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 1 and κ(w′)'s brick 1 (the text of `rcLbrAslotStep54`, the letters inferred). -/
noncomputable def rcLbrAslotStep54_gen_cast1_1 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kL88Word1 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kL89Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ d.dual (slideUnderT d.ev A (d.dual ⊗ A))))))) _ ≪≫ α_ _ _ _)))))))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 2 and κ(w′)'s brick 2 (the text of `rcLbrAslotStep54`, the letters inferred). -/
noncomputable def rcLbrAslotStep54_gen_cast2_2 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kL88Word2 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kL89Word2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ d.dual (slideUnderT d.ev A (d.dual ⊗ A))))))) _ ≪≫ α_ _ _ _)))))))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 3 and κ(w′)'s brick 3 (the text of `rcLbrAslotStep54`, the letters inferred). -/
noncomputable def rcLbrAslotStep54_gen_cast3_3 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kL88Word3 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kL89Word3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ d.dual (slideUnderT d.ev A (d.dual ⊗ A))))))) _ ≪≫ α_ _ _ _)))))))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- Face 1: shared brick RcLSideALeaf.kL88Step1 (after the cast's window). -/
private theorem rcLbrAslotStep54_gen_face1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrAslotStep54 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kL89Step1 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kL88Step1 d M N P).hom ≫ (rcLbrAslotStep54_gen_cast1_1 d M N P).hom := by
  unfold rcLbrAslotStep54 rcLbrAslotStep54_gen_cast1_1 Cattrace.TwoDualizableData.RcLSideALeaf.kL88Step1 Cattrace.TwoDualizableData.RcLSideALeaf.kL89Step1
  exact rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_far_12 _ _))))))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- Face 2: shared brick RcLSideALeaf.kL88Step2 (after the cast's window). -/
private theorem rcLbrAslotStep54_gen_face2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrAslotStep54_gen_cast1_1 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kL89Step2 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kL88Step2 d M N P).hom ≫ (rcLbrAslotStep54_gen_cast2_2 d M N P).hom := by
  unfold rcLbrAslotStep54_gen_cast1_1 rcLbrAslotStep54_gen_cast2_2 Cattrace.TwoDualizableData.RcLSideALeaf.kL88Step2 Cattrace.TwoDualizableData.RcLSideALeaf.kL89Step2
  exact rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_far_12 _ _))))))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- Face 3: shared brick RcLSideALeaf.kL88Step3 (after the cast's window). -/
private theorem rcLbrAslotStep54_gen_face3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrAslotStep54_gen_cast2_2 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kL89Step3 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kL88Step3 d M N P).hom ≫ (rcLbrAslotStep54_gen_cast3_3 d M N P).hom := by
  unfold rcLbrAslotStep54_gen_cast2_2 rcLbrAslotStep54_gen_cast3_3 Cattrace.TwoDualizableData.RcLSideALeaf.kL88Step3 Cattrace.TwoDualizableData.RcLSideALeaf.kL89Step3
  exact rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_lift _ (rcLbrAslotStep54_gen_far_12 _ _))))))))))))))))))))

/-- **Bridge of `rcLbrAslotStep54`** (J pattern, cut (3, 3)): κ(w)'s tail `kL88Step4…kL88Step7` read backwards, the step's cast re-spelled at the common words, κ(w′)'s tail `kL89Step4…kL89Step5` — kit cells of the κ-runs and the step only. -/
noncomputable def Bridge_rcLbrAslotStep54 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kL88Word7 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kL89Word5 d M N P :=
  (Cattrace.TwoDualizableData.RcLSideALeaf.kL88Step7 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kL88Step6 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kL88Step5 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kL88Step4 d M N P).symm ≪≫
    rcLbrAslotStep54_gen_cast3_3 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL89Step4 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL89Step5 d M N P

set_option maxHeartbeats 4000000 in
/-- **The hex square of `rcLbrAslotStep54`**: the step followed by κ(w′) equals κ(w) followed by the Bridge — 3 faces between the shared bricks, then κ(w)'s tail cancels against its inverse. -/
@[reassoc]
theorem hex_rcLbrAslotStep54 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcLbrAslotStep54 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kL89C d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kL88C d M N P).hom ≫ (Bridge_rcLbrAslotStep54 d M N P).hom := by
  unfold Bridge_rcLbrAslotStep54 Cattrace.TwoDualizableData.RcLSideALeaf.kL88C Cattrace.TwoDualizableData.RcLSideALeaf.kL89C
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
  first
    | rw [reassoc_of% rcLbrAslotStep54_gen_face1]
    | rw [rcLbrAslotStep54_gen_face1]
  first
    | rw [reassoc_of% rcLbrAslotStep54_gen_face2]
    | rw [rcLbrAslotStep54_gen_face2]
  first
    | rw [reassoc_of% rcLbrAslotStep54_gen_face3]
    | rw [rcLbrAslotStep54_gen_face3]


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
