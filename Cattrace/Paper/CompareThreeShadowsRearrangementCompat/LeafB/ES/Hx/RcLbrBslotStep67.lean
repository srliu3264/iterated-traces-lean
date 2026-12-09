import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB.ES.K.P160
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# rcL_sideB_leaf: the bridge of `rcLbrBslotStep67` as the J pattern (G4 far-commutation generator, cprime/es_hx_jpat.py; plan (b′) 2026-10-31)
The two κ-ends of the CAST step `rcLbrBslotStep67` differ as 1-cells; the Bridge is κ(w)'s tail after the 3 shared bricks read backwards, the step's cast
re-spelled at the common words, κ(w′)'s tail after its 3 shared bricks; the hex is PROVED by the faces below (far commutations of the cast past the shared bricks, cast segments).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcLSideBLeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

omit [SymmetricMonoidalBicategory B] in
/-- Lifting a commutation of two cells through a common `whiskerLeft` layer (hand J's `aux_lift`). -/
private theorem rcLbrBslotStep67_gen_lift {a b c : B} (w : a ⟶ b) {p q r s : b ⟶ c} {x : p ≅ q} {y : q ≅ r} {y' : p ≅ s} {x' : s ≅ r}
    (h : x.hom ≫ y.hom = y'.hom ≫ x'.hom) :
    (whiskerLeftIso w x).hom ≫ (whiskerLeftIso w y).hom = (whiskerLeftIso w y').hom ≫ (whiskerLeftIso w x').hom := by
  simp only [whiskerLeftIso_hom, ← whiskerLeft_comp, h]

omit [SymmetricMonoidalBicategory B] in
/-- Far commutation of a cell on 1 letter (into 2) with any iso of the rest of the word. -/
private theorem rcLbrBslotStep67_gen_far_12 {O0 Oq Ob1 Ow : B} {f1 : O0 ⟶ Oq} {g1 : O0 ⟶ Ob1} {g2 : Ob1 ⟶ Oq} {S S' : Oq ⟶ Ow} (X : f1 ≅ g1 ≫ g2) (ρ : S ≅ S') :
    (whiskerRightIso X S ≪≫ α_ g1 g2 S).hom ≫ (whiskerLeftIso g1 (whiskerLeftIso g2 (ρ))).hom =
      (whiskerLeftIso f1 (ρ)).hom ≫ (whiskerRightIso X S' ≪≫ α_ g1 g2 S').hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  calc _ = (X.hom ▷ S ≫ (g1 ≫ g2) ◁ ρ.hom) ≫ (α_ g1 g2 S').hom := by bicategory
    _ = ((f1) ◁ ρ.hom ≫ X.hom ▷ S') ≫ (α_ g1 g2 S').hom := by rw [whisker_exchange]
    _ = _ := by bicategory

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 1 and κ(w′)'s brick 1 (the text of `rcLbrBslotStep67`, the letters inferred). -/
noncomputable def rcLbrBslotStep67_gen_cast1_1 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideBLeaf.kR138Word1 d M N P ≅ Cattrace.TwoDualizableData.RcLSideBLeaf.kR139Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual (slideUnderT d.ev d.dual (A ⊗ (d.dual ⊗ A))))))) _ ≪≫ α_ _ _ _))))))))))))))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 2 and κ(w′)'s brick 2 (the text of `rcLbrBslotStep67`, the letters inferred). -/
noncomputable def rcLbrBslotStep67_gen_cast2_2 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideBLeaf.kR138Word2 d M N P ≅ Cattrace.TwoDualizableData.RcLSideBLeaf.kR139Word2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual (slideUnderT d.ev d.dual (A ⊗ (d.dual ⊗ A))))))) _ ≪≫ α_ _ _ _))))))))))))))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 3 and κ(w′)'s brick 3 (the text of `rcLbrBslotStep67`, the letters inferred). -/
noncomputable def rcLbrBslotStep67_gen_cast3_3 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideBLeaf.kR138Word3 d M N P ≅ Cattrace.TwoDualizableData.RcLSideBLeaf.kR139Word3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual (slideUnderT d.ev d.dual (A ⊗ (d.dual ⊗ A))))))) _ ≪≫ α_ _ _ _))))))))))))))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- Face 1: shared brick RcLSideBLeaf.kR138Step1 (after the cast's window). -/
private theorem rcLbrBslotStep67_gen_face1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrBslotStep67 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideBLeaf.kR139Step1 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideBLeaf.kR138Step1 d M N P).hom ≫ (rcLbrBslotStep67_gen_cast1_1 d M N P).hom := by
  unfold rcLbrBslotStep67 rcLbrBslotStep67_gen_cast1_1 Cattrace.TwoDualizableData.RcLSideBLeaf.kR138Step1 Cattrace.TwoDualizableData.RcLSideBLeaf.kR139Step1
  exact rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_far_12 _ _)))))))))))))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- Face 2: shared brick RcLSideBLeaf.kR138Step2 (after the cast's window). -/
private theorem rcLbrBslotStep67_gen_face2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrBslotStep67_gen_cast1_1 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideBLeaf.kR139Step2 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideBLeaf.kR138Step2 d M N P).hom ≫ (rcLbrBslotStep67_gen_cast2_2 d M N P).hom := by
  unfold rcLbrBslotStep67_gen_cast1_1 rcLbrBslotStep67_gen_cast2_2 Cattrace.TwoDualizableData.RcLSideBLeaf.kR138Step2 Cattrace.TwoDualizableData.RcLSideBLeaf.kR139Step2
  exact rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_far_12 _ _)))))))))))))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- Face 3: shared brick RcLSideBLeaf.kR138Step3 (after the cast's window). -/
private theorem rcLbrBslotStep67_gen_face3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrBslotStep67_gen_cast2_2 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideBLeaf.kR139Step3 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideBLeaf.kR138Step3 d M N P).hom ≫ (rcLbrBslotStep67_gen_cast3_3 d M N P).hom := by
  unfold rcLbrBslotStep67_gen_cast2_2 rcLbrBslotStep67_gen_cast3_3 Cattrace.TwoDualizableData.RcLSideBLeaf.kR138Step3 Cattrace.TwoDualizableData.RcLSideBLeaf.kR139Step3
  exact rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_lift _ (rcLbrBslotStep67_gen_far_12 _ _)))))))))))))))))))))))))))

/-- **Bridge of `rcLbrBslotStep67`** (J pattern, cut (3, 3)): κ(w)'s tail `kR138Step4…kR138Step5` read backwards, the step's cast re-spelled at the common words, κ(w′)'s tail `kR139Step4…kR139Step7` — kit cells of the κ-runs and the step only. -/
noncomputable def Bridge_rcLbrBslotStep67 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideBLeaf.kR138Word5 d M N P ≅ Cattrace.TwoDualizableData.RcLSideBLeaf.kR139Word7 d M N P :=
  (Cattrace.TwoDualizableData.RcLSideBLeaf.kR138Step5 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideBLeaf.kR138Step4 d M N P).symm ≪≫
    rcLbrBslotStep67_gen_cast3_3 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kR139Step4 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kR139Step5 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kR139Step6 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kR139Step7 d M N P

set_option maxHeartbeats 4000000 in
/-- **The hex square of `rcLbrBslotStep67`**: the step followed by κ(w′) equals κ(w) followed by the Bridge — 3 faces between the shared bricks, then κ(w)'s tail cancels against its inverse. -/
@[reassoc]
theorem hex_rcLbrBslotStep67 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcLbrBslotStep67 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideBLeaf.kR139C d M N P).hom = (Cattrace.TwoDualizableData.RcLSideBLeaf.kR138C d M N P).hom ≫ (Bridge_rcLbrBslotStep67 d M N P).hom := by
  unfold Bridge_rcLbrBslotStep67 Cattrace.TwoDualizableData.RcLSideBLeaf.kR138C Cattrace.TwoDualizableData.RcLSideBLeaf.kR139C
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
  first
    | rw [reassoc_of% rcLbrBslotStep67_gen_face1]
    | rw [rcLbrBslotStep67_gen_face1]
  first
    | rw [reassoc_of% rcLbrBslotStep67_gen_face2]
    | rw [rcLbrBslotStep67_gen_face2]
  first
    | rw [reassoc_of% rcLbrBslotStep67_gen_face3]
    | rw [rcLbrBslotStep67_gen_face3]


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
