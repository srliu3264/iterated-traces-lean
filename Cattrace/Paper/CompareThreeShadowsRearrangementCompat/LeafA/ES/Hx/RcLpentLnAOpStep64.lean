import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.K.P251
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# rcL_sideA_leaf: the bridge of `rcLpentLnAOpStep64` as the J pattern (G4 far-commutation generator, cprime/es_hx_jpat.py; plan (b′) 2026-10-31)
The two κ-ends of the CAST step `rcLpentLnAOpStep64` differ as 1-cells; the Bridge is κ(w)'s tail after the 2 shared bricks read backwards, the step's cast
re-spelled at the common words, κ(w′)'s tail after its 2 shared bricks; the hex is PROVED by the faces below (far commutations of the cast past the shared bricks, cast segments).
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
private theorem rcLpentLnAOpStep64_gen_lift {a b c : B} (w : a ⟶ b) {p q r s : b ⟶ c} {x : p ≅ q} {y : q ≅ r} {y' : p ≅ s} {x' : s ≅ r}
    (h : x.hom ≫ y.hom = y'.hom ≫ x'.hom) :
    (whiskerLeftIso w x).hom ≫ (whiskerLeftIso w y).hom = (whiskerLeftIso w y').hom ≫ (whiskerLeftIso w x').hom := by
  simp only [whiskerLeftIso_hom, ← whiskerLeft_comp, h]

omit [SymmetricMonoidalBicategory B] in
/-- Far commutation of a cell on 2 letters (into 2) with any iso of the rest of the word. -/
private theorem rcLpentLnAOpStep64_gen_far_22 {O0 Oa1 Oq Ob1 Ow : B} {f1 : O0 ⟶ Oa1} {f2 : Oa1 ⟶ Oq} {g1 : O0 ⟶ Ob1} {g2 : Ob1 ⟶ Oq} {S S' : Oq ⟶ Ow} (X : f1 ≫ f2 ≅ g1 ≫ g2) (ρ : S ≅ S') :
    ((α_ f1 f2 S).symm ≪≫ whiskerRightIso X S ≪≫ α_ g1 g2 S).hom ≫ (whiskerLeftIso g1 (whiskerLeftIso g2 (ρ))).hom =
      (whiskerLeftIso f1 (whiskerLeftIso f2 (ρ))).hom ≫ ((α_ f1 f2 S').symm ≪≫ whiskerRightIso X S' ≪≫ α_ g1 g2 S').hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  calc _ = (α_ f1 f2 S).inv ≫ (X.hom ▷ S ≫ (g1 ≫ g2) ◁ ρ.hom) ≫ (α_ g1 g2 S').hom := by bicategory
    _ = (α_ f1 f2 S).inv ≫ ((f1 ≫ f2) ◁ ρ.hom ≫ X.hom ▷ S') ≫ (α_ g1 g2 S').hom := by rw [whisker_exchange]
    _ = _ := by bicategory

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 1 and κ(w′)'s brick 1 (the text of `rcLpentLnAOpStep64`, the letters inferred). -/
noncomputable def rcLpentLnAOpStep64_gen_cast1_1 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kR109Word1 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kR110Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (sinkAcrossCrossBottom A d.ev d.dual d.dual)) _ ≪≫ α_ _ _ _)))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 2 and κ(w′)'s brick 2 (the text of `rcLpentLnAOpStep64`, the letters inferred). -/
noncomputable def rcLpentLnAOpStep64_gen_cast2_2 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kR109Word2 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kR110Word2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (sinkAcrossCrossBottom A d.ev d.dual d.dual)) _ ≪≫ α_ _ _ _)))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- Face 1: shared brick RcLSideALeaf.kR109Step1 (before the cast's window). -/
private theorem rcLpentLnAOpStep64_gen_face1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLpentLnAOpStep64 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kR110Step1 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kR109Step1 d M N P).hom ≫ (rcLpentLnAOpStep64_gen_cast1_1 d M N P).hom := by
  unfold rcLpentLnAOpStep64 rcLpentLnAOpStep64_gen_cast1_1 Cattrace.TwoDualizableData.RcLSideALeaf.kR109Step1 Cattrace.TwoDualizableData.RcLSideALeaf.kR110Step1
  exact rcLpentLnAOpStep64_gen_lift _ (rcLpentLnAOpStep64_gen_lift _ (rcLpentLnAOpStep64_gen_lift _ (rcLpentLnAOpStep64_gen_lift _ (rcLpentLnAOpStep64_gen_lift _ (rcLpentLnAOpStep64_gen_lift _ (rcLpentLnAOpStep64_gen_lift _ (rcLpentLnAOpStep64_gen_lift _ (rcLpentLnAOpStep64_gen_lift _ (rcLpentLnAOpStep64_gen_lift _ ((rcLpentLnAOpStep64_gen_far_22 _ _).symm))))))))))

set_option maxHeartbeats 4000000 in
/-- Face 2: shared brick RcLSideALeaf.kR109Step2 (after the cast's window). -/
private theorem rcLpentLnAOpStep64_gen_face2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLpentLnAOpStep64_gen_cast1_1 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kR110Step2 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kR109Step2 d M N P).hom ≫ (rcLpentLnAOpStep64_gen_cast2_2 d M N P).hom := by
  unfold rcLpentLnAOpStep64_gen_cast1_1 rcLpentLnAOpStep64_gen_cast2_2 Cattrace.TwoDualizableData.RcLSideALeaf.kR109Step2 Cattrace.TwoDualizableData.RcLSideALeaf.kR110Step2
  exact rcLpentLnAOpStep64_gen_lift _ (rcLpentLnAOpStep64_gen_lift _ (rcLpentLnAOpStep64_gen_lift _ (rcLpentLnAOpStep64_gen_lift _ (rcLpentLnAOpStep64_gen_lift _ (rcLpentLnAOpStep64_gen_lift _ (rcLpentLnAOpStep64_gen_lift _ (rcLpentLnAOpStep64_gen_lift _ (rcLpentLnAOpStep64_gen_lift _ (rcLpentLnAOpStep64_gen_lift _ (rcLpentLnAOpStep64_gen_lift _ (rcLpentLnAOpStep64_gen_lift _ (rcLpentLnAOpStep64_gen_lift _ (rcLpentLnAOpStep64_gen_lift _ (rcLpentLnAOpStep64_gen_lift _ (rcLpentLnAOpStep64_gen_lift _ (rcLpentLnAOpStep64_gen_far_22 _ _))))))))))))))))

/-- **Bridge of `rcLpentLnAOpStep64`** (J pattern, cut (2, 2)): κ(w)'s tail `kR109Step3…kR109Step4` read backwards, the step's cast re-spelled at the common words, κ(w′)'s tail `kR110Step3…kR110Step7` — kit cells of the κ-runs and the step only. -/
noncomputable def Bridge_rcLpentLnAOpStep64 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kR109Word4 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kR110Word7 d M N P :=
  (Cattrace.TwoDualizableData.RcLSideALeaf.kR109Step4 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kR109Step3 d M N P).symm ≪≫
    rcLpentLnAOpStep64_gen_cast2_2 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kR110Step3 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kR110Step4 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kR110Step5 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kR110Step6 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kR110Step7 d M N P

set_option maxHeartbeats 4000000 in
/-- **The hex square of `rcLpentLnAOpStep64`**: the step followed by κ(w′) equals κ(w) followed by the Bridge — 2 faces between the shared bricks, then κ(w)'s tail cancels against its inverse. -/
@[reassoc]
theorem hex_rcLpentLnAOpStep64 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcLpentLnAOpStep64 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kR110C d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kR109C d M N P).hom ≫ (Bridge_rcLpentLnAOpStep64 d M N P).hom := by
  unfold Bridge_rcLpentLnAOpStep64 Cattrace.TwoDualizableData.RcLSideALeaf.kR109C Cattrace.TwoDualizableData.RcLSideALeaf.kR110C
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
  first
    | rw [reassoc_of% rcLpentLnAOpStep64_gen_face1]
    | rw [rcLpentLnAOpStep64_gen_face1]
  first
    | rw [reassoc_of% rcLpentLnAOpStep64_gen_face2]
    | rw [rcLpentLnAOpStep64_gen_face2]


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
