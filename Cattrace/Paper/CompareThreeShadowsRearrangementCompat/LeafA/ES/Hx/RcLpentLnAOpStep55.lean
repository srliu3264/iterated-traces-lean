import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.K.P251
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# rcL_sideA_leaf: the bridge of `rcLpentLnAOpStep55` as the J pattern (G4 far-commutation generator, cprime/es_hx_jpat.py; plan (b′) 2026-10-31)
The two κ-ends of the CAST step `rcLpentLnAOpStep55` differ as 1-cells; the Bridge is κ(w)'s tail after the 1 shared bricks read backwards, the step's cast
re-spelled at the common words, κ(w′)'s tail after its 1 shared bricks; the hex is PROVED by the faces below (far commutations of the cast past the shared bricks, cast segments).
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
private theorem rcLpentLnAOpStep55_gen_lift {a b c : B} (w : a ⟶ b) {p q r s : b ⟶ c} {x : p ≅ q} {y : q ≅ r} {y' : p ≅ s} {x' : s ≅ r}
    (h : x.hom ≫ y.hom = y'.hom ≫ x'.hom) :
    (whiskerLeftIso w x).hom ≫ (whiskerLeftIso w y).hom = (whiskerLeftIso w y').hom ≫ (whiskerLeftIso w x').hom := by
  simp only [whiskerLeftIso_hom, ← whiskerLeft_comp, h]

omit [SymmetricMonoidalBicategory B] in
/-- Far commutation of a cell on 2 letters (into 2) with any iso of the rest of the word. -/
private theorem rcLpentLnAOpStep55_gen_far_22 {O0 Oa1 Oq Ob1 Ow : B} {f1 : O0 ⟶ Oa1} {f2 : Oa1 ⟶ Oq} {g1 : O0 ⟶ Ob1} {g2 : Ob1 ⟶ Oq} {S S' : Oq ⟶ Ow} (X : f1 ≫ f2 ≅ g1 ≫ g2) (ρ : S ≅ S') :
    ((α_ f1 f2 S).symm ≪≫ whiskerRightIso X S ≪≫ α_ g1 g2 S).hom ≫ (whiskerLeftIso g1 (whiskerLeftIso g2 (ρ))).hom =
      (whiskerLeftIso f1 (whiskerLeftIso f2 (ρ))).hom ≫ ((α_ f1 f2 S').symm ≪≫ whiskerRightIso X S' ≪≫ α_ g1 g2 S').hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  calc _ = (α_ f1 f2 S).inv ≫ (X.hom ▷ S ≫ (g1 ≫ g2) ◁ ρ.hom) ≫ (α_ g1 g2 S').hom := by bicategory
    _ = (α_ f1 f2 S).inv ≫ ((f1 ≫ f2) ◁ ρ.hom ≫ X.hom ▷ S') ≫ (α_ g1 g2 S').hom := by rw [whisker_exchange]
    _ = _ := by bicategory

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 1 and κ(w′)'s brick 1 (the text of `rcLpentLnAOpStep55`, the letters inferred). -/
noncomputable def rcLpentLnAOpStep55_gen_cast1_1 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kR100Word1 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kR101Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (slideUnderT d.coevDual d.dual (A ⊗ d.dual))) _ ≪≫ α_ _ _ _)))))))))))))))

set_option maxHeartbeats 4000000 in
/-- Face 1: shared brick RcLSideALeaf.kR100Step1 (before the cast's window). -/
private theorem rcLpentLnAOpStep55_gen_face1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLpentLnAOpStep55 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kR101Step1 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kR100Step1 d M N P).hom ≫ (rcLpentLnAOpStep55_gen_cast1_1 d M N P).hom := by
  unfold rcLpentLnAOpStep55 rcLpentLnAOpStep55_gen_cast1_1 Cattrace.TwoDualizableData.RcLSideALeaf.kR100Step1 Cattrace.TwoDualizableData.RcLSideALeaf.kR101Step1
  exact rcLpentLnAOpStep55_gen_lift _ (rcLpentLnAOpStep55_gen_lift _ (rcLpentLnAOpStep55_gen_lift _ (rcLpentLnAOpStep55_gen_lift _ (rcLpentLnAOpStep55_gen_lift _ (rcLpentLnAOpStep55_gen_lift _ (rcLpentLnAOpStep55_gen_lift _ (rcLpentLnAOpStep55_gen_lift _ (rcLpentLnAOpStep55_gen_lift _ (rcLpentLnAOpStep55_gen_lift _ ((rcLpentLnAOpStep55_gen_far_22 _ _).symm))))))))))

/-- **Bridge of `rcLpentLnAOpStep55`** (J pattern, cut (1, 1)): κ(w)'s tail `kR100Step2…kR100Step3` read backwards, the step's cast re-spelled at the common words, κ(w′)'s tail `kR101Step2…kR101Step4` — kit cells of the κ-runs and the step only. -/
noncomputable def Bridge_rcLpentLnAOpStep55 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kR100Word3 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kR101Word4 d M N P :=
  (Cattrace.TwoDualizableData.RcLSideALeaf.kR100Step3 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kR100Step2 d M N P).symm ≪≫
    rcLpentLnAOpStep55_gen_cast1_1 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kR101Step2 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kR101Step3 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kR101Step4 d M N P

set_option maxHeartbeats 4000000 in
/-- **The hex square of `rcLpentLnAOpStep55`**: the step followed by κ(w′) equals κ(w) followed by the Bridge — 1 faces between the shared bricks, then κ(w)'s tail cancels against its inverse. -/
@[reassoc]
theorem hex_rcLpentLnAOpStep55 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcLpentLnAOpStep55 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kR101C d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kR100C d M N P).hom ≫ (Bridge_rcLpentLnAOpStep55 d M N P).hom := by
  unfold Bridge_rcLpentLnAOpStep55 Cattrace.TwoDualizableData.RcLSideALeaf.kR100C Cattrace.TwoDualizableData.RcLSideALeaf.kR101C
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
  first
    | rw [reassoc_of% rcLpentLnAOpStep55_gen_face1]
    | rw [rcLpentLnAOpStep55_gen_face1]


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
