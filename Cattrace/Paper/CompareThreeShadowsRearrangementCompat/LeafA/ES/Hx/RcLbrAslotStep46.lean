import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.K.P251
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# rcL_sideA_leaf: the bridge of `rcLbrAslotStep46` as the J pattern (G4 far-commutation generator, cprime/es_hx_jpat.py; plan (b′) 2026-10-31)
The two κ-ends of the CAST step `rcLbrAslotStep46` differ as 1-cells; the Bridge is κ(w)'s tail after the 5 shared bricks read backwards, the step's cast
re-spelled at the common words, κ(w′)'s tail after its 5 shared bricks; the hex is PROVED by the faces below (far commutations of the cast past the shared bricks, cast segments).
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
private theorem rcLbrAslotStep46_gen_lift {a b c : B} (w : a ⟶ b) {p q r s : b ⟶ c} {x : p ≅ q} {y : q ≅ r} {y' : p ≅ s} {x' : s ≅ r}
    (h : x.hom ≫ y.hom = y'.hom ≫ x'.hom) :
    (whiskerLeftIso w x).hom ≫ (whiskerLeftIso w y).hom = (whiskerLeftIso w y').hom ≫ (whiskerLeftIso w x').hom := by
  simp only [whiskerLeftIso_hom, ← whiskerLeft_comp, h]

omit [SymmetricMonoidalBicategory B] in
/-- Far commutation of a cell on 2 letters (into 2) with any iso of the rest of the word. -/
private theorem rcLbrAslotStep46_gen_far_22 {O0 Oa1 Oq Ob1 Ow : B} {f1 : O0 ⟶ Oa1} {f2 : Oa1 ⟶ Oq} {g1 : O0 ⟶ Ob1} {g2 : Ob1 ⟶ Oq} {S S' : Oq ⟶ Ow} (X : f1 ≫ f2 ≅ g1 ≫ g2) (ρ : S ≅ S') :
    ((α_ f1 f2 S).symm ≪≫ whiskerRightIso X S ≪≫ α_ g1 g2 S).hom ≫ (whiskerLeftIso g1 (whiskerLeftIso g2 (ρ))).hom =
      (whiskerLeftIso f1 (whiskerLeftIso f2 (ρ))).hom ≫ ((α_ f1 f2 S').symm ≪≫ whiskerRightIso X S' ≪≫ α_ g1 g2 S').hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  calc _ = (α_ f1 f2 S).inv ≫ (X.hom ▷ S ≫ (g1 ≫ g2) ◁ ρ.hom) ≫ (α_ g1 g2 S').hom := by bicategory
    _ = (α_ f1 f2 S).inv ≫ ((f1 ≫ f2) ◁ ρ.hom ≫ X.hom ▷ S') ≫ (α_ g1 g2 S').hom := by rw [whisker_exchange]
    _ = _ := by bicategory

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 1 and κ(w′)'s brick 1 (the text of `rcLbrAslotStep46`, the letters inferred). -/
noncomputable def rcLbrAslotStep46_gen_cast1_1 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kL80Word1 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kL81Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (sinkAcrossCrossBottom₀ A d.ev d.dual))))))) _ ≪≫ α_ _ _ _))))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 2 and κ(w′)'s brick 2 (the text of `rcLbrAslotStep46`, the letters inferred). -/
noncomputable def rcLbrAslotStep46_gen_cast2_2 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kL80Word2 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kL81Word2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (sinkAcrossCrossBottom₀ A d.ev d.dual))))))) _ ≪≫ α_ _ _ _))))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 3 and κ(w′)'s brick 3 (the text of `rcLbrAslotStep46`, the letters inferred). -/
noncomputable def rcLbrAslotStep46_gen_cast3_3 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kL80Word3 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kL81Word3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (sinkAcrossCrossBottom₀ A d.ev d.dual))))))) _ ≪≫ α_ _ _ _))))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 4 and κ(w′)'s brick 4 (the text of `rcLbrAslotStep46`, the letters inferred). -/
noncomputable def rcLbrAslotStep46_gen_cast4_4 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kL80Word4 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kL81Word4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (sinkAcrossCrossBottom₀ A d.ev d.dual))))))) _ ≪≫ α_ _ _ _))))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 5 and κ(w′)'s brick 5 (the text of `rcLbrAslotStep46`, the letters inferred). -/
noncomputable def rcLbrAslotStep46_gen_cast5_5 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kL80Word5 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kL81Word5 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (sinkAcrossCrossBottom₀ A d.ev d.dual))))))) _ ≪≫ α_ _ _ _))))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- Face 1: shared brick RcLSideALeaf.kL80Step1 (after the cast's window). -/
private theorem rcLbrAslotStep46_gen_face1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrAslotStep46 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kL81Step1 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kL80Step1 d M N P).hom ≫ (rcLbrAslotStep46_gen_cast1_1 d M N P).hom := by
  unfold rcLbrAslotStep46 rcLbrAslotStep46_gen_cast1_1 Cattrace.TwoDualizableData.RcLSideALeaf.kL80Step1 Cattrace.TwoDualizableData.RcLSideALeaf.kL81Step1
  exact rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_far_22 _ _)))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- Face 2: shared brick RcLSideALeaf.kL80Step2 (after the cast's window). -/
private theorem rcLbrAslotStep46_gen_face2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrAslotStep46_gen_cast1_1 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kL81Step2 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kL80Step2 d M N P).hom ≫ (rcLbrAslotStep46_gen_cast2_2 d M N P).hom := by
  unfold rcLbrAslotStep46_gen_cast1_1 rcLbrAslotStep46_gen_cast2_2 Cattrace.TwoDualizableData.RcLSideALeaf.kL80Step2 Cattrace.TwoDualizableData.RcLSideALeaf.kL81Step2 Cattrace.TwoDualizableData.RcLSideALeaf.kL80Aux1 Cattrace.TwoDualizableData.RcLSideALeaf.kL81Aux1
  exact rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_far_22 _ _)))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- Face 3: shared brick RcLSideALeaf.kL80Step3 (after the cast's window). -/
private theorem rcLbrAslotStep46_gen_face3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrAslotStep46_gen_cast2_2 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kL81Step3 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kL80Step3 d M N P).hom ≫ (rcLbrAslotStep46_gen_cast3_3 d M N P).hom := by
  unfold rcLbrAslotStep46_gen_cast2_2 rcLbrAslotStep46_gen_cast3_3 Cattrace.TwoDualizableData.RcLSideALeaf.kL80Step3 Cattrace.TwoDualizableData.RcLSideALeaf.kL81Step3 Cattrace.TwoDualizableData.RcLSideALeaf.kL80Aux2 Cattrace.TwoDualizableData.RcLSideALeaf.kL81Aux2
  exact rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_far_22 _ _)))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- Face 4: shared brick RcLSideALeaf.kL80Step4 (after the cast's window). -/
private theorem rcLbrAslotStep46_gen_face4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrAslotStep46_gen_cast3_3 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kL81Step4 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kL80Step4 d M N P).hom ≫ (rcLbrAslotStep46_gen_cast4_4 d M N P).hom := by
  unfold rcLbrAslotStep46_gen_cast3_3 rcLbrAslotStep46_gen_cast4_4 Cattrace.TwoDualizableData.RcLSideALeaf.kL80Step4 Cattrace.TwoDualizableData.RcLSideALeaf.kL81Step4 Cattrace.TwoDualizableData.RcLSideALeaf.kL80Aux3 Cattrace.TwoDualizableData.RcLSideALeaf.kL81Aux3
  exact rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_far_22 _ _)))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- Face 5: shared brick RcLSideALeaf.kL80Step5 (after the cast's window). -/
private theorem rcLbrAslotStep46_gen_face5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrAslotStep46_gen_cast4_4 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kL81Step5 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kL80Step5 d M N P).hom ≫ (rcLbrAslotStep46_gen_cast5_5 d M N P).hom := by
  unfold rcLbrAslotStep46_gen_cast4_4 rcLbrAslotStep46_gen_cast5_5 Cattrace.TwoDualizableData.RcLSideALeaf.kL80Step5 Cattrace.TwoDualizableData.RcLSideALeaf.kL81Step5
  exact rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_lift _ (rcLbrAslotStep46_gen_far_22 _ _)))))))))))))))))

/-- **Bridge of `rcLbrAslotStep46`** (J pattern, cut (5, 5)): κ(w)'s tail `(none)` read backwards, the step's cast re-spelled at the common words, κ(w′)'s tail `kL81Step6…kL81Step7` — kit cells of the κ-runs and the step only. -/
noncomputable def Bridge_rcLbrAslotStep46 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kL80Word5 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kL81Word7 d M N P :=
  rcLbrAslotStep46_gen_cast5_5 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL81Step6 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kL81Step7 d M N P

set_option maxHeartbeats 4000000 in
/-- **The hex square of `rcLbrAslotStep46`**: the step followed by κ(w′) equals κ(w) followed by the Bridge — 5 faces between the shared bricks, then κ(w)'s tail cancels against its inverse. -/
@[reassoc]
theorem hex_rcLbrAslotStep46 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcLbrAslotStep46 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kL81C d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kL80C d M N P).hom ≫ (Bridge_rcLbrAslotStep46 d M N P).hom := by
  unfold Bridge_rcLbrAslotStep46 Cattrace.TwoDualizableData.RcLSideALeaf.kL80C Cattrace.TwoDualizableData.RcLSideALeaf.kL81C
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
  first
    | rw [reassoc_of% rcLbrAslotStep46_gen_face1]
    | rw [rcLbrAslotStep46_gen_face1]
  first
    | rw [reassoc_of% rcLbrAslotStep46_gen_face2]
    | rw [rcLbrAslotStep46_gen_face2]
  first
    | rw [reassoc_of% rcLbrAslotStep46_gen_face3]
    | rw [rcLbrAslotStep46_gen_face3]
  first
    | rw [reassoc_of% rcLbrAslotStep46_gen_face4]
    | rw [rcLbrAslotStep46_gen_face4]
  first
    | rw [reassoc_of% rcLbrAslotStep46_gen_face5]
    | rw [rcLbrAslotStep46_gen_face5]


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
