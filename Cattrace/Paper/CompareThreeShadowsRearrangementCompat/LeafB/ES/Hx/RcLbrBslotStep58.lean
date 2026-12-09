import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB.ES.K.P160
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# rcL_sideB_leaf: the bridge of `rcLbrBslotStep58` as the J pattern (G4 far-commutation generator, cprime/es_hx_jpat.py; plan (b′) 2026-10-31)
The two κ-ends of the CAST step `rcLbrBslotStep58` differ as 1-cells; the Bridge is κ(w)'s tail after the 5 shared bricks read backwards, the step's cast
re-spelled at the common words, κ(w′)'s tail after its 5 shared bricks; the hex is PROVED by the faces below (far commutations of the cast past the shared bricks, cast segments).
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
private theorem rcLbrBslotStep58_gen_lift {a b c : B} (w : a ⟶ b) {p q r s : b ⟶ c} {x : p ≅ q} {y : q ≅ r} {y' : p ≅ s} {x' : s ≅ r}
    (h : x.hom ≫ y.hom = y'.hom ≫ x'.hom) :
    (whiskerLeftIso w x).hom ≫ (whiskerLeftIso w y).hom = (whiskerLeftIso w y').hom ≫ (whiskerLeftIso w x').hom := by
  simp only [whiskerLeftIso_hom, ← whiskerLeft_comp, h]

omit [SymmetricMonoidalBicategory B] in
/-- Far commutation of a cell on 2 letters (into 2) with any iso of the rest of the word. -/
private theorem rcLbrBslotStep58_gen_far_22 {O0 Oa1 Oq Ob1 Ow : B} {f1 : O0 ⟶ Oa1} {f2 : Oa1 ⟶ Oq} {g1 : O0 ⟶ Ob1} {g2 : Ob1 ⟶ Oq} {S S' : Oq ⟶ Ow} (X : f1 ≫ f2 ≅ g1 ≫ g2) (ρ : S ≅ S') :
    ((α_ f1 f2 S).symm ≪≫ whiskerRightIso X S ≪≫ α_ g1 g2 S).hom ≫ (whiskerLeftIso g1 (whiskerLeftIso g2 (ρ))).hom =
      (whiskerLeftIso f1 (whiskerLeftIso f2 (ρ))).hom ≫ ((α_ f1 f2 S').symm ≪≫ whiskerRightIso X S' ≪≫ α_ g1 g2 S').hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  calc _ = (α_ f1 f2 S).inv ≫ (X.hom ▷ S ≫ (g1 ≫ g2) ◁ ρ.hom) ≫ (α_ g1 g2 S').hom := by bicategory
    _ = (α_ f1 f2 S).inv ≫ ((f1 ≫ f2) ◁ ρ.hom ≫ X.hom ▷ S') ≫ (α_ g1 g2 S').hom := by rw [whisker_exchange]
    _ = _ := by bicategory

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 1 and κ(w′)'s brick 1 (the text of `rcLbrBslotStep58`, the letters inferred). -/
noncomputable def rcLbrBslotStep58_gen_cast1_1 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideBLeaf.kR129Word1 d M N P ≅ Cattrace.TwoDualizableData.RcLSideBLeaf.kR130Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (sinkAcrossCrossBottom₀ A d.ev d.dual))))))) _ ≪≫ α_ _ _ _))))))))))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 2 and κ(w′)'s brick 2 (the text of `rcLbrBslotStep58`, the letters inferred). -/
noncomputable def rcLbrBslotStep58_gen_cast2_2 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideBLeaf.kR129Word2 d M N P ≅ Cattrace.TwoDualizableData.RcLSideBLeaf.kR130Word2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (sinkAcrossCrossBottom₀ A d.ev d.dual))))))) _ ≪≫ α_ _ _ _))))))))))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 3 and κ(w′)'s brick 3 (the text of `rcLbrBslotStep58`, the letters inferred). -/
noncomputable def rcLbrBslotStep58_gen_cast3_3 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideBLeaf.kR129Word3 d M N P ≅ Cattrace.TwoDualizableData.RcLSideBLeaf.kR130Word3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (sinkAcrossCrossBottom₀ A d.ev d.dual))))))) _ ≪≫ α_ _ _ _))))))))))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 4 and κ(w′)'s brick 4 (the text of `rcLbrBslotStep58`, the letters inferred). -/
noncomputable def rcLbrBslotStep58_gen_cast4_4 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideBLeaf.kR129Word4 d M N P ≅ Cattrace.TwoDualizableData.RcLSideBLeaf.kR130Word4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (sinkAcrossCrossBottom₀ A d.ev d.dual))))))) _ ≪≫ α_ _ _ _))))))))))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 5 and κ(w′)'s brick 5 (the text of `rcLbrBslotStep58`, the letters inferred). -/
noncomputable def rcLbrBslotStep58_gen_cast5_5 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideBLeaf.kR129Word5 d M N P ≅ Cattrace.TwoDualizableData.RcLSideBLeaf.kR130Word5 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (sinkAcrossCrossBottom₀ A d.ev d.dual))))))) _ ≪≫ α_ _ _ _))))))))))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- Face 1: shared brick RcLSideBLeaf.kR129Step1 (after the cast's window). -/
private theorem rcLbrBslotStep58_gen_face1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrBslotStep58 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideBLeaf.kR130Step1 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideBLeaf.kR129Step1 d M N P).hom ≫ (rcLbrBslotStep58_gen_cast1_1 d M N P).hom := by
  unfold rcLbrBslotStep58 rcLbrBslotStep58_gen_cast1_1 Cattrace.TwoDualizableData.RcLSideBLeaf.kR129Step1 Cattrace.TwoDualizableData.RcLSideBLeaf.kR130Step1
  exact rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_far_22 _ _)))))))))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- Face 2: shared brick RcLSideBLeaf.kR129Step2 (after the cast's window). -/
private theorem rcLbrBslotStep58_gen_face2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrBslotStep58_gen_cast1_1 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideBLeaf.kR130Step2 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideBLeaf.kR129Step2 d M N P).hom ≫ (rcLbrBslotStep58_gen_cast2_2 d M N P).hom := by
  unfold rcLbrBslotStep58_gen_cast1_1 rcLbrBslotStep58_gen_cast2_2 Cattrace.TwoDualizableData.RcLSideBLeaf.kR129Step2 Cattrace.TwoDualizableData.RcLSideBLeaf.kR130Step2 Cattrace.TwoDualizableData.RcLSideBLeaf.kR129Aux1 Cattrace.TwoDualizableData.RcLSideBLeaf.kR130Aux1
  exact rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_far_22 _ _)))))))))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- Face 3: shared brick RcLSideBLeaf.kR129Step3 (after the cast's window). -/
private theorem rcLbrBslotStep58_gen_face3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrBslotStep58_gen_cast2_2 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideBLeaf.kR130Step3 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideBLeaf.kR129Step3 d M N P).hom ≫ (rcLbrBslotStep58_gen_cast3_3 d M N P).hom := by
  unfold rcLbrBslotStep58_gen_cast2_2 rcLbrBslotStep58_gen_cast3_3 Cattrace.TwoDualizableData.RcLSideBLeaf.kR129Step3 Cattrace.TwoDualizableData.RcLSideBLeaf.kR130Step3 Cattrace.TwoDualizableData.RcLSideBLeaf.kR129Aux2 Cattrace.TwoDualizableData.RcLSideBLeaf.kR130Aux2
  exact rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_far_22 _ _)))))))))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- Face 4: shared brick RcLSideBLeaf.kR129Step4 (after the cast's window). -/
private theorem rcLbrBslotStep58_gen_face4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrBslotStep58_gen_cast3_3 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideBLeaf.kR130Step4 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideBLeaf.kR129Step4 d M N P).hom ≫ (rcLbrBslotStep58_gen_cast4_4 d M N P).hom := by
  unfold rcLbrBslotStep58_gen_cast3_3 rcLbrBslotStep58_gen_cast4_4 Cattrace.TwoDualizableData.RcLSideBLeaf.kR129Step4 Cattrace.TwoDualizableData.RcLSideBLeaf.kR130Step4 Cattrace.TwoDualizableData.RcLSideBLeaf.kR129Aux3 Cattrace.TwoDualizableData.RcLSideBLeaf.kR130Aux3
  exact rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_far_22 _ _)))))))))))))))))))))))

set_option maxHeartbeats 4000000 in
/-- Face 5: shared brick RcLSideBLeaf.kR129Step5 (after the cast's window). -/
private theorem rcLbrBslotStep58_gen_face5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrBslotStep58_gen_cast4_4 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideBLeaf.kR130Step5 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideBLeaf.kR129Step5 d M N P).hom ≫ (rcLbrBslotStep58_gen_cast5_5 d M N P).hom := by
  unfold rcLbrBslotStep58_gen_cast4_4 rcLbrBslotStep58_gen_cast5_5 Cattrace.TwoDualizableData.RcLSideBLeaf.kR129Step5 Cattrace.TwoDualizableData.RcLSideBLeaf.kR130Step5
  exact rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_lift _ (rcLbrBslotStep58_gen_far_22 _ _)))))))))))))))))))))))

/-- **Bridge of `rcLbrBslotStep58`** (J pattern, cut (5, 5)): κ(w)'s tail `(none)` read backwards, the step's cast re-spelled at the common words, κ(w′)'s tail `kR130Step6…kR130Step7` — kit cells of the κ-runs and the step only. -/
noncomputable def Bridge_rcLbrBslotStep58 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideBLeaf.kR129Word5 d M N P ≅ Cattrace.TwoDualizableData.RcLSideBLeaf.kR130Word7 d M N P :=
  rcLbrBslotStep58_gen_cast5_5 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kR130Step6 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kR130Step7 d M N P

set_option maxHeartbeats 4000000 in
/-- **The hex square of `rcLbrBslotStep58`**: the step followed by κ(w′) equals κ(w) followed by the Bridge — 5 faces between the shared bricks, then κ(w)'s tail cancels against its inverse. -/
@[reassoc]
theorem hex_rcLbrBslotStep58 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcLbrBslotStep58 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideBLeaf.kR130C d M N P).hom = (Cattrace.TwoDualizableData.RcLSideBLeaf.kR129C d M N P).hom ≫ (Bridge_rcLbrBslotStep58 d M N P).hom := by
  unfold Bridge_rcLbrBslotStep58 Cattrace.TwoDualizableData.RcLSideBLeaf.kR129C Cattrace.TwoDualizableData.RcLSideBLeaf.kR130C
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
  first
    | rw [reassoc_of% rcLbrBslotStep58_gen_face1]
    | rw [rcLbrBslotStep58_gen_face1]
  first
    | rw [reassoc_of% rcLbrBslotStep58_gen_face2]
    | rw [rcLbrBslotStep58_gen_face2]
  first
    | rw [reassoc_of% rcLbrBslotStep58_gen_face3]
    | rw [rcLbrBslotStep58_gen_face3]
  first
    | rw [reassoc_of% rcLbrBslotStep58_gen_face4]
    | rw [rcLbrBslotStep58_gen_face4]
  first
    | rw [reassoc_of% rcLbrBslotStep58_gen_face5]
    | rw [rcLbrBslotStep58_gen_face5]


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
