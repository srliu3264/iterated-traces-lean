import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB.ES.K.P160
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# rcL_sideB_leaf: the bridge of `rcLpentLnBOpInv13` as the J pattern (G4 far-commutation generator, cprime/es_hx_jpat.py; plan (b′) 2026-10-31)
The two κ-ends of the CAST step `rcLpentLnBOpInv13` differ as 1-cells; the Bridge is κ(w)'s tail after the 4 shared bricks read backwards, the step's cast
re-spelled at the common words, κ(w′)'s tail after its 4 shared bricks; the hex is PROVED by the faces below (far commutations of the cast past the shared bricks, cast segments).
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
private theorem rcLpentLnBOpInv13_gen_lift {a b c : B} (w : a ⟶ b) {p q r s : b ⟶ c} {x : p ≅ q} {y : q ≅ r} {y' : p ≅ s} {x' : s ≅ r}
    (h : x.hom ≫ y.hom = y'.hom ≫ x'.hom) :
    (whiskerLeftIso w x).hom ≫ (whiskerLeftIso w y).hom = (whiskerLeftIso w y').hom ≫ (whiskerLeftIso w x').hom := by
  simp only [whiskerLeftIso_hom, ← whiskerLeft_comp, h]

omit [SymmetricMonoidalBicategory B] in
/-- A commutation read with the first cell inverted: `e ≫ f = g ≫ h` gives `e⁻¹ ≫ g = f ≫ h⁻¹`. -/
private theorem rcLpentLnBOpInv13_gen_inv {a b : B} {p q r s : a ⟶ b} {e : p ≅ q} {f : q ≅ r} {g : p ≅ s} {h : s ≅ r} (H : e.hom ≫ f.hom = g.hom ≫ h.hom) :
    e.symm.hom ≫ g.hom = f.hom ≫ h.symm.hom := by
  simp only [Iso.symm_hom]
  rw [Iso.inv_comp_eq, ← Category.assoc, H, Category.assoc, Iso.hom_inv_id, Category.comp_id]

omit [SymmetricMonoidalBicategory B] in
/-- Far commutation of a cell on 2 letters (into 2) with any iso of the rest of the word. -/
private theorem rcLpentLnBOpInv13_gen_far_22 {O0 Oa1 Oq Ob1 Ow : B} {f1 : O0 ⟶ Oa1} {f2 : Oa1 ⟶ Oq} {g1 : O0 ⟶ Ob1} {g2 : Ob1 ⟶ Oq} {S S' : Oq ⟶ Ow} (X : f1 ≫ f2 ≅ g1 ≫ g2) (ρ : S ≅ S') :
    ((α_ f1 f2 S).symm ≪≫ whiskerRightIso X S ≪≫ α_ g1 g2 S).hom ≫ (whiskerLeftIso g1 (whiskerLeftIso g2 (ρ))).hom =
      (whiskerLeftIso f1 (whiskerLeftIso f2 (ρ))).hom ≫ ((α_ f1 f2 S').symm ≪≫ whiskerRightIso X S' ≪≫ α_ g1 g2 S').hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  calc _ = (α_ f1 f2 S).inv ≫ (X.hom ▷ S ≫ (g1 ≫ g2) ◁ ρ.hom) ≫ (α_ g1 g2 S').hom := by bicategory
    _ = (α_ f1 f2 S).inv ≫ ((f1 ≫ f2) ◁ ρ.hom ≫ X.hom ▷ S') ≫ (α_ g1 g2 S').hom := by rw [whisker_exchange]
    _ = _ := by bicategory

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 1 and κ(w′)'s brick 1 (the text of `rcLpentLnBOpInv13`, the letters inferred). -/
noncomputable def rcLpentLnBOpInv13_gen_cast1_1 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideBLeaf.kR167Word1 d M N P ≅ Cattrace.TwoDualizableData.RcLSideBLeaf.kR168Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerLeftIso ((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))))) ≪≫ (rcLpentLnBOpAux4 d M N P).symm ≪≫ whiskerRightIso (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))))).symm ((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) _ ≪≫ α_ _ _ _)))))))).symm

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 2 and κ(w′)'s brick 2 (the text of `rcLpentLnBOpInv13`, the letters inferred). -/
noncomputable def rcLpentLnBOpInv13_gen_cast2_2 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideBLeaf.kR167Word2 d M N P ≅ Cattrace.TwoDualizableData.RcLSideBLeaf.kR168Word2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerLeftIso ((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))))) ≪≫ (rcLpentLnBOpAux4 d M N P).symm ≪≫ whiskerRightIso (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))))).symm ((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) _ ≪≫ α_ _ _ _)))))))).symm

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 3 and κ(w′)'s brick 3 (the text of `rcLpentLnBOpInv13`, the letters inferred). -/
noncomputable def rcLpentLnBOpInv13_gen_cast3_3 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideBLeaf.kR167Word3 d M N P ≅ Cattrace.TwoDualizableData.RcLSideBLeaf.kR168Word3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerLeftIso ((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))))) ≪≫ (rcLpentLnBOpAux4 d M N P).symm ≪≫ whiskerRightIso (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))))).symm ((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) _ ≪≫ α_ _ _ _)))))))).symm

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 4 and κ(w′)'s brick 4 (the text of `rcLpentLnBOpInv13`, the letters inferred). -/
noncomputable def rcLpentLnBOpInv13_gen_cast4_4 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideBLeaf.kR167Word4 d M N P ≅ Cattrace.TwoDualizableData.RcLSideBLeaf.kR168Word4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerLeftIso ((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))))) ≪≫ (rcLpentLnBOpAux4 d M N P).symm ≪≫ whiskerRightIso (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))))).symm ((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) _ ≪≫ α_ _ _ _)))))))).symm

set_option maxHeartbeats 4000000 in
/-- Face 1: shared brick RcLSideBLeaf.kR167Step1 (after the cast's window). -/
private theorem rcLpentLnBOpInv13_gen_face1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLpentLnBOpStep13 d M N P).inv ≫ (Cattrace.TwoDualizableData.RcLSideBLeaf.kR168Step1 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideBLeaf.kR167Step1 d M N P).hom ≫ (rcLpentLnBOpInv13_gen_cast1_1 d M N P).hom := by
  unfold rcLpentLnBOpStep13 rcLpentLnBOpInv13_gen_cast1_1 Cattrace.TwoDualizableData.RcLSideBLeaf.kR167Step1 Cattrace.TwoDualizableData.RcLSideBLeaf.kR168Step1
  exact rcLpentLnBOpInv13_gen_lift _ (rcLpentLnBOpInv13_gen_lift _ (rcLpentLnBOpInv13_gen_lift _ (rcLpentLnBOpInv13_gen_lift _ (rcLpentLnBOpInv13_gen_lift _ (rcLpentLnBOpInv13_gen_lift _ (rcLpentLnBOpInv13_gen_lift _ (rcLpentLnBOpInv13_gen_inv (rcLpentLnBOpInv13_gen_far_22 _ _))))))))

set_option maxHeartbeats 4000000 in
/-- Face 2: shared brick RcLSideBLeaf.kR167Step2 (after the cast's window). -/
private theorem rcLpentLnBOpInv13_gen_face2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLpentLnBOpInv13_gen_cast1_1 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideBLeaf.kR168Step2 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideBLeaf.kR167Step2 d M N P).hom ≫ (rcLpentLnBOpInv13_gen_cast2_2 d M N P).hom := by
  unfold rcLpentLnBOpInv13_gen_cast1_1 rcLpentLnBOpInv13_gen_cast2_2 Cattrace.TwoDualizableData.RcLSideBLeaf.kR167Step2 Cattrace.TwoDualizableData.RcLSideBLeaf.kR168Step2
  exact rcLpentLnBOpInv13_gen_lift _ (rcLpentLnBOpInv13_gen_lift _ (rcLpentLnBOpInv13_gen_lift _ (rcLpentLnBOpInv13_gen_lift _ (rcLpentLnBOpInv13_gen_lift _ (rcLpentLnBOpInv13_gen_lift _ (rcLpentLnBOpInv13_gen_lift _ (rcLpentLnBOpInv13_gen_inv (rcLpentLnBOpInv13_gen_far_22 _ _))))))))

set_option maxHeartbeats 4000000 in
/-- Face 3: shared brick RcLSideBLeaf.kR167Step3 (after the cast's window). -/
private theorem rcLpentLnBOpInv13_gen_face3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLpentLnBOpInv13_gen_cast2_2 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideBLeaf.kR168Step3 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideBLeaf.kR167Step3 d M N P).hom ≫ (rcLpentLnBOpInv13_gen_cast3_3 d M N P).hom := by
  unfold rcLpentLnBOpInv13_gen_cast2_2 rcLpentLnBOpInv13_gen_cast3_3 Cattrace.TwoDualizableData.RcLSideBLeaf.kR167Step3 Cattrace.TwoDualizableData.RcLSideBLeaf.kR168Step3
  exact rcLpentLnBOpInv13_gen_lift _ (rcLpentLnBOpInv13_gen_lift _ (rcLpentLnBOpInv13_gen_lift _ (rcLpentLnBOpInv13_gen_lift _ (rcLpentLnBOpInv13_gen_lift _ (rcLpentLnBOpInv13_gen_lift _ (rcLpentLnBOpInv13_gen_lift _ (rcLpentLnBOpInv13_gen_inv (rcLpentLnBOpInv13_gen_far_22 _ _))))))))

set_option maxHeartbeats 4000000 in
/-- Face 4: shared brick RcLSideBLeaf.kR167Step4 (after the cast's window). -/
private theorem rcLpentLnBOpInv13_gen_face4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLpentLnBOpInv13_gen_cast3_3 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideBLeaf.kR168Step4 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideBLeaf.kR167Step4 d M N P).hom ≫ (rcLpentLnBOpInv13_gen_cast4_4 d M N P).hom := by
  unfold rcLpentLnBOpInv13_gen_cast3_3 rcLpentLnBOpInv13_gen_cast4_4 Cattrace.TwoDualizableData.RcLSideBLeaf.kR167Step4 Cattrace.TwoDualizableData.RcLSideBLeaf.kR168Step4 Cattrace.TwoDualizableData.RcLSideBLeaf.kR167Aux1 Cattrace.TwoDualizableData.RcLSideBLeaf.kR168Aux1
  exact rcLpentLnBOpInv13_gen_lift _ (rcLpentLnBOpInv13_gen_lift _ (rcLpentLnBOpInv13_gen_lift _ (rcLpentLnBOpInv13_gen_lift _ (rcLpentLnBOpInv13_gen_lift _ (rcLpentLnBOpInv13_gen_lift _ (rcLpentLnBOpInv13_gen_lift _ (rcLpentLnBOpInv13_gen_inv (rcLpentLnBOpInv13_gen_far_22 _ _))))))))

/-- **Bridge of `rcLpentLnBOpInv13`** (J pattern, cut (4, 4)): κ(w)'s tail `kR167Step5…kR167Step5` read backwards, the step's cast re-spelled at the common words, κ(w′)'s tail `kR168Step5…kR168Step5` — kit cells of the κ-runs and the step only. -/
noncomputable def Bridge_rcLpentLnBOpInv13 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideBLeaf.kR167Word5 d M N P ≅ Cattrace.TwoDualizableData.RcLSideBLeaf.kR168Word5 d M N P :=
  (Cattrace.TwoDualizableData.RcLSideBLeaf.kR167Step5 d M N P).symm ≪≫
    rcLpentLnBOpInv13_gen_cast4_4 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideBLeaf.kR168Step5 d M N P

set_option maxHeartbeats 4000000 in
/-- **The hex square of `rcLpentLnBOpInv13`**: the step followed by κ(w′) equals κ(w) followed by the Bridge — 4 faces between the shared bricks, then κ(w)'s tail cancels against its inverse. -/
@[reassoc]
theorem hex_rcLpentLnBOpInv13 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcLpentLnBOpStep13 d M N P).inv ≫ (Cattrace.TwoDualizableData.RcLSideBLeaf.kR168C d M N P).hom = (Cattrace.TwoDualizableData.RcLSideBLeaf.kR167C d M N P).hom ≫ (Bridge_rcLpentLnBOpInv13 d M N P).hom := by
  unfold Bridge_rcLpentLnBOpInv13 Cattrace.TwoDualizableData.RcLSideBLeaf.kR167C Cattrace.TwoDualizableData.RcLSideBLeaf.kR168C
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
  first
    | rw [reassoc_of% rcLpentLnBOpInv13_gen_face1]
    | rw [rcLpentLnBOpInv13_gen_face1]
  first
    | rw [reassoc_of% rcLpentLnBOpInv13_gen_face2]
    | rw [rcLpentLnBOpInv13_gen_face2]
  first
    | rw [reassoc_of% rcLpentLnBOpInv13_gen_face3]
    | rw [rcLpentLnBOpInv13_gen_face3]
  first
    | rw [reassoc_of% rcLpentLnBOpInv13_gen_face4]
    | rw [rcLpentLnBOpInv13_gen_face4]


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
