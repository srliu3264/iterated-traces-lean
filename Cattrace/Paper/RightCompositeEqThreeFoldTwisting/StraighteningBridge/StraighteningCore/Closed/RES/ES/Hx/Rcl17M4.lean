import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.ES.K.P116
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# rcrRES: the bridge of `rcl17M4` as the J pattern (G4 far-commutation generator, cprime/es_hx_jpat.py; plan (b′) 2026-10-31)
The two κ-ends of the CAST step `rcl17M4` differ as 1-cells; the Bridge is κ(w)'s tail after the 1 shared bricks read backwards, the step's cast
re-spelled at the common words, κ(w′)'s tail after its 1 shared bricks; the hex is PROVED by the faces below (far commutations of the cast past the shared bricks, cast segments).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcrRES

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

omit [SymmetricMonoidalBicategory B] in
/-- Lifting a commutation of two cells through a common `whiskerLeft` layer (hand J's `aux_lift`). -/
private theorem rcl17M4_gen_lift {a b c : B} (w : a ⟶ b) {p q r s : b ⟶ c} {x : p ≅ q} {y : q ≅ r} {y' : p ≅ s} {x' : s ≅ r}
    (h : x.hom ≫ y.hom = y'.hom ≫ x'.hom) :
    (whiskerLeftIso w x).hom ≫ (whiskerLeftIso w y).hom = (whiskerLeftIso w y').hom ≫ (whiskerLeftIso w x').hom := by
  simp only [whiskerLeftIso_hom, ← whiskerLeft_comp, h]

omit [SymmetricMonoidalBicategory B] in
/-- Far commutation of a cell on 2 letters (into 2) with any iso of the rest of the word. -/
private theorem rcl17M4_gen_far_22 {O0 Oa1 Oq Ob1 Ow : B} {f1 : O0 ⟶ Oa1} {f2 : Oa1 ⟶ Oq} {g1 : O0 ⟶ Ob1} {g2 : Ob1 ⟶ Oq} {S S' : Oq ⟶ Ow} (X : f1 ≫ f2 ≅ g1 ≫ g2) (ρ : S ≅ S') :
    ((α_ f1 f2 S).symm ≪≫ whiskerRightIso X S ≪≫ α_ g1 g2 S).hom ≫ (whiskerLeftIso g1 (whiskerLeftIso g2 (ρ))).hom =
      (whiskerLeftIso f1 (whiskerLeftIso f2 (ρ))).hom ≫ ((α_ f1 f2 S').symm ≪≫ whiskerRightIso X S' ≪≫ α_ g1 g2 S').hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  calc _ = (α_ f1 f2 S).inv ≫ (X.hom ▷ S ≫ (g1 ≫ g2) ◁ ρ.hom) ≫ (α_ g1 g2 S').hom := by bicategory
    _ = (α_ f1 f2 S).inv ≫ ((f1 ≫ f2) ◁ ρ.hom ≫ X.hom ▷ S') ≫ (α_ g1 g2 S').hom := by rw [whisker_exchange]
    _ = _ := by bicategory

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 1 and κ(w′)'s brick 1 (the text of `rcl17M4`, the letters inferred). -/
noncomputable def rcl17M4_gen_cast1_1 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kL22Word1 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kL23Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((tlComp₁₂ A (slideOverTop d.coevDual d.dual)).symm) _)))))))))))

set_option maxHeartbeats 4000000 in
/-- Face 1: shared brick RcrRES.kL22Step1 (before the cast's window). -/
private theorem rcl17M4_gen_face1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl17M4 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kL23Step1 d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kL22Step1 d M N P).hom ≫ (rcl17M4_gen_cast1_1 d M N P).hom := by
  unfold rcl17M4 rcl17M4_gen_cast1_1 Cattrace.TwoDualizableData.RcrRES.kL22Step1 Cattrace.TwoDualizableData.RcrRES.kL23Step1
  exact (rcl17M4_gen_far_22 _ _).symm

/-- **Bridge of `rcl17M4`** (J pattern, cut (1, 1)): κ(w)'s tail `kL22Step2…kL22Step17` read backwards, the step's cast re-spelled at the common words, κ(w′)'s tail `kL23Step2…kL23Step14` — kit cells of the κ-runs and the step only. -/
noncomputable def Bridge_rcl17M4 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kL22Word17 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kL23Word14 d M N P :=
  (Cattrace.TwoDualizableData.RcrRES.kL22Step17 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kL22Step16 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kL22Step15 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kL22Step14 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kL22Step13 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kL22Step12 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kL22Step11 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kL22Step10 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kL22Step9 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kL22Step8 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kL22Step7 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kL22Step6 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kL22Step5 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kL22Step4 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kL22Step3 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kL22Step2 d M N P).symm ≪≫
    rcl17M4_gen_cast1_1 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kL23Step2 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kL23Step3 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kL23Step4 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kL23Step5 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kL23Step6 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kL23Step7 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kL23Step8 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kL23Step9 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kL23Step10 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kL23Step11 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kL23Step12 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kL23Step13 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kL23Step14 d M N P

set_option maxHeartbeats 4000000 in
/-- **The hex square of `rcl17M4`**: the step followed by κ(w′) equals κ(w) followed by the Bridge — 1 faces between the shared bricks, then κ(w)'s tail cancels against its inverse. -/
@[reassoc]
theorem hex_rcl17M4 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcl17M4 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kL23C d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kL22C d M N P).hom ≫ (Bridge_rcl17M4 d M N P).hom := by
  unfold Bridge_rcl17M4 Cattrace.TwoDualizableData.RcrRES.kL22C Cattrace.TwoDualizableData.RcrRES.kL23C
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
  first
    | rw [reassoc_of% rcl17M4_gen_face1]
    | rw [rcl17M4_gen_face1]


end

end RcrRES

end TwoDualizableData

end Cattrace
