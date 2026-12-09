import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.ES.K.P116
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# rcrRES: the bridge of `rcgStep120` as the J pattern (G4 far-commutation generator, cprime/es_hx_jpat.py; plan (b′) 2026-10-31)
The two κ-ends of the SIGMA step `rcgStep120` differ as 1-cells; the Bridge is κ(w)'s tail after the 2 shared bricks read backwards, the step's cast
re-spelled at the common words, κ(w′)'s tail after its 2 shared bricks; the hex is PROVED by the faces below (far commutations of the cast past the shared bricks, cast segments).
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
private theorem rcgStep120_gen_lift {a b c : B} (w : a ⟶ b) {p q r s : b ⟶ c} {x : p ≅ q} {y : q ≅ r} {y' : p ≅ s} {x' : s ≅ r}
    (h : x.hom ≫ y.hom = y'.hom ≫ x'.hom) :
    (whiskerLeftIso w x).hom ≫ (whiskerLeftIso w y).hom = (whiskerLeftIso w y').hom ≫ (whiskerLeftIso w x').hom := by
  simp only [whiskerLeftIso_hom, ← whiskerLeft_comp, h]

omit [SymmetricMonoidalBicategory B] in
/-- A commutation read with the first cell inverted: `e ≫ f = g ≫ h` gives `e⁻¹ ≫ g = f ≫ h⁻¹`. -/
private theorem rcgStep120_gen_inv {a b : B} {p q r s : a ⟶ b} {e : p ≅ q} {f : q ≅ r} {g : p ≅ s} {h : s ≅ r} (H : e.hom ≫ f.hom = g.hom ≫ h.hom) :
    e.symm.hom ≫ g.hom = f.hom ≫ h.symm.hom := by
  simp only [Iso.symm_hom]
  rw [Iso.inv_comp_eq, ← Category.assoc, H, Category.assoc, Iso.hom_inv_id, Category.comp_id]

omit [SymmetricMonoidalBicategory B] in
/-- Far commutation of a cell on 2 letters (into 2) with any iso of the rest of the word. -/
private theorem rcgStep120_gen_far_22 {O0 Oa1 Oq Ob1 Ow : B} {f1 : O0 ⟶ Oa1} {f2 : Oa1 ⟶ Oq} {g1 : O0 ⟶ Ob1} {g2 : Ob1 ⟶ Oq} {S S' : Oq ⟶ Ow} (X : f1 ≫ f2 ≅ g1 ≫ g2) (ρ : S ≅ S') :
    ((α_ f1 f2 S).symm ≪≫ whiskerRightIso X S ≪≫ α_ g1 g2 S).hom ≫ (whiskerLeftIso g1 (whiskerLeftIso g2 (ρ))).hom =
      (whiskerLeftIso f1 (whiskerLeftIso f2 (ρ))).hom ≫ ((α_ f1 f2 S').symm ≪≫ whiskerRightIso X S' ≪≫ α_ g1 g2 S').hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  calc _ = (α_ f1 f2 S).inv ≫ (X.hom ▷ S ≫ (g1 ≫ g2) ◁ ρ.hom) ≫ (α_ g1 g2 S').hom := by bicategory
    _ = (α_ f1 f2 S).inv ≫ ((f1 ≫ f2) ◁ ρ.hom ≫ X.hom ▷ S') ≫ (α_ g1 g2 S').hom := by rw [whisker_exchange]
    _ = _ := by bicategory

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 1 and κ(w′)'s brick 1 (the text of `rcgStep120`, the letters inferred). -/
noncomputable def rcgStep120_gen_cast1_1 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kR141Word1 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kL46Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual ((α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality d.TStar) (𝟙 A ⊗ₘ d.evDual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv A) (blockInterchange d.TStar d.evDual).symm ≪≫ (α_ _ _ _).symm)) _ ≪≫ α_ _ _ _))).symm

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 2 and κ(w′)'s brick 2 (the text of `rcgStep120`, the letters inferred). -/
noncomputable def rcgStep120_gen_cast2_2 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kR141Word2 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kL46Word2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual ((α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality d.TStar) (𝟙 A ⊗ₘ d.evDual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv A) (blockInterchange d.TStar d.evDual).symm ≪≫ (α_ _ _ _).symm)) _ ≪≫ α_ _ _ _))).symm

set_option maxHeartbeats 4000000 in
/-- Face 1: shared brick RcrRES.kR141Step1 (after the cast's window). -/
private theorem rcgStep120_gen_face1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep120 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kL46Step1 d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kR141Step1 d M N P).hom ≫ (rcgStep120_gen_cast1_1 d M N P).hom := by
  unfold rcgStep120 rcgStep120_gen_cast1_1 Cattrace.TwoDualizableData.RcrRES.kR141Step1 Cattrace.TwoDualizableData.RcrRES.kL46Step1
  exact rcgStep120_gen_lift _ (rcgStep120_gen_lift _ (rcgStep120_gen_inv (rcgStep120_gen_far_22 _ _)))

set_option maxHeartbeats 4000000 in
/-- Face 2: shared brick RcrRES.kR141Step2 (after the cast's window). -/
private theorem rcgStep120_gen_face2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep120_gen_cast1_1 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kL46Step2 d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kR141Step2 d M N P).hom ≫ (rcgStep120_gen_cast2_2 d M N P).hom := by
  unfold rcgStep120_gen_cast1_1 rcgStep120_gen_cast2_2 Cattrace.TwoDualizableData.RcrRES.kR141Step2 Cattrace.TwoDualizableData.RcrRES.kL46Step2
  exact rcgStep120_gen_lift _ (rcgStep120_gen_lift _ (rcgStep120_gen_inv (rcgStep120_gen_far_22 _ _)))

/-- **Bridge of `rcgStep120`** (J pattern, cut (2, 2)): κ(w)'s tail `kR141Step3…kR141Step10` read backwards, the step's cast re-spelled at the common words, κ(w′)'s tail `kL46Step3…kL46Step8` — kit cells of the κ-runs and the step only. -/
noncomputable def Bridge_rcgStep120 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kR141Word10 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kL46Word8 d M N P :=
  (Cattrace.TwoDualizableData.RcrRES.kR141Step10 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kR141Step9 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kR141Step8 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kR141Step7 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kR141Step6 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kR141Step5 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kR141Step4 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kR141Step3 d M N P).symm ≪≫
    rcgStep120_gen_cast2_2 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kL46Step3 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kL46Step4 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kL46Step5 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kL46Step6 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kL46Step7 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kL46Step8 d M N P

set_option maxHeartbeats 4000000 in
/-- **The hex square of `rcgStep120`**: the step followed by κ(w′) equals κ(w) followed by the Bridge — 2 faces between the shared bricks, then κ(w)'s tail cancels against its inverse. -/
@[reassoc]
theorem hex_rcgStep120 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcgStep120 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kL46C d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kR141C d M N P).hom ≫ (Bridge_rcgStep120 d M N P).hom := by
  unfold Bridge_rcgStep120 Cattrace.TwoDualizableData.RcrRES.kR141C Cattrace.TwoDualizableData.RcrRES.kL46C
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
  first
    | rw [reassoc_of% rcgStep120_gen_face1]
    | rw [rcgStep120_gen_face1]
  first
    | rw [reassoc_of% rcgStep120_gen_face2]
    | rw [rcgStep120_gen_face2]


end

end RcrRES

end TwoDualizableData

end Cattrace
