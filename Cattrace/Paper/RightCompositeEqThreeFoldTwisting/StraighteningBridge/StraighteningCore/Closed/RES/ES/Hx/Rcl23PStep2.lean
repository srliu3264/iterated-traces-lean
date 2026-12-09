import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.ES.K.P116
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R23
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic

/-!
# rcrRES: the bridge of `rcl23PStep2` (plan (b′) 2026-10-31; generator of hand J, G1 — run by hand a4ed, G2)
The two κ-ends of the CAST_OPEN step `rcl23PStep2` (the pair `Cc`, `Ed` closed into the triangle `Tn`) differ as 1-cells (the castEnd was false: κ(w) = `kL35` sorts the open letters
separately, κ(w′) = `kL36` the fused letter as a unit). The two runs share their first 3 bricks; the Bridge is the connecting run of kit cells
through the common word after them: κ(w)'s tail `kL35Step4 … kL35Step11` read backwards, the step's own cast re-spelled at the common word
(`rcl23PStep2_aux_cast3`, the text of `rcl23PStep2`), then κ(w′)'s tail `kL36Step4 … kL36Step5`. The hex square is the far commutation of the cast past each
shared brick (`whisker_exchange`; `sigma_far_comm` where the brick is above the cast) and the cancellation of κ(w)'s tail against its inverse.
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
/-- Lifting a commutation of two cells through a common `whiskerLeft` layer. -/
private theorem rcl23PStep2_aux_lift {a b c : B} (w : a ⟶ b) {p q r s : b ⟶ c} {x : p ≅ q} {y : q ≅ r} {y' : p ≅ s} {x' : s ≅ r}
    (h : x.hom ≫ y.hom = y'.hom ≫ x'.hom) :
    (whiskerLeftIso w x).hom ≫ (whiskerLeftIso w y).hom = (whiskerLeftIso w y').hom ≫ (whiskerLeftIso w x').hom := by
  simp only [whiskerLeftIso_hom, ← whiskerLeft_comp, h]

omit [SymmetricMonoidalBicategory B] in
/-- Far commutation: a Σ brick `σ` on two letters ABOVE the cast `τ` (the cast acts inside the rest). -/
private theorem rcl23PStep2_aux_farTop {a b c e e' : B} {f₁ : a ⟶ e} {f₂ : e ⟶ b} {g₁ : a ⟶ e'} {g₂ : e' ⟶ b} {S S' : b ⟶ c}
    (σ : f₁ ≫ f₂ ≅ g₁ ≫ g₂) (τ : S ≅ S') :
    (whiskerLeftIso f₁ (whiskerLeftIso f₂ τ)).hom ≫ ((α_ f₁ f₂ S').symm ≪≫ whiskerRightIso σ S' ≪≫ α_ g₁ g₂ S').hom =
      ((α_ f₁ f₂ S).symm ≪≫ whiskerRightIso σ S ≪≫ α_ g₁ g₂ S).hom ≫ (whiskerLeftIso g₁ (whiskerLeftIso g₂ τ)).hom := by
  have h := sigma_far_comm σ τ.hom
  simp only [Category.assoc] at h
  simpa only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] using h.symm

omit [SymmetricMonoidalBicategory B] in
/-- Far commutation: the fuse `X : a ≫ b ≅ t` (two letters into one) past a brick `ρ` BELOW it (on the rest). -/
private theorem rcl23PStep2_aux_farBelow {Y Z W T : B} {a : Y ⟶ Z} {b : Z ⟶ W} {t : Y ⟶ W} {S S' : W ⟶ T} (X : a ≫ b ≅ t) (ρ : S ≅ S') :
    ((α_ a b S).symm ≪≫ whiskerRightIso X S).hom ≫ (whiskerLeftIso t ρ).hom =
      (whiskerLeftIso a (whiskerLeftIso b ρ)).hom ≫ ((α_ a b S').symm ≪≫ whiskerRightIso X S').hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [← whisker_exchange, ← Category.assoc (a ◁ b ◁ ρ.hom), associator_inv_naturality_right, Category.assoc]

/-- The step's cast re-spelled at the words after the shared brick 1 (the text of `rcl23PStep2`, the letters inferred). -/
private noncomputable def rcl23PStep2_aux_cast1 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kL35Word1 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kL36Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual ((whiskerLeftIso (lunitInv A) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm : d.T ≅ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A) ≫ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))))).symm) _))))))

/-- The step's cast re-spelled at the words after the shared brick 2 (the text of `rcl23PStep2`, the letters inferred). -/
private noncomputable def rcl23PStep2_aux_cast2 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kL35Word2 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kL36Word2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual ((whiskerLeftIso (lunitInv A) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm : d.T ≅ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A) ≫ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))))).symm) _))))))

/-- The step's cast re-spelled at the words after the shared brick 3 (the text of `rcl23PStep2`, the letters inferred). -/
private noncomputable def rcl23PStep2_aux_cast3 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kL35Word3 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kL36Word3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual ((whiskerLeftIso (lunitInv A) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm : d.T ≅ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A) ≫ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))))).symm) _))))))

/-- Shared brick 1: the cast commutes past it. -/
private theorem rcl23PStep2_aux_far1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl23PStep2 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kL36Step1 d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kL35Step1 d M N P).hom ≫ (rcl23PStep2_aux_cast1 d M N P).hom := by
  unfold rcl23PStep2 rcl23PStep2_aux_cast1 Cattrace.TwoDualizableData.RcrRES.kL35Step1 Cattrace.TwoDualizableData.RcrRES.kL36Step1
  exact rcl23PStep2_aux_farTop _ _

/-- Shared brick 2: the cast commutes past it. -/
private theorem rcl23PStep2_aux_far2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl23PStep2_aux_cast1 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kL36Step2 d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kL35Step2 d M N P).hom ≫ (rcl23PStep2_aux_cast2 d M N P).hom := by
  unfold rcl23PStep2_aux_cast1 rcl23PStep2_aux_cast2 Cattrace.TwoDualizableData.RcrRES.kL35Step2 Cattrace.TwoDualizableData.RcrRES.kL36Step2
  exact rcl23PStep2_aux_lift _ (rcl23PStep2_aux_lift _ (rcl23PStep2_aux_lift _ (rcl23PStep2_aux_lift _ (rcl23PStep2_aux_lift _ (rcl23PStep2_aux_farBelow _ _)))))

/-- Shared brick 3: the cast commutes past it. -/
private theorem rcl23PStep2_aux_far3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl23PStep2_aux_cast2 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kL36Step3 d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kL35Step3 d M N P).hom ≫ (rcl23PStep2_aux_cast3 d M N P).hom := by
  unfold rcl23PStep2_aux_cast2 rcl23PStep2_aux_cast3 Cattrace.TwoDualizableData.RcrRES.kL35Step3 Cattrace.TwoDualizableData.RcrRES.kL36Step3
  exact rcl23PStep2_aux_lift _ (rcl23PStep2_aux_lift _ (rcl23PStep2_aux_lift _ (rcl23PStep2_aux_lift _ (rcl23PStep2_aux_lift _ (rcl23PStep2_aux_farBelow _ _)))))

/-- **Bridge of `rcl23PStep2`**: κ(w)'s end word ≅ κ(w′)'s end word — κ(w)'s tail `kL35Step4 … kL35Step11` read backwards, the step's cast at
the common word, κ(w′)'s tail `kL36Step4 … kL36Step5` (all kit cells of the κ-runs; no new cast, no new Σ). -/
noncomputable def Bridge_rcl23PStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kL35Word11 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kL36Word5 d M N P :=
  (Cattrace.TwoDualizableData.RcrRES.kL35Step4 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL35Step5 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL35Step6 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL35Step7 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL35Step8 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL35Step9 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL35Step10 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL35Step11 d M N P).symm ≪≫ rcl23PStep2_aux_cast3 d M N P ≪≫ (Cattrace.TwoDualizableData.RcrRES.kL36Step4 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL36Step5 d M N P)

/-- **The hex square of `rcl23PStep2`**: the step followed by κ(w′) equals κ(w) followed by the Bridge — the 3 far commutations of the cast past the
shared bricks, then κ(w)'s tail cancels against its inverse in the Bridge. -/
@[reassoc]
theorem hex_rcl23PStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcl23PStep2 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kL36C d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kL35C d M N P).hom ≫ (Bridge_rcl23PStep2 d M N P).hom := by
  unfold Bridge_rcl23PStep2 Cattrace.TwoDualizableData.RcrRES.kL35C Cattrace.TwoDualizableData.RcrRES.kL36C
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% rcl23PStep2_aux_far1, reassoc_of% rcl23PStep2_aux_far2, reassoc_of% rcl23PStep2_aux_far3]



end

end RcrRES

end TwoDualizableData

end Cattrace
