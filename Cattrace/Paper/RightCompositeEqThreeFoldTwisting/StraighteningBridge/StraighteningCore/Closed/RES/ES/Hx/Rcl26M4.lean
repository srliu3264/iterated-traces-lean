import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.ES.K.P116
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R26
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic

/-!
# rcrRES: the bridge of `rcl26M4` (plan (b′) 2026-10-31; generator of hand J, G1 — run by hand a4ed, G2)
The two κ-ends of the CAST_OPEN step `rcl26M4` (the pair `Ey`, `C2` closed into the triangle `Tstar`) differ as 1-cells (the castEnd was false: κ(w) = `kL43` sorts the open letters
separately, κ(w′) = `kL44` the fused letter as a unit). The two runs share their first 3 bricks; the Bridge is the connecting run of kit cells
through the common word after them: κ(w)'s tail `kL43Step4 … kL43Step15` read backwards, the step's own cast re-spelled at the common word
(`rcl26M4_aux_cast3`, the text of `rcl26M4`), then κ(w′)'s tail `kL44Step4 … kL44Step11`. The hex square is the far commutation of the cast past each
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
private theorem rcl26M4_aux_lift {a b c : B} (w : a ⟶ b) {p q r s : b ⟶ c} {x : p ≅ q} {y : q ≅ r} {y' : p ≅ s} {x' : s ≅ r}
    (h : x.hom ≫ y.hom = y'.hom ≫ x'.hom) :
    (whiskerLeftIso w x).hom ≫ (whiskerLeftIso w y).hom = (whiskerLeftIso w y').hom ≫ (whiskerLeftIso w x').hom := by
  simp only [whiskerLeftIso_hom, ← whiskerLeft_comp, h]

omit [SymmetricMonoidalBicategory B] in
/-- Far commutation: a Σ brick `σ` on two letters ABOVE the cast `τ` (the cast acts inside the rest). -/
private theorem rcl26M4_aux_farTop {a b c e e' : B} {f₁ : a ⟶ e} {f₂ : e ⟶ b} {g₁ : a ⟶ e'} {g₂ : e' ⟶ b} {S S' : b ⟶ c}
    (σ : f₁ ≫ f₂ ≅ g₁ ≫ g₂) (τ : S ≅ S') :
    (whiskerLeftIso f₁ (whiskerLeftIso f₂ τ)).hom ≫ ((α_ f₁ f₂ S').symm ≪≫ whiskerRightIso σ S' ≪≫ α_ g₁ g₂ S').hom =
      ((α_ f₁ f₂ S).symm ≪≫ whiskerRightIso σ S ≪≫ α_ g₁ g₂ S).hom ≫ (whiskerLeftIso g₁ (whiskerLeftIso g₂ τ)).hom := by
  have h := sigma_far_comm σ τ.hom
  simp only [Category.assoc] at h
  simpa only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] using h.symm

omit [SymmetricMonoidalBicategory B] in
/-- Far commutation: the fuse `X : a ≫ b ≅ t` (two letters into one) past a brick `ρ` BELOW it (on the rest). -/
private theorem rcl26M4_aux_farBelow {Y Z W T : B} {a : Y ⟶ Z} {b : Z ⟶ W} {t : Y ⟶ W} {S S' : W ⟶ T} (X : a ≫ b ≅ t) (ρ : S ≅ S') :
    ((α_ a b S).symm ≪≫ whiskerRightIso X S).hom ≫ (whiskerLeftIso t ρ).hom =
      (whiskerLeftIso a (whiskerLeftIso b ρ)).hom ≫ ((α_ a b S').symm ≪≫ whiskerRightIso X S').hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [← whisker_exchange, ← Category.assoc (a ◁ b ◁ ρ.hom), associator_inv_naturality_right, Category.assoc]

/-- The step's cast re-spelled at the words after the shared brick 1 (the text of `rcl26M4`, the letters inferred). -/
private noncomputable def rcl26M4_aux_cast1 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kL43Word1 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kL44Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((tlComp₁₂ d.dual ((α_ _ _ _ ≪≫ α_ _ _ _ : d.TStar ≅ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))).symm) _)))

/-- The step's cast re-spelled at the words after the shared brick 2 (the text of `rcl26M4`, the letters inferred). -/
private noncomputable def rcl26M4_aux_cast2 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kL43Word2 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kL44Word2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((tlComp₁₂ d.dual ((α_ _ _ _ ≪≫ α_ _ _ _ : d.TStar ≅ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))).symm) _)))

/-- The step's cast re-spelled at the words after the shared brick 3 (the text of `rcl26M4`, the letters inferred). -/
private noncomputable def rcl26M4_aux_cast3 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kL43Word3 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kL44Word3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((tlComp₁₂ d.dual ((α_ _ _ _ ≪≫ α_ _ _ _ : d.TStar ≅ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))).symm) _)))

/-- Shared brick 1: the cast commutes past it. -/
private theorem rcl26M4_aux_far1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl26M4 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kL44Step1 d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kL43Step1 d M N P).hom ≫ (rcl26M4_aux_cast1 d M N P).hom := by
  unfold rcl26M4 rcl26M4_aux_cast1 Cattrace.TwoDualizableData.RcrRES.kL43Step1 Cattrace.TwoDualizableData.RcrRES.kL44Step1
  exact rcl26M4_aux_lift _ (rcl26M4_aux_lift _ (rcl26M4_aux_farBelow _ _))

/-- Shared brick 2: the cast commutes past it. -/
private theorem rcl26M4_aux_far2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl26M4_aux_cast1 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kL44Step2 d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kL43Step2 d M N P).hom ≫ (rcl26M4_aux_cast2 d M N P).hom := by
  unfold rcl26M4_aux_cast1 rcl26M4_aux_cast2 Cattrace.TwoDualizableData.RcrRES.kL43Step2 Cattrace.TwoDualizableData.RcrRES.kL44Step2
  exact rcl26M4_aux_lift _ (rcl26M4_aux_lift _ (rcl26M4_aux_farBelow _ _))

/-- Shared brick 3: the cast commutes past it. -/
private theorem rcl26M4_aux_far3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl26M4_aux_cast2 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kL44Step3 d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kL43Step3 d M N P).hom ≫ (rcl26M4_aux_cast3 d M N P).hom := by
  unfold rcl26M4_aux_cast2 rcl26M4_aux_cast3 Cattrace.TwoDualizableData.RcrRES.kL43Step3 Cattrace.TwoDualizableData.RcrRES.kL44Step3
  exact rcl26M4_aux_lift _ (rcl26M4_aux_lift _ (rcl26M4_aux_farBelow _ _))

/-- **Bridge of `rcl26M4`**: κ(w)'s end word ≅ κ(w′)'s end word — κ(w)'s tail `kL43Step4 … kL43Step15` read backwards, the step's cast at
the common word, κ(w′)'s tail `kL44Step4 … kL44Step11` (all kit cells of the κ-runs; no new cast, no new Σ). -/
noncomputable def Bridge_rcl26M4 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kL43Word15 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kL44Word11 d M N P :=
  (Cattrace.TwoDualizableData.RcrRES.kL43Step4 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL43Step5 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL43Step6 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL43Step7 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL43Step8 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL43Step9 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL43Step10 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL43Step11 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL43Step12 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL43Step13 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL43Step14 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL43Step15 d M N P).symm ≪≫ rcl26M4_aux_cast3 d M N P ≪≫ (Cattrace.TwoDualizableData.RcrRES.kL44Step4 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL44Step5 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL44Step6 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL44Step7 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL44Step8 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL44Step9 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL44Step10 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL44Step11 d M N P)

/-- **The hex square of `rcl26M4`**: the step followed by κ(w′) equals κ(w) followed by the Bridge — the 3 far commutations of the cast past the
shared bricks, then κ(w)'s tail cancels against its inverse in the Bridge. -/
@[reassoc]
theorem hex_rcl26M4 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcl26M4 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kL44C d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kL43C d M N P).hom ≫ (Bridge_rcl26M4 d M N P).hom := by
  unfold Bridge_rcl26M4 Cattrace.TwoDualizableData.RcrRES.kL43C Cattrace.TwoDualizableData.RcrRES.kL44C
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% rcl26M4_aux_far1, reassoc_of% rcl26M4_aux_far2, reassoc_of% rcl26M4_aux_far3]



end

end RcrRES

end TwoDualizableData

end Cattrace
