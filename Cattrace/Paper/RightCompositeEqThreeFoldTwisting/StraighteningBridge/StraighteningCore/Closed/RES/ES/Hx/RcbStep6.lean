import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.ES.K.P116
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic

/-!
# rcrRES: the bridge of `rcbStep6` (plan (b′) 2026-10-31; hand J, G1)
The two κ-ends of the CAST_OPEN step `rcbStep6` (the pair `Eb`, `Ca` closed into the triangle `TStar`) differ as 1-cells (the castEnd was false: κ(w) = `kR5` sorts the open letters
separately, κ(w′) = `kR6` the fused letter as a unit). The two runs share their first 6 bricks; the Bridge is the connecting run of kit cells
through the common word after them: κ(w)'s tail `kR5Step7 … kR5Step14` read backwards, the step's own cast re-spelled at the common word
(`rcbStep6_aux_cast6`, the text of `rcbStep6`), then κ(w′)'s tail `kR6Step7 … kR6Step10`. The hex square is the far commutation of the cast past each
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
private theorem rcbStep6_aux_lift {a b c : B} (w : a ⟶ b) {p q r s : b ⟶ c} {x : p ≅ q} {y : q ≅ r} {y' : p ≅ s} {x' : s ≅ r}
    (h : x.hom ≫ y.hom = y'.hom ≫ x'.hom) :
    (whiskerLeftIso w x).hom ≫ (whiskerLeftIso w y).hom = (whiskerLeftIso w y').hom ≫ (whiskerLeftIso w x').hom := by
  simp only [whiskerLeftIso_hom, ← whiskerLeft_comp, h]

omit [SymmetricMonoidalBicategory B] in
/-- Far commutation: a Σ brick `σ` on two letters ABOVE the cast `τ` (the cast acts inside the rest). -/
private theorem rcbStep6_aux_farTop {a b c e e' : B} {f₁ : a ⟶ e} {f₂ : e ⟶ b} {g₁ : a ⟶ e'} {g₂ : e' ⟶ b} {S S' : b ⟶ c}
    (σ : f₁ ≫ f₂ ≅ g₁ ≫ g₂) (τ : S ≅ S') :
    (whiskerLeftIso f₁ (whiskerLeftIso f₂ τ)).hom ≫ ((α_ f₁ f₂ S').symm ≪≫ whiskerRightIso σ S' ≪≫ α_ g₁ g₂ S').hom =
      ((α_ f₁ f₂ S).symm ≪≫ whiskerRightIso σ S ≪≫ α_ g₁ g₂ S).hom ≫ (whiskerLeftIso g₁ (whiskerLeftIso g₂ τ)).hom := by
  have h := sigma_far_comm σ τ.hom
  simp only [Category.assoc] at h
  simpa only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] using h.symm

omit [SymmetricMonoidalBicategory B] in
/-- Far commutation: the fuse `X : a ≫ b ≅ t` (two letters into one) past a brick `ρ` BELOW it (on the rest). -/
private theorem rcbStep6_aux_farBelow {Y Z W T : B} {a : Y ⟶ Z} {b : Z ⟶ W} {t : Y ⟶ W} {S S' : W ⟶ T} (X : a ≫ b ≅ t) (ρ : S ≅ S') :
    ((α_ a b S).symm ≪≫ whiskerRightIso X S).hom ≫ (whiskerLeftIso t ρ).hom =
      (whiskerLeftIso a (whiskerLeftIso b ρ)).hom ≫ ((α_ a b S').symm ≪≫ whiskerRightIso X S').hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [← whisker_exchange, ← Category.assoc (a ◁ b ◁ ρ.hom), associator_inv_naturality_right, Category.assoc]

/-- The step's cast re-spelled at the words after the shared brick 1 (the text of `rcbStep6`, the letters inferred). -/
private noncomputable def rcbStep6_aux_cast1 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kR5Word1 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kR6Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((tlComp₁₂ d.dual (upperTriangleOpen d (d.dual ⊗ A))).symm) _)))

/-- The step's cast re-spelled at the words after the shared brick 2 (the text of `rcbStep6`, the letters inferred). -/
private noncomputable def rcbStep6_aux_cast2 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kR5Word2 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kR6Word2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((tlComp₁₂ d.dual (upperTriangleOpen d (d.dual ⊗ A))).symm) _)))

/-- The step's cast re-spelled at the words after the shared brick 3 (the text of `rcbStep6`, the letters inferred). -/
private noncomputable def rcbStep6_aux_cast3 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kR5Word3 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kR6Word3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((tlComp₁₂ d.dual (upperTriangleOpen d (d.dual ⊗ A))).symm) _)))

/-- The step's cast re-spelled at the words after the shared brick 4 (the text of `rcbStep6`, the letters inferred). -/
private noncomputable def rcbStep6_aux_cast4 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kR5Word4 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kR6Word4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((tlComp₁₂ d.dual (upperTriangleOpen d (d.dual ⊗ A))).symm) _)))

/-- The step's cast re-spelled at the words after the shared brick 5 (the text of `rcbStep6`, the letters inferred). -/
private noncomputable def rcbStep6_aux_cast5 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kR5Word5 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kR6Word5 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((tlComp₁₂ d.dual (upperTriangleOpen d (d.dual ⊗ A))).symm) _)))

/-- The step's cast re-spelled at the words after the shared brick 6 (the text of `rcbStep6`, the letters inferred). -/
private noncomputable def rcbStep6_aux_cast6 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kR5Word6 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kR6Word6 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((tlComp₁₂ d.dual (upperTriangleOpen d (d.dual ⊗ A))).symm) _)))

/-- Shared brick 1: the cast commutes past it. -/
private theorem rcbStep6_aux_far1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcbStep6 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kR6Step1 d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kR5Step1 d M N P).hom ≫ (rcbStep6_aux_cast1 d M N P).hom := by
  unfold rcbStep6 rcbStep6_aux_cast1 Cattrace.TwoDualizableData.RcrRES.kR5Step1 Cattrace.TwoDualizableData.RcrRES.kR6Step1
  exact rcbStep6_aux_farTop _ _

/-- Shared brick 2: the cast commutes past it. -/
private theorem rcbStep6_aux_far2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcbStep6_aux_cast1 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kR6Step2 d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kR5Step2 d M N P).hom ≫ (rcbStep6_aux_cast2 d M N P).hom := by
  unfold rcbStep6_aux_cast1 rcbStep6_aux_cast2 Cattrace.TwoDualizableData.RcrRES.kR5Step2 Cattrace.TwoDualizableData.RcrRES.kR6Step2
  exact rcbStep6_aux_lift _ (rcbStep6_aux_lift _ (rcbStep6_aux_farBelow _ _))

/-- Shared brick 3: the cast commutes past it. -/
private theorem rcbStep6_aux_far3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcbStep6_aux_cast2 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kR6Step3 d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kR5Step3 d M N P).hom ≫ (rcbStep6_aux_cast3 d M N P).hom := by
  unfold rcbStep6_aux_cast2 rcbStep6_aux_cast3 Cattrace.TwoDualizableData.RcrRES.kR5Step3 Cattrace.TwoDualizableData.RcrRES.kR6Step3
  exact rcbStep6_aux_lift _ (rcbStep6_aux_lift _ (rcbStep6_aux_farBelow _ _))

/-- Shared brick 4: the cast commutes past it. -/
private theorem rcbStep6_aux_far4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcbStep6_aux_cast3 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kR6Step4 d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kR5Step4 d M N P).hom ≫ (rcbStep6_aux_cast4 d M N P).hom := by
  unfold rcbStep6_aux_cast3 rcbStep6_aux_cast4 Cattrace.TwoDualizableData.RcrRES.kR5Step4 Cattrace.TwoDualizableData.RcrRES.kR6Step4
  exact rcbStep6_aux_lift _ (rcbStep6_aux_lift _ (rcbStep6_aux_farBelow _ _))

/-- Shared brick 5: the cast commutes past it. -/
private theorem rcbStep6_aux_far5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcbStep6_aux_cast4 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kR6Step5 d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kR5Step5 d M N P).hom ≫ (rcbStep6_aux_cast5 d M N P).hom := by
  unfold rcbStep6_aux_cast4 rcbStep6_aux_cast5 Cattrace.TwoDualizableData.RcrRES.kR5Step5 Cattrace.TwoDualizableData.RcrRES.kR6Step5
  exact rcbStep6_aux_lift _ (rcbStep6_aux_lift _ (rcbStep6_aux_farBelow _ _))

/-- Shared brick 6: the cast commutes past it. -/
private theorem rcbStep6_aux_far6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcbStep6_aux_cast5 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kR6Step6 d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kR5Step6 d M N P).hom ≫ (rcbStep6_aux_cast6 d M N P).hom := by
  unfold rcbStep6_aux_cast5 rcbStep6_aux_cast6 Cattrace.TwoDualizableData.RcrRES.kR5Step6 Cattrace.TwoDualizableData.RcrRES.kR6Step6
  exact rcbStep6_aux_lift _ (rcbStep6_aux_lift _ (rcbStep6_aux_farBelow _ _))

/-- **Bridge of `rcbStep6`**: κ(w)'s end word ≅ κ(w′)'s end word — κ(w)'s tail `kR5Step7 … kR5Step14` read backwards, the step's cast at
the common word, κ(w′)'s tail `kR6Step7 … kR6Step10` (all kit cells of the κ-runs; no new cast, no new Σ). -/
noncomputable def Bridge_rcbStep6 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kR5Word14 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kR6Word10 d M N P :=
  (Cattrace.TwoDualizableData.RcrRES.kR5Step7 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kR5Step8 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kR5Step9 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kR5Step10 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kR5Step11 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kR5Step12 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kR5Step13 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kR5Step14 d M N P).symm ≪≫ rcbStep6_aux_cast6 d M N P ≪≫ (Cattrace.TwoDualizableData.RcrRES.kR6Step7 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kR6Step8 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kR6Step9 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kR6Step10 d M N P)

/-- **The hex square of `rcbStep6`**: the step followed by κ(w′) equals κ(w) followed by the Bridge — the 6 far commutations of the cast past the
shared bricks, then κ(w)'s tail cancels against its inverse in the Bridge. -/
@[reassoc]
theorem hex_rcbStep6 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcbStep6 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kR6C d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kR5C d M N P).hom ≫ (Bridge_rcbStep6 d M N P).hom := by
  unfold Bridge_rcbStep6 Cattrace.TwoDualizableData.RcrRES.kR5C Cattrace.TwoDualizableData.RcrRES.kR6C
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% rcbStep6_aux_far1, reassoc_of% rcbStep6_aux_far2, reassoc_of% rcbStep6_aux_far3, reassoc_of% rcbStep6_aux_far4, reassoc_of% rcbStep6_aux_far5, reassoc_of% rcbStep6_aux_far6]



end

end RcrRES

end TwoDualizableData

end Cattrace
