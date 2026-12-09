import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.ES.K.P116
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic

/-!
# rcrRES: the bridge of `rcbStep8` (plan (b′) 2026-10-31; hand J, G1)
The two κ-ends of the CAST_OPEN step `rcbStep8` (the triangle `TStar` unfolded into `Eb`, `Ca` below the rest) differ as 1-cells (the castEnd was false: κ(w) = `kR7` sorts the open letters
separately, κ(w′) = `kR8` the fused letter as a unit). The two runs share their first 1 bricks; the Bridge is the connecting run of kit cells
through the common word after them: κ(w)'s tail `kR7Step2 … kR7Step11` read backwards, the step's own cast re-spelled at the common word
(`rcbStep8_aux_cast1`, the text of `rcbStep8`), then κ(w′)'s tail `kR8Step2 … kR8Step14`. The hex square is the far commutation of the cast past each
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
private theorem rcbStep8_aux_lift {a b c : B} (w : a ⟶ b) {p q r s : b ⟶ c} {x : p ≅ q} {y : q ≅ r} {y' : p ≅ s} {x' : s ≅ r}
    (h : x.hom ≫ y.hom = y'.hom ≫ x'.hom) :
    (whiskerLeftIso w x).hom ≫ (whiskerLeftIso w y).hom = (whiskerLeftIso w y').hom ≫ (whiskerLeftIso w x').hom := by
  simp only [whiskerLeftIso_hom, ← whiskerLeft_comp, h]

omit [SymmetricMonoidalBicategory B] in
/-- Far commutation: a Σ brick `σ` on two letters ABOVE the cast `τ` (the cast acts inside the rest). -/
private theorem rcbStep8_aux_farTop {a b c e e' : B} {f₁ : a ⟶ e} {f₂ : e ⟶ b} {g₁ : a ⟶ e'} {g₂ : e' ⟶ b} {S S' : b ⟶ c}
    (σ : f₁ ≫ f₂ ≅ g₁ ≫ g₂) (τ : S ≅ S') :
    (whiskerLeftIso f₁ (whiskerLeftIso f₂ τ)).hom ≫ ((α_ f₁ f₂ S').symm ≪≫ whiskerRightIso σ S' ≪≫ α_ g₁ g₂ S').hom =
      ((α_ f₁ f₂ S).symm ≪≫ whiskerRightIso σ S ≪≫ α_ g₁ g₂ S).hom ≫ (whiskerLeftIso g₁ (whiskerLeftIso g₂ τ)).hom := by
  have h := sigma_far_comm σ τ.hom
  simp only [Category.assoc] at h
  simpa only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] using h.symm

omit [SymmetricMonoidalBicategory B] in
/-- Far commutation: the opening `X : t ≅ a ≫ b` (one letter into two) past a brick `ρ` BELOW it (on the rest). -/
private theorem rcbStep8_aux_farBelow {Y Z W T : B} {a : Y ⟶ Z} {b : Z ⟶ W} {t : Y ⟶ W} {S S' : W ⟶ T} (X : t ≅ a ≫ b) (ρ : S ≅ S') :
    (whiskerRightIso X S ≪≫ α_ a b S).hom ≫ (whiskerLeftIso a (whiskerLeftIso b ρ)).hom =
      (whiskerLeftIso t ρ).hom ≫ (whiskerRightIso X S' ≪≫ α_ a b S').hom := by
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [← associator_naturality_right, ← Category.assoc (X.hom ▷ S), ← whisker_exchange, Category.assoc]

/-- The step's cast re-spelled at the words after the shared brick 1 (the text of `rcbStep8`, the letters inferred). -/
private noncomputable def rcbStep8_aux_cast1 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kR7Word1 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kR8Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (upperTriangleOpen d (d.dual ⊗ (d.dual ⊗ A))) _ ≪≫ α_ _ _ _))))

/-- Shared brick 1: the cast commutes past it. -/
private theorem rcbStep8_aux_far1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcbStep8 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kR8Step1 d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kR7Step1 d M N P).hom ≫ (rcbStep8_aux_cast1 d M N P).hom := by
  unfold rcbStep8 rcbStep8_aux_cast1 Cattrace.TwoDualizableData.RcrRES.kR7Step1 Cattrace.TwoDualizableData.RcrRES.kR8Step1
  exact rcbStep8_aux_farTop _ _

/-- **Bridge of `rcbStep8`**: κ(w)'s end word ≅ κ(w′)'s end word — κ(w)'s tail `kR7Step2 … kR7Step11` read backwards, the step's cast at
the common word, κ(w′)'s tail `kR8Step2 … kR8Step14` (all kit cells of the κ-runs; no new cast, no new Σ). -/
noncomputable def Bridge_rcbStep8 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kR7Word11 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kR8Word14 d M N P :=
  (Cattrace.TwoDualizableData.RcrRES.kR7Step2 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kR7Step3 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kR7Step4 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kR7Step5 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kR7Step6 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kR7Step7 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kR7Step8 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kR7Step9 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kR7Step10 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kR7Step11 d M N P).symm ≪≫ rcbStep8_aux_cast1 d M N P ≪≫ (Cattrace.TwoDualizableData.RcrRES.kR8Step2 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kR8Step3 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kR8Step4 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kR8Step5 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kR8Step6 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kR8Step7 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kR8Step8 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kR8Step9 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kR8Step10 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kR8Step11 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kR8Step12 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kR8Step13 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kR8Step14 d M N P)

/-- **The hex square of `rcbStep8`**: the step followed by κ(w′) equals κ(w) followed by the Bridge — the 1 far commutations of the cast past the
shared bricks, then κ(w)'s tail cancels against its inverse in the Bridge. -/
@[reassoc]
theorem hex_rcbStep8 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcbStep8 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kR8C d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kR7C d M N P).hom ≫ (Bridge_rcbStep8 d M N P).hom := by
  unfold Bridge_rcbStep8 Cattrace.TwoDualizableData.RcrRES.kR7C Cattrace.TwoDualizableData.RcrRES.kR8C
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% rcbStep8_aux_far1]



end

end RcrRES

end TwoDualizableData

end Cattrace
