import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.ES.K.P116
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic

/-!
# rcrRES: the bridge of `rcl4PStep1` (plan (b′) 2026-10-31; G2 hand a563, by G1 hand J's generator `gen_hx.py` 52b8182d)
The two κ-ends of the CAST_OPEN step `rcl4PStep1` (the pair `Eb`, `Ca` closed into the triangle `TStar`) differ as 1-cells (the castEnd was false: κ(w) = `kL3` sorts the open letters
separately, κ(w′) = `kL4` the fused letter as a unit). The two runs share their first 1 bricks; the Bridge is the connecting run of kit cells
through the common word after them: κ(w)'s tail `kL3Step2 … kL3Step15` read backwards, the step's own cast re-spelled at the common word
(`rcl4PStep1_aux_cast1`, the text of `rcl4PStep1`), then κ(w′)'s tail `kL4Step2 … kL4Step11`. The hex square is the far commutation of the cast past each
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
private theorem rcl4PStep1_aux_lift {a b c : B} (w : a ⟶ b) {p q r s : b ⟶ c} {x : p ≅ q} {y : q ≅ r} {y' : p ≅ s} {x' : s ≅ r}
    (h : x.hom ≫ y.hom = y'.hom ≫ x'.hom) :
    (whiskerLeftIso w x).hom ≫ (whiskerLeftIso w y).hom = (whiskerLeftIso w y').hom ≫ (whiskerLeftIso w x').hom := by
  simp only [whiskerLeftIso_hom, ← whiskerLeft_comp, h]

omit [SymmetricMonoidalBicategory B] in
/-- Far commutation: a Σ brick `σ` on two letters ABOVE the cast `τ` (the cast acts inside the rest). -/
private theorem rcl4PStep1_aux_farTop {a b c e e' : B} {f₁ : a ⟶ e} {f₂ : e ⟶ b} {g₁ : a ⟶ e'} {g₂ : e' ⟶ b} {S S' : b ⟶ c}
    (σ : f₁ ≫ f₂ ≅ g₁ ≫ g₂) (τ : S ≅ S') :
    (whiskerLeftIso f₁ (whiskerLeftIso f₂ τ)).hom ≫ ((α_ f₁ f₂ S').symm ≪≫ whiskerRightIso σ S' ≪≫ α_ g₁ g₂ S').hom =
      ((α_ f₁ f₂ S).symm ≪≫ whiskerRightIso σ S ≪≫ α_ g₁ g₂ S).hom ≫ (whiskerLeftIso g₁ (whiskerLeftIso g₂ τ)).hom := by
  have h := sigma_far_comm σ τ.hom
  simp only [Category.assoc] at h
  simpa only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] using h.symm

omit [SymmetricMonoidalBicategory B] in
/-- Far commutation: the fuse `X : a ≫ b ≅ t` (two letters into one) past a brick `ρ` BELOW it (on the rest). -/
private theorem rcl4PStep1_aux_farBelow {Y Z W T : B} {a : Y ⟶ Z} {b : Z ⟶ W} {t : Y ⟶ W} {S S' : W ⟶ T} (X : a ≫ b ≅ t) (ρ : S ≅ S') :
    ((α_ a b S).symm ≪≫ whiskerRightIso X S).hom ≫ (whiskerLeftIso t ρ).hom =
      (whiskerLeftIso a (whiskerLeftIso b ρ)).hom ≫ ((α_ a b S').symm ≪≫ whiskerRightIso X S').hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [← whisker_exchange, ← Category.assoc (a ◁ b ◁ ρ.hom), associator_inv_naturality_right, Category.assoc]

/-- The step's cast re-spelled at the words after the shared brick 1 (the text of `rcl4PStep1`, the letters inferred). -/
private noncomputable def rcl4PStep1_aux_cast1 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kL3Word1 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kL4Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((tlComp₁₂ d.dual (upperTriangleOpen d (d.dual ⊗ A))).symm) _))))

/-- Shared brick 1: the cast commutes past it. -/
private theorem rcl4PStep1_aux_far1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl4PStep1 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kL4Step1 d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kL3Step1 d M N P).hom ≫ (rcl4PStep1_aux_cast1 d M N P).hom := by
  unfold rcl4PStep1 rcl4PStep1_aux_cast1 Cattrace.TwoDualizableData.RcrRES.kL3Step1 Cattrace.TwoDualizableData.RcrRES.kL4Step1
  exact rcl4PStep1_aux_farTop _ _

/-- **Bridge of `rcl4PStep1`**: κ(w)'s end word ≅ κ(w′)'s end word — κ(w)'s tail `kL3Step2 … kL3Step15` read backwards, the step's cast at
the common word, κ(w′)'s tail `kL4Step2 … kL4Step11` (all kit cells of the κ-runs; no new cast, no new Σ). -/
noncomputable def Bridge_rcl4PStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kL3Word15 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kL4Word11 d M N P :=
  (Cattrace.TwoDualizableData.RcrRES.kL3Step2 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL3Step3 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL3Step4 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL3Step5 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL3Step6 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL3Step7 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL3Step8 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL3Step9 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL3Step10 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL3Step11 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL3Step12 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL3Step13 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL3Step14 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL3Step15 d M N P).symm ≪≫ rcl4PStep1_aux_cast1 d M N P ≪≫ (Cattrace.TwoDualizableData.RcrRES.kL4Step2 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL4Step3 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL4Step4 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL4Step5 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL4Step6 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL4Step7 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL4Step8 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL4Step9 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL4Step10 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL4Step11 d M N P)

/-- **The hex square of `rcl4PStep1`**: the step followed by κ(w′) equals κ(w) followed by the Bridge — the 1 far commutations of the cast past the
shared bricks, then κ(w)'s tail cancels against its inverse in the Bridge. -/
@[reassoc]
theorem hex_rcl4PStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcl4PStep1 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kL4C d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kL3C d M N P).hom ≫ (Bridge_rcl4PStep1 d M N P).hom := by
  unfold Bridge_rcl4PStep1 Cattrace.TwoDualizableData.RcrRES.kL3C Cattrace.TwoDualizableData.RcrRES.kL4C
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% rcl4PStep1_aux_far1]



end

end RcrRES

end TwoDualizableData

end Cattrace
