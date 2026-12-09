import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.ES.K.P116
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic

/-!
# rcrRES: the bridge of `rcl4PStep6` (plan (b′) 2026-10-31; G2 hand a563, by G1 hand J's generator `gen_hx.py` 52b8182d)
The two κ-ends of the CAST_OPEN step `rcl4PStep6` (the triangle `TStar` opened into `Eb`, `Ca`) differ as 1-cells (the castEnd was false: κ(w) = `kL8` sorts the open letters
separately, κ(w′) = `kL9` the fused letter as a unit). The two runs share their first 7 bricks; the Bridge is the connecting run of kit cells
through the common word after them: κ(w)'s tail `kL8Step8 … kL8Step8` read backwards, the step's own cast re-spelled at the common word
(`rcl4PStep6_aux_cast7`, the text of `rcl4PStep6`), then κ(w′)'s tail `kL9Step8 … kL9Step12`. The hex square is the far commutation of the cast past each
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
private theorem rcl4PStep6_aux_lift {a b c : B} (w : a ⟶ b) {p q r s : b ⟶ c} {x : p ≅ q} {y : q ≅ r} {y' : p ≅ s} {x' : s ≅ r}
    (h : x.hom ≫ y.hom = y'.hom ≫ x'.hom) :
    (whiskerLeftIso w x).hom ≫ (whiskerLeftIso w y).hom = (whiskerLeftIso w y').hom ≫ (whiskerLeftIso w x').hom := by
  simp only [whiskerLeftIso_hom, ← whiskerLeft_comp, h]

omit [SymmetricMonoidalBicategory B] in
/-- Far commutation: a Σ brick `σ` on two letters ABOVE the cast `τ` (the cast acts inside the rest). -/
private theorem rcl4PStep6_aux_farTop {a b c e e' : B} {f₁ : a ⟶ e} {f₂ : e ⟶ b} {g₁ : a ⟶ e'} {g₂ : e' ⟶ b} {S S' : b ⟶ c}
    (σ : f₁ ≫ f₂ ≅ g₁ ≫ g₂) (τ : S ≅ S') :
    (whiskerLeftIso f₁ (whiskerLeftIso f₂ τ)).hom ≫ ((α_ f₁ f₂ S').symm ≪≫ whiskerRightIso σ S' ≪≫ α_ g₁ g₂ S').hom =
      ((α_ f₁ f₂ S).symm ≪≫ whiskerRightIso σ S ≪≫ α_ g₁ g₂ S).hom ≫ (whiskerLeftIso g₁ (whiskerLeftIso g₂ τ)).hom := by
  have h := sigma_far_comm σ τ.hom
  simp only [Category.assoc] at h
  simpa only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] using h.symm

omit [SymmetricMonoidalBicategory B] in
/-- Far commutation: the opening `X : t ≅ a ≫ b` (one letter into two) past a brick `ρ` BELOW it (on the rest). -/
private theorem rcl4PStep6_aux_farBelow {Y Z W T : B} {a : Y ⟶ Z} {b : Z ⟶ W} {t : Y ⟶ W} {S S' : W ⟶ T} (X : t ≅ a ≫ b) (ρ : S ≅ S') :
    (whiskerRightIso X S ≪≫ α_ a b S).hom ≫ (whiskerLeftIso a (whiskerLeftIso b ρ)).hom =
      (whiskerLeftIso t ρ).hom ≫ (whiskerRightIso X S' ≪≫ α_ a b S').hom := by
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [← associator_naturality_right, ← Category.assoc (X.hom ▷ S), ← whisker_exchange, Category.assoc]

/-- The step's cast re-spelled at the words after the shared brick 1 (the text of `rcl4PStep6`, the letters inferred). -/
private noncomputable def rcl4PStep6_aux_cast1 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kL8Word1 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kL9Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual ((α_ _ _ _ ≪≫ α_ _ _ _ : d.TStar ≅ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))))) _ ≪≫ α_ _ _ _)))

/-- The step's cast re-spelled at the words after the shared brick 2 (the text of `rcl4PStep6`, the letters inferred). -/
private noncomputable def rcl4PStep6_aux_cast2 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kL8Word2 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kL9Word2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual ((α_ _ _ _ ≪≫ α_ _ _ _ : d.TStar ≅ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))))) _ ≪≫ α_ _ _ _)))

/-- The step's cast re-spelled at the words after the shared brick 3 (the text of `rcl4PStep6`, the letters inferred). -/
private noncomputable def rcl4PStep6_aux_cast3 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kL8Word3 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kL9Word3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual ((α_ _ _ _ ≪≫ α_ _ _ _ : d.TStar ≅ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))))) _ ≪≫ α_ _ _ _)))

/-- The step's cast re-spelled at the words after the shared brick 4 (the text of `rcl4PStep6`, the letters inferred). -/
private noncomputable def rcl4PStep6_aux_cast4 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kL8Word4 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kL9Word4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual ((α_ _ _ _ ≪≫ α_ _ _ _ : d.TStar ≅ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))))) _ ≪≫ α_ _ _ _)))

/-- The step's cast re-spelled at the words after the shared brick 5 (the text of `rcl4PStep6`, the letters inferred). -/
private noncomputable def rcl4PStep6_aux_cast5 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kL8Word5 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kL9Word5 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual ((α_ _ _ _ ≪≫ α_ _ _ _ : d.TStar ≅ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))))) _ ≪≫ α_ _ _ _)))

/-- The step's cast re-spelled at the words after the shared brick 6 (the text of `rcl4PStep6`, the letters inferred). -/
private noncomputable def rcl4PStep6_aux_cast6 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kL8Word6 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kL9Word6 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual ((α_ _ _ _ ≪≫ α_ _ _ _ : d.TStar ≅ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))))) _ ≪≫ α_ _ _ _)))

/-- The step's cast re-spelled at the words after the shared brick 7 (the text of `rcl4PStep6`, the letters inferred). -/
private noncomputable def rcl4PStep6_aux_cast7 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kL8Word7 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kL9Word7 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual ((α_ _ _ _ ≪≫ α_ _ _ _ : d.TStar ≅ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))))) _ ≪≫ α_ _ _ _)))

/-- Shared brick 1: the cast commutes past it. -/
private theorem rcl4PStep6_aux_far1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl4PStep6 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kL9Step1 d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kL8Step1 d M N P).hom ≫ (rcl4PStep6_aux_cast1 d M N P).hom := by
  unfold rcl4PStep6 rcl4PStep6_aux_cast1 Cattrace.TwoDualizableData.RcrRES.kL8Step1 Cattrace.TwoDualizableData.RcrRES.kL9Step1
  exact rcl4PStep6_aux_farTop _ _

/-- Shared brick 2: the cast commutes past it. -/
private theorem rcl4PStep6_aux_far2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl4PStep6_aux_cast1 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kL9Step2 d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kL8Step2 d M N P).hom ≫ (rcl4PStep6_aux_cast2 d M N P).hom := by
  unfold rcl4PStep6_aux_cast1 rcl4PStep6_aux_cast2 Cattrace.TwoDualizableData.RcrRES.kL8Step2 Cattrace.TwoDualizableData.RcrRES.kL9Step2
  exact rcl4PStep6_aux_lift _ (rcl4PStep6_aux_lift _ (rcl4PStep6_aux_farBelow _ _))

/-- Shared brick 3: the cast commutes past it. -/
private theorem rcl4PStep6_aux_far3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl4PStep6_aux_cast2 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kL9Step3 d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kL8Step3 d M N P).hom ≫ (rcl4PStep6_aux_cast3 d M N P).hom := by
  unfold rcl4PStep6_aux_cast2 rcl4PStep6_aux_cast3 Cattrace.TwoDualizableData.RcrRES.kL8Step3 Cattrace.TwoDualizableData.RcrRES.kL9Step3
  exact rcl4PStep6_aux_lift _ (rcl4PStep6_aux_lift _ (rcl4PStep6_aux_farBelow _ _))

/-- Shared brick 4: the cast commutes past it. -/
private theorem rcl4PStep6_aux_far4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl4PStep6_aux_cast3 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kL9Step4 d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kL8Step4 d M N P).hom ≫ (rcl4PStep6_aux_cast4 d M N P).hom := by
  unfold rcl4PStep6_aux_cast3 rcl4PStep6_aux_cast4 Cattrace.TwoDualizableData.RcrRES.kL8Step4 Cattrace.TwoDualizableData.RcrRES.kL9Step4
  exact rcl4PStep6_aux_lift _ (rcl4PStep6_aux_lift _ (rcl4PStep6_aux_farBelow _ _))

/-- Shared brick 5: the cast commutes past it. -/
private theorem rcl4PStep6_aux_far5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl4PStep6_aux_cast4 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kL9Step5 d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kL8Step5 d M N P).hom ≫ (rcl4PStep6_aux_cast5 d M N P).hom := by
  unfold rcl4PStep6_aux_cast4 rcl4PStep6_aux_cast5 Cattrace.TwoDualizableData.RcrRES.kL8Step5 Cattrace.TwoDualizableData.RcrRES.kL9Step5
  exact rcl4PStep6_aux_lift _ (rcl4PStep6_aux_lift _ (rcl4PStep6_aux_farBelow _ _))

/-- Shared brick 6: the cast commutes past it. -/
private theorem rcl4PStep6_aux_far6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl4PStep6_aux_cast5 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kL9Step6 d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kL8Step6 d M N P).hom ≫ (rcl4PStep6_aux_cast6 d M N P).hom := by
  unfold rcl4PStep6_aux_cast5 rcl4PStep6_aux_cast6 Cattrace.TwoDualizableData.RcrRES.kL8Step6 Cattrace.TwoDualizableData.RcrRES.kL9Step6
  exact rcl4PStep6_aux_lift _ (rcl4PStep6_aux_lift _ (rcl4PStep6_aux_farBelow _ _))

/-- Shared brick 7: the cast commutes past it. -/
private theorem rcl4PStep6_aux_far7 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl4PStep6_aux_cast6 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kL9Step7 d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kL8Step7 d M N P).hom ≫ (rcl4PStep6_aux_cast7 d M N P).hom := by
  unfold rcl4PStep6_aux_cast6 rcl4PStep6_aux_cast7 Cattrace.TwoDualizableData.RcrRES.kL8Step7 Cattrace.TwoDualizableData.RcrRES.kL9Step7
  exact rcl4PStep6_aux_lift _ (rcl4PStep6_aux_lift _ (rcl4PStep6_aux_farBelow _ _))

/-- **Bridge of `rcl4PStep6`**: κ(w)'s end word ≅ κ(w′)'s end word — κ(w)'s tail `kL8Step8 … kL8Step8` read backwards, the step's cast at
the common word, κ(w′)'s tail `kL9Step8 … kL9Step12` (all kit cells of the κ-runs; no new cast, no new Σ). -/
noncomputable def Bridge_rcl4PStep6 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kL8Word8 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kL9Word12 d M N P :=
  (Cattrace.TwoDualizableData.RcrRES.kL8Step8 d M N P).symm ≪≫ rcl4PStep6_aux_cast7 d M N P ≪≫ (Cattrace.TwoDualizableData.RcrRES.kL9Step8 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL9Step9 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL9Step10 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL9Step11 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kL9Step12 d M N P)

/-- **The hex square of `rcl4PStep6`**: the step followed by κ(w′) equals κ(w) followed by the Bridge — the 7 far commutations of the cast past the
shared bricks, then κ(w)'s tail cancels against its inverse in the Bridge. -/
@[reassoc]
theorem hex_rcl4PStep6 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcl4PStep6 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kL9C d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kL8C d M N P).hom ≫ (Bridge_rcl4PStep6 d M N P).hom := by
  unfold Bridge_rcl4PStep6 Cattrace.TwoDualizableData.RcrRES.kL8C Cattrace.TwoDualizableData.RcrRES.kL9C
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% rcl4PStep6_aux_far1, reassoc_of% rcl4PStep6_aux_far2, reassoc_of% rcl4PStep6_aux_far3, reassoc_of% rcl4PStep6_aux_far4, reassoc_of% rcl4PStep6_aux_far5, reassoc_of% rcl4PStep6_aux_far6, reassoc_of% rcl4PStep6_aux_far7]



end

end RcrRES

end TwoDualizableData

end Cattrace
