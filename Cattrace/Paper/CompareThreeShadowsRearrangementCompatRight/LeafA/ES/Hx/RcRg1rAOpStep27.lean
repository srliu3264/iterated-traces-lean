import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.K.P211

/-!
# rcR_sideA_leaf: the bridge of the cast step `rcRg1rAOpStep27` (plan (b′), 2026-10-31; T1OPEN, G3; BRIDGE_SPECS_rcR_sideA_leaf.md 84567d4d,
G3_rcR_sideA_hex_bridges.md b493565b)
The step `rcRg1rAOpStep27` (the source `Eb` jumps over the strand `eyA*` of `Ey`, leaving the crossing `jEb`) is a cast, but its two κ-ends differ as
1-cells (castEnd FALSE): κ(w) = `kL26` (16 steps) sorts `Eb` to its place after the crossings `beta1 b bp`, κ(w′) = `kL27` (30 steps) carries the jumped
`Eb` to the front (past `bp`, `b`, `beta1`, `M`, `C1`) and `N`, `P` past `jEb`, `bp`, `b`, `beta1`. The two runs share their first five bricks (`Ey` past
`E6`, before `b`, past `M`, before `beta1`, past `C1`; byte-equal texts, the words differing by `jEb`), so the Bridge is the connecting run of kit cells
through the common word after them: κ(w)'s tail `kL26Step6 … kL26Step16` read backwards, the step's own cast re-spelled at the common word
(`rcRg1rAOpStep27_aux_cast5`, the text of `rcRg1rAOpStep27`), then κ(w′)'s tail `kL27Step6 … kL27Step30` — no new cast, no new Σ.
The hex square `hex_rcRg1rAOpStep27 : (rcRg1rAOpStep27 d M N P).hom ≫ (kL27C d M N P).hom = (kL26C d M N P).hom ≫ (Bridge_rcRg1rAOpStep27 d M N P).hom`
is PROVED below, hand J's pattern (the designer's far-commutation generator proves it from the engine run spec `rcRg1rAOpStep27.py`: five far commutations of the jump cast past
the shared bricks, then κ(w)'s tail cancels against its inverse).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcRSideALeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-- The step's cast re-spelled at the common word after the five shared bricks (the text of `rcRg1rAOpStep27`, the letters inferred): the source `Eb`
(letter 10 of both words) jumps over the strand `eyA*` of `Ey`, leaving the crossing `jEb` — `kL26Word5 ≅ kL27Word5`. -/
noncomputable def rcRg1rAOpStep27_aux_cast5 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kL26Word5 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kL27Word5 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (jumpOverTop d.dual d.evDual)))))) _ ≪≫ α_ _ _ _))))))))))

/-- **Bridge of `rcRg1rAOpStep27`**: κ(w)'s end word ≅ κ(w′)'s end word — κ(w)'s tail `kL26Step6 … kL26Step16` read backwards, the step's cast at the
common word, κ(w′)'s tail `kL27Step6 … kL27Step30` (all kit cells of the κ-runs; no new cast, no new Σ). -/
noncomputable def Bridge_rcRg1rAOpStep27 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kL26Word16 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kL27Word30 d M N P :=
  (Cattrace.TwoDualizableData.RcRSideALeaf.kL26Step6 d M N P ≪≫ Cattrace.TwoDualizableData.RcRSideALeaf.kL26Step7 d M N P ≪≫ Cattrace.TwoDualizableData.RcRSideALeaf.kL26Step8 d M N P ≪≫ Cattrace.TwoDualizableData.RcRSideALeaf.kL26Step9 d M N P ≪≫ Cattrace.TwoDualizableData.RcRSideALeaf.kL26Step10 d M N P ≪≫ Cattrace.TwoDualizableData.RcRSideALeaf.kL26Step11 d M N P ≪≫ Cattrace.TwoDualizableData.RcRSideALeaf.kL26Step12 d M N P ≪≫ Cattrace.TwoDualizableData.RcRSideALeaf.kL26Step13 d M N P ≪≫ Cattrace.TwoDualizableData.RcRSideALeaf.kL26Step14 d M N P ≪≫ Cattrace.TwoDualizableData.RcRSideALeaf.kL26Step15 d M N P ≪≫ Cattrace.TwoDualizableData.RcRSideALeaf.kL26Step16 d M N P).symm ≪≫ rcRg1rAOpStep27_aux_cast5 d M N P ≪≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kL27Step6 d M N P ≪≫ Cattrace.TwoDualizableData.RcRSideALeaf.kL27Step7 d M N P ≪≫ Cattrace.TwoDualizableData.RcRSideALeaf.kL27Step8 d M N P ≪≫ Cattrace.TwoDualizableData.RcRSideALeaf.kL27Step9 d M N P ≪≫ Cattrace.TwoDualizableData.RcRSideALeaf.kL27Step10 d M N P ≪≫ Cattrace.TwoDualizableData.RcRSideALeaf.kL27Step11 d M N P ≪≫ Cattrace.TwoDualizableData.RcRSideALeaf.kL27Step12 d M N P ≪≫ Cattrace.TwoDualizableData.RcRSideALeaf.kL27Step13 d M N P ≪≫ Cattrace.TwoDualizableData.RcRSideALeaf.kL27Step14 d M N P ≪≫ Cattrace.TwoDualizableData.RcRSideALeaf.kL27Step15 d M N P ≪≫ Cattrace.TwoDualizableData.RcRSideALeaf.kL27Step16 d M N P ≪≫ Cattrace.TwoDualizableData.RcRSideALeaf.kL27Step17 d M N P ≪≫ Cattrace.TwoDualizableData.RcRSideALeaf.kL27Step18 d M N P ≪≫ Cattrace.TwoDualizableData.RcRSideALeaf.kL27Step19 d M N P ≪≫ Cattrace.TwoDualizableData.RcRSideALeaf.kL27Step20 d M N P ≪≫ Cattrace.TwoDualizableData.RcRSideALeaf.kL27Step21 d M N P ≪≫ Cattrace.TwoDualizableData.RcRSideALeaf.kL27Step22 d M N P ≪≫ Cattrace.TwoDualizableData.RcRSideALeaf.kL27Step23 d M N P ≪≫ Cattrace.TwoDualizableData.RcRSideALeaf.kL27Step24 d M N P ≪≫ Cattrace.TwoDualizableData.RcRSideALeaf.kL27Step25 d M N P ≪≫ Cattrace.TwoDualizableData.RcRSideALeaf.kL27Step26 d M N P ≪≫ Cattrace.TwoDualizableData.RcRSideALeaf.kL27Step27 d M N P ≪≫ Cattrace.TwoDualizableData.RcRSideALeaf.kL27Step28 d M N P ≪≫ Cattrace.TwoDualizableData.RcRSideALeaf.kL27Step29 d M N P ≪≫ Cattrace.TwoDualizableData.RcRSideALeaf.kL27Step30 d M N P)

omit [SymmetricMonoidalBicategory B] in
/-- Lifting a commutation of two cells through a common `whiskerLeft` layer. -/
private theorem rcRg1rAOpStep27_aux_lift {a b c : B} (w : a ⟶ b) {p q r s : b ⟶ c} {x : p ≅ q} {y : q ≅ r} {y' : p ≅ s} {x' : s ≅ r}
    (h : x.hom ≫ y.hom = y'.hom ≫ x'.hom) :
    (whiskerLeftIso w x).hom ≫ (whiskerLeftIso w y).hom = (whiskerLeftIso w y').hom ≫ (whiskerLeftIso w x').hom := by
  simp only [whiskerLeftIso_hom, ← whiskerLeft_comp, h]

omit [SymmetricMonoidalBicategory B] in
/-- Far commutation: a Σ brick `σ` on two letters ABOVE the cast `τ` (the cast acts inside the rest). -/
private theorem rcRg1rAOpStep27_aux_farTop {a b c e e' : B} {f₁ : a ⟶ e} {f₂ : e ⟶ b} {g₁ : a ⟶ e'} {g₂ : e' ⟶ b} {S S' : b ⟶ c}
    (σ : f₁ ≫ f₂ ≅ g₁ ≫ g₂) (τ : S ≅ S') :
    (whiskerLeftIso f₁ (whiskerLeftIso f₂ τ)).hom ≫ ((α_ f₁ f₂ S').symm ≪≫ whiskerRightIso σ S' ≪≫ α_ g₁ g₂ S').hom =
      ((α_ f₁ f₂ S).symm ≪≫ whiskerRightIso σ S ≪≫ α_ g₁ g₂ S).hom ≫ (whiskerLeftIso g₁ (whiskerLeftIso g₂ τ)).hom := by
  have h := sigma_far_comm σ τ.hom
  simp only [Category.assoc] at h
  simpa only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] using h.symm

/-- The step's cast re-spelled at the words after the shared brick 1 (the text of `rcRg1rAOpStep27`, the letters inferred). -/
noncomputable def rcRg1rAOpStep27_aux_cast1 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kL26Word1 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kL27Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (jumpOverTop d.dual d.evDual)))))) _ ≪≫ α_ _ _ _))))))))))

/-- The step's cast re-spelled at the words after the shared brick 2 (the text of `rcRg1rAOpStep27`, the letters inferred). -/
noncomputable def rcRg1rAOpStep27_aux_cast2 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kL26Word2 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kL27Word2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (jumpOverTop d.dual d.evDual)))))) _ ≪≫ α_ _ _ _))))))))))

/-- The step's cast re-spelled at the words after the shared brick 3 (the text of `rcRg1rAOpStep27`, the letters inferred). -/
noncomputable def rcRg1rAOpStep27_aux_cast3 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kL26Word3 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kL27Word3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (jumpOverTop d.dual d.evDual)))))) _ ≪≫ α_ _ _ _))))))))))

/-- The step's cast re-spelled at the words after the shared brick 4 (the text of `rcRg1rAOpStep27`, the letters inferred). -/
noncomputable def rcRg1rAOpStep27_aux_cast4 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcRSideALeaf.kL26Word4 d M N P ≅ Cattrace.TwoDualizableData.RcRSideALeaf.kL27Word4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (jumpOverTop d.dual d.evDual)))))) _ ≪≫ α_ _ _ _))))))))))

/-- Shared brick 1 (depth 6): the jump cast commutes past it. -/
private theorem rcRg1rAOpStep27_aux_far1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRg1rAOpStep27 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kL27Step1 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kL26Step1 d M N P).hom ≫ (rcRg1rAOpStep27_aux_cast1 d M N P).hom := by
  unfold rcRg1rAOpStep27 rcRg1rAOpStep27_aux_cast1 Cattrace.TwoDualizableData.RcRSideALeaf.kL26Step1 Cattrace.TwoDualizableData.RcRSideALeaf.kL27Step1
  exact rcRg1rAOpStep27_aux_lift _ (rcRg1rAOpStep27_aux_lift _ (rcRg1rAOpStep27_aux_lift _ (rcRg1rAOpStep27_aux_lift _ (rcRg1rAOpStep27_aux_lift _ (rcRg1rAOpStep27_aux_lift _ (rcRg1rAOpStep27_aux_farTop _ _))))))

/-- Shared brick 2 (depth 5): the jump cast commutes past it. -/
private theorem rcRg1rAOpStep27_aux_far2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRg1rAOpStep27_aux_cast1 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kL27Step2 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kL26Step2 d M N P).hom ≫ (rcRg1rAOpStep27_aux_cast2 d M N P).hom := by
  unfold rcRg1rAOpStep27_aux_cast1 rcRg1rAOpStep27_aux_cast2 Cattrace.TwoDualizableData.RcRSideALeaf.kL26Step2 Cattrace.TwoDualizableData.RcRSideALeaf.kL27Step2
  exact rcRg1rAOpStep27_aux_lift _ (rcRg1rAOpStep27_aux_lift _ (rcRg1rAOpStep27_aux_lift _ (rcRg1rAOpStep27_aux_lift _ (rcRg1rAOpStep27_aux_lift _ (rcRg1rAOpStep27_aux_farTop _ _)))))

/-- Shared brick 3 (depth 4): the jump cast commutes past it. -/
private theorem rcRg1rAOpStep27_aux_far3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRg1rAOpStep27_aux_cast2 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kL27Step3 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kL26Step3 d M N P).hom ≫ (rcRg1rAOpStep27_aux_cast3 d M N P).hom := by
  unfold rcRg1rAOpStep27_aux_cast2 rcRg1rAOpStep27_aux_cast3 Cattrace.TwoDualizableData.RcRSideALeaf.kL26Step3 Cattrace.TwoDualizableData.RcRSideALeaf.kL27Step3
  exact rcRg1rAOpStep27_aux_lift _ (rcRg1rAOpStep27_aux_lift _ (rcRg1rAOpStep27_aux_lift _ (rcRg1rAOpStep27_aux_lift _ (rcRg1rAOpStep27_aux_farTop _ _))))

/-- Shared brick 4 (depth 3): the jump cast commutes past it. -/
private theorem rcRg1rAOpStep27_aux_far4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRg1rAOpStep27_aux_cast3 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kL27Step4 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kL26Step4 d M N P).hom ≫ (rcRg1rAOpStep27_aux_cast4 d M N P).hom := by
  unfold rcRg1rAOpStep27_aux_cast3 rcRg1rAOpStep27_aux_cast4 Cattrace.TwoDualizableData.RcRSideALeaf.kL26Step4 Cattrace.TwoDualizableData.RcRSideALeaf.kL27Step4
  exact rcRg1rAOpStep27_aux_lift _ (rcRg1rAOpStep27_aux_lift _ (rcRg1rAOpStep27_aux_lift _ (rcRg1rAOpStep27_aux_farTop _ _)))

/-- Shared brick 5 (depth 2): the jump cast commutes past it. -/
private theorem rcRg1rAOpStep27_aux_far5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRg1rAOpStep27_aux_cast4 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kL27Step5 d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kL26Step5 d M N P).hom ≫ (rcRg1rAOpStep27_aux_cast5 d M N P).hom := by
  unfold rcRg1rAOpStep27_aux_cast4 rcRg1rAOpStep27_aux_cast5 Cattrace.TwoDualizableData.RcRSideALeaf.kL26Step5 Cattrace.TwoDualizableData.RcRSideALeaf.kL27Step5
  exact rcRg1rAOpStep27_aux_lift _ (rcRg1rAOpStep27_aux_lift _ (rcRg1rAOpStep27_aux_farTop _ _))

/-- **The hex square of `rcRg1rAOpStep27`**: the step followed by κ(w′) equals κ(w) followed by the Bridge — the five far commutations of the jump
cast past the shared bricks, then κ(w)'s tail cancels against its inverse in the Bridge. -/
@[reassoc]
theorem hex_rcRg1rAOpStep27 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcRg1rAOpStep27 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcRSideALeaf.kL27C d M N P).hom = (Cattrace.TwoDualizableData.RcRSideALeaf.kL26C d M N P).hom ≫ (Bridge_rcRg1rAOpStep27 d M N P).hom := by
  unfold Bridge_rcRg1rAOpStep27 Cattrace.TwoDualizableData.RcRSideALeaf.kL26C Cattrace.TwoDualizableData.RcRSideALeaf.kL27C
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% rcRg1rAOpStep27_aux_far1, reassoc_of% rcRg1rAOpStep27_aux_far2, reassoc_of% rcRg1rAOpStep27_aux_far3, reassoc_of% rcRg1rAOpStep27_aux_far4, reassoc_of% rcRg1rAOpStep27_aux_far5]

end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
