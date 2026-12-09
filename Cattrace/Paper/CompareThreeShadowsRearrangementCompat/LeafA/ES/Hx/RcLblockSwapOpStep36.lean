import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.K.P251
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# rcL_sideA_leaf: the bridge of `rcLblockSwapOpStep36` as the J pattern (G4 far-commutation generator, cprime/es_hx_jpat.py; plan (b′) 2026-10-31)
The two κ-ends of the SIGMA step `rcLblockSwapOpStep36` differ as 1-cells; the Bridge is κ(w)'s tail after the 22 shared bricks read backwards, the step's cast
re-spelled at the common words, κ(w′)'s tail after its 22 shared bricks; the hex is PROVED by the faces below (far commutations of the cast past the shared bricks, cast segments).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcLSideALeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

omit [SymmetricMonoidalBicategory B] in
/-- Lifting a commutation of two cells through a common `whiskerLeft` layer (hand J's `aux_lift`). -/
private theorem rcLblockSwapOpStep36_gen_lift {a b c : B} (w : a ⟶ b) {p q r s : b ⟶ c} {x : p ≅ q} {y : q ≅ r} {y' : p ≅ s} {x' : s ≅ r}
    (h : x.hom ≫ y.hom = y'.hom ≫ x'.hom) :
    (whiskerLeftIso w x).hom ≫ (whiskerLeftIso w y).hom = (whiskerLeftIso w y').hom ≫ (whiskerLeftIso w x').hom := by
  simp only [whiskerLeftIso_hom, ← whiskerLeft_comp, h]

omit [SymmetricMonoidalBicategory B] in
/-- Far commutation of a cell on 2 letters (into 2) with any iso of the rest of the word. -/
private theorem rcLblockSwapOpStep36_gen_far_22 {O0 Oa1 Oq Ob1 Ow : B} {f1 : O0 ⟶ Oa1} {f2 : Oa1 ⟶ Oq} {g1 : O0 ⟶ Ob1} {g2 : Ob1 ⟶ Oq} {S S' : Oq ⟶ Ow} (X : f1 ≫ f2 ≅ g1 ≫ g2) (ρ : S ≅ S') :
    ((α_ f1 f2 S).symm ≪≫ whiskerRightIso X S ≪≫ α_ g1 g2 S).hom ≫ (whiskerLeftIso g1 (whiskerLeftIso g2 (ρ))).hom =
      (whiskerLeftIso f1 (whiskerLeftIso f2 (ρ))).hom ≫ ((α_ f1 f2 S').symm ≪≫ whiskerRightIso X S' ≪≫ α_ g1 g2 S').hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  calc _ = (α_ f1 f2 S).inv ≫ (X.hom ▷ S ≫ (g1 ≫ g2) ◁ ρ.hom) ≫ (α_ g1 g2 S').hom := by bicategory
    _ = (α_ f1 f2 S).inv ≫ ((f1 ≫ f2) ◁ ρ.hom ≫ X.hom ▷ S') ≫ (α_ g1 g2 S').hom := by rw [whisker_exchange]
    _ = _ := by bicategory

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 1 and κ(w′)'s brick 1 (the text of `rcLblockSwapOpStep36`, the letters inferred). -/
noncomputable def rcLblockSwapOpStep36_gen_cast1_1 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kR35Word1 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kR36Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) _ ≪≫ α_ _ _ _))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 2 and κ(w′)'s brick 2 (the text of `rcLblockSwapOpStep36`, the letters inferred). -/
noncomputable def rcLblockSwapOpStep36_gen_cast2_2 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kR35Word2 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kR36Word2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) _ ≪≫ α_ _ _ _))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 3 and κ(w′)'s brick 3 (the text of `rcLblockSwapOpStep36`, the letters inferred). -/
noncomputable def rcLblockSwapOpStep36_gen_cast3_3 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kR35Word3 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kR36Word3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) _ ≪≫ α_ _ _ _))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 4 and κ(w′)'s brick 4 (the text of `rcLblockSwapOpStep36`, the letters inferred). -/
noncomputable def rcLblockSwapOpStep36_gen_cast4_4 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kR35Word4 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kR36Word4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) _ ≪≫ α_ _ _ _))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 5 and κ(w′)'s brick 5 (the text of `rcLblockSwapOpStep36`, the letters inferred). -/
noncomputable def rcLblockSwapOpStep36_gen_cast5_5 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kR35Word5 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kR36Word5 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) _ ≪≫ α_ _ _ _))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 6 and κ(w′)'s brick 6 (the text of `rcLblockSwapOpStep36`, the letters inferred). -/
noncomputable def rcLblockSwapOpStep36_gen_cast6_6 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kR35Word6 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kR36Word6 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) _ ≪≫ α_ _ _ _))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 7 and κ(w′)'s brick 7 (the text of `rcLblockSwapOpStep36`, the letters inferred). -/
noncomputable def rcLblockSwapOpStep36_gen_cast7_7 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kR35Word7 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kR36Word7 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) _ ≪≫ α_ _ _ _))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 8 and κ(w′)'s brick 8 (the text of `rcLblockSwapOpStep36`, the letters inferred). -/
noncomputable def rcLblockSwapOpStep36_gen_cast8_8 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kR35Word8 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kR36Word8 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) _ ≪≫ α_ _ _ _))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 9 and κ(w′)'s brick 9 (the text of `rcLblockSwapOpStep36`, the letters inferred). -/
noncomputable def rcLblockSwapOpStep36_gen_cast9_9 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kR35Word9 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kR36Word9 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) _ ≪≫ α_ _ _ _))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 10 and κ(w′)'s brick 10 (the text of `rcLblockSwapOpStep36`, the letters inferred). -/
noncomputable def rcLblockSwapOpStep36_gen_cast10_10 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kR35Word10 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kR36Word10 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) _ ≪≫ α_ _ _ _))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 11 and κ(w′)'s brick 11 (the text of `rcLblockSwapOpStep36`, the letters inferred). -/
noncomputable def rcLblockSwapOpStep36_gen_cast11_11 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kR35Word11 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kR36Word11 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) _ ≪≫ α_ _ _ _))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 12 and κ(w′)'s brick 12 (the text of `rcLblockSwapOpStep36`, the letters inferred). -/
noncomputable def rcLblockSwapOpStep36_gen_cast12_12 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kR35Word12 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kR36Word12 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) _ ≪≫ α_ _ _ _))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 13 and κ(w′)'s brick 13 (the text of `rcLblockSwapOpStep36`, the letters inferred). -/
noncomputable def rcLblockSwapOpStep36_gen_cast13_13 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kR35Word13 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kR36Word13 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) _ ≪≫ α_ _ _ _))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 14 and κ(w′)'s brick 14 (the text of `rcLblockSwapOpStep36`, the letters inferred). -/
noncomputable def rcLblockSwapOpStep36_gen_cast14_14 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kR35Word14 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kR36Word14 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) _ ≪≫ α_ _ _ _))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 15 and κ(w′)'s brick 15 (the text of `rcLblockSwapOpStep36`, the letters inferred). -/
noncomputable def rcLblockSwapOpStep36_gen_cast15_15 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kR35Word15 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kR36Word15 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) _ ≪≫ α_ _ _ _))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 16 and κ(w′)'s brick 16 (the text of `rcLblockSwapOpStep36`, the letters inferred). -/
noncomputable def rcLblockSwapOpStep36_gen_cast16_16 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kR35Word16 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kR36Word16 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) _ ≪≫ α_ _ _ _))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 17 and κ(w′)'s brick 17 (the text of `rcLblockSwapOpStep36`, the letters inferred). -/
noncomputable def rcLblockSwapOpStep36_gen_cast17_17 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kR35Word17 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kR36Word17 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) _ ≪≫ α_ _ _ _))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 18 and κ(w′)'s brick 18 (the text of `rcLblockSwapOpStep36`, the letters inferred). -/
noncomputable def rcLblockSwapOpStep36_gen_cast18_18 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kR35Word18 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kR36Word18 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) _ ≪≫ α_ _ _ _))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 19 and κ(w′)'s brick 19 (the text of `rcLblockSwapOpStep36`, the letters inferred). -/
noncomputable def rcLblockSwapOpStep36_gen_cast19_19 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kR35Word19 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kR36Word19 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) _ ≪≫ α_ _ _ _))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 20 and κ(w′)'s brick 20 (the text of `rcLblockSwapOpStep36`, the letters inferred). -/
noncomputable def rcLblockSwapOpStep36_gen_cast20_20 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kR35Word20 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kR36Word20 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) _ ≪≫ α_ _ _ _))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 21 and κ(w′)'s brick 21 (the text of `rcLblockSwapOpStep36`, the letters inferred). -/
noncomputable def rcLblockSwapOpStep36_gen_cast21_21 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kR35Word21 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kR36Word21 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) _ ≪≫ α_ _ _ _))))))))))))

set_option maxHeartbeats 4000000 in
/-- The step's cast re-spelled at the words after κ(w)'s brick 22 and κ(w′)'s brick 22 (the text of `rcLblockSwapOpStep36`, the letters inferred). -/
noncomputable def rcLblockSwapOpStep36_gen_cast22_22 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kR35Word22 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kR36Word22 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) _ ≪≫ α_ _ _ _))))))))))))

set_option maxHeartbeats 4000000 in
/-- Face 1: shared brick RcLSideALeaf.kR35Step1 (before the cast's window). -/
private theorem rcLblockSwapOpStep36_gen_face1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLblockSwapOpStep36 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step1 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step1 d M N P).hom ≫ (rcLblockSwapOpStep36_gen_cast1_1 d M N P).hom := by
  unfold rcLblockSwapOpStep36 rcLblockSwapOpStep36_gen_cast1_1 Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step1 Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step1
  exact rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ ((rcLblockSwapOpStep36_gen_far_22 _ _).symm)))))))))

set_option maxHeartbeats 4000000 in
/-- Face 2: shared brick RcLSideALeaf.kR35Step2 (before the cast's window). -/
private theorem rcLblockSwapOpStep36_gen_face2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLblockSwapOpStep36_gen_cast1_1 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step2 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step2 d M N P).hom ≫ (rcLblockSwapOpStep36_gen_cast2_2 d M N P).hom := by
  unfold rcLblockSwapOpStep36_gen_cast1_1 rcLblockSwapOpStep36_gen_cast2_2 Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step2 Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step2
  exact rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ ((rcLblockSwapOpStep36_gen_far_22 _ _).symm))))))))

set_option maxHeartbeats 4000000 in
/-- Face 3: shared brick RcLSideALeaf.kR35Step3 (before the cast's window). -/
private theorem rcLblockSwapOpStep36_gen_face3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLblockSwapOpStep36_gen_cast2_2 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step3 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step3 d M N P).hom ≫ (rcLblockSwapOpStep36_gen_cast3_3 d M N P).hom := by
  unfold rcLblockSwapOpStep36_gen_cast2_2 rcLblockSwapOpStep36_gen_cast3_3 Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step3 Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step3
  exact rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ ((rcLblockSwapOpStep36_gen_far_22 _ _).symm)))))))

set_option maxHeartbeats 4000000 in
/-- Face 4: shared brick RcLSideALeaf.kR35Step4 (before the cast's window). -/
private theorem rcLblockSwapOpStep36_gen_face4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLblockSwapOpStep36_gen_cast3_3 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step4 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step4 d M N P).hom ≫ (rcLblockSwapOpStep36_gen_cast4_4 d M N P).hom := by
  unfold rcLblockSwapOpStep36_gen_cast3_3 rcLblockSwapOpStep36_gen_cast4_4 Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step4 Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step4
  exact rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ ((rcLblockSwapOpStep36_gen_far_22 _ _).symm))))))

set_option maxHeartbeats 4000000 in
/-- Face 5: shared brick RcLSideALeaf.kR35Step5 (before the cast's window). -/
private theorem rcLblockSwapOpStep36_gen_face5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLblockSwapOpStep36_gen_cast4_4 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step5 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step5 d M N P).hom ≫ (rcLblockSwapOpStep36_gen_cast5_5 d M N P).hom := by
  unfold rcLblockSwapOpStep36_gen_cast4_4 rcLblockSwapOpStep36_gen_cast5_5 Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step5 Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step5
  exact rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ ((rcLblockSwapOpStep36_gen_far_22 _ _).symm)))))

set_option maxHeartbeats 4000000 in
/-- Face 6: shared brick RcLSideALeaf.kR35Step6 (before the cast's window). -/
private theorem rcLblockSwapOpStep36_gen_face6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLblockSwapOpStep36_gen_cast5_5 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step6 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step6 d M N P).hom ≫ (rcLblockSwapOpStep36_gen_cast6_6 d M N P).hom := by
  unfold rcLblockSwapOpStep36_gen_cast5_5 rcLblockSwapOpStep36_gen_cast6_6 Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step6 Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step6
  exact rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ ((rcLblockSwapOpStep36_gen_far_22 _ _).symm))))

set_option maxHeartbeats 4000000 in
/-- Face 7: shared brick RcLSideALeaf.kR35Step7 (before the cast's window). -/
private theorem rcLblockSwapOpStep36_gen_face7 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLblockSwapOpStep36_gen_cast6_6 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step7 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step7 d M N P).hom ≫ (rcLblockSwapOpStep36_gen_cast7_7 d M N P).hom := by
  unfold rcLblockSwapOpStep36_gen_cast6_6 rcLblockSwapOpStep36_gen_cast7_7 Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step7 Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step7
  exact rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ ((rcLblockSwapOpStep36_gen_far_22 _ _).symm)))

set_option maxHeartbeats 4000000 in
/-- Face 8: shared brick RcLSideALeaf.kR35Step8 (before the cast's window). -/
private theorem rcLblockSwapOpStep36_gen_face8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLblockSwapOpStep36_gen_cast7_7 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step8 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step8 d M N P).hom ≫ (rcLblockSwapOpStep36_gen_cast8_8 d M N P).hom := by
  unfold rcLblockSwapOpStep36_gen_cast7_7 rcLblockSwapOpStep36_gen_cast8_8 Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step8 Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step8
  exact rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ ((rcLblockSwapOpStep36_gen_far_22 _ _).symm))

set_option maxHeartbeats 4000000 in
/-- Face 9: shared brick RcLSideALeaf.kR35Step9 (before the cast's window). -/
private theorem rcLblockSwapOpStep36_gen_face9 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLblockSwapOpStep36_gen_cast8_8 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step9 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step9 d M N P).hom ≫ (rcLblockSwapOpStep36_gen_cast9_9 d M N P).hom := by
  unfold rcLblockSwapOpStep36_gen_cast8_8 rcLblockSwapOpStep36_gen_cast9_9 Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step9 Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step9 Cattrace.TwoDualizableData.RcLSideALeaf.kR35Aux1 Cattrace.TwoDualizableData.RcLSideALeaf.kR36Aux1
  exact rcLblockSwapOpStep36_gen_lift _ ((rcLblockSwapOpStep36_gen_far_22 _ _).symm)

set_option maxHeartbeats 4000000 in
/-- Face 10: shared brick RcLSideALeaf.kR35Step10 (before the cast's window). -/
private theorem rcLblockSwapOpStep36_gen_face10 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLblockSwapOpStep36_gen_cast9_9 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step10 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step10 d M N P).hom ≫ (rcLblockSwapOpStep36_gen_cast10_10 d M N P).hom := by
  unfold rcLblockSwapOpStep36_gen_cast9_9 rcLblockSwapOpStep36_gen_cast10_10 Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step10 Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step10
  exact (rcLblockSwapOpStep36_gen_far_22 _ _).symm

set_option maxHeartbeats 4000000 in
/-- Face 11: shared brick RcLSideALeaf.kR35Step11 (before the cast's window). -/
private theorem rcLblockSwapOpStep36_gen_face11 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLblockSwapOpStep36_gen_cast10_10 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step11 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step11 d M N P).hom ≫ (rcLblockSwapOpStep36_gen_cast11_11 d M N P).hom := by
  unfold rcLblockSwapOpStep36_gen_cast10_10 rcLblockSwapOpStep36_gen_cast11_11 Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step11 Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step11
  exact rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ ((rcLblockSwapOpStep36_gen_far_22 _ _).symm)))

set_option maxHeartbeats 4000000 in
/-- Face 12: shared brick RcLSideALeaf.kR35Step12 (before the cast's window). -/
private theorem rcLblockSwapOpStep36_gen_face12 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLblockSwapOpStep36_gen_cast11_11 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step12 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step12 d M N P).hom ≫ (rcLblockSwapOpStep36_gen_cast12_12 d M N P).hom := by
  unfold rcLblockSwapOpStep36_gen_cast11_11 rcLblockSwapOpStep36_gen_cast12_12 Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step12 Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step12 Cattrace.TwoDualizableData.RcLSideALeaf.kR35Aux2 Cattrace.TwoDualizableData.RcLSideALeaf.kR36Aux2
  exact rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ ((rcLblockSwapOpStep36_gen_far_22 _ _).symm))

set_option maxHeartbeats 4000000 in
/-- Face 13: shared brick RcLSideALeaf.kR35Step13 (before the cast's window). -/
private theorem rcLblockSwapOpStep36_gen_face13 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLblockSwapOpStep36_gen_cast12_12 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step13 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step13 d M N P).hom ≫ (rcLblockSwapOpStep36_gen_cast13_13 d M N P).hom := by
  unfold rcLblockSwapOpStep36_gen_cast12_12 rcLblockSwapOpStep36_gen_cast13_13 Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step13 Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step13
  exact rcLblockSwapOpStep36_gen_lift _ ((rcLblockSwapOpStep36_gen_far_22 _ _).symm)

set_option maxHeartbeats 4000000 in
/-- Face 14: shared brick RcLSideALeaf.kR35Step14 (before the cast's window). -/
private theorem rcLblockSwapOpStep36_gen_face14 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLblockSwapOpStep36_gen_cast13_13 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step14 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step14 d M N P).hom ≫ (rcLblockSwapOpStep36_gen_cast14_14 d M N P).hom := by
  unfold rcLblockSwapOpStep36_gen_cast13_13 rcLblockSwapOpStep36_gen_cast14_14 Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step14 Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step14
  exact rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ ((rcLblockSwapOpStep36_gen_far_22 _ _).symm)))))))

set_option maxHeartbeats 4000000 in
/-- Face 15: shared brick RcLSideALeaf.kR35Step15 (before the cast's window). -/
private theorem rcLblockSwapOpStep36_gen_face15 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLblockSwapOpStep36_gen_cast14_14 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step15 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step15 d M N P).hom ≫ (rcLblockSwapOpStep36_gen_cast15_15 d M N P).hom := by
  unfold rcLblockSwapOpStep36_gen_cast14_14 rcLblockSwapOpStep36_gen_cast15_15 Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step15 Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step15
  exact rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ ((rcLblockSwapOpStep36_gen_far_22 _ _).symm)))))

set_option maxHeartbeats 4000000 in
/-- Face 16: shared brick RcLSideALeaf.kR35Step16 (before the cast's window). -/
private theorem rcLblockSwapOpStep36_gen_face16 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLblockSwapOpStep36_gen_cast15_15 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step16 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step16 d M N P).hom ≫ (rcLblockSwapOpStep36_gen_cast16_16 d M N P).hom := by
  unfold rcLblockSwapOpStep36_gen_cast15_15 rcLblockSwapOpStep36_gen_cast16_16 Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step16 Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step16
  exact rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ ((rcLblockSwapOpStep36_gen_far_22 _ _).symm))))

set_option maxHeartbeats 4000000 in
/-- Face 17: shared brick RcLSideALeaf.kR35Step17 (before the cast's window). -/
private theorem rcLblockSwapOpStep36_gen_face17 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLblockSwapOpStep36_gen_cast16_16 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step17 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step17 d M N P).hom ≫ (rcLblockSwapOpStep36_gen_cast17_17 d M N P).hom := by
  unfold rcLblockSwapOpStep36_gen_cast16_16 rcLblockSwapOpStep36_gen_cast17_17 Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step17 Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step17 Cattrace.TwoDualizableData.RcLSideALeaf.kR35Aux3 Cattrace.TwoDualizableData.RcLSideALeaf.kR36Aux3
  exact rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ ((rcLblockSwapOpStep36_gen_far_22 _ _).symm)))

set_option maxHeartbeats 4000000 in
/-- Face 18: shared brick RcLSideALeaf.kR35Step18 (before the cast's window). -/
private theorem rcLblockSwapOpStep36_gen_face18 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLblockSwapOpStep36_gen_cast17_17 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step18 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step18 d M N P).hom ≫ (rcLblockSwapOpStep36_gen_cast18_18 d M N P).hom := by
  unfold rcLblockSwapOpStep36_gen_cast17_17 rcLblockSwapOpStep36_gen_cast18_18 Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step18 Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step18
  exact rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ ((rcLblockSwapOpStep36_gen_far_22 _ _).symm)))))

set_option maxHeartbeats 4000000 in
/-- Face 19: shared brick RcLSideALeaf.kR35Step19 (before the cast's window). -/
private theorem rcLblockSwapOpStep36_gen_face19 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLblockSwapOpStep36_gen_cast18_18 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step19 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step19 d M N P).hom ≫ (rcLblockSwapOpStep36_gen_cast19_19 d M N P).hom := by
  unfold rcLblockSwapOpStep36_gen_cast18_18 rcLblockSwapOpStep36_gen_cast19_19 Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step19 Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step19 Cattrace.TwoDualizableData.RcLSideALeaf.kR35Aux4 Cattrace.TwoDualizableData.RcLSideALeaf.kR36Aux4
  exact rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ ((rcLblockSwapOpStep36_gen_far_22 _ _).symm))))

set_option maxHeartbeats 4000000 in
/-- Face 20: shared brick RcLSideALeaf.kR35Step20 (before the cast's window). -/
private theorem rcLblockSwapOpStep36_gen_face20 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLblockSwapOpStep36_gen_cast19_19 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step20 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step20 d M N P).hom ≫ (rcLblockSwapOpStep36_gen_cast20_20 d M N P).hom := by
  unfold rcLblockSwapOpStep36_gen_cast19_19 rcLblockSwapOpStep36_gen_cast20_20 Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step20 Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step20
  exact rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ ((rcLblockSwapOpStep36_gen_far_22 _ _).symm)))))))))

set_option maxHeartbeats 4000000 in
/-- Face 21: shared brick RcLSideALeaf.kR35Step21 (before the cast's window). -/
private theorem rcLblockSwapOpStep36_gen_face21 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLblockSwapOpStep36_gen_cast20_20 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step21 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step21 d M N P).hom ≫ (rcLblockSwapOpStep36_gen_cast21_21 d M N P).hom := by
  unfold rcLblockSwapOpStep36_gen_cast20_20 rcLblockSwapOpStep36_gen_cast21_21 Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step21 Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step21
  exact rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ ((rcLblockSwapOpStep36_gen_far_22 _ _).symm))))))))

set_option maxHeartbeats 4000000 in
/-- Face 22: shared brick RcLSideALeaf.kR35Step22 (before the cast's window). -/
private theorem rcLblockSwapOpStep36_gen_face22 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLblockSwapOpStep36_gen_cast21_21 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step22 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step22 d M N P).hom ≫ (rcLblockSwapOpStep36_gen_cast22_22 d M N P).hom := by
  unfold rcLblockSwapOpStep36_gen_cast21_21 rcLblockSwapOpStep36_gen_cast22_22 Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step22 Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step22 Cattrace.TwoDualizableData.RcLSideALeaf.kR35Aux5 Cattrace.TwoDualizableData.RcLSideALeaf.kR36Aux5
  exact rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ (rcLblockSwapOpStep36_gen_lift _ ((rcLblockSwapOpStep36_gen_far_22 _ _).symm)))))

/-- **Bridge of `rcLblockSwapOpStep36`** (J pattern, cut (22, 22)): κ(w)'s tail `kR35Step23…kR35Step29` read backwards, the step's cast re-spelled at the common words, κ(w′)'s tail `kR36Step23…kR36Step29` — kit cells of the κ-runs and the step only. -/
noncomputable def Bridge_rcLblockSwapOpStep36 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideALeaf.kR35Word29 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kR36Word29 d M N P :=
  (Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step29 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step28 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step27 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step26 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step25 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step24 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcLSideALeaf.kR35Step23 d M N P).symm ≪≫
    rcLblockSwapOpStep36_gen_cast22_22 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step23 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step24 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step25 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step26 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step27 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step28 d M N P ≪≫
    Cattrace.TwoDualizableData.RcLSideALeaf.kR36Step29 d M N P

set_option maxHeartbeats 4000000 in
/-- **The hex square of `rcLblockSwapOpStep36`**: the step followed by κ(w′) equals κ(w) followed by the Bridge — 22 faces between the shared bricks, then κ(w)'s tail cancels against its inverse. -/
@[reassoc]
theorem hex_rcLblockSwapOpStep36 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcLblockSwapOpStep36 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kR36C d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kR35C d M N P).hom ≫ (Bridge_rcLblockSwapOpStep36 d M N P).hom := by
  unfold Bridge_rcLblockSwapOpStep36 Cattrace.TwoDualizableData.RcLSideALeaf.kR35C Cattrace.TwoDualizableData.RcLSideALeaf.kR36C
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
  first
    | rw [reassoc_of% rcLblockSwapOpStep36_gen_face1]
    | rw [rcLblockSwapOpStep36_gen_face1]
  first
    | rw [reassoc_of% rcLblockSwapOpStep36_gen_face2]
    | rw [rcLblockSwapOpStep36_gen_face2]
  first
    | rw [reassoc_of% rcLblockSwapOpStep36_gen_face3]
    | rw [rcLblockSwapOpStep36_gen_face3]
  first
    | rw [reassoc_of% rcLblockSwapOpStep36_gen_face4]
    | rw [rcLblockSwapOpStep36_gen_face4]
  first
    | rw [reassoc_of% rcLblockSwapOpStep36_gen_face5]
    | rw [rcLblockSwapOpStep36_gen_face5]
  first
    | rw [reassoc_of% rcLblockSwapOpStep36_gen_face6]
    | rw [rcLblockSwapOpStep36_gen_face6]
  first
    | rw [reassoc_of% rcLblockSwapOpStep36_gen_face7]
    | rw [rcLblockSwapOpStep36_gen_face7]
  first
    | rw [reassoc_of% rcLblockSwapOpStep36_gen_face8]
    | rw [rcLblockSwapOpStep36_gen_face8]
  first
    | rw [reassoc_of% rcLblockSwapOpStep36_gen_face9]
    | rw [rcLblockSwapOpStep36_gen_face9]
  first
    | rw [reassoc_of% rcLblockSwapOpStep36_gen_face10]
    | rw [rcLblockSwapOpStep36_gen_face10]
  first
    | rw [reassoc_of% rcLblockSwapOpStep36_gen_face11]
    | rw [rcLblockSwapOpStep36_gen_face11]
  first
    | rw [reassoc_of% rcLblockSwapOpStep36_gen_face12]
    | rw [rcLblockSwapOpStep36_gen_face12]
  first
    | rw [reassoc_of% rcLblockSwapOpStep36_gen_face13]
    | rw [rcLblockSwapOpStep36_gen_face13]
  first
    | rw [reassoc_of% rcLblockSwapOpStep36_gen_face14]
    | rw [rcLblockSwapOpStep36_gen_face14]
  first
    | rw [reassoc_of% rcLblockSwapOpStep36_gen_face15]
    | rw [rcLblockSwapOpStep36_gen_face15]
  first
    | rw [reassoc_of% rcLblockSwapOpStep36_gen_face16]
    | rw [rcLblockSwapOpStep36_gen_face16]
  first
    | rw [reassoc_of% rcLblockSwapOpStep36_gen_face17]
    | rw [rcLblockSwapOpStep36_gen_face17]
  first
    | rw [reassoc_of% rcLblockSwapOpStep36_gen_face18]
    | rw [rcLblockSwapOpStep36_gen_face18]
  first
    | rw [reassoc_of% rcLblockSwapOpStep36_gen_face19]
    | rw [rcLblockSwapOpStep36_gen_face19]
  first
    | rw [reassoc_of% rcLblockSwapOpStep36_gen_face20]
    | rw [rcLblockSwapOpStep36_gen_face20]
  first
    | rw [reassoc_of% rcLblockSwapOpStep36_gen_face21]
    | rw [rcLblockSwapOpStep36_gen_face21]
  first
    | rw [reassoc_of% rcLblockSwapOpStep36_gen_face22]
    | rw [rcLblockSwapOpStep36_gen_face22]


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
