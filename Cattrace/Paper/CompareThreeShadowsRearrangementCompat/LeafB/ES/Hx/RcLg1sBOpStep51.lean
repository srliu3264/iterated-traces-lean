import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB.ES.K.P170
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# rcL_sideB_leaf: the bridge of `rcLg1sBOpStep51` (plan (b′) 2026-10-31; RESIDUE_R, G3)
The two κ-ends of the CAST_OPEN step `rcLg1sBOpStep51` (Step 51: the slot `Zc`, the box `P` and the sink `C2` on the pair fused into `ZPC2`.) differ as 1-cells: κ(w) = `kR50` sorts the open letters
`Zc`, `P` past `Ed`, κ(w′) = `kR51` keeps the fused `ZPC2` after `Ed`. The two runs share their first 3 bricks (`N` past `G2b`, `G2a`, `G1`:
casts, the same cells in both runs); the Bridge is the connecting run of kit cells through the common word after them: κ(w)'s tail
`kR50Step4 … kR50Step5` read backwards, then the step's own cast re-spelled at the common word (`rcLg1sBOpStep51_aux_cast3`, the text of `rcLg1sBOpStep51`,
whose tail `Ed, Zc, P, C2, E6, Ca` is byte-identical in `kR50Word3` and `rcLg1sBOpWord50`); κ(w′)'s tail is empty.
PENDING (the designer's far-commutation generator, from the engine-run spec `runspecs/rcLg1sBOpStep51.py`):
    theorem hex_rcLg1sBOpStep51 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcLg1sBOpStep51 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideBLeaf.kR51C d M N P).hom = (Cattrace.TwoDualizableData.RcLSideBLeaf.kR50C d M N P).hom ≫ (Bridge_rcLg1sBOpStep51 d M N P).hom
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcLSideBLeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-- The step's cast re-spelled at the words after the shared bricks 1–3 (the text of `rcLg1sBOpStep51`, the letters inferred): Step 51: the slot `Zc`, the box `P` and the sink `C2` on the pair fused into `ZPC2`. -/
private noncomputable def rcLg1sBOpStep51_aux_cast3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    Cattrace.TwoDualizableData.RcLSideBLeaf.kR50Word3 d M N P ≅ Cattrace.TwoDualizableData.RcLSideBLeaf.kR51Word3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₃₁ A (tlComp₃₁ d.dual ((Iso.refl _ ≪⊗≫ slotBoxSinkFuse ((braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A)) P d.coevDual (A ⊗ d.dual) ≪⊗≫ Iso.refl _)))) _)))))))))))

/-- **Bridge of `rcLg1sBOpStep51`**: κ(w)'s end word ≅ κ(w′)'s end word — κ(w)'s tail `kR50Step4 … kR50Step5` read backwards, the step's cast at the
common word (all kit cells of the κ-run and the step; no new cast, no new Σ). -/
noncomputable def Bridge_rcLg1sBOpStep51 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    Cattrace.TwoDualizableData.RcLSideBLeaf.kR50Word5 d M N P ≅ Cattrace.TwoDualizableData.RcLSideBLeaf.kR51Word3 d M N P :=
  (Cattrace.TwoDualizableData.RcLSideBLeaf.kR50Step5 d M N P).symm ≪≫ (Cattrace.TwoDualizableData.RcLSideBLeaf.kR50Step4 d M N P).symm ≪≫
    rcLg1sBOpStep51_aux_cast3 d M N P


/-! ## The hex square, by the designer's far-commutation generator (plan (b′), 2026-10-31): 3 faces (3 far, 0 cast segments). -/

omit [SymmetricMonoidalBicategory B] in
/-- Lifting a commutation of two cells through a common `whiskerLeft` layer (hand J's `aux_lift`). -/
private theorem rcLg1sBOpStep51_gen_lift {a b c : B} (w : a ⟶ b) {p q r s : b ⟶ c} {x : p ≅ q} {y : q ≅ r} {y' : p ≅ s} {x' : s ≅ r}
    (h : x.hom ≫ y.hom = y'.hom ≫ x'.hom) :
    (whiskerLeftIso w x).hom ≫ (whiskerLeftIso w y).hom = (whiskerLeftIso w y').hom ≫ (whiskerLeftIso w x').hom := by
  simp only [whiskerLeftIso_hom, ← whiskerLeft_comp, h]

omit [SymmetricMonoidalBicategory B] in
/-- Far commutation of a cell on 2 letters (into 2) with any iso of the rest of the word. -/
private theorem rcLg1sBOpStep51_gen_far_22 {O0 Oa1 Oq Ob1 Ow : B} {f1 : O0 ⟶ Oa1} {f2 : Oa1 ⟶ Oq} {g1 : O0 ⟶ Ob1} {g2 : Ob1 ⟶ Oq} {S S' : Oq ⟶ Ow} (X : f1 ≫ f2 ≅ g1 ≫ g2) (ρ : S ≅ S') :
    ((α_ f1 f2 S).symm ≪≫ whiskerRightIso X S ≪≫ α_ g1 g2 S).hom ≫ (whiskerLeftIso g1 (whiskerLeftIso g2 (ρ))).hom =
      (whiskerLeftIso f1 (whiskerLeftIso f2 (ρ))).hom ≫ ((α_ f1 f2 S').symm ≪≫ whiskerRightIso X S' ≪≫ α_ g1 g2 S').hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  calc _ = (α_ f1 f2 S).inv ≫ (X.hom ▷ S ≫ (g1 ≫ g2) ◁ ρ.hom) ≫ (α_ g1 g2 S').hom := by bicategory
    _ = (α_ f1 f2 S).inv ≫ ((f1 ≫ f2) ◁ ρ.hom ≫ X.hom ▷ S') ≫ (α_ g1 g2 S').hom := by rw [whisker_exchange]
    _ = _ := by bicategory

/-- The step's cast re-spelled at the words after κ(w)'s brick 1 and κ(w′)'s brick 1 (the text of `rcLg1sBOpStep51`, the letters inferred). -/
private noncomputable def rcLg1sBOpStep51_gen_cast1_1 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideBLeaf.kR50Word1 d M N P ≅ Cattrace.TwoDualizableData.RcLSideBLeaf.kR51Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₃₁ A (tlComp₃₁ d.dual ((Iso.refl _ ≪⊗≫ slotBoxSinkFuse ((braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A)) P d.coevDual (A ⊗ d.dual) ≪⊗≫ Iso.refl _)))) _)))))))))))

/-- The step's cast re-spelled at the words after κ(w)'s brick 2 and κ(w′)'s brick 2 (the text of `rcLg1sBOpStep51`, the letters inferred). -/
private noncomputable def rcLg1sBOpStep51_gen_cast2_2 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcLSideBLeaf.kR50Word2 d M N P ≅ Cattrace.TwoDualizableData.RcLSideBLeaf.kR51Word2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₃₁ A (tlComp₃₁ d.dual ((Iso.refl _ ≪⊗≫ slotBoxSinkFuse ((braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A)) P d.coevDual (A ⊗ d.dual) ≪⊗≫ Iso.refl _)))) _)))))))))))

/-- Face 1: shared brick RcLSideBLeaf.kR50Step1: ``N` past `G2b`` — before the cast (its window at 10, the brick at 7). -/
private theorem rcLg1sBOpStep51_gen_face1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLg1sBOpStep51 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideBLeaf.kR51Step1 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideBLeaf.kR50Step1 d M N P).hom ≫ (rcLg1sBOpStep51_gen_cast1_1 d M N P).hom := by
  unfold rcLg1sBOpStep51 rcLg1sBOpStep51_gen_cast1_1 Cattrace.TwoDualizableData.RcLSideBLeaf.kR50Step1 Cattrace.TwoDualizableData.RcLSideBLeaf.kR51Step1 Cattrace.TwoDualizableData.RcLSideBLeaf.kR50Aux1 Cattrace.TwoDualizableData.RcLSideBLeaf.kR51Aux1
  exact rcLg1sBOpStep51_gen_lift _ (rcLg1sBOpStep51_gen_lift _ (rcLg1sBOpStep51_gen_lift _ (rcLg1sBOpStep51_gen_lift _ (rcLg1sBOpStep51_gen_lift _ (rcLg1sBOpStep51_gen_lift _ (rcLg1sBOpStep51_gen_lift _ ((rcLg1sBOpStep51_gen_far_22 _ _).symm)))))))

/-- Face 2: shared brick RcLSideBLeaf.kR50Step2: ``N` past `G2a`` — before the cast (its window at 10, the brick at 6). -/
private theorem rcLg1sBOpStep51_gen_face2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLg1sBOpStep51_gen_cast1_1 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideBLeaf.kR51Step2 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideBLeaf.kR50Step2 d M N P).hom ≫ (rcLg1sBOpStep51_gen_cast2_2 d M N P).hom := by
  unfold rcLg1sBOpStep51_gen_cast1_1 rcLg1sBOpStep51_gen_cast2_2 Cattrace.TwoDualizableData.RcLSideBLeaf.kR50Step2 Cattrace.TwoDualizableData.RcLSideBLeaf.kR51Step2 Cattrace.TwoDualizableData.RcLSideBLeaf.kR50Aux2 Cattrace.TwoDualizableData.RcLSideBLeaf.kR51Aux2
  exact rcLg1sBOpStep51_gen_lift _ (rcLg1sBOpStep51_gen_lift _ (rcLg1sBOpStep51_gen_lift _ (rcLg1sBOpStep51_gen_lift _ (rcLg1sBOpStep51_gen_lift _ (rcLg1sBOpStep51_gen_lift _ ((rcLg1sBOpStep51_gen_far_22 _ _).symm))))))

/-- Face 3: shared brick RcLSideBLeaf.kR50Step3: ``N` past `G1`` — before the cast (its window at 10, the brick at 5). -/
private theorem rcLg1sBOpStep51_gen_face3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLg1sBOpStep51_gen_cast2_2 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideBLeaf.kR51Step3 d M N P).hom = (Cattrace.TwoDualizableData.RcLSideBLeaf.kR50Step3 d M N P).hom ≫ (rcLg1sBOpStep51_aux_cast3 d M N P).hom := by
  unfold rcLg1sBOpStep51_gen_cast2_2 rcLg1sBOpStep51_aux_cast3 Cattrace.TwoDualizableData.RcLSideBLeaf.kR50Step3 Cattrace.TwoDualizableData.RcLSideBLeaf.kR51Step3 Cattrace.TwoDualizableData.RcLSideBLeaf.kR50Aux3 Cattrace.TwoDualizableData.RcLSideBLeaf.kR51Aux3
  exact rcLg1sBOpStep51_gen_lift _ (rcLg1sBOpStep51_gen_lift _ (rcLg1sBOpStep51_gen_lift _ (rcLg1sBOpStep51_gen_lift _ (rcLg1sBOpStep51_gen_lift _ ((rcLg1sBOpStep51_gen_far_22 _ _).symm)))))

/-- **The hex square of `rcLg1sBOpStep51`**: the step followed by κ(w′) equals κ(w) followed by the Bridge — 3 faces between the shared bricks (far commutations of the step's cast, cast segments), then κ(w)'s tail cancels against its inverse in the Bridge. -/
@[reassoc]
theorem hex_rcLg1sBOpStep51 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLg1sBOpStep51 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcLSideBLeaf.kR51C d M N P).hom = (Cattrace.TwoDualizableData.RcLSideBLeaf.kR50C d M N P).hom ≫ (Bridge_rcLg1sBOpStep51 d M N P).hom := by
  unfold Bridge_rcLg1sBOpStep51 Cattrace.TwoDualizableData.RcLSideBLeaf.kR50C Cattrace.TwoDualizableData.RcLSideBLeaf.kR51C
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  first
    | rw [reassoc_of% rcLg1sBOpStep51_gen_face1]
    | rw [rcLg1sBOpStep51_gen_face1]
  first
    | rw [reassoc_of% rcLg1sBOpStep51_gen_face2]
    | rw [rcLg1sBOpStep51_gen_face2]
  first
    | rw [reassoc_of% rcLg1sBOpStep51_gen_face3]
    | rw [rcLg1sBOpStep51_gen_face3]
end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
