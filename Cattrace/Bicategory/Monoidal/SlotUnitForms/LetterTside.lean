import Cattrace.Bicategory.Monoidal.SlotUnitForms.EnclosedMate

/-! # The enclosed slide: the T side of one letter

A part module of `Cattrace.Bicategory.Monoidal.SlotUnitForms` (imports the part `EnclosedMate`). The bare T-side identity
of one letter `L_w ⊙ F` (`letterTside`): the T-side cell of the enclosed slide of the fused letter is the prefix swap, the
T-side cell of the sink `F` under the letter `L_Y ⊗ U_T`, the pass of the letter across `a₃ = a ⊙ (U_x ⊗ e'_r)` in G4's
form (unit, `Y`-unnest, carry past `U_x ⊗ e'_r`), the carry back past the E6 block, the unnest and the fuse. It is lifted
through `U_Z ⊗ −` by `tlComp_lift_Tside` (the part `LetterTsideLift`, M5) in the part `EnclosedLetter`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory

noncomputable section

section Tside

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option maxHeartbeats 1000000 in
/-- **The T side of one letter** (bare): the T-side cell `τ'` of the enclosed slide of `L_w ⊙ F` is the prefix swap `π`,
the T-side cell `τ` of `F` under the letter `L_Y ⊗ U_T`, the pass of the letter across `a₃` (unit, `Y`-unnest, carry past
`U_x ⊗ e'_r`: G4's form), the carry back past the E6 block, the unnest and the fuse. From the letter block at `T`
(`letterBlock`), the mate identity `LetterMate` and one `whisker_exchange` of the enclosed block with the pass. -/
theorem letterTside {x y₁ y₂ w T : B} (F₁ : y₁ ⊗ y₂ ⟶ unitObj B) (F : x ⊗ w ⟶ unitObj B)
    (L : (X : B) → (x ⊗ X ⟶ x ⊗ X))
    (carry : ∀ {X X' : B} (G : X ⟶ X'), (𝟙 x ⊗ₘ G) ≫ L X' ≅ L X ≫ (𝟙 x ⊗ₘ G))
    (unnest : ∀ (V U : B), assocInv x V U ≫ (L V ⊗ₘ 𝟙 U) ≫ assoc x V U ≅ L (V ⊗ U))
    (hL : (α_ _ _ _).symm ≪≫
        whiskerRightIso (carry (sinkAtF F₁ (w ⊗ T))) (assocInv x w T) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (L (y₁ ⊗ (y₂ ⊗ (w ⊗ T)))) (enclosedNest (x := x) (w := w) F₁ T) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (compNat (carry ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)).symm (unnestPass (unnest (y₁ ⊗ (y₂ ⊗ w)) T))) ((𝟙 x ⊗ₘ sinkAtF F₁ w) ⊗ₘ 𝟙 T) ≪≫ α_ _ _ _ =
      whiskerLeftIso (𝟙 x ⊗ₘ sinkAtF F₁ (w ⊗ T)) (unnestPass (unnest w T)) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (enclosedNest (x := x) (w := w) F₁ T) (L w ⊗ₘ 𝟙 T) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso ((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T) (trComp₂₂ (carry (sinkAtF F₁ w)) T))
    (hM : LetterMate (L (y₁ ⊗ (y₂ ⊗ w))) (unnest (y₁ ⊗ (y₂ ⊗ w)) T) (carry (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))).symm (carry ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)).symm) :
    (whiskerRightIso (trWhisk (prefixSwap (carry (sinkAtF F₁ w)) F) T ≪≫ (tensorRightComp (L (y₁ ⊗ (y₂ ⊗ w))) ((𝟙 x ⊗ₘ sinkAtF F₁ w) ≫ F) T).symm) (lunit T) ≪≫ α_ _ _ _) ≪≫ whiskerLeftIso (L (y₁ ⊗ (y₂ ⊗ w)) ⊗ₘ 𝟙 T) ((λ_ ((((𝟙 x ⊗ₘ sinkAtF F₁ w) ≫ F) ⊗ₘ 𝟙 T) ≫ lunit T)).symm ≪≫ whiskerRightIso (enclosedCancel x y₁ y₂ w T).symm ((((𝟙 x ⊗ₘ sinkAtF F₁ w) ≫ F) ⊗ₘ 𝟙 T) ≫ lunit T) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T)))) (enclosedBlock F₁ F T).symm) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (compNat ((λ_ _).symm ≪≫ whiskerRightIso (assocUnit x (y₁ ⊗ (y₂ ⊗ w)) T) ((L (y₁ ⊗ (y₂ ⊗ w)) ⊗ₘ 𝟙 T) ≫ assoc x (y₁ ⊗ (y₂ ⊗ w)) T) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assoc x (y₁ ⊗ (y₂ ⊗ w)) T) (unnest (y₁ ⊗ (y₂ ⊗ w)) T)) (carry (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))).symm) ((𝟙 x ⊗ₘ sinkAtF F₁ (w ⊗ T)) ≫ (sinkAtF F T)) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T)))) ((α_ _ _ _).symm ≪≫ whiskerRightIso (carry (sinkAtF F₁ (w ⊗ T))).symm (sinkAtF F T) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso (𝟙 x ⊗ₘ sinkAtF F₁ (w ⊗ T)) (whiskerRightIso (unnest w T).symm (sinkAtF F T) ≪≫ (slotSinkFuse (L w) F T))) =
      ((λ_ ((((𝟙 x ⊗ₘ sinkAtF F₁ w) ≫ (L w ≫ F)) ⊗ₘ 𝟙 T) ≫ lunit T)).symm ≪≫ whiskerRightIso (enclosedCancel x y₁ y₂ w T).symm ((((𝟙 x ⊗ₘ sinkAtF F₁ w) ≫ (L w ≫ F)) ⊗ₘ 𝟙 T) ≫ lunit T) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T)))) (enclosedBlock F₁ (L w ≫ F) T).symm) := by
  have H := letterBlock F₁ F T L carry unnest hL
  have hm := hM
  unfold LetterMate at hm
  have hm' := congrArg Iso.hom hm
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at hm'
  have heB' := congrArg Iso.inv H
  rw [Iso.trans_inv (enclosedBlock F₁ (L w ≫ F) T) (whiskerLeftIso ((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T) (whiskerRightIso (trWhisk (prefixSwap (carry (sinkAtF F₁ w)) F) T ≪≫ (tensorRightComp (L (y₁ ⊗ (y₂ ⊗ w))) ((𝟙 x ⊗ₘ sinkAtF F₁ w) ≫ F) T).symm) (lunit T) ≪≫ α_ _ _ _))] at heB'
  ext
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [← Iso.hom_inv_id_assoc (whiskerLeftIso ((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T) (whiskerRightIso (trWhisk (prefixSwap (carry (sinkAtF F₁ w)) F) T ≪≫ (tensorRightComp (L (y₁ ⊗ (y₂ ⊗ w))) ((𝟙 x ⊗ₘ sinkAtF F₁ w) ≫ F) T).symm) (lunit T) ≪≫ α_ _ _ _)) (enclosedBlock F₁ (L w ≫ F) T).inv, ← heB']
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  calc _ = 𝟙 _ ⊗≫ ((trWhisk (prefixSwap (carry (sinkAtF F₁ w)) F) T).hom ▷ lunit T ≫ (tensorRightComp (L (y₁ ⊗ (y₂ ⊗ w))) ((𝟙 x ⊗ₘ sinkAtF F₁ w) ≫ F) T).inv ▷ lunit T ≫ (α_ _ _ _).hom) ⊗≫ (L (y₁ ⊗ (y₂ ⊗ w)) ⊗ₘ 𝟙 T) ◁ ((enclosedCancel x y₁ y₂ w T).inv ▷ ((((𝟙 x ⊗ₘ sinkAtF F₁ w) ≫ F) ⊗ₘ 𝟙 T) ≫ lunit T)) ⊗≫
          (((L (y₁ ⊗ (y₂ ⊗ w)) ⊗ₘ 𝟙 T) ≫ (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))))) ◁ (enclosedBlock F₁ F T).inv ≫ (compNat ((λ_ _).symm ≪≫ whiskerRightIso (assocUnit x (y₁ ⊗ (y₂ ⊗ w)) T) ((L (y₁ ⊗ (y₂ ⊗ w)) ⊗ₘ 𝟙 T) ≫ assoc x (y₁ ⊗ (y₂ ⊗ w)) T) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assoc x (y₁ ⊗ (y₂ ⊗ w)) T) (unnest (y₁ ⊗ (y₂ ⊗ w)) T)) (carry (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))).symm).hom ▷ ((𝟙 x ⊗ₘ sinkAtF F₁ (w ⊗ T)) ≫ (sinkAtF F T))) ⊗≫ (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T)))) ◁ ((carry (sinkAtF F₁ (w ⊗ T))).inv ▷ (sinkAtF F T)) ⊗≫ (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T)))) ◁ ((𝟙 x ⊗ₘ sinkAtF F₁ (w ⊗ T)) ◁ ((unnest w T).inv ▷ (sinkAtF F T))) ⊗≫ (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T)))) ◁ ((𝟙 x ⊗ₘ sinkAtF F₁ (w ⊗ T)) ◁ (slotSinkFuse (L w) F T).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((trWhisk (prefixSwap (carry (sinkAtF F₁ w)) F) T).hom ▷ lunit T ≫ (tensorRightComp (L (y₁ ⊗ (y₂ ⊗ w))) ((𝟙 x ⊗ₘ sinkAtF F₁ w) ≫ F) T).inv ▷ lunit T ≫ (α_ _ _ _).hom) ⊗≫ (L (y₁ ⊗ (y₂ ⊗ w)) ⊗ₘ 𝟙 T) ◁ ((enclosedCancel x y₁ y₂ w T).inv ▷ ((((𝟙 x ⊗ₘ sinkAtF F₁ w) ≫ F) ⊗ₘ 𝟙 T) ≫ lunit T)) ⊗≫
          ((compNat ((λ_ _).symm ≪≫ whiskerRightIso (assocUnit x (y₁ ⊗ (y₂ ⊗ w)) T) ((L (y₁ ⊗ (y₂ ⊗ w)) ⊗ₘ 𝟙 T) ≫ assoc x (y₁ ⊗ (y₂ ⊗ w)) T) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assoc x (y₁ ⊗ (y₂ ⊗ w)) T) (unnest (y₁ ⊗ (y₂ ⊗ w)) T)) (carry (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))).symm).hom ▷ (((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T) ≫ ((((𝟙 x ⊗ₘ sinkAtF F₁ w) ≫ F) ⊗ₘ 𝟙 T) ≫ lunit T)) ≫ ((assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T)))) ≫ L (y₁ ⊗ (y₂ ⊗ (w ⊗ T)))) ◁ (enclosedBlock F₁ F T).inv) ⊗≫ (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T)))) ◁ ((carry (sinkAtF F₁ (w ⊗ T))).inv ▷ (sinkAtF F T)) ⊗≫ (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T)))) ◁ ((𝟙 x ⊗ₘ sinkAtF F₁ (w ⊗ T)) ◁ ((unnest w T).inv ▷ (sinkAtF F T))) ⊗≫ (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T)))) ◁ ((𝟙 x ⊗ₘ sinkAtF F₁ (w ⊗ T)) ◁ (slotSinkFuse (L w) F T).hom) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (compNat ((λ_ _).symm ≪≫ whiskerRightIso (assocUnit x (y₁ ⊗ (y₂ ⊗ w)) T) ((L (y₁ ⊗ (y₂ ⊗ w)) ⊗ₘ 𝟙 T) ≫ assoc x (y₁ ⊗ (y₂ ⊗ w)) T) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assoc x (y₁ ⊗ (y₂ ⊗ w)) T) (unnest (y₁ ⊗ (y₂ ⊗ w)) T)) (carry (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))).symm).hom (enclosedBlock F₁ F T).inv]
    _ = 𝟙 _ ⊗≫ ((trWhisk (prefixSwap (carry (sinkAtF F₁ w)) F) T).hom ▷ lunit T ≫ (tensorRightComp (L (y₁ ⊗ (y₂ ⊗ w))) ((𝟙 x ⊗ₘ sinkAtF F₁ w) ≫ F) T).inv ▷ lunit T ≫ (α_ _ _ _).hom) ⊗≫
          ((ρ_ (L (y₁ ⊗ (y₂ ⊗ w)) ⊗ₘ 𝟙 T)).inv ≫ (L (y₁ ⊗ (y₂ ⊗ w)) ⊗ₘ 𝟙 T) ◁ (enclosedCancel x y₁ y₂ w T).inv ≫ (α_ _ _ _).inv ≫ (compNat ((λ_ _).symm ≪≫ whiskerRightIso (assocUnit x (y₁ ⊗ (y₂ ⊗ w)) T) ((L (y₁ ⊗ (y₂ ⊗ w)) ⊗ₘ 𝟙 T) ≫ assoc x (y₁ ⊗ (y₂ ⊗ w)) T) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assoc x (y₁ ⊗ (y₂ ⊗ w)) T) (unnest (y₁ ⊗ (y₂ ⊗ w)) T)) (carry (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))).symm).hom ▷ ((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T) ≫ (α_ _ _ _).hom) ▷ ((((𝟙 x ⊗ₘ sinkAtF F₁ w) ≫ F) ⊗ₘ 𝟙 T) ≫ lunit T) ⊗≫
          ((assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T)))) ≫ L (y₁ ⊗ (y₂ ⊗ (w ⊗ T)))) ◁ (enclosedBlock F₁ F T).inv ⊗≫ (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T)))) ◁ ((carry (sinkAtF F₁ (w ⊗ T))).inv ▷ (sinkAtF F T)) ⊗≫ (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T)))) ◁ ((𝟙 x ⊗ₘ sinkAtF F₁ (w ⊗ T)) ◁ ((unnest w T).inv ▷ (sinkAtF F T))) ⊗≫ (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T)))) ◁ ((𝟙 x ⊗ₘ sinkAtF F₁ (w ⊗ T)) ◁ (slotSinkFuse (L w) F T).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((trWhisk (prefixSwap (carry (sinkAtF F₁ w)) F) T).hom ▷ lunit T ≫ (tensorRightComp (L (y₁ ⊗ (y₂ ⊗ w))) ((𝟙 x ⊗ₘ sinkAtF F₁ w) ≫ F) T).inv ▷ lunit T ≫ (α_ _ _ _).hom) ⊗≫
          ((λ_ (L (y₁ ⊗ (y₂ ⊗ w)) ⊗ₘ 𝟙 T)).inv ≫ (enclosedCancel x y₁ y₂ w T).inv ▷ (L (y₁ ⊗ (y₂ ⊗ w)) ⊗ₘ 𝟙 T) ≫ (α_ _ _ _).hom ≫ (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T)))) ◁ (compNat (carry ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)).symm (unnestPass (unnest (y₁ ⊗ (y₂ ⊗ w)) T))).inv) ▷ ((((𝟙 x ⊗ₘ sinkAtF F₁ w) ≫ F) ⊗ₘ 𝟙 T) ≫ lunit T) ⊗≫
          ((assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T)))) ≫ L (y₁ ⊗ (y₂ ⊗ (w ⊗ T)))) ◁ (enclosedBlock F₁ F T).inv ⊗≫ (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T)))) ◁ ((carry (sinkAtF F₁ (w ⊗ T))).inv ▷ (sinkAtF F T)) ⊗≫ (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T)))) ◁ ((𝟙 x ⊗ₘ sinkAtF F₁ (w ⊗ T)) ◁ ((unnest w T).inv ▷ (sinkAtF F T))) ⊗≫ (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T)))) ◁ ((𝟙 x ⊗ₘ sinkAtF F₁ (w ⊗ T)) ◁ (slotSinkFuse (L w) F T).hom) ⊗≫ 𝟙 _ := by
        rw [hm']
    _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ ((trWhisk (prefixSwap (carry (sinkAtF F₁ w)) F) T).hom ▷ lunit T ≫ (tensorRightComp (L (y₁ ⊗ (y₂ ⊗ w))) ((𝟙 x ⊗ₘ sinkAtF F₁ w) ≫ F) T).inv ▷ lunit T ≫ (α_ _ _ _).hom) ≫ (enclosedCancel x y₁ y₂ w T).inv ▷ ((L (y₁ ⊗ (y₂ ⊗ w)) ⊗ₘ 𝟙 T) ≫ ((((𝟙 x ⊗ₘ sinkAtF F₁ w) ≫ F) ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫ (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T)))) ◁ ((compNat (carry ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)).symm (unnestPass (unnest (y₁ ⊗ (y₂ ⊗ w)) T))).inv ▷ ((((𝟙 x ⊗ₘ sinkAtF F₁ w) ≫ F) ⊗ₘ 𝟙 T) ≫ lunit T)) ⊗≫
          (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T)))) ◁ (L (y₁ ⊗ (y₂ ⊗ (w ⊗ T))) ◁ (enclosedBlock F₁ F T).inv) ⊗≫ (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T)))) ◁ ((carry (sinkAtF F₁ (w ⊗ T))).inv ▷ (sinkAtF F T)) ⊗≫ (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T)))) ◁ ((𝟙 x ⊗ₘ sinkAtF F₁ (w ⊗ T)) ◁ ((unnest w T).inv ▷ (sinkAtF F T))) ⊗≫ (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T)))) ◁ ((𝟙 x ⊗ₘ sinkAtF F₁ (w ⊗ T)) ◁ (slotSinkFuse (L w) F T).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((enclosedCancel x y₁ y₂ w T).inv ▷ ((((𝟙 x ⊗ₘ sinkAtF F₁ w) ≫ (L w ≫ F)) ⊗ₘ 𝟙 T) ≫ lunit T) ≫ ((assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T)))) ≫ ((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T)) ◁ ((trWhisk (prefixSwap (carry (sinkAtF F₁ w)) F) T).hom ▷ lunit T ≫ (tensorRightComp (L (y₁ ⊗ (y₂ ⊗ w))) ((𝟙 x ⊗ₘ sinkAtF F₁ w) ≫ F) T).inv ▷ lunit T ≫ (α_ _ _ _).hom)) ⊗≫ (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T)))) ◁ ((compNat (carry ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)).symm (unnestPass (unnest (y₁ ⊗ (y₂ ⊗ w)) T))).inv ▷ ((((𝟙 x ⊗ₘ sinkAtF F₁ w) ≫ F) ⊗ₘ 𝟙 T) ≫ lunit T)) ⊗≫
          (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T)))) ◁ (L (y₁ ⊗ (y₂ ⊗ (w ⊗ T))) ◁ (enclosedBlock F₁ F T).inv) ⊗≫ (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T)))) ◁ ((carry (sinkAtF F₁ (w ⊗ T))).inv ▷ (sinkAtF F T)) ⊗≫ (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T)))) ◁ ((𝟙 x ⊗ₘ sinkAtF F₁ (w ⊗ T)) ◁ ((unnest w T).inv ▷ (sinkAtF F T))) ⊗≫ (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T)))) ◁ ((𝟙 x ⊗ₘ sinkAtF F₁ (w ⊗ T)) ◁ (slotSinkFuse (L w) F T).hom) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (enclosedCancel x y₁ y₂ w T).inv ((trWhisk (prefixSwap (carry (sinkAtF F₁ w)) F) T).hom ▷ lunit T ≫ (tensorRightComp (L (y₁ ⊗ (y₂ ⊗ w))) ((𝟙 x ⊗ₘ sinkAtF F₁ w) ≫ F) T).inv ▷ lunit T ≫ (α_ _ _ _).hom)]
    _ = _ := by
        bicategory


end Tside

end

end Cattrace
