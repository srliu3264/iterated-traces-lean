import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeW4

/-! # `XiCoreL_S1Transport.ShapeW5`: the W shape, piece A — the brick's middle pasted with its last letter

HELPER MODULE (G1 worker, 2026-10-27; prefix `xcLS1_tw_`). The source-splitting law of `compNat` with a letter cell behind
(`xcLS1_tw_compNat_srcSplit'`), `sinkAcrossB1g` written with its source split (`xcLS1_tw_B1_eq`), the second-square variant of
`squarePaste_whiskerLeft_second`, and `xcLS1_tw_midB7`: the brick's middle (ShapeW4's `xcLS1_tw_mid_t`) pasted with the B7 interface
is the strand cells of the first junction in front of the pasting of the bookkeeping (`compNat BK₄ ψ`) with the content
(`compNat (squarePaste 𝕋₂₅ 𝔼₂₅) (…S₆ S₇…)`); the B7 interface's `ξ₆` cancels against the middle's `Obj.homComp`s. No `sorry`. -/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option linter.unusedSimpArgs false

noncomputable section

omit [SymmetricMonoidalBicategory B] in
/-- A source-splitting iso in front of the first square of a `compNat`, with a letter cell behind, passes to the front. -/
theorem xcLS1_tw_compNat_srcSplit' {P Q Q' R S T U : B} {x : P ⟶ Q} {S₀ : P ⟶ Q'} {x' : Q' ⟶ Q} (φ : x ≅ S₀ ≫ x')
    {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : Q' ⟶ T} {y₁ : T ⟶ R} {t₂ : T ⟶ U} {y : U ⟶ S} {t₁' : P ⟶ T} (ψ : S₀ ≫ t₁ ≅ t₁')
    (n : x' ≫ s₁ ≅ t₁ ≫ y₁) (m : y₁ ≫ s₂ ≅ t₂ ≫ y) :
    compNat (whiskerRightIso φ s₁ ≪≫ α_ S₀ x' s₁ ≪≫ whiskerLeftIso S₀ n ≪≫ (α_ S₀ t₁ y₁).symm ≪≫ whiskerRightIso ψ y₁) m =
      whiskerRightIso φ (s₁ ≫ s₂) ≪≫ α_ S₀ x' (s₁ ≫ s₂) ≪≫ whiskerLeftIso S₀ (compNat n m) ≪≫
        (α_ S₀ (t₁ ≫ t₂) y).symm ≪≫ whiskerRightIso ((α_ S₀ t₁ t₂).symm ≪≫ whiskerRightIso ψ t₂) y := by
  rw [show (whiskerRightIso φ s₁ ≪≫ α_ S₀ x' s₁ ≪≫ whiskerLeftIso S₀ n ≪≫ (α_ S₀ t₁ y₁).symm ≪≫ whiskerRightIso ψ y₁) =
      (whiskerRightIso φ s₁ ≪≫ α_ S₀ x' s₁ ≪≫ whiskerLeftIso S₀ n ≪≫ (α_ S₀ t₁ y₁).symm) ≪≫ whiskerRightIso ψ y₁ by
        simp only [Iso.trans_assoc],
    compNat_conj_lower, xcLS1_tw_compNat_srcSplit]
  simp only [Iso.trans_assoc, whiskerRightIso_trans']

section B1
variable {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z₁ Z₂ W : B)

theorem xcLS1_tw_B1_eq (T : B) :
    sinkAcrossB1g F Z₁ Z₂ W T =
      whiskerRightIso (tlComp₁₂ Z₁ (tlComp₁₂ Z₂ (sinkRegroup F W T))) (assocInv Z₁ Z₂ (W ⊗ T)) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ W T) ≫ assocInv y₁ (y₂ ⊗ W) T)))
          (assocInvNat (𝟙 Z₁) (𝟙 Z₂) (sinkAtF F W ⊗ₘ 𝟙 T)) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (Iso.refl _) _ :=
  by rw [whiskerRightIso_refl', Iso.trans_refl]; rfl

end B1

omit [SymmetricMonoidalBicategory B] in
theorem xcLS1_tw_squarePaste_whiskerLeft_second' {X X' X'' Y Y' Y'' : B} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'}
    {b' b₁' : Y' ⟶ Y''} {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (σ : a ≫ w' ≅ w ≫ a') (τ : b ≫ w'' ≅ w' ≫ b')
    (ε : b' ≅ b₁') :
    squarePaste σ (τ ≪≫ whiskerLeftIso w' ε) = squarePaste σ τ ≪≫ whiskerLeftIso w (whiskerLeftIso a' ε) := by
  have e := squarePaste_whiskerLeft_second ε.symm σ τ
  simpa only [Iso.symm_symm_eq] using e

section Mid
variable {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z₁ Z₂ W T : B)

/-- The brick's middle pasted with its last letter: the strand cells of the junction come to the front, `ξ₆` cancels, the
bookkeeping block pastes with the B7 bookkeeping `ψ`, the content pastes with B7's content. -/
theorem xcLS1_tw_midB7 :
    compNat
      (whiskerRightIso (xcLS1_tw_hcS Z₁ Z₂ T (assocInv y₁ y₂ W) ((F ⊗ₘ 𝟙 W) ≫ lunit W)) _ ≪≫
        squarePaste (xcLS1_tw_BK₄ Z₁ Z₂ T W)
          (whiskerRightIso (xcLS1_tw_hcS Z₁ Z₂ T (F ⊗ₘ 𝟙 W) (lunit W)) _ ≪≫
            squarePaste (xcLS1_tw_𝕋₂₅ Z₁ Z₂ T F W)
              (whiskerRightIso (xcLS1_tw_hmS Z₁ Z₂ T (xcLS1_tw_ℓIso W)).symm _ ≪≫ xcLS1_tw_𝔼₂₅ Z₁ Z₂ T W ≪≫
                whiskerLeftIso _ (xcLS1_tw_hmY Z₁ Z₂ T (xcLS1_tw_ℓIso W))) ≪≫
            whiskerLeftIso _ (xcLS1_tw_hcY Z₁ Z₂ T (F ⊗ₘ 𝟙 W) (lunit W)).symm) ≪≫
        whiskerLeftIso _ (xcLS1_tw_hcY Z₁ Z₂ T (assocInv y₁ y₂ W) ((F ⊗ₘ 𝟙 W) ≫ lunit W)).symm)
      (whiskerRightIso (xcLS1_tw_B7_ξ₆ F Z₁ Z₂ W T) (𝟙 W ⊗ₘ assoc Z₁ Z₂ T) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (assocInv y₁ y₂ W ⊗ₘ xcLS1_tw_B7_eY Z₁ Z₂ T)
          (whiskerLeftIso _ (λ_ (𝟙 W ⊗ₘ assoc Z₁ Z₂ T)).symm ≪≫
            compNat (squarePaste (xcLS1_tw_B7_T₆ F Z₁ Z₂ W T) (xcLS1_tw_B7_E₆ Z₁ Z₂ W T))
              (squarePaste (xcLS1_tw_B7_T₇ F Z₁ Z₂ W T) (xcLS1_tw_B7_E₇ Z₁ Z₂ W T)) ≪≫
            whiskerLeftIso _ (xcLS1_tSinkBr F (𝟙 W ⊗ₘ xcLS1_tw_B7_eR Z₁ Z₂ T) (xcLS1_tw_B7_ι₇ Z₁ Z₂ W T))) ≪≫
        (α_ _ _ _).symm ≪≫
        whiskerRightIso (xcLS1_tw_B7_ψ Z₁ Z₂ W T) ((F ⊗ₘ 𝟙 (W ⊗ (Z₁ ⊗ (Z₂ ⊗ T)))) ≫ lunit (W ⊗ (Z₁ ⊗ (Z₂ ⊗ T)))) ≪≫
        α_ _ _ _) =
    whiskerRightIso
        (xcLS1_tw_hcS Z₁ Z₂ T (assocInv y₁ y₂ W) ((F ⊗ₘ 𝟙 W) ≫ lunit W) ≪≫
          whiskerLeftIso _ (xcLS1_tw_hcS Z₁ Z₂ T (F ⊗ₘ 𝟙 W) (lunit W)) ≪≫
          whiskerLeftIso _ (whiskerLeftIso _ (xcLS1_tw_hmS Z₁ Z₂ T (xcLS1_tw_ℓIso W)).symm)) _ ≪≫
      squarePaste (compNat (xcLS1_tw_BK₄ Z₁ Z₂ T W) (xcLS1_tw_B7_ψ Z₁ Z₂ W T))
        (compNat (squarePaste (xcLS1_tw_𝕋₂₅ Z₁ Z₂ T F W) (xcLS1_tw_𝔼₂₅ Z₁ Z₂ T W))
          (whiskerLeftIso _ (λ_ (𝟙 W ⊗ₘ assoc Z₁ Z₂ T)).symm ≪≫
            compNat (squarePaste (xcLS1_tw_B7_T₆ F Z₁ Z₂ W T) (xcLS1_tw_B7_E₆ Z₁ Z₂ W T))
              (squarePaste (xcLS1_tw_B7_T₇ F Z₁ Z₂ W T) (xcLS1_tw_B7_E₇ Z₁ Z₂ W T)) ≪≫
            whiskerLeftIso _ (xcLS1_tSinkBr F (𝟙 W ⊗ₘ xcLS1_tw_B7_eR Z₁ Z₂ T) (xcLS1_tw_B7_ι₇ Z₁ Z₂ W T)))) := by
  rw [squarePaste_whiskerRight_second, squarePaste_whiskerRight_second]
  try simp only [Iso.trans_assoc]
  rw [squarePaste_whiskerRight_second, xcLS1_tw_squarePaste_whiskerLeft_second']
  try simp only [Iso.trans_assoc]
  rw [← whiskerLeftIso_trans', xcLS1_tw_squarePaste_whiskerLeft_second']
  try simp only [Iso.trans_assoc]
  rw [compNat_conj_first, compNat_conj_first, compNat_conj_first, ← whiskerLeftIso_trans', compNat_conj_middle,
    xcLS1_tw_squarePaste_whiskerLeft_second', compNat_conj_middle]
  have hξ : whiskerLeftIso (assocInv y₁ y₂ W ⊗ₘ xcLS1_tw_B7_eY Z₁ Z₂ T)
        (whiskerLeftIso ((F ⊗ₘ 𝟙 W) ⊗ₘ ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ 𝟙 T)) (xcLS1_tw_hmY Z₁ Z₂ T (xcLS1_tw_ℓIso W))) ≪≫
      ((whiskerLeftIso (assocInv y₁ y₂ W ⊗ₘ xcLS1_tw_B7_eY Z₁ Z₂ T) (xcLS1_tw_hcY Z₁ Z₂ T (F ⊗ₘ 𝟙 W) (lunit W)).symm ≪≫
        (xcLS1_tw_hcY Z₁ Z₂ T (assocInv y₁ y₂ W) ((F ⊗ₘ 𝟙 W) ≫ lunit W)).symm) ≪≫ xcLS1_tw_B7_ξ₆ F Z₁ Z₂ W T) =
      Iso.refl _ := by
    rw [xcLS1_tw_B7_ξ₆_eq]; ext; simp
  simp only [whiskerRightIso_trans_assoc]
  rw [hξ, whiskerRightIso_refl', Iso.refl_trans]
  change _ ≪≫ compNat (squarePaste _ _) (squarePaste (xcLS1_tw_B7_ψ Z₁ Z₂ W T) _) = _
  rw [compNat_squarePaste]
  simp only [whiskerLeftIso_trans', Iso.trans_assoc]

end Mid

end
end TwoDualizableData
end Cattrace
