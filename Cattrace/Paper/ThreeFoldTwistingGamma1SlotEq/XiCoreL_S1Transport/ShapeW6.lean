import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeW5

/-! # `XiCoreL_S1Transport.ShapeW6`: the W shape, piece A — the first end assembled

HELPER MODULE (G1 worker, 2026-10-27; prefix `xcLS1_tw_`). `xcLS1_tw_frontEnd`: `sinkAcrossB1g`'s source split `tlComp₁₂ Z₁ (tlComp₁₂ Z₂
sinkRegroup)`, whiskered and pasted with whatever follows, is `M₀⁻¹`, the core `xcLS1_tw_Cx` (the statement's `σ_src⁻¹`, the unit letter,
`S₁ = squarePaste T₁ E₁`, the merge of the far strands) under `AIn₀`, and the pentagon-and-merge square `xcLS1_tw_φ₂` pasted (`compNat`)
with what follows. With `xcLS1_tw_compNat_fold` (the definition of `compNat` read backwards), `xcLS1_tw_wr_wl_assoc` and the two-strand
`xcLS1_tw_tlIso₂_eq`. No `sorry`. -/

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
/-- `▷n k ≪≫ α ≪≫ ◁t₁ m ≪≫ α⁻¹ ≪≫ R = α ≪≫ compNat n m ≪≫ R` (the definition of `compNat`, read backwards). -/
theorem xcLS1_tw_compNat_fold {P Q R S T U : B} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T} {y₁ : T ⟶ R}
    {t₂ : T ⟶ U} {y : U ⟶ S} (n : x ≫ s₁ ≅ t₁ ≫ y₁) (m : y₁ ≫ s₂ ≅ t₂ ≫ y) {k : P ⟶ S} (Rr : (t₁ ≫ t₂) ≫ y ≅ k) :
    whiskerRightIso n s₂ ≪≫ (α_ t₁ y₁ s₂ ≪≫ (whiskerLeftIso t₁ m ≪≫ ((α_ t₁ t₂ y).symm ≪≫ Rr))) =
      α_ x s₁ s₂ ≪≫ (compNat n m ≪≫ Rr) := by
  simp only [compNat, Iso.trans_assoc, Iso.self_symm_id_assoc]

omit [SymmetricMonoidalBicategory B] in
theorem xcLS1_tw_wr_wl_assoc {P Q R S : B} (a : P ⟶ Q) {f g : Q ⟶ R} (X : f ≅ g) (k : R ⟶ S) {m : P ⟶ S}
    (Rr : a ≫ (g ≫ k) ≅ m) :
    whiskerRightIso (whiskerLeftIso a X) k ≪≫ (α_ a g k ≪≫ Rr) = α_ a f k ≪≫ (whiskerLeftIso a (whiskerRightIso X k) ≪≫ Rr) := by
  ext; simp

theorem xcLS1_tw_tlIso₂_eq (Z₁ Z₂ : B) {Y Z Z' V : B} {a : Y ⟶ Z} {b : Z ⟶ V} {a' : Y ⟶ Z'} {b' : Z' ⟶ V}
    (h : a ≫ b ≅ a' ≫ b') :
    tlIso Z₁ (tlIso Z₂ h) =
      (xcLS1_tw_tlc₂ Z₁ Z₂ a b).symm ≪≫ whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) h) ≪≫ xcLS1_tw_tlc₂ Z₁ Z₂ a' b' := by
  rw [← tlComp₂₂_eq_whiskerNatLeft, ← tlComp₂₂_eq_whiskerNatLeft, xcLS1_tw_tlComp₂₂₂]
  simp only [Iso.trans_assoc, Iso.symm_self_id_assoc, Iso.symm_self_id, Iso.trans_refl]

section Front
variable {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z₁ Z₂ W T : B)

/-- The pentagon-and-merge part of the first end, as a square from `AIn₀` to the sink strand. -/
def xcLS1_tw_φ₂ :
    (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ assocInv y₁ y₂ (W ⊗ T))) ≫
        ((𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ assocInv (y₁ ⊗ y₂) W T)) ≫ (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (((F ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 T) ≫ (lunit W ⊗ₘ 𝟙 T))))) ≅
      (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ W T) ≫ assocInv y₁ (y₂ ⊗ W) T))) ≫
        (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (sinkAtF F W ⊗ₘ 𝟙 T))) :=
  compNat (whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) (pentRev y₁ y₂ W T).symm))
      (whiskerRightIso (xcLS1_tw_tlc₂ Z₁ Z₂ (assocInv y₁ (y₂ ⊗ W) T) (assocInv y₁ y₂ W ⊗ₘ 𝟙 T)).symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (xcLS1_tw_tlc₂ Z₁ Z₂ (assocInv y₁ y₂ W ⊗ₘ 𝟙 T) (((F ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 T) ≫ (lunit W ⊗ₘ 𝟙 T)))) ≪≫
    whiskerRightIso (xcLS1_tw_tlc₂ Z₁ Z₂ (𝟙 y₁ ⊗ₘ assocInv y₂ W T) (assocInv y₁ (y₂ ⊗ W) T)) _ ≪≫
    whiskerLeftIso _ (tlIso Z₁ (tlIso Z₂ (tensorRightComp₃ (assocInv y₁ y₂ W) (F ⊗ₘ 𝟙 W) (lunit W) T)))

/-- The core part of the first end: the statement's `σ_src⁻¹`, the unit letter, `S₁`, the merge of the far strands. -/
def xcLS1_tw_Cx :
    𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ ((F ⊗ₘ 𝟙 (W ⊗ T)) ≫ lunit (W ⊗ T))) ≅
      (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ assocInv (y₁ ⊗ y₂) W T)) ≫ (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (((F ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 T) ≫ (lunit W ⊗ₘ 𝟙 T)))) :=
  (xcLS1_tSinkD2 Z₁ Z₂ F (𝟙 W ⊗ₘ 𝟙 T) (xcLS1_tιCons W (Iso.refl (𝟙 T)))).symm ≪≫
    (ρ_ _).symm ≪≫ whiskerLeftIso _ (xcLS1_tw_u₂ Z₁ Z₂ (W ⊗ T)).symm ≪≫
    squarePaste (whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) (assocInvNat F (𝟙 W) (𝟙 T))))
      (whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) (xcLS1_tw_E₁core W T))) ≪≫
    whiskerLeftIso (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ assocInv (y₁ ⊗ y₂) W T))
      (xcLS1_tw_tlc₂ Z₁ Z₂ ((F ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 T) (xcLS1_tw_ℓ W ⊗ₘ 𝟙 T) ≪≫
        tlIso Z₁ (tlIso Z₂ (whiskerLeftIso ((F ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 T) (trIso (xcLS1_tw_ℓIso W) T))))

/-- **The first end assembled**: `M₀⁻¹`, the core under `AIn₀`, then the pentagon-and-merge square pasted with what follows. -/
theorem xcLS1_tw_frontEnd {V U : B} (k : Z₁ ⊗ (Z₂ ⊗ (W ⊗ T)) ⟶ V) {t : Z₁ ⊗ (Z₂ ⊗ ((y₁ ⊗ (y₂ ⊗ W)) ⊗ T)) ⟶ U}
    {y : U ⟶ V} (Q : (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (sinkAtF F W ⊗ₘ 𝟙 T))) ≫ k ≅ t ≫ y) {m : _ ⟶ V}
    (Rr : ((𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ W T) ≫ assocInv y₁ (y₂ ⊗ W) T))) ≫ t) ≫ y ≅ m) :
    whiskerRightIso (tlComp₁₂ Z₁ (tlComp₁₂ Z₂ (sinkRegroup F W T))) k ≪≫ (α_ _ _ _ ≪≫
      (whiskerLeftIso (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ W T) ≫ assocInv y₁ (y₂ ⊗ W) T))) Q ≪≫
        ((α_ _ _ _).symm ≪≫ Rr))) =
    whiskerRightIso (xcLS1_tw_tlc₂ Z₁ Z₂ (assocInv y₁ y₂ (W ⊗ T)) ((F ⊗ₘ 𝟙 (W ⊗ T)) ≫ lunit (W ⊗ T))).symm k ≪≫
      (α_ _ _ _ ≪≫ (whiskerLeftIso (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ assocInv y₁ y₂ (W ⊗ T))) (whiskerRightIso (xcLS1_tw_Cx F Z₁ Z₂ W T) k) ≪≫
        (compNat (xcLS1_tw_φ₂ F Z₁ Z₂ W T) Q ≪≫ Rr))) := by
  rw [xcLS1_tw_φ_eq, xcLS1_tw_tlIso₂_eq, xcLS1_tw_wnl₂_core]
  simp only [Iso.trans_assoc, Iso.symm_self_id_assoc, whiskerLeftIso_trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  rw [whiskerRightIso_trans', whiskerRightIso_trans', Iso.trans_assoc, Iso.trans_assoc, xcLS1_tw_compNat_fold,
    xcLS1_tw_wr_wl_assoc]
  unfold xcLS1_tw_Cx xcLS1_tw_φ₂
  rfl

end Front

end
end TwoDualizableData
end Cattrace
