import Cattrace.Bicategory.Monoidal.NecklaceSigma.SortProper

/-!
# The Σ-commutation library: the sink hexagon two strands down, read backwards (K5B_T35, G3, 2026-10-31)

`sigma_hexagon_sink_rest_inv` (SortProper) is the sink hexagon with every cell inverted — the engine's direction when its carries are
`.symm`: the sink `F` at the front of the window, the pair `E₁ E₂` coming out of its strands. It is stated for a sink whose pair is the
top of its domain. In the leaves' κ-runs the sink is often `C7 = d.coevDual` under the two strands of the top source `C1`, so every
cell of the hexagon carries the two whiskers `tlComp₂₂ x₁ (tlComp₂₂ x₂ _)` and the sink letter is `𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ sink)`. This module
holds that lifted inverse hexagon, `sigma_hexagon_sink_rest_inv_two_down`: the paste law `sinkBottomPast_swap F θ` lifted twice by
`tlComp_lift_swap` (SrcCarry), whiskered by the rest (`swap_rest_of`), read as an equation of isomorphisms and inverted
(`congrArg Iso.inv`, as `sigma_hexagon_sink_rest_inv` is proved). Used by the REORDER squares `kapSq_rcRg1rBOpStep3/5` of
`rcR_sideB_leaf` (the sink `C7` of strands 3, 4 passing the pair `Eb Ey`, resp. `N Ey`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section InvertedTwoDown

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- **The sink hexagon two strands down, read backwards** (`sigma_hexagon_sink_rest_inv` under `x₁ ⊗ (x₂ ⊗ _)`): the sink `F` on the
pair `y₁ y₂` under the strands `x₁ x₂` is at the front of the window, the pair `E₁ E₂` comes out of its strands;
`θ : E₁ ≫ E₂ ≅ E₁' ≫ E₂'` is the pair's own swap. The left side is the chain `sink ◁ θ⁻¹ ≫ (sink past E₁)⁻¹ ≫ (sink past E₂)⁻¹`,
the right side `(sink past E₁')⁻¹ ≫ (sink past E₂')⁻¹ ≫ θ⁻¹ two strands down`, every cell lifted by `tlComp₂₂ x₁ (tlComp₂₂ x₂ _)`. -/
theorem sigma_hexagon_sink_rest_inv_two_down (x₁ x₂ : B) {R R' R'' R₁ y₁ y₂ T : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {E₁ : R ⟶ R'}
    {E₂ : R' ⟶ R''} {E₁' : R ⟶ R₁} {E₂' : R₁ ⟶ R''} (θ : E₁ ≫ E₂ ≅ E₁' ≫ E₂') (rest : x₁ ⊗ (x₂ ⊗ R'') ⟶ T) :
    (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R))) ◁
          ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ θ)).inv ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (sinkBottomPast F E₁))).inv ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ E₂)) ≫ rest) ≫
          (α_ _ _ _).hom ≫
        (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁)))) ◁
          ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (sinkBottomPast F E₂))).inv ▷ rest ≫ (α_ _ _ _).hom) =
      (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (sinkBottomPast F E₁'))).inv ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ E₂')) ≫ rest) ≫
          (α_ _ _ _).hom ≫
        (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁')))) ◁
          ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (sinkBottomPast F E₂'))).inv ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ y₁ (tlComp₂₂ y₂ θ)))).inv ▷
          ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (assocInv y₁ y₂ R'' ≫ (F ⊗ₘ 𝟙 R'') ≫ lunit R''))) ≫ rest) ≫ (α_ _ _ _).hom := by
  have h : ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ y₁ (tlComp₂₂ y₂ θ))))
        ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (assocInv y₁ y₂ R'' ≫ (F ⊗ₘ 𝟙 R'') ≫ lunit R''))) ≫ rest) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁'))))
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (tlComp₂₂ x₂ (sinkBottomPast F E₂'))) rest ≪≫ α_ _ _ _) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (tlComp₂₂ x₂ (sinkBottomPast F E₁'))) ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ E₂')) ≫ rest) ≪≫
        α_ _ _ _) =
      (whiskerLeftIso (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁))))
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (tlComp₂₂ x₂ (sinkBottomPast F E₂))) rest ≪≫ α_ _ _ _) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (tlComp₂₂ x₂ (sinkBottomPast F E₁))) ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ E₂)) ≫ rest) ≪≫
        α_ _ _ _ ≪≫
      whiskerLeftIso (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R)))
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (tlComp₂₂ x₂ θ)) rest ≪≫ α_ _ _ _)) := by
    ext
    simpa only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc] using
      swap_rest_of (tlComp_lift_swap x₁ (tlComp_lift_swap x₂ (sinkBottomPast_swap F θ))) rest
  have h' := congrArg Iso.inv h
  simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv, Category.assoc] at h'
  exact h'.symm

end InvertedTwoDown

end Cattrace.MonoidalBicategory
