import Cattrace.Bicategory.Monoidal.NecklaceSigma.SortProper

/-!
# The Σ-commutation library: the sink hexagon one, three and four strands down, read backwards (K5B_T35, G3, 2026-10-31)

`sigma_hexagon_sink_rest_inv` (SortProper) is the sink hexagon with every cell inverted — the engine's direction when its carries are
`.symm`: the sink `F` at the front of the window, the pair `E₁ E₂` coming out of its strands. It is stated for a sink whose pair is the
top of its domain; `SinkHexInvTwoDown` lifts it under two strands. In the κ-runs of the right leaf `rcR_sideA` the same hexagon occurs
under one strand (`E6s` under `A` passing `Ca Ed`, `kapSq_rcRg1rAOpStep62`), three strands (`Ed` under `A d.dual A` passing `Ca E6s`,
`kapSq_rcRg1rAOpStep56`) and four strands (`E6` under `A d.dual A d.dual` passing `N Eb`, `kapSq_rcRg1rAOpStep39`). This module holds
those three lifts, each proved as the two-down row is: the paste law `sinkBottomPast_swap F θ` lifted by `tlComp_lift_swap` (SrcCarry) once
per strand, whiskered by the rest (`swap_rest_of`), read as an equation of isomorphisms and inverted (`congrArg Iso.inv`, as
`sigma_hexagon_sink_rest_inv` is proved). The names follow `SrcHexDown` (`…_under₁`, `…_under₃`, `…_under₄`); the forward one-down row
is SortProper's `sigma_hexagon_sink_under₁`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section InvertedDown

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- **The sink hexagon one strand down, read backwards** (`sigma_hexagon_sink_rest_inv` under `x₁ ⊗ _`): the sink `F` on the
pair `y₁ y₂` under the strand `x₁` is at the front of the window, the pair `E₁ E₂` comes out of its strands;
`θ : E₁ ≫ E₂ ≅ E₁' ≫ E₂'` is the pair's own swap. The left side is the chain `sink ◁ θ⁻¹ ≫ (sink past E₁)⁻¹ ≫ (sink past E₂)⁻¹`,
the right side `(sink past E₁')⁻¹ ≫ (sink past E₂')⁻¹ ≫ θ⁻¹ under the two strands of the sink`, every cell lifted by `(tlComp₂₂ x₁ _)`, every letter by
`(𝟙 x₁ ⊗ₘ _)`. -/
theorem sigma_hexagon_sink_inv_under₁ (x₁ : B) {R R' R'' R₁ y₁ y₂ T : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {E₁ : R ⟶ R'}
    {E₂ : R' ⟶ R''} {E₁' : R ⟶ R₁} {E₂' : R₁ ⟶ R''} (θ : E₁ ≫ E₂ ≅ E₁' ≫ E₂') (rest : x₁ ⊗ R'' ⟶ T) :
    (𝟙 x₁ ⊗ₘ (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R)) ◁
          ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ θ).inv ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (sinkBottomPast F E₁)).inv ▷ ((𝟙 x₁ ⊗ₘ E₂) ≫ rest) ≫
          (α_ _ _ _).hom ≫
        (𝟙 x₁ ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁))) ◁
          ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (sinkBottomPast F E₂)).inv ▷ rest ≫ (α_ _ _ _).hom) =
      (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (sinkBottomPast F E₁')).inv ▷ ((𝟙 x₁ ⊗ₘ E₂') ≫ rest) ≫
          (α_ _ _ _).hom ≫
        (𝟙 x₁ ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁'))) ◁
          ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (sinkBottomPast F E₂')).inv ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ y₁ (tlComp₂₂ y₂ θ))).inv ▷
          ((𝟙 x₁ ⊗ₘ (assocInv y₁ y₂ R'' ≫ (F ⊗ₘ 𝟙 R'') ≫ lunit R'')) ≫ rest) ≫ (α_ _ _ _).hom := by
  have h : ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (tlComp₂₂ y₁ (tlComp₂₂ y₂ θ)))
        ((𝟙 x₁ ⊗ₘ (assocInv y₁ y₂ R'' ≫ (F ⊗ₘ 𝟙 R'') ≫ lunit R'')) ≫ rest) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (𝟙 x₁ ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁')))
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (sinkBottomPast F E₂')) rest ≪≫ α_ _ _ _) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (sinkBottomPast F E₁')) ((𝟙 x₁ ⊗ₘ E₂') ≫ rest) ≪≫
        α_ _ _ _) =
      (whiskerLeftIso (𝟙 x₁ ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁)))
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (sinkBottomPast F E₂)) rest ≪≫ α_ _ _ _) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (sinkBottomPast F E₁)) ((𝟙 x₁ ⊗ₘ E₂) ≫ rest) ≪≫
        α_ _ _ _ ≪≫
      whiskerLeftIso (𝟙 x₁ ⊗ₘ (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R))
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ θ) rest ≪≫ α_ _ _ _)) := by
    ext
    simpa only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc] using
      swap_rest_of (tlComp_lift_swap x₁ (sinkBottomPast_swap F θ)) rest
  have h' := congrArg Iso.inv h
  simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv, Category.assoc] at h'
  exact h'.symm

/-- **The sink hexagon three strands down, read backwards** (`sigma_hexagon_sink_rest_inv` under `x₁ ⊗ (x₂ ⊗ (x₃ ⊗ _))`): the sink `F` on the
pair `y₁ y₂` under the strands `x₁ x₂ x₃` is at the front of the window, the pair `E₁ E₂` comes out of its strands;
`θ : E₁ ≫ E₂ ≅ E₁' ≫ E₂'` is the pair's own swap. The left side is the chain `sink ◁ θ⁻¹ ≫ (sink past E₁)⁻¹ ≫ (sink past E₂)⁻¹`,
the right side `(sink past E₁')⁻¹ ≫ (sink past E₂')⁻¹ ≫ θ⁻¹ under the two strands of the sink`, every cell lifted by `(tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ _)))`, every letter by
`(𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ _)))`. -/
theorem sigma_hexagon_sink_inv_under₃ (x₁ x₂ x₃ : B) {R R' R'' R₁ y₁ y₂ T : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {E₁ : R ⟶ R'}
    {E₂ : R' ⟶ R''} {E₁' : R ⟶ R₁} {E₂' : R₁ ⟶ R''} (θ : E₁ ≫ E₂ ≅ E₁' ≫ E₂') (rest : x₁ ⊗ (x₂ ⊗ (x₃ ⊗ R'')) ⟶ T) :
    (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R)))) ◁
          ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ θ))).inv ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (sinkBottomPast F E₁)))).inv ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ E₂))) ≫ rest) ≫
          (α_ _ _ _).hom ≫
        (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁))))) ◁
          ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (sinkBottomPast F E₂)))).inv ▷ rest ≫ (α_ _ _ _).hom) =
      (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (sinkBottomPast F E₁')))).inv ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ E₂'))) ≫ rest) ≫
          (α_ _ _ _).hom ≫
        (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁'))))) ◁
          ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (sinkBottomPast F E₂')))).inv ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ y₁ (tlComp₂₂ y₂ θ))))).inv ▷
          ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (assocInv y₁ y₂ R'' ≫ (F ⊗ₘ 𝟙 R'') ≫ lunit R'')))) ≫ rest) ≫ (α_ _ _ _).hom := by
  have h : ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ y₁ (tlComp₂₂ y₂ θ)))))
        ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (assocInv y₁ y₂ R'' ≫ (F ⊗ₘ 𝟙 R'') ≫ lunit R'')))) ≫ rest) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁')))))
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (sinkBottomPast F E₂')))) rest ≪≫ α_ _ _ _) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (sinkBottomPast F E₁')))) ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ E₂'))) ≫ rest) ≪≫
        α_ _ _ _) =
      (whiskerLeftIso (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁)))))
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (sinkBottomPast F E₂)))) rest ≪≫ α_ _ _ _) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (sinkBottomPast F E₁)))) ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ E₂))) ≫ rest) ≪≫
        α_ _ _ _ ≪≫
      whiskerLeftIso (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R))))
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ θ))) rest ≪≫ α_ _ _ _)) := by
    ext
    simpa only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc] using
      swap_rest_of (tlComp_lift_swap x₁ (tlComp_lift_swap x₂ (tlComp_lift_swap x₃ (sinkBottomPast_swap F θ)))) rest
  have h' := congrArg Iso.inv h
  simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv, Category.assoc] at h'
  exact h'.symm

/-- **The sink hexagon four strands down, read backwards** (`sigma_hexagon_sink_rest_inv` under `x₁ ⊗ (x₂ ⊗ (x₃ ⊗ (x₄ ⊗ _)))`): the sink `F` on the
pair `y₁ y₂` under the strands `x₁ x₂ x₃ x₄` is at the front of the window, the pair `E₁ E₂` comes out of its strands;
`θ : E₁ ≫ E₂ ≅ E₁' ≫ E₂'` is the pair's own swap. The left side is the chain `sink ◁ θ⁻¹ ≫ (sink past E₁)⁻¹ ≫ (sink past E₂)⁻¹`,
the right side `(sink past E₁')⁻¹ ≫ (sink past E₂')⁻¹ ≫ θ⁻¹ under the two strands of the sink`, every cell lifted by `(tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ _))))`, every letter by
`(𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ _))))`. -/
theorem sigma_hexagon_sink_inv_under₄ (x₁ x₂ x₃ x₄ : B) {R R' R'' R₁ y₁ y₂ T : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {E₁ : R ⟶ R'}
    {E₂ : R' ⟶ R''} {E₁' : R ⟶ R₁} {E₂' : R₁ ⟶ R''} (θ : E₁ ≫ E₂ ≅ E₁' ≫ E₂') (rest : x₁ ⊗ (x₂ ⊗ (x₃ ⊗ (x₄ ⊗ R''))) ⟶ T) :
    (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R))))) ◁
          ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ θ)))).inv ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (sinkBottomPast F E₁))))).inv ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ E₂)))) ≫ rest) ≫
          (α_ _ _ _).hom ≫
        (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁)))))) ◁
          ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (sinkBottomPast F E₂))))).inv ▷ rest ≫ (α_ _ _ _).hom) =
      (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (sinkBottomPast F E₁'))))).inv ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ E₂')))) ≫ rest) ≫
          (α_ _ _ _).hom ≫
        (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁')))))) ◁
          ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (sinkBottomPast F E₂'))))).inv ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (tlComp₂₂ y₁ (tlComp₂₂ y₂ θ)))))).inv ▷
          ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ (assocInv y₁ y₂ R'' ≫ (F ⊗ₘ 𝟙 R'') ≫ lunit R''))))) ≫ rest) ≫ (α_ _ _ _).hom := by
  have h : ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (tlComp₂₂ y₁ (tlComp₂₂ y₂ θ))))))
        ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ (assocInv y₁ y₂ R'' ≫ (F ⊗ₘ 𝟙 R'') ≫ lunit R''))))) ≫ rest) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁'))))))
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (sinkBottomPast F E₂'))))) rest ≪≫ α_ _ _ _) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (sinkBottomPast F E₁'))))) ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ E₂')))) ≫ rest) ≪≫
        α_ _ _ _) =
      (whiskerLeftIso (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁))))))
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (sinkBottomPast F E₂))))) rest ≪≫ α_ _ _ _) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (sinkBottomPast F E₁))))) ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ E₂)))) ≫ rest) ≪≫
        α_ _ _ _ ≪≫
      whiskerLeftIso (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x₄ ⊗ₘ (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R)))))
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ θ)))) rest ≪≫ α_ _ _ _)) := by
    ext
    simpa only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc] using
      swap_rest_of (tlComp_lift_swap x₁ (tlComp_lift_swap x₂ (tlComp_lift_swap x₃ (tlComp_lift_swap x₄ (sinkBottomPast_swap F θ))))) rest
  have h' := congrArg Iso.inv h
  simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv, Category.assoc] at h'
  exact h'.symm

end InvertedDown

end Cattrace.MonoidalBicategory
