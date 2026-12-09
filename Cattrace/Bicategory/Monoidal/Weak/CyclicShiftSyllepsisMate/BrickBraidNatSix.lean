import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickBraidNatSixM1

/-!
# The slide of a strand across a composite of six letters, in letter form

Generic brick (G1 hand LA, 2026-12-02), used by the word-level tetrahedron brick of `lem_cyclic_shift_braiding_syllepsis_compat`
(CS's `BRIEF_LA_20261202.md` §3 step 1: "the slide across `f` splits into letter slides"). The pseudonatural braiding at `(𝟙 X, −)` across a composite of six letters `s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆`, in LETTER FORM: the
six-letter tensorator `(tensorLeftComp₆ X s₁ … s₆)⁻¹` unfuses `X ⊗ (s₁ ≫ … ≫ s₆)`, the strand passes the letters from the last to the first — the
six squares `braidNat (𝟙 X) s₆`, …, `braidNat (𝟙 X) s₁`, each whiskered by the letters `X ⊗ sⱼ` not yet reached and the letters `sⱼ ⊗ X` already
passed — and `tensorRightComp₆ s₁ … s₆ X` fuses the passed letters. The composition axiom `braidNat_id_comp_weak` (N2, Region6e5a), used five times,
gives the same cells with each two-letter fusion `tensorRightComp sₖ (sₖ₊₁ ≫ … ≫ s₆) X` right after the slide of `sₖ` (the form of
`triangleSlideE`, BrickTetrahedronE); the slides of `s₄`, `s₃`, `s₂`, `s₁` act on letters disjoint from those of the earlier fusions and are carried
in front of them (four exchanges).
`braidNatSixFlat_moves₁`, … (BrickBraidNatSixM1) are the exchanges at the level of 2-cells; here the equation of isomorphisms: both sides
unfolded (`squarePaste`, the six-letter tensorators into their two-letter ones) are `⊗≫`-blocks of the same sixteen cells, in the two
orders. Binder `[BraidedMonoidalBicategoryStructWeak B]` (that of `braidNat_id_comp_weak`). Mirror (BB): the twin with the moving strand
in the second slot, if the mirror chain needs it.

Names of the cells in the docstrings: `spₖ` is the unfusion `(tensorLeftComp X sₖ (sₖ₊₁ ≫ … ≫ s₆))⁻¹`, `Sₖ` the letter slide
`braidNat (𝟙 X) sₖ`, `mₖ` the fusion `tensorRightComp sₖ (sₖ₊₁ ≫ … ≫ s₆) X`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

set_option maxHeartbeats 1000000 in
/-- **The slide across six letters.** `braidNat (𝟙 X) (s₁ ≫ … ≫ s₆)` is the unfusion `(tensorLeftComp₆ X s₁ … s₆)⁻¹`, the six letter slides
`braidNat (𝟙 X) s₆`, …, `braidNat (𝟙 X) s₁` and the fusion `tensorRightComp₆ s₁ … s₆ X`. Proof in the module docstring. -/
theorem braidNat_id_comp₆ (X : B) {Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ : B} (s₁ : Y₀ ⟶ Y₁) (s₂ : Y₁ ⟶ Y₂) (s₃ : Y₂ ⟶ Y₃) (s₄ : Y₃ ⟶ Y₄) (s₅ : Y₄ ⟶ Y₅) (s₆ : Y₅ ⟶ Y₆) :
    braidNat (𝟙 X) (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆) =
      Iso.refl _ ≪⊗≫
        whiskerRightIso (tensorLeftComp₆ X s₁ s₂ s₃ s₄ s₅ s₆).symm (braid X Y₆) ≪⊗≫
        whiskerLeftIso ((𝟙 X ⊗ₘ s₁) ≫ (𝟙 X ⊗ₘ s₂) ≫ (𝟙 X ⊗ₘ s₃) ≫ (𝟙 X ⊗ₘ s₄) ≫ (𝟙 X ⊗ₘ s₅)) (braidNat (𝟙 X) s₆) ≪⊗≫
        whiskerLeftIso ((𝟙 X ⊗ₘ s₁) ≫ (𝟙 X ⊗ₘ s₂) ≫ (𝟙 X ⊗ₘ s₃) ≫ (𝟙 X ⊗ₘ s₄)) (whiskerRightIso (braidNat (𝟙 X) s₅) ((s₆ ⊗ₘ 𝟙 X))) ≪⊗≫
        whiskerLeftIso ((𝟙 X ⊗ₘ s₁) ≫ (𝟙 X ⊗ₘ s₂) ≫ (𝟙 X ⊗ₘ s₃)) (whiskerRightIso (braidNat (𝟙 X) s₄) ((s₅ ⊗ₘ 𝟙 X) ≫ (s₆ ⊗ₘ 𝟙 X))) ≪⊗≫
        whiskerLeftIso ((𝟙 X ⊗ₘ s₁) ≫ (𝟙 X ⊗ₘ s₂)) (whiskerRightIso (braidNat (𝟙 X) s₃) ((s₄ ⊗ₘ 𝟙 X) ≫ (s₅ ⊗ₘ 𝟙 X) ≫ (s₆ ⊗ₘ 𝟙 X))) ≪⊗≫
        whiskerLeftIso ((𝟙 X ⊗ₘ s₁)) (whiskerRightIso (braidNat (𝟙 X) s₂) ((s₃ ⊗ₘ 𝟙 X) ≫ (s₄ ⊗ₘ 𝟙 X) ≫ (s₅ ⊗ₘ 𝟙 X) ≫ (s₆ ⊗ₘ 𝟙 X))) ≪⊗≫
        whiskerRightIso (braidNat (𝟙 X) s₁) ((s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X) ≫ (s₄ ⊗ₘ 𝟙 X) ≫ (s₅ ⊗ₘ 𝟙 X) ≫ (s₆ ⊗ₘ 𝟙 X)) ≪⊗≫
        whiskerLeftIso (braid X Y₀) (tensorRightComp₆ s₁ s₂ s₃ s₄ s₅ s₆ X) ≪⊗≫
        Iso.refl _ := by
  rw [braidNat_id_comp_weak X s₁, braidNat_id_comp_weak X s₂, braidNat_id_comp_weak X s₃, braidNat_id_comp_weak X s₄,
    braidNat_id_comp_weak X s₅]
  unfold tensorLeftComp₆ tensorRightComp₆ tensorLeftComp₃ tensorRightComp₃
  ext
  simp only [squarePaste, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.trans_inv,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, Iso.symm_hom, whiskerLeft_comp, Category.assoc]
  calc _ = 𝟙 ((𝟙 X ⊗ₘ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆)) ≫ braid X Y₆) ⊗≫
        (tensorLeftComp X s₁ (s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆)).inv ▷ (braid X Y₆) ⊗≫
        ((𝟙 X ⊗ₘ s₁)) ◁ ((tensorLeftComp X s₂ (s₃ ≫ s₄ ≫ s₅ ≫ s₆)).inv ▷ (braid X Y₆)) ⊗≫
        ((𝟙 X ⊗ₘ s₁) ≫ (𝟙 X ⊗ₘ s₂)) ◁ ((tensorLeftComp X s₃ (s₄ ≫ s₅ ≫ s₆)).inv ▷ (braid X Y₆)) ⊗≫
        ((𝟙 X ⊗ₘ s₁) ≫ (𝟙 X ⊗ₘ s₂) ≫ (𝟙 X ⊗ₘ s₃)) ◁ ((tensorLeftComp X s₄ (s₅ ≫ s₆)).inv ▷ (braid X Y₆)) ⊗≫
        ((𝟙 X ⊗ₘ s₁) ≫ (𝟙 X ⊗ₘ s₂) ≫ (𝟙 X ⊗ₘ s₃) ≫ (𝟙 X ⊗ₘ s₄)) ◁ ((tensorLeftComp X s₅ s₆).inv ▷ (braid X Y₆)) ⊗≫
        ((𝟙 X ⊗ₘ s₁) ≫ (𝟙 X ⊗ₘ s₂) ≫ (𝟙 X ⊗ₘ s₃) ≫ (𝟙 X ⊗ₘ s₄) ≫ (𝟙 X ⊗ₘ s₅)) ◁ ((braidNat (𝟙 X) s₆).hom) ⊗≫
        ((𝟙 X ⊗ₘ s₁) ≫ (𝟙 X ⊗ₘ s₂) ≫ (𝟙 X ⊗ₘ s₃) ≫ (𝟙 X ⊗ₘ s₄)) ◁ ((braidNat (𝟙 X) s₅).hom ▷ ((s₆ ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ s₁) ≫ (𝟙 X ⊗ₘ s₂) ≫ (𝟙 X ⊗ₘ s₃) ≫ (𝟙 X ⊗ₘ s₄) ≫ braid X Y₄) ◁ ((tensorRightComp s₅ s₆ X).hom) ⊗≫
        ((𝟙 X ⊗ₘ s₁) ≫ (𝟙 X ⊗ₘ s₂) ≫ (𝟙 X ⊗ₘ s₃)) ◁ ((braidNat (𝟙 X) s₄).hom ▷ (((s₅ ≫ s₆) ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ s₁) ≫ (𝟙 X ⊗ₘ s₂) ≫ (𝟙 X ⊗ₘ s₃) ≫ braid X Y₃) ◁ ((tensorRightComp s₄ (s₅ ≫ s₆) X).hom) ⊗≫
        ((𝟙 X ⊗ₘ s₁) ≫ (𝟙 X ⊗ₘ s₂)) ◁ ((braidNat (𝟙 X) s₃).hom ▷ (((s₄ ≫ s₅ ≫ s₆) ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ s₁) ≫ (𝟙 X ⊗ₘ s₂) ≫ braid X Y₂) ◁ ((tensorRightComp s₃ (s₄ ≫ s₅ ≫ s₆) X).hom) ⊗≫
        ((𝟙 X ⊗ₘ s₁)) ◁ ((braidNat (𝟙 X) s₂).hom ▷ (((s₃ ≫ s₄ ≫ s₅ ≫ s₆) ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ s₁) ≫ braid X Y₁) ◁ ((tensorRightComp s₂ (s₃ ≫ s₄ ≫ s₅ ≫ s₆) X).hom) ⊗≫
        (braidNat (𝟙 X) s₁).hom ▷ (((s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆) ⊗ₘ 𝟙 X)) ⊗≫
        (braid X Y₀) ◁ ((tensorRightComp s₁ (s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆) X).hom) ⊗≫
        𝟙 (braid X Y₀ ≫ ((s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆) ⊗ₘ 𝟙 X)) := by bicategory
    _ = 𝟙 ((𝟙 X ⊗ₘ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆)) ≫ braid X Y₆) ⊗≫
        (tensorLeftComp X s₁ (s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆)).inv ▷ (braid X Y₆) ⊗≫
        ((𝟙 X ⊗ₘ s₁)) ◁ ((tensorLeftComp X s₂ (s₃ ≫ s₄ ≫ s₅ ≫ s₆)).inv ▷ (braid X Y₆)) ⊗≫
        ((𝟙 X ⊗ₘ s₁) ≫ (𝟙 X ⊗ₘ s₂)) ◁ ((tensorLeftComp X s₃ (s₄ ≫ s₅ ≫ s₆)).inv ▷ (braid X Y₆)) ⊗≫
        ((𝟙 X ⊗ₘ s₁) ≫ (𝟙 X ⊗ₘ s₂) ≫ (𝟙 X ⊗ₘ s₃)) ◁ ((tensorLeftComp X s₄ (s₅ ≫ s₆)).inv ▷ (braid X Y₆)) ⊗≫
        ((𝟙 X ⊗ₘ s₁) ≫ (𝟙 X ⊗ₘ s₂) ≫ (𝟙 X ⊗ₘ s₃) ≫ (𝟙 X ⊗ₘ s₄)) ◁ ((tensorLeftComp X s₅ s₆).inv ▷ (braid X Y₆)) ⊗≫
        ((𝟙 X ⊗ₘ s₁) ≫ (𝟙 X ⊗ₘ s₂) ≫ (𝟙 X ⊗ₘ s₃) ≫ (𝟙 X ⊗ₘ s₄) ≫ (𝟙 X ⊗ₘ s₅)) ◁ ((braidNat (𝟙 X) s₆).hom) ⊗≫
        ((𝟙 X ⊗ₘ s₁) ≫ (𝟙 X ⊗ₘ s₂) ≫ (𝟙 X ⊗ₘ s₃) ≫ (𝟙 X ⊗ₘ s₄)) ◁ ((braidNat (𝟙 X) s₅).hom ▷ ((s₆ ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ s₁) ≫ (𝟙 X ⊗ₘ s₂) ≫ (𝟙 X ⊗ₘ s₃)) ◁ ((braidNat (𝟙 X) s₄).hom ▷ ((s₅ ⊗ₘ 𝟙 X) ≫ (s₆ ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ s₁) ≫ (𝟙 X ⊗ₘ s₂)) ◁ ((braidNat (𝟙 X) s₃).hom ▷ ((s₄ ⊗ₘ 𝟙 X) ≫ (s₅ ⊗ₘ 𝟙 X) ≫ (s₆ ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ s₁)) ◁ ((braidNat (𝟙 X) s₂).hom ▷ ((s₃ ⊗ₘ 𝟙 X) ≫ (s₄ ⊗ₘ 𝟙 X) ≫ (s₅ ⊗ₘ 𝟙 X) ≫ (s₆ ⊗ₘ 𝟙 X))) ⊗≫
        (braidNat (𝟙 X) s₁).hom ▷ ((s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X) ≫ (s₄ ⊗ₘ 𝟙 X) ≫ (s₅ ⊗ₘ 𝟙 X) ≫ (s₆ ⊗ₘ 𝟙 X)) ⊗≫
        (braid X Y₀ ≫ (s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X) ≫ (s₄ ⊗ₘ 𝟙 X)) ◁ ((tensorRightComp s₅ s₆ X).hom) ⊗≫
        (braid X Y₀ ≫ (s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X) ≫ (s₃ ⊗ₘ 𝟙 X)) ◁ ((tensorRightComp s₄ (s₅ ≫ s₆) X).hom) ⊗≫
        (braid X Y₀ ≫ (s₁ ⊗ₘ 𝟙 X) ≫ (s₂ ⊗ₘ 𝟙 X)) ◁ ((tensorRightComp s₃ (s₄ ≫ s₅ ≫ s₆) X).hom) ⊗≫
        (braid X Y₀ ≫ (s₁ ⊗ₘ 𝟙 X)) ◁ ((tensorRightComp s₂ (s₃ ≫ s₄ ≫ s₅ ≫ s₆) X).hom) ⊗≫
        (braid X Y₀) ◁ ((tensorRightComp s₁ (s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆) X).hom) ⊗≫
        𝟙 (braid X Y₀ ≫ ((s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆) ⊗ₘ 𝟙 X)) := (braidNatSixFlat_moves₁ X s₁ s₂ s₃ s₄ s₅ s₆).trans ((braidNatSixFlat_moves₂ X s₁ s₂ s₃ s₄ s₅ s₆))
    _ = _ := by bicategory

end BraidedMonoidalBicategory
end Cattrace
