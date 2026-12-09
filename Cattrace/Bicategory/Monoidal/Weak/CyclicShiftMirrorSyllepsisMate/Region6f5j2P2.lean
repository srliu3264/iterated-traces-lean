import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5j2P1

/-!
# Mirror junction JT-2ᵐ: the path chain on its window — the sub-chain `cyclicShiftMirrorBCSeven`

Part module of the mirror junction JT-2ᵐ, `bJunctionMirror₂` (statement G1 hand BB3, Region6f₅j₂ᵐ; proof G1 hand LA2, 2026-12-02;
`lem_cyclic_shift_braiding_syllepsis_compat_mirror`). The chains of Region6f₅j₀ᵐ run on a word of twenty-one letters, but their cells act
only on the thirteen letters from `(S ⊗ b_{R',S'}) ⊗ R` to `R ⊗ (S ⊗ b_{S',R'})`; the three letters of `cyclicShiftMirrorBHPre₃'` in front and
the five letters of `cyclicShiftMirrorBHTail` behind are context. The moves of the junction (Region6f5j2M1 and the following modules
of this directory) are equations of `⊗≫`-blocks on the window; this module carries a chain to its block on the window, whiskered by
the context. Coherence only (the same cells in the same order); it is cut so that no coherence call sees all the cells on the long
word: first the chain with its sub-chains as atoms, then the cells on the window.
This module: `bJunctionMirror₂_seven_flat` — `cyclicShiftMirrorBCSeven` is its six cells on the five letters in front of `cyclicShiftMirrorBHTail`
(coherence on ten letters).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `cyclicShiftMirrorBCSeven` as its six cells on its five letters, in front of `cyclicShiftMirrorBHTail`. -/
theorem bJunctionMirror₂_seven_flat (R R' S S' : B) :
    (cyclicShiftMirrorBCSeven R R' S S').hom =
      (𝟙 _ ⊗≫ (𝟙 (((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) ⊗≫
            (((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) ◁ ((pentagonator R S S' R').hom ▷ ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')))) ⊗≫
            (assocNat (braid S R) (𝟙 S') (𝟙 R')).hom ▷ (assoc R S (S' ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) ⊗≫
            (assoc (S ⊗ R) S' R') ◁ ((tensorIdRight (braid S R) S' R').hom ▷ (assoc R S (S' ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')))) ⊗≫
            (assoc (S ⊗ R) S' R' ≫ (braid S R ⊗ₘ 𝟙 (S' ⊗ R'))) ◁ ((assocNat (𝟙 R) (𝟙 S) (braid S' R')).inv) ⊗≫
            (assoc (S ⊗ R) S' R' ≫ (braid S R ⊗ₘ 𝟙 (S' ⊗ R'))) ◁ ((tensorIdLeft R S (braid S' R')).hom ▷ (assoc R S (R' ⊗ S'))) ⊗≫
            (assoc (S ⊗ R) S' R') ◁ ((braidInterchange S S' R R').hom ▷ (assoc R S (R' ⊗ S'))) ⊗≫
            𝟙 (assoc (S ⊗ R) S' R' ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (braid S R ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc R S (R' ⊗ S'))) ▷ ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ⊗≫ 𝟙 _ :
        cyclicShiftMirrorBCSeven₀ R R' S S' ⟶ cyclicShiftMirrorBCSeven₁ R R' S S') := by
  unfold cyclicShiftMirrorBCSeven
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
