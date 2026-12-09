import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.TensorChainLetters

/-!
# `X ⊗ (a chain)` letter by letter: one more step lemma — two letters carried under the first one

Generic module of brick TΞ (`lem_three_block_xi_lower_normal_form`, bridges of the cuts M1 and M3; G3 hand KT for G2, 2026-12-02). A second
module beside TT's `ThreeBlockXiAssoc.TensorChainLetters` (frozen), which it imports; nothing of it is restated.

The two `Half₁` bridges (`xiFrontHalf₁_eq`, `xiBackHalf₁_eq`) open a five-letter word `l₁ … l₅` letter by letter while two further letters
`a`, `b` stand to its right and stay split. In the bicategory this is, at each letter, the re-bracketing

    assocTwoIso f g a b : ((f ≫ g) ≫ a) ≫ b ≅ f ≫ ((g ≫ a) ≫ b)        (`(α_ f g a) ▷ b`, then `α_ f (g ≫ a) b`),

and under `− ⊗ W` (resp. `X ⊗ −`) it is, between tensorators, the same re-bracketing of the image letters:

* (F5) `tensorRightIso₁₁_assocTwoIso`, `tensorLeftIso₁₁_assocTwoIso`: the tensorators `((f ≫ g) ≫ a, b)`, `(f ≫ g, a)`, `(f, g)` inverted,
  `assocTwoIso` of the image letters, the tensorators `(g, a)` — under `f ◁ (− ▷ b)` — , `(g ≫ a, b)`, `(f, (g ≫ a) ≫ b)`.

Why a lemma of its own: the step lemma (F3) for one associator leaves the tensorator `(g, a)` under `(f ◁ −) ▷ b`, and the next letter
inverts it under `f ◁ (− ▷ b)`; the two forms differ by an associator, so the pair does not cancel by rewriting. In (F5) the pair
`(f, g ≫ a)` cancels inside the proof and the statement has `(g, a)` where the next letter finds it.
Proof pattern of TT (`lean/.sandbox/G3/sigma_txi_eng_TT/fmod/scratch_BTL.lean`): the step lemmas (F1)–(F3), `Iso.ext`, the cancellation
of the adjacent inverse pair, `bicategory`. Binder of TT's module, `[BraidedMonoidalBicategoryStructWeak B]`.
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory

namespace Cattrace

namespace MonoidalBicategory

/-- The re-bracketing `((f ≫ g) ≫ a) ≫ b ≅ f ≫ ((g ≫ a) ≫ b)` of a bicategory: the letters `a`, `b` carried under the first letter `f`
(`(α_ f g a) ▷ b`, then `α_ f (g ≫ a) b`). -/
def assocTwoIso {C : Type u₁} [Bicategory.{w₁, v₁} C] {A₀ A₁ A₂ A₃ A₄ : C} (f : A₀ ⟶ A₁) (g : A₁ ⟶ A₂) (a : A₂ ⟶ A₃) (b : A₃ ⟶ A₄) :
    ((f ≫ g) ≫ a) ≫ b ≅ f ≫ (g ≫ a) ≫ b :=
  whiskerRightIso (α_ f g a) b ≪≫ α_ f (g ≫ a) b

end MonoidalBicategory

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- (F5) `− ⊗ W` of `assocTwoIso f g a b`: the tensorators of `((f ≫ g) ≫ a, b)`, `(f ≫ g, a)`, `(f, g)` inverted, the re-bracketing of the
image letters, the tensorators of `(g, a)` (under `f ◁ (− ▷ b)`), `(g ≫ a, b)`, `(f, (g ≫ a) ≫ b)`. Proof: (F1)–(F3); the pair
`(f, g ≫ a)` cancels; coherence. -/
theorem tensorRightIso₁₁_assocTwoIso {A₀ A₁ A₂ A₃ A₄ : B} (f : A₀ ⟶ A₁) (g : A₁ ⟶ A₂) (a : A₂ ⟶ A₃) (b : A₃ ⟶ A₄) (W : B) :
    tensorRightIso₁₁ (assocTwoIso f g a b) W =
      (tensorRightComp ((f ≫ g) ≫ a) b W).symm ≪≫
        whiskerRightIso ((tensorRightComp (f ≫ g) a W).symm ≪≫ whiskerRightIso (tensorRightComp f g W).symm (a ⊗ₘ 𝟙 W)) (b ⊗ₘ 𝟙 W) ≪≫
        assocTwoIso (f ⊗ₘ 𝟙 W) (g ⊗ₘ 𝟙 W) (a ⊗ₘ 𝟙 W) (b ⊗ₘ 𝟙 W) ≪≫
        whiskerLeftIso (f ⊗ₘ 𝟙 W) (whiskerRightIso (tensorRightComp g a W) (b ⊗ₘ 𝟙 W) ≪≫ tensorRightComp (g ≫ a) b W) ≪≫
        tensorRightComp f ((g ≫ a) ≫ b) W := by
  simp only [assocTwoIso, tensorRightIso₁₁_trans_weak, tensorRightIso₁₁_whiskerRightIso, tensorRightIso₁₁_associator]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Iso.hom_inv_id_assoc,
    ← comp_whiskerRight_assoc, Iso.hom_inv_id, Category.comp_id]
  bicategory

/-- (F5) `X ⊗ −` of `assocTwoIso f g a b` (the left twin of `tensorRightIso₁₁_assocTwoIso`). -/
theorem tensorLeftIso₁₁_assocTwoIso (X : B) {A₀ A₁ A₂ A₃ A₄ : B} (f : A₀ ⟶ A₁) (g : A₁ ⟶ A₂) (a : A₂ ⟶ A₃) (b : A₃ ⟶ A₄) :
    tensorLeftIso₁₁ X (assocTwoIso f g a b) =
      (tensorLeftComp X ((f ≫ g) ≫ a) b).symm ≪≫
        whiskerRightIso ((tensorLeftComp X (f ≫ g) a).symm ≪≫ whiskerRightIso (tensorLeftComp X f g).symm (𝟙 X ⊗ₘ a)) (𝟙 X ⊗ₘ b) ≪≫
        assocTwoIso (𝟙 X ⊗ₘ f) (𝟙 X ⊗ₘ g) (𝟙 X ⊗ₘ a) (𝟙 X ⊗ₘ b) ≪≫
        whiskerLeftIso (𝟙 X ⊗ₘ f) (whiskerRightIso (tensorLeftComp X g a) (𝟙 X ⊗ₘ b) ≪≫ tensorLeftComp X (g ≫ a) b) ≪≫
        tensorLeftComp X f ((g ≫ a) ≫ b) := by
  simp only [assocTwoIso, tensorLeftIso₁₁_trans, tensorLeftIso₁₁_whiskerRightIso, tensorLeftIso₁₁_associator]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Iso.hom_inv_id_assoc,
    ← comp_whiskerRight_assoc, Iso.hom_inv_id, Category.comp_id]
  bicategory

end BraidedMonoidalBicategory

end Cattrace
