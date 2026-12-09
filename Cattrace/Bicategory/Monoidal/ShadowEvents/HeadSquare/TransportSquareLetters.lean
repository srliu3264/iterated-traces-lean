import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.TensorChainLetters
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Struct

/-!
# A box passing a word under `X ⊗ −`, letter by letter

Two definitions and three theorems, proved, no `sorry` (proved by SHEAF G3 hand CA for G4, 2026-12-02). Generic: a 0-cell `X`,
1-cells as letters, 2-isomorphisms as cells; no datum, no event.

`U_X` is the identity 1-cell; `tensorLeftComp X f g : (U_X ⊗ f) ⊙ (U_X ⊗ g) ≅ U_X ⊗ (f ⊙ g)` is the tensorator of `U_X ⊗ −`, and
`tensorLeftIso₁₁ X θ` is `U_X ⊗ θ` for a 2-isomorphism `θ`. A box `n` PASSES a 1-cell `g` by a 2-isomorphism `π : g ⊙ n ≅ n₁ ⊙ g'`. The
LETTER FORM of the pass under `X ⊗ −` is `tensorLeftComp X g n`, then `U_X ⊗ π`, then the inverse of `tensorLeftComp X n₁ g'`: a 2-cell
`(U_X ⊗ g) ⊙ (U_X ⊗ n) ⟹ (U_X ⊗ n₁) ⊙ (U_X ⊗ g')`.

* `headTransportSquare_whiskerLeft₂_hom_inv f g η` — over any bicategory: `f ◁ g ◁ η.hom` followed by `f ◁ g ◁ η.inv` is the identity
  2-cell of `f ⊙ g ⊙ h`, for `η : h ≅ k`. The same fact as `Cattrace.MonoidalBicategory.a2_whiskerLeft₂_hom_inv`
  (`Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkRegroupTensorNest`), restated here because that module is not in this module's
  import closure.
* `headTransportSquarePass πg πf : (f ⊙ g) ⊙ n ≅ n₂ ⊙ (f' ⊙ g')` — the pass of a composite: the pass `πg : g ⊙ n ≅ n₁ ⊙ g'` under `f`, then
  the pass `πf : f ⊙ n₁ ≅ n₂ ⊙ f'` before `g'`, between three associators of the bicategory.
* `headTransportSquare_passComp X πg πf` — the letter form of `headTransportSquarePass πg πf`, between the tensorator of `(f, g)`
  (whiskered by `U_X ⊗ n`) and the inverse tensorator of `(f', g')` (whiskered by `U_X ⊗ n₂`), is the letter form of `πg` under
  `U_X ⊗ f` followed by the letter form of `πf` before `U_X ⊗ g'`, with three associators between.
* `headTransportSquareEnter π e : (ρ ⊙ s₀ ⊙ t) ⊙ n ≅ ρ ⊙ σ ⊙ w` — the box enters the word `ρ ⊙ (s₀ ⊙ t)` from behind: it passes `t` by
  `π : t ⊙ n ≅ n₃ ⊙ w` and merges with `s₀` by `e : s₀ ⊙ n₃ ≅ σ`; the letter `ρ` is not passed.
* `headTransportSquare_outer X m π e` — `U_X ⊗ (m ◁ headTransportSquareEnter π e)` followed by the split of `U_X ⊗ (m ⊙ ρ ⊙ σ ⊙ w)` into
  the four letters `U_X ⊗ m`, `U_X ⊗ ρ`, `U_X ⊗ σ`, `U_X ⊗ w` (nested inverse tensorators) equals: the split of
  `U_X ⊗ (m ⊙ (ρ ⊙ s₀ ⊙ t) ⊙ n)` into the five letters of `m`, `ρ`, `s₀`, `t`, `n`; then the letter form of `π` behind the first three
  letters; then `tensorLeftComp X s₀ n₃` followed by `U_X ⊗ e`, behind the first two letters and before `U_X ⊗ w`.

**The class.** The four declarations about `X ⊗ −` are typed over and bind `BraidedMonoidalBicategoryStructWeak`, the class of the
landed lemmas they use; no braiding occurs in them. The first theorem is over an arbitrary bicategory.

**Proof.** The step lemmas of `tensorLeftIso₁₁` in `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.TensorChainLetters` —
`tensorLeftIso₁₁_trans`, `tensorLeftIso₁₁_symm`, `tensorLeftIso₁₁_whiskerLeftIso`, `tensorLeftIso₁₁_whiskerRightIso`,
`tensorLeftIso₁₁_associator` — turn `U_X ⊗ (chain)` into the cells `U_X ⊗ −` between tensorators; the adjacent tensorator pairs cancel
(the last pair of `headTransportSquare_outer` by the first theorem); what is left is coherence of the bicategory. `tensorLeftIso₁₁` is
defined in `Cattrace.Bicategory.Monoidal.Weak.Sylleptic`, `tensorLeftComp` in `Cattrace.Bicategory.Monoidal.Struct`.

**The consumer.** `headTransportSquare_letters` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.TransportSquareBox`), with
`X = dR.dual` and the box `N` of the upper shadow word passing the sink half of the zigzag and merging with its source.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- An inverse pair under two left whiskerings cancels (the form in which the last tensorator pair of `headTransportSquare_outer`
stands). The same fact as `Cattrace.MonoidalBicategory.a2_whiskerLeft₂_hom_inv`
(`Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkRegroupTensorNest`), restated here because that module is not in this module's
import closure. -/
theorem headTransportSquare_whiskerLeft₂_hom_inv {C : Type u} [Bicategory.{w, v} C] {a b c d : C} (f : a ⟶ b) (g : b ⟶ c)
    {h k : c ⟶ d} (η : h ≅ k) : f ◁ g ◁ η.hom ≫ f ◁ g ◁ η.inv = 𝟙 (f ≫ g ≫ h) := by
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, whiskerLeft_id]

/-- The pass of a composite: `π_g : g ⊙ n ≅ n₁ ⊙ g'`, then `π_f : f ⊙ n₁ ≅ n₂ ⊙ f'`. -/
def headTransportSquarePass {A₀ A₁ A₂ A₃ A₄ A₅ : B} {f : A₀ ⟶ A₁} {g : A₁ ⟶ A₂} {n : A₂ ⟶ A₃} {n₁ : A₁ ⟶ A₄} {g' : A₄ ⟶ A₃}
    {n₂ : A₀ ⟶ A₅} {f' : A₅ ⟶ A₄} (πg : g ≫ n ≅ n₁ ≫ g') (πf : f ≫ n₁ ≅ n₂ ≫ f') : (f ≫ g) ≫ n ≅ n₂ ≫ (f' ≫ g') :=
  α_ f g n ≪≫ whiskerLeftIso f πg ≪≫ (α_ f n₁ g').symm ≪≫ whiskerRightIso πf g' ≪≫ α_ n₂ f' g'

/-- **The pass of a composite, letter by letter.** -/
theorem headTransportSquare_passComp (X : B) {A₀ A₁ A₂ A₃ A₄ A₅ : B} {f : A₀ ⟶ A₁} {g : A₁ ⟶ A₂} {n : A₂ ⟶ A₃} {n₁ : A₁ ⟶ A₄}
    {g' : A₄ ⟶ A₃} {n₂ : A₀ ⟶ A₅} {f' : A₅ ⟶ A₄} (πg : g ≫ n ≅ n₁ ≫ g') (πf : f ≫ n₁ ≅ n₂ ≫ f') :
    (tensorLeftComp X f g).hom ▷ (𝟙 X ⊗ₘ n) ≫
        ((tensorLeftComp X (f ≫ g) n).hom ≫ (tensorLeftIso₁₁ X (headTransportSquarePass πg πf)).hom ≫
          (tensorLeftComp X n₂ (f' ≫ g')).inv) ≫
        (𝟙 X ⊗ₘ n₂) ◁ (tensorLeftComp X f' g').inv =
      (α_ (𝟙 X ⊗ₘ f) (𝟙 X ⊗ₘ g) (𝟙 X ⊗ₘ n)).hom ≫
        (𝟙 X ⊗ₘ f) ◁ ((tensorLeftComp X g n).hom ≫ (tensorLeftIso₁₁ X πg).hom ≫ (tensorLeftComp X n₁ g').inv) ≫
        (α_ (𝟙 X ⊗ₘ f) (𝟙 X ⊗ₘ n₁) (𝟙 X ⊗ₘ g')).inv ≫
        ((tensorLeftComp X f n₁).hom ≫ (tensorLeftIso₁₁ X πf).hom ≫ (tensorLeftComp X n₂ f').inv) ▷ (𝟙 X ⊗ₘ g') ≫
        (α_ (𝟙 X ⊗ₘ n₂) (𝟙 X ⊗ₘ f') (𝟙 X ⊗ₘ g')).hom := by
  unfold headTransportSquarePass
  simp only [tensorLeftIso₁₁_trans, tensorLeftIso₁₁_whiskerLeftIso, tensorLeftIso₁₁_whiskerRightIso, tensorLeftIso₁₁_symm,
    tensorLeftIso₁₁_associator]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc,
    whiskerLeft_hom_inv, Category.comp_id]

/-- The box entering `ρ ⊙ (s₀ ⊙ t)` from behind: it passes `t` (`π`) and merges with `s₀` (`e`). -/
def headTransportSquareEnter {A₁ A₂ A₃ A₄ A₅ A₆ : B} {ρ : A₁ ⟶ A₂} {s₀ : A₂ ⟶ A₃} {t : A₃ ⟶ A₄} {n : A₄ ⟶ A₅} {n₃ : A₃ ⟶ A₆}
    {w : A₆ ⟶ A₅} {σ : A₂ ⟶ A₆} (π : t ≫ n ≅ n₃ ≫ w) (e : s₀ ≫ n₃ ≅ σ) : (ρ ≫ s₀ ≫ t) ≫ n ≅ ρ ≫ σ ≫ w :=
  α_ ρ (s₀ ≫ t) n ≪≫ whiskerLeftIso ρ (α_ s₀ t n ≪≫ whiskerLeftIso s₀ π ≪≫ (α_ s₀ n₃ w).symm ≪≫ whiskerRightIso e w)

/-- **The box entering a word, letter by letter** (behind a letter `m`). -/
theorem headTransportSquare_outer (X : B) {A₀ A₁ A₂ A₃ A₄ A₅ A₆ : B} (m : A₀ ⟶ A₁) {ρ : A₁ ⟶ A₂} {s₀ : A₂ ⟶ A₃} {t : A₃ ⟶ A₄}
    {n : A₄ ⟶ A₅} {n₃ : A₃ ⟶ A₆} {w : A₆ ⟶ A₅} {σ : A₂ ⟶ A₆} (π : t ≫ n ≅ n₃ ≫ w) (e : s₀ ≫ n₃ ≅ σ) :
    (tensorLeftIso₁₁ X (whiskerLeftIso m (headTransportSquareEnter (ρ := ρ) π e))).hom ≫ (tensorLeftComp X m (ρ ≫ σ ≫ w)).inv ≫
        (𝟙 X ⊗ₘ m) ◁ ((tensorLeftComp X ρ (σ ≫ w)).inv ≫ (𝟙 X ⊗ₘ ρ) ◁ (tensorLeftComp X σ w).inv) =
      ((tensorLeftComp X m ((ρ ≫ s₀ ≫ t) ≫ n)).inv ≫
        (𝟙 X ⊗ₘ m) ◁ ((tensorLeftComp X (ρ ≫ s₀ ≫ t) n).inv ≫
          ((tensorLeftComp X ρ (s₀ ≫ t)).inv ≫ (𝟙 X ⊗ₘ ρ) ◁ (tensorLeftComp X s₀ t).inv) ▷ (𝟙 X ⊗ₘ n))) ⊗≫
        ((𝟙 X ⊗ₘ m) ≫ (𝟙 X ⊗ₘ ρ) ≫ (𝟙 X ⊗ₘ s₀)) ◁
          ((tensorLeftComp X t n).hom ≫ (tensorLeftIso₁₁ X π).hom ≫ (tensorLeftComp X n₃ w).inv) ⊗≫
        ((𝟙 X ⊗ₘ m) ≫ (𝟙 X ⊗ₘ ρ)) ◁ ((tensorLeftComp X s₀ n₃).hom ≫ (tensorLeftIso₁₁ X e).hom) ▷ (𝟙 X ⊗ₘ w) ⊗≫
        𝟙 ((𝟙 X ⊗ₘ m) ≫ (𝟙 X ⊗ₘ ρ) ≫ (𝟙 X ⊗ₘ σ) ≫ (𝟙 X ⊗ₘ w)) := by
  unfold headTransportSquareEnter
  simp only [tensorLeftIso₁₁_trans, tensorLeftIso₁₁_whiskerLeftIso, tensorLeftIso₁₁_whiskerRightIso, tensorLeftIso₁₁_symm,
    tensorLeftIso₁₁_associator]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc,
    whiskerLeft_hom_inv_assoc, headTransportSquare_whiskerLeft₂_hom_inv, Category.comp_id]
  bicategory

end BraidedMonoidalBicategory

end Cattrace
