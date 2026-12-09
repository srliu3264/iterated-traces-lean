import Cattrace.Bicategory.Monoidal.Weak.ShadowThreeBlockSwapsComposeUpper.TransportTopJunction
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCellsNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps

/-!
# The right tetrahedron T2 of (Σ), region F3: the round trip of `a_{Y',Y,−}` on the right side

DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) of `lem_three_block_cyclic_shift_compat_weak`), part
`TetraRight/FrontTailSlide` of the front-tail identity `tetraRight_front_tail` (G3 hand PX for G2's hand t2, 2026-12-02; text protocol).

On the right side of the front-tail identity the associator `a_{A,Y,C₀}` is inserted with its inverse (inverse counit), carried across two letters
`A ⊗ (Y ⊗ f₁)`, `A ⊗ (Y ⊗ f₂)` by the naturality of `a` (the left tail's (t2), (t3)), removed at the end (inverse unit, (t4)); the two letters
`(A ⊗ Y) ⊗ f₁`, `(A ⊗ Y) ⊗ f₂` are merged and replaced along `κ : f₁ ≫ f₂ ≅ ψ` ((a1), (a2)), and the inverse associator is carried back across
`(A ⊗ Y) ⊗ ψ` by the naturality of `a•` (the lower tail cell's second and third cells). The round trip is the identity up to the tensorators:

* `mate_paste_two` (plain bicategory): the mate of two pasted squares is the pasting of the mates (three interchanges, the inverted right zigzag
  of the middle equivalence);
* `assocNat_inv_tensorIdLeft_mate`: the mate of `a_{(𝟙,𝟙,h)}⁻¹ ; tensorIdLeft` is `a•_{(𝟙,𝟙,h)} ; tensorIdLeft` (`assocInvNat_hom_mate`, one
  interchange);
* `assocSlide_roundTrip`: the round trip, by the two lemmas above, the landed `assocInvNat_tensorIdLeft_comp` (the cell at a composite),
  `assocInvNat_natural_third` and `tensorIdLeft_natural_weak` (naturality in the 2-cell `κ`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

section Generic

variable {C : Type u} [Bicategory.{w, v} C] {P₀ P₁ P₂ Q₀ Q₁ Q₂ : C}
  {a₀ : P₀ ⟶ Q₀} {a₀' : Q₀ ⟶ P₀} {a₁ : P₁ ⟶ Q₁} {a₁' : Q₁ ⟶ P₁} {a₂ : P₂ ⟶ Q₂} {a₂' : Q₂ ⟶ P₂}

/-- **The mate of two pasted squares is the pasting of the mates.** For squares `n₁ : a₀ ≫ x₁ ⟶ y₁ ≫ a₁`, `n₂ : a₁ ≫ x₂ ⟶ y₂ ≫ a₂` between
equivalences `aᵢ` (inverse counit `ε₀⁻¹` in front, inverse unit `η₂⁻¹` at the end), the mate of the pasting is the mate of `n₂` behind `x₁`
followed by the mate of `n₁` in front of `y₂`; the inverse counit and the inverse unit of `a₁` that the two mates carry cancel by the inverted
right zigzag `tri` of `a₁`. -/
theorem mate_paste_two (ε₀ : a₀' ≫ a₀ ≅ 𝟙 Q₀) (η₁ : 𝟙 P₁ ≅ a₁ ≫ a₁') (ε₁ : a₁' ≫ a₁ ≅ 𝟙 Q₁) (η₂ : 𝟙 P₂ ≅ a₂ ≫ a₂')
    (tri : a₁ ◁ ε₁.inv ≫ (α_ a₁ a₁' a₁).inv ≫ η₁.inv ▷ a₁ = (ρ_ a₁).hom ≫ (λ_ a₁).inv)
    {x₁ : Q₀ ⟶ Q₁} {x₂ : Q₁ ⟶ Q₂} {y₁ : P₀ ⟶ P₁} {y₂ : P₁ ⟶ P₂} (n₁ : a₀ ≫ x₁ ⟶ y₁ ≫ a₁) (n₂ : a₁ ≫ x₂ ⟶ y₂ ≫ a₂) :
    (𝟙 _ ⊗≫ ε₀.inv ▷ (x₁ ≫ x₂ ≫ a₂') ⊗≫ a₀' ◁ (n₁ ▷ (x₂ ≫ a₂')) ⊗≫ (a₀' ≫ y₁) ◁ (n₂ ▷ a₂') ⊗≫ (a₀' ≫ y₁ ≫ y₂) ◁ η₂.inv ⊗≫ 𝟙 _ :
      x₁ ≫ x₂ ≫ a₂' ⟶ a₀' ≫ y₁ ≫ y₂) =
      𝟙 _ ⊗≫
        x₁ ◁ (𝟙 _ ⊗≫ ε₁.inv ▷ (x₂ ≫ a₂') ⊗≫ a₁' ◁ (n₂ ▷ a₂') ⊗≫ (a₁' ≫ y₂) ◁ η₂.inv ⊗≫ 𝟙 _ : x₂ ≫ a₂' ⟶ a₁' ≫ y₂) ⊗≫
        (𝟙 _ ⊗≫ ε₀.inv ▷ (x₁ ≫ a₁') ⊗≫ a₀' ◁ (n₁ ▷ a₁') ⊗≫ (a₀' ≫ y₁) ◁ η₁.inv ⊗≫ 𝟙 _ : x₁ ≫ a₁' ⟶ a₀' ≫ y₁) ▷ y₂ ⊗≫ 𝟙 _ := by
  symm
  calc _ = 𝟙 _ ⊗≫
          (𝟙 _ ◁ (x₁ ◁ (𝟙 _ ⊗≫ ε₁.inv ▷ (x₂ ≫ a₂') ⊗≫ a₁' ◁ (n₂ ▷ a₂') ⊗≫ (a₁' ≫ y₂) ◁ η₂.inv ⊗≫ 𝟙 _ : x₂ ≫ a₂' ⟶ a₁' ≫ y₂)) ≫
            ε₀.inv ▷ (x₁ ≫ a₁' ≫ y₂)) ⊗≫
          a₀' ◁ (n₁ ▷ (a₁' ≫ y₂)) ⊗≫ (a₀' ≫ y₁) ◁ (η₁.inv ▷ y₂) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          (ε₀.inv ▷ (x₁ ≫ x₂ ≫ a₂') ≫
            (a₀' ≫ a₀) ◁ (x₁ ◁ (𝟙 _ ⊗≫ ε₁.inv ▷ (x₂ ≫ a₂') ⊗≫ a₁' ◁ (n₂ ▷ a₂') ⊗≫ (a₁' ≫ y₂) ◁ η₂.inv ⊗≫ 𝟙 _ : x₂ ≫ a₂' ⟶ a₁' ≫ y₂))) ⊗≫
          a₀' ◁ (n₁ ▷ (a₁' ≫ y₂)) ⊗≫ (a₀' ≫ y₁) ◁ (η₁.inv ▷ y₂) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ ε₀.inv ▷ (x₁ ≫ x₂ ≫ a₂') ⊗≫
          a₀' ◁ ((a₀ ≫ x₁) ◁ (𝟙 _ ⊗≫ ε₁.inv ▷ (x₂ ≫ a₂') ⊗≫ a₁' ◁ (n₂ ▷ a₂') ⊗≫ (a₁' ≫ y₂) ◁ η₂.inv ⊗≫ 𝟙 _ : x₂ ≫ a₂' ⟶ a₁' ≫ y₂) ≫
            n₁ ▷ (a₁' ≫ y₂)) ⊗≫
          (a₀' ≫ y₁) ◁ (η₁.inv ▷ y₂) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ε₀.inv ▷ (x₁ ≫ x₂ ≫ a₂') ⊗≫
          a₀' ◁ (n₁ ▷ (x₂ ≫ a₂') ≫
            (y₁ ≫ a₁) ◁ (𝟙 _ ⊗≫ ε₁.inv ▷ (x₂ ≫ a₂') ⊗≫ a₁' ◁ (n₂ ▷ a₂') ⊗≫ (a₁' ≫ y₂) ◁ η₂.inv ⊗≫ 𝟙 _ : x₂ ≫ a₂' ⟶ a₁' ≫ y₂)) ⊗≫
          (a₀' ≫ y₁) ◁ (η₁.inv ▷ y₂) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ ε₀.inv ▷ (x₁ ≫ x₂ ≫ a₂') ⊗≫ a₀' ◁ (n₁ ▷ (x₂ ≫ a₂')) ⊗≫
          (a₀' ≫ y₁) ◁ (a₁ ◁ (ε₁.inv ▷ (x₂ ≫ a₂'))) ⊗≫
          (a₀' ≫ y₁) ◁ ((a₁ ≫ a₁') ◁ (𝟙 _ ⊗≫ n₂ ▷ a₂' ⊗≫ y₂ ◁ η₂.inv ⊗≫ 𝟙 _ : a₁ ≫ x₂ ≫ a₂' ⟶ y₂) ≫ η₁.inv ▷ y₂) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ε₀.inv ▷ (x₁ ≫ x₂ ≫ a₂') ⊗≫ a₀' ◁ (n₁ ▷ (x₂ ≫ a₂')) ⊗≫
          (a₀' ≫ y₁) ◁ (a₁ ◁ (ε₁.inv ▷ (x₂ ≫ a₂'))) ⊗≫
          (a₀' ≫ y₁) ◁ (η₁.inv ▷ (a₁ ≫ x₂ ≫ a₂') ≫ 𝟙 _ ◁ (𝟙 _ ⊗≫ n₂ ▷ a₂' ⊗≫ y₂ ◁ η₂.inv ⊗≫ 𝟙 _ : a₁ ≫ x₂ ≫ a₂' ⟶ y₂)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ ε₀.inv ▷ (x₁ ≫ x₂ ≫ a₂') ⊗≫ a₀' ◁ (n₁ ▷ (x₂ ≫ a₂')) ⊗≫
          (a₀' ≫ y₁) ◁ ((a₁ ◁ ε₁.inv ≫ (α_ a₁ a₁' a₁).inv ≫ η₁.inv ▷ a₁) ▷ (x₂ ≫ a₂')) ⊗≫
          (a₀' ≫ y₁) ◁ (n₂ ▷ a₂') ⊗≫ (a₀' ≫ y₁ ≫ y₂) ◁ η₂.inv ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [tri]; bicategory

end Generic

section Slide

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The mate of `a_{(𝟙,𝟙,h)}⁻¹ ; tensorIdLeft` is `a•_{(𝟙,𝟙,h)} ; tensorIdLeft`: `assocInvNat_hom_mate` (the cell of `a•` is the mate of the cell
of `a`), and the unit constraint `tensorIdLeft A Y h` passes the inverse unit of `a` (one interchange). -/
theorem assocNat_inv_tensorIdLeft_mate (A Y : B) {C C' : B} (h : C ⟶ C') :
    (𝟙 _ ⊗≫ (assocCounit A Y C).inv ▷ ((𝟙 A ⊗ₘ (𝟙 Y ⊗ₘ h)) ≫ assocInv A Y C') ⊗≫
        assocInv A Y C ◁ (((assocNat (𝟙 A) (𝟙 Y) h).inv ≫ (tensorIdLeft A Y h).hom ▷ assoc A Y C') ▷ assocInv A Y C') ⊗≫
        (assocInv A Y C ≫ (𝟙 (A ⊗ Y) ⊗ₘ h)) ◁ (assocUnit A Y C').inv ⊗≫ 𝟙 _ :
      (𝟙 A ⊗ₘ (𝟙 Y ⊗ₘ h)) ≫ assocInv A Y C' ⟶ assocInv A Y C ≫ (𝟙 (A ⊗ Y) ⊗ₘ h)) =
      (assocInvNat (𝟙 A) (𝟙 Y) h).hom ≫ assocInv A Y C ◁ (tensorIdLeft A Y h).hom := by
  rw [assocInvNat_hom_mate]
  have ex := whisker_exchange (tensorIdLeft A Y h).hom (assocUnit A Y C').inv
  calc _ = 𝟙 _ ⊗≫ (assocCounit A Y C).inv ▷ ((𝟙 A ⊗ₘ (𝟙 Y ⊗ₘ h)) ≫ assocInv A Y C') ⊗≫
          assocInv A Y C ◁ ((assocNat (𝟙 A) (𝟙 Y) h).inv ▷ assocInv A Y C') ⊗≫
          assocInv A Y C ◁ ((tensorIdLeft A Y h).hom ▷ (assoc A Y C' ≫ assocInv A Y C') ≫
            (𝟙 (A ⊗ Y) ⊗ₘ h) ◁ (assocUnit A Y C').inv) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocCounit A Y C).inv ▷ ((𝟙 A ⊗ₘ (𝟙 Y ⊗ₘ h)) ≫ assocInv A Y C') ⊗≫
          assocInv A Y C ◁ ((assocNat (𝟙 A) (𝟙 Y) h).inv ▷ assocInv A Y C') ⊗≫
          assocInv A Y C ◁ (((𝟙 A ⊗ₘ 𝟙 Y) ⊗ₘ h) ◁ (assocUnit A Y C').inv ≫ (tensorIdLeft A Y h).hom ▷ 𝟙 _) ⊗≫ 𝟙 _ := by
        rw [← ex]
    _ = _ := by
        bicategory

/-- **The round trip of the associator on the right side.** The mate of the two pasted cells `a_{(𝟙,𝟙,f₁)}⁻¹ ; tensorIdLeft`,
`a_{(𝟙,𝟙,f₂)}⁻¹ ; tensorIdLeft`, the merge of `(A ⊗ Y) ⊗ f₁`, `(A ⊗ Y) ⊗ f₂`, the replacement along `κ : f₁ ≫ f₂ ≅ ψ`, and the cell of `a•` at `ψ`
inverted (with `tensorIdLeft⁻¹`) compose to the cell `A ⊗ (Y ⊗ f₁)`, `A ⊗ (Y ⊗ f₂)` ⟶ `A ⊗ (Y ⊗ ψ)` of the tensorators and `κ`, whiskered by
`a•_{A,Y,C₂}`. -/
theorem assocSlide_roundTrip (A Y : B) {C₀ C₁ C₂ : B} (f₁ : C₀ ⟶ C₁) (f₂ : C₁ ⟶ C₂) {ψ : C₀ ⟶ C₂} (κ : f₁ ≫ f₂ ≅ ψ) :
    (𝟙 _ ⊗≫ (assocCounit A Y C₀).inv ▷ ((𝟙 A ⊗ₘ (𝟙 Y ⊗ₘ f₁)) ≫ (𝟙 A ⊗ₘ (𝟙 Y ⊗ₘ f₂)) ≫ assocInv A Y C₂) ⊗≫
          assocInv A Y C₀ ◁ (((assocNat (𝟙 A) (𝟙 Y) f₁).inv ≫ (tensorIdLeft A Y f₁).hom ▷ assoc A Y C₁) ▷
            ((𝟙 A ⊗ₘ (𝟙 Y ⊗ₘ f₂)) ≫ assocInv A Y C₂)) ⊗≫
          (assocInv A Y C₀ ≫ (𝟙 (A ⊗ Y) ⊗ₘ f₁)) ◁
            (((assocNat (𝟙 A) (𝟙 Y) f₂).inv ≫ (tensorIdLeft A Y f₂).hom ▷ assoc A Y C₂) ▷ assocInv A Y C₂) ⊗≫
          (assocInv A Y C₀ ≫ (𝟙 (A ⊗ Y) ⊗ₘ f₁) ≫ (𝟙 (A ⊗ Y) ⊗ₘ f₂)) ◁ (assocUnit A Y C₂).inv ⊗≫ 𝟙 _ :
        (𝟙 A ⊗ₘ (𝟙 Y ⊗ₘ f₁)) ≫ (𝟙 A ⊗ₘ (𝟙 Y ⊗ₘ f₂)) ≫ assocInv A Y C₂ ⟶
          assocInv A Y C₀ ≫ (𝟙 (A ⊗ Y) ⊗ₘ f₁) ≫ (𝟙 (A ⊗ Y) ⊗ₘ f₂)) ⊗≫
        assocInv A Y C₀ ◁ (tensorLeftComp (A ⊗ Y) f₁ f₂).hom ⊗≫
        assocInv A Y C₀ ◁ (tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ Y)) ×ₘ κ.hom) ⊗≫
        assocInv A Y C₀ ◁ (tensorIdLeft A Y ψ).inv ⊗≫ (assocInvNat (𝟙 A) (𝟙 Y) ψ).inv =
      𝟙 _ ⊗≫
        ((tensorLeftComp A (𝟙 Y ⊗ₘ f₁) (𝟙 Y ⊗ₘ f₂)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (tensorLeftComp Y f₁ f₂).hom) ≫
          (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ κ.hom))) ▷ assocInv A Y C₂ ⊗≫ 𝟙 _ := by
  have hp := mate_paste_two (assocCounit A Y C₀) (assocUnit A Y C₁) (assocCounit A Y C₁) (assocUnit A Y C₂)
    (assocCounit_inv_assocUnit_inv_right A Y C₁)
    ((assocNat (𝟙 A) (𝟙 Y) f₁).inv ≫ (tensorIdLeft A Y f₁).hom ▷ assoc A Y C₁)
    ((assocNat (𝟙 A) (𝟙 Y) f₂).inv ≫ (tensorIdLeft A Y f₂).hom ▷ assoc A Y C₂)
  rw [assocNat_inv_tensorIdLeft_mate, assocNat_inv_tensorIdLeft_mate] at hp
  have hc := assocInvNat_tensorIdLeft_comp A Y f₁ f₂
  have hn := assocInvNat_natural_third A Y κ.hom
  have ht := tensorIdLeft_natural_weak A Y κ.hom
  have e : (tensorFun B).map₂ (a := (A, Y ⊗ C₀)) (b := (A, Y ⊗ C₂)) (𝟙 (𝟙 A) ×ₘ (tensorLeftComp Y f₁ f₂).hom) ≫
      (tensorFun B).map₂ (a := (A, Y ⊗ C₀)) (b := (A, Y ⊗ C₂)) (𝟙 (𝟙 A) ×ₘ (tensorLeftComp Y f₁ f₂).inv) = 𝟙 _ :=
    ((tensorFun B).map₂Iso (a := (A, Y ⊗ C₀)) (b := (A, Y ⊗ C₂))
      (Iso.prod (C := A ⟶ A) (D := Y ⊗ C₀ ⟶ Y ⊗ C₂) (Iso.refl (𝟙 A)) (tensorLeftComp Y f₁ f₂))).hom_inv_id
  have hT : ((tensorLeftComp A (𝟙 Y ⊗ₘ f₁) (𝟙 Y ⊗ₘ f₂)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (tensorLeftComp Y f₁ f₂).hom)) ≫
      ((tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (tensorLeftComp Y f₁ f₂).inv) ≫ (tensorLeftComp A (𝟙 Y ⊗ₘ f₁) (𝟙 Y ⊗ₘ f₂)).inv) = 𝟙 _ := by
    simp only [Category.assoc]
    rw [reassoc_of% e, Iso.hom_inv_id]
  have h2 : ((assocInvNat (𝟙 A) (𝟙 Y) (f₁ ≫ f₂)).hom ≫ assocInv A Y C₀ ◁ (tensorIdLeft A Y (f₁ ≫ f₂)).hom) ≫
        assocInv A Y C₀ ◁ (tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ Y)) ×ₘ κ.hom) =
      (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ κ.hom)) ▷ assocInv A Y C₂ ≫
        ((assocInvNat (𝟙 A) (𝟙 Y) ψ).hom ≫ assocInv A Y C₀ ◁ (tensorIdLeft A Y ψ).hom) := by
    simp only [Category.assoc]
    rw [← Bicategory.whiskerLeft_comp, ← ht, Bicategory.whiskerLeft_comp, ← Category.assoc, ← hn]
    simp only [Category.assoc]
  have h3 : ((assocInvNat (𝟙 A) (𝟙 Y) ψ).hom ≫ assocInv A Y C₀ ◁ (tensorIdLeft A Y ψ).hom) ≫
      assocInv A Y C₀ ◁ (tensorIdLeft A Y ψ).inv ≫ (assocInvNat (𝟙 A) (𝟙 Y) ψ).inv = 𝟙 _ := by
    simp only [Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id]
  rw [hp]
  calc _ = 𝟙 _ ⊗≫
          (((tensorLeftComp A (𝟙 Y ⊗ₘ f₁) (𝟙 Y ⊗ₘ f₂)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (tensorLeftComp Y f₁ f₂).hom)) ≫
            ((tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (tensorLeftComp Y f₁ f₂).inv) ≫ (tensorLeftComp A (𝟙 Y ⊗ₘ f₁) (𝟙 Y ⊗ₘ f₂)).inv)) ▷
            assocInv A Y C₂ ⊗≫
          (𝟙 A ⊗ₘ (𝟙 Y ⊗ₘ f₁)) ◁ ((assocInvNat (𝟙 A) (𝟙 Y) f₂).hom ≫ assocInv A Y C₁ ◁ (tensorIdLeft A Y f₂).hom) ⊗≫
          ((assocInvNat (𝟙 A) (𝟙 Y) f₁).hom ≫ assocInv A Y C₀ ◁ (tensorIdLeft A Y f₁).hom) ▷ (𝟙 (A ⊗ Y) ⊗ₘ f₂) ⊗≫
          assocInv A Y C₀ ◁ (tensorLeftComp (A ⊗ Y) f₁ f₂).hom ⊗≫
          assocInv A Y C₀ ◁ (tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ Y)) ×ₘ κ.hom) ⊗≫
          assocInv A Y C₀ ◁ (tensorIdLeft A Y ψ).inv ⊗≫ (assocInvNat (𝟙 A) (𝟙 Y) ψ).inv := by
        rw [hT]; bicategory
    _ = 𝟙 _ ⊗≫
          ((tensorLeftComp A (𝟙 Y ⊗ₘ f₁) (𝟙 Y ⊗ₘ f₂)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (tensorLeftComp Y f₁ f₂).hom)) ▷
            assocInv A Y C₂ ⊗≫
          (((assocInvNat (𝟙 A) (𝟙 Y) (f₁ ≫ f₂)).hom ≫ assocInv A Y C₀ ◁ (tensorIdLeft A Y (f₁ ≫ f₂)).hom) ≫
            assocInv A Y C₀ ◁ (tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ Y)) ×ₘ κ.hom)) ⊗≫
          assocInv A Y C₀ ◁ (tensorIdLeft A Y ψ).inv ⊗≫ (assocInvNat (𝟙 A) (𝟙 Y) ψ).inv := by
        rw [hc]; bicategory
    _ = 𝟙 _ ⊗≫
          ((tensorLeftComp A (𝟙 Y ⊗ₘ f₁) (𝟙 Y ⊗ₘ f₂)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (tensorLeftComp Y f₁ f₂).hom)) ▷
            assocInv A Y C₂ ⊗≫
          ((tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ κ.hom)) ▷ assocInv A Y C₂ ≫
            ((assocInvNat (𝟙 A) (𝟙 Y) ψ).hom ≫ assocInv A Y C₀ ◁ (tensorIdLeft A Y ψ).hom)) ⊗≫
          assocInv A Y C₀ ◁ (tensorIdLeft A Y ψ).inv ⊗≫ (assocInvNat (𝟙 A) (𝟙 Y) ψ).inv := by
        rw [h2]
    _ = 𝟙 _ ⊗≫
          ((tensorLeftComp A (𝟙 Y ⊗ₘ f₁) (𝟙 Y ⊗ₘ f₂)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (tensorLeftComp Y f₁ f₂).hom) ≫
            (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ κ.hom))) ▷ assocInv A Y C₂ ⊗≫
          (((assocInvNat (𝟙 A) (𝟙 Y) ψ).hom ≫ assocInv A Y C₀ ◁ (tensorIdLeft A Y ψ).hom) ≫
            assocInv A Y C₀ ◁ (tensorIdLeft A Y ψ).inv ≫ (assocInvNat (𝟙 A) (𝟙 Y) ψ).inv) := by
        bicategory
    _ = _ := by
        rw [h3]

end Slide

end Cattrace.BraidedMonoidalBicategory
