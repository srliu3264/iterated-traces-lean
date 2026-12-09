import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenShift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeCompFirst

/-!
# The carrying cell `shiftCell` at a composite `ℓ₁ ⊙ ℓ₂`

For the evaluation link's (I') cut (node `lem_three_block_openings_eval_link_post_structural`, rightB): et's `shiftCell ℓ g` (`EvalGenShift`,
the slot block `a ⊙ (U ⊗ (U ⊗ g)) ⊙ (U ⊗ R)` carried past `ℓ : X' ⊗ X ⟶ Y' ⊗ Y`) is functorial in `ℓ`: at `ℓ₁ ⊙ ℓ₂` it is `shiftCell ℓ₁ g`
then `shiftCell ℓ₂ g` with the tensorator `tensorRightComp ℓ₁ ℓ₂ A` merging the two boxes behind (`shiftCell_comp`; statement rightB's,
verbatim). Proof: `shiftCell` unfolded, `R`'s naturality and the interchange at the composite (`runitNat_comp_inv`,
`blockInterchange_comp_hom`), the tensorator `tensorRightComp ℓ₁ ℓ₂ I` and the window `evalWindow Y' Y g` cancelling in the middle, and two
exchanges of disjoint letters. G2 hand cb, 2026-11-14.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **`shiftCell` at a composite**: the slot block passes `ℓ₁ ⊙ ℓ₂` by passing `ℓ₁`, then `ℓ₂`, the two boxes `ℓ₁ ⊗ U_A`, `ℓ₂ ⊗ U_A` merged
behind by `tensorRightComp ℓ₁ ℓ₂ A`. -/
theorem shiftCell_comp {X' X Y' Y Z' Z A : B} (ℓ₁ : X' ⊗ X ⟶ Y' ⊗ Y) (ℓ₂ : Y' ⊗ Y ⟶ Z' ⊗ Z) (g : A ⟶ unitObj B) :
    shiftCell (ℓ₁ ≫ ℓ₂) g =
      𝟙 _ ⊗≫ shiftCell ℓ₁ g ▷ ℓ₂ ⊗≫ (ℓ₁ ⊗ₘ 𝟙 A) ◁ shiftCell ℓ₂ g ⊗≫
        (tensorRightComp ℓ₁ ℓ₂ A).hom ▷ (assoc Z' Z A ≫ (𝟙 Z' ⊗ₘ (𝟙 Z ⊗ₘ g)) ≫ (𝟙 Z' ⊗ₘ runit Z)) ⊗≫ 𝟙 _ := by
  have hR := runitNat_comp_inv ℓ₁ ℓ₂
  have hB := blockInterchange_comp_hom ℓ₁ ℓ₂ g
  -- the interchange of `ℓ₁` with `g` and `R`'s naturality at `ℓ₂` act on disjoint letters, as do the merge `tensorRightComp ℓ₁ ℓ₂ A`
  -- and the window at `(Z', Z)`
  have ex1 := whisker_exchange (blockInterchange ℓ₁ g).hom (runitNat ℓ₂).inv
  have ex2 := whisker_exchange (tensorRightComp ℓ₁ ℓ₂ A).hom (evalWindow Z' Z g).hom
  simp only [shiftCell]
  rw [hR, hB]
  calc _ = 𝟙 _ ⊗≫ (evalWindow X' X g).inv ▷ (ℓ₁ ≫ ℓ₂) ⊗≫
          (𝟙 (X' ⊗ X) ⊗ₘ g) ◁ ((runitNat ℓ₁).inv ▷ ℓ₂) ⊗≫
          ((𝟙 (X' ⊗ X) ⊗ₘ g) ≫ (ℓ₁ ⊗ₘ 𝟙 (unitObj B))) ◁ (runitNat ℓ₂).inv ⊗≫
          ((𝟙 (X' ⊗ X) ⊗ₘ g) ◁
            ((tensorRightComp ℓ₁ ℓ₂ (unitObj B)).hom ≫ (tensorRightComp ℓ₁ ℓ₂ (unitObj B)).inv)) ▷ runit (Z' ⊗ Z) ⊗≫
          (blockInterchange ℓ₁ g).hom ▷ ((ℓ₂ ⊗ₘ 𝟙 (unitObj B)) ≫ runit (Z' ⊗ Z)) ⊗≫
          ((ℓ₁ ⊗ₘ 𝟙 A) ◁ (blockInterchange ℓ₂ g).hom) ▷ runit (Z' ⊗ Z) ⊗≫
          (tensorRightComp ℓ₁ ℓ₂ A).hom ▷ ((𝟙 (Z' ⊗ Z) ⊗ₘ g) ≫ runit (Z' ⊗ Z)) ⊗≫
          ((ℓ₁ ≫ ℓ₂) ⊗ₘ 𝟙 A) ◁ (evalWindow Z' Z g).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (evalWindow X' X g).inv ▷ (ℓ₁ ≫ ℓ₂) ⊗≫
          (𝟙 (X' ⊗ X) ⊗ₘ g) ◁ ((runitNat ℓ₁).inv ▷ ℓ₂) ⊗≫
          (((𝟙 (X' ⊗ X) ⊗ₘ g) ≫ (ℓ₁ ⊗ₘ 𝟙 (unitObj B))) ◁ (runitNat ℓ₂).inv ≫
            (blockInterchange ℓ₁ g).hom ▷ ((ℓ₂ ⊗ₘ 𝟙 (unitObj B)) ≫ runit (Z' ⊗ Z))) ⊗≫
          ((ℓ₁ ⊗ₘ 𝟙 A) ◁ (blockInterchange ℓ₂ g).hom) ▷ runit (Z' ⊗ Z) ⊗≫
          ((tensorRightComp ℓ₁ ℓ₂ A).hom ▷ ((𝟙 (Z' ⊗ Z) ⊗ₘ g) ≫ runit (Z' ⊗ Z)) ≫
            ((ℓ₁ ≫ ℓ₂) ⊗ₘ 𝟙 A) ◁ (evalWindow Z' Z g).hom) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, whiskerLeft_id, id_whiskerRight]
        bicategory
    _ = 𝟙 _ ⊗≫ (evalWindow X' X g).inv ▷ (ℓ₁ ≫ ℓ₂) ⊗≫
          (𝟙 (X' ⊗ X) ⊗ₘ g) ◁ ((runitNat ℓ₁).inv ▷ ℓ₂) ⊗≫
          ((blockInterchange ℓ₁ g).hom ▷ (runit (Y' ⊗ Y) ≫ ℓ₂) ≫
            ((ℓ₁ ⊗ₘ 𝟙 A) ≫ (𝟙 (Y' ⊗ Y) ⊗ₘ g)) ◁ (runitNat ℓ₂).inv) ⊗≫
          ((ℓ₁ ⊗ₘ 𝟙 A) ◁ (blockInterchange ℓ₂ g).hom) ▷ runit (Z' ⊗ Z) ⊗≫
          (((ℓ₁ ⊗ₘ 𝟙 A) ≫ (ℓ₂ ⊗ₘ 𝟙 A)) ◁ (evalWindow Z' Z g).hom ≫
            (tensorRightComp ℓ₁ ℓ₂ A).hom ▷ (assoc Z' Z A ≫ (𝟙 Z' ⊗ₘ (𝟙 Z ⊗ₘ g)) ≫ (𝟙 Z' ⊗ₘ runit Z))) ⊗≫ 𝟙 _ := by
        rw [ex1, ← ex2]
    _ = 𝟙 _ ⊗≫ (evalWindow X' X g).inv ▷ (ℓ₁ ≫ ℓ₂) ⊗≫
          (𝟙 (X' ⊗ X) ⊗ₘ g) ◁ ((runitNat ℓ₁).inv ▷ ℓ₂) ⊗≫
          (blockInterchange ℓ₁ g).hom ▷ (runit (Y' ⊗ Y) ≫ ℓ₂) ⊗≫
          (ℓ₁ ⊗ₘ 𝟙 A) ◁ (((evalWindow Y' Y g).hom ≫ (evalWindow Y' Y g).inv) ▷ ℓ₂) ⊗≫
          ((ℓ₁ ⊗ₘ 𝟙 A) ≫ (𝟙 (Y' ⊗ Y) ⊗ₘ g)) ◁ (runitNat ℓ₂).inv ⊗≫
          ((ℓ₁ ⊗ₘ 𝟙 A) ◁ (blockInterchange ℓ₂ g).hom) ▷ runit (Z' ⊗ Z) ⊗≫
          ((ℓ₁ ⊗ₘ 𝟙 A) ≫ (ℓ₂ ⊗ₘ 𝟙 A)) ◁ (evalWindow Z' Z g).hom ⊗≫
          (tensorRightComp ℓ₁ ℓ₂ A).hom ▷ (assoc Z' Z A ≫ (𝟙 Z' ⊗ₘ (𝟙 Z ⊗ₘ g)) ≫ (𝟙 Z' ⊗ₘ runit Z)) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id]
        bicategory
    _ = _ := by
        bicategory

/-- **`shiftCell` at a triple composite**: `shiftCell ℓ₁ g`, `shiftCell ℓ₂ g`, `shiftCell ℓ₃ g` in turn, the three boxes merged behind by
`tensorRightComp₃ ℓ₁ ℓ₂ ℓ₃ A` (the shape of the bottom route's three shifts in `EvalLinkAssocIdentity`; `shiftCell_comp` twice). -/
theorem shiftCell_comp₃ {X' X Y' Y Z' Z T' T A : B} (ℓ₁ : X' ⊗ X ⟶ Y' ⊗ Y) (ℓ₂ : Y' ⊗ Y ⟶ Z' ⊗ Z) (ℓ₃ : Z' ⊗ Z ⟶ T' ⊗ T)
    (g : A ⟶ unitObj B) :
    shiftCell (ℓ₁ ≫ ℓ₂ ≫ ℓ₃) g =
      𝟙 _ ⊗≫ shiftCell ℓ₁ g ▷ (ℓ₂ ≫ ℓ₃) ⊗≫ (ℓ₁ ⊗ₘ 𝟙 A) ◁ (shiftCell ℓ₂ g ▷ ℓ₃) ⊗≫
        ((ℓ₁ ⊗ₘ 𝟙 A) ≫ (ℓ₂ ⊗ₘ 𝟙 A)) ◁ shiftCell ℓ₃ g ⊗≫
        (tensorRightComp₃ ℓ₁ ℓ₂ ℓ₃ A).hom ▷ (assoc T' T A ≫ (𝟙 T' ⊗ₘ (𝟙 T ⊗ₘ g)) ≫ (𝟙 T' ⊗ₘ runit T)) ⊗≫ 𝟙 _ := by
  rw [shiftCell_comp ℓ₁ (ℓ₂ ≫ ℓ₃), shiftCell_comp ℓ₂ ℓ₃]
  simp only [tensorRightComp₃, Iso.trans_hom, whiskerLeftIso_hom]
  bicategory

end Cattrace.MonoidalBicategory
