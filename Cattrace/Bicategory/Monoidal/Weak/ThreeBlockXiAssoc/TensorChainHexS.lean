import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportHexS
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickYangBaxterTransportR

/-!
# `V ⊗ S_1` and `S_1 ⊗ V` on a merged letter: the S-hexagon variant under a tensor slot, letter by letter

Generic module (G3 hand BN, 2026-12-02; the mirror twin of `ThreeBlockXiAssoc.TensorChainHexR`; for the mirrored engine stubs
`EngBackOpenMirror`, `EngFrontOpenMirror` of brick TΞ, nodes `lem_three_block_xi_peel_back_openings_mirror`,
`lem_three_block_xi_peel_front_openings_mirror`, and for whoever meets `tensorLeftIso₁₁ V (hexSVar₁ …)` or
`tensorRightIso₁₁ (hexSVar₁ …) V` between tensorators). Source: Stay, *Compact closed bicategories*, the mate `S_1` of the hexagonator
`S` (line 1928) and the tensorator convention (lines 694–696); in Campbell–Ponto's proof of Theorem 6.18 (Figure `fig:compare_3_shadows`)
the cells `D ⊗ S_1`, `S_1 ⊗ D` of the opened rotations on the upper (mirror) side.

The 2-cell `hexSVar₁ Z Y X : b_{Z⊗Y,X} ≅ a_{Z,Y,X} ⊙ (Z ⊗ b_{Y,X}) ⊙ a•_{Z,X,Y} ⊙ (b_{Z,X} ⊗ Y) ⊙ a_{X,Z,Y}` tensored with an object on the
left, `tensorLeftIso₁₁ V (hexSVar₁ Z Y X)`, is a cell from ONE letter to ONE letter (the five letters of the target merged under
`V ⊗ −`). It is the letterwise cell `hexSVar₁TensorLeft X Y Z V` (five letters `V ⊗ ℓ`) followed by the two tensorators
`tensorLeftComp₃` that merge its last three letters and then all of them — the nesting in which the mirrored chains of brick TΞ split
the merged letter. The same on the right with `hexSVar₁TensorRight V X Y Z` and `tensorRightComp₃`. The argument lists are those of the
landed letterwise cells (`CyclicShiftSyllepsisMate.BrickYangBaxterTransportR`).

Both statements are the LANDED `tlWhisk_hexSVar₁`, `trWhisk_hexSVar₁` (`CyclicShiftSyllepsisMate.BrickTransportHexS`) in the vocabulary
of the brick: `tensorLeftIso₁₁`, `tensorRightIso₁₁` (definitionally `tlWhisk`, `trWhisk`), the named letterwise cells (there: their
bodies), and two three-letter tensorators (there: the five-letter tensorator `tensorLeftComp₅` / `tensorRightComp₅` of
`CyclicShiftSyllepsisMate.BrickTransportR2`, which is the same four binary tensorators in the same order). ISO form; no head action, no
chain.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- **`V ⊗ S_1(Z,Y,X)` on the merged letter is the letterwise `S_1` between the tensorators**: `tensorLeftIso₁₁ V (hexSVar₁ Z Y X)`
(from the letter `V ⊗ b_{Z⊗Y,X}` to the letter `V ⊗ (a ⊙ (Z ⊗ b) ⊙ a• ⊙ (b ⊗ Y) ⊙ a)`) is `hexSVar₁TensorLeft X Y Z V` (to the five
letters `V ⊗ ℓ`), then the tensorator of the last three letters behind the first two, then the tensorator of the three remaining
letters. From the landed `tlWhisk_hexSVar₁`; the two three-letter tensorators are its five-letter tensorator `tensorLeftComp₅`,
regrouped. -/
theorem tensorLeftIso₁₁_hexSVar₁ (X Y Z V : B) :
    tensorLeftIso₁₁ V (hexSVar₁ Z Y X) =
      hexSVar₁TensorLeft X Y Z V ≪⊗≫
        whiskerLeftIso ((𝟙 V ⊗ₘ assoc Z Y X) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)))
          (tensorLeftComp₃ V (assocInv Z X Y) (braid Z X ⊗ₘ 𝟙 Y) (assoc X Z Y)) ≪⊗≫
        tensorLeftComp₃ V (assoc Z Y X) (𝟙 Z ⊗ₘ braid Y X) (assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y) ≫ assoc X Z Y) := by
  refine (tlWhisk_hexSVar₁ X Y Z V).trans ?_
  ext
  simp only [hexSVar₁TensorLeft, tensorLeftComp₅, tensorLeftComp₃, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerLeft_comp, Category.assoc, Category.comp_id]
  bicategory

/-- **`S_1(Z,Y,X) ⊗ V` on the merged letter is the letterwise `S_1` between the tensorators**: the `− ⊗ V` twin of
`tensorLeftIso₁₁_hexSVar₁`, with `hexSVar₁TensorRight V X Y Z` and `tensorRightComp₃`. From the landed `trWhisk_hexSVar₁`. -/
theorem tensorRightIso₁₁_hexSVar₁ (V X Y Z : B) :
    tensorRightIso₁₁ (hexSVar₁ Z Y X) V =
      hexSVar₁TensorRight V X Y Z ≪⊗≫
        whiskerLeftIso ((assoc Z Y X ⊗ₘ 𝟙 V) ≫ ((𝟙 Z ⊗ₘ braid Y X) ⊗ₘ 𝟙 V))
          (tensorRightComp₃ (assocInv Z X Y) (braid Z X ⊗ₘ 𝟙 Y) (assoc X Z Y) V) ≪⊗≫
        tensorRightComp₃ (assoc Z Y X) (𝟙 Z ⊗ₘ braid Y X) (assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y) ≫ assoc X Z Y) V := by
  refine (trWhisk_hexSVar₁ V X Y Z).trans ?_
  ext
  simp only [hexSVar₁TensorRight, tensorRightComp₅, tensorRightComp₃, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerLeft_comp, Category.assoc, Category.comp_id]
  bicategory

end BraidedMonoidalBicategory

end Cattrace
