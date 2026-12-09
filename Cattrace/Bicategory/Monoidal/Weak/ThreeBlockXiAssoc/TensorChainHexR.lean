import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickYangBaxterTransport

/-!
# `R_1 ⊗ V` and `V ⊗ R_1` on a merged letter: the hexagon variant under a tensor slot, letter by letter

Generic module (G3 hand BN, 2026-12-02; for the engine stubs `EngBackOpen`, `EngFrontOpen` of brick TΞ, node
`lem_three_block_xi_lower_normal_form`, and for whoever meets `tensorRightIso₁₁ (hexRVar₁ …) V` or `tensorLeftIso₁₁ V (hexRVar₁ …)` between
tensorators). Source: Stay, *Compact closed bicategories*, the mate `R_1` of the hexagonator (lines 1914–1916) and the tensorator convention
(lines 694–696); in Campbell–Ponto's proof of Theorem 6.18 (Figure `fig:compare_3_shadows`) the cells `R_1 ⊗ D`, `D ⊗ R_1` of the opened
rotations.

The 2-cell `hexRVar₁ X Y Z : b_{X,Y⊗Z} ≅ a•_{X,Y,Z} ⊙ (b_{X,Y} ⊗ Z) ⊙ a_{Y,X,Z} ⊙ (Y ⊗ b_{X,Z}) ⊙ a•_{Y,Z,X}` tensored with an object
on the right, `tensorRightIso₁₁ (hexRVar₁ X Y Z) V`, is a cell from ONE letter to ONE letter (the five letters of the target merged under
`− ⊗ V`). It is the letterwise cell `hexRVar₁TensorRight X Y Z V` (five letters `ℓ ⊗ V`) followed by the two tensorators `tensorRightComp₃`
that merge its last three letters and then all of them — the nesting in which the chains of brick TΞ split the merged letter. The same on
the left with `hexRVar₁TensorLeft` and `tensorLeftComp₃`.

Both statements are the LANDED `trWhisk_hexRVar₁`, `tlWhisk_hexRVar₁` (`CyclicShiftSyllepsisMate.BrickTransportR2`, G1 hand LA) in the
vocabulary of the brick: `tensorRightIso₁₁`, `tensorLeftIso₁₁` (definitionally `trWhisk`, `tlWhisk`), the named letterwise cells of
`CyclicShiftSyllepsisMate.BrickYangBaxterTransport` (there: their bodies), and two three-letter tensorators (there: the five-letter
tensorator `tensorRightComp₅` / `tensorLeftComp₅`, which is the same four binary tensorators in the same order). ISO form; no head
action, no chain.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- **`R_1(X,Y,Z) ⊗ V` on the merged letter is the letterwise `R_1` between the tensorators**: `tensorRightIso₁₁ (hexRVar₁ X Y Z) V`
(from the letter `b_{X,Y⊗Z} ⊗ V` to the letter `(a• ⊙ (b ⊗ Z) ⊙ a ⊙ (Y ⊗ b) ⊙ a•) ⊗ V`) is `hexRVar₁TensorRight X Y Z V` (to the five
letters `ℓ ⊗ V`), then the tensorator of the last three letters behind the first two, then the tensorator of the three remaining letters.
From the landed `trWhisk_hexRVar₁`; the two three-letter tensorators are its five-letter tensorator `tensorRightComp₅`, regrouped. -/
theorem tensorRightIso₁₁_hexRVar₁ (X Y Z V : B) :
    tensorRightIso₁₁ (hexRVar₁ X Y Z) V =
      hexRVar₁TensorRight X Y Z V ≪⊗≫
        whiskerLeftIso ((assocInv X Y Z ⊗ₘ 𝟙 V) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V))
          (tensorRightComp₃ (assoc Y X Z) (𝟙 Y ⊗ₘ braid X Z) (assocInv Y Z X) V) ≪⊗≫
        tensorRightComp₃ (assocInv X Y Z) (braid X Y ⊗ₘ 𝟙 Z) (assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X) V := by
  refine (trWhisk_hexRVar₁ X Y Z V).trans ?_
  ext
  simp only [hexRVar₁TensorRight, tensorRightComp₅, tensorRightComp₃, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerLeft_comp, Category.assoc, Category.comp_id]
  bicategory

/-- **`V ⊗ R_1(X,Y,Z)` on the merged letter is the letterwise `R_1` between the tensorators**: the `V ⊗ −` twin of
`tensorRightIso₁₁_hexRVar₁`, with `hexRVar₁TensorLeft V X Y Z` and `tensorLeftComp₃`. From the landed `tlWhisk_hexRVar₁`. -/
theorem tensorLeftIso₁₁_hexRVar₁ (V X Y Z : B) :
    tensorLeftIso₁₁ V (hexRVar₁ X Y Z) =
      hexRVar₁TensorLeft V X Y Z ≪⊗≫
        whiskerLeftIso ((𝟙 V ⊗ₘ assocInv X Y Z) ≫ (𝟙 V ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)))
          (tensorLeftComp₃ V (assoc Y X Z) (𝟙 Y ⊗ₘ braid X Z) (assocInv Y Z X)) ≪⊗≫
        tensorLeftComp₃ V (assocInv X Y Z) (braid X Y ⊗ₘ 𝟙 Z) (assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X) := by
  refine (tlWhisk_hexRVar₁ V X Y Z).trans ?_
  ext
  simp only [hexRVar₁TensorLeft, tensorLeftComp₅, tensorLeftComp₃, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerLeft_comp, Category.assoc, Category.comp_id]
  bicategory

end BraidedMonoidalBicategory

end Cattrace
