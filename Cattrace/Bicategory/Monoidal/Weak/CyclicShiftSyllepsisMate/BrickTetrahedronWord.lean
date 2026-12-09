import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTetrahedronOpen
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickYangBaxterTransport

/-!
# BRK-T (passer form) between the fully opened words: the interface of the word-level brick

Brick for Stage 3 of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-12-02; DESIGN57.md §7.6.P0 M-(B), rewrite B1.2;
`REMAINING_20261202.md`, block B1). LA's `braidNat_triangle_naturality_Open X Y Z W` (`BrickTetrahedronOpen`) compares two 2-cells
`(X ⊗ f) ⊙ b_{X,(W⊗Z)⊗Y} ⟶ b_{X,Y⊗(Z⊗W)} ⊙ (g ⊗ X)`, `f = YZ · YW · ZW` and `g = ZW · YW · YZ` the two sides of the Yang–Baxter cell
`θ = breenFramedIsoMirror Y Z W`; the path `P1` of block (B) carries no block crossing, only single crossings. Here both ends are opened to single
crossings, once and for all:

* `triangleSlideWordSrc X Y Z W` — the six letters of `f` under `X ⊗ −`, then `XW · XZ · XY`: `b_{X,(W⊗Z)⊗Y}` opened by `hexRVar₁ X (W ⊗ Z) Y` and
  `hexRVar₁TensorRight X W Z Y`. At `(X, Y, Z, W) = (R, S', S, R')` this is, letter for letter, the sub-word of `P1` in front of the Yang–Baxter cell of
  `cyclicShiftBHStep₈` (`tensorLeftIso₆₆ R (breenFramedIsoMirror S' S R')`) followed by `R`'s crossings `R×R' · R×S · R×S'` as `cyclicShiftBHStep₅` leaves them;
* `triangleSlideWordTgt X Y Z W` — `XY · XZ · XW`: `b_{X,Y⊗(Z⊗W)}` opened by `hexRVar₁ X Y (Z ⊗ W)` and `hexRVar₁TensorLeft Y X Z W`, then the six letters
  of `g` under `− ⊗ X`;
* `triangleSlideOpenSrc`, `triangleSlideOpenTgt` — the two openings (the tensorators `tensorLeftComp₆`, `tensorRightComp₆` unfuse the triangle);
* `triangleSlideSideFirst`, `triangleSlideSideLast : triangleSlideWordSrc ≅ triangleSlideWordTgt` — the two sides of the Open brick between the opened
  words: the triangle flips under `X ⊗ −` and `X` passes `g` (`triangleSlideOpen'`); `X` passes `f` (`triangleSlideOpen`) and the triangle flips under `− ⊗ X`;
* `braidNat_triangle_naturality_word : triangleSlideSideFirst X Y Z W = triangleSlideSideLast X Y Z W` — Iso algebra from the Open brick.

What remains for the word-level brick (two independent regions, one per side): each side equals an explicit chain of single-strand cells between the same
two words — the Yang–Baxter cells of `X` in their slots (`tensorLeftIso₆₆ _ (breenFramedIsoMirror X _ _).symm`, `tensorRightIso₆₆ (…).symm _`), the far moves
as `braidInterchange`, the flip `tensorLeftIso₆₆ X θ` / `tensorRightIso₆₆ θ X`, frames — after the internal closings and openings of consecutive slides have
been cancelled (the four slide-boundary bricks) and the two openings here have been absorbed at the ends. Mirror (BB): the letterwise mirror at the same
argument list. Binder `[SymmetricMonoidalBicategoryWeak B]`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `YZ · YW · ZW` under `X ⊗ −`, then `XW · XZ · XY` (the opened `b_{X,(W⊗Z)⊗Y}`). -/
abbrev triangleSlideWordSrc (X Y Z W : B) : X ⊗ (Y ⊗ (Z ⊗ W)) ⟶ ((W ⊗ Z) ⊗ Y) ⊗ X :=
  (𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W)) ≫
    (𝟙 X ⊗ₘ assocInv Z W Y) ≫ (𝟙 X ⊗ₘ (braid Z W ⊗ₘ 𝟙 Y)) ≫
    assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ≫ ((braid X W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc W X Z ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid X Z) ⊗ₘ 𝟙 Y) ≫
    (assocInv W Z X ⊗ₘ 𝟙 Y) ≫ assoc (W ⊗ Z) X Y ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid X Y) ≫ assocInv (W ⊗ Z) Y X

/-- `XY · XZ · XW` (the opened `b_{X,Y⊗(Z⊗W)}`), then `ZW · YW · YZ` under `− ⊗ X`. -/
abbrev triangleSlideWordTgt (X Y Z W : B) : X ⊗ (Y ⊗ (Z ⊗ W)) ⟶ ((W ⊗ Z) ⊗ Y) ⊗ X :=
  assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫
    (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫
    assocInv Y (Z ⊗ W) X ≫
    ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X) ≫
    ((𝟙 W ⊗ₘ braid Y Z) ⊗ₘ 𝟙 X) ≫ (assocInv W Z Y ⊗ₘ 𝟙 X)

/-- The source of BRK-T opened: the six letters of `X ⊗ f` unfused, `b_{X,(W⊗Z)⊗Y}` opened by `hexRVar₁ X (W ⊗ Z) Y` and
`hexRVar₁TensorRight X W Z Y`. -/
def triangleSlideOpenSrc (X Y Z W : B) :
    (𝟙 X ⊗ₘ (assocInv Y Z W ≫ (braid Y Z ⊗ₘ 𝟙 W) ≫ assoc Z Y W ≫ (𝟙 Z ⊗ₘ braid Y W) ≫ assocInv Z W Y ≫ (braid Z W ⊗ₘ 𝟙 Y))) ≫
        braid X ((W ⊗ Z) ⊗ Y) ≅ triangleSlideWordSrc X Y Z W :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorLeftComp₆ X (assocInv Y Z W) (braid Y Z ⊗ₘ 𝟙 W) (assoc Z Y W) (𝟙 Z ⊗ₘ braid Y W) (assocInv Z W Y)
      (braid Z W ⊗ₘ 𝟙 Y)).symm (braid X ((W ⊗ Z) ⊗ Y)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W)) ≫
        (𝟙 X ⊗ₘ assocInv Z W Y) ≫ (𝟙 X ⊗ₘ (braid Z W ⊗ₘ 𝟙 Y))) (hexRVar₁ X (W ⊗ Z) Y) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W)) ≫
        (𝟙 X ⊗ₘ assocInv Z W Y) ≫ (𝟙 X ⊗ₘ (braid Z W ⊗ₘ 𝟙 Y)) ≫ assocInv X (W ⊗ Z) Y)
      (whiskerRightIso (hexRVar₁TensorRight X W Z Y) (assoc (W ⊗ Z) X Y ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid X Y) ≫ assocInv (W ⊗ Z) Y X)) ≪⊗≫
    Iso.refl _

/-- The target of BRK-T opened: `b_{X,Y⊗(Z⊗W)}` opened by `hexRVar₁ X Y (Z ⊗ W)` and `hexRVar₁TensorLeft Y X Z W`, the six letters of `g ⊗ X`
unfused. -/
def triangleSlideOpenTgt (X Y Z W : B) :
    braid X (Y ⊗ (Z ⊗ W)) ≫
        (((𝟙 Y ⊗ₘ braid Z W) ≫ assocInv Y W Z ≫ (braid Y W ⊗ₘ 𝟙 Z) ≫ assoc W Y Z ≫ (𝟙 W ⊗ₘ braid Y Z) ≫ assocInv W Z Y) ⊗ₘ 𝟙 X) ≅
      triangleSlideWordTgt X Y Z W :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (hexRVar₁ X Y (Z ⊗ W))
      (((𝟙 Y ⊗ₘ braid Z W) ≫ assocInv Y W Z ≫ (braid Y W ⊗ₘ 𝟙 Z) ≫ assoc W Y Z ≫ (𝟙 W ⊗ₘ braid Y Z) ≫ assocInv W Z Y) ⊗ₘ 𝟙 X) ≪⊗≫
    whiskerLeftIso (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W))
      (whiskerRightIso (hexRVar₁TensorLeft Y X Z W) (assocInv Y (Z ⊗ W) X ≫
        (((𝟙 Y ⊗ₘ braid Z W) ≫ assocInv Y W Z ≫ (braid Y W ⊗ₘ 𝟙 Z) ≫ assoc W Y Z ≫ (𝟙 W ⊗ₘ braid Y Z) ≫ assocInv W Z Y) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫
        (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫
        assocInv Y (Z ⊗ W) X)
      (tensorRightComp₆ (𝟙 Y ⊗ₘ braid Z W) (assocInv Y W Z) (braid Y W ⊗ₘ 𝟙 Z) (assoc W Y Z) (𝟙 W ⊗ₘ braid Y Z) (assocInv W Z Y) X).symm ≪⊗≫
    Iso.refl _

/-- The θ-first side between the opened words: the triangle flips under `X ⊗ −`, then `X` passes `g` (`triangleSlideOpen'`). -/
def triangleSlideSideFirst (X Y Z W : B) : triangleSlideWordSrc X Y Z W ≅ triangleSlideWordTgt X Y Z W :=
  (triangleSlideOpenSrc X Y Z W).symm ≪≫
    whiskerRightIso (tensorLeftIso₁₁ X (breenFramedIsoMirror Y Z W)) (braid X ((W ⊗ Z) ⊗ Y)) ≪≫
    triangleSlideOpen' X Y Z W ≪≫ triangleSlideOpenTgt X Y Z W

/-- The θ-last side between the opened words: `X` passes `f` (`triangleSlideOpen`), then the triangle flips under `− ⊗ X`. -/
def triangleSlideSideLast (X Y Z W : B) : triangleSlideWordSrc X Y Z W ≅ triangleSlideWordTgt X Y Z W :=
  (triangleSlideOpenSrc X Y Z W).symm ≪≫ triangleSlideOpen X Y Z W ≪≫
    whiskerLeftIso (braid X (Y ⊗ (Z ⊗ W))) (tensorRightIso₁₁ (breenFramedIsoMirror Y Z W) X) ≪≫ triangleSlideOpenTgt X Y Z W

/-- **BRK-T between the opened words.** The two sides of `braidNat_triangle_naturality_Open`, conjugated by the openings of the two block crossings,
agree (Iso algebra). -/
theorem braidNat_triangle_naturality_word (X Y Z W : B) : triangleSlideSideFirst X Y Z W = triangleSlideSideLast X Y Z W := by
  ext
  simp only [triangleSlideSideFirst, triangleSlideSideLast, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  rw [← Category.assoc ((tensorLeftIso₁₁ X (breenFramedIsoMirror Y Z W)).hom ▷ braid X ((W ⊗ Z) ⊗ Y)),
    braidNat_triangle_naturality_Open X Y Z W, Category.assoc]

end BraidedMonoidalBicategory
end Cattrace
