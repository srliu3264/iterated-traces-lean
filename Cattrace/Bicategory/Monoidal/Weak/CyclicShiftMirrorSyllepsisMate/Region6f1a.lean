import Cattrace.Bicategory.Monoidal.Weak.SyllepsisYangBaxterMirror
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f1a

/-!
# Region 6f₁a (mirror): the generic cells the mirror's canonical reductions need in R-hexagon form

Part module of `lem_cyclic_shift_braiding_syllepsis_compat`, mirror chain (G1 hand SU2, 2026-11-18; the counterpart of CS's Region6f1a 14b2b72f).
CS's six-letter tensorators (`tensorLeftComp₆`, `tensorRightComp₆`, `tensorLeftIso₆₆`, `tensorRightIso₆₆`) are generic and come in both
whiskering sides already: the mirror CITES them (`tensorLeftIso₆₆ X e ↦ tensorRightIso₆₆ eᵐ X` and conversely) — no twins. What the lower
reductions use and the library has only in S-hexagon form are the mirror images of

* `hexSVarFirst`, `hexSVarLast` (Weak/Braided: `S` by (V1) along `a•_{X,Y,Z}`, by (V3) along `a•_{Z,X,Y}`) — here `hexRVarFirst X Y Z :
  b_{X,Y⊗Z} ⊙ a_{Y,Z,X} ≅ a•_{X,Y,Z} ⊙ hexRTgt X Y Z` (`R` by (V1) along `a_{X,Y,Z}`, the first half of `hexRVar₁`) and `hexRVarLast X Y Z :
  a_{X,Y,Z} ⊙ b_{X,Y⊗Z} ≅ hexRTgt X Y Z ⊙ a•_{Y,Z,X}` (`R` by (V3) along `a_{Y,Z,X}`);
* `breenFramedIsoMirror` (SyllepsisYangBaxterMirror: the Yang–Baxter 2-cell between the two fully opened six-letter words, S-hexagon framing) —
  here `breenFramedIsoMirrorR X Y Z`, its mirror image: between `a_{X,Y,Z} ⊙ (X ⊗ b_{Y,Z}) ⊙ a•_{X,Z,Y} ⊙ (b_{X,Z} ⊗ Y) ⊙ a_{Z,X,Y} ⊙ (Z ⊗ b_{X,Y})`
  and `(b_{X,Y} ⊗ Z) ⊙ a_{Y,X,Z} ⊙ (Y ⊗ b_{X,Z}) ⊙ a•_{Y,Z,X} ⊙ (b_{Y,Z} ⊗ X) ⊙ a_{Z,Y,X}`, built cell for cell as the mirror of
  `breenFramedIsoMirror Z Y X` (`hexRVarFirst X Z Y`, the second-slot naturality `braidNat (𝟙 X) (braid Y Z)`, `hexRVarLast X Y Z`);
  NOT the library's `breenFramedIso` (which is Breen's route between the BLOCK-braiding words);
* `pentVar₃` (Weak/Basic: `π_3`, from `π` by (V1), (V3)) — here `pentVar₃Mirror X Y Z W : a•_{X,Y⊗Z,W} ≅ (X ⊗ a_{Y,Z,W}) ⊙ a•_{X,Y,Z⊗W} ⊙ a•_{X⊗Y,Z,W} ⊙
  (a_{X,Y,Z} ⊗ W)`, from `pentRev` by the mirrored variations, as `pentVar₁Mirror`/`pentVar₂Mirror` (ShadowThreeBlockRebracketUpper) are from `pentRev`;
  the dictionary reads `pentVar_i X Y Z W ↦ pentVar_iMirror W Z Y X` for i = 1, 2, 3 (statement-level: the cells are the mirror images; the library's
  `pentVar₁Mirror`/`pentVar₂Mirror` are constructed differently but have exactly the mirrored types).

Dictionary rules used throughout the 6f mirrors (BB's DICTIONARY.md, term level): objects reversed (`X ⊗ Y ↦ Yᵐ ⊗ Xᵐ`), `assoc X Y Z ↦ assocInv Z Y X`,
`braid X Y ↦ braid Y X`, `𝟙 X ⊗ₘ f ↦ fᵐ ⊗ₘ 𝟙 X`, composition and whiskering sides unchanged, `pentagonator X Y Z W ↦ pentRev W Z Y X`,
`assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `assocNat f g h ↦ assocInvNat hᵐ gᵐ fᵐ`, `tensorIdLeft X Y s ↦ tensorIdRight sᵐ Y X`,
`braidInterchange X Y Z W ↦ (braidInterchange W Z Y X).symm`, `whiskerLeftEquiv* X ↦ whiskerRightEquiv* _ X`, `syllepsis X Y ↦ syllepsis Y X`,
`breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory

section PentVarMirror

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The mirror of `π_3`: `a•_{X,Y⊗Z,W} ≅ (X ⊗ a_{Y,Z,W}) ⊙ a•_{X,Y,Z⊗W} ⊙ a•_{X⊗Y,Z,W} ⊙ (a_{X,Y,Z} ⊗ W)`, from `π• = pentRev` by (V1) along
`X ⊗ a•_{Y,Z,W}` (counit `(whiskerLeftEquivUnit X η^a)⁻¹`) and (V3) along `a•_{X,Y,Z} ⊗ W` (unit `(whiskerRightEquivCounit ε^a W)⁻¹`), as
`pentVar₃` is from `π` (`Weak/Basic`). -/
def pentVar₃Mirror (X Y Z W : B) :
    assocInv X (Y ⊗ Z) W ≅
      (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W ≫ (assoc X Y Z ⊗ₘ 𝟙 W) :=
  varSrcLast (whiskerRightEquivCounit (assocCounit X Y Z) W).symm
    (varSrcFirst (whiskerLeftEquivUnit X (assocUnit Y Z W)).symm (pentRev X Y Z W)) ≪⊗≫
    Iso.refl _

end PentVarMirror

section HexRVariations

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- `R'_1(X,Y,Z) : b_{X,Y⊗Z} ⊙ a_{Y,Z,X} ≅ a•_{X,Y,Z} ⊙ (b_{X,Y} ⊗ Z) ⊙ a_{Y,X,Z} ⊙ (Y ⊗ b_{X,Z})`: from `R` by (V1) along `a_{X,Y,Z}` (counit
`ε^a`) — the mirror of `hexSVarFirst`, and the first half of `hexRVar₁`. -/
def hexRVarFirst (X Y Z : B) :
    braid X (Y ⊗ Z) ≫ assoc Y Z X ≅
      assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) :=
  varSrcFirst (assocCounit X Y Z) (hexR X Y Z)

/-- `R''_1(X,Y,Z) : a_{X,Y,Z} ⊙ b_{X,Y⊗Z} ≅ (b_{X,Y} ⊗ Z) ⊙ a_{Y,X,Z} ⊙ (Y ⊗ b_{X,Z}) ⊙ a•_{Y,Z,X}`: from `R` by (V3) along `a_{Y,Z,X}` (unit
`η^a`) — the mirror of `hexSVarLast`. -/
def hexRVarLast (X Y Z : B) :
    assoc X Y Z ≫ braid X (Y ⊗ Z) ≅
      (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X :=
  varSrcLast (assocUnit Y Z X) (α_ _ _ _ ≪≫ hexR X Y Z) ≪⊗≫ Iso.refl _

/-- The Yang–Baxter 2-cell between the two fully opened six-letter words in R-hexagon framing — the mirror image of
`breenFramedIsoMirror Z Y X`: `R'_1(X,Z,Y)⁻¹` closes `a•_{X,Z,Y} ⊙ (b_{X,Z} ⊗ Y) ⊙ a_{Z,X,Y} ⊙ (Z ⊗ b_{X,Y})` into `b_{X,Z⊗Y} ⊙ a_{Z,Y,X}`, the
second-slot naturality `b_{(U_X, b_{Y,Z})}` slides `X ⊗ b_{Y,Z}` past the braiding (framed by the two `a`), and `R''_1(X,Y,Z)` opens `a_{X,Y,Z} ⊙ b_{X,Y⊗Z}`
into the first four factors of the target. -/
def breenFramedIsoMirrorR (X Y Z : B) :
    assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫
        (𝟙 Z ⊗ₘ braid X Y) ≅
      (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X) ≫
        assoc Z Y X :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z)) (hexRVarFirst X Z Y).symm ≪⊗≫
    whiskerLeftIso (assoc X Y Z) (whiskerRightIso (braidNat (𝟙 X) (braid Y Z)) (assoc Z Y X)) ≪⊗≫
    whiskerRightIso (hexRVarLast X Y Z) ((braid Y Z ⊗ₘ 𝟙 X) ≫ assoc Z Y X) ≪⊗≫
    Iso.refl _

end HexRVariations

end BraidedMonoidalBicategory
end Cattrace
