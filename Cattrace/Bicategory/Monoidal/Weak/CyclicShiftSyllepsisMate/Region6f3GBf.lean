import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3f4

/-!
# Region 6f₃GBf: the frame cell of brick GB

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand RB, 2026-11-18; DESIGN57.md §7.5.D'''' brick GB). `cyclicShiftGBFrame` is the frame cell
that `cyclicShiftGBLHS` (CS's Region6f3f4) equals (`gbLHS_eq_frame`, Region6f3GB): at the head the counit `ε_{R',R,S'} ⊗ S` inverted, B2's head cell
`blockBraidAssocFrontHalfRHead` inverted between its two letters, the counit again; in the middle `pentagonator S' R' R S` on
`(a_{S',R',R} ⊗ S) ⊙ a_{S',W,S} ⊙ (S' ⊗ a_{R',R,S})`; at the tail B2's tail cell `blockBraidHalfRBackTailMate` inverted under `S' ⊗ a_{S,R',R}`, then the unit
`S' ⊗ η_{S,R',R}` inverted. Frame vocabulary only: unit cells and named pentagon cells.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **GB's frame**: `(ε_{R',R,S'} ⊗ S)⁻¹`, `(a•_{R',R,S'} ⊗ S) ◁ (blockBraidAssocFrontHalfRHead)⁻¹ ▷ (a_{R',R,S'} ⊗ S)`, `ε_{R',R,S'} ⊗ S` (head);
`pentagonator S' R' R S` (middle); `(S' ⊗ a_{S,R',R}) ◁ (blockBraidHalfRBackTailMate)⁻¹`, `(S' ⊗ η_{S,R',R})⁻¹ ▷ Back'` (tail). -/
def cyclicShiftGBFrame (R R' S S' : B) :
    ((((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ≫ assoc S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ assoc R' R S) ≫ ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R))) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) ≫ assocInv S' S (R' ⊗ R) ≅ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ blockBraidWordR R' R S' S ≫ blockBraidBack R' R S' S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (assocCounit R' R S') S).symm (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso (assocInv R' R S' ⊗ₘ 𝟙 S)
      (whiskerRightIso (blockBraidAssocFrontHalfRHead R R' S S').symm ((assoc R' R S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S)
      (whiskerRightIso (whiskerRightEquivCounit (assocCounit R' R S') S) (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ ((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S))
      (whiskerRightIso (pentagonator S' R' R S) ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ ((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)))
      (whiskerLeftIso (𝟙 S' ⊗ₘ assoc S R' R) (blockBraidHalfRBackTailMate R R' S S').symm) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ ((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)))
      (whiskerRightIso (whiskerLeftEquivUnit S' (assocUnit S R' R)).symm (blockBraidBack R' R S' S)) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
