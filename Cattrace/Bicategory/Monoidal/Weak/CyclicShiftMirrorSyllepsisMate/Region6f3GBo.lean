import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3GBz
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3GBf
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.FullMateVarCommute

/-!
# Region 6f₃GBoᵐ: brick GBᵐ's left-hand side opened to its 23 cells

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18; generator `cs/gb/gbgen.py`). The mirror of RB's Region6f3GBo (`gb_openL`/`gb_openR`), at hom level in block form: `KitR²ᵐ`'s closing (`(R_{S,R,R'} ⊗ S')⁻¹`'s three cells, the cancellations `(η_{R,R',S} ⊗ S')⁻¹`, `ε_{S,R,R'} ⊗ S'`), slide_Wᵐ's tail in units form (`slideWHexTailMirror_eq_units`: three cells and `(S ⊗ η_{R,R',S'})⁻¹`; its fusion cancels the unfusion), B2ᵐ's five units (`cyclicShiftMirrorGUnitsCore`), `π₄⁻¹` as `(ε_{S,R,R'} ⊗ S')⁻¹`, `S ⊗ η_{R,R',S'}`, `pentRev S R R' S'` (`pentVar₄_eq_var_pentRev_inv`), the openings `R_{S,R,R'} ⊗ S'` and `S ⊗ R_{S',R,R'}` (three cells each). Every term is rendered from a symbolic word/cell model; the moves follow in Region6f3GBm1–.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- GBᵐ's left-hand side `cyclicShiftMirrorGBLHS` in its 23 cells (hom level, block form). -/
def cyclicShiftMirrorGBMid₀ (R R' S S' : B) :
    ((((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R'))) ≫ (𝟙 S ⊗ₘ assocInv R R' S')) ≫ assocInv S (R ⊗ R') S' ≫ ((assocInv S R R' ⊗ₘ 𝟙 S') ≫ (((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S')) ≫ (assocInv R R' S ⊗ₘ 𝟙 S')) ≫ assoc (R ⊗ R') S S') ⟶
      ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≫ blockBraidFront S S' R R' ≫ blockBraidWordL S S' R R' ≫ blockBraidBack S S' R R') :=
  𝟙 ((((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R'))) ≫ (𝟙 S ⊗ₘ assocInv R R' S')) ≫ assocInv S (R ⊗ R') S' ≫ ((assocInv S R R' ⊗ₘ 𝟙 S') ≫ (((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S')) ≫ (assocInv R R' S ⊗ₘ 𝟙 S')) ≫ assoc (R ⊗ R') S S') ⊗≫
        ((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S')) ◁ ((tensorRightComp₃ (braid S R ⊗ₘ 𝟙 R') (assoc R S R') (𝟙 R ⊗ₘ braid S R') S').hom ▷ ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ⊗≫
        ((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S')) ◁ (((tensorFun B).map₂Iso ((hexR S R R').prod (Iso.refl (𝟙 S')))).inv ▷ ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ⊗≫
        ((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S')) ◁ ((tensorRightComp₃ (assoc S R R') (braid S (R ⊗ R')) (assoc R R' S) S').inv ▷ ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ⊗≫
        ((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S')) ◁ ((whiskerRightEquivUnit (assocUnit R R' S) S').inv ▷ (assoc (R ⊗ R') S S')) ⊗≫
        ((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S') ◁ ((whiskerRightEquivCounit (assocCounit S R R') S').hom ▷ ((braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ⊗≫
        (tensorLeftComp₃ S (braid S' R ⊗ₘ 𝟙 R') (assoc R S' R') (𝟙 R ⊗ₘ braid S' R')).hom ▷ ((𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ⊗≫
        ((tensorFun B).map₂Iso ((Iso.refl (𝟙 S)).prod (hexR S' R R'))).inv ▷ ((𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ⊗≫
        (tensorLeftComp₃ S (assoc S' R R') (braid S' (R ⊗ R')) (assoc R R' S')).inv ▷ ((𝟙 S ⊗ₘ assocInv R R' S') ≫ assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ⊗≫
        ((𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ braid S' (R ⊗ R'))) ◁ ((whiskerLeftEquivUnit S (assocUnit R R' S')).inv ▷ (assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ⊗≫
        ((𝟙 S ⊗ₘ assoc S' R R')) ◁ ((assocCounit S S' (R ⊗ R')).inv ▷ ((𝟙 S ⊗ₘ braid S' (R ⊗ R')) ≫ assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ⊗≫
        ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≫ assoc S S' (R ⊗ R')) ◁ ((whiskerLeftEquivCounit S (assocCounit S' R R')).inv ▷ ((𝟙 S ⊗ₘ braid S' (R ⊗ R')) ≫ assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ⊗≫
        ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R')) ◁ ((assocCounit S (S' ⊗ R) R').inv ▷ (((𝟙 S ⊗ₘ assoc S' R R')) ≫ (𝟙 S ⊗ₘ braid S' (R ⊗ R')) ≫ assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ⊗≫
        ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ assoc S (S' ⊗ R) R' ≫ ((𝟙 S ⊗ₘ assoc S' R R')) ≫ (𝟙 S ⊗ₘ braid S' (R ⊗ R')) ≫ assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S')) ◁ ((whiskerRightEquivUnit (assocUnit R R' S) S').hom ▷ (assoc (R ⊗ R') S S')) ⊗≫
        ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ assoc S (S' ⊗ R) R' ≫ ((𝟙 S ⊗ₘ assoc S' R R')) ≫ (𝟙 S ⊗ₘ braid S' (R ⊗ R')) ≫ assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S')) ◁ ((assocUnit R (R' ⊗ S) S').hom ▷ ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ⊗≫
        ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ assoc S (S' ⊗ R) R' ≫ ((𝟙 S ⊗ₘ assoc S' R R')) ≫ (𝟙 S ⊗ₘ braid S' (R ⊗ R')) ≫ assocInv S (R ⊗ R') S') ◁ ((whiskerRightEquivCounit (assocCounit S R R') S').inv ▷ ((braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ assocInv R (R' ⊗ S) S' ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ⊗≫
        ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ assoc S (S' ⊗ R) R' ≫ ((𝟙 S ⊗ₘ assoc S' R R')) ≫ (𝟙 S ⊗ₘ braid S' (R ⊗ R'))) ◁ ((whiskerLeftEquivUnit S (assocUnit R R' S')).hom ▷ (assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ assocInv R (R' ⊗ S) S' ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ⊗≫
        ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ assoc S (S' ⊗ R) R' ≫ ((𝟙 S ⊗ₘ assoc S' R R')) ≫ (𝟙 S ⊗ₘ braid S' (R ⊗ R')) ≫ (𝟙 S ⊗ₘ assoc R R' S')) ◁ ((pentRev S R R' S').hom ▷ ((assoc S R R' ⊗ₘ 𝟙 S') ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ assocInv R (R' ⊗ S) S' ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ⊗≫
        ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ assoc S (S' ⊗ R) R' ≫ ((𝟙 S ⊗ₘ assoc S' R R')) ≫ (𝟙 S ⊗ₘ braid S' (R ⊗ R')) ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ assocInv (S ⊗ R) R' S') ◁ ((tensorRightComp₃ (assoc S R R') (braid S (R ⊗ R')) (assoc R R' S) S').hom ▷ (assoc R (R' ⊗ S) S' ≫ assocInv R (R' ⊗ S) S' ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ⊗≫
        ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ assoc S (S' ⊗ R) R' ≫ ((𝟙 S ⊗ₘ assoc S' R R')) ≫ (𝟙 S ⊗ₘ braid S' (R ⊗ R')) ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ assocInv (S ⊗ R) R' S') ◁ (((tensorFun B).map₂Iso ((hexR S R R').prod (Iso.refl (𝟙 S')))).hom ▷ (assoc R (R' ⊗ S) S' ≫ assocInv R (R' ⊗ S) S' ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ⊗≫
        ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ assoc S (S' ⊗ R) R' ≫ ((𝟙 S ⊗ₘ assoc S' R R')) ≫ (𝟙 S ⊗ₘ braid S' (R ⊗ R')) ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ assocInv (S ⊗ R) R' S') ◁ ((tensorRightComp₃ (braid S R ⊗ₘ 𝟙 R') (assoc R S R') (𝟙 R ⊗ₘ braid S R') S').inv ▷ (assoc R (R' ⊗ S) S' ≫ assocInv R (R' ⊗ S) S' ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ⊗≫
        ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ assoc S (S' ⊗ R) R') ◁ ((tensorLeftComp₃ S (assoc S' R R') (braid S' (R ⊗ R')) (assoc R R' S')).hom ▷ (assocInv S R (R' ⊗ S') ≫ assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ assocInv R (R' ⊗ S) S' ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ⊗≫
        ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ assoc S (S' ⊗ R) R') ◁ (((tensorFun B).map₂Iso ((Iso.refl (𝟙 S)).prod (hexR S' R R'))).hom ▷ (assocInv S R (R' ⊗ S') ≫ assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ assocInv R (R' ⊗ S) S' ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ⊗≫
        ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ assoc S (S' ⊗ R) R') ◁ ((tensorLeftComp₃ S (braid S' R ⊗ₘ 𝟙 R') (assoc R S' R') (𝟙 R ⊗ₘ braid S' R')).inv ▷ (assocInv S R (R' ⊗ S') ≫ assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ assocInv R (R' ⊗ S) S' ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ⊗≫
        𝟙 ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≫ blockBraidFront S S' R R' ≫ blockBraidWordL S S' R R' ≫ blockBraidBack S S' R R')

/-- `cyclicShiftMirrorGBLHS` opened: `slideWHexTailMirror_eq_units`, `pentVar₄_eq_var_pentRev_inv`, the symm bridges of the whiskered units, the fusion against
the unfusion; coherence. -/
theorem gbMirror_mid₀ (R R' S S' : B) : (cyclicShiftMirrorGBLHS R R' S S').hom = cyclicShiftMirrorGBMid₀ R R' S S' := by
  unfold cyclicShiftMirrorGBMid₀
  conv_lhs =>
    simp only [cyclicShiftMirrorGBLHS, slideWHexTailMirror_eq_units, cyclicShiftMirrorKitR2CloseCore, cyclicShiftMirrorGUnitsCore,
      blockBraidHalfLToWordL, Iso.symm_hom, Iso.symm_inv, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
      whiskerRightIso_inv, bicategoricalIsoComp]
    rw [pentVar₄_eq_var_pentRev_inv]
    simp only [varTgtLast, varTgtFirst, whiskerLeftEquivCounit_symm_eq, whiskerRightEquivCounit_symm_eq, whiskerRightEquivUnit_symm_eq,
      tensorLeftIso₃₃, tensorRightIso₃₃, tlWhisk, trWhisk, hexSTgt, bicategoricalIsoComp,
      BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
      BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso,
      BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso,
      Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
      whiskerRightIso_inv, Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_id, id_whiskerRight]
    simp only [hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc,
      whiskerLeft_inv_hom_assoc]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
