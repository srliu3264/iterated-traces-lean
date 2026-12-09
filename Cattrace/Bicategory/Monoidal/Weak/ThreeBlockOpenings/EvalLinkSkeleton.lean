import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.Strands
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The evaluation link, part 4: the strand-skeleton link in `hom` form

For `lem_three_block_openings_eval_link` (step L of EVAL_LINK_PLAN.md): `closingLink : closingSkeletonTop ≅ closingSkeletonBot`
(`Weak.ThreeBlockCanonical.Strands`) read as a `⊗≫`-chain of its four whiskered cells — the top closing a-parts merged on `X'`
(`tensorLeftComp` twice), the five-strand identity `fiveStrand⁻¹` in the slot with the bottom a-parts split, the braiding crossing the
rebracketing (`braidNat (openRebracket) U_{X'}⁻¹`), and `rebracketPre⁻¹` before the braiding. Over `[SymmetricMonoidalBicategoryWeak B]`; no cast.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] (X X' Y Y' Z Z' : B)

/-- `closingLink` in `hom` form. -/
theorem closingLink_hom :
    (closingLink X X' Y Y' Z Z').hom =
      𝟙 _ ⊗≫
        ((𝟙 (X ⊗ Y') ⊗ₘ assocInv (Y ⊗ Z') Z X') ≫ assocInv (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) X' ≫
            braid ((X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ Z)) X') ◁
          ((((tensorLeftComp X' (assoc X Y' ((Y ⊗ Z') ⊗ Z)) (𝟙 X ⊗ₘ (𝟙 Y' ⊗ₘ assoc Y Z' Z))).hom ▷
                (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)))) ≫
              (tensorLeftComp X' (assoc X Y' ((Y ⊗ Z') ⊗ Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y' ⊗ₘ assoc Y Z' Z)))
                (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))).hom) ▷
            assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z))) ⊗≫
        ((𝟙 (X ⊗ Y') ⊗ₘ assocInv (Y ⊗ Z') Z X') ≫ assocInv (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) X' ≫
            braid ((X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ Z)) X') ◁
          (((tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (fiveStrand X Y Y' Z Z').inv) ≫
              (tensorLeftComp X' (openRebracket X Y Y' Z Z') (openTailBot X Y Y' Z Z')).inv ≫
              (𝟙 X' ⊗ₘ openRebracket X Y Y' Z Z') ◁
                ((tensorLeftComp X' (assoc ((X ⊗ Y') ⊗ Y) Z' Z ≫ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)))
                    (assoc X (Y' ⊗ Y) (Z' ⊗ Z))).inv ≫
                  (tensorLeftComp X' (assoc ((X ⊗ Y') ⊗ Y) Z' Z) (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z))).inv ▷
                    (𝟙 X' ⊗ₘ assoc X (Y' ⊗ Y) (Z' ⊗ Z)))) ▷
            assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z))) ⊗≫
        ((𝟙 (X ⊗ Y') ⊗ₘ assocInv (Y ⊗ Z') Z X') ≫ assocInv (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) X') ◁
          ((braidNat (openRebracket X Y Y' Z Z') (𝟙 X')).inv ▷
            ((𝟙 X' ⊗ₘ assoc ((X ⊗ Y') ⊗ Y) Z' Z) ≫ (𝟙 X' ⊗ₘ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z))) ≫
              (𝟙 X' ⊗ₘ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ≫ assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)))) ⊗≫
        (rebracketPre (X ⊗ Y') Y Z' Z X').inv ▷
          (braid ((((X ⊗ Y') ⊗ Y) ⊗ Z') ⊗ Z) X' ≫
            (𝟙 X' ⊗ₘ assoc ((X ⊗ Y') ⊗ Y) Z' Z) ≫ (𝟙 X' ⊗ₘ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z))) ≫
            (𝟙 X' ⊗ₘ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ≫ assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z))) ⊗≫ 𝟙 _ := by
  simp only [closingLink, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  bicategory

end Cattrace.ShadowDatum
