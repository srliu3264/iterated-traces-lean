import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkEvalSlotMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCells2

/-!
# `closeOpenMirror` as a plain chain with its associators written out

The mirror of G2 hand rightB's `EvalLinkCloseOpenNested` (`Weak/ThreeBlockOpenings/EvalLinkCloseOpenNested.lean`, md5 baaab07b) under the
dictionary of `def_shadow_functor_either_side` (`CANONICAL_FORMS.md` §5, `UPPER_NOTES.md` §1: tensor factors reversed, `a ↔ a•`,
`tensorLeftComp₃ ↔ tensorRightComp₃`, `pentagonInvPair ↔ pentagonInvPairMirror`, `evalSlot ↔ evalSlotMirror`, `closeOpen ↔ closeOpenMirror`,
`k16_eq_k16Gen ↔ k16Mirror_eq_k6Gen`). For the upper evaluation link (`lem_three_block_openings_eval_link_upper_post`, step (2) of the
mirror of `EVAL_LINK_PLAN.md` §5e (f)): `closeOpenMirror dZ dY` (the closing of the opened block, `ShadowThreeBlockOpeningCellsUpper`) is
`tensorRightComp₃⁻¹`, the pentagonator `pIP°(Y, Y', Z, Z')` and, under the three letters `R3`, the evaluation `evalSlotMirror dZ E'_Y`
(`EvalLinkEvalSlotMirror`); here with the hom-category associators between the letters written out (no `⊗≫`), the form the word calculus
(`wordCell`) reads letter by letter. Generic in the two data. Over `[SymmetricMonoidalBicategoryWeak B]`. Statement the transcription of
rightB's. G4 hand U2 (text protocol for G2), 2026-11-15.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {Y Z : B}
  (dZ : ShadowDatum .upper Z) (dY : ShadowDatum .upper Y)

/-- Mirror of `closeOpen_hom_nested` (`EvalLinkCloseOpenNested.lean` l. 26): `closeOpenMirror dZ dY` as `tensorRightComp₃⁻¹ ▷ E'_Z`, two associators, the pentagonator `pIP°(Y, Y', Z, Z')` on the first letter, three associators, and `evalSlotMirror dZ E'_Y` under the three letters `a_{Y,Y'⊗Z,Z'}`, `U_Y ⊗ a_{Y',Z,Z'}`, `a•_{Y,Y',Z⊗Z'}`. -/
theorem closeOpenMirror_hom_nested :
    (closeOpenMirror dZ dY).hom = (tensorRightComp₃ (assocInv Y dY.dual Z) (dY.ev ⊗ₘ 𝟙 Z) (lunit Z) dZ.dual).inv ▷ dZ.ev ≫ (α_ (assocInv Y dY.dual Z ⊗ₘ 𝟙 dZ.dual) (((dY.ev ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 dZ.dual) ≫ (lunit Z ⊗ₘ 𝟙 dZ.dual)) dZ.ev).hom ≫ (assocInv Y dY.dual Z ⊗ₘ 𝟙 dZ.dual) ◁ (α_ ((dY.ev ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 dZ.dual) (lunit Z ⊗ₘ 𝟙 dZ.dual) dZ.ev).hom ≫ (pentagonInvPairMirror Y dY.dual Z dZ.dual).hom ▷ (((dY.ev ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 dZ.dual) ≫ (lunit Z ⊗ₘ 𝟙 dZ.dual) ≫ dZ.ev) ≫ (α_ (assoc Y (dY.dual ⊗ Z) dZ.dual) ((𝟙 Y ⊗ₘ assoc dY.dual Z dZ.dual) ≫ assocInv Y dY.dual (Z ⊗ dZ.dual) ≫ assocInv (Y ⊗ dY.dual) Z dZ.dual) (((dY.ev ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 dZ.dual) ≫ (lunit Z ⊗ₘ 𝟙 dZ.dual) ≫ dZ.ev)).hom ≫ assoc Y (dY.dual ⊗ Z) dZ.dual ◁ (α_ (𝟙 Y ⊗ₘ assoc dY.dual Z dZ.dual) (assocInv Y dY.dual (Z ⊗ dZ.dual) ≫ assocInv (Y ⊗ dY.dual) Z dZ.dual) (((dY.ev ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 dZ.dual) ≫ (lunit Z ⊗ₘ 𝟙 dZ.dual) ≫ dZ.ev)).hom ≫ assoc Y (dY.dual ⊗ Z) dZ.dual ◁ ((𝟙 Y ⊗ₘ assoc dY.dual Z dZ.dual) ◁ (α_ (assocInv Y dY.dual (Z ⊗ dZ.dual)) (assocInv (Y ⊗ dY.dual) Z dZ.dual) (((dY.ev ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 dZ.dual) ≫ (lunit Z ⊗ₘ 𝟙 dZ.dual) ≫ dZ.ev)).hom) ≫ assoc Y (dY.dual ⊗ Z) dZ.dual ◁ ((𝟙 Y ⊗ₘ assoc dY.dual Z dZ.dual) ◁ (assocInv Y dY.dual (Z ⊗ dZ.dual) ◁ evalSlotMirror dZ dY.ev)) := by
  simp only [closeOpenMirror, evalSlotMirror, bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.refl_hom, k16Mirror_eq_k6Gen]
  bicategory

end Cattrace.ShadowDatum
