import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkEvalSlot

/-!
# `closeOpen` as a plain chain with its associators written out

For the evaluation link (`EVAL_LINK_PLAN.md` §5e (f), step (2)): `closeOpen dZ dY` (the closing of the opened block, `ShadowThreeBlockOpeningCells`)
is `tensorLeftComp₃⁻¹`, the pentagonator `pIP(Z', Z, Y', Y)` and, under the three letters `L3`, the evaluation `evalSlot dZ E'_Y`
(`EvalLinkEvalSlot`); here with the hom-category associators between the letters written out (no `⊗≫`), the form the word calculus
(`wordCell`) reads letter by letter. Generic in the two data. Over `[SymmetricMonoidalBicategoryWeak B]`. G2 hand rightB, 2026-11-14.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {Y Z : B}
  (dZ : ShadowDatum .lower Z) (dY : ShadowDatum .lower Y)

/-- `closeOpen dZ dY` as `tensorLeftComp₃⁻¹ ▷ E'_Z`, two associators, the pentagonator `pIP(Z', Z, Y', Y)` on the first letter, three
associators, and `evalSlot dZ E'_Y` under the three letters `a•_{Z',Z⊗Y',Y}`, `a•_{Z',Z,Y'} ⊗ U_Y`, `a_{Z'⊗Z,Y',Y}`. -/
theorem closeOpen_hom_nested :
    (closeOpen dZ dY).hom =
      (tensorLeftComp₃ dZ.dual (assoc Z dY.dual Y) (𝟙 Z ⊗ₘ dY.ev) (runit Z)).inv ▷ dZ.ev ≫
      (α_ (𝟙 dZ.dual ⊗ₘ assoc Z dY.dual Y) ((𝟙 dZ.dual ⊗ₘ (𝟙 Z ⊗ₘ dY.ev)) ≫ (𝟙 dZ.dual ⊗ₘ runit Z)) dZ.ev).hom ≫
      (𝟙 dZ.dual ⊗ₘ assoc Z dY.dual Y) ◁ (α_ (𝟙 dZ.dual ⊗ₘ (𝟙 Z ⊗ₘ dY.ev)) (𝟙 dZ.dual ⊗ₘ runit Z) dZ.ev).hom ≫
      (pentagonInvPair dZ.dual Z dY.dual Y).hom ▷ ((𝟙 dZ.dual ⊗ₘ (𝟙 Z ⊗ₘ dY.ev)) ≫ (𝟙 dZ.dual ⊗ₘ runit Z) ≫ dZ.ev) ≫
      (α_ (assocInv dZ.dual (Z ⊗ dY.dual) Y)
        ((assocInv dZ.dual Z dY.dual ⊗ₘ 𝟙 Y) ≫ assoc (dZ.dual ⊗ Z) dY.dual Y ≫ assoc dZ.dual Z (dY.dual ⊗ Y))
        ((𝟙 dZ.dual ⊗ₘ (𝟙 Z ⊗ₘ dY.ev)) ≫ (𝟙 dZ.dual ⊗ₘ runit Z) ≫ dZ.ev)).hom ≫
      assocInv dZ.dual (Z ⊗ dY.dual) Y ◁ (α_ (assocInv dZ.dual Z dY.dual ⊗ₘ 𝟙 Y)
        (assoc (dZ.dual ⊗ Z) dY.dual Y ≫ assoc dZ.dual Z (dY.dual ⊗ Y))
        ((𝟙 dZ.dual ⊗ₘ (𝟙 Z ⊗ₘ dY.ev)) ≫ (𝟙 dZ.dual ⊗ₘ runit Z) ≫ dZ.ev)).hom ≫
      assocInv dZ.dual (Z ⊗ dY.dual) Y ◁ ((assocInv dZ.dual Z dY.dual ⊗ₘ 𝟙 Y) ◁ (α_ (assoc (dZ.dual ⊗ Z) dY.dual Y)
        (assoc dZ.dual Z (dY.dual ⊗ Y)) ((𝟙 dZ.dual ⊗ₘ (𝟙 Z ⊗ₘ dY.ev)) ≫ (𝟙 dZ.dual ⊗ₘ runit Z) ≫ dZ.ev)).hom) ≫
      assocInv dZ.dual (Z ⊗ dY.dual) Y ◁ ((assocInv dZ.dual Z dY.dual ⊗ₘ 𝟙 Y) ◁ (assoc (dZ.dual ⊗ Z) dY.dual Y ◁
        evalSlot dZ dY.ev)) := by
  simp only [closeOpen, evalSlot, bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    Iso.refl_hom, k16_eq_k16Gen]
  bicategory

end Cattrace.ShadowDatum
