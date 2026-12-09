import Cattrace.Bicategory.Monoidal.Weak.SyllepsisYangBaxterMirror

/-!
# BRK-K, region 3: `breenFramedIsoMirror` unfolded to its five cells

Helper for the brick BRK-K (`BrickKillYangBaxter`; G1 hand LA, 2026-11-18). `breenFramedIsoMirror X Y Z` is, by its definition, the closing
`(hexSVarFirst Y X Z)⁻¹` of `XZ · YZ` into `b_{Y⊗X,Z}` — itself `hexS Y X Z` inverted under `a_{Y,X,Z}` and the cancellation `(assocUnit Y X Z)⁻¹` of
`a_{Y,X,Z} ⊙ a•_{Y,X,Z}` — then the first-slot slide `braidNat (b_{X,Y}) (𝟙 Z)`, then the opening `hexSVarLast X Y Z` of `b_{X⊗Y,Z}` (kept as one cell;
`BrickKillYangBaxterR1` closes it to `hexS X Y Z`). Its inverse, read the other way (`breenFramedIsoMirror_inv_unfold`): `hexSVarLast X Y Z`
inverted and unfolded (`hexS X Y Z` inverted under `a_{Z,X,Y}`, the cancellation `assocCounit Z X Y`), the slide inverted, `hexSVarFirst Y X Z` kept. Binder `[BraidedMonoidalBicategoryHexStructWeak B]`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- `breenFramedIsoMirror X Y Z` as the chain: `hexS Y X Z` inverted under `a_{Y,X,Z}`, `(assocUnit Y X Z)⁻¹`, the slide `braidNat (b_{X,Y}) (𝟙 Z)`,
the opening `hexSVarLast X Y Z`. -/
theorem breenFramedIsoMirror_hom_unfold (X Y Z : B) :
    (breenFramedIsoMirror X Y Z).hom =
      𝟙 _ ⊗≫ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ◁ (hexS Y X Z).inv ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ ((assocUnit Y X Z).inv ▷ (braid (Y ⊗ X) Z ≫ assocInv Z Y X)) ⊗≫
        assocInv X Y Z ◁ ((braidNat (braid X Y) (𝟙 Z)).hom ▷ assocInv Z Y X) ⊗≫
        (hexSVarLast X Y Z).hom ▷ ((𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X) ⊗≫ 𝟙 _ := by
  simp only [breenFramedIsoMirror, hexSVarFirst, varSrcFirst, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    whiskerLeft_comp, Category.assoc]
  bicategory

/-- `(breenFramedIsoMirror X Y Z)⁻¹` as the chain: `hexS X Y Z` inverted under `a_{Z,X,Y}`, `assocCounit Z X Y`, the slide inverted,
the opening `hexSVarFirst Y X Z`. -/
theorem breenFramedIsoMirror_inv_unfold (X Y Z : B) :
    (breenFramedIsoMirror X Y Z).inv =
      𝟙 _ ⊗≫ (hexS X Y Z).inv ▷ (assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X) ⊗≫
        (assocInv X Y Z ≫ braid (X ⊗ Y) Z) ◁ ((assocCounit Z X Y).hom ▷ ((𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X)) ⊗≫
        assocInv X Y Z ◁ ((braidNat (braid X Y) (𝟙 Z)).inv ▷ assocInv Z Y X) ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ (hexSVarFirst Y X Z).hom ⊗≫ 𝟙 _ := by
  simp only [breenFramedIsoMirror, hexSVarLast, varSrcLast, bicategoricalIsoComp, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv,
    whiskerLeftIso_inv, whiskerRightIso_inv, comp_whiskerRight, Category.assoc]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
