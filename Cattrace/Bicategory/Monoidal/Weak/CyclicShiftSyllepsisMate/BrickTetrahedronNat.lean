import Cattrace.Bicategory.Monoidal.Weak.SyllepsisYangBaxterMirror
import Cattrace.Bicategory.Monoidal.BraidingNaturality

/-!
# BRK-T (passer form), part 1: the braiding's square at the triangle word is natural in the Yang–Baxter 2-cell

Brick for Stage 3 of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand LA, 2026-11-18; CS's `P0_M_B_REGIONS.md` "BRK-T, the form needed (passer form)",
DESIGN57 §7.6.P0 M-(B), block B1.2). For a passer `X` and the triangle (Y,Z,W): `f` = the source of `breenFramedIsoMirror Y Z W` (the framed word
`YZ · YW · ZW`), `g` = its target (`ZW · YW · YZ`), `θ = (breenFramedIsoMirror Y Z W).hom : f ⟶ g`. The square of the braiding at `(U_X, f)` followed by
`b_{X,−} ◁ (θ ⊗ U_X)` equals `(U_X ⊗ θ) ▷ b_{X,−}` followed by the square at `(U_X, g)`: the strand `X` passes the triangle, then the triangle flips, or the
triangle flips, then `X` passes it. This is ONE instance of the 2-naturality axiom of the braiding, `(braidEquiv B).hom.naturality_naturality` at the 2-cell
`(𝟙 (𝟙 X), θ)` of `B × B` (the landed `braidNat_natural (𝟙 (𝟙 X)) θ`, `Cattrace.Bicategory.Monoidal.BraidingNaturality`), the whiskers `U_X ⊗ θ`, `θ ⊗ U_X`
being `tensorLeftIso₁₁ X _`, `tensorRightIso₁₁ _ X` (`Weak/Sylleptic`). Binder `[BraidedMonoidalBicategoryHexStructWeak B]` (the Yang–Baxter cell only).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- **BRK-T, (T-nat).** `(U_X ⊗ θ) ▷ b_{X,(W⊗Z)⊗Y} ≫ b_{(U_X, g)} = b_{(U_X, f)} ≫ b_{X,Y⊗(Z⊗W)} ◁ (θ ⊗ U_X)` for `θ = breenFramedIsoMirror Y Z W : f ≅ g`. -/
theorem braidNat_triangle_naturality (X Y Z W : B) :
    (tensorLeftIso₁₁ X (breenFramedIsoMirror Y Z W)).hom ▷ braid X ((W ⊗ Z) ⊗ Y) ≫
        (braidNat (𝟙 X) ((𝟙 Y ⊗ₘ braid Z W) ≫ assocInv Y W Z ≫ (braid Y W ⊗ₘ 𝟙 Z) ≫ assoc W Y Z ≫ (𝟙 W ⊗ₘ braid Y Z) ≫ assocInv W Z Y)).hom =
      (braidNat (𝟙 X) (assocInv Y Z W ≫ (braid Y Z ⊗ₘ 𝟙 W) ≫ assoc Z Y W ≫ (𝟙 Z ⊗ₘ braid Y W) ≫ assocInv Z W Y ≫ (braid Z W ⊗ₘ 𝟙 Y))).hom ≫
        braid X (Y ⊗ (Z ⊗ W)) ◁ (tensorRightIso₁₁ (breenFramedIsoMirror Y Z W) X).hom := by
  have h := braidNat_natural (𝟙 (𝟙 X)) (breenFramedIsoMirror Y Z W).hom
  simpa only [tensorLeftIso₁₁, tensorRightIso₁₁, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom] using h

end BraidedMonoidalBicategory
end Cattrace
