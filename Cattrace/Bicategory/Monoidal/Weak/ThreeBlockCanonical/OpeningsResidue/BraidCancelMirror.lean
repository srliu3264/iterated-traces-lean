import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.BraidCancel

/-!
# The second-slot twin of `braidNat_sandwich_cancel` (for the mirror residue (O°), su's generator)

`braidNat_sandwich_cancel` reads a tail cell through `braidNat f (𝟙 Y)` (the braided strand in the SECOND slot of `b`); the mirror
(O°) braids the strand in the FIRST slot and needs the same cancellation for `braidNat (𝟙 Y) f` (the mirror's `braidNat (𝟙 X') ρ°`).
Both are instances of the generic `whisker_sandwich_cancel`. G2 hand cb, 2026-11-17.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- **`braidNat_sandwich_cancel_mirror`** (second slot): a cell `θ` on the segment after the braiding `b_{Y,A'}` is read, through the
pseudonaturality `braidNat (𝟙 Y) f` of `b` at the identity of `Y` and `f`, as the same cell after `b_{Y,A} ⊙ (f ⊗ U_Y)`:
`(braidNat U_Y f)⁻¹ ▷ h ; ((U_Y ⊗ f) ⊙ b_{Y,A'}) ◁ θ ; (braidNat U_Y f) ▷ h' = (b_{Y,A} ⊙ (f ⊗ U_Y)) ◁ θ` (`whisker_sandwich_cancel`). -/
theorem braidNat_sandwich_cancel_mirror {Y A A' R : B} (f : A ⟶ A') {h h' : A' ⊗ Y ⟶ R} (θ : h ⟶ h') :
    (braidNat (𝟙 Y) f).inv ▷ h ≫ ((𝟙 Y ⊗ₘ f) ≫ braid Y A') ◁ θ ≫ (braidNat (𝟙 Y) f).hom ▷ h' =
      (braid Y A ≫ (f ⊗ₘ 𝟙 Y)) ◁ θ :=
  whisker_sandwich_cancel (braidNat (𝟙 Y) f) θ

end Cattrace.BraidedMonoidalBicategory
