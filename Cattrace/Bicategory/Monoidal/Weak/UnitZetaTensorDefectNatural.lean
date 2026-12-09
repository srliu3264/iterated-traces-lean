import Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisDefects
import Cattrace.Bicategory.ComponentModification
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Struct

/-!
# The `ζ`-defect at a tensor is a modification in its second variable: the statement

One named proposition and its written-out form; the proposition is not proved in this module, no `sorry`
(typed by SHEAF G4 hand UN, 2026-12-02). Generic in a 0-cell `Z` and a 1-cell `f : T ⟶ T'`: no event and no syllepsis cell occur.

`I` is the unit 0-cell, `U_W` the identity 1-cell, `b` the braiding, `R_W` the right unitor. `unitZetaTensorDefect Z T`
(`Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisDefects`), written `δ_H(Z,T)`, is a 2-automorphism of the 1-cell
`R_{Z⊗T} ⊙ b_{Z,T} : (Z ⊗ T) ⊗ I ⟶ T ⊗ Z`. For fixed `Z` these 1-cells are the components of a pseudonatural transformation in `T`,
whose naturality 2-cell at `f : T ⟶ T'` is the pasting

`N_f = compNat (runitNat (𝟙 Z ⊗ₘ f)) (braidNat (𝟙 Z) f) : ((U_Z ⊗ f) ⊗ U_I) ⊙ (R_{Z⊗T'} ⊙ b_{Z,T'}) ≅ (R_{Z⊗T} ⊙ b_{Z,T}) ⊙ (f ⊗ U_Z)`.

* `UnitZetaTensorDefectNatural Z f : Prop` — the defects form a MODIFICATION of that transformation to itself: the modification axiom
  at `f`, `IsModif N_f N_f δ_H(Z,T') δ_H(Z,T)` (`Cattrace.Bicategory.ComponentModification`).
* `unitZetaTensorDefectNatural_iff Z f` (PROVED, by `Iff.rfl`) — the statement written out:
  `((U_Z ⊗ f) ⊗ U_I) ◁ δ_H(Z,T') ≫ N_f = N_f ≫ δ_H(Z,T) ▷ (f ⊗ U_Z)`.

**The class.** Typed over `BraidedMonoidalBicategoryHexStructWeak`, and the theorem binds it.

**Where it is proved.** `unitZetaTensorDefect_natural` of `Cattrace.Bicategory.Monoidal.Weak.UnitZetaTensorDefectNaturalProof`.

**Source.** No document states it; the defect and its naturality belong to the treatment of the unit cells of the braiding in this
formalization.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- **The `ζ`-defect at a tensor is a modification in its second variable** (a proposition; NOT proved here): the modification axiom
at `f : T ⟶ T'` for the automorphisms `unitZetaTensorDefect Z T` of the transformation `T ↦ R_{Z⊗T} ⊙ b_{Z,T}`, whose naturality 2-cell at
`f` is `compNat (runitNat (𝟙 Z ⊗ₘ f)) (braidNat (𝟙 Z) f)`. No datum; no syllepsis. -/
def UnitZetaTensorDefectNatural (Z : B) {T T' : B} (f : T ⟶ T') : Prop :=
  IsModif (compNat (runitNat (𝟙 Z ⊗ₘ f)) (braidNat (𝟙 Z) f)) (compNat (runitNat (𝟙 Z ⊗ₘ f)) (braidNat (𝟙 Z) f))
    (unitZetaTensorDefect Z T').hom (unitZetaTensorDefect Z T).hom

/-- The statement written out: `((U_Z ⊗ f) ⊗ U_I) ◁ δ_H(Z,T') ≫ N_f = N_f ≫ δ_H(Z,T) ▷ (f ⊗ U_Z)`. -/
theorem unitZetaTensorDefectNatural_iff (Z : B) {T T' : B} (f : T ⟶ T') :
    UnitZetaTensorDefectNatural Z f ↔
      ((𝟙 Z ⊗ₘ f) ⊗ₘ 𝟙 (unitObj B)) ◁ (unitZetaTensorDefect Z T').hom ≫
          (compNat (runitNat (𝟙 Z ⊗ₘ f)) (braidNat (𝟙 Z) f)).hom =
        (compNat (runitNat (𝟙 Z ⊗ₘ f)) (braidNat (𝟙 Z) f)).hom ≫ (unitZetaTensorDefect Z T).hom ▷ (f ⊗ₘ 𝟙 Z) :=
  Iff.rfl

end BraidedMonoidalBicategory

end Cattrace
