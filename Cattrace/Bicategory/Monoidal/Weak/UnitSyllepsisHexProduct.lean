import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Struct

/-!
# (HEX): the unit-syllepsis product on its hexagon side — ONE equation with no unitor — STATEMENT ONLY

One CELL, `unitHexH₀ X Z`, and one named PROPOSITION, `UnitSyllepsisHexProduct X Z`; this module holds no theorem and no `sorry`, and
nothing is used from the proposition here (typed by SHEAF G4 hand UN, 2026-12-02; frame checked cell by cell by G3 hand PX before the
landing). Generic at two 0-cells `X`, `Z`: no datum, no event, no box, NO UNITOR, no `u`, no `ζ`.

## In words

`I` is the unit 0-cell, `b` the braiding, `a`, `a•` the associator and its adjoint inverse, `ν_{A,B} : b_{A,B} ⊙ b_{B,A} ≅ 𝟙` the syllepsis,
`R₁ = hexRVar₁`, `S₁ = hexSVar₁` the variations of the two hexagon modifications that open one braiding at a tensor into five letters.

* `unitHexH₀ X Z` — a 2-isomorphism
  `(U_I ⊗ b_{X,Z}) ⊙ (b_{I,Z⊗X} ⊙ b_{Z⊗X,I}) ⊙ (U_I ⊗ b_{Z,X}) ⊙ a•_{I,X,Z}  ⟹  a•_{I,X,Z} ⊙ b_{I⊗X,Z} ⊙ b_{Z,I⊗X}`, seven cells:
  (h1) `S₁(Z,X,I)` opens `b_{Z⊗X,I}` into `a_{Z,X,I} ⊙ (U_Z ⊗ b_{X,I}) ⊙ a•_{Z,I,X} ⊙ (b_{Z,I} ⊗ U_X) ⊙ a_{I,Z,X}`;
  (h2) `R₁(Z,I,X)⁻¹` closes `a•_{Z,I,X} ⊙ (b_{Z,I} ⊗ U_X) ⊙ a_{I,Z,X} ⊙ (U_I ⊗ b_{Z,X}) ⊙ a•_{I,X,Z}` into `b_{Z,I⊗X}`;
  (h3) the pseudonaturality square of `b` at `(U_I, b_{X,Z})`: `(U_I ⊗ b_{X,Z}) ⊙ b_{I,Z⊗X} ≅ b_{I,X⊗Z} ⊙ (b_{X,Z} ⊗ U_I)` — a face of `breen I X Z`;
  (h4) `R₁(I,X,Z)` opens `b_{I,X⊗Z}` into `a•_{I,X,Z} ⊙ (b_{I,X} ⊗ U_Z) ⊙ a_{X,I,Z} ⊙ (U_X ⊗ b_{I,Z}) ⊙ a•_{X,Z,I}`;
  (h5) `S₁(X,I,Z)⁻¹` closes `a_{X,I,Z} ⊙ (U_X ⊗ b_{I,Z}) ⊙ a•_{X,Z,I} ⊙ (b_{X,Z} ⊗ U_I) ⊙ a_{Z,X,I}` into `b_{X⊗I,Z}`;
  (h6) the pseudonaturality square of `b` at `(b_{I,X}, U_Z)`: `(b_{I,X} ⊗ U_Z) ⊙ b_{X⊗I,Z} ≅ b_{I⊗X,Z} ⊙ (U_Z ⊗ b_{I,X})` — the other face of `breen I X Z`;
  (h7) `U_Z ⊗ ν_{I,X}` (`whiskerLeftEquivCounit Z (syllepsis I X)`) removes `(U_Z ⊗ b_{I,X}) ⊙ (U_Z ⊗ b_{X,I})`.
  The four hexagons, in the same `Var₁` forms, are those of the two candidates of the consumer form of the product (`unitUTensorPost X Z`:
  `R₁(I,X,Z)`, `S₁(X,I,Z)⁻¹`; `unitZetaTensorPost Z X`: `S₁(Z,X,I)`, `R₁(Z,I,X)⁻¹`), which G4's direct route for the weak big square states
  in a later module.

* **(HEX)** `UnitSyllepsisHexProduct X Z`: `unitHexH₀ X Z` followed by `ν_{I⊗X,Z}` equals `ν_{I,Z⊗X}` followed by `U_I ⊗ ν_{X,Z}`
  (`whiskerLeftEquivCounit I (syllepsis X Z)`) — 2-isomorphisms from the source of `unitHexH₀ X Z` to `a•_{I,X,Z}`.

## The class

The cell and the proposition are typed over `SyllepticMonoidalBicategoryStructWeak` (the braiding with its hexagon modifications and
the syllepsis, no axiom). The proposition is NOT a theorem of that class: it needs the two sylleptic axioms and the Breen axiom. Its
theorem binds `SyllepticMonoidalBicategoryWeak`; no symmetry axiom and no unit axiom enters.

## Why it is true (the proof belongs to another module, of group G3)

Weights (`r̂`, `s` of the two hexagon modifications, `ν` of the syllepsis; pseudonaturality squares weigh 1):
`s(Z,X,I) · r̂(Z,I,X)⁻¹ · r̂(I,X,Z) · s(X,I,Z)⁻¹ · ν(I,X) · ν(I⊗X,Z) = ν(I,Z⊗X) · ν(X,Z)`, which is the product of three instances of axioms of a
sylleptic monoidal bicategory: the sylleptic axiom against `R` at `(I, Z, X)` (`ν(I,Z⊗X) = r̂(I,Z,X) s(Z,X,I) ν(I,X) ν(I,Z)`), the inverse of the
sylleptic axiom against `S` at `(I, X, Z)` (`ν(I⊗X,Z) = s(I,X,Z) r̂(Z,I,X) ν(I,Z) ν(X,Z)`) and the Breen axiom at `(I, X, Z)`
(`r̂(I,X,Z)⁻¹ r̂(I,Z,X) = s(X,I,Z)⁻¹ s(I,X,Z)`) — the certificate of
`Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisProductAxiomForm` (`unitSyllepsisProduct_axiomForm`, node
`lem_unit_syllepsis_breen_product_weak`). By the frame check, the pasting meets the cells with landed equations: (h3), (h4), (h6) are cells of the class
field `breen I X Z`, letter for letter; (h5) is Breen's `(hexSVarFirst X I Z)⁻¹` up to the counit of `a_{Z,X,I}`, which meets the unit
in front of (h1) in one triangle identity of `a`; (h1), (h7) and `ν_{I,Z⊗X}` are cells of `syllepsis_hexR_counit_form_var₁ I X Z`
(`…Weak.ThreeBlockXiAssoc.FullTurn.NuRVar`); (h2), `ν_{I⊗X,Z}` and `U_I ⊗ ν_{X,Z}` are cells of `syllepsis_hexS_counit_form I X Z`
(`…Weak.SyllepsisCounitForms`), with the triangle identities of `a`.

## The consumer

The unit side of the bridge of G4's direct route: (HEX) at `X`, `Z` gives the unit-syllepsis product in its consumer form — the two
candidates of the product, with their `ρ` pair and `R`-naturality pair cancelled, are `unitHexH₀ X Z` between the cells of the unitors,
`u_X`, `ζ_X` and two pseudonaturality squares of `b` at the unitors of `X`.

Triangle weights: none (triangle 0 | 0, triangleDual 0 | 0). Syllepsis cells: left `ν_{I,X}`, `ν_{I⊗X,Z}`; right `ν_{I,Z⊗X}`, `ν_{X,Z}`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

noncomputable section

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- **The hexagon side of the unit-syllepsis product**: seven cells — `S₁(Z,X,I)`, `R₁(Z,I,X)⁻¹`, the square of `b` at `(U_I, b_{X,Z})`,
`R₁(I,X,Z)`, `S₁(X,I,Z)⁻¹`, the square of `b` at `(b_{I,X}, U_Z)`, `U_Z ⊗ ν_{I,X}` — from
`(U_I ⊗ b_{X,Z}) ⊙ (b_{I,Z⊗X} ⊙ b_{Z⊗X,I}) ⊙ (U_I ⊗ b_{Z,X}) ⊙ a•_{I,X,Z}` to `a•_{I,X,Z} ⊙ b_{I⊗X,Z} ⊙ b_{Z,I⊗X}`. No unitor. -/
def unitHexH₀ (X Z : B) :
    (𝟙 (unitObj B) ⊗ₘ braid X Z) ≫ ((braid (unitObj B) (Z ⊗ X) ≫ braid (Z ⊗ X) (unitObj B)) ≫
        ((𝟙 (unitObj B) ⊗ₘ braid Z X) ≫ assocInv (unitObj B) X Z)) ≅
      assocInv (unitObj B) X Z ≫ (braid (unitObj B ⊗ X) Z ≫ braid Z (unitObj B ⊗ X)) :=
  Iso.refl ((𝟙 (unitObj B) ⊗ₘ braid X Z) ≫ ((braid (unitObj B) (Z ⊗ X) ≫ braid (Z ⊗ X) (unitObj B)) ≫
        ((𝟙 (unitObj B) ⊗ₘ braid Z X) ≫ assocInv (unitObj B) X Z))) ≪⊗≫
    whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ braid X Z) ≫ braid (unitObj B) (Z ⊗ X))
      (whiskerRightIso (hexSVar₁ Z X (unitObj B)) ((𝟙 (unitObj B) ⊗ₘ braid Z X) ≫ assocInv (unitObj B) X Z)) ≪⊗≫
    whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ braid X Z) ≫ braid (unitObj B) (Z ⊗ X) ≫ assoc Z X (unitObj B) ≫
        (𝟙 Z ⊗ₘ braid X (unitObj B)))
      (hexRVar₁ Z (unitObj B) X).symm ≪⊗≫
    whiskerRightIso (braidNat (𝟙 (unitObj B)) (braid X Z))
      (assoc Z X (unitObj B) ≫ (𝟙 Z ⊗ₘ braid X (unitObj B)) ≫ braid Z (unitObj B ⊗ X)) ≪⊗≫
    whiskerRightIso (hexRVar₁ (unitObj B) X Z)
      ((braid X Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc Z X (unitObj B) ≫ (𝟙 Z ⊗ₘ braid X (unitObj B)) ≫ braid Z (unitObj B ⊗ X)) ≪⊗≫
    whiskerLeftIso (assocInv (unitObj B) X Z ≫ (braid (unitObj B) X ⊗ₘ 𝟙 Z))
      (whiskerRightIso (hexSVar₁ X (unitObj B) Z).symm ((𝟙 Z ⊗ₘ braid X (unitObj B)) ≫ braid Z (unitObj B ⊗ X))) ≪⊗≫
    whiskerLeftIso (assocInv (unitObj B) X Z)
      (whiskerRightIso (braidNat (braid (unitObj B) X) (𝟙 Z)) ((𝟙 Z ⊗ₘ braid X (unitObj B)) ≫ braid Z (unitObj B ⊗ X))) ≪⊗≫
    whiskerLeftIso (assocInv (unitObj B) X Z ≫ braid (unitObj B ⊗ X) Z)
      (whiskerRightIso (whiskerLeftEquivCounit Z (syllepsis (unitObj B) X)) (braid Z (unitObj B ⊗ X))) ≪⊗≫
    Iso.refl (assocInv (unitObj B) X Z ≫ (braid (unitObj B ⊗ X) Z ≫ braid Z (unitObj B ⊗ X)))

/-- **(HEX)** (a proposition; NOT proved here): the hexagon side `unitHexH₀ X Z` followed by `ν_{I⊗X,Z}` is `ν_{I,Z⊗X}` followed by
`U_I ⊗ ν_{X,Z}` — 2-isomorphisms `(U_I ⊗ b_{X,Z}) ⊙ (b_{I,Z⊗X} ⊙ b_{Z⊗X,I}) ⊙ (U_I ⊗ b_{Z,X}) ⊙ a•_{I,X,Z} ⟹ a•_{I,X,Z}`. Generic in `X`, `Z`; no datum, no unitor, no
triangle 2-cell (triangle 0 | 0, triangleDual 0 | 0); syllepsis `ν_{I,X}`, `ν_{I⊗X,Z}` | `ν_{I,Z⊗X}`, `ν_{X,Z}`. -/
def UnitSyllepsisHexProduct (X Z : B) : Prop :=
  unitHexH₀ X Z ≪⊗≫ whiskerLeftIso (assocInv (unitObj B) X Z) (syllepsis (unitObj B ⊗ X) Z) ≪⊗≫
      Iso.refl (assocInv (unitObj B) X Z) =
    Iso.refl ((𝟙 (unitObj B) ⊗ₘ braid X Z) ≫ ((braid (unitObj B) (Z ⊗ X) ≫ braid (Z ⊗ X) (unitObj B)) ≫
        ((𝟙 (unitObj B) ⊗ₘ braid Z X) ≫ assocInv (unitObj B) X Z))) ≪⊗≫
      whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ braid X Z)
        (whiskerRightIso (syllepsis (unitObj B) (Z ⊗ X)) ((𝟙 (unitObj B) ⊗ₘ braid Z X) ≫ assocInv (unitObj B) X Z)) ≪⊗≫
      whiskerRightIso (whiskerLeftEquivCounit (unitObj B) (syllepsis X Z)) (assocInv (unitObj B) X Z) ≪⊗≫
      Iso.refl (assocInv (unitObj B) X Z)

end

end BraidedMonoidalBicategory

end Cattrace
