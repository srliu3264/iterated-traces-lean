import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.BraidingLeftUnitor
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Struct

/-!
# (PROD): the unit-syllepsis product in its consumer form — two candidate cells and ONE equation — STATEMENT ONLY

Six CELLS (`unitUTensorPre`, `unitUTensorPost`, `unitUTensorCandidate`, `unitZetaTensorPre`, `unitZetaTensorPost`,
`unitZetaTensorCandidate`) and one named PROPOSITION, `UnitSyllepsisProduct X Z`; this module holds no theorem and no `sorry`, and
nothing is used from the proposition here (typed by SHEAF G4 hand UH, 2026-12-02). Generic at two 0-cells: no datum, no event, no box.

## In words

`I` is the unit 0-cell, `U_W` the identity 1-cell, `b` the braiding, `a`, `a•` the associator and its adjoint inverse, `L_W : I ⊗ W ⟶ W`
and `R_W : W ⊗ I ⟶ W` the unitors, `ν_{A,B} : b_{A,B} ⊙ b_{B,A} ≅ 𝟙` the syllepsis, `R̂ = hexRVar₁`, `Ŝ = hexSVar₁` the variations of the two
hexagon modifications that open one braiding at a tensor into five letters. The unit cells `u_W : b_{I,W} ⊙ R_W ≅ L_W` (`braidUnitUIso W`)
and `ζ_W : b_{W,I} ⊙ L_W ≅ R_W` (`braidUnitZetaIso W`) are derived cells of a braided monoidal bicategory. At a tensor object each has a
CANDIDATE, built from the cell at ONE factor:

* `unitUTensorCandidate X Z : (b_{I,X⊗Z} ⊙ R_{X⊗Z}) ⊙ b_{X,Z} ≅ L_{X⊗Z} ⊙ b_{X,Z}`, seven cells. `unitUTensorPost X Z`: `R̂(I,X,Z)` opens `b_{I,X⊗Z}` into
  `a•_{I,X,Z} ⊙ (b_{I,X} ⊗ U_Z) ⊙ a_{X,I,Z} ⊙ (U_X ⊗ b_{I,Z}) ⊙ a•_{X,Z,I}`; the inverse of the pseudonaturality square of `R` at the crossing
  (`runitNat (braid X Z)`) moves `R` past `b_{X,Z}`; `ρ_{Z,X}` (`rightTwoUnitor Z X`) splits `R_{Z⊗X}` into `a_{Z,X,I} ⊙ (U_Z ⊗ R_X)`; `Ŝ(X,I,Z)⁻¹`
  closes `a_{X,I,Z} ⊙ (U_X ⊗ b_{I,Z}) ⊙ a•_{X,Z,I} ⊙ (b_{X,Z} ⊗ U_I) ⊙ a_{Z,X,I}` into `b_{X⊗I,Z}`. Then the inverse of the pseudonaturality square of `b`
  at `(R_X, U_Z)` (`braidNat (runit X) (𝟙 Z)`), whiskered by `a•_{I,X,Z} ⊙ (b_{I,X} ⊗ U_Z)`. Then `unitUTensorPre X Z`: `u_X ⊗ U_Z`
  (`trComp₂₁ (braidUnitUIso X) Z`) merges `(b_{I,X} ⊗ U_Z) ⊙ (R_X ⊗ U_Z)` into `L_X ⊗ U_Z`; `λ̄_{X,Z}` (the 2-unitor `leftTwoUnitor X Z` solved along
  `a` by `varTgtFirst`) turns `a•_{I,X,Z} ⊙ (L_X ⊗ U_Z)` into `L_{X⊗Z}`.
* `unitZetaTensorCandidate Z T : (b_{Z⊗T,I} ⊙ L_{Z⊗T}) ⊙ b_{Z,T} ≅ R_{Z⊗T} ⊙ b_{Z,T}`, the image of the first under the reversal of `⊗`, seven cells.
  `unitZetaTensorPost Z T`: `Ŝ(Z,T,I)` opens `b_{Z⊗T,I}` into `a_{Z,T,I} ⊙ (U_Z ⊗ b_{T,I}) ⊙ a•_{Z,I,T} ⊙ (b_{Z,I} ⊗ U_T) ⊙ a_{I,Z,T}`; the inverse of the
  pseudonaturality square of `L` at the crossing (`lunitNat (braid Z T)`) moves `L` past `b_{Z,T}`; `λ'_{T,Z}⁻¹`
  (`leftTwoUnitorAssocInv T Z`) splits `L_{T⊗Z}` into `a•_{I,T,Z} ⊙ (L_T ⊗ U_Z)`; `R̂(Z,I,T)⁻¹` closes
  `a•_{Z,I,T} ⊙ (b_{Z,I} ⊗ U_T) ⊙ a_{I,Z,T} ⊙ (U_I ⊗ b_{Z,T}) ⊙ a•_{I,T,Z}` into `b_{Z,I⊗T}`. Then the inverse of the pseudonaturality square of `b` at
  `(U_Z, L_T)` (`braidNat (𝟙 Z) (lunit T)`), whiskered by `a_{Z,T,I} ⊙ (U_Z ⊗ b_{T,I})`. Then `unitZetaTensorPre Z T`: `U_Z ⊗ ζ_T` merges
  `(U_Z ⊗ b_{T,I}) ⊙ (U_Z ⊗ L_T)` into `U_Z ⊗ R_T`; `ρ_{Z,T}⁻¹` turns `a_{Z,T,I} ⊙ (U_Z ⊗ R_T)` into `R_{Z⊗T}`.

* **(PROD)** `UnitSyllepsisProduct X Z`: an equation between two 2-isomorphisms
  `(U_I ⊗ b_{X,Z}) ⊙ ((b_{I,Z⊗X} ⊙ b_{Z⊗X,I}) ⊙ (L_{Z⊗X} ⊙ b_{Z,X})) ⟹ (U_I ⊗ b_{X,Z}) ⊙ (L_{Z⊗X} ⊙ b_{Z,X})`.
  LEFT, four steps: `unitZetaTensorCandidate Z X` behind `(U_I ⊗ b_{X,Z}) ⊙ b_{I,Z⊗X}`; the pasting
  `compNat (braidNat (𝟙 I) (braid X Z)) (runitNat (braid X Z))` of the squares of `b` and of `R` at the crossing `b_{X,Z}`, whiskered by `b_{Z,X}`;
  `unitUTensorCandidate X Z`, whiskered by `b_{Z,X}`; the inverse of the square of `L` at the crossing (`lunitNat (braid X Z)`), whiskered by
  `b_{Z,X}`. RIGHT, two cells: `ν_{I,Z⊗X} ▷ L_{Z⊗X}` and the left unitor of the bicategory, whiskered by `U_I ⊗ b_{X,Z}` in front and by `b_{Z,X}`
  behind.
  The equation has the shape of the unit syllepsis relation of the landed `syllepsis_unit_left_weak W`
  (`a° ; (b_{I,W} ◁ ζ_W) ; u_W = (ν_{I,W} ▷ L_W) ; l°`, node `lem_syllepsis_unit_left_weak`) at `W = Z ⊗ X`, whiskered by `U_I ⊗ b_{X,Z}` in front and
  by `b_{Z,X}` behind, with the two candidates in the places of `ζ_{Z⊗X}` and of `u`; the candidate for `u` is the one at `X ⊗ Z`, and the three
  squares at the crossing around it are those of the naturality of `u` at `b_{X,Z}` (`braidUnitU_naturality`).

The declaration docstrings below speak of "(Ξ₁₂) `BraidNatRunitTensorWeak X Z`" and of "the mirror combined leaf
`BraidNatLunitTensorWeak Z T`". These are two further propositions, each saying that a candidate IS the true cell whiskered by the
crossing (`unitUTensorCandidate X Z = u_{X⊗Z} ▷ b_{X,Z}`, `unitZetaTensorCandidate Z T = ζ_{Z⊗T} ▷ b_{Z,T}`). They are NOT in the library; neither this
module nor the library's proof of (PROD) uses them. They explain the word "candidate" and the words "first", "last" of those docstrings
(positions in the chains of those two propositions).

## The class

The six cells are typed over `BraidedMonoidalBicategoryHexStructWeak` (the braiding with its two hexagon modifications), the
proposition over `SyllepticMonoidalBicategoryStructWeak` (it names the syllepsis; that class has no axiom of the syllepsis). The
library's theorem binds `SymmetricMonoidalBicategoryWeak`: the hexagon side of the product binds `SyllepticMonoidalBicategoryWeak` (the
two sylleptic axioms and the Breen axiom), and the passage from it uses `syllepsis_unit_left_weak`, which is stated over the
symmetric class.

## Where it comes from, and its proof (other modules)

No document states it (neither Stay nor the paper combines the two sylleptic hexagon axioms with the Breen axiom at a unit object:
node `lem_unit_syllepsis_breen_product_weak`). The library proves it in two steps. The hexagon side `UnitSyllepsisHexProduct X Z` —
one equation with no unitor — is stated in `Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisHexProduct` and proved as
`unitSyllepsisHexProduct` in `Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisHexProductProof` (group G3, node
`lem_unit_syllepsis_hex_product_weak`). The implication `unitSyllepsisProduct_of_hexProduct`
(`Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisProductBridge`) unfolds the two candidates and uses `syllepsis_unit_left_weak X`, the
modification axiom of the syllepsis at `(L_X, U_Z)` and the pseudonaturality of `L` at the pair `(b_{X,Z}, b_{Z,X})`. The same product in the
form of the axioms is `unitSyllepsisProduct_axiomForm` (`Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisProductAxiomForm`).

## The consumer

The bridge (U) of G4's direct route for the weak big square, in later modules.

Triangle weights: none (triangle 0 | 0, triangleDual 0 | 0). Syllepsis cells: left none — the left side holds `u_X` and `ζ_X` once each —,
right `ν_{I,Z⊗X}`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

noncomputable section

section Candidates

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- The first two cells of the chain of (Ξ₁₂) at `(X, Z)`: `u_X ⊗ U_Z` merges `b_{I,X} ⊙ R_X` into `L_X`; `λ̄_{X,Z}` (Stay's `λ` solved along `a`)
turns `a•_{I,X,Z} ⊙ (L_X ⊗ U_Z)` into `L_{X⊗Z}`. -/
def unitUTensorPre (X Z : B) :
    (assocInv (unitObj B) X Z ≫ (braid (unitObj B) X ⊗ₘ 𝟙 Z)) ≫ ((runit X ⊗ₘ 𝟙 Z) ≫ braid X Z) ≅
      lunit (X ⊗ Z) ≫ braid X Z :=
  Iso.refl ((assocInv (unitObj B) X Z ≫ (braid (unitObj B) X ⊗ₘ 𝟙 Z)) ≫ ((runit X ⊗ₘ 𝟙 Z) ≫ braid X Z)) ≪⊗≫
    whiskerLeftIso (assocInv (unitObj B) X Z) (whiskerRightIso (trComp₂₁ (braidUnitUIso X) Z) (braid X Z)) ≪⊗≫
    whiskerRightIso (varTgtFirst (assocCounit (unitObj B) X Z) (leftTwoUnitor X Z)) (braid X Z)

/-- The last four cells of the chain of (Ξ₁₂) at `(X, Z)`: `R̂(I,X,Z)` opens `b_{I,X⊗Z}` into five letters; `(R_{b_{X,Z}})⁻¹` moves `R` past the
crossing; `ρ_{Z,X}` splits `R_{Z⊗X}` into `a ⊙ (U_Z ⊗ R_X)`; `Ŝ(X,I,Z)⁻¹` merges five letters into `b_{X⊗I,Z}`. -/
def unitUTensorPost (X Z : B) :
    (braid (unitObj B) (X ⊗ Z) ≫ runit (X ⊗ Z)) ≫ braid X Z ≅
      (assocInv (unitObj B) X Z ≫ (braid (unitObj B) X ⊗ₘ 𝟙 Z)) ≫ (braid (X ⊗ unitObj B) Z ≫ (𝟙 Z ⊗ₘ runit X)) :=
  Iso.refl ((braid (unitObj B) (X ⊗ Z) ≫ runit (X ⊗ Z)) ≫ braid X Z) ≪⊗≫
    whiskerRightIso (hexRVar₁ (unitObj B) X Z) (runit (X ⊗ Z) ≫ braid X Z) ≪⊗≫
    whiskerLeftIso (assocInv (unitObj B) X Z ≫ (braid (unitObj B) X ⊗ₘ 𝟙 Z) ≫ assoc X (unitObj B) Z ≫
        (𝟙 X ⊗ₘ braid (unitObj B) Z) ≫ assocInv X Z (unitObj B))
      (runitNat (braid X Z)).symm ≪⊗≫
    whiskerLeftIso (assocInv (unitObj B) X Z ≫ (braid (unitObj B) X ⊗ₘ 𝟙 Z) ≫ assoc X (unitObj B) Z ≫
        (𝟙 X ⊗ₘ braid (unitObj B) Z) ≫ assocInv X Z (unitObj B) ≫ (braid X Z ⊗ₘ 𝟙 (unitObj B)))
      (rightTwoUnitor Z X) ≪⊗≫
    whiskerLeftIso (assocInv (unitObj B) X Z ≫ (braid (unitObj B) X ⊗ₘ 𝟙 Z))
      (whiskerRightIso (hexSVar₁ X (unitObj B) Z).symm (𝟙 Z ⊗ₘ runit X)) ≪⊗≫
    Iso.refl ((assocInv (unitObj B) X Z ≫ (braid (unitObj B) X ⊗ₘ 𝟙 Z)) ≫ (braid (X ⊗ unitObj B) Z ≫ (𝟙 Z ⊗ₘ runit X)))

/-- **The candidate for `u_{X⊗Z}`, whiskered by `b_{X,Z}`**: the last four cells of the chain of (Ξ₁₂), the inverse of the square
`b_{(R_X, U_Z)}` (whiskered by `a•_{I,X,Z} ⊙ (b_{I,X} ⊗ U_Z)`), the first two cells. (Ξ₁₂) `BraidNatRunitTensorWeak X Z` says that it is
`u_{X⊗Z} ▷ b_{X,Z}`. -/
def unitUTensorCandidate (X Z : B) :
    (braid (unitObj B) (X ⊗ Z) ≫ runit (X ⊗ Z)) ≫ braid X Z ≅ lunit (X ⊗ Z) ≫ braid X Z :=
  unitUTensorPost X Z ≪≫
    (whiskerLeftIso (assocInv (unitObj B) X Z ≫ (braid (unitObj B) X ⊗ₘ 𝟙 Z)) (braidNat (runit X) (𝟙 Z))).symm ≪≫
    unitUTensorPre X Z

/-- The first two cells of the chain of the mirror combined leaf at `(Z, T)`: `U_Z ⊗ ζ_T` merges `b_{T,I} ⊙ L_T` into `R_T`; `ρ_{Z,T}⁻¹` turns
`a_{Z,T,I} ⊙ (U_Z ⊗ R_T)` into `R_{Z⊗T}`. -/
def unitZetaTensorPre (Z T : B) :
    (assoc Z T (unitObj B) ≫ (𝟙 Z ⊗ₘ braid T (unitObj B))) ≫ ((𝟙 Z ⊗ₘ lunit T) ≫ braid Z T) ≅
      runit (Z ⊗ T) ≫ braid Z T :=
  Iso.refl ((assoc Z T (unitObj B) ≫ (𝟙 Z ⊗ₘ braid T (unitObj B))) ≫ ((𝟙 Z ⊗ₘ lunit T) ≫ braid Z T)) ≪⊗≫
    whiskerLeftIso (assoc Z T (unitObj B))
      (whiskerRightIso (tensorLeftIso₁₂ Z (braidUnitZetaIso T).symm).symm (braid Z T)) ≪⊗≫
    whiskerRightIso (rightTwoUnitor Z T).symm (braid Z T)

/-- The last four cells of the chain of the mirror combined leaf at `(Z, T)`: `Ŝ(Z,T,I)` opens `b_{Z⊗T,I}` into five letters; `(L_{b_{Z,T}})⁻¹`
moves `L` past the crossing; `λ'_{T,Z}⁻¹` splits `L_{T⊗Z}` into `a• ⊙ (L_T ⊗ U_Z)`; `R̂(Z,I,T)⁻¹` merges five letters into `b_{Z,I⊗T}`. -/
def unitZetaTensorPost (Z T : B) :
    (braid (Z ⊗ T) (unitObj B) ≫ lunit (Z ⊗ T)) ≫ braid Z T ≅
      (assoc Z T (unitObj B) ≫ (𝟙 Z ⊗ₘ braid T (unitObj B))) ≫ (braid Z (unitObj B ⊗ T) ≫ (lunit T ⊗ₘ 𝟙 Z)) :=
  Iso.refl ((braid (Z ⊗ T) (unitObj B) ≫ lunit (Z ⊗ T)) ≫ braid Z T) ≪⊗≫
    whiskerRightIso (hexSVar₁ Z T (unitObj B)) (lunit (Z ⊗ T) ≫ braid Z T) ≪⊗≫
    whiskerLeftIso (assoc Z T (unitObj B) ≫ (𝟙 Z ⊗ₘ braid T (unitObj B)) ≫ assocInv Z (unitObj B) T ≫
        (braid Z (unitObj B) ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) Z T)
      (lunitNat (braid Z T)).symm ≪⊗≫
    whiskerLeftIso (assoc Z T (unitObj B) ≫ (𝟙 Z ⊗ₘ braid T (unitObj B)) ≫ assocInv Z (unitObj B) T ≫
        (braid Z (unitObj B) ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) Z T ≫ (𝟙 (unitObj B) ⊗ₘ braid Z T))
      (leftTwoUnitorAssocInv T Z).symm ≪⊗≫
    whiskerLeftIso (assoc Z T (unitObj B) ≫ (𝟙 Z ⊗ₘ braid T (unitObj B)))
      (whiskerRightIso (hexRVar₁ Z (unitObj B) T).symm (lunit T ⊗ₘ 𝟙 Z)) ≪⊗≫
    Iso.refl ((assoc Z T (unitObj B) ≫ (𝟙 Z ⊗ₘ braid T (unitObj B))) ≫ (braid Z (unitObj B ⊗ T) ≫ (lunit T ⊗ₘ 𝟙 Z)))

/-- **The candidate for `ζ_{Z⊗T}`, whiskered by `b_{Z,T}`**: the last four cells of the chain of the mirror combined leaf, the inverse of
the square `b_{(U_Z, L_T)}` (whiskered by `a_{Z,T,I} ⊙ (U_Z ⊗ b_{T,I})`), the first two cells. The mirror combined leaf
`BraidNatLunitTensorWeak Z T` says that it is `ζ_{Z⊗T} ▷ b_{Z,T}`. -/
def unitZetaTensorCandidate (Z T : B) :
    (braid (Z ⊗ T) (unitObj B) ≫ lunit (Z ⊗ T)) ≫ braid Z T ≅ runit (Z ⊗ T) ≫ braid Z T :=
  unitZetaTensorPost Z T ≪≫
    (whiskerLeftIso (assoc Z T (unitObj B) ≫ (𝟙 Z ⊗ₘ braid T (unitObj B))) (braidNat (𝟙 Z) (lunit T))).symm ≪≫
    unitZetaTensorPre Z T

end Candidates

section Product

open SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- **(PROD)** (a proposition; NOT proved): the candidate for `ζ` at `Z ⊗ X` and the candidate for `u` at `X ⊗ Z`, carried to `Z ⊗ X` along
the crossing `g = b_{X,Z}` (the naturality square of `u` at `g`, with Breen's face `braidNat (𝟙 I) (braid X Z)`), satisfy the unit
syllepsis relation at `Z ⊗ X` — 2-isomorphisms
`(U_I ⊗ b_{X,Z}) ⊙ (b_{I,Z⊗X} ⊙ b_{Z⊗X,I}) ⊙ L_{Z⊗X} ⊙ b_{Z,X} ⟹ (U_I ⊗ b_{X,Z}) ⊙ L_{Z⊗X} ⊙ b_{Z,X}`. Generic in `X`, `Z`; no datum, no triangle 2-cell
(triangle 0 | 0, triangleDual 0 | 0); syllepsis 0 | 1 (`ν_{I,Z⊗X}`), the left side holding `u_X`, `ζ_X` once each. -/
def UnitSyllepsisProduct (X Z : B) : Prop :=
  Iso.refl ((𝟙 (unitObj B) ⊗ₘ braid X Z) ≫
        ((braid (unitObj B) (Z ⊗ X) ≫ braid (Z ⊗ X) (unitObj B)) ≫ (lunit (Z ⊗ X) ≫ braid Z X))) ≪⊗≫
      whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ braid X Z)
        (whiskerLeftIso (braid (unitObj B) (Z ⊗ X)) (unitZetaTensorCandidate Z X)) ≪⊗≫
      whiskerRightIso (compNat (braidNat (𝟙 (unitObj B)) (braid X Z)) (runitNat (braid X Z))) (braid Z X) ≪⊗≫
      whiskerRightIso (unitUTensorCandidate X Z) (braid Z X) ≪⊗≫
      whiskerRightIso (lunitNat (braid X Z)).symm (braid Z X) ≪⊗≫
      Iso.refl ((𝟙 (unitObj B) ⊗ₘ braid X Z) ≫ (lunit (Z ⊗ X) ≫ braid Z X)) =
    Iso.refl ((𝟙 (unitObj B) ⊗ₘ braid X Z) ≫
        ((braid (unitObj B) (Z ⊗ X) ≫ braid (Z ⊗ X) (unitObj B)) ≫ (lunit (Z ⊗ X) ≫ braid Z X))) ≪⊗≫
      whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ braid X Z)
        (whiskerRightIso (whiskerRightIso (syllepsis (unitObj B) (Z ⊗ X)) (lunit (Z ⊗ X)) ≪≫ λ_ (lunit (Z ⊗ X)))
          (braid Z X)) ≪⊗≫
      Iso.refl ((𝟙 (unitObj B) ⊗ₘ braid X Z) ≫ (lunit (Z ⊗ X) ≫ braid Z X))

end Product

end

end BraidedMonoidalBicategory

end Cattrace
