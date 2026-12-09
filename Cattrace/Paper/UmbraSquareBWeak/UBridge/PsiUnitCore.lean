import Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracketUpper
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Struct

/-!
# The three-object cell `Ψ` of the braiding, and its unit core as a proposition

`psiCell X V Z` (`Ψ`) is a 2-isomorphism from `psiSrc X V Z = b_{X,V⊗Z} ⊙ a_{V,Z,X} ⊙ b_{V,Z⊗X}` to
`psiTgt X V Z = a•_{X,V,Z} ⊙ b_{X⊗V,Z} ⊙ a•_{Z,X,V}` (1-cells `X ⊗ (V ⊗ Z) ⟶ (Z ⊗ X) ⊗ V`), built from seven cells: two hexagon
modifications `R` varied along the associator, the inverse of a hexagon modification `S`, the unit and the counit of the
associator, the inverse of a pseudonaturality square of the braiding, and one syllepsis — "`X` over `V ⊗ Z`, then `V` over `Z ⊗ X`" is
"`X ⊗ V` over `Z`". The module holds the two words, three 2-isomorphisms and one proposition; no theorem, no `sorry` (typed by SHEAF
G4 hand UE, 2026-12-02). No event, no datum, no triangle 2-cell occurs.

## In words

`I` is the unit 0-cell, `U_W` the identity 1-cell, `b` the braiding, `a`, `a•` the associator and its adjoint inverse, `L`, `R` the unitors,
`ν_{X,Y} : b_{X,Y} ⊙ b_{Y,X} ≅ 𝟙` the syllepsis; `hexR`, `hexS` are the components of the two hexagon modifications.

* `psiCell X V Z : psiSrc X V Z ≅ psiTgt X V Z`, its seven cells in order: `varSrcFirst (assocCounit X V Z) (hexR X V Z)` (the hexagon
  `R_{X,V,Z}` solved along `a_{X,V,Z}`) before `b_{V,Z⊗X}`; `varSrcLast (assocUnit Z X V) (varSrcFirst (assocCounit V Z X) (hexR V Z X))`
  (the hexagon `R_{V,Z,X}` solved along its two associators); the inverse of `hexS V X Z`; the inverse of the unit `assocUnit V X Z`
  and the counit `assocCounit Z V X` of the associator; the inverse of the pseudonaturality square of `b` at `(b_{V,X}, U_Z)`;
  `whiskerRightEquivCounit (syllepsis X V) Z`, the syllepsis `ν_{X,V}` under `− ⊗ U_Z`.
* `psiUnitLeft X Z : (U_X ⊗ L_Z) ⊙ b_{X,Z} ≅ psiTgt X I Z ⊙ R_{Z⊗X}` — four cells: the pseudonaturality square of `b` at `(U_X, L_Z)`; the
  2-unitor `leftTwoUnitor Z X`; the inverse of `braidUnitUIso (Z ⊗ X) : b_{I,Z⊗X} ⊙ R_{Z⊗X} ≅ L_{Z⊗X}`; `psiCell X I Z` before `R_{Z⊗X}`.
* `psiUnitRight X Z`, of the same type — three cells: `middleTwoUnitorMirror X Z` before `b_{X,Z}`; the pseudonaturality square of
  `b` at `(R_X, U_Z)`; the inverse of `rightTwoUnitorAssocInv Z X`.
* `PsiUnitCore X Z` (a proposition, no proof here): `psiUnitLeft X Z = psiUnitRight X Z` — at the unit `V = I`, `Ψ` compares the
  braiding at the left unitor of its second variable with the braiding at the right unitor of its first variable.

## The class and the landed cells

Everything is typed over `SyllepticMonoidalBicategoryStructWeak`; there is no theorem, so nothing binds a class. Landed cells:
`hexR`, `hexS` (`Cattrace.Bicategory.Monoidal.Weak.Braided`); `syllepsis` (`Cattrace.Bicategory.Monoidal.Weak.Sylleptic`);
`varSrcFirst`, `varSrcLast`, `assocUnit`, `assocCounit`, `whiskerRightEquivCounit` (`Cattrace.Bicategory.Monoidal.Struct`);
`braidUnitUIso` (`Cattrace.Bicategory.Monoidal.BraidingUnit`); `middleTwoUnitorMirror`
(`Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracketUpper`); `rightTwoUnitorAssocInv`
(`Cattrace.Bicategory.Monoidal.NecklaceSinkMoves`).

## Where it stands

`Ψ` is the block cell of the landed cell `Θ^m_R = cyclicShiftMirrorBraidR S S' R R'`
(`Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror`) at `X = R'`, `V = S ⊗ S'`, `Z = R`: the part of it that sees `S ⊗ S'` as one
0-cell (`cyclicShiftMirrorBraidR_eq_psi`, `Cattrace.Paper.UmbraSquareBWeak.UBridge.PsiSplit`). The numbers R2, R4, R5, R6, R7 in the
comments of the definition are those of the cells of `cyclicShiftMirrorBraidR`. The declaration docstrings call the proposition
`PsiUnitCore` (JT-8), the unit core of (J′-tail); (J′-tail) is an equation of the bridge (U) of G4's direct route for the weak big
square in which `Θ^m_R` occurs.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- The source word of `Ψ`: `b_{X,V⊗Z} ⊙ a_{V,Z,X} ⊙ b_{V,Z⊗X}`. -/
abbrev psiSrc (X V Z : B) : X ⊗ (V ⊗ Z) ⟶ (Z ⊗ X) ⊗ V :=
  braid X (V ⊗ Z) ≫ assoc V Z X ≫ braid V (Z ⊗ X)

/-- The target word of `Ψ`: `a•_{X,V,Z} ⊙ b_{X⊗V,Z} ⊙ a•_{Z,X,V}`. -/
abbrev psiTgt (X V Z : B) : X ⊗ (V ⊗ Z) ⟶ (Z ⊗ X) ⊗ V :=
  assocInv X V Z ≫ braid (X ⊗ V) Z ≫ assocInv Z X V

/-- **The three-object cell `Ψ(X, V, Z)`** of `Θ^m_R`: the cells R2, R4, R5, R6, R7 of `cyclicShiftMirrorBraidR` at one block `V`
(see the module docstring). Syllepsis count 1. -/
def psiCell (X V Z : B) : psiSrc X V Z ≅ psiTgt X V Z :=
  Iso.refl _ ≪⊗≫
    -- R2
    whiskerRightIso (varSrcFirst (assocCounit X V Z) (hexR X V Z)) (braid V (Z ⊗ X)) ≪⊗≫
    -- R4
    whiskerLeftIso (assocInv X V Z ≫ (braid X V ⊗ₘ 𝟙 Z) ≫ assoc V X Z ≫ (𝟙 V ⊗ₘ braid X Z))
      (varSrcLast (assocUnit Z X V) (varSrcFirst (assocCounit V Z X) (hexR V Z X))) ≪⊗≫
    -- R5: `S⁻¹`
    whiskerLeftIso (assocInv X V Z ≫ (braid X V ⊗ₘ 𝟙 Z) ≫ assoc V X Z)
      (whiskerRightIso (hexS V X Z).symm
        (assoc Z V X ≫ (𝟙 Z ⊗ₘ braid V X) ≫ assocInv Z X V)) ≪⊗≫
    -- R5: the two cancellations
    whiskerLeftIso (assocInv X V Z ≫ (braid X V ⊗ₘ 𝟙 Z))
      (whiskerRightIso (assocUnit V X Z).symm
        (braid (V ⊗ X) Z ≫ assocInv Z V X ≫ assoc Z V X ≫ (𝟙 Z ⊗ₘ braid V X) ≫ assocInv Z X V)) ≪⊗≫
    whiskerLeftIso (assocInv X V Z ≫ (braid X V ⊗ₘ 𝟙 Z) ≫ braid (V ⊗ X) Z)
      (whiskerRightIso (assocCounit Z V X) ((𝟙 Z ⊗ₘ braid V X) ≫ assocInv Z X V)) ≪⊗≫
    -- R6
    whiskerLeftIso (assocInv X V Z ≫ (braid X V ⊗ₘ 𝟙 Z))
      (whiskerRightIso (braidNat (braid V X) (𝟙 Z)).symm (assocInv Z X V)) ≪⊗≫
    -- R7
    whiskerLeftIso (assocInv X V Z)
      (whiskerRightIso (whiskerRightEquivCounit (syllepsis X V) Z) (braid (X ⊗ V) Z ≫ assocInv Z X V)) ≪⊗≫
    Iso.refl _

/-- The left chain of (JT-8): `b_{(U_X, L_Z)}`, `λ_{Z,X}`, `u_{Z⊗X}⁻¹`, `Ψ(X, I, Z)`. -/
def psiUnitLeft (X Z : B) :
    (𝟙 X ⊗ₘ lunit Z) ≫ braid X Z ≅ psiTgt X (unitObj B) Z ≫ runit (Z ⊗ X) :=
  braidNat (𝟙 X) (lunit Z) ≪⊗≫
    whiskerLeftIso (braid X (unitObj B ⊗ Z)) (leftTwoUnitor Z X) ≪⊗≫
    whiskerLeftIso (braid X (unitObj B ⊗ Z) ≫ assoc (unitObj B) Z X) (braidUnitUIso (Z ⊗ X)).symm ≪⊗≫
    whiskerRightIso (psiCell X (unitObj B) Z) (runit (Z ⊗ X)) ≪⊗≫
    Iso.refl _

/-- The right chain of (JT-8): `μ•_{X,Z}`, `b_{(R_X, U_Z)}`, `(ρ'_{Z,X})⁻¹`. No syllepsis, no hexagon. -/
def psiUnitRight (X Z : B) :
    (𝟙 X ⊗ₘ lunit Z) ≫ braid X Z ≅ psiTgt X (unitObj B) Z ≫ runit (Z ⊗ X) :=
  whiskerRightIso (middleTwoUnitorMirror X Z) (braid X Z) ≪⊗≫
    whiskerLeftIso (assocInv X (unitObj B) Z) (braidNat (runit X) (𝟙 Z)) ≪⊗≫
    whiskerLeftIso (assocInv X (unitObj B) Z ≫ braid (X ⊗ unitObj B) Z) (rightTwoUnitorAssocInv Z X).symm ≪⊗≫
    Iso.refl _

/-- **(JT-8), the unit core of (J′-tail)** (a proposition; NOT proved): at the unit, `Ψ` compares the braiding at the left unitor of
its second variable with the braiding at the right unitor of its first variable. Event-free, two 0-cells; syllepsis count 1 | 0. -/
def PsiUnitCore (X Z : B) : Prop :=
  psiUnitLeft X Z = psiUnitRight X Z

end Cattrace.BraidedMonoidalBicategory
