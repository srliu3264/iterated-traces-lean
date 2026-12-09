import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Parts
import Cattrace.Bicategory.Monoidal.BraidingNaturalityTensorFactor
import Cattrace.Bicategory.ComponentModification
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Gen
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells

/-!
# The lemmas of the saddle exchange (SX), as named propositions

Two cells and six propositions; no theorem — nothing is proved here, and there is no `sorry` (typed by SHEAF G4 hand SX, 2026-12-02).
(SX) is the saddle exchange, the proposition `SaddleExchange d M P` of the statement module
(`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeStatements`); the propositions of this module are the lemmas that the proofs of its four
corner propositions (`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Parts`) are cut into. All six are identities of
isomorphisms between structure cells of the symmetric monoidal bicategory and arbitrary 1-cells; none takes a dualizable datum. The
numbers N1, N3, N4, N8, N9 of the section titles and of the docstrings are this block's numbering of them, and the labels in
parentheses are their names.

`b` is the braiding, `a`, `a•` the associator and its adjoint inverse, `L`, `R` the unitors, `L•`, `R•` their adjoint inverses, `U` an
identity 1-cell, `I` the unit 0-cell, `ν` the syllepsis, `u_A : b_{I,A} ⊙ R_A ≅ L_A` the unit cell `braidUnitUIso A`
(`Cattrace.Bicategory.Monoidal.BraidingUnit`); `A` is an arbitrary 0-cell (the strand).

* N1, (GLUE-R) `SXGlueR Y X Z`: the cell `Cattrace.ZigzagBraided.zbHexR Y X Z : a_{Y,X,Z} ⊙ b_{Y,X⊗Z} ≅ hexRTgt Y X Z ⊙ a•_{X,Z,Y}`
  (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic`) equals `hexRVar₁ Y X Z` (`Cattrace.Bicategory.Monoidal.Weak.Braided`)
  whiskered by `a_{Y,X,Z}`, followed by the unit of `a` inverted, which removes `a_{Y,X,Z} ⊙ a•_{Y,X,Z}`.
* `sxSnkPassU e : b_{Y,A} ⊙ ((U_A ⊗ e) ⊙ R_A) ≅ (e ⊗ U_A) ⊙ L_A` for a sink `e : Y ⟶ I` — the square of `b` at `(e, U_A)` (`braidNat`)
  inverted, then `u_A`, between associators.
  N3, (SWAP-snk) `SXSwapSnk e`: `sxSnkPassU e` equals `Cattrace.ZigzagBraided.zbSnkGen A e` inverted (behind `b_{Y,A}`) followed by `ν_{Y,A}`.
* `sxSrcPassZeta c : (R•_A ⊙ (U_A ⊗ c)) ⊙ b_{A,Y} ≅ L•_A ⊙ (c ⊗ U_A)` for a source `c : I ⟶ Y` — the square of `b` at `(U_A, c)`, then
  `bigSqRunitInvBraid A` (`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells`), between associators.
  N4, (SWAP-src) `SXSwapSrc c`: `sxSrcPassZeta c` equals `Cattrace.ZigzagBraided.zbSrcGen A c` (in front of `b_{A,Y}`) followed by `ν_{Y,A}`.
* N8, (PASS-src) `SXPassSrc f c` and (PASS-snk) `SXPassSnk e f`, for a 1-cell `f : A ⟶ A` on the strand: `sxBoxHeadUp f c` followed by
  `Cattrace.ZigzagBraided.zbSrcGen A c` equals `Cattrace.ZigzagBraided.zbSrcGen A c` followed by `f` through `L•` (`lunitInvNaturality`), past `c` (`blockInterchange`) and
  through `b_{Y,A}` (`braidNat (𝟙 Y) f`); `Cattrace.ZigzagBraided.zbSnkGen A e` followed by `sxBoxTail e f` equals `f` through `L` (`lunitNat`), past `e`
  (`blockInterchange`) and through `b_{A,Y}` (`braidNat f (𝟙 Y)`), each inverted, followed by `Cattrace.ZigzagBraided.zbSnkGen A e`.
  (`Cattrace.ZigzagBraided.zbSrcGen`, `Cattrace.ZigzagBraided.zbSnkGen`: `Cattrace.Bicategory.Monoidal.ZigzagBraided.Gen`; `sxBoxHeadUp`, `sxBoxTail`:
  `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Parts`.)
* N9, (Θ-NAT) `SXThetaNat f g h`, for 1-cells `f : X ⟶ X′`, `g : Y ⟶ Y′`, `h : Z ⟶ Z′`: `Cattrace.ZigzagBraided.zbTheta` satisfies the modification axiom at
  `(f, g, h)` — `IsModif` (`Cattrace.Bicategory.ComponentModification`) of `(Cattrace.ZigzagBraided.zbTheta X' Y' Z').hom`, `(Cattrace.ZigzagBraided.zbTheta X Y Z).hom` between
  the pseudonaturality square of the source word `b_{X⊗Y,Z} ⊙ a•`, `compNat (braidNat (f ⊗ₘ g) h) (assocInvNat h f g)`, and that of the
  target word `(b_{X,Y} ⊗ U_Z) ⊙ a ⊙ (U_Y ⊗ b_{X,Z}) ⊙ b_{Y,Z⊗X}`, the `compNat` of `whiskerNatRight (braidNat f g) h`, `assocNat g f h`,
  `whiskerNatLeft g (braidNat f h)`, `braidNat g (h ⊗ₘ f)`.

**The class.** Everything is typed over `SymmetricMonoidalBicategoryWeak`; there is no theorem, so nothing binds a class.

**Source.** No document states them; they are typed here as the steps of the proofs of the corner propositions of (SX).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

noncomputable section

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-! ### N1: the glue of the hexagon `R` -/

/-- **(GLUE-R)** (N1; a proposition, NOT proved here): the cell `Cattrace.ZigzagBraided.zbHexR Y X Z : a_{Y,X,Z} ⊙ b_{Y,X⊗Z} ≅ hexRTgt Y X Z ⊙ a•_{X,Z,Y}`
(one variation of the hexagon `R`, along its last associator) is the library's `R₁ = hexRVar₁ Y X Z : b_{Y,X⊗Z} ≅ a• ⊙ hexRTgt Y X Z ⊙ a•`
(two variations) whiskered by `a_{Y,X,Z}`, followed by the removal of `a_{Y,X,Z} ⊙ a•_{Y,X,Z}` by the unit of `a` inverted. -/
def SXGlueR (Y X Z : B) : Prop :=
  Cattrace.ZigzagBraided.zbHexR Y X Z =
    whiskerLeftIso (assoc Y X Z) (hexRVar₁ Y X Z) ≪⊗≫
      whiskerRightIso (assocUnit Y X Z).symm
        ((braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y) ≪⊗≫
      Iso.refl (((braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z)) ≫ assocInv X Z Y)

variable {A : B}

/-! ### N3, N4: the two swaps at an event -/

/-- The strand past a SINK `e : Y ⟶ I`, through `u_A`: `b_{Y,A} ⊙ ((U_A ⊗ e) ⊙ R_A) ≅ (e ⊗ U_A) ⊙ L_A` — the pseudonaturality of `b` at
`(e, U_A)` backwards, `b_{I,A} ⊙ R ≅ L` (`braidUnitUIso`). Only `b_{−,A}` occurs. It is the sink part of `bigSqBoxSwap`. -/
def sxSnkPassU {Y : B} (e : Y ⟶ unitObj B) :
    braid Y A ≫ ((𝟙 A ⊗ₘ e) ≫ runit A) ≅ (e ⊗ₘ 𝟙 A) ≫ lunit A :=
  (α_ (braid Y A) (𝟙 A ⊗ₘ e) (runit A)).symm ≪≫ whiskerRightIso (braidNat e (𝟙 A)).symm (runit A) ≪≫
    α_ (e ⊗ₘ 𝟙 A) (braid (unitObj B) A) (runit A) ≪≫ whiskerLeftIso (e ⊗ₘ 𝟙 A) (braidUnitUIso A)

/-- **(SWAP-snk)** (N3; a proposition, NOT proved here): the strand past a sink through `u_A` is the strand past it through `ζ_A`
(`Cattrace.ZigzagBraided.zbSnkGen A e`, inverted) followed by the syllepsis `ν_{Y,A} : b_{Y,A} ⊙ b_{A,Y} ≅ 1`. -/
def SXSwapSnk {Y : B} (e : Y ⟶ unitObj B) : Prop :=
  sxSnkPassU (A := A) e =
    whiskerLeftIso (braid Y A) (Cattrace.ZigzagBraided.zbSnkGen A e).symm ≪⊗≫
      whiskerRightIso (syllepsis Y A) ((e ⊗ₘ 𝟙 A) ≫ lunit A) ≪⊗≫ Iso.refl ((e ⊗ₘ 𝟙 A) ≫ lunit A)

/-- The strand past a SOURCE `c : I ⟶ Y`, through `ζ_A`: `(R•_A ⊙ (U_A ⊗ c)) ⊙ b_{A,Y} ≅ L•_A ⊙ (c ⊗ U_A)` — the pseudonaturality of `b` at
`(U_A, c)`, `R• ⊙ b_{A,I} ≅ L•` (`bigSqRunitInvBraid`). Only `b_{A,−}` occurs. It is the source part of
`bigSqBoxSwapZeta`. -/
def sxSrcPassZeta {Y : B} (c : unitObj B ⟶ Y) :
    (runitInv A ≫ (𝟙 A ⊗ₘ c)) ≫ braid A Y ≅ lunitInv A ≫ (c ⊗ₘ 𝟙 A) :=
  α_ (runitInv A) (𝟙 A ⊗ₘ c) (braid A Y) ≪≫ whiskerLeftIso (runitInv A) (braidNat (𝟙 A) c) ≪≫
    (α_ (runitInv A) (braid A (unitObj B)) (c ⊗ₘ 𝟙 A)).symm ≪≫ whiskerRightIso (bigSqRunitInvBraid A) (c ⊗ₘ 𝟙 A)

/-- **(SWAP-src)** (N4; a proposition, NOT proved here): the strand past a source through `ζ_A` is the strand past it through `u_A`
(`Cattrace.ZigzagBraided.zbSrcGen A c`) followed by the syllepsis `ν_{Y,A} : b_{Y,A} ⊙ b_{A,Y} ≅ 1`. -/
def SXSwapSrc {Y : B} (c : unitObj B ⟶ Y) : Prop :=
  sxSrcPassZeta (A := A) c =
    whiskerRightIso (Cattrace.ZigzagBraided.zbSrcGen A c) (braid A Y) ≪⊗≫
      whiskerLeftIso (lunitInv A ≫ (c ⊗ₘ 𝟙 A)) (syllepsis Y A) ≪⊗≫ Iso.refl (lunitInv A ≫ (c ⊗ₘ 𝟙 A))

/-! ### N8: the event passes are natural in a box -/

/-- **(PASS-src)** (N8; a proposition, NOT proved here): a box `f` through the upper head and then the strand past the source `c`
(through `u_A`) is the strand past `c`, then `f` through `L•` (`lunitInvNaturality`), past `c` (the interchange of the blocks) and
through `b_{Y,A}` (`braidNat (𝟙 Y) f`). -/
def SXPassSrc {Y : B} (f : A ⟶ A) (c : unitObj B ⟶ Y) : Prop :=
  sxBoxHeadUp f c ≪≫ whiskerRightIso (Cattrace.ZigzagBraided.zbSrcGen A c) (f ⊗ₘ 𝟙 Y) =
    whiskerLeftIso f (Cattrace.ZigzagBraided.zbSrcGen A c) ≪⊗≫
      whiskerRightIso (lunitInvNaturality f) ((c ⊗ₘ 𝟙 A) ≫ braid Y A) ≪⊗≫
      whiskerLeftIso (lunitInv A) (whiskerRightIso (blockInterchange c f) (braid Y A)) ≪⊗≫
      whiskerLeftIso (lunitInv A ≫ (c ⊗ₘ 𝟙 A)) (braidNat (𝟙 Y) f) ≪⊗≫
      Iso.refl ((lunitInv A ≫ ((c ⊗ₘ 𝟙 A) ≫ braid Y A)) ≫ (f ⊗ₘ 𝟙 Y))

/-- **(PASS-snk)** (N8; a proposition, NOT proved here): the strand past the sink `e` (through `ζ_A`) and then a box `f` through the
lower tail is `f` through `L` (`lunitNat`), past `e` (the interchange of the blocks) and through `b_{A,Y}` (`braidNat f (𝟙 Y)`), then
the strand past `e`. -/
def SXPassSnk {Y : B} (e : Y ⟶ unitObj B) (f : A ⟶ A) : Prop :=
  whiskerRightIso (Cattrace.ZigzagBraided.zbSnkGen A e) f ≪≫ sxBoxTail e f =
    Iso.refl ((braid A Y ≫ ((e ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ f) ≪⊗≫
      whiskerLeftIso (braid A Y ≫ (e ⊗ₘ 𝟙 A)) (lunitNat f).symm ≪⊗≫
      whiskerLeftIso (braid A Y) (whiskerRightIso (blockInterchange e f).symm (lunit A)) ≪⊗≫
      whiskerRightIso (braidNat f (𝟙 Y)).symm ((e ⊗ₘ 𝟙 A) ≫ lunit A) ≪⊗≫
      whiskerLeftIso (f ⊗ₘ 𝟙 Y) (Cattrace.ZigzagBraided.zbSnkGen A e) ≪⊗≫
      Iso.refl ((f ⊗ₘ 𝟙 Y) ≫ ((𝟙 A ⊗ₘ e) ≫ runit A))

/-! ### N9: `Θ` is a modification -/

/-- **(Θ-NAT)** (N9; a proposition, NOT proved here): the cell `Θ_{X,Y,Z} = Cattrace.ZigzagBraided.zbTheta X Y Z` satisfies the modification axiom at a
1-cell `(f, g, h)` of `B³`: between the pseudonaturality squares of its source word `b_{X⊗Y,Z} ⊙ a•_{Z,X,Y}`
(`compNat (braidNat (f ⊗ₘ g) h) (assocInvNat h f g)`) and of its target word `(b_{X,Y} ⊗ U_Z) ⊙ a_{Y,X,Z} ⊙ (U_Y ⊗ b_{X,Z}) ⊙ b_{Y,Z⊗X}`
(`whiskerNatRight (braidNat f g) h`, `assocNat g f h`, `whiskerNatLeft g (braidNat f h)`, `braidNat g (h ⊗ₘ f)`),
`((f ⊗ g) ⊗ h) ◁ Θ_{X′,Y′,Z′} ; (target square) = (source square) ; Θ_{X,Y,Z} ▷ ((h ⊗ f) ⊗ g)`. -/
def SXThetaNat {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') : Prop :=
  IsModif (compNat (braidNat (f ⊗ₘ g) h) (assocInvNat h f g))
    (compNat (whiskerNatRight (braidNat f g) h)
      (compNat (assocNat g f h) (compNat (whiskerNatLeft g (braidNat f h)) (braidNat g (h ⊗ₘ f)))))
    (Cattrace.ZigzagBraided.zbTheta X' Y' Z').hom (Cattrace.ZigzagBraided.zbTheta X Y Z).hom

end

end TwoDualizableData

end Cattrace
