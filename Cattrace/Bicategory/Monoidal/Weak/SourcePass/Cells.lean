import Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.CoherentDualPair
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The source pass of the head square: its two routes as cells, and the square as a proposition

Two words, ten isomorphisms and one proposition; nothing is proved here (typed by SHEAF G4 hand UM, 2026-12-02). Everything is
generic in three 0-cells `R'`, `A`, `Z` and two ARBITRARY 1-cells out of the unit 0-cell `I`, the sources `c : I ⟶ R' ⊗ A` and
`c' : I ⟶ Z`: no sink and no box occur, and no syllepsis cell is named. `b` is the braiding, `a`, `a•` the associator and its adjoint
inverse, `R•`, `L•` the adjoint inverses of the unitors, `U_W` the identity 1-cell.

The two words, both `I ⟶ (Z ⊗ A) ⊗ R'`:

* `sourcePassP c c' = c ⊙ b_{R',A} ⊙ (R•_A ⊗ U_{R'}) ⊙ ((U_A ⊗ c') ⊗ U_{R'}) ⊙ (b_{A,Z} ⊗ U_{R'})`,
* `sourcePassQ c c' = R•_I ⊙ (c' ⊗ c) ⊙ (U_Z ⊗ b_{R',A}) ⊙ a•_{Z,A,R'}`.

Two isomorphisms between them — the strand `A`, created together with `R'` by `c`, passes the second source `c'` in two ways:

* `sourcePassMirror c c' : sourcePassP c c' ≅ sourcePassQ c c'`, the MIRROR route, of four parts, whose cells are named (m1)–(m10):
  `sourcePassBack R' c'` — (m1) the pseudonaturality cell of `b` at `(U_{R'}, R•_A ⊙ (U_A ⊗ c'))`, inverted, between two tensorators;
  `sourcePassSourceCells c c'` — (m2) `runitInvTensor R' A`, (m3) the pseudonaturality of `R•` at `c`, (m4) the pseudonaturality of `a` at
  `(U_{R'}, U_A, c')` with `tensorIdLeft`, (m5) `blockUnitMerge c c'`;
  `sourcePassHex R' A Z` — (m6) the pseudonaturality cell of `b` at `(U_{R'}, b_{A,Z})`, inverted, (m7) `hexRVar₁ R' Z A`,
  (m8) `hexSVar₁ R' A Z`, inverted;
  `sourcePassAbsorb c c'` — (m9) the pseudonaturality cell `braidNat c c'`, (m10) the unit cell
  `braidUnitRunitInvIso : R•_I ⊙ b_{I,I} ≅ R•_I`, written `β_I`.
* `sourcePassLower c c' : sourcePassP c c' ≅ sourcePassQ c c'`, the LOWER route, of three parts, whose cells are named (ℓ1)–(ℓ6):
  `sourcePassSrcSnk R' c'` — (ℓ1) the cell `Cattrace.ZigzagBraided.zbSrcSnk A c'` (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk`) under
  `− ⊗ U_{R'}`, between three tensorators;
  `sourcePassSourceCellsLower ĉ c'` at `ĉ = c ⊙ b_{R',A}` — (ℓ2) `lunitInvTensor A R'`, (ℓ3) the pseudonaturality of `L•` at `ĉ`, (ℓ4) the
  pseudonaturality of `a•` at `(c', U_A, U_{R'})` with `tensorIdRight`, (ℓ5) `unitBlockMerge c' ĉ`;
  `sourcePassLowerFin c c'` — (ℓ6) `Swallowtail.lunitInvIsoRunitInv : L•_I ≅ R•_I`, written `υ_I`, and the tensorator
  `sourcePassSplit c c' : c' ⊗ ĉ ≅ (c' ⊗ c) ⊙ (U_Z ⊗ b_{R',A})`.

The proposition, called the source pass and marked (H5) in the declaration docstrings:

* `SourcePassSquare c c' : Prop := sourcePassMirror c c' = sourcePassLower c c'` — not proved in this module.

**The other letters of the declaration docstrings.** (HEAD′) is the head square `ShadowEventsUpper.KappaHeadSquarePrime` of
`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Reduction`. k4°–k7° are the four cells `runitInvTensor`, `k5Mirror`, `k6Mirror`,
`blockUnitMerge` of the mirror opening `ShadowEventsUpper.kappaMirror` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Upper`),
and k4–k7 the four cells `lunitInvTensor`, `k5`, `k6`, `unitBlockMerge` of the lower opening `ShadowEvents.kappaLower`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`): there at the sources of two events, here at arbitrary
sources. B1, B2, B3 are the first three steps of `delta4BHead`, the head of the four-strand structural cell written `δ₄`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction`): there at `(R', S, S' ⊗ R)`, here at `(R', A, Z)`.

**The class.** Everything is typed over `SymmetricMonoidalBicategoryWeak`.

**Use.** `Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Frame` factors the two sides of the head square through the two routes,
at the sources with the boxes read in, and derives the head square from `SourcePassSquare` there.

**Source.** No document states it; the two routes are pastings of structure cells of this formalization.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R' A Z : B}
  (c : unitObj B ⟶ R' ⊗ A) (c' : unitObj B ⟶ Z)

/-- The word before the source pass: `c ⊙ b_{R',A} ⊙ (R•_A ⊗ U_{R'}) ⊙ ((U_A ⊗ c') ⊗ U_{R'}) ⊙ (b_{A,Z} ⊗ U_{R'})`. -/
abbrev sourcePassP : unitObj B ⟶ (Z ⊗ A) ⊗ R' :=
  c ≫ braid R' A ≫ (runitInv A ⊗ₘ 𝟙 R') ≫ ((𝟙 A ⊗ₘ c') ⊗ₘ 𝟙 R') ≫ (braid A Z ⊗ₘ 𝟙 R')

/-- The word after the source pass: `R•_I ⊙ (c' ⊗ c) ⊙ (U_Z ⊗ b_{R',A}) ⊙ a•_{Z,A,R'}`. -/
abbrev sourcePassQ : unitObj B ⟶ (Z ⊗ A) ⊗ R' :=
  runitInv (unitObj B) ≫ (c' ⊗ₘ c) ≫ (𝟙 Z ⊗ₘ braid R' A) ≫ assocInv Z A R'

/-! ### The mirror route -/

/-- (m1): `R'` carried back across the creation of the strand `A` and of the second source —
`b_{R',A} ⊙ (R•_A ⊗ U_{R'}) ⊙ ((U_A ⊗ c') ⊗ U_{R'}) ≅ (U_{R'} ⊗ R•_A) ⊙ (U_{R'} ⊗ (U_A ⊗ c')) ⊙ b_{R',A⊗Z}`. -/
def sourcePassBack (R' : B) {A Z : B} (c' : unitObj B ⟶ Z) :
    braid R' A ≫ (runitInv A ⊗ₘ 𝟙 R') ≫ ((𝟙 A ⊗ₘ c') ⊗ₘ 𝟙 R') ≅
      ((𝟙 R' ⊗ₘ runitInv A) ≫ (𝟙 R' ⊗ₘ (𝟙 A ⊗ₘ c'))) ≫ braid R' (A ⊗ Z) :=
  whiskerLeftIso (braid R' A) (tensorRightComp (runitInv A) (𝟙 A ⊗ₘ c') R') ≪≫
    (braidNat (𝟙 R') (runitInv A ≫ (𝟙 A ⊗ₘ c'))).symm ≪≫
    whiskerRightIso (tensorLeftComp R' (runitInv A) (𝟙 A ⊗ₘ c')).symm (braid R' (A ⊗ Z))

/-- (m2)–(m5), the source cells of the mirror opening (k4°–k7°) at arbitrary sources:
`c ⊙ (U_{R'} ⊗ R•_A) ⊙ (U_{R'} ⊗ (U_A ⊗ c')) ≅ R•_I ⊙ (c ⊗ c') ⊙ a_{R',A,Z}`. -/
def sourcePassSourceCells :
    c ≫ (𝟙 R' ⊗ₘ runitInv A) ≫ (𝟙 R' ⊗ₘ (𝟙 A ⊗ₘ c')) ≅ (runitInv (unitObj B) ≫ (c ⊗ₘ c')) ≫ assoc R' A Z :=
  Iso.refl _ ≪⊗≫
    -- m2
    whiskerLeftIso c (whiskerRightIso (runitInvTensor R' A) (𝟙 R' ⊗ₘ (𝟙 A ⊗ₘ c'))) ≪⊗≫
    -- m3
    whiskerRightIso (DualPair.runitInvNat c).symm (assoc R' A (unitObj B) ≫ (𝟙 R' ⊗ₘ (𝟙 A ⊗ₘ c'))) ≪⊗≫
    -- m4
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (c ⊗ₘ 𝟙 (unitObj B))
      ((assocNat (𝟙 R') (𝟙 A) c').symm ≪≫ whiskerRightIso (tensorIdLeft R' A c') (assoc R' A Z))) ≪⊗≫
    -- m5
    whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockUnitMerge c c') (assoc R' A Z)) ≪⊗≫
    Iso.refl _

/-- (m6)–(m8), the three structural cells B1, B2, B3 of `δ₄` at `(R', A, Z)`:
`a_{R',A,Z} ⊙ b_{R',A⊗Z} ⊙ (b_{A,Z} ⊗ U_{R'}) ≅ b_{R'⊗A,Z} ⊙ (U_Z ⊗ b_{R',A}) ⊙ a•_{Z,A,R'}`. No unit, no syllepsis. -/
def sourcePassHex (R' A Z : B) :
    assoc R' A Z ≫ braid R' (A ⊗ Z) ≫ (braid A Z ⊗ₘ 𝟙 R') ≅
      braid (R' ⊗ A) Z ≫ (𝟙 Z ⊗ₘ braid R' A) ≫ assocInv Z A R' :=
  Iso.refl _ ≪⊗≫
    -- m6 (B1)
    whiskerLeftIso (assoc R' A Z) (braidNat (𝟙 R') (braid A Z)).symm ≪⊗≫
    -- m7 (B2)
    whiskerLeftIso (assoc R' A Z ≫ (𝟙 R' ⊗ₘ braid A Z)) (hexRVar₁ R' Z A) ≪⊗≫
    -- m8 (B3)
    whiskerRightIso (hexSVar₁ R' A Z).symm ((𝟙 Z ⊗ₘ braid R' A) ≫ assocInv Z A R') ≪⊗≫
    Iso.refl _

/-- (m9), (m10): the block crossing absorbed at the two sources — `R•_I ⊙ (c ⊗ c') ⊙ b_{R'⊗A,Z} ≅ R•_I ⊙ (c' ⊗ c)` (`braidNat c c'`,
`β_I`). -/
def sourcePassAbsorb :
    (runitInv (unitObj B) ≫ (c ⊗ₘ c')) ≫ braid (R' ⊗ A) Z ≅ runitInv (unitObj B) ≫ (c' ⊗ₘ c) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (braidNat c c') ≪⊗≫
    whiskerRightIso (braidUnitRunitInvIso (B := B)) (c' ⊗ₘ c) ≪⊗≫
    Iso.refl _

/-- **The MIRROR route of the source pass** (the left side of (HEAD′)). -/
def sourcePassMirror : sourcePassP c c' ≅ sourcePassQ c c' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso c (whiskerRightIso (sourcePassBack R' c') (braid A Z ⊗ₘ 𝟙 R')) ≪⊗≫
    whiskerRightIso (sourcePassSourceCells c c') (braid R' (A ⊗ Z) ≫ (braid A Z ⊗ₘ 𝟙 R')) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B) ≫ (c ⊗ₘ c')) (sourcePassHex R' A Z) ≪⊗≫
    whiskerRightIso (sourcePassAbsorb c c') ((𝟙 Z ⊗ₘ braid R' A) ≫ assocInv Z A R') ≪⊗≫
    Iso.refl _

/-! ### The lower route -/

/-- (ℓ1): the strand `A` passes the second source on the other side, under `− ⊗ U_{R'}` —
`(R•_A ⊗ U_{R'}) ⊙ ((U_A ⊗ c') ⊗ U_{R'}) ⊙ (b_{A,Z} ⊗ U_{R'}) ≅ (L•_A ⊗ U_{R'}) ⊙ ((c' ⊗ U_A) ⊗ U_{R'})` (`Cattrace.ZigzagBraided.zbSrcSnk A c'` between three
tensorators). -/
def sourcePassSrcSnk (R' : B) {A Z : B} (c' : unitObj B ⟶ Z) :
    ((runitInv A ⊗ₘ 𝟙 R') ≫ ((𝟙 A ⊗ₘ c') ⊗ₘ 𝟙 R')) ≫ (braid A Z ⊗ₘ 𝟙 R') ≅
      (lunitInv A ⊗ₘ 𝟙 R') ≫ ((c' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 R') :=
  α_ _ _ _ ≪≫
    whiskerLeftIso (runitInv A ⊗ₘ 𝟙 R') (tensorRightComp (𝟙 A ⊗ₘ c') (braid A Z) R') ≪≫
    tensorRightComp (runitInv A) ((𝟙 A ⊗ₘ c') ≫ braid A Z) R' ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Cattrace.ZigzagBraided.zbSrcSnk A c') (Iso.refl (𝟙 R'))) ≪≫
    (tensorRightComp (lunitInv A) (c' ⊗ₘ 𝟙 A) R').symm

/-- (ℓ2)–(ℓ5), the source cells of the lower opening (k4–k7) at arbitrary sources `ĉ : I ⟶ A ⊗ R'`, `c' : I ⟶ Z`:
`ĉ ⊙ (L•_A ⊗ U_{R'}) ⊙ ((c' ⊗ U_A) ⊗ U_{R'}) ≅ L•_I ⊙ (c' ⊗ ĉ) ⊙ a•_{Z,A,R'}`. -/
def sourcePassSourceCellsLower (ch : unitObj B ⟶ A ⊗ R') (c' : unitObj B ⟶ Z) :
    ch ≫ (lunitInv A ⊗ₘ 𝟙 R') ≫ ((c' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 R') ≅ (lunitInv (unitObj B) ≫ (c' ⊗ₘ ch)) ≫ assocInv Z A R' :=
  Iso.refl _ ≪⊗≫
    -- ℓ2
    whiskerLeftIso ch (whiskerRightIso (lunitInvTensor A R') ((c' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 R')) ≪⊗≫
    -- ℓ3
    whiskerRightIso (DualPair.lunitInvNat ch).symm (assocInv (unitObj B) A R' ≫ ((c' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 R')) ≪⊗≫
    -- ℓ4
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ ch)
      ((assocInvNat c' (𝟙 A) (𝟙 R')).symm ≪≫ whiskerRightIso (tensorIdRight c' A R') (assocInv Z A R'))) ≪⊗≫
    -- ℓ5
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (unitBlockMerge c' ch) (assocInv Z A R')) ≪⊗≫
    Iso.refl _

/-- The tensorator of (ℓ6): `c' ⊗ (c ⊙ b_{R',A}) ≅ (c' ⊗ c) ⊙ (U_Z ⊗ b_{R',A})`. -/
def sourcePassSplit : c' ⊗ₘ (c ≫ braid R' A) ≅ (c' ⊗ₘ c) ≫ (𝟙 Z ⊗ₘ braid R' A) :=
  (tensorFun B).map₂Iso (Iso.prod (ρ_ c').symm (Iso.refl (c ≫ braid R' A))) ≪≫
    (tensorFun B).mapComp (c' ×ₘ c) (𝟙 Z ×ₘ braid R' A)

/-- (ℓ6): `L•_I ⊙ (c' ⊗ ĉ) ≅ R•_I ⊙ (c' ⊗ c) ⊙ (U_Z ⊗ b_{R',A})` (`υ_I` transported, the tensorator). -/
def sourcePassLowerFin :
    lunitInv (unitObj B) ≫ (c' ⊗ₘ (c ≫ braid R' A)) ≅ (runitInv (unitObj B) ≫ (c' ⊗ₘ c)) ≫ (𝟙 Z ⊗ₘ braid R' A) :=
  whiskerRightIso (Swallowtail.lunitInvIsoRunitInv (B := B)) (c' ⊗ₘ (c ≫ braid R' A)) ≪≫
    whiskerLeftIso (runitInv (unitObj B)) (sourcePassSplit c c') ≪≫ (α_ _ _ _).symm

/-- **The LOWER route of the source pass** (the right side of (HEAD′)). -/
def sourcePassLower : sourcePassP c c' ≅ sourcePassQ c c' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (c ≫ braid R' A) (sourcePassSrcSnk R' c') ≪⊗≫
    sourcePassSourceCellsLower (c ≫ braid R' A) c' ≪⊗≫
    whiskerRightIso (sourcePassLowerFin c c') (assocInv Z A R') ≪⊗≫
    Iso.refl _

/-- **(H5) THE SOURCE PASS** (a proposition; NOT proved here): the mirror route equals the lower
route. No event relation, no box, no syllepsis. -/
def SourcePassSquare : Prop :=
  sourcePassMirror c c' = sourcePassLower c c'

end BraidedMonoidalBicategory

end Cattrace
