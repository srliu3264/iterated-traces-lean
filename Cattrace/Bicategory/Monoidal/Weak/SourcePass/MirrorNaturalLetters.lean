import Cattrace.Bicategory.Monoidal.Weak.SourcePass.Reduction
import Cattrace.Bicategory.Monoidal.Weak.SourcePass.Cells
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.ComponentModification
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The mirror route of the source pass along its second source: the squares of its words, and three block statements

Five definitions and three propositions (none proved here), local to the proof of `sourcePassMirrorNatural`
(`Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNatural`); written by SHEAF G2 hand fc for G4, 2026-12-02. No
statement of another module is changed.

That proof reads `SourcePassMirrorNatural c c'` (`Cattrace.Bicategory.Monoidal.Weak.SourcePass.Reduction`) as the
modification axiom `IsModif` (`Cattrace.Bicategory.ComponentModification`) of the mirror route `sourcePassMirror c –`
(`Cattrace.Bicategory.Monoidal.Weak.SourcePass.Cells`) along the second source `c' : I ⟶ Z`: left vertical the identity of
the unit 0-cell `I`, right vertical the box `(c' ⊗ U_A) ⊗ U_{R'}`. For each word `w` of the route it needs a square
`x ≫ w(c') ≅ w(𝟙 I) ≫ y`. These squares are pasted (`compNat`) from existing isomorphisms — `(idNat c).symm` for the constant letter
`c`; `whiskerNatRight (braidNat (𝟙 A) c') (𝟙 R')`, `braidNat (𝟙 R') (𝟙 A ⊗ₘ c')`, `assocNat (𝟙 R') (𝟙 A) c'`, `braidNat (𝟙 R' ⊗ₘ 𝟙 A) c'`,
`whiskerNatLeft c' (braidNat (𝟙 R') (𝟙 A))`, `assocInvNat c' (𝟙 A) (𝟙 R')` for the letters that are components at `Z`; the identity
letter `sourcePassIdLetter R' A` of the statement module — and from the five definitions of this module:

* `sourcePassIdLetter₂ R' A : U_{R'} ⊗ (U_A ⊗ U_I) ≅ U_{R'⊗(A⊗I)}` — the unit constraints of `⊗` (`tensorIdRight`, then `⊗.mapId`): the
  identity letter of the words behind `sourcePassBack`;
* `sourcePassNatSqBack R' A c'` — the square of the source word of `sourcePassBack`: the identity letter `(U_A ⊗ U_I) ⊗ U_{R'}` inserted
  in front of `(U_A ⊗ c') ⊗ U_{R'}`;
* `sourcePassNatSqMid R' A c'` — the square of the word `(U_{R'} ⊗ R•_A) ⊙ (U_{R'} ⊗ (U_A ⊗ c'))`: the identity letter
  `U_{R'} ⊗ (U_A ⊗ U_I)` inserted in front of `U_{R'} ⊗ (U_A ⊗ c')`;
* `sourcePassNatSqPre c c'` — the square of the word `R•_I ⊙ (c ⊗ c')`, with right vertical `(U_{R'} ⊗ U_A) ⊗ c'`: `blockUnitMerge c c'`
  inverted, then `tensorIdLeft R' A c'` inverted;
* `sourcePassNatSqAbsorb c c'` — the square of the word `R•_I ⊙ (c' ⊗ c)`, with right vertical `c' ⊗ (U_{R'} ⊗ U_A)`:
  `unitBlockMerge c' c` inverted, then `tensorIdRight c' R' A` inverted.

The three propositions are the modification axioms of three of the four blocks of the route (the fourth block, the three hexagon
cells, is `sourcePassHex_isModif`, `Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNaturalHex`):

* `SourcePassBackNatural R' A c'` — `sourcePassBack R' c'` against `sourcePassBack R' (𝟙 I)`, right vertical `(U_A ⊗ c') ⊗ U_{R'}`;
  proved in `Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNaturalBack`;
* `SourcePassSourceCellsNatural c c'` — `sourcePassSourceCells c c'` against `sourcePassSourceCells c (𝟙 I)`, right vertical
  `U_{R'} ⊗ (U_A ⊗ c')`; proved in `Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNaturalSC`;
* `SourcePassAbsorbNatural c c'` — `sourcePassAbsorb c c'` against `sourcePassAbsorb c (𝟙 I)`, right vertical `c' ⊗ (U_{R'} ⊗ U_A)`;
  proved in `Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNaturalAbsorb`.

**The class.** Everything is typed over `SymmetricMonoidalBicategoryWeak`, the class of the statement module; the sources
`c : I ⟶ R' ⊗ A`, `c' : I ⟶ Z` are arbitrary 1-cells.

**Source.** No document states them; they are the cut of the proof of `sourcePassMirrorNatural` into blocks.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

noncomputable section

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R' A Z : B}
  (c : unitObj B ⟶ R' ⊗ A) (c' : unitObj B ⟶ Z)

/-- The identity letter of the words behind `sourcePassBack`: `U_{R'} ⊗ (U_A ⊗ U_I) ≅ U_{R'⊗(A⊗I)}` (the unit constraints of `⊗`). -/
def sourcePassIdLetter₂ (R' A : B) :
    𝟙 R' ⊗ₘ (𝟙 A ⊗ₘ 𝟙 (unitObj B)) ≅ 𝟙 (R' ⊗ (A ⊗ unitObj B)) :=
  tensorIdRight (𝟙 R') A (unitObj B) ≪≫ (tensorFun B).mapId (R', A ⊗ unitObj B)

/-- The square of the source word of `sourcePassBack` along `c'`: the identity letter `(U_A ⊗ U_I) ⊗ U_{R'}` inserted. -/
def sourcePassNatSqBack (R' A : B) {Z : B} (c' : unitObj B ⟶ Z) :
    𝟙 (R' ⊗ A) ≫ (braid R' A ≫ (runitInv A ⊗ₘ 𝟙 R') ≫ ((𝟙 A ⊗ₘ c') ⊗ₘ 𝟙 R')) ≅
      (braid R' A ≫ (runitInv A ⊗ₘ 𝟙 R') ≫ ((𝟙 A ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R')) ≫ ((𝟙 A ⊗ₘ c') ⊗ₘ 𝟙 R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (braid R' A ≫ (runitInv A ⊗ₘ 𝟙 R'))
      (whiskerRightIso (sourcePassIdLetter R' A).symm ((𝟙 A ⊗ₘ c') ⊗ₘ 𝟙 R')) ≪⊗≫
    Iso.refl _

/-- The square of the word `(U_{R'} ⊗ R•_A) ⊙ (U_{R'} ⊗ (U_A ⊗ c'))` along `c'`: the identity letter `U_{R'} ⊗ (U_A ⊗ U_I)` inserted. -/
def sourcePassNatSqMid (R' A : B) {Z : B} (c' : unitObj B ⟶ Z) :
    𝟙 (R' ⊗ A) ≫ ((𝟙 R' ⊗ₘ runitInv A) ≫ (𝟙 R' ⊗ₘ (𝟙 A ⊗ₘ c'))) ≅
      ((𝟙 R' ⊗ₘ runitInv A) ≫ (𝟙 R' ⊗ₘ (𝟙 A ⊗ₘ 𝟙 (unitObj B)))) ≫ (𝟙 R' ⊗ₘ (𝟙 A ⊗ₘ c')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (𝟙 R' ⊗ₘ runitInv A)
      (whiskerRightIso (sourcePassIdLetter₂ R' A).symm (𝟙 R' ⊗ₘ (𝟙 A ⊗ₘ c'))) ≪⊗≫
    Iso.refl _

/-- The square of the word `R•_I ⊙ (c ⊗ c')` along `c'`, with right vertical `(U_{R'} ⊗ U_A) ⊗ c'`: `blockUnitMerge c c'` and
`tensorIdLeft R' A c'` inverted. -/
def sourcePassNatSqPre :
    𝟙 (unitObj B) ≫ (runitInv (unitObj B) ≫ (c ⊗ₘ c')) ≅
      (runitInv (unitObj B) ≫ (c ⊗ₘ 𝟙 (unitObj B))) ≫ ((𝟙 R' ⊗ₘ 𝟙 A) ⊗ₘ c') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B))
      ((blockUnitMerge c c').symm ≪≫ whiskerLeftIso (c ⊗ₘ 𝟙 (unitObj B)) (tensorIdLeft R' A c').symm) ≪⊗≫
    Iso.refl _

/-- The square of the word `R•_I ⊙ (c' ⊗ c)` along `c'`, with right vertical `c' ⊗ (U_{R'} ⊗ U_A)`: `unitBlockMerge c' c` and
`tensorIdRight c' R' A` inverted. -/
def sourcePassNatSqAbsorb :
    𝟙 (unitObj B) ≫ (runitInv (unitObj B) ≫ (c' ⊗ₘ c)) ≅
      (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ c)) ≫ (c' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 A)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B))
      ((unitBlockMerge c' c).symm ≪≫ whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ c) (tensorIdRight c' R' A).symm) ≪⊗≫
    Iso.refl _

/-- **The first block** (a proposition): `sourcePassBack R' c'` against `sourcePassBack R' (𝟙 I)`, between the squares of its source
and target words (right vertical `(U_A ⊗ c') ⊗ U_{R'}`). -/
def SourcePassBackNatural (R' A : B) {Z : B} (c' : unitObj B ⟶ Z) : Prop :=
  IsModif (sourcePassNatSqBack R' A c') (compNat (sourcePassNatSqMid R' A c') (braidNat (𝟙 R') (𝟙 A ⊗ₘ c')))
    (sourcePassBack R' c').hom (sourcePassBack R' (𝟙 (unitObj B)) : _ ≅ ((𝟙 R' ⊗ₘ runitInv A) ≫
      (𝟙 R' ⊗ₘ (𝟙 A ⊗ₘ 𝟙 (unitObj B)))) ≫ braid R' (A ⊗ unitObj B)).hom

/-- **The source cells** (a proposition): `sourcePassSourceCells c c'` against `sourcePassSourceCells c (𝟙 I)`, between the squares
of its source and target words (right vertical `U_{R'} ⊗ (U_A ⊗ c')`). -/
def SourcePassSourceCellsNatural : Prop :=
  IsModif (compNat (idNat c).symm (sourcePassNatSqMid R' A c'))
    (compNat (sourcePassNatSqPre c c') (assocNat (𝟙 R') (𝟙 A) c'))
    (sourcePassSourceCells c c').hom (sourcePassSourceCells c (𝟙 (unitObj B))).hom

/-- **The absorption block** (a proposition): `sourcePassAbsorb c c'` against `sourcePassAbsorb c (𝟙 I)`, between the squares of its
source and target words (right vertical `c' ⊗ (U_{R'} ⊗ U_A)`). -/
def SourcePassAbsorbNatural : Prop :=
  IsModif (compNat (sourcePassNatSqPre c c') (braidNat (𝟙 R' ⊗ₘ 𝟙 A) c')) (sourcePassNatSqAbsorb c c')
    (sourcePassAbsorb c c').hom (sourcePassAbsorb c (𝟙 (unitObj B))).hom

end

end BraidedMonoidalBicategory

end Cattrace
