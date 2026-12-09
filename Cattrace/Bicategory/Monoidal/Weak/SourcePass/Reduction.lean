import Cattrace.Bicategory.Monoidal.Weak.SourcePass.Cells
import Cattrace.Bicategory.Monoidal.Weak.SourcePassUnitCore
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.CoherentDualPair
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The reduction of the source pass to its event-free unit core: four statements and the closing algebra

Two 1-cell abbreviations, five cells, five named PROPOSITIONS (four of them statements that are not proved here) and two theorems
that are proved; no `sorry` (typed and proved by SHEAF G4 hand UQ, 2026-12-02).

## In words

`I` is the unit 0-cell, `U_W` the identity 1-cell, `b` the braiding, `a•` the adjoint inverse of the associator, `L•_W`, `R•_W` the adjoint
inverses of the unitors. `R'`, `A`, `Z` are 0-cells and `c : I ⟶ R' ⊗ A`, `c' : I ⟶ Z` ARBITRARY 1-cells (the two sources). The source
pass (`Cattrace.Bicategory.Monoidal.Weak.SourcePass.Cells`) compares two routes `sourcePassMirror c c'`,
`sourcePassLower c c'` between the words `sourcePassP c c'` and `sourcePassQ c c'`; its proposition is `SourcePassSquare c c'`, the
declaration docstrings' (H5). The unit core (`Cattrace.Bicategory.Monoidal.Weak.SourcePassUnitCore`) compares two routes
`sourcePassCoreMirror R' A`, `sourcePassCoreLower R' A` between words without sources; its proposition is `SourcePassCore R' A`, the
docstrings' (H5-core), and `SourcePassCoreUpTo R' A D` is the same up to a 2-automorphism `D` of the source word.

Each ROUTE of the source pass is the corresponding route of the core, framed by naturality cells — in two steps, `c'` first, then `c`.

## The frames

* `sourcePassBox R' A c' = (c' ⊗ U_A) ⊗ U_{R'} : (I ⊗ A) ⊗ R' ⟶ (Z ⊗ A) ⊗ R'` — the box behind the words at `c' = 𝟙 I`.
* `sourcePassIdLetter R' A : (U_A ⊗ U_I) ⊗ U_{R'} ≅ U_{(A⊗I)⊗R'}` — the identity letter of `sourcePassP c (𝟙 I)`, removed by the unit
  constraints of `⊗` (`tensorIdLeft A I (𝟙 R')`, then `(tensorFun B).mapId`).
* `sourcePassFrameP₁ c c' : sourcePassP c c' ≅ sourcePassP c (𝟙 I) ≫ sourcePassBox R' A c'` — the pseudonaturality square of `b` at
  `(U_A, c')` under `− ⊗ U_{R'}` (`whiskerNatRight (braidNat (𝟙 A) c') (𝟙 R')`), then the identity letter inserted.
* `sourcePassFrameQ₁ c c' : sourcePassQ c c' ≅ sourcePassQ c (𝟙 I) ≫ sourcePassBox R' A c'` — `c' ⊗ c ≅ (U_I ⊗ c) ⊙ (c' ⊗ U)`
  (`unitBlockMerge c' c`, inverted), the interchange of `c'` with the crossing (`blockInterchange c' (braid R' A)`, inverted), the
  pseudonaturality square of `a•` at `(c', U_A, U_{R'})` with `tensorIdRight c' A R'`.
* `sourcePassFrameP₂ c : sourcePassP c (𝟙 I) ≅ c ≫ sourcePassCoreSrc R' A` — the identity letter removed.
* `sourcePassFrameQ₂ c : sourcePassQ c (𝟙 I) ≅ c ≫ sourcePassCoreTgt R' A` — `R•_I ≅ L•_I` (`Swallowtail.lunitInvIsoRunitInv`, inverted;
  `Cattrace.Bicategory.Monoidal.CoherentDualPair`), then the pseudonaturality of `L•` at `c` (`DualPair.lunitInvNat c`,
  `Cattrace.Bicategory.Monoidal.DualPairHomEquiv`).

## The four statements (each stands alone; none is proved here)

* `SourcePassMirrorNatural c c'`, the docstrings' (M-c′), and `SourcePassLowerNatural c c'`, their (L-c′) — "the route is natural in
  the second source": the route at `(c, c')` is the SAME route at `(c, 𝟙 I)` whiskered behind by `sourcePassBox R' A c'`, between
  `sourcePassFrameP₁ c c'` and the inverse of `sourcePassFrameQ₁ c c'`.
* `SourcePassMirrorCore c`, the docstrings' (M-c), and `SourcePassLowerCore c`, their (L-c) — "at `c' = 𝟙 I` the route is the core route
  behind `c`": the route at `(c, 𝟙 I)` is `c ◁` the route of the core, between `sourcePassFrameP₂ c` and the inverse of
  `sourcePassFrameQ₂ c`.

## The closing algebra (proved here)

* `sourcePassDefectOf c c' D` — a 2-automorphism `D` of `sourcePassCoreSrc R' A` carried to the word `sourcePassP c c'`: `c ◁ D`
  whiskered by the box, conjugated by the two `P`-frames. `SourcePassSquareUpTo c c' D : Prop :=
  sourcePassMirror c c' = sourcePassDefectOf c c' D ≪≫ sourcePassLower c c'`.
* `sourcePassSquareUpTo_of_core` — the four statements and `SourcePassCoreUpTo R' A D` give `SourcePassSquareUpTo c c' D`; generic in
  `D`.
* `sourcePassSquare_of_core` — the four statements and `SourcePassCore R' A` give `SourcePassSquare c c'`.

Both proofs unfold the propositions, rewrite, and close by the algebra of isomorphisms (`simp only` with the whiskering and
cancellation lemmas of Mathlib's bicategories); nothing of the monoidal structure is used in them.

## The class

Everything binds `SymmetricMonoidalBicategoryWeak`, the class over which the module of the source pass is typed; the unit core is
typed over `BraidedMonoidalBicategoryHexStructWeak`. No sink, no box of the data, no syllepsis cell and no duality 2-cell occurs in
the frames.

**Source.** No document states it; the reduction separates the two sources of the source pass from the statement about the unit
cells of the braiding.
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

/-- The box behind the event-free words: `(c' ⊗ U_A) ⊗ U_{R'} : (I ⊗ A) ⊗ R' ⟶ (Z ⊗ A) ⊗ R'`. -/
abbrev sourcePassBox (R' A : B) {Z : B} (c' : unitObj B ⟶ Z) : (unitObj B ⊗ A) ⊗ R' ⟶ (Z ⊗ A) ⊗ R' :=
  (c' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 R'

/-- The identity letter of `P(c, 𝟙 I)`: `(U_A ⊗ U_I) ⊗ U_{R'} ≅ U_{(A⊗I)⊗R'}` (the unit constraints of `⊗`). -/
def sourcePassIdLetter (R' A : B) :
    (𝟙 A ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R' ≅ 𝟙 ((A ⊗ unitObj B) ⊗ R') :=
  tensorIdLeft A (unitObj B) (𝟙 R') ≪≫ (tensorFun B).mapId (A ⊗ unitObj B, R')

/-! ### The frames -/

/-- The `P`-frame of the step `c'`: `P(c, c') ≅ P(c, 𝟙 I) ⊙ ((c' ⊗ U_A) ⊗ U_{R'})` — the pseudonaturality of `b` at `(U_A, c')` under
`− ⊗ U_{R'}`, then the identity letter `(U_A ⊗ U_I) ⊗ U_{R'}` inserted. -/
def sourcePassFrameP₁ :
    sourcePassP c c' ≅ sourcePassP c (𝟙 (unitObj B)) ≫ sourcePassBox R' A c' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (c ≫ braid R' A ≫ (runitInv A ⊗ₘ 𝟙 R')) (whiskerNatRight (braidNat (𝟙 A) c') (𝟙 R')) ≪⊗≫
    whiskerLeftIso (c ≫ braid R' A ≫ (runitInv A ⊗ₘ 𝟙 R'))
      (whiskerRightIso (sourcePassIdLetter R' A).symm ((braid A (unitObj B) ⊗ₘ 𝟙 R') ≫ sourcePassBox R' A c')) ≪⊗≫
    Iso.refl _

/-- The `Q`-frame of the step `c'`: `Q(c, c') ≅ Q(c, 𝟙 I) ⊙ ((c' ⊗ U_A) ⊗ U_{R'})` — `c' ⊗ c ≅ (U_I ⊗ c) ⊙ (c' ⊗ U)`, the interchange of
`c'` with the crossing, the pseudonaturality of `a•` at `(c', U_A, U_{R'})` with `tensorIdRight`. -/
def sourcePassFrameQ₁ :
    sourcePassQ c c' ≅ sourcePassQ c (𝟙 (unitObj B)) ≫ sourcePassBox R' A c' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B))
      (whiskerRightIso (unitBlockMerge c' c).symm ((𝟙 Z ⊗ₘ braid R' A) ≫ assocInv Z A R')) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ c))
      (whiskerRightIso (blockInterchange c' (braid R' A)).symm (assocInv Z A R')) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ c) ≫ (𝟙 (unitObj B) ⊗ₘ braid R' A))
      (whiskerRightIso (tensorIdRight c' A R').symm (assocInv Z A R') ≪≫ assocInvNat c' (𝟙 A) (𝟙 R')) ≪⊗≫
    Iso.refl _

/-- The `P`-frame of the step `c`: `P(c, 𝟙 I) ≅ c ⊙ coreSrc` — the identity letter `(U_A ⊗ U_I) ⊗ U_{R'}` removed. -/
def sourcePassFrameP₂ :
    sourcePassP c (𝟙 (unitObj B)) ≅ c ≫ sourcePassCoreSrc R' A :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (c ≫ braid R' A ≫ (runitInv A ⊗ₘ 𝟙 R'))
      (whiskerRightIso (sourcePassIdLetter R' A) (braid A (unitObj B) ⊗ₘ 𝟙 R')) ≪⊗≫
    Iso.refl _

/-- The `Q`-frame of the step `c`: `Q(c, 𝟙 I) ≅ c ⊙ coreTgt` — `υ_I⁻¹ : R•_I ≅ L•_I`, then the pseudonaturality of `L•` at `c`. -/
def sourcePassFrameQ₂ :
    sourcePassQ c (𝟙 (unitObj B)) ≅ c ≫ sourcePassCoreTgt R' A :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (Swallowtail.lunitInvIsoRunitInv (B := B)).symm
      ((𝟙 (unitObj B) ⊗ₘ c) ≫ (𝟙 (unitObj B) ⊗ₘ braid R' A) ≫ assocInv (unitObj B) A R') ≪⊗≫
    whiskerRightIso (DualPair.lunitInvNat c) ((𝟙 (unitObj B) ⊗ₘ braid R' A) ≫ assocInv (unitObj B) A R') ≪⊗≫
    Iso.refl _

/-! ### The four statements -/

/-- **(M-c′)** (a proposition; NOT proved here): the mirror route is natural in the second source — at `(c, c')` it is the mirror
route at `(c, 𝟙 I)` whiskered by the box `(c' ⊗ U_A) ⊗ U_{R'}`, between the frames. No unit content. -/
def SourcePassMirrorNatural : Prop :=
  sourcePassMirror c c' =
    sourcePassFrameP₁ c c' ≪≫ whiskerRightIso (sourcePassMirror c (𝟙 (unitObj B))) (sourcePassBox R' A c') ≪≫
      (sourcePassFrameQ₁ c c').symm

/-- **(L-c′)** (a proposition; NOT proved here): the lower route is natural in the second source. No unit content. -/
def SourcePassLowerNatural : Prop :=
  sourcePassLower c c' =
    sourcePassFrameP₁ c c' ≪≫ whiskerRightIso (sourcePassLower c (𝟙 (unitObj B))) (sourcePassBox R' A c') ≪≫
      (sourcePassFrameQ₁ c c').symm

/-- **(M-c)** (a proposition; NOT proved here): at `c' = 𝟙 I` the mirror route is the mirror route of the unit core behind `c`,
between the frames. No unit LEAF (it uses the naturality of `ζ•` at `c` and `ζ•_I = β_I ; υ_I⁻¹`). -/
def SourcePassMirrorCore : Prop :=
  sourcePassMirror c (𝟙 (unitObj B)) =
    sourcePassFrameP₂ c ≪≫ whiskerLeftIso c (sourcePassCoreMirror R' A) ≪≫ (sourcePassFrameQ₂ c).symm

/-- **(L-c)** (a proposition; NOT proved here): at `c' = 𝟙 I` the lower route is the lower route of the unit core behind `c`,
between the frames. No unit content. -/
def SourcePassLowerCore : Prop :=
  sourcePassLower c (𝟙 (unitObj B)) =
    sourcePassFrameP₂ c ≪≫ whiskerLeftIso c (sourcePassCoreLower R' A) ≪≫ (sourcePassFrameQ₂ c).symm

/-! ### The source pass up to an automorphism of the core's source word, and the closing algebra -/

/-- An automorphism `D` of the core's source word, carried to the source word `P(c, c')` of the source pass: `c ◁ D ▷ box`,
conjugated by the two `P`-frames. -/
def sourcePassDefectOf (D : sourcePassCoreSrc R' A ≅ sourcePassCoreSrc R' A) : sourcePassP c c' ≅ sourcePassP c c' :=
  sourcePassFrameP₁ c c' ≪≫
    whiskerRightIso (sourcePassFrameP₂ c ≪≫ whiskerLeftIso c D ≪≫ (sourcePassFrameP₂ c).symm) (sourcePassBox R' A c') ≪≫
    (sourcePassFrameP₁ c c').symm

/-- **The source pass up to `D`** (a proposition): the mirror route is `D`, carried to `P(c, c')`, followed by the lower route. -/
def SourcePassSquareUpTo (D : sourcePassCoreSrc R' A ≅ sourcePassCoreSrc R' A) : Prop :=
  sourcePassMirror c c' = sourcePassDefectOf c c' D ≪≫ sourcePassLower c c'

/-- **The reduction, generic in the automorphism**: the four statements and the core up to `D` give the source pass up to `D`. -/
theorem sourcePassSquareUpTo_of_core (D : sourcePassCoreSrc R' A ≅ sourcePassCoreSrc R' A)
    (hM₁ : SourcePassMirrorNatural c c') (hL₁ : SourcePassLowerNatural c c')
    (hM₂ : SourcePassMirrorCore c) (hL₂ : SourcePassLowerCore c) (h : SourcePassCoreUpTo R' A D) :
    SourcePassSquareUpTo c c' D := by
  unfold SourcePassSquareUpTo sourcePassDefectOf
  unfold SourcePassMirrorNatural at hM₁
  unfold SourcePassLowerNatural at hL₁
  unfold SourcePassMirrorCore at hM₂
  unfold SourcePassLowerCore at hL₂
  unfold SourcePassCoreUpTo at h
  rw [hM₁, hL₁, hM₂, hL₂, h]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Bicategory.whiskerLeft_comp,
    Bicategory.comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc]

/-- **The reduction from the core itself** (the fallback): the four statements and (H5-core) give (H5). -/
theorem sourcePassSquare_of_core (hM₁ : SourcePassMirrorNatural c c') (hL₁ : SourcePassLowerNatural c c')
    (hM₂ : SourcePassMirrorCore c) (hL₂ : SourcePassLowerCore c) (h : SourcePassCore R' A) :
    SourcePassSquare c c' := by
  unfold SourcePassSquare
  unfold SourcePassMirrorNatural at hM₁
  unfold SourcePassLowerNatural at hL₁
  unfold SourcePassMirrorCore at hM₂
  unfold SourcePassLowerCore at hL₂
  unfold SourcePassCore at h
  rw [hM₁, hL₁, hM₂, hL₂, h]

end

end BraidedMonoidalBicategory

end Cattrace
