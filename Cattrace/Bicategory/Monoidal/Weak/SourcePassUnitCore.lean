import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Struct

/-!
# The event-free unit core of the source pass: two words, two routes, two propositions

A STATEMENT MODULE: two 1-cell words, three cells, two named PROPOSITIONS that are not proved here, and two formal remarks that are
proved; no `sorry` (typed by SHEAF G4 hand UQ, 2026-12-02). Generic at two 0-cells `R'`, `A`: no event, no box, no sink, no source.

## In words

`I` is the unit 0-cell, `U_W` the identity 1-cell, `b` the braiding, `a•` the adjoint inverse of the associator, `L•_W`, `R•_W` the adjoint
inverses of the unitors, `R̂ = hexRVar₁`, `Ŝ = hexSVar₁` the variations of the two hexagon modifications
(`Cattrace.Bicategory.Monoidal.Weak.Braided`).

* The words, both `R' ⊗ A ⟶ (I ⊗ A) ⊗ R'`:
  `sourcePassCoreSrc R' A = b_{R',A} ⊙ (R•_A ⊗ U_{R'}) ⊙ (b_{A,I} ⊗ U_{R'})` and
  `sourcePassCoreTgt R' A = L•_{R'⊗A} ⊙ (U_I ⊗ b_{R',A}) ⊙ a•_{I,A,R'}`.
  They are the source word and the target word of the source pass (a later module) at
  `Z = I` without the two sources.
* `sourcePassCoreHex R' A : a_{R',A,I} ⊙ b_{R',A⊗I} ⊙ (b_{A,I} ⊗ U_{R'}) ≅ b_{R'⊗A,I} ⊙ (U_I ⊗ b_{R',A}) ⊙ a•_{I,A,R'}` — three structural cells: the
  inverse of the pseudonaturality square of `b` at `(U_{R'}, b_{A,I})`, `R̂(R',I,A)`, `Ŝ(R',A,I)⁻¹`. It is the text of the hexagon cell
  of the source pass (a later module) at `Z = I`.
* `sourcePassCoreMirror R' A : sourcePassCoreSrc R' A ≅ sourcePassCoreTgt R' A` — the MIRROR route, four steps: the inverse of the
  pseudonaturality square of `b` at `(U_{R'}, R•_A)` (`R'` carried back across `R•_A`); `runitInvTensor R' A : U_{R'} ⊗ R•_A ≅ R•_{R'⊗A} ⊙ a_{R',A,I}`
  (`Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper`); `sourcePassCoreHex R' A`; and
  `ζ•_{R'⊗A} = braidUnitInvZeta (R' ⊗ A) : R•_{R'⊗A} ⊙ b_{R'⊗A,I} ≅ L•_{R'⊗A}` (`Cattrace.Bicategory.Monoidal.NecklaceMoves`). The declaration
  docstring numbers them (m1), (m2), (m6)–(m8) and leaves the last without a number: the numbers are those of the ten cells of
  the mirror route of the source pass (a later module).
* `sourcePassCoreLower R' A : sourcePassCoreSrc R' A ≅ sourcePassCoreTgt R' A` — the LOWER route, three steps, the docstring's (ℓ1)–(ℓ3):
  `ζ•_A ⊗ U_{R'}` (`trComp₂₁ (braidUnitInvZeta A) R'`); `lunitInvTensor A R'` (`Cattrace.Bicategory.Monoidal.ShadowRearrangement`); the
  inverse of the pseudonaturality square of `L•` at the crossing `b_{R',A}` (`DualPair.lunitInvNat (braid R' A)`,
  `Cattrace.Bicategory.Monoidal.DualPairHomEquiv`).

## The propositions

* `SourcePassCore R' A : Prop := sourcePassCoreMirror R' A = sourcePassCoreLower R' A` — the unit core of the source pass; the
  declaration docstring's label (H5-core). Not proved here.
* `SourcePassCoreUpTo R' A D : Prop := sourcePassCoreMirror R' A = D ≪≫ sourcePassCoreLower R' A`, for a 2-automorphism `D` of
  `sourcePassCoreSrc R' A` — the unit core up to an automorphism of its source word; the declaration docstring's label (T1). Not proved
  here.

The two remarks: `sourcePassCoreUpTo_iff` — `SourcePassCoreUpTo R' A D` holds exactly when `D` is the ratio
`sourcePassCoreMirror R' A ≪≫ (sourcePassCoreLower R' A).symm` of the two routes; `sourcePassCore_iff_upTo_refl` — `SourcePassCore R' A` is
`SourcePassCoreUpTo R' A (Iso.refl _)`. Both are algebra of isomorphisms.

## The class

Everything is typed over `BraidedMonoidalBicategoryHexStructWeak`: no syllepsis and no duality 2-cell can occur.

**Source.** No document states it. The consumers are two reductions of a later module, which reduce the source pass at arbitrary sources to these
two propositions.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

noncomputable section

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- The source word of the unit core of the source pass: `b_{R',A} ⊙ (R•_A ⊗ U_{R'}) ⊙ (b_{A,I} ⊗ U_{R'})` — the source word of the source pass (a later module) at
`Z = I` with the two sources removed. -/
abbrev sourcePassCoreSrc (R' A : B) : R' ⊗ A ⟶ (unitObj B ⊗ A) ⊗ R' :=
  braid R' A ≫ (runitInv A ⊗ₘ 𝟙 R') ≫ (braid A (unitObj B) ⊗ₘ 𝟙 R')

/-- The target word of the unit core of the source pass: `L•_{R'⊗A} ⊙ (U_I ⊗ b_{R',A}) ⊙ a•_{I,A,R'}` — the target word of the source pass (a later module) at `Z = I`
with the two sources removed. -/
abbrev sourcePassCoreTgt (R' A : B) : R' ⊗ A ⟶ (unitObj B ⊗ A) ⊗ R' :=
  lunitInv (R' ⊗ A) ≫ (𝟙 (unitObj B) ⊗ₘ braid R' A) ≫ assocInv (unitObj B) A R'

/-- (m6)–(m8) at the unit: the three structural cells B1, B2, B3 of `δ₄` at `(R', A, I)` —
`a_{R',A,I} ⊙ b_{R',A⊗I} ⊙ (b_{A,I} ⊗ U_{R'}) ≅ b_{R'⊗A,I} ⊙ (U_I ⊗ b_{R',A}) ⊙ a•_{I,A,R'}`. The text of the hexagon cell of the source pass (a later module) at
`Z = I` (the same cell by `rfl`). -/
def sourcePassCoreHex (R' A : B) :
    assoc R' A (unitObj B) ≫ braid R' (A ⊗ unitObj B) ≫ (braid A (unitObj B) ⊗ₘ 𝟙 R') ≅
      braid (R' ⊗ A) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ braid R' A) ≫ assocInv (unitObj B) A R' :=
  Iso.refl _ ≪⊗≫
    -- m6 (B1)
    whiskerLeftIso (assoc R' A (unitObj B)) (braidNat (𝟙 R') (braid A (unitObj B))).symm ≪⊗≫
    -- m7 (B2)
    whiskerLeftIso (assoc R' A (unitObj B) ≫ (𝟙 R' ⊗ₘ braid A (unitObj B))) (hexRVar₁ R' (unitObj B) A) ≪⊗≫
    -- m8 (B3)
    whiskerRightIso (hexSVar₁ R' A (unitObj B)).symm ((𝟙 (unitObj B) ⊗ₘ braid R' A) ≫ assocInv (unitObj B) A R') ≪⊗≫
    Iso.refl _

/-- **The MIRROR route of the unit core**: (m1) `R'` carried back across `R•_A`; (m2) `ρ•_{R',A}`; (m6)–(m8) the three structural cells
at the unit; `ζ•_{R'⊗A}`. -/
def sourcePassCoreMirror (R' A : B) : sourcePassCoreSrc R' A ≅ sourcePassCoreTgt R' A :=
  Iso.refl _ ≪⊗≫
    -- m1
    whiskerRightIso (braidNat (𝟙 R') (runitInv A)).symm (braid A (unitObj B) ⊗ₘ 𝟙 R') ≪⊗≫
    -- m2
    whiskerRightIso (runitInvTensor R' A) (braid R' (A ⊗ unitObj B) ≫ (braid A (unitObj B) ⊗ₘ 𝟙 R')) ≪⊗≫
    -- m6–m8
    whiskerLeftIso (runitInv (R' ⊗ A)) (sourcePassCoreHex R' A) ≪⊗≫
    -- ζ• at the tensor
    whiskerRightIso (braidUnitInvZeta (R' ⊗ A)) ((𝟙 (unitObj B) ⊗ₘ braid R' A) ≫ assocInv (unitObj B) A R') ≪⊗≫
    Iso.refl _

/-- **The LOWER route of the unit core**: (ℓ1) `ζ•_A ⊗ U_{R'}`; (ℓ2) `λ•_{A,R'}`; (ℓ3) the naturality of `L•` at the crossing `b_{R',A}`. -/
def sourcePassCoreLower (R' A : B) : sourcePassCoreSrc R' A ≅ sourcePassCoreTgt R' A :=
  Iso.refl _ ≪⊗≫
    -- ℓ1
    whiskerLeftIso (braid R' A) (trComp₂₁ (braidUnitInvZeta A) R') ≪⊗≫
    -- ℓ2
    whiskerLeftIso (braid R' A) (lunitInvTensor A R') ≪⊗≫
    -- ℓ3
    whiskerRightIso (DualPair.lunitInvNat (braid R' A)).symm (assocInv (unitObj B) A R') ≪⊗≫
    Iso.refl _

/-- **(H5-core), the unit core of the source pass** (a proposition; NOT proved; a UNIT statement — the mirror combined leaf (Ξ₃₅)
`BraidNatLunitTensorWeak R' A` through the mates of the unitors): the mirror route equals the lower route. No datum; no triangle
2-cell; no syllepsis. -/
def SourcePassCore (R' A : B) : Prop :=
  sourcePassCoreMirror R' A = sourcePassCoreLower R' A

/-- **(T1), the unit core of the source pass up to an automorphism of its source word** (a proposition): the mirror route is `D`
followed by the lower route. The item is `SourcePassCoreUpTo R' A D₀` (or with `D₀.symm`) for the cell `D₀` built from
`unitZetaTensorDefectAtLunitTensor R' A`, with NO hypothesis. -/
def SourcePassCoreUpTo (R' A : B) (D : sourcePassCoreSrc R' A ≅ sourcePassCoreSrc R' A) : Prop :=
  sourcePassCoreMirror R' A = D ≪≫ sourcePassCoreLower R' A

/-- The automorphism is determined: it is the ratio of the two routes. -/
theorem sourcePassCoreUpTo_iff (R' A : B) (D : sourcePassCoreSrc R' A ≅ sourcePassCoreSrc R' A) :
    SourcePassCoreUpTo R' A D ↔ D = sourcePassCoreMirror R' A ≪≫ (sourcePassCoreLower R' A).symm := by
  unfold SourcePassCoreUpTo
  constructor
  · intro h
    rw [h, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  · intro h
    rw [h, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]

/-- The core itself is the core up to the identity. -/
theorem sourcePassCore_iff_upTo_refl (R' A : B) : SourcePassCore R' A ↔ SourcePassCoreUpTo R' A (Iso.refl _) := by
  unfold SourcePassCore SourcePassCoreUpTo
  rw [Iso.refl_trans]

end

end BraidedMonoidalBicategory

end Cattrace
