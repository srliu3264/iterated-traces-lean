import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The mirror route of the source pass at an identity second source, abstractly: the unit absorption and the paste

Two theorems over an ARBITRARY bicategory, proved, no `sorry`; Mathlib only, no monoidal structure (proved by SHEAF G2 hand pb for G4,
2026-12-02; the text is generated, by the script `lean/.sandbox/G2/peelback_pb/g4loan_uc/gen/gen_s3.py`, every step of the proofs
being two `calc` lines). One letter per 1-cell and per 2-isomorphism; the facts of the monoidal bicategory enter as hypotheses, each a
chain `𝟙 ⊗≫ … ⊗≫ 𝟙` of whiskered cells. The only application is `sourcePassMirrorCore`
(`Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorCore`), the proof of the proposition `SourcePassMirrorCore c` that
its statement module (`Cattrace.Bicategory.Monoidal.Weak.SourcePass.Reduction`) lists as (M-c) — the label of the
second declaration docstring below. There `I` is the unit 0-cell, `U_W`
the identity 1-cell, `b` the braiding, `a`, `a•` the associator and its adjoint inverse, `L_W`, `R_W` the unitors and `L•_W`, `R•_W` their
adjoint inverses, `R'`, `A` two 0-cells and `c : I ⟶ R' ⊗ A` a 1-cell, and the letters are (read off the types of the cells that the
application passes):

## `sourcePassUnitAbsorb_abs` — the unit absorption

Letters `Ri = R•_I`, `b = b_{I,I}`, `L = L_I`, `Li = L•_I`, `R = R_I`; cells `ηL : 𝟙 ≅ L ⊙ Li`, `εL : Li ⊙ L ≅ 𝟙` (the unit and the counit of
`L_I ⊣ L•_I`), `ηR : 𝟙 ≅ R ⊙ Ri`, `εR : Ri ⊙ R ≅ 𝟙` (those of `R_I ⊣ R•_I`), `ζ : b ⊙ L ≅ R` (`braidUnitZetaIso I`), `υ : L ≅ R`
(`unitorsAgreeIso`), `β : b ≅ 𝟙` (`braidUnitBetaIso`).

On the word `Ri ⊙ b`, the chain `ηL, ζ, εR, ηR, υ⁻¹, εL` is `Ri ◁ β`. The first three cells are `ζ` solved along the unit of `L` and the
counit of `R` (in the application: `braidUnitInvZeta I : R•_I ⊙ b_{I,I} ≅ L•_I`); the last three are the comparison `L•_I ≅ R•_I` made of the
unit of `R`, `υ⁻¹` and the counit of `L` (in the application: `Swallowtail.lunitInvIsoRunitInv`). Hypotheses: `hL`, the left triangle
identity `ηL, εL` on `L`; `hR`, the right triangle identity `ηR, εR` on `Ri`; `hβ`: `(b ◁ υ⁻¹) ; ζ = β ▷ R` on `b ⊙ R`. Steps: `ηR`, `υ⁻¹`,
`εL` pass in front of `ζ`, `εR`, and `ηL` passes behind `ηR`, `υ⁻¹` (interchanges); `hL`; `hβ`; `β` passes in front of `ηR` (interchange);
`hR`.

## `sourcePassMirrorCore_abs` — the paste

Letters `bRA = b_{R',A}`, `rA = R•_A ⊗ U_{R'}`, `idl = (U_A ⊗ U_I) ⊗ U_{R'}`, `bAI = b_{A,I} ⊗ U_{R'}`, `u₁ = U_{R'} ⊗ R•_A`,
`u₂ = U_{R'} ⊗ (U_A ⊗ U_I)`, `bRAI = b_{R',A⊗I}`, `rRA = R•_{R'⊗A}`, `aI = a_{R',A,I}`, `rI = R•_I`, `cI = c ⊗ U_I`, `v = U_{R'⊗A} ⊗ U_I`,
`bq = b_{R'⊗A,I}`, `w = U_I ⊗ b_{R',A}`, `ai = a•_{I,A,R'}`, `bII = b_{I,I}`, `Ic = U_I ⊗ c`, `lRA = L•_{R'⊗A}`, `lI = L•_I`. Cells:

* of the left chain — `Bk : bRA ⊙ rA ⊙ idl ≅ u₁ ⊙ u₂ ⊙ bRAI` (`sourcePassBack R' (𝟙 I)`: `R'` carried back across `R•_A` and the identity
  letter), `T2 : u₁ ≅ rRA ⊙ aI` (`runitInvTensor R' A`), `RN : rI ⊙ cI ≅ c ⊙ rRA` (the pseudonaturality of `R•` at `c`, used inverted),
  `M4 : aI ⊙ u₂ ≅ v ⊙ aI` (the inverse of the pseudonaturality square of `a` at `(U_{R'}, U_A, U_I)` and a unit constraint of `⊗`),
  `M5 : cI ⊙ v ≅ cI` (`blockUnitMerge c (𝟙 I)`), `Hx : aI ⊙ bRAI ⊙ bAI ≅ bq ⊙ w ⊙ ai` (`sourcePassHex R' A I`: three structural cells),
  `BN : cI ⊙ bq ≅ bII ⊙ Ic` (the pseudonaturality square of `b` at `(c, U_I)`), `Bt : rI ⊙ bII ≅ rI` (`braidUnitRunitInvIso`);
* of the right chain — `IL : idl ≅ 𝟙` (`sourcePassIdLetter R' A`), `B1 : bRA ⊙ rA ≅ u₁ ⊙ bRAI` (the inverse of the pseudonaturality square of
  `b` at `(U_{R'}, R•_A)`), `T2`, `Hx`, `Zt : rRA ⊙ bq ≅ lRA` (`braidUnitInvZeta (R' ⊗ A)`), `LN : lI ⊙ Ic ≅ c ⊙ lRA` (the pseudonaturality of
  `L•` at `c`, used inverted), `Ups : lI ≅ rI` (`Swallowtail.lunitInvIsoRunitInv`);
* auxiliary — `IL2 : u₂ ≅ 𝟙`, `IV : v ≅ 𝟙` (unit constraints of `⊗`), `ZI : rI ⊙ bII ≅ lI` (`braidUnitInvZeta I`).

On the word `c ⊙ bRA ⊙ rA ⊙ idl ⊙ bAI`, the chain `Bk, T2, RN⁻¹, M4, M5, Hx, BN, Bt` is the chain `IL, B1, T2, Hx, Zt, LN⁻¹, Ups`.
Hypotheses: `hBk` (`Bk` is `IL`, `B1`, `IL2⁻¹`), `hM4` (`M4` is `IL2`, `IV⁻¹`), `hM5` (`M5` is `IV`) — the three laws of the identity
letters; `hNat` (`RN⁻¹, BN, ZI` is `Zt, LN⁻¹`: the cell `ZI`/`Zt` is natural at `c`); `hUA` (`Bt` is `ZI, Ups`: the unit absorption, which
is the first theorem at the concrete cells). Steps: `hBk`, `hM4`, `hM5`; `IV⁻¹ ; IV` cancels; `IL2` passes back to `IL2⁻¹` (interchanges)
and cancels; `RN⁻¹` passes behind `Hx` (interchange); `hUA`; `hNat`.

Every step replaces a slice of a chain by one hypothesis or one interchange, and the tactic `bicategory` proves the re-bracketings.

**Source.** No document states it; it is the bookkeeping of `sourcePassMirrorCore`, separated from the monoidal bicategory so that each
step elaborates on letters.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.SourcePassMirrorCoreAbstract

/-- **The unit absorption, abstractly**: on the word `R• ⊙ b`, the cell `ζ•` (the variations of `ζ` along `L`'s unit and `R`'s counit)
followed by `υ•` (the unit of `R`, `υ⁻¹`, the counit of `L`) is `R• ◁ β` — from the left triangle of `L ⊣ L•` (`hL`), the right
triangle of `R ⊣ R•` (`hR`) and the `β`-form `(b ◁ υ⁻¹) ; ζ = β ▷ R` (`hβ`). -/
theorem sourcePassUnitAbsorb_abs {C : Type u} [Bicategory.{w, v} C]
    {p q : C}
    {Ri : p ⟶ q}
    {b : q ⟶ q}
    {L : q ⟶ p}
    {Li : p ⟶ q}
    {R : q ⟶ p}
    (ηL : 𝟙 q ≅ L ≫ Li)
    (εL : Li ≫ L ≅ 𝟙 p)
    (ηR : 𝟙 q ≅ R ≫ Ri)
    (εR : Ri ≫ R ≅ 𝟙 p)
    (ζ : b ≫ L ≅ R)
    (υ : L ≅ R)
    (β : b ≅ 𝟙 q)
    (hL : (𝟙 (L) ⊗≫ ηL.hom ▷ (L) ⊗≫ (L) ◁ εL.hom ⊗≫ 𝟙 (L) : L ⟶ L) = 𝟙 (L))
    (hR : (𝟙 (Ri) ⊗≫ (Ri) ◁ ηR.hom ⊗≫ εR.hom ▷ (Ri) ⊗≫ 𝟙 (Ri) : Ri ⟶ Ri) = 𝟙 (Ri))
    (hβ : (𝟙 (b ≫ R) ⊗≫ (b) ◁ υ.inv ⊗≫ ζ.hom ⊗≫ 𝟙 (R) : b ≫ R ⟶ R) = 𝟙 (b ≫ R) ⊗≫ β.hom ▷ (R) ⊗≫ 𝟙 (R)) :
    (𝟙 (Ri ≫ b) ⊗≫ (Ri ≫ b) ◁ ηL.hom ⊗≫ (Ri) ◁ (ζ.hom ▷ (Li)) ⊗≫ εR.hom ▷ (Li) ⊗≫ (Li) ◁ ηR.hom ⊗≫ (Li) ◁ (υ.inv ▷ (Ri)) ⊗≫ εL.hom ▷ (Ri) ⊗≫ 𝟙 (Ri) : Ri ≫ b ⟶ Ri) =
      𝟙 (Ri ≫ b) ⊗≫ (Ri) ◁ β.hom ⊗≫ 𝟙 (Ri) := by
  calc 𝟙 (Ri ≫ b) ⊗≫ (Ri ≫ b) ◁ ηL.hom ⊗≫ (Ri) ◁ (ζ.hom ▷ (Li)) ⊗≫ εR.hom ▷ (Li) ⊗≫ (Li) ◁ ηR.hom ⊗≫ (Li) ◁ (υ.inv ▷ (Ri)) ⊗≫ εL.hom ▷ (Ri) ⊗≫ 𝟙 (Ri)
      = 𝟙 (Ri ≫ b) ⊗≫ (Ri ≫ b) ◁ ηL.hom ⊗≫ (Ri) ◁ (ζ.hom ▷ (Li)) ⊗≫ ((εR.hom ▷ (Li)) ▷ (𝟙 q) ≫ ((𝟙 p) ≫ Li) ◁ ηR.hom) ⊗≫ (Li) ◁ (υ.inv ▷ (Ri)) ⊗≫ εL.hom ▷ (Ri) ⊗≫ 𝟙 (Ri) := by bicategory
    _ = 𝟙 (Ri ≫ b) ⊗≫ (Ri ≫ b) ◁ ηL.hom ⊗≫ (Ri) ◁ (ζ.hom ▷ (Li)) ⊗≫ (((Ri ≫ R) ≫ Li) ◁ ηR.hom ≫ (εR.hom ▷ (Li)) ▷ (R ≫ Ri)) ⊗≫ (Li) ◁ (υ.inv ▷ (Ri)) ⊗≫ εL.hom ▷ (Ri) ⊗≫ 𝟙 (Ri) := by rw [← whisker_exchange (εR.hom ▷ (Li)) ηR.hom]
    _ = 𝟙 (Ri ≫ b) ⊗≫ (Ri ≫ b) ◁ ηL.hom ⊗≫ (Ri) ◁ ((ζ.hom ▷ (Li)) ▷ (𝟙 q) ≫ ((R) ≫ Li) ◁ ηR.hom) ⊗≫ εR.hom ▷ (Li ≫ R ≫ Ri) ⊗≫ (Li) ◁ (υ.inv ▷ (Ri)) ⊗≫ εL.hom ▷ (Ri) ⊗≫ 𝟙 (Ri) := by bicategory
    _ = 𝟙 (Ri ≫ b) ⊗≫ (Ri ≫ b) ◁ ηL.hom ⊗≫ (Ri) ◁ (((b ≫ L) ≫ Li) ◁ ηR.hom ≫ (ζ.hom ▷ (Li)) ▷ (R ≫ Ri)) ⊗≫ εR.hom ▷ (Li ≫ R ≫ Ri) ⊗≫ (Li) ◁ (υ.inv ▷ (Ri)) ⊗≫ εL.hom ▷ (Ri) ⊗≫ 𝟙 (Ri) := by rw [← whisker_exchange (ζ.hom ▷ (Li)) ηR.hom]
    _ = 𝟙 (Ri ≫ b) ⊗≫ (Ri ≫ b) ◁ ηL.hom ⊗≫ (Ri ≫ b ≫ L ≫ Li) ◁ ηR.hom ⊗≫ (Ri) ◁ (ζ.hom ▷ (Li ≫ R ≫ Ri)) ⊗≫ ((εR.hom ▷ (Li)) ▷ (R) ≫ ((𝟙 p) ≫ Li) ◁ υ.inv) ▷ (Ri) ⊗≫ εL.hom ▷ (Ri) ⊗≫ 𝟙 (Ri) := by bicategory
    _ = 𝟙 (Ri ≫ b) ⊗≫ (Ri ≫ b) ◁ ηL.hom ⊗≫ (Ri ≫ b ≫ L ≫ Li) ◁ ηR.hom ⊗≫ (Ri) ◁ (ζ.hom ▷ (Li ≫ R ≫ Ri)) ⊗≫ (((Ri ≫ R) ≫ Li) ◁ υ.inv ≫ (εR.hom ▷ (Li)) ▷ (L)) ▷ (Ri) ⊗≫ εL.hom ▷ (Ri) ⊗≫ 𝟙 (Ri) := by rw [← whisker_exchange (εR.hom ▷ (Li)) υ.inv]
    _ = 𝟙 (Ri ≫ b) ⊗≫ (Ri ≫ b) ◁ ηL.hom ⊗≫ (Ri ≫ b ≫ L ≫ Li) ◁ ηR.hom ⊗≫ (Ri) ◁ (((ζ.hom ▷ (Li)) ▷ (R) ≫ ((R) ≫ Li) ◁ υ.inv) ▷ (Ri)) ⊗≫ εR.hom ▷ (Li ≫ L ≫ Ri) ⊗≫ εL.hom ▷ (Ri) ⊗≫ 𝟙 (Ri) := by bicategory
    _ = 𝟙 (Ri ≫ b) ⊗≫ (Ri ≫ b) ◁ ηL.hom ⊗≫ (Ri ≫ b ≫ L ≫ Li) ◁ ηR.hom ⊗≫ (Ri) ◁ ((((b ≫ L) ≫ Li) ◁ υ.inv ≫ (ζ.hom ▷ (Li)) ▷ (L)) ▷ (Ri)) ⊗≫ εR.hom ▷ (Li ≫ L ≫ Ri) ⊗≫ εL.hom ▷ (Ri) ⊗≫ 𝟙 (Ri) := by rw [← whisker_exchange (ζ.hom ▷ (Li)) υ.inv]
    _ = 𝟙 (Ri ≫ b) ⊗≫ (Ri ≫ b) ◁ ηL.hom ⊗≫ (Ri ≫ b ≫ L ≫ Li) ◁ ηR.hom ⊗≫ (Ri ≫ b ≫ L ≫ Li) ◁ (υ.inv ▷ (Ri)) ⊗≫ (Ri) ◁ (ζ.hom ▷ (Li ≫ L ≫ Ri)) ⊗≫ (εR.hom ▷ (Li ≫ L) ≫ (𝟙 p) ◁ εL.hom) ▷ (Ri) ⊗≫ 𝟙 (Ri) := by bicategory
    _ = 𝟙 (Ri ≫ b) ⊗≫ (Ri ≫ b) ◁ ηL.hom ⊗≫ (Ri ≫ b ≫ L ≫ Li) ◁ ηR.hom ⊗≫ (Ri ≫ b ≫ L ≫ Li) ◁ (υ.inv ▷ (Ri)) ⊗≫ (Ri) ◁ (ζ.hom ▷ (Li ≫ L ≫ Ri)) ⊗≫ ((Ri ≫ R) ◁ εL.hom ≫ εR.hom ▷ (𝟙 p)) ▷ (Ri) ⊗≫ 𝟙 (Ri) := by rw [← whisker_exchange εR.hom εL.hom]
    _ = 𝟙 (Ri ≫ b) ⊗≫ (Ri ≫ b) ◁ ηL.hom ⊗≫ (Ri ≫ b ≫ L ≫ Li) ◁ ηR.hom ⊗≫ (Ri ≫ b ≫ L ≫ Li) ◁ (υ.inv ▷ (Ri)) ⊗≫ (Ri) ◁ ((ζ.hom ▷ (Li ≫ L) ≫ (R) ◁ εL.hom) ▷ (Ri)) ⊗≫ εR.hom ▷ (Ri) ⊗≫ 𝟙 (Ri) := by bicategory
    _ = 𝟙 (Ri ≫ b) ⊗≫ (Ri ≫ b) ◁ ηL.hom ⊗≫ (Ri ≫ b ≫ L ≫ Li) ◁ ηR.hom ⊗≫ (Ri ≫ b ≫ L ≫ Li) ◁ (υ.inv ▷ (Ri)) ⊗≫ (Ri) ◁ (((b ≫ L) ◁ εL.hom ≫ ζ.hom ▷ (𝟙 p)) ▷ (Ri)) ⊗≫ εR.hom ▷ (Ri) ⊗≫ 𝟙 (Ri) := by rw [← whisker_exchange ζ.hom εL.hom]
    _ = 𝟙 (Ri ≫ b) ⊗≫ (Ri ≫ b) ◁ (ηL.hom ▷ (𝟙 q) ≫ (L ≫ Li) ◁ ηR.hom) ⊗≫ (Ri ≫ b ≫ L ≫ Li) ◁ (υ.inv ▷ (Ri)) ⊗≫ (Ri ≫ b ≫ L) ◁ (εL.hom ▷ (Ri)) ⊗≫ (Ri) ◁ (ζ.hom ▷ (Ri)) ⊗≫ εR.hom ▷ (Ri) ⊗≫ 𝟙 (Ri) := by bicategory
    _ = 𝟙 (Ri ≫ b) ⊗≫ (Ri ≫ b) ◁ ((𝟙 q) ◁ ηR.hom ≫ ηL.hom ▷ (R ≫ Ri)) ⊗≫ (Ri ≫ b ≫ L ≫ Li) ◁ (υ.inv ▷ (Ri)) ⊗≫ (Ri ≫ b ≫ L) ◁ (εL.hom ▷ (Ri)) ⊗≫ (Ri) ◁ (ζ.hom ▷ (Ri)) ⊗≫ εR.hom ▷ (Ri) ⊗≫ 𝟙 (Ri) := by rw [← whisker_exchange ηL.hom ηR.hom]
    _ = 𝟙 (Ri ≫ b) ⊗≫ (Ri ≫ b) ◁ ηR.hom ⊗≫ (Ri ≫ b) ◁ ((ηL.hom ▷ (R) ≫ (L ≫ Li) ◁ υ.inv) ▷ (Ri)) ⊗≫ (Ri ≫ b ≫ L) ◁ (εL.hom ▷ (Ri)) ⊗≫ (Ri) ◁ (ζ.hom ▷ (Ri)) ⊗≫ εR.hom ▷ (Ri) ⊗≫ 𝟙 (Ri) := by bicategory
    _ = 𝟙 (Ri ≫ b) ⊗≫ (Ri ≫ b) ◁ ηR.hom ⊗≫ (Ri ≫ b) ◁ (((𝟙 q) ◁ υ.inv ≫ ηL.hom ▷ (L)) ▷ (Ri)) ⊗≫ (Ri ≫ b ≫ L) ◁ (εL.hom ▷ (Ri)) ⊗≫ (Ri) ◁ (ζ.hom ▷ (Ri)) ⊗≫ εR.hom ▷ (Ri) ⊗≫ 𝟙 (Ri) := by rw [← whisker_exchange ηL.hom υ.inv]
    _ = 𝟙 (Ri ≫ b) ⊗≫ (Ri ≫ b) ◁ ηR.hom ⊗≫ (Ri ≫ b) ◁ (υ.inv ▷ (Ri)) ⊗≫ (Ri ≫ b) ◁ ((𝟙 (L) ⊗≫ ηL.hom ▷ (L) ⊗≫ (L) ◁ εL.hom ⊗≫ 𝟙 (L)) ▷ (Ri)) ⊗≫ (Ri) ◁ (ζ.hom ▷ (Ri)) ⊗≫ εR.hom ▷ (Ri) ⊗≫ 𝟙 (Ri) := by bicategory
    _ = 𝟙 (Ri ≫ b) ⊗≫ (Ri ≫ b) ◁ ηR.hom ⊗≫ (Ri ≫ b) ◁ (υ.inv ▷ (Ri)) ⊗≫ (Ri ≫ b) ◁ ((𝟙 (L)) ▷ (Ri)) ⊗≫ (Ri) ◁ (ζ.hom ▷ (Ri)) ⊗≫ εR.hom ▷ (Ri) ⊗≫ 𝟙 (Ri) := by rw [hL]
    _ = 𝟙 (Ri ≫ b) ⊗≫ (Ri ≫ b) ◁ ηR.hom ⊗≫ (Ri) ◁ ((𝟙 (b ≫ R) ⊗≫ (b) ◁ υ.inv ⊗≫ ζ.hom ⊗≫ 𝟙 (R)) ▷ (Ri)) ⊗≫ εR.hom ▷ (Ri) ⊗≫ 𝟙 (Ri) := by bicategory
    _ = 𝟙 (Ri ≫ b) ⊗≫ (Ri ≫ b) ◁ ηR.hom ⊗≫ (Ri) ◁ ((𝟙 (b ≫ R) ⊗≫ β.hom ▷ (R) ⊗≫ 𝟙 (R)) ▷ (Ri)) ⊗≫ εR.hom ▷ (Ri) ⊗≫ 𝟙 (Ri) := by rw [hβ]
    _ = 𝟙 (Ri ≫ b) ⊗≫ (Ri) ◁ ((b) ◁ ηR.hom ≫ β.hom ▷ (R ≫ Ri)) ⊗≫ εR.hom ▷ (Ri) ⊗≫ 𝟙 (Ri) := by bicategory
    _ = 𝟙 (Ri ≫ b) ⊗≫ (Ri) ◁ (β.hom ▷ (𝟙 q) ≫ (𝟙 q) ◁ ηR.hom) ⊗≫ εR.hom ▷ (Ri) ⊗≫ 𝟙 (Ri) := by rw [whisker_exchange β.hom ηR.hom]
    _ = 𝟙 (Ri ≫ b) ⊗≫ (Ri) ◁ β.hom ⊗≫ (𝟙 (Ri) ⊗≫ (Ri) ◁ ηR.hom ⊗≫ εR.hom ▷ (Ri) ⊗≫ 𝟙 (Ri)) ⊗≫ 𝟙 (Ri) := by bicategory
    _ = 𝟙 (Ri ≫ b) ⊗≫ (Ri) ◁ β.hom ⊗≫ (𝟙 (Ri)) ⊗≫ 𝟙 (Ri) := by rw [hR]
    _ = 𝟙 (Ri ≫ b) ⊗≫ (Ri) ◁ β.hom ⊗≫ 𝟙 (Ri) := by bicategory

/-- **(M-c), abstractly**: the mirror route at the identity letter is the frame, the core route behind `c`, the frame. -/
theorem sourcePassMirrorCore_abs {C : Type u} [Bicategory.{w, v} C]
    {o₀ o₁ o₂ o₃ o₄ o₅ o₆ o₇ o₈ o₉ : C}
    {c : o₀ ⟶ o₁}
    {bRA : o₁ ⟶ o₂}
    {rA : o₂ ⟶ o₃}
    {idl : o₃ ⟶ o₃}
    {bAI : o₃ ⟶ o₄}
    {u₁ : o₁ ⟶ o₅}
    {u₂ : o₅ ⟶ o₅}
    {bRAI : o₅ ⟶ o₃}
    {rRA : o₁ ⟶ o₆}
    {aI : o₆ ⟶ o₅}
    {rI : o₀ ⟶ o₇}
    {cI : o₇ ⟶ o₆}
    {v : o₆ ⟶ o₆}
    {bq : o₆ ⟶ o₈}
    {w : o₈ ⟶ o₉}
    {ai : o₉ ⟶ o₄}
    {bII : o₇ ⟶ o₇}
    {Ic : o₇ ⟶ o₈}
    {lRA : o₁ ⟶ o₈}
    {lI : o₀ ⟶ o₇}
    (Bk : bRA ≫ rA ≫ idl ≅ u₁ ≫ u₂ ≫ bRAI)
    (T2 : u₁ ≅ rRA ≫ aI)
    (RN : rI ≫ cI ≅ c ≫ rRA)
    (M4 : aI ≫ u₂ ≅ v ≫ aI)
    (M5 : cI ≫ v ≅ cI)
    (Hx : aI ≫ bRAI ≫ bAI ≅ bq ≫ w ≫ ai)
    (BN : cI ≫ bq ≅ bII ≫ Ic)
    (Bt : rI ≫ bII ≅ rI)
    (IL : idl ≅ 𝟙 o₃)
    (IL2 : u₂ ≅ 𝟙 o₅)
    (IV : v ≅ 𝟙 o₆)
    (B1 : bRA ≫ rA ≅ u₁ ≫ bRAI)
    (Zt : rRA ≫ bq ≅ lRA)
    (LN : lI ≫ Ic ≅ c ≫ lRA)
    (Ups : lI ≅ rI)
    (ZI : rI ≫ bII ≅ lI)
    (hBk : (𝟙 (bRA ≫ rA ≫ idl) ⊗≫ Bk.hom ⊗≫ 𝟙 (u₁ ≫ u₂ ≫ bRAI) : bRA ≫ rA ≫ idl ⟶ u₁ ≫ u₂ ≫ bRAI) = 𝟙 (bRA ≫ rA ≫ idl) ⊗≫ (bRA ≫ rA) ◁ IL.hom ⊗≫ B1.hom ⊗≫ (u₁) ◁ (IL2.inv ▷ (bRAI)) ⊗≫ 𝟙 (u₁ ≫ u₂ ≫ bRAI))
    (hM4 : (𝟙 (aI ≫ u₂) ⊗≫ M4.hom ⊗≫ 𝟙 (v ≫ aI) : aI ≫ u₂ ⟶ v ≫ aI) = 𝟙 (aI ≫ u₂) ⊗≫ (aI) ◁ IL2.hom ⊗≫ IV.inv ▷ (aI) ⊗≫ 𝟙 (v ≫ aI))
    (hM5 : (𝟙 (cI ≫ v) ⊗≫ M5.hom ⊗≫ 𝟙 (cI) : cI ≫ v ⟶ cI) = 𝟙 (cI ≫ v) ⊗≫ (cI) ◁ IV.hom ⊗≫ 𝟙 (cI))
    (hNat : (𝟙 (c ≫ rRA ≫ bq) ⊗≫ RN.inv ▷ (bq) ⊗≫ (rI) ◁ BN.hom ⊗≫ ZI.hom ▷ (Ic) ⊗≫ 𝟙 (lI ≫ Ic) : c ≫ rRA ≫ bq ⟶ lI ≫ Ic) = 𝟙 (c ≫ rRA ≫ bq) ⊗≫ (c) ◁ Zt.hom ⊗≫ LN.inv ⊗≫ 𝟙 (lI ≫ Ic))
    (hUA : (𝟙 (rI ≫ bII) ⊗≫ Bt.hom ⊗≫ 𝟙 (rI) : rI ≫ bII ⟶ rI) = 𝟙 (rI ≫ bII) ⊗≫ ZI.hom ⊗≫ Ups.hom ⊗≫ 𝟙 (rI)) :
    (𝟙 (c ≫ bRA ≫ rA ≫ idl ≫ bAI) ⊗≫ (c) ◁ (Bk.hom ▷ (bAI)) ⊗≫ (c) ◁ (T2.hom ▷ (u₂ ≫ bRAI ≫ bAI)) ⊗≫ RN.inv ▷ (aI ≫ u₂ ≫ bRAI ≫ bAI) ⊗≫ (rI ≫ cI) ◁ (M4.hom ▷ (bRAI ≫ bAI)) ⊗≫ (rI) ◁ (M5.hom ▷ (aI ≫ bRAI ≫ bAI)) ⊗≫ (rI ≫ cI) ◁ Hx.hom ⊗≫ (rI) ◁ (BN.hom ▷ (w ≫ ai)) ⊗≫ Bt.hom ▷ (Ic ≫ w ≫ ai) ⊗≫ 𝟙 (rI ≫ Ic ≫ w ≫ ai) : c ≫ bRA ≫ rA ≫ idl ≫ bAI ⟶ rI ≫ Ic ≫ w ≫ ai) =
      𝟙 (c ≫ bRA ≫ rA ≫ idl ≫ bAI) ⊗≫ (c ≫ bRA ≫ rA) ◁ (IL.hom ▷ (bAI)) ⊗≫ (c) ◁ (B1.hom ▷ (bAI)) ⊗≫ (c) ◁ (T2.hom ▷ (bRAI ≫ bAI)) ⊗≫ (c ≫ rRA) ◁ Hx.hom ⊗≫ (c) ◁ (Zt.hom ▷ (w ≫ ai)) ⊗≫ LN.inv ▷ (w ≫ ai) ⊗≫ Ups.hom ▷ (Ic ≫ w ≫ ai) ⊗≫ 𝟙 (rI ≫ Ic ≫ w ≫ ai) := by
  calc 𝟙 (c ≫ bRA ≫ rA ≫ idl ≫ bAI) ⊗≫ (c) ◁ (Bk.hom ▷ (bAI)) ⊗≫ (c) ◁ (T2.hom ▷ (u₂ ≫ bRAI ≫ bAI)) ⊗≫ RN.inv ▷ (aI ≫ u₂ ≫ bRAI ≫ bAI) ⊗≫ (rI ≫ cI) ◁ (M4.hom ▷ (bRAI ≫ bAI)) ⊗≫ (rI) ◁ (M5.hom ▷ (aI ≫ bRAI ≫ bAI)) ⊗≫ (rI ≫ cI) ◁ Hx.hom ⊗≫ (rI) ◁ (BN.hom ▷ (w ≫ ai)) ⊗≫ Bt.hom ▷ (Ic ≫ w ≫ ai) ⊗≫ 𝟙 (rI ≫ Ic ≫ w ≫ ai)
      = 𝟙 (c ≫ bRA ≫ rA ≫ idl ≫ bAI) ⊗≫ (c) ◁ ((𝟙 (bRA ≫ rA ≫ idl) ⊗≫ Bk.hom ⊗≫ 𝟙 (u₁ ≫ u₂ ≫ bRAI)) ▷ (bAI)) ⊗≫ (c) ◁ (T2.hom ▷ (u₂ ≫ bRAI ≫ bAI)) ⊗≫ RN.inv ▷ (aI ≫ u₂ ≫ bRAI ≫ bAI) ⊗≫ (rI ≫ cI) ◁ (M4.hom ▷ (bRAI ≫ bAI)) ⊗≫ (rI) ◁ (M5.hom ▷ (aI ≫ bRAI ≫ bAI)) ⊗≫ (rI ≫ cI) ◁ Hx.hom ⊗≫ (rI) ◁ (BN.hom ▷ (w ≫ ai)) ⊗≫ Bt.hom ▷ (Ic ≫ w ≫ ai) ⊗≫ 𝟙 (rI ≫ Ic ≫ w ≫ ai) := by bicategory
    _ = 𝟙 (c ≫ bRA ≫ rA ≫ idl ≫ bAI) ⊗≫ (c) ◁ ((𝟙 (bRA ≫ rA ≫ idl) ⊗≫ (bRA ≫ rA) ◁ IL.hom ⊗≫ B1.hom ⊗≫ (u₁) ◁ (IL2.inv ▷ (bRAI)) ⊗≫ 𝟙 (u₁ ≫ u₂ ≫ bRAI)) ▷ (bAI)) ⊗≫ (c) ◁ (T2.hom ▷ (u₂ ≫ bRAI ≫ bAI)) ⊗≫ RN.inv ▷ (aI ≫ u₂ ≫ bRAI ≫ bAI) ⊗≫ (rI ≫ cI) ◁ (M4.hom ▷ (bRAI ≫ bAI)) ⊗≫ (rI) ◁ (M5.hom ▷ (aI ≫ bRAI ≫ bAI)) ⊗≫ (rI ≫ cI) ◁ Hx.hom ⊗≫ (rI) ◁ (BN.hom ▷ (w ≫ ai)) ⊗≫ Bt.hom ▷ (Ic ≫ w ≫ ai) ⊗≫ 𝟙 (rI ≫ Ic ≫ w ≫ ai) := by rw [hBk]
    _ = 𝟙 (c ≫ bRA ≫ rA ≫ idl ≫ bAI) ⊗≫ (c ≫ bRA ≫ rA) ◁ (IL.hom ▷ (bAI)) ⊗≫ (c) ◁ (B1.hom ▷ (bAI)) ⊗≫ (c ≫ u₁) ◁ (IL2.inv ▷ (bRAI ≫ bAI)) ⊗≫ (c) ◁ (T2.hom ▷ (u₂ ≫ bRAI ≫ bAI)) ⊗≫ RN.inv ▷ (aI ≫ u₂ ≫ bRAI ≫ bAI) ⊗≫ (rI ≫ cI) ◁ ((𝟙 (aI ≫ u₂) ⊗≫ M4.hom ⊗≫ 𝟙 (v ≫ aI)) ▷ (bRAI ≫ bAI)) ⊗≫ (rI) ◁ (M5.hom ▷ (aI ≫ bRAI ≫ bAI)) ⊗≫ (rI ≫ cI) ◁ Hx.hom ⊗≫ (rI) ◁ (BN.hom ▷ (w ≫ ai)) ⊗≫ Bt.hom ▷ (Ic ≫ w ≫ ai) ⊗≫ 𝟙 (rI ≫ Ic ≫ w ≫ ai) := by bicategory
    _ = 𝟙 (c ≫ bRA ≫ rA ≫ idl ≫ bAI) ⊗≫ (c ≫ bRA ≫ rA) ◁ (IL.hom ▷ (bAI)) ⊗≫ (c) ◁ (B1.hom ▷ (bAI)) ⊗≫ (c ≫ u₁) ◁ (IL2.inv ▷ (bRAI ≫ bAI)) ⊗≫ (c) ◁ (T2.hom ▷ (u₂ ≫ bRAI ≫ bAI)) ⊗≫ RN.inv ▷ (aI ≫ u₂ ≫ bRAI ≫ bAI) ⊗≫ (rI ≫ cI) ◁ ((𝟙 (aI ≫ u₂) ⊗≫ (aI) ◁ IL2.hom ⊗≫ IV.inv ▷ (aI) ⊗≫ 𝟙 (v ≫ aI)) ▷ (bRAI ≫ bAI)) ⊗≫ (rI) ◁ (M5.hom ▷ (aI ≫ bRAI ≫ bAI)) ⊗≫ (rI ≫ cI) ◁ Hx.hom ⊗≫ (rI) ◁ (BN.hom ▷ (w ≫ ai)) ⊗≫ Bt.hom ▷ (Ic ≫ w ≫ ai) ⊗≫ 𝟙 (rI ≫ Ic ≫ w ≫ ai) := by rw [hM4]
    _ = 𝟙 (c ≫ bRA ≫ rA ≫ idl ≫ bAI) ⊗≫ (c ≫ bRA ≫ rA) ◁ (IL.hom ▷ (bAI)) ⊗≫ (c) ◁ (B1.hom ▷ (bAI)) ⊗≫ (c ≫ u₁) ◁ (IL2.inv ▷ (bRAI ≫ bAI)) ⊗≫ (c) ◁ (T2.hom ▷ (u₂ ≫ bRAI ≫ bAI)) ⊗≫ RN.inv ▷ (aI ≫ u₂ ≫ bRAI ≫ bAI) ⊗≫ (rI ≫ cI ≫ aI) ◁ (IL2.hom ▷ (bRAI ≫ bAI)) ⊗≫ (rI ≫ cI) ◁ (IV.inv ▷ (aI ≫ bRAI ≫ bAI)) ⊗≫ (rI) ◁ ((𝟙 (cI ≫ v) ⊗≫ M5.hom ⊗≫ 𝟙 (cI)) ▷ (aI ≫ bRAI ≫ bAI)) ⊗≫ (rI ≫ cI) ◁ Hx.hom ⊗≫ (rI) ◁ (BN.hom ▷ (w ≫ ai)) ⊗≫ Bt.hom ▷ (Ic ≫ w ≫ ai) ⊗≫ 𝟙 (rI ≫ Ic ≫ w ≫ ai) := by bicategory
    _ = 𝟙 (c ≫ bRA ≫ rA ≫ idl ≫ bAI) ⊗≫ (c ≫ bRA ≫ rA) ◁ (IL.hom ▷ (bAI)) ⊗≫ (c) ◁ (B1.hom ▷ (bAI)) ⊗≫ (c ≫ u₁) ◁ (IL2.inv ▷ (bRAI ≫ bAI)) ⊗≫ (c) ◁ (T2.hom ▷ (u₂ ≫ bRAI ≫ bAI)) ⊗≫ RN.inv ▷ (aI ≫ u₂ ≫ bRAI ≫ bAI) ⊗≫ (rI ≫ cI ≫ aI) ◁ (IL2.hom ▷ (bRAI ≫ bAI)) ⊗≫ (rI ≫ cI) ◁ (IV.inv ▷ (aI ≫ bRAI ≫ bAI)) ⊗≫ (rI) ◁ ((𝟙 (cI ≫ v) ⊗≫ (cI) ◁ IV.hom ⊗≫ 𝟙 (cI)) ▷ (aI ≫ bRAI ≫ bAI)) ⊗≫ (rI ≫ cI) ◁ Hx.hom ⊗≫ (rI) ◁ (BN.hom ▷ (w ≫ ai)) ⊗≫ Bt.hom ▷ (Ic ≫ w ≫ ai) ⊗≫ 𝟙 (rI ≫ Ic ≫ w ≫ ai) := by rw [hM5]
    _ = 𝟙 (c ≫ bRA ≫ rA ≫ idl ≫ bAI) ⊗≫ (c ≫ bRA ≫ rA) ◁ (IL.hom ▷ (bAI)) ⊗≫ (c) ◁ (B1.hom ▷ (bAI)) ⊗≫ (c ≫ u₁) ◁ (IL2.inv ▷ (bRAI ≫ bAI)) ⊗≫ (c) ◁ (T2.hom ▷ (u₂ ≫ bRAI ≫ bAI)) ⊗≫ RN.inv ▷ (aI ≫ u₂ ≫ bRAI ≫ bAI) ⊗≫ (rI ≫ cI ≫ aI) ◁ (IL2.hom ▷ (bRAI ≫ bAI)) ⊗≫ (rI ≫ cI) ◁ ((IV.inv ≫ IV.hom) ▷ (aI ≫ bRAI ≫ bAI)) ⊗≫ (rI ≫ cI) ◁ Hx.hom ⊗≫ (rI) ◁ (BN.hom ▷ (w ≫ ai)) ⊗≫ Bt.hom ▷ (Ic ≫ w ≫ ai) ⊗≫ 𝟙 (rI ≫ Ic ≫ w ≫ ai) := by bicategory
    _ = 𝟙 (c ≫ bRA ≫ rA ≫ idl ≫ bAI) ⊗≫ (c ≫ bRA ≫ rA) ◁ (IL.hom ▷ (bAI)) ⊗≫ (c) ◁ (B1.hom ▷ (bAI)) ⊗≫ (c ≫ u₁) ◁ (IL2.inv ▷ (bRAI ≫ bAI)) ⊗≫ (c) ◁ (T2.hom ▷ (u₂ ≫ bRAI ≫ bAI)) ⊗≫ RN.inv ▷ (aI ≫ u₂ ≫ bRAI ≫ bAI) ⊗≫ (rI ≫ cI ≫ aI) ◁ (IL2.hom ▷ (bRAI ≫ bAI)) ⊗≫ (rI ≫ cI) ◁ ((𝟙 (𝟙 o₆)) ▷ (aI ≫ bRAI ≫ bAI)) ⊗≫ (rI ≫ cI) ◁ Hx.hom ⊗≫ (rI) ◁ (BN.hom ▷ (w ≫ ai)) ⊗≫ Bt.hom ▷ (Ic ≫ w ≫ ai) ⊗≫ 𝟙 (rI ≫ Ic ≫ w ≫ ai) := by rw [Iso.inv_hom_id]
    _ = 𝟙 (c ≫ bRA ≫ rA ≫ idl ≫ bAI) ⊗≫ (c ≫ bRA ≫ rA) ◁ (IL.hom ▷ (bAI)) ⊗≫ (c) ◁ (B1.hom ▷ (bAI)) ⊗≫ (c ≫ u₁) ◁ (IL2.inv ▷ (bRAI ≫ bAI)) ⊗≫ (c) ◁ (T2.hom ▷ (u₂ ≫ bRAI ≫ bAI)) ⊗≫ ((RN.inv ▷ (aI)) ▷ (u₂) ≫ ((rI ≫ cI) ≫ aI) ◁ IL2.hom) ▷ (bRAI ≫ bAI) ⊗≫ (rI ≫ cI) ◁ Hx.hom ⊗≫ (rI) ◁ (BN.hom ▷ (w ≫ ai)) ⊗≫ Bt.hom ▷ (Ic ≫ w ≫ ai) ⊗≫ 𝟙 (rI ≫ Ic ≫ w ≫ ai) := by bicategory
    _ = 𝟙 (c ≫ bRA ≫ rA ≫ idl ≫ bAI) ⊗≫ (c ≫ bRA ≫ rA) ◁ (IL.hom ▷ (bAI)) ⊗≫ (c) ◁ (B1.hom ▷ (bAI)) ⊗≫ (c ≫ u₁) ◁ (IL2.inv ▷ (bRAI ≫ bAI)) ⊗≫ (c) ◁ (T2.hom ▷ (u₂ ≫ bRAI ≫ bAI)) ⊗≫ (((c ≫ rRA) ≫ aI) ◁ IL2.hom ≫ (RN.inv ▷ (aI)) ▷ (𝟙 o₅)) ▷ (bRAI ≫ bAI) ⊗≫ (rI ≫ cI) ◁ Hx.hom ⊗≫ (rI) ◁ (BN.hom ▷ (w ≫ ai)) ⊗≫ Bt.hom ▷ (Ic ≫ w ≫ ai) ⊗≫ 𝟙 (rI ≫ Ic ≫ w ≫ ai) := by rw [← whisker_exchange (RN.inv ▷ (aI)) IL2.hom]
    _ = 𝟙 (c ≫ bRA ≫ rA ≫ idl ≫ bAI) ⊗≫ (c ≫ bRA ≫ rA) ◁ (IL.hom ▷ (bAI)) ⊗≫ (c) ◁ (B1.hom ▷ (bAI)) ⊗≫ (c ≫ u₁) ◁ (IL2.inv ▷ (bRAI ≫ bAI)) ⊗≫ (c) ◁ ((T2.hom ▷ (u₂) ≫ (rRA ≫ aI) ◁ IL2.hom) ▷ (bRAI ≫ bAI)) ⊗≫ RN.inv ▷ (aI ≫ bRAI ≫ bAI) ⊗≫ (rI ≫ cI) ◁ Hx.hom ⊗≫ (rI) ◁ (BN.hom ▷ (w ≫ ai)) ⊗≫ Bt.hom ▷ (Ic ≫ w ≫ ai) ⊗≫ 𝟙 (rI ≫ Ic ≫ w ≫ ai) := by bicategory
    _ = 𝟙 (c ≫ bRA ≫ rA ≫ idl ≫ bAI) ⊗≫ (c ≫ bRA ≫ rA) ◁ (IL.hom ▷ (bAI)) ⊗≫ (c) ◁ (B1.hom ▷ (bAI)) ⊗≫ (c ≫ u₁) ◁ (IL2.inv ▷ (bRAI ≫ bAI)) ⊗≫ (c) ◁ (((u₁) ◁ IL2.hom ≫ T2.hom ▷ (𝟙 o₅)) ▷ (bRAI ≫ bAI)) ⊗≫ RN.inv ▷ (aI ≫ bRAI ≫ bAI) ⊗≫ (rI ≫ cI) ◁ Hx.hom ⊗≫ (rI) ◁ (BN.hom ▷ (w ≫ ai)) ⊗≫ Bt.hom ▷ (Ic ≫ w ≫ ai) ⊗≫ 𝟙 (rI ≫ Ic ≫ w ≫ ai) := by rw [← whisker_exchange T2.hom IL2.hom]
    _ = 𝟙 (c ≫ bRA ≫ rA ≫ idl ≫ bAI) ⊗≫ (c ≫ bRA ≫ rA) ◁ (IL.hom ▷ (bAI)) ⊗≫ (c) ◁ (B1.hom ▷ (bAI)) ⊗≫ (c ≫ u₁) ◁ ((IL2.inv ≫ IL2.hom) ▷ (bRAI ≫ bAI)) ⊗≫ (c) ◁ (T2.hom ▷ (bRAI ≫ bAI)) ⊗≫ RN.inv ▷ (aI ≫ bRAI ≫ bAI) ⊗≫ (rI ≫ cI) ◁ Hx.hom ⊗≫ (rI) ◁ (BN.hom ▷ (w ≫ ai)) ⊗≫ Bt.hom ▷ (Ic ≫ w ≫ ai) ⊗≫ 𝟙 (rI ≫ Ic ≫ w ≫ ai) := by bicategory
    _ = 𝟙 (c ≫ bRA ≫ rA ≫ idl ≫ bAI) ⊗≫ (c ≫ bRA ≫ rA) ◁ (IL.hom ▷ (bAI)) ⊗≫ (c) ◁ (B1.hom ▷ (bAI)) ⊗≫ (c ≫ u₁) ◁ ((𝟙 (𝟙 o₅)) ▷ (bRAI ≫ bAI)) ⊗≫ (c) ◁ (T2.hom ▷ (bRAI ≫ bAI)) ⊗≫ RN.inv ▷ (aI ≫ bRAI ≫ bAI) ⊗≫ (rI ≫ cI) ◁ Hx.hom ⊗≫ (rI) ◁ (BN.hom ▷ (w ≫ ai)) ⊗≫ Bt.hom ▷ (Ic ≫ w ≫ ai) ⊗≫ 𝟙 (rI ≫ Ic ≫ w ≫ ai) := by rw [Iso.inv_hom_id]
    _ = 𝟙 (c ≫ bRA ≫ rA ≫ idl ≫ bAI) ⊗≫ (c ≫ bRA ≫ rA) ◁ (IL.hom ▷ (bAI)) ⊗≫ (c) ◁ (B1.hom ▷ (bAI)) ⊗≫ (c) ◁ (T2.hom ▷ (bRAI ≫ bAI)) ⊗≫ (RN.inv ▷ (aI ≫ bRAI ≫ bAI) ≫ (rI ≫ cI) ◁ Hx.hom) ⊗≫ (rI) ◁ (BN.hom ▷ (w ≫ ai)) ⊗≫ Bt.hom ▷ (Ic ≫ w ≫ ai) ⊗≫ 𝟙 (rI ≫ Ic ≫ w ≫ ai) := by bicategory
    _ = 𝟙 (c ≫ bRA ≫ rA ≫ idl ≫ bAI) ⊗≫ (c ≫ bRA ≫ rA) ◁ (IL.hom ▷ (bAI)) ⊗≫ (c) ◁ (B1.hom ▷ (bAI)) ⊗≫ (c) ◁ (T2.hom ▷ (bRAI ≫ bAI)) ⊗≫ ((c ≫ rRA) ◁ Hx.hom ≫ RN.inv ▷ (bq ≫ w ≫ ai)) ⊗≫ (rI) ◁ (BN.hom ▷ (w ≫ ai)) ⊗≫ Bt.hom ▷ (Ic ≫ w ≫ ai) ⊗≫ 𝟙 (rI ≫ Ic ≫ w ≫ ai) := by rw [← whisker_exchange RN.inv Hx.hom]
    _ = 𝟙 (c ≫ bRA ≫ rA ≫ idl ≫ bAI) ⊗≫ (c ≫ bRA ≫ rA) ◁ (IL.hom ▷ (bAI)) ⊗≫ (c) ◁ (B1.hom ▷ (bAI)) ⊗≫ (c) ◁ (T2.hom ▷ (bRAI ≫ bAI)) ⊗≫ (c ≫ rRA) ◁ Hx.hom ⊗≫ RN.inv ▷ (bq ≫ w ≫ ai) ⊗≫ (rI) ◁ (BN.hom ▷ (w ≫ ai)) ⊗≫ (𝟙 (rI ≫ bII) ⊗≫ Bt.hom ⊗≫ 𝟙 (rI)) ▷ (Ic ≫ w ≫ ai) ⊗≫ 𝟙 (rI ≫ Ic ≫ w ≫ ai) := by bicategory
    _ = 𝟙 (c ≫ bRA ≫ rA ≫ idl ≫ bAI) ⊗≫ (c ≫ bRA ≫ rA) ◁ (IL.hom ▷ (bAI)) ⊗≫ (c) ◁ (B1.hom ▷ (bAI)) ⊗≫ (c) ◁ (T2.hom ▷ (bRAI ≫ bAI)) ⊗≫ (c ≫ rRA) ◁ Hx.hom ⊗≫ RN.inv ▷ (bq ≫ w ≫ ai) ⊗≫ (rI) ◁ (BN.hom ▷ (w ≫ ai)) ⊗≫ (𝟙 (rI ≫ bII) ⊗≫ ZI.hom ⊗≫ Ups.hom ⊗≫ 𝟙 (rI)) ▷ (Ic ≫ w ≫ ai) ⊗≫ 𝟙 (rI ≫ Ic ≫ w ≫ ai) := by rw [hUA]
    _ = 𝟙 (c ≫ bRA ≫ rA ≫ idl ≫ bAI) ⊗≫ (c ≫ bRA ≫ rA) ◁ (IL.hom ▷ (bAI)) ⊗≫ (c) ◁ (B1.hom ▷ (bAI)) ⊗≫ (c) ◁ (T2.hom ▷ (bRAI ≫ bAI)) ⊗≫ (c ≫ rRA) ◁ Hx.hom ⊗≫ (𝟙 (c ≫ rRA ≫ bq) ⊗≫ RN.inv ▷ (bq) ⊗≫ (rI) ◁ BN.hom ⊗≫ ZI.hom ▷ (Ic) ⊗≫ 𝟙 (lI ≫ Ic)) ▷ (w ≫ ai) ⊗≫ Ups.hom ▷ (Ic ≫ w ≫ ai) ⊗≫ 𝟙 (rI ≫ Ic ≫ w ≫ ai) := by bicategory
    _ = 𝟙 (c ≫ bRA ≫ rA ≫ idl ≫ bAI) ⊗≫ (c ≫ bRA ≫ rA) ◁ (IL.hom ▷ (bAI)) ⊗≫ (c) ◁ (B1.hom ▷ (bAI)) ⊗≫ (c) ◁ (T2.hom ▷ (bRAI ≫ bAI)) ⊗≫ (c ≫ rRA) ◁ Hx.hom ⊗≫ (𝟙 (c ≫ rRA ≫ bq) ⊗≫ (c) ◁ Zt.hom ⊗≫ LN.inv ⊗≫ 𝟙 (lI ≫ Ic)) ▷ (w ≫ ai) ⊗≫ Ups.hom ▷ (Ic ≫ w ≫ ai) ⊗≫ 𝟙 (rI ≫ Ic ≫ w ≫ ai) := by rw [hNat]
    _ = 𝟙 (c ≫ bRA ≫ rA ≫ idl ≫ bAI) ⊗≫ (c ≫ bRA ≫ rA) ◁ (IL.hom ▷ (bAI)) ⊗≫ (c) ◁ (B1.hom ▷ (bAI)) ⊗≫ (c) ◁ (T2.hom ▷ (bRAI ≫ bAI)) ⊗≫ (c ≫ rRA) ◁ Hx.hom ⊗≫ (c) ◁ (Zt.hom ▷ (w ≫ ai)) ⊗≫ LN.inv ▷ (w ≫ ai) ⊗≫ Ups.hom ▷ (Ic ≫ w ≫ ai) ⊗≫ 𝟙 (rI ≫ Ic ≫ w ≫ ai) := by bicategory

end Cattrace.SourcePassMirrorCoreAbstract
