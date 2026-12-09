import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapRegions
import Cattrace.Bicategory.Monoidal.ScalarBoxLeft
import Cattrace.Bicategory.Monoidal.ScalarBoxUnitCells
import Cattrace.Paper.UmbraSquareBWeak.Leaves.BoxSwapNatural
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak
import Cattrace.Bicategory.Monoidal.BraidingLeftUnitor
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.PseudonaturalAdjointEquivalence

/-!
# At the unit 0-cell the swap of a scalar box intertwines the two unit cells

Two theorems, proved, no `sorry` (proved by SHEAF G2 hand pb for G4, 2026-12-02; the text is generated, by G2's script
`lean/.sandbox/G2/peelback_pb/g4loan_s1u/gen/gen_c5.py`):

* `bigSqBoxSwapUnit_paste` — the chase over an ARBITRARY bicategory (Mathlib's bicategories only; one letter per 1-cell and per
  2-isomorphism; every step of its proof is two `calc` lines);
* `bigSqBoxSwap_unit (s : unitObj B ⟶ unitObj B) : BigSqBoxSwapUnit s`.

The proposition is that of its statement module, unchanged (`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapRegions`):

`(Cattrace.ScalarBox.scalarBoxUnit s).hom = (bigSqBoxSwap (unitObj B) s).hom ≫ (scalarBoxLUnit s).hom`.

The statement module lists it as its region (c5); the label (c5) of the declaration docstrings below is that one.

## In words

`I` is the unit 0-cell, `U_W` the identity 1-cell, `b` the braiding, `L_W : I ⊗ W ⟶ W` and `R_W : W ⊗ I ⟶ W` the unitors, `L•_W`, `R•_W` their
adjoint inverses, and `s : I ⟶ I` a scalar.

* The scalar box of `s` at a 0-cell `X` is `R•_X ⊙ (U_X ⊗ s) ⊙ R_X` (`Cattrace.ScalarBox.scalarBox`, `Cattrace.Bicategory.Monoidal.ScalarBox`); the
  LEFT scalar box is `L•_X ⊙ (s ⊗ U_X) ⊙ L_X` (`scalarBoxL`, `Cattrace.Bicategory.Monoidal.ScalarBoxLeft`).
* The swap `bigSqBoxSwap X s` (`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells`) reads the first as the second, in three cells:
  `m_X : R•_X ≅ L•_X ⊙ b_{I,X}` (`runitInv_iso_lunitInv_braidUnit X`), the inverse of the pseudonaturality square of `b` at `(s, U_X)`
  (`braidNat s (𝟙 X)`), and `u_X : b_{I,X} ⊙ R_X ≅ L_X` (`braidUnitUIso X`).
* At `X = I` each box is isomorphic to `s`. `Cattrace.ScalarBox.scalarBoxUnit s`: `υ_I⁻¹ : R_I ≅ L_I` (`unitorsAgreeIso`, inverted), the
  pseudonaturality square of `L` at `s` (`lunitNat s`), `υ_I`, the counit of `R_I`. `scalarBoxLUnit s`: `υ_I`, the pseudonaturality
  square of `R` at `s` (`runitNat s`), `υ_I⁻¹` (the three are `scalarLunitFst s`, `Cattrace.Bicategory.Monoidal.ScalarBoxUnitCells`),
  the counit of `L_I`.

The theorem says that the swap at `X = I`, followed by the unit cell of the left box, is the unit cell of the box.

## The class

`bigSqBoxSwap_unit` binds `SymmetricMonoidalBicategoryWeak`, the class over which its statement module is typed. No syllepsis cell, no
datum, no event, no triangle 2-cell of a dual pair occurs.

## Proof

`bigSqBoxSwapUnit_paste`. Letters: `L R : i ⟶ o`, `Li Ri : o ⟶ i`, `b T S : i ⟶ i`, `s : o ⟶ o` (in the application `i = I ⊗ I`, `o = I`,
`L = L_I`, `R = R_I`, `Li = L•_I`, `Ri = R•_I`, `b = b_{I,I}`, `T = U_I ⊗ s`, `S = s ⊗ U_I`); cells `υ : L ≅ R`, `u : b ⊙ R ≅ L`, `ζ : b ⊙ L ≅ R`
(`braidUnitZetaIso I`), `m : Ri ≅ Li ⊙ b`, the counits `εL : Li ⊙ L ≅ 𝟙`, `εR : Ri ⊙ R ≅ 𝟙`, the unit `ηR : 𝟙 ≅ R ⊙ Ri`, and three squares
`lN : T ⊙ L ≅ L ⊙ s`, `rN : S ⊙ R ≅ R ⊙ s`, `bN : S ⊙ b ≅ b ⊙ T`. Conclusion: on the word `Ri ⊙ T ⊙ R`, the chain `m, bN⁻¹, u, υ, rN, υ⁻¹, εL`
(the swap, then the unit cell of the left box) is the chain `υ⁻¹, lN, υ, εR` (the unit cell of the box). Five hypotheses, each a chain
`𝟙 ⊗≫ … ⊗≫ 𝟙` of whiskered cells, closed in the application by landed facts:

* `hA`: `u ; υ = (b ◁ υ⁻¹) ; ζ` — `braidUnitZeta_agree_weak`;
* `hA2`: `ζ ; υ⁻¹ = (b ◁ υ) ; u` — from `braidUnitZeta_eq_conj_weak` (both: `Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak`, node
  `lem_braiding_unit_2cells_agree_weak`);
* `hC`: `ζ` is natural at `s`, `(bN⁻¹ ▷ L) ; (S ◁ ζ) ; rN = (b ◁ lN) ; (ζ ▷ s)` — `braidUnitZeta_naturality s`
  (`Cattrace.Bicategory.Monoidal.BraidingLeftUnitor`);
* `hm`: `m` is the inverse of `εL`, the inverse of `u`, the inverse of `ηR` — `runitInv_iso_lunitInv_braidUnit_hom I`
  (`Cattrace.Bicategory.Monoidal.BraidingUnit`);
* `hT`: `ηR⁻¹ ▷ R = R ◁ εR` on `R ⊙ Ri ⊙ R` — the left triangle identity of the adjoint equivalence `R_I ⊣ R•_I` (the component at `I` of
  `runitEquiv B`; Mathlib's `Bicategory.Equivalence.left_triangle_hom`).

The route: `hA` turns the last cell of the swap and the first cell of the left unit cell into `ζ`; by `hC` the scalar leaves through
`lN`, which is the cell of `Cattrace.ScalarBox.scalarBoxUnit s`; what is left holds no `s` and closes by `hA2`, `hm`, `hT`, `u⁻¹ ; u = 1` and the counit
of `L` against its inverse. `bigSqBoxSwap_unit` brings the five facts to the format of the hypotheses and unfolds the two sides
(`bigSqBoxSwap_hom_eq`, `Cattrace.Paper.UmbraSquareBWeak.Leaves.BoxSwapNatural`); the tactic `bicategory` proves the
re-bracketings.

The docstring of `BigSqBoxSwapUnit` sketches another route, through `β_I` and an Eckmann–Hilton cell. This proof does not take it: the
swap holds the square of `b` at `(s, U_I)`, which is the slot of `ζ_I`, so the naturality of `ζ` is the direct tool.

**Source.** No document states it (see the statement module).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

/-- The chase of (c5) in any bicategory: letters `L R : i ⟶ o`, `Li Ri : o ⟶ i`, `b T S : i ⟶ i`, `s : o ⟶ o`; cells `υ`, `u`, `ζ`,
`m`, the counits `εL`, `εR`, the unit `ηR`, the three naturality cells `lN`, `rN`, `bN`. Hypotheses: `hA` (`u ; υ = b ◁ υ⁻¹ ; ζ`), `hA2`
(`ζ ; υ⁻¹ = b ◁ υ ; u`), `hC` (`ζ` natural at `s`), `hm` (`m` is the mate of `u⁻¹`), `hT` (the triangle `ηR⁻¹ ▷ R = R ◁ εR`). -/
theorem bigSqBoxSwapUnit_paste {C : Type u} [Bicategory.{w, v} C]
    {o i : C}
    {Ri : o ⟶ i}
    {T : i ⟶ i}
    {R : i ⟶ o}
    {L : i ⟶ o}
    {s : o ⟶ o}
    {Li : o ⟶ i}
    {b : i ⟶ i}
    {S : i ⟶ i}
    (υ : L ≅ R)
    (u : b ≫ R ≅ L)
    (ζ : b ≫ L ≅ R)
    (m : Ri ≅ Li ≫ b)
    (εL : Li ≫ L ≅ 𝟙 o)
    (εR : Ri ≫ R ≅ 𝟙 o)
    (ηR : 𝟙 i ≅ R ≫ Ri)
    (lN : T ≫ L ≅ L ≫ s)
    (rN : S ≫ R ≅ R ≫ s)
    (bN : S ≫ b ≅ b ≫ T)
    (hA : (𝟙 (b ≫ R) ⊗≫ u.hom ⊗≫ υ.hom ⊗≫ 𝟙 (R) : b ≫ R ⟶ R) = 𝟙 (b ≫ R) ⊗≫ (b) ◁ υ.inv ⊗≫ ζ.hom ⊗≫ 𝟙 (R))
    (hA2 : (𝟙 (b ≫ L) ⊗≫ ζ.hom ⊗≫ υ.inv ⊗≫ 𝟙 (L) : b ≫ L ⟶ L) = 𝟙 (b ≫ L) ⊗≫ (b) ◁ υ.hom ⊗≫ u.hom ⊗≫ 𝟙 (L))
    (hC : (𝟙 (b ≫ T ≫ L) ⊗≫ bN.inv ▷ (L) ⊗≫ (S) ◁ ζ.hom ⊗≫ rN.hom ⊗≫ 𝟙 (R ≫ s) : b ≫ T ≫ L ⟶ R ≫ s) = 𝟙 (b ≫ T ≫ L) ⊗≫ (b) ◁ lN.hom ⊗≫ ζ.hom ▷ (s) ⊗≫ 𝟙 (R ≫ s))
    (hm : (𝟙 (Ri) ⊗≫ m.hom ⊗≫ 𝟙 (Li ≫ b) : Ri ⟶ Li ≫ b) = 𝟙 (Ri) ⊗≫ εL.inv ▷ (Ri) ⊗≫ (Li) ◁ (u.inv ▷ (Ri)) ⊗≫ (Li ≫ b) ◁ ηR.inv ⊗≫ 𝟙 (Li ≫ b))
    (hT : (𝟙 (R ≫ Ri ≫ R) ⊗≫ ηR.inv ▷ (R) ⊗≫ 𝟙 (R) : R ≫ Ri ≫ R ⟶ R) = 𝟙 (R ≫ Ri ≫ R) ⊗≫ (R) ◁ εR.hom ⊗≫ 𝟙 (R)) :
    (𝟙 (Ri ≫ T ≫ R) ⊗≫ m.hom ▷ (T ≫ R) ⊗≫ (Li) ◁ (bN.inv ▷ (R)) ⊗≫ (Li ≫ S) ◁ u.hom ⊗≫ (Li ≫ S) ◁ υ.hom ⊗≫ (Li) ◁ rN.hom ⊗≫ (Li) ◁ (υ.inv ▷ (s)) ⊗≫ εL.hom ▷ (s) ⊗≫ 𝟙 (s) : Ri ≫ T ≫ R ⟶ s) =
      𝟙 (Ri ≫ T ≫ R) ⊗≫ (Ri ≫ T) ◁ υ.inv ⊗≫ (Ri) ◁ lN.hom ⊗≫ (Ri) ◁ (υ.hom ▷ (s)) ⊗≫ εR.hom ▷ (s) ⊗≫ 𝟙 (s) := by
  calc 𝟙 (Ri ≫ T ≫ R) ⊗≫ m.hom ▷ (T ≫ R) ⊗≫ (Li) ◁ (bN.inv ▷ (R)) ⊗≫ (Li ≫ S) ◁ u.hom ⊗≫ (Li ≫ S) ◁ υ.hom ⊗≫ (Li) ◁ rN.hom ⊗≫ (Li) ◁ (υ.inv ▷ (s)) ⊗≫ εL.hom ▷ (s) ⊗≫ 𝟙 (s)
      = 𝟙 (Ri ≫ T ≫ R) ⊗≫ m.hom ▷ (T ≫ R) ⊗≫ (Li) ◁ (bN.inv ▷ (R)) ⊗≫ (Li ≫ S) ◁ (𝟙 (b ≫ R) ⊗≫ u.hom ⊗≫ υ.hom ⊗≫ 𝟙 (R)) ⊗≫ (Li) ◁ rN.hom ⊗≫ (Li) ◁ (υ.inv ▷ (s)) ⊗≫ εL.hom ▷ (s) ⊗≫ 𝟙 (s) := by bicategory
    _ = 𝟙 (Ri ≫ T ≫ R) ⊗≫ m.hom ▷ (T ≫ R) ⊗≫ (Li) ◁ (bN.inv ▷ (R)) ⊗≫ (Li ≫ S) ◁ (𝟙 (b ≫ R) ⊗≫ (b) ◁ υ.inv ⊗≫ ζ.hom ⊗≫ 𝟙 (R)) ⊗≫ (Li) ◁ rN.hom ⊗≫ (Li) ◁ (υ.inv ▷ (s)) ⊗≫ εL.hom ▷ (s) ⊗≫ 𝟙 (s) := by rw [hA]
    _ = 𝟙 (Ri ≫ T ≫ R) ⊗≫ m.hom ▷ (T ≫ R) ⊗≫ (Li) ◁ (bN.inv ▷ (R) ≫ (S ≫ b) ◁ υ.inv) ⊗≫ (Li ≫ S) ◁ ζ.hom ⊗≫ (Li) ◁ rN.hom ⊗≫ (Li) ◁ (υ.inv ▷ (s)) ⊗≫ εL.hom ▷ (s) ⊗≫ 𝟙 (s) := by bicategory
    _ = 𝟙 (Ri ≫ T ≫ R) ⊗≫ m.hom ▷ (T ≫ R) ⊗≫ (Li) ◁ ((b ≫ T) ◁ υ.inv ≫ bN.inv ▷ (L)) ⊗≫ (Li ≫ S) ◁ ζ.hom ⊗≫ (Li) ◁ rN.hom ⊗≫ (Li) ◁ (υ.inv ▷ (s)) ⊗≫ εL.hom ▷ (s) ⊗≫ 𝟙 (s) := by rw [← whisker_exchange bN.inv υ.inv]
    _ = 𝟙 (Ri ≫ T ≫ R) ⊗≫ m.hom ▷ (T ≫ R) ⊗≫ (Li ≫ b ≫ T) ◁ υ.inv ⊗≫ (Li) ◁ (𝟙 (b ≫ T ≫ L) ⊗≫ bN.inv ▷ (L) ⊗≫ (S) ◁ ζ.hom ⊗≫ rN.hom ⊗≫ 𝟙 (R ≫ s)) ⊗≫ (Li) ◁ (υ.inv ▷ (s)) ⊗≫ εL.hom ▷ (s) ⊗≫ 𝟙 (s) := by bicategory
    _ = 𝟙 (Ri ≫ T ≫ R) ⊗≫ m.hom ▷ (T ≫ R) ⊗≫ (Li ≫ b ≫ T) ◁ υ.inv ⊗≫ (Li) ◁ (𝟙 (b ≫ T ≫ L) ⊗≫ (b) ◁ lN.hom ⊗≫ ζ.hom ▷ (s) ⊗≫ 𝟙 (R ≫ s)) ⊗≫ (Li) ◁ (υ.inv ▷ (s)) ⊗≫ εL.hom ▷ (s) ⊗≫ 𝟙 (s) := by rw [hC]
    _ = 𝟙 (Ri ≫ T ≫ R) ⊗≫ m.hom ▷ (T ≫ R) ⊗≫ (Li ≫ b ≫ T) ◁ υ.inv ⊗≫ (Li ≫ b) ◁ lN.hom ⊗≫ (Li) ◁ ((𝟙 (b ≫ L) ⊗≫ ζ.hom ⊗≫ υ.inv ⊗≫ 𝟙 (L)) ▷ (s)) ⊗≫ εL.hom ▷ (s) ⊗≫ 𝟙 (s) := by bicategory
    _ = 𝟙 (Ri ≫ T ≫ R) ⊗≫ m.hom ▷ (T ≫ R) ⊗≫ (Li ≫ b ≫ T) ◁ υ.inv ⊗≫ (Li ≫ b) ◁ lN.hom ⊗≫ (Li) ◁ ((𝟙 (b ≫ L) ⊗≫ (b) ◁ υ.hom ⊗≫ u.hom ⊗≫ 𝟙 (L)) ▷ (s)) ⊗≫ εL.hom ▷ (s) ⊗≫ 𝟙 (s) := by rw [hA2]
    _ = 𝟙 (Ri ≫ T ≫ R) ⊗≫ ((m.hom ▷ (T)) ▷ (R) ≫ ((Li ≫ b) ≫ T) ◁ υ.inv) ⊗≫ (Li ≫ b) ◁ lN.hom ⊗≫ (Li ≫ b) ◁ (υ.hom ▷ (s)) ⊗≫ (Li) ◁ (u.hom ▷ (s)) ⊗≫ εL.hom ▷ (s) ⊗≫ 𝟙 (s) := by bicategory
    _ = 𝟙 (Ri ≫ T ≫ R) ⊗≫ (((Ri) ≫ T) ◁ υ.inv ≫ (m.hom ▷ (T)) ▷ (L)) ⊗≫ (Li ≫ b) ◁ lN.hom ⊗≫ (Li ≫ b) ◁ (υ.hom ▷ (s)) ⊗≫ (Li) ◁ (u.hom ▷ (s)) ⊗≫ εL.hom ▷ (s) ⊗≫ 𝟙 (s) := by rw [← whisker_exchange (m.hom ▷ (T)) υ.inv]
    _ = 𝟙 (Ri ≫ T ≫ R) ⊗≫ (Ri ≫ T) ◁ υ.inv ⊗≫ (m.hom ▷ (T ≫ L) ≫ (Li ≫ b) ◁ lN.hom) ⊗≫ (Li ≫ b) ◁ (υ.hom ▷ (s)) ⊗≫ (Li) ◁ (u.hom ▷ (s)) ⊗≫ εL.hom ▷ (s) ⊗≫ 𝟙 (s) := by bicategory
    _ = 𝟙 (Ri ≫ T ≫ R) ⊗≫ (Ri ≫ T) ◁ υ.inv ⊗≫ ((Ri) ◁ lN.hom ≫ m.hom ▷ (L ≫ s)) ⊗≫ (Li ≫ b) ◁ (υ.hom ▷ (s)) ⊗≫ (Li) ◁ (u.hom ▷ (s)) ⊗≫ εL.hom ▷ (s) ⊗≫ 𝟙 (s) := by rw [← whisker_exchange m.hom lN.hom]
    _ = 𝟙 (Ri ≫ T ≫ R) ⊗≫ (Ri ≫ T) ◁ υ.inv ⊗≫ (Ri) ◁ lN.hom ⊗≫ (m.hom ▷ (L) ≫ (Li ≫ b) ◁ υ.hom) ▷ (s) ⊗≫ (Li) ◁ (u.hom ▷ (s)) ⊗≫ εL.hom ▷ (s) ⊗≫ 𝟙 (s) := by bicategory
    _ = 𝟙 (Ri ≫ T ≫ R) ⊗≫ (Ri ≫ T) ◁ υ.inv ⊗≫ (Ri) ◁ lN.hom ⊗≫ ((Ri) ◁ υ.hom ≫ m.hom ▷ (R)) ▷ (s) ⊗≫ (Li) ◁ (u.hom ▷ (s)) ⊗≫ εL.hom ▷ (s) ⊗≫ 𝟙 (s) := by rw [← whisker_exchange m.hom υ.hom]
    _ = 𝟙 (Ri ≫ T ≫ R) ⊗≫ (Ri ≫ T) ◁ υ.inv ⊗≫ (Ri) ◁ lN.hom ⊗≫ (Ri) ◁ (υ.hom ▷ (s)) ⊗≫ (𝟙 (Ri) ⊗≫ m.hom ⊗≫ 𝟙 (Li ≫ b)) ▷ (R ≫ s) ⊗≫ (Li) ◁ (u.hom ▷ (s)) ⊗≫ εL.hom ▷ (s) ⊗≫ 𝟙 (s) := by bicategory
    _ = 𝟙 (Ri ≫ T ≫ R) ⊗≫ (Ri ≫ T) ◁ υ.inv ⊗≫ (Ri) ◁ lN.hom ⊗≫ (Ri) ◁ (υ.hom ▷ (s)) ⊗≫ (𝟙 (Ri) ⊗≫ εL.inv ▷ (Ri) ⊗≫ (Li) ◁ (u.inv ▷ (Ri)) ⊗≫ (Li ≫ b) ◁ ηR.inv ⊗≫ 𝟙 (Li ≫ b)) ▷ (R ≫ s) ⊗≫ (Li) ◁ (u.hom ▷ (s)) ⊗≫ εL.hom ▷ (s) ⊗≫ 𝟙 (s) := by rw [hm]
    _ = 𝟙 (Ri ≫ T ≫ R) ⊗≫ (Ri ≫ T) ◁ υ.inv ⊗≫ (Ri) ◁ lN.hom ⊗≫ (Ri) ◁ (υ.hom ▷ (s)) ⊗≫ εL.inv ▷ (Ri ≫ R ≫ s) ⊗≫ (Li) ◁ (u.inv ▷ (Ri ≫ R ≫ s)) ⊗≫ (Li ≫ b) ◁ ((𝟙 (R ≫ Ri ≫ R) ⊗≫ ηR.inv ▷ (R) ⊗≫ 𝟙 (R)) ▷ (s)) ⊗≫ (Li) ◁ (u.hom ▷ (s)) ⊗≫ εL.hom ▷ (s) ⊗≫ 𝟙 (s) := by bicategory
    _ = 𝟙 (Ri ≫ T ≫ R) ⊗≫ (Ri ≫ T) ◁ υ.inv ⊗≫ (Ri) ◁ lN.hom ⊗≫ (Ri) ◁ (υ.hom ▷ (s)) ⊗≫ εL.inv ▷ (Ri ≫ R ≫ s) ⊗≫ (Li) ◁ (u.inv ▷ (Ri ≫ R ≫ s)) ⊗≫ (Li ≫ b) ◁ ((𝟙 (R ≫ Ri ≫ R) ⊗≫ (R) ◁ εR.hom ⊗≫ 𝟙 (R)) ▷ (s)) ⊗≫ (Li) ◁ (u.hom ▷ (s)) ⊗≫ εL.hom ▷ (s) ⊗≫ 𝟙 (s) := by rw [hT]
    _ = 𝟙 (Ri ≫ T ≫ R) ⊗≫ (Ri ≫ T) ◁ υ.inv ⊗≫ (Ri) ◁ lN.hom ⊗≫ (Ri) ◁ (υ.hom ▷ (s)) ⊗≫ εL.inv ▷ (Ri ≫ R ≫ s) ⊗≫ (Li) ◁ ((u.inv ▷ (Ri ≫ R) ≫ (b ≫ R) ◁ εR.hom) ▷ (s)) ⊗≫ (Li) ◁ (u.hom ▷ (s)) ⊗≫ εL.hom ▷ (s) ⊗≫ 𝟙 (s) := by bicategory
    _ = 𝟙 (Ri ≫ T ≫ R) ⊗≫ (Ri ≫ T) ◁ υ.inv ⊗≫ (Ri) ◁ lN.hom ⊗≫ (Ri) ◁ (υ.hom ▷ (s)) ⊗≫ εL.inv ▷ (Ri ≫ R ≫ s) ⊗≫ (Li) ◁ (((L) ◁ εR.hom ≫ u.inv ▷ (𝟙 o)) ▷ (s)) ⊗≫ (Li) ◁ (u.hom ▷ (s)) ⊗≫ εL.hom ▷ (s) ⊗≫ 𝟙 (s) := by rw [← whisker_exchange u.inv εR.hom]
    _ = 𝟙 (Ri ≫ T ≫ R) ⊗≫ (Ri ≫ T) ◁ υ.inv ⊗≫ (Ri) ◁ lN.hom ⊗≫ (Ri) ◁ (υ.hom ▷ (s)) ⊗≫ (εL.inv ▷ (Ri ≫ R) ≫ (Li ≫ L) ◁ εR.hom) ▷ (s) ⊗≫ (Li) ◁ (u.inv ▷ (s)) ⊗≫ (Li) ◁ (u.hom ▷ (s)) ⊗≫ εL.hom ▷ (s) ⊗≫ 𝟙 (s) := by bicategory
    _ = 𝟙 (Ri ≫ T ≫ R) ⊗≫ (Ri ≫ T) ◁ υ.inv ⊗≫ (Ri) ◁ lN.hom ⊗≫ (Ri) ◁ (υ.hom ▷ (s)) ⊗≫ ((𝟙 o) ◁ εR.hom ≫ εL.inv ▷ (𝟙 o)) ▷ (s) ⊗≫ (Li) ◁ (u.inv ▷ (s)) ⊗≫ (Li) ◁ (u.hom ▷ (s)) ⊗≫ εL.hom ▷ (s) ⊗≫ 𝟙 (s) := by rw [← whisker_exchange εL.inv εR.hom]
    _ = 𝟙 (Ri ≫ T ≫ R) ⊗≫ (Ri ≫ T) ◁ υ.inv ⊗≫ (Ri) ◁ lN.hom ⊗≫ (Ri) ◁ (υ.hom ▷ (s)) ⊗≫ εR.hom ▷ (s) ⊗≫ εL.inv ▷ (s) ⊗≫ (Li) ◁ ((u.inv ≫ u.hom) ▷ (s)) ⊗≫ εL.hom ▷ (s) ⊗≫ 𝟙 (s) := by bicategory
    _ = 𝟙 (Ri ≫ T ≫ R) ⊗≫ (Ri ≫ T) ◁ υ.inv ⊗≫ (Ri) ◁ lN.hom ⊗≫ (Ri) ◁ (υ.hom ▷ (s)) ⊗≫ εR.hom ▷ (s) ⊗≫ εL.inv ▷ (s) ⊗≫ (Li) ◁ ((𝟙 (L)) ▷ (s)) ⊗≫ εL.hom ▷ (s) ⊗≫ 𝟙 (s) := by rw [Iso.inv_hom_id]
    _ = 𝟙 (Ri ≫ T ≫ R) ⊗≫ (Ri ≫ T) ◁ υ.inv ⊗≫ (Ri) ◁ lN.hom ⊗≫ (Ri) ◁ (υ.hom ▷ (s)) ⊗≫ εR.hom ▷ (s) ⊗≫ (εL.inv ≫ εL.hom) ▷ (s) ⊗≫ 𝟙 (s) := by bicategory
    _ = 𝟙 (Ri ≫ T ≫ R) ⊗≫ (Ri ≫ T) ◁ υ.inv ⊗≫ (Ri) ◁ lN.hom ⊗≫ (Ri) ◁ (υ.hom ▷ (s)) ⊗≫ εR.hom ▷ (s) ⊗≫ (𝟙 (𝟙 o)) ▷ (s) ⊗≫ 𝟙 (s) := by rw [Iso.inv_hom_id]
    _ = 𝟙 (Ri ≫ T ≫ R) ⊗≫ (Ri ≫ T) ◁ υ.inv ⊗≫ (Ri) ◁ lN.hom ⊗≫ (Ri) ◁ (υ.hom ▷ (s)) ⊗≫ εR.hom ▷ (s) ⊗≫ 𝟙 (s) := by bicategory

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(c5)**: at the unit object the swap intertwines the two unit cells, `u_R = ℓ_I ≫ u_L` — `Cattrace.ScalarBox.scalarBoxUnit s` is
`bigSqBoxSwap I s` followed by `scalarBoxLUnit s`. The five landed facts are brought to the format of `bigSqBoxSwapUnit_paste`. -/
theorem bigSqBoxSwap_unit (s : unitObj B ⟶ unitObj B) : BigSqBoxSwapUnit s := by
  unfold BigSqBoxSwapUnit
  -- (a) `u_I ; υ_I = (b ◁ υ_I⁻¹) ; ζ_I`
  have hA0 : (braidUnitUIso (unitObj B)).hom ≫ (unitorsAgreeIso (B := B)).hom = braid (unitObj B) (unitObj B) ◁ (unitorsAgreeIso (B := B)).inv ≫ (braidUnitZetaIso (unitObj B)).hom := braidUnitZeta_agree_weak
  have hA : (𝟙 (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)) ⊗≫ (braidUnitUIso (unitObj B)).hom ⊗≫ (unitorsAgreeIso (B := B)).hom ⊗≫ 𝟙 (runit (unitObj B)) : braid (unitObj B) (unitObj B) ≫ runit (unitObj B) ⟶ runit (unitObj B)) =
      𝟙 (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)) ⊗≫ (braid (unitObj B) (unitObj B)) ◁ (unitorsAgreeIso (B := B)).inv ⊗≫ (braidUnitZetaIso (unitObj B)).hom ⊗≫ 𝟙 (runit (unitObj B)) := by
    refine Eq.trans ?_ (hA0.trans ?_) <;> bicategory
  -- (a′) `ζ_I ; υ_I⁻¹ = (b ◁ υ_I) ; u_I`
  have hA20 : (braidUnitZetaIso (unitObj B)).hom = braid (unitObj B) (unitObj B) ◁ (unitorsAgreeIso (B := B)).hom ≫ (braidUnitUIso (unitObj B)).hom ≫ (unitorsAgreeIso (B := B)).hom := braidUnitZeta_eq_conj_weak
  have hA21 : (braidUnitZetaIso (unitObj B)).hom ≫ (unitorsAgreeIso (B := B)).inv = braid (unitObj B) (unitObj B) ◁ (unitorsAgreeIso (B := B)).hom ≫ (braidUnitUIso (unitObj B)).hom := by
    rw [hA20]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hA2 : (𝟙 (braid (unitObj B) (unitObj B) ≫ lunit (unitObj B)) ⊗≫ (braidUnitZetaIso (unitObj B)).hom ⊗≫ (unitorsAgreeIso (B := B)).inv ⊗≫ 𝟙 (lunit (unitObj B)) : braid (unitObj B) (unitObj B) ≫ lunit (unitObj B) ⟶ lunit (unitObj B)) =
      𝟙 (braid (unitObj B) (unitObj B) ≫ lunit (unitObj B)) ⊗≫ (braid (unitObj B) (unitObj B)) ◁ (unitorsAgreeIso (B := B)).hom ⊗≫ (braidUnitUIso (unitObj B)).hom ⊗≫ 𝟙 (lunit (unitObj B)) := by
    refine Eq.trans ?_ (hA21.trans ?_) <;> bicategory
  -- (c) `ζ` is natural at `s`
  have hC0 : (s ⊗ₘ 𝟙 (unitObj B)) ◁ (braidUnitZetaIso (unitObj B)).hom ≫ (runitNat s).hom = (compNat (braidNat s (𝟙 (unitObj B))) (lunitNat s)).hom ≫ (braidUnitZetaIso (unitObj B)).hom ▷ s := braidUnitZeta_naturality s
  have hC : (𝟙 (braid (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ s) ≫ lunit (unitObj B)) ⊗≫ (braidNat s (𝟙 (unitObj B))).inv ▷ (lunit (unitObj B)) ⊗≫ ((s ⊗ₘ 𝟙 (unitObj B))) ◁ (braidUnitZetaIso (unitObj B)).hom ⊗≫ (runitNat s).hom ⊗≫ 𝟙 (runit (unitObj B) ≫ s) :
        braid (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ s) ≫ lunit (unitObj B) ⟶ runit (unitObj B) ≫ s) =
      𝟙 (braid (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ s) ≫ lunit (unitObj B)) ⊗≫ (braid (unitObj B) (unitObj B)) ◁ (lunitNat s).hom ⊗≫ (braidUnitZetaIso (unitObj B)).hom ▷ (s) ⊗≫ 𝟙 (runit (unitObj B) ≫ s) := by
    calc (𝟙 (braid (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ s) ≫ lunit (unitObj B)) ⊗≫ (braidNat s (𝟙 (unitObj B))).inv ▷ (lunit (unitObj B)) ⊗≫ ((s ⊗ₘ 𝟙 (unitObj B))) ◁ (braidUnitZetaIso (unitObj B)).hom ⊗≫ (runitNat s).hom ⊗≫ 𝟙 (runit (unitObj B) ≫ s) :
          braid (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ s) ≫ lunit (unitObj B) ⟶ runit (unitObj B) ≫ s)
        = 𝟙 (braid (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ s) ≫ lunit (unitObj B)) ⊗≫ (braidNat s (𝟙 (unitObj B))).inv ▷ (lunit (unitObj B)) ⊗≫ ((s ⊗ₘ 𝟙 (unitObj B)) ◁ (braidUnitZetaIso (unitObj B)).hom ≫ (runitNat s).hom) ⊗≫ 𝟙 (runit (unitObj B) ≫ s) := by
          bicategory
      _ = 𝟙 (braid (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ s) ≫ lunit (unitObj B)) ⊗≫ (braidNat s (𝟙 (unitObj B))).inv ▷ (lunit (unitObj B)) ⊗≫ ((compNat (braidNat s (𝟙 (unitObj B))) (lunitNat s)).hom ≫ (braidUnitZetaIso (unitObj B)).hom ▷ s) ⊗≫ 𝟙 (runit (unitObj B) ≫ s) := by
          rw [hC0]
      _ = 𝟙 (braid (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ s) ≫ lunit (unitObj B)) ⊗≫ ((braidNat s (𝟙 (unitObj B))).inv ▷ (lunit (unitObj B)) ≫ (braidNat s (𝟙 (unitObj B))).hom ▷ (lunit (unitObj B))) ⊗≫ (braid (unitObj B) (unitObj B)) ◁ (lunitNat s).hom ⊗≫ (braidUnitZetaIso (unitObj B)).hom ▷ (s) ⊗≫
            𝟙 (runit (unitObj B) ≫ s) := by
          simp only [compNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
          bicategory
      _ = _ := by
          rw [inv_hom_whiskerRight]
          bicategory
  -- the mate `m_I : R• ≅ L• ≫ b` written out
  have hm0 : (runitInv_iso_lunitInv_braidUnit (unitObj B)).hom = (λ_ (runitInv (unitObj B))).inv ≫ (lCounit (unitObj B)).inv ▷ runitInv (unitObj B) ≫ (α_ (lunitInv (unitObj B)) (lunit (unitObj B)) (runitInv (unitObj B))).hom ≫
      lunitInv (unitObj B) ◁ ((braidUnitUIso (unitObj B)).inv ▷ runitInv (unitObj B) ≫ (α_ (braid (unitObj B) (unitObj B)) (runit (unitObj B)) (runitInv (unitObj B))).hom ≫ braid (unitObj B) (unitObj B) ◁ (Cattrace.ScalarBox.rUnit (unitObj B)).inv ≫ (ρ_ (braid (unitObj B) (unitObj B))).hom) :=
    runitInv_iso_lunitInv_braidUnit_hom (unitObj B)
  have hm : (𝟙 (runitInv (unitObj B)) ⊗≫ (runitInv_iso_lunitInv_braidUnit (unitObj B)).hom ⊗≫ 𝟙 (lunitInv (unitObj B) ≫ braid (unitObj B) (unitObj B)) : runitInv (unitObj B) ⟶ lunitInv (unitObj B) ≫ braid (unitObj B) (unitObj B)) =
      𝟙 (runitInv (unitObj B)) ⊗≫ (lCounit (unitObj B)).inv ▷ (runitInv (unitObj B)) ⊗≫ (lunitInv (unitObj B)) ◁ ((braidUnitUIso (unitObj B)).inv ▷ (runitInv (unitObj B))) ⊗≫ (lunitInv (unitObj B) ≫ braid (unitObj B) (unitObj B)) ◁ (Cattrace.ScalarBox.rUnit (unitObj B)).inv ⊗≫ 𝟙 (lunitInv (unitObj B) ≫ braid (unitObj B) (unitObj B)) := by
    rw [hm0]
    bicategory
  -- the left triangle of `R_I ⊣ R•_I`
  have htri : (Cattrace.ScalarBox.rUnit (unitObj B)).hom ▷ runit (unitObj B) ⊗≫ runit (unitObj B) ◁ (Cattrace.ScalarBox.rCounit (unitObj B)).hom = (λ_ (runit (unitObj B))).hom ≫ (ρ_ (runit (unitObj B))).inv :=
    ((runitEquiv B).app (unitObj B)).left_triangle_hom
  have hT : (𝟙 (runit (unitObj B) ≫ runitInv (unitObj B) ≫ runit (unitObj B)) ⊗≫ (Cattrace.ScalarBox.rUnit (unitObj B)).inv ▷ (runit (unitObj B)) ⊗≫ 𝟙 (runit (unitObj B)) : runit (unitObj B) ≫ runitInv (unitObj B) ≫ runit (unitObj B) ⟶ runit (unitObj B)) =
      𝟙 (runit (unitObj B) ≫ runitInv (unitObj B) ≫ runit (unitObj B)) ⊗≫ (runit (unitObj B)) ◁ (Cattrace.ScalarBox.rCounit (unitObj B)).hom ⊗≫ 𝟙 (runit (unitObj B)) := by
    calc (𝟙 (runit (unitObj B) ≫ runitInv (unitObj B) ≫ runit (unitObj B)) ⊗≫ (Cattrace.ScalarBox.rUnit (unitObj B)).inv ▷ (runit (unitObj B)) ⊗≫ 𝟙 (runit (unitObj B)) : runit (unitObj B) ≫ runitInv (unitObj B) ≫ runit (unitObj B) ⟶ runit (unitObj B))
        = 𝟙 (runit (unitObj B) ≫ runitInv (unitObj B) ≫ runit (unitObj B)) ⊗≫ (Cattrace.ScalarBox.rUnit (unitObj B)).inv ▷ (runit (unitObj B)) ≫ ((λ_ (runit (unitObj B))).hom ≫ (ρ_ (runit (unitObj B))).inv) ⊗≫ 𝟙 (runit (unitObj B)) := by
          bicategory
      _ = 𝟙 (runit (unitObj B) ≫ runitInv (unitObj B) ≫ runit (unitObj B)) ⊗≫ (Cattrace.ScalarBox.rUnit (unitObj B)).inv ▷ (runit (unitObj B)) ≫ ((Cattrace.ScalarBox.rUnit (unitObj B)).hom ▷ runit (unitObj B) ⊗≫ runit (unitObj B) ◁ (Cattrace.ScalarBox.rCounit (unitObj B)).hom) ⊗≫ 𝟙 (runit (unitObj B)) := by
          rw [htri]
      _ = 𝟙 (runit (unitObj B) ≫ runitInv (unitObj B) ≫ runit (unitObj B)) ⊗≫ ((Cattrace.ScalarBox.rUnit (unitObj B)).inv ▷ (runit (unitObj B)) ≫ (Cattrace.ScalarBox.rUnit (unitObj B)).hom ▷ (runit (unitObj B))) ⊗≫ (runit (unitObj B)) ◁ (Cattrace.ScalarBox.rCounit (unitObj B)).hom ⊗≫ 𝟙 (runit (unitObj B)) := by
          bicategory
      _ = _ := by
          rw [inv_hom_whiskerRight]
          bicategory
  have key := bigSqBoxSwapUnit_paste (s := s) (unitorsAgreeIso (B := B)) (braidUnitUIso (unitObj B)) (braidUnitZetaIso (unitObj B)) (runitInv_iso_lunitInv_braidUnit (unitObj B)) (lCounit (unitObj B)) (Cattrace.ScalarBox.rCounit (unitObj B)) (Cattrace.ScalarBox.rUnit (unitObj B)) (lunitNat s) (runitNat s) (braidNat s (𝟙 (unitObj B))) hA hA2 hC hm hT
  refine Eq.trans ?_ (key.symm.trans ?_)
  · simp only [Cattrace.ScalarBox.scalarBoxUnit, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  · rw [bigSqBoxSwap_hom_eq]
    simp only [scalarBoxLUnit, scalarLunitFst, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory

end TwoDualizableData

end Cattrace
