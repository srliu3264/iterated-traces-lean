import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.XiUnitHexR
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.BraidUnitWordBridgeRight
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.BraidUnitWordBridgeLeft

/-!
# The hexagons at the unit are the stock transports for the R-stock as well

G3 hand PX, 2026-12-02, for Prefix°, Suffix° of the upper swaps residue (Σ°) (instances of DAG node `lem_three_block_cyclic_shift_compat_weak`).
The lower side proves the two class-zero facts at the L-stock: `hexS_unit_eq_stock` (L6, `SwapsResidue.XiUnitHexS`) and `hexR_unit_eq_stock` (L7,
`SwapsResidue.XiUnitHexR`), with `b₂a = Shuffle22.b₂aTriv β_I`, `b₂'ā = Shuffle22.b₂'āTriv β_I`. Under the mirror dictionary (`R ↔ S`, `refRSrc ↔ refSSrc`,
`refRTgt ↔ refSTgt`, `β_I` kept) each statement is the token mirror of the other once the stock letters are mirrored, `b₂a ↦ b₂aTrivMirror β_I`,
`b₂'ā ↦ b₂'āTrivMirror β_I` (the R-stock of `BraidUnitWordTrivializationMirror`). Since the R-built letters equal the L-built ones (the bridges
`Shuffle22.b₂aTrivMirror_eq_b₂'āTriv`, `Shuffle22.b₂'āTrivMirror_eq_b₂aTriv`), the mirrors of L6 and L7 are L7 and L6 themselves:

* `hexR_unit_eq_rStock`: `hexR I I I = refRSrc (b₂aTrivMirror β_I) ≪≫ (refRTgt β_I).symm` — the mirror of L6;
* `hexS_unit_eq_rStock`: `hexS I I I = refSSrc (b₂'āTrivMirror β_I) ≪≫ (refSTgt β_I).symm` — the mirror of L7.

So `Φ_I`, the class calculus and the braiding-unit lemma are not needed again on the Mirror side.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

local notation "I" => unitObj B

/-- **The mirror of L6** (`hexS_unit_eq_stock`): `R_{I,I,I}` is the stock transport at the R-stock — the landed L7 through the bridge at `b_{I,I⊗I}`. -/
theorem hexR_unit_eq_rStock :
    hexR I I I = refRSrc (Shuffle22.b₂aTrivMirror (pxBeta (B := B))) ≪≫ (refRTgt pxBeta).symm := by
  rw [Shuffle22.b₂aTrivMirror_eq_b₂'āTriv]
  exact hexR_unit_eq_stock

/-- **The mirror of L7** (`hexR_unit_eq_stock`): `S_{I,I,I}` is the stock transport at the R-stock — the landed L6 through the bridge at `b_{I⊗I,I}`. -/
theorem hexS_unit_eq_rStock :
    hexS I I I = refSSrc (Shuffle22.b₂'āTrivMirror (pxBeta (B := B))) ≪≫ (refSTgt pxBeta).symm := by
  rw [Shuffle22.b₂'āTrivMirror_eq_b₂aTriv]
  exact hexS_unit_eq_stock

end Cattrace.BraidedMonoidalBicategory
