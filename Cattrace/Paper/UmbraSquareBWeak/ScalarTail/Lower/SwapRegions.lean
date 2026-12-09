import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.UnitSquare
import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.CrossBraid
import Cattrace.Bicategory.Monoidal.ScalarBoxLeft
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.Stage
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ScalarBoxNatural
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.UnitEndomorphismCategoryWeak
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.PenumbraMapsBNatural

/-!
# The swap of the two exits of a scalar box, from five region statements and the cross-braid statement

Five named PROPOSITIONS (the regions), two formal theorems over an arbitrary bicategory, one lemma that writes a cell out, and the
theorem that derives the swap from the regions; no `sorry` (typed and proved by SHEAF G4 hand S1U, 2026-12-02).

## In words

`I` is the unit 0-cell, `U` an identity 1-cell, `b` the braiding. A scalar `s : I ⟶ I` rides on a strand `X` as the RIGHT scalar box
`[s]_R = Cattrace.ScalarBox.scalarBox s` or as the LEFT scalar box `[s]_L = scalarBoxL s`; both kits have a centrality at a 1-cell `g : X ⟶ Y` and a
unit cell at `I`, and the swap compares the two boxes:

* `cR_g = Cattrace.ScalarBox.scalarBoxNat g s : [s]_R ⊙ g ≅ g ⊙ [s]_R`, `u_R = Cattrace.ScalarBox.scalarBoxUnit s : [s]_R ≅ s` at `I`
  (`Cattrace.Bicategory.Monoidal.ScalarBox`);
* `cL_g = scalarBoxLNat g s : [s]_L ⊙ g ≅ g ⊙ [s]_L`, `u_L = scalarBoxLUnit s : [s]_L ≅ s` at `I`
  (`Cattrace.Bicategory.Monoidal.ScalarBoxLeft`);
* `ℓ_X = bigSqBoxSwap X s : [s]_R ≅ [s]_L` (`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells`).

**(SWAP)**, also called (U-c), is the proposition `ShadowEvents.ScalarSwapHeadEnd d s X`
(`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.UnitSquare`) for raw events `d` with source `C`, sink `E` and lower word
`sh X = C ⊙ (X ⊗ U) ⊙ b ⊙ E`: the right box behind `X`, swapped to the left and carried out at the HEAD of the word, is the same box
carried out at the END of the word followed by the symmetry `β_` of the endomorphisms of `I`. **(Ξ)** is the proposition
`TwoDualizableData.ScalarBoxCrossBraid A A' s` (`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.CrossBraid`): the right box on the
strand `A`, carried across the seam `b_{A,A'}` by the pseudonaturality of the braiding, read to the right of both strands and
swapped to the left of both, is the box swapped to the left of `A` first, read to the left of both strands and carried through
the seam by `cL_b`.

The five regions (the labels (c1)–(c5) of the declaration docstrings), each a statement about the two kits alone — no datum of
a dualizable 0-cell, no events, no duality 2-cell:

* **(c1)** `MonoidalBicategory.ScalarBoxLNatSymmetry s w`, for `w : I ⟶ I`: `(w ◁ u_L) ; β_{w,s} = cL_w⁻¹ ; (u_L ▷ w)` — at the unit
  0-cell the centrality of the left box is the symmetry of the endomorphisms of `I`.
* **(c2)** `MonoidalBicategory.ScalarBoxLNatComp g h s`: `cL_{g ⊙ h}` is `cL_g ▷ h`, then `g ◁ cL_h`, with the associators — the
  centrality of the left box respects composition of 1-cells.
* **(c3)** `MonoidalBicategory.ScalarBoxLNatTensorRight g W s`: `cL_g⁻¹ ⊗ U_W`, between the two tensorators, is `cL_{g ⊗ U_W}⁻¹` between
  the two cells `scalarBoxLTensorRight − W s : [s]_L ⊗ U_W ≅ [s]_L` at the target and at the source of `g`.
* **(c4)** `TwoDualizableData.BigSqBoxSwapStrand g s`, for `g : X ⟶ Y`: `(ℓ_X ▷ g) ; cL_g = cR_g ; (g ◁ ℓ_Y)` — the swap intertwines the
  two centralities.
* **(c5)** `TwoDualizableData.BigSqBoxSwapUnit s`: `u_R = ℓ_I ; u_L` — at the unit 0-cell the swap intertwines the two unit cells.

The regions are theorems of other modules: (c1) `MonoidalBicategory.scalarBoxLNat_symmetry`
(`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.LeftBoxSymmetry`), (c2) `MonoidalBicategory.scalarBoxLNat_comp`
(`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.LeftBoxComp`), (c3) `MonoidalBicategory.scalarBoxLNat_tensorRight`
(`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.LeftBoxTensorRight`), (c4) `TwoDualizableData.bigSqBoxSwap_strand`
(`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapStrand`), (c5) `TwoDualizableData.bigSqBoxSwap_unit`
(`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapUnit`).

## The declarations

* `TwoDualizableData.scalarSwapTailExit_abs` (any bicategory) — THE TAIL EXIT READ THROUGH THE LEFT BOX. Letters: `bb` the seam, `e` the sink;
  `bn` the box across the seam, `tl`, `ly` the box read to the right of both strands and swapped to the left, `pl` the box swapped
  first and read to the left of both strands, `nb`, `cLe`, `cRe` the centralities, `lz`, `uR`, `uL` the cells at the unit 0-cell.
  From (Ξ) `hΞ`, (c4) `hc4`, (c5) `hc5`, (c2) `hc2` and the tail written out `hscT`: `scT = (pl ▷ (bb ≫ e)) ; nk ; ((bb ≫ e) ◁ uL)`.
* `TwoDualizableData.scalarSwapHeadEnd_abs` (any bicategory) — THE TWO EXITS AGAINST THE SYMMETRY. Letters: `c` the source, `m` the box
  strand `X ⊗ U`, `k` the rest of the word, `H` the head exit, `E` the tail exit, `g` the symmetry. From the naturality of the
  tensorator `hnat`, (c3) `hc3`, the tail `hTail`, (c1) `hc1`, two instances `hw`, `hmk` of (c2), three cancellations of a cell
  against its inverse (`htr`, `hlt`, `hk`) and the exits written out (`hH`, `hex`, `hE`): `(c ◁ (fl ▷ k)) ; (c ◁ (fc ▷ k)) ; H = E ; g`.
* `Cattrace.ScalarBox.scTail_hom` — `Cattrace.ScalarBox.scTail e s`, the part of the exit at the end that does not see the box
  (`Cattrace.Bicategory.Monoidal.ScalarBoxNatural`), written out with its associators: `braidNat [s]_R (𝟙 S')`,
  `Cattrace.ScalarBox.scalarBoxTensorLeft S' S s`, `cR_e`, `u_R`.
* `ShadowEvents.scalarSwapHeadEnd_of_regions` — (SWAP) from the regions at the cells of the word: (c1) at `sh X`; (c2) at the three
  pairs `(b, E)`, `(X ⊗ U, b ⊙ E)`, `(C, (X ⊗ U) ⊙ (b ⊙ E))`; (c3) at `X`; (c4) at the sink `E`; (c5); and (Ξ) at `(A, A')`.

## The class

The two formal theorems hold in any bicategory. The five propositions, `Cattrace.ScalarBox.scTail_hom` and the assembly bind
`SymmetricMonoidalBicategoryWeak` (the class of this module's variables; `β_` is the braiding of the category `I ⟶ I`, scope
`Cattrace.EndMonoidal`, `Cattrace.Bicategory.Monoidal.UnitEndomorphismCategoryWeak`).

## Proof of the assembly

The three instances of (c2) are read as equations of 2-cells. `scalarSwapTailExit_abs` at the seam `b_{A,A'}` and the sink `E`, with
`Cattrace.ScalarBox.scTail_hom E s`, gives the tail. Then `scalarSwapHeadEnd_abs` at `c = C`, `m = X ⊗ U_{A'}`, `k = b_{A,A'} ⊙ E`, with: the naturality of
the tensorator in its second 1-cell at the swap, `tensorRightComp_inv_natural_right X (bigSqBoxSwap A s).hom A'`
(`Cattrace.Bicategory.Monoidal.TensoratorCellsNatural`); (c3) at `X`; the tail; (c1); the two instances of (c2); the head exit
written out, `ShadowEvents.scBoxHeadLo_hom d s X` (`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.UnitSquare`), with the
definition of `boxExitHeadLo` (`rfl`); the exit at the end written out, `Cattrace.ScalarBox.scBoxEnd_hom C E s X`
(`Cattrace.Bicategory.Monoidal.ScalarBoxNatural`).

**Source.** No document states it; it is the cut of the swap (SWAP) of the scalar-head unit square of G4's direct route for the
weak big square into statements about the two scalar-box kits. The closing lines are in
`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapClosing`; the regions are discharged in the assembly of the route (a later module).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

/-! ### The two abstract chases (any bicategory) -/

/-- **The tail exit read through the left box** (abstract): `bb` the seam, `e` the sink, `bn` the box across the seam, `tl`, `ly` the box
read right of both strands and swapped left, `pl` the box swapped left first and read left of both strands, `nb`, `cLe`, `cRe` the
centralities, `lz`, `uR`, `uL` the cells at the unit object. From (Ξ) `hΞ`, (c4) `hc4`, (c5) `hc5`, (c2) `hc2`. -/
theorem scalarSwapTailExit_abs {B' : Type u} [Bicategory.{w, v} B'] {z a y : B'} (bb : a ⟶ y) (e : y ⟶ z)
    {PR SLa : a ⟶ a} {QR SRy SLy : y ⟶ y} {SRz SLz s : z ⟶ z}
    {bn : PR ≫ bb ⟶ bb ≫ QR} {tl : QR ⟶ SRy} {ly : SRy ⟶ SLy} {pl : PR ⟶ SLa} {nb : SLa ≫ bb ⟶ bb ≫ SLy}
    {cRe : SRy ≫ e ⟶ e ≫ SRz} {cLe : SLy ≫ e ⟶ e ≫ SLz} {lz : SRz ⟶ SLz} {uR : SRz ⟶ s} {uL : SLz ⟶ s}
    {nk : SLa ≫ (bb ≫ e) ⟶ (bb ≫ e) ≫ SLz} {scT : PR ≫ (bb ≫ e) ⟶ (bb ≫ e) ≫ s}
    (hΞ : bn ≫ bb ◁ tl ≫ bb ◁ ly = pl ▷ bb ≫ nb)
    (hc4 : ly ▷ e ≫ cLe = cRe ≫ e ◁ lz)
    (hc5 : uR = lz ≫ uL)
    (hc2 : nk = (α_ SLa bb e).inv ≫ nb ▷ e ≫ (α_ bb SLy e).hom ≫ bb ◁ cLe ≫ (α_ bb e SLz).inv)
    (hscT : scT = (α_ PR bb e).inv ≫ bn ▷ e ≫ (α_ bb QR e).hom ≫ bb ◁ (tl ▷ e) ≫ bb ◁ cRe ≫ bb ◁ (e ◁ uR) ≫
      (α_ bb e s).inv) :
    scT = pl ▷ (bb ≫ e) ≫ nk ≫ (bb ≫ e) ◁ uL := by
  have h4 : cRe ≫ e ◁ uR = ly ▷ e ≫ cLe ≫ e ◁ uL := by
    rw [hc5, Bicategory.whiskerLeft_comp, ← Category.assoc, ← hc4, Category.assoc]
  calc scT = (α_ PR bb e).inv ≫ bn ▷ e ≫ (α_ bb QR e).hom ≫ bb ◁ (tl ▷ e) ≫ bb ◁ (cRe ≫ e ◁ uR) ≫ (α_ bb e s).inv := by
        rw [hscT]
        simp only [Bicategory.whiskerLeft_comp, Category.assoc]
    _ = (α_ PR bb e).inv ≫ bn ▷ e ≫ (α_ bb QR e).hom ≫ bb ◁ (tl ▷ e) ≫ bb ◁ (ly ▷ e ≫ cLe ≫ e ◁ uL) ≫
          (α_ bb e s).inv := by rw [h4]
    _ = (α_ PR bb e).inv ≫ (bn ≫ bb ◁ tl ≫ bb ◁ ly) ▷ e ≫ (α_ bb SLy e).hom ≫ bb ◁ cLe ≫ bb ◁ (e ◁ uL) ≫
          (α_ bb e s).inv := by bicategory
    _ = (α_ PR bb e).inv ≫ (pl ▷ bb ≫ nb) ▷ e ≫ (α_ bb SLy e).hom ≫ bb ◁ cLe ≫ bb ◁ (e ◁ uL) ≫
          (α_ bb e s).inv := by rw [hΞ]
    _ = pl ▷ (bb ≫ e) ≫ ((α_ SLa bb e).inv ≫ nb ▷ e ≫ (α_ bb SLy e).hom ≫ bb ◁ cLe ≫ (α_ bb e SLz).inv) ≫
          (bb ≫ e) ◁ uL := by bicategory
    _ = pl ▷ (bb ≫ e) ≫ nk ≫ (bb ≫ e) ◁ uL := by rw [hc2]

/-- **The two exits against the symmetry** (abstract): `c` the source, `m` the box strand `X ⊗ U`, `k` the rest of the word; `H` the
head exit, `E` the tail exit, `g` the symmetry. From the tail `hTail` (`scalarSwapTailExit_abs`), (c1) `hc1`, (c2) `hw`, `hmk`, (c3) `hc3`, the
naturality of the tensorator `hnat`. -/
theorem scalarSwapHeadEnd_abs {B' : Type u} [Bicategory.{w, v} B'] {z a : B'}
    (c : z ⟶ a) (m : a ⟶ a) (k : a ⟶ z) {s SLz : z ⟶ z} {SLa PL PR MR MS ML : a ⟶ a}
    {trR : MR ⟶ m ≫ PR} {trS : MS ⟶ m ≫ PL} {trSi : m ≫ PL ⟶ MS} {trL : ML ⟶ PL ≫ m}
    {fl : MR ⟶ MS} {fc : MS ⟶ ML} {pl : PR ⟶ PL} {lt : PL ⟶ SLa} {lti : SLa ⟶ PL}
    {nm : m ≫ SLa ⟶ SLa ≫ m} {nc : c ≫ SLa ⟶ SLz ≫ c} {u : SLz ⟶ s}
    {nk : SLa ≫ k ⟶ k ≫ SLz} {nk' : k ≫ SLz ⟶ SLa ≫ k} {nmk : (m ≫ k) ≫ SLz ⟶ SLa ≫ (m ≫ k)}
    {nw : (c ≫ (m ≫ k)) ≫ SLz ⟶ SLz ≫ (c ≫ (m ≫ k))} {g : (c ≫ (m ≫ k)) ≫ s ⟶ s ≫ (c ≫ (m ≫ k))}
    {scT : PR ≫ k ⟶ k ≫ s} {ex : c ≫ PL ⟶ s ≫ c}
    {H : c ≫ (ML ≫ k) ⟶ s ≫ (c ≫ (m ≫ k))} {E : c ≫ (MR ≫ k) ⟶ (c ≫ (m ≫ k)) ≫ s}
    (hnat : fl ≫ trS = trR ≫ m ◁ pl) (htr : trS ≫ trSi = 𝟙 MS)
    (hc3 : trSi ≫ fc ≫ trL = m ◁ lt ≫ nm ≫ lti ▷ m) (hlt : lti ≫ lt = 𝟙 SLa)
    (hTail : scT = (pl ≫ lt) ▷ k ≫ nk ≫ k ◁ u) (hk : nk ≫ nk' = 𝟙 (SLa ≫ k))
    (hc1 : (c ≫ (m ≫ k)) ◁ u ≫ g = nw ≫ u ▷ (c ≫ (m ≫ k)))
    (hw : nw = (α_ c (m ≫ k) SLz).hom ≫ c ◁ nmk ≫ (α_ c SLa (m ≫ k)).inv ≫ nc ▷ (m ≫ k) ≫ (α_ SLz c (m ≫ k)).hom)
    (hmk : nmk = (α_ m k SLz).hom ≫ m ◁ nk' ≫ (α_ m SLa k).inv ≫ nm ▷ k ≫ (α_ SLa m k).hom)
    (hH : H = c ◁ (trL ▷ k) ≫ c ◁ (α_ PL m k).hom ≫ (α_ c PL (m ≫ k)).inv ≫ ex ▷ (m ≫ k) ≫ (α_ s c (m ≫ k)).hom)
    (hex : ex = c ◁ lt ≫ nc ≫ u ▷ c)
    (hE : E = c ◁ (trR ▷ k) ≫ c ◁ (α_ m PR k).hom ≫ c ◁ (m ◁ scT) ≫ c ◁ (α_ m k s).inv ≫ (α_ c (m ≫ k) s).inv) :
    c ◁ (fl ▷ k) ≫ c ◁ (fc ▷ k) ≫ H = E ≫ g := by
  subst hH hex hE hTail hw hmk
  have h1 : fl ≫ fc ≫ trL = trR ≫ m ◁ pl ≫ m ◁ lt ≫ nm ≫ lti ▷ m := by
    calc fl ≫ fc ≫ trL = fl ≫ (trS ≫ trSi) ≫ fc ≫ trL := by rw [htr, Category.id_comp]
      _ = (fl ≫ trS) ≫ (trSi ≫ fc ≫ trL) := by simp only [Category.assoc]
      _ = (trR ≫ m ◁ pl) ≫ (m ◁ lt ≫ nm ≫ lti ▷ m) := by rw [hnat, hc3]
      _ = _ := by simp only [Category.assoc]
  have hcancel : c ◁ ((lti ▷ m) ▷ k) ≫ c ◁ (α_ PL m k).hom ≫ (α_ c PL (m ≫ k)).inv ≫ (c ◁ lt) ▷ (m ≫ k) =
      c ◁ (α_ SLa m k).hom ≫ (α_ c SLa (m ≫ k)).inv := by
    calc c ◁ ((lti ▷ m) ▷ k) ≫ c ◁ (α_ PL m k).hom ≫ (α_ c PL (m ≫ k)).inv ≫ (c ◁ lt) ▷ (m ≫ k)
        = c ◁ (α_ SLa m k).hom ≫ (α_ c SLa (m ≫ k)).inv ≫ (c ◁ (lti ≫ lt)) ▷ (m ≫ k) := by bicategory
      _ = _ := by
          rw [hlt]
          bicategory
  refine Eq.trans (b := c ◁ ((trR ≫ m ◁ pl ≫ m ◁ lt ≫ nm) ▷ k) ≫ c ◁ (α_ SLa m k).hom ≫ (α_ c SLa (m ≫ k)).inv ≫
    (nc ≫ u ▷ c) ▷ (m ≫ k) ≫ (α_ s c (m ≫ k)).hom) ?_ (Eq.symm ?_)
  · calc c ◁ (fl ▷ k) ≫ c ◁ (fc ▷ k) ≫ (c ◁ (trL ▷ k) ≫ c ◁ (α_ PL m k).hom ≫ (α_ c PL (m ≫ k)).inv ≫
          (c ◁ lt ≫ nc ≫ u ▷ c) ▷ (m ≫ k) ≫ (α_ s c (m ≫ k)).hom)
        = c ◁ ((fl ≫ fc ≫ trL) ▷ k) ≫ c ◁ (α_ PL m k).hom ≫ (α_ c PL (m ≫ k)).inv ≫
            (c ◁ lt ≫ nc ≫ u ▷ c) ▷ (m ≫ k) ≫ (α_ s c (m ≫ k)).hom := by
          simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
      _ = c ◁ ((trR ≫ m ◁ pl ≫ m ◁ lt ≫ nm) ▷ k) ≫ (c ◁ ((lti ▷ m) ▷ k) ≫ c ◁ (α_ PL m k).hom ≫
            (α_ c PL (m ≫ k)).inv ≫ (c ◁ lt) ▷ (m ≫ k)) ≫ (nc ≫ u ▷ c) ▷ (m ≫ k) ≫ (α_ s c (m ≫ k)).hom := by
          rw [h1]
          simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
      _ = _ := by
          rw [hcancel]
          simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  · calc (c ◁ (trR ▷ k) ≫ c ◁ (α_ m PR k).hom ≫ c ◁ (m ◁ ((pl ≫ lt) ▷ k ≫ nk ≫ k ◁ u)) ≫ c ◁ (α_ m k s).inv ≫
          (α_ c (m ≫ k) s).inv) ≫ g
        = c ◁ (trR ▷ k) ≫ c ◁ (α_ m PR k).hom ≫ c ◁ (m ◁ ((pl ≫ lt) ▷ k)) ≫ c ◁ (m ◁ nk) ≫ c ◁ (α_ m k SLz).inv ≫
            (α_ c (m ≫ k) SLz).inv ≫ ((c ≫ (m ≫ k)) ◁ u ≫ g) := by bicategory
      _ = c ◁ (trR ▷ k) ≫ c ◁ (α_ m PR k).hom ≫ c ◁ (m ◁ ((pl ≫ lt) ▷ k)) ≫ c ◁ (m ◁ (nk ≫ nk')) ≫
            c ◁ ((α_ m SLa k).inv ≫ nm ▷ k ≫ (α_ SLa m k).hom) ≫ (α_ c SLa (m ≫ k)).inv ≫ nc ▷ (m ≫ k) ≫
            (α_ SLz c (m ≫ k)).hom ≫ u ▷ (c ≫ (m ≫ k)) := by
          rw [hc1]
          bicategory
      _ = _ := by
          rw [hk]
          bicategory

end TwoDualizableData

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(c2)** (a proposition): the centrality of the left scalar box respects composition — `cL_{g ≫ h}` is `cL_g` then `cL_h`
(pseudonaturality of `L`, `L•` at a composite and the interchange at a composite). -/
def ScalarBoxLNatComp {X Y Z : B} (g : X ⟶ Y) (h : Y ⟶ Z) (s : unitObj B ⟶ unitObj B) : Prop :=
  scalarBoxLNat (g ≫ h) s =
    (α_ (scalarBoxL (X := X) s) g h).symm ≪≫ whiskerRightIso (scalarBoxLNat g s) h ≪≫ α_ g (scalarBoxL (X := Y) s) h ≪≫
      whiskerLeftIso g (scalarBoxLNat h s) ≪≫ (α_ g h (scalarBoxL (X := Z) s)).symm

/-- **(c3)** (a proposition): `scalarBoxLTensorRight` is natural in the strand — the centrality `cL_g` tensored with `U_W`, between the
two tensorators, is the centrality of the left box of `X ⊗ W`, `Y ⊗ W` at `g ⊗ U_W` between the two `scalarBoxLTensorRight`
(Stay's `λ` in both forms and their modification axioms at `g`). -/
def ScalarBoxLNatTensorRight {X Y : B} (g : X ⟶ Y) (W : B) (s : unitObj B ⟶ unitObj B) : Prop :=
  (tensorRightComp g (scalarBoxL (X := Y) s) W).hom ≫ (tensorFun B).map₂ ((scalarBoxLNat g s).inv ×ₘ 𝟙 (𝟙 W)) ≫
      (tensorRightComp (scalarBoxL (X := X) s) g W).inv =
    (g ⊗ₘ 𝟙 W) ◁ (scalarBoxLTensorRight Y W s).hom ≫ (scalarBoxLNat (g ⊗ₘ 𝟙 W) s).inv ≫
      (scalarBoxLTensorRight X W s).inv ▷ (g ⊗ₘ 𝟙 W)

/-- **(c1)** (a proposition; the form the chase consumes): at the unit object, the centrality of the left scalar box at an endo-1-cell
`w : I ⟶ I` is the symmetry of `B(I, I)`: `w ◁ u_L ≫ γ_{w,s} = cL_w⁻¹ ≫ u_L ▷ w`, 2-cells `w ≫ [s]_L ⟶ s ≫ w`. Proof in words: unfold
`unitEndSymmetry` as stack/unstack (`unitEndSymmetry_eq_stack_comp_stack'_inv`: `γ_{s,w}` puts `s` into the first and `w` into the
second tensor slot behind `L•_I` and reads them off in the other order), compare with `cL_w = L_w⁻¹`, the interchange of `s ⊗ U` with
`U ⊗ w`, `L•_w⁻¹` (the same stacking, with `υ_I` between `L_I` and `R_I`): `cL_w = u_L ▷ w ≫ γ_{s,w} ≫ w ◁ u_L⁻¹`; then
`γ_{w,s} = γ_{s,w}⁻¹` (`unitEndSymmetry_symmetry_weak`). No braiding of `B` in the statement. -/
def ScalarBoxLNatSymmetry (s w : unitObj B ⟶ unitObj B) : Prop :=
  w ◁ (scalarBoxLUnit s).hom ≫ (β_ w s).hom = (scalarBoxLNat w s).inv ≫ (scalarBoxLUnit s).hom ▷ w

end MonoidalBicategory

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(c4)** (a proposition): `bigSqBoxSwap` is natural in the strand — for a 1-cell `g : X ⟶ Y` it intertwines the centrality of the
right box (`Cattrace.ScalarBox.scalarBoxNat g s`) with that of the left box (`scalarBoxLNat g s`). Proof in words: the modification
axiom of `u` at `g` (`braidUnitU_naturality g`) and of its mate `runitInv_iso_lunitInv_braidUnit`, and the pseudonaturality of the
braiding `b_{I,−}` at `(s, g)` read in its two orders. -/
def BigSqBoxSwapStrand {X Y : B} (g : X ⟶ Y) (s : unitObj B ⟶ unitObj B) : Prop :=
  (bigSqBoxSwap X s).hom ▷ g ≫ (scalarBoxLNat g s).hom = (Cattrace.ScalarBox.scalarBoxNat g s).hom ≫ g ◁ (bigSqBoxSwap Y s).hom

/-- **(c5)** (a proposition): at the unit object the swap intertwines the two unit cells, `u_R = ℓ_I ≫ u_L` (`Cattrace.ScalarBox.scalarBoxUnit`,
`scalarBoxLUnit`). Proved as `bigSqBoxSwap_unit` in `…Lower.SwapUnit`. -/
def BigSqBoxSwapUnit (s : unitObj B ⟶ unitObj B) : Prop :=
  (Cattrace.ScalarBox.scalarBoxUnit s).hom = (bigSqBoxSwap (unitObj B) s).hom ≫ (scalarBoxLUnit s).hom

end TwoDualizableData

end Cattrace

namespace Cattrace.ScalarBox

open Cattrace Cattrace.MonoidalBicategory Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `Cattrace.ScalarBox.scTail` written out with its associators. -/
theorem scTail_hom {S S' : B} (e : S' ⊗ S ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    (scTail e s).hom =
      (α_ (scalarBox (X := S) s ⊗ₘ 𝟙 S') (braid S S') e).inv ≫ (braidNat (scalarBox (X := S) s) (𝟙 S')).hom ▷ e ≫
        (α_ (braid S S') (𝟙 S' ⊗ₘ scalarBox (X := S) s) e).hom ≫
        braid S S' ◁ ((scalarBoxTensorLeft S' S s).hom ▷ e) ≫ braid S S' ◁ (scalarBoxNat e s).hom ≫
        braid S S' ◁ (e ◁ (scalarBoxUnit s).hom) ≫ (α_ (braid S S') e s).inv := by
  simp only [scTail, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, bicategoricalIsoComp]
  bicategory

end Cattrace.ScalarBox

namespace Cattrace

namespace ShadowEvents

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B} (d : ShadowEvents A)

/-- **(SWAP) from the five regions and (Ξ)**: the regions at the cells of the word `sh X = C ⊙ (X ⊗ U) ⊙ b ⊙ E` — (c1) at `sh X`;
(c2) at `(b, E)`, `(X ⊗ U, b ⊙ E)`, `(C, (X ⊗ U) ⊙ (b ⊙ E))`; (c3) at `X`; (c4) at `E`; (c5) — and (Ξ) at `(A, A')`. -/
theorem scalarSwapHeadEnd_of_regions (s : unitObj B ⟶ unitObj B) (X : A ⟶ A)
    (h1 : ScalarBoxLNatSymmetry s (d.sh X))
    (h2be : ScalarBoxLNatComp (braid A d.dual) d.ev s)
    (h2mk : ScalarBoxLNatComp (X ⊗ₘ 𝟙 d.dual) (braid A d.dual ≫ d.ev) s)
    (h2w : ScalarBoxLNatComp d.coev ((X ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) s)
    (h3 : ScalarBoxLNatTensorRight X d.dual s)
    (h4 : TwoDualizableData.BigSqBoxSwapStrand d.ev s)
    (h5 : TwoDualizableData.BigSqBoxSwapUnit s)
    (hΞ : TwoDualizableData.ScalarBoxCrossBraid A d.dual s) :
    ScalarSwapHeadEnd d s X := by
  have hbe : (scalarBoxLNat (braid A d.dual ≫ d.ev) s).hom =
      (α_ _ _ _).inv ≫ (scalarBoxLNat (braid A d.dual) s).hom ▷ d.ev ≫ (α_ _ _ _).hom ≫
        braid A d.dual ◁ (scalarBoxLNat d.ev s).hom ≫ (α_ _ _ _).inv := by
    have h := congrArg Iso.hom h2be
    simpa only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc] using h
  have hmk : (scalarBoxLNat ((X ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) s).inv =
      (α_ _ _ _).hom ≫ (X ⊗ₘ 𝟙 d.dual) ◁ (scalarBoxLNat (braid A d.dual ≫ d.ev) s).inv ≫ (α_ _ _ _).inv ≫
        (scalarBoxLNat (X ⊗ₘ 𝟙 d.dual) s).inv ▷ (braid A d.dual ≫ d.ev) ≫ (α_ _ _ _).hom := by
    have h := congrArg Iso.inv h2mk
    simpa only [Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc] using h
  have hw : (scalarBoxLNat (d.coev ≫ ((X ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) s).inv =
      (α_ _ _ _).hom ≫ d.coev ◁ (scalarBoxLNat ((X ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) s).inv ≫ (α_ _ _ _).inv ≫
        (scalarBoxLNat d.coev s).inv ▷ ((X ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) ≫ (α_ _ _ _).hom := by
    have h := congrArg Iso.inv h2w
    simpa only [Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc] using h
  have hTail := TwoDualizableData.scalarSwapTailExit_abs (braid A d.dual) d.ev hΞ h4 h5 hbe (Cattrace.ScalarBox.scTail_hom d.ev s)
  exact TwoDualizableData.scalarSwapHeadEnd_abs d.coev (X ⊗ₘ 𝟙 d.dual) (braid A d.dual ≫ d.ev)
    (tensorRightComp_inv_natural_right X (TwoDualizableData.bigSqBoxSwap A s).hom d.dual)
    (Iso.inv_hom_id _) h3 (Iso.inv_hom_id _) hTail (Iso.hom_inv_id _) h1 hw hmk
    (scBoxHeadLo_hom d s X) rfl (Cattrace.ScalarBox.scBoxEnd_hom d.coev d.ev s X)

end ShadowEvents

end Cattrace
