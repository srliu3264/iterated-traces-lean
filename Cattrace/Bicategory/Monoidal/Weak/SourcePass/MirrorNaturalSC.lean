import Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNaturalLetters
import Cattrace.Bicategory.Monoidal.Weak.SourcePass.Cells
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22ANat
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.ComponentModification

/-!
# The source cells of the mirror route of the source pass are natural in the second source

Two theorems, proved, no `sorry` (proved by SHEAF G2 hand sg for G4, 2026-12-02; the text is generated, by the script
`lean/.sandbox/G2/swaps_residue_sg/g4loan_uc/gen_sc.py`):

* `BraidedMonoidalBicategory.sourcePassSourceCellsNatural (c : I ⟶ R' ⊗ A) (c' : I ⟶ Z) : SourcePassSourceCellsNatural c c'`;
* `SourcePassMirrorNaturalAbstract.sourceCells_abs` — its pasting over an ARBITRARY bicategory, one letter per 1-cell and per cell.

**The statement.** The proposition is that of `Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNaturalLetters`,
unchanged: the modification axiom `IsModif` (`Cattrace.Bicategory.ComponentModification`) of the cell `sourcePassSourceCells c –`
(`Cattrace.Bicategory.Monoidal.Weak.SourcePass.Cells`) along the second source `c' : I ⟶ Z`. `sourcePassSourceCells c c'` is
the isomorphism from `c ⊙ (U_{R'} ⊗ R•_A) ⊙ (U_{R'} ⊗ (U_A ⊗ c'))` to `R•_I ⊙ (c ⊗ c') ⊙ a_{R',A,Z}` pasted from four cells:

1. `runitInvTensor R' A : U_{R'} ⊗ R•_A ≅ R•_{R'⊗A} ⊙ a_{R',A,I}` (`Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper`);
2. the pseudonaturality cell of `R•` at `c`, `DualPair.runitInvNat c : R•_I ⊙ (c ⊗ U_I) ≅ c ⊙ R•_{R'⊗A}`, inverted
   (`Cattrace.Bicategory.Monoidal.DualPairHomEquiv`);
3. the pseudonaturality cell of the associator at `(U_{R'}, U_A, c')`, `assocNat (𝟙 R') (𝟙 A) c'`, inverted, followed by the unit
   constraint `tensorIdLeft R' A c' : (U_{R'} ⊗ U_A) ⊗ c' ≅ U_{R'⊗A} ⊗ c'` (both `Cattrace.Bicategory.Monoidal.Struct`);
4. the merge `blockUnitMerge c c' : (c ⊗ U_I) ⊙ (U_{R'⊗A} ⊗ c') ≅ c ⊗ c'` (`Cattrace.Bicategory.Monoidal.ShadowRearrangement`).

The statement: this cell at `c'`, followed by the square of its target word (`sourcePassNatSqPre c c'` — the fourth cell and the
unit constraint of the third, inverted — then the pseudonaturality cell of the associator at `(U_{R'}, U_A, c')`), equals the square of
its source word (the constant letter `c`, then `sourcePassNatSqMid R' A c'`, which inserts the identity letter `U_{R'} ⊗ (U_A ⊗ U_I)`),
followed by the cell at `𝟙 I` whiskered by `U_{R'} ⊗ (U_A ⊗ c')`. It is one of the four blocks of `sourcePassMirrorNatural`
(`Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNatural`).

**The class.** `sourcePassSourceCellsNatural` binds `SymmetricMonoidalBicategoryWeak`, the class of the statement module;
`sourceCells_abs` is over an arbitrary bicategory, Mathlib only. The proof uses the monoidal structure only: no braiding, no syllepsis,
and of the unit object nothing beyond the unit axioms of the pseudofunctor `⊗` and of the pseudonatural associator. The landed fact
used is stated over `MonoidalBicategoryStruct`.

**Proof.** Both sides equal the first cell followed by the second, whiskered by `U_{R'} ⊗ (U_A ⊗ c')`.

* Left side: the square of the target word is the fourth cell, the unit constraint and the cell of the associator read backwards, so
  three inverse pairs cancel.
* Right side: two unit facts at the identity letter. With `ι = ⊗.mapId (R' ⊗ A, I)`: the landed `assocNat_id_id_id_hom R' A I`
  (`Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22ANat`) — the cell of the associator at three identities is
  `tensorIdLeft R' A (𝟙 I)`, `ι`, two unitors and the inverse of `sourcePassIdLetter₂ R' A` (by definition `tensorIdRight (𝟙 R') A I`
  followed by `⊗.mapId (R', A ⊗ I)`); and `blockUnitMerge c (𝟙 I)` is `(c ⊗ U_I) ◁ ι` followed by the right unitor — proved in place
  from the unit axiom of the pseudofunctor `⊗` at `(c, U_I)` (Mathlib's `Pseudofunctor.map₂_right_unitor`) and `unitors_equal`. The
  second fact replaces the fourth cell by `ι`; an inverse pair of `sourcePassIdLetter₂ R' A` is inserted behind it, and the first
  fact, read backwards, folds `tensorIdLeft R' A (𝟙 I)`, `ι` and the inverse of the identity letter into the cell of the associator,
  which cancels its inverse; the remaining `sourcePassIdLetter₂ R' A` cancels the insertion of the identity letter by the square of
  the source word, once that insertion has passed the first two cells by interchange.
* The pasting `sourceCells_abs` carries this out on letters: `U = U_{R'} ⊗ R•_A`, `H = U_{R'} ⊗ (U_A ⊗ c')`, `H0` the same at `U_I`,
  `Rr = R•_{R'⊗A}`, `aI = a_{R',A,I}`, `aZ = a_{R',A,Z}`, `Ri = R•_I`, `cI = c ⊗ U_I`, `cc = c ⊗ c'`, `K = (U_{R'} ⊗ U_A) ⊗ c'`,
  `K1 = U_{R'⊗A} ⊗ c'`, `K0`, `K10` the same at `U_I`; `m2`, `m3`, `th`, `tl`, `bu` the cells 1 to 4 in this order (`th` the cell of the
  associator, `tl` the unit constraint), `th0`, `tl0`, `bu0` the same at `𝟙 I`, `id2 = sourcePassIdLetter₂ R' A`, `j = ι`. Hypotheses,
  each an equation of two flat chains joined by `⊗≫`: `hθ` — `th0` is `tl0`, `j`, `id2⁻¹`; `hb` — `bu0` is `j`. Every step is a
  regrouping by the tactic `bicategory` followed by one rewriting: a hypothesis, an interchange (`whisker_exchange`), or
  `Iso.hom_inv_id` / `Iso.inv_hom_id` to cancel or to insert an inverse pair.

The theorem unfolds the proposition (`IsModif`, `compNat`, `idNat`, `sourcePassNatSqMid`, `sourcePassNatSqPre`,
`sourcePassSourceCells`) and applies the pasting between two regroupings by `bicategory`.

**Source.** No document states it; it is a block of the proof of `sourcePassMirrorNatural`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace SourcePassMirrorNaturalAbstract

/-- **The source cells on abstract letters** (any bicategory): `m2 ; m3⁻¹ ; th⁻¹ ; tl ; bu` followed by the square of the target
word (`bu⁻¹ ; tl⁻¹ ; th`) is the insertion of the identity letter `H0` (by `id2⁻¹`) followed by the same cells at the identity letters
(`m2 ; m3⁻¹ ; th0⁻¹ ; tl0 ; bu0`) — both are `m2 ; m3⁻¹`. Hypotheses: `hθ` the unit axiom of the square `th0` (its value through the unit
constraints `tl0`, `j`, `id2`), `hb` the unit axiom of the merge `bu0` (its value through `j`). Proof: on the left three inverse pairs
cancel; on the right `hb`, the pair `id2⁻¹ ; id2` inserted, `hθ`, `th0⁻¹ ; th0` cancels, `id2⁻¹` passes `m2` and `m3⁻¹` and cancels. -/
theorem sourceCells_abs {C : Type u} [Bicategory.{w, v} C] {i ii ra w v wz vz : C} {c : i ⟶ ra} {U : ra ⟶ w} {H : w ⟶ wz} {H0 : w ⟶ w} {Rr : ra ⟶ v}
    {aI : v ⟶ w} {aZ : vz ⟶ wz} {Ri : i ⟶ ii} {cI : ii ⟶ v} {cc : ii ⟶ vz} {K K1 : v ⟶ vz} {K0 K10 : v ⟶ v}
    {m2 : U ≅ Rr ≫ aI} {m3 : Ri ≫ cI ≅ c ≫ Rr} {th : K ≫ aZ ≅ aI ≫ H} {th0 : K0 ≫ aI ≅ aI ≫ H0} {tl : K ≅ K1} {tl0 : K0 ≅ K10}
    {bu : cI ≫ K1 ≅ cc} {bu0 : cI ≫ K10 ≅ cI} {id2 : H0 ≅ 𝟙 w} {j : K10 ≅ 𝟙 v}
    (hθ : 𝟙 (K0 ≫ aI) ⊗≫ th0.hom ⊗≫ 𝟙 (aI ≫ H0) = 𝟙 (K0 ≫ aI) ⊗≫ tl0.hom ▷ aI ⊗≫ j.hom ▷ aI ⊗≫ aI ◁ id2.inv ⊗≫ 𝟙 (aI ≫ H0))
    (hb : 𝟙 (cI ≫ K10) ⊗≫ bu0.hom ⊗≫ 𝟙 (cI) = 𝟙 (cI ≫ K10) ⊗≫ cI ◁ j.hom ⊗≫ 𝟙 (cI)) :
    𝟙 (c ≫ U ≫ H) ⊗≫ c ◁ (m2.hom ▷ H) ⊗≫ m3.inv ▷ (aI ≫ H) ⊗≫ (Ri ≫ cI) ◁ th.inv ⊗≫ (Ri ≫ cI) ◁ (tl.hom ▷ aZ) ⊗≫ Ri ◁ (bu.hom ▷ aZ) ⊗≫ Ri ◁
          (bu.inv ▷ aZ) ⊗≫ (Ri ≫ cI) ◁ (tl.inv ▷ aZ) ⊗≫ (Ri ≫ cI) ◁ th.hom ⊗≫ 𝟙 (Ri ≫ cI ≫ aI ≫ H) =
      𝟙 (c ≫ U ≫ H) ⊗≫ (c ≫ U) ◁ (id2.inv ▷ H) ⊗≫ c ◁ (m2.hom ▷ (H0 ≫ H)) ⊗≫ m3.inv ▷ (aI ≫ H0 ≫ H) ⊗≫ (Ri ≫ cI) ◁ (th0.inv ▷ H) ⊗≫ (Ri ≫ cI) ◁
            (tl0.hom ▷ (aI ≫ H)) ⊗≫ Ri ◁ (bu0.hom ▷ (aI ≫ H)) ⊗≫ 𝟙 (Ri ≫ cI ≫ aI ≫ H) := by
  have hL : 𝟙 (c ≫ U ≫ H) ⊗≫ c ◁ (m2.hom ▷ H) ⊗≫ m3.inv ▷ (aI ≫ H) ⊗≫ (Ri ≫ cI) ◁ th.inv ⊗≫ (Ri ≫ cI) ◁ (tl.hom ▷ aZ) ⊗≫ Ri ◁ (bu.hom ▷ aZ) ⊗≫ Ri ◁
        (bu.inv ▷ aZ) ⊗≫ (Ri ≫ cI) ◁ (tl.inv ▷ aZ) ⊗≫ (Ri ≫ cI) ◁ th.hom ⊗≫ 𝟙 (Ri ≫ cI ≫ aI ≫ H) =
      𝟙 (c ≫ U ≫ H) ⊗≫ c ◁ (m2.hom ▷ H) ⊗≫ m3.inv ▷ (aI ≫ H) ⊗≫ 𝟙 (Ri ≫ cI ≫ aI ≫ H) := by
    calc 𝟙 (c ≫ U ≫ H) ⊗≫ c ◁ (m2.hom ▷ H) ⊗≫ m3.inv ▷ (aI ≫ H) ⊗≫ (Ri ≫ cI) ◁ th.inv ⊗≫ (Ri ≫ cI) ◁ (tl.hom ▷ aZ) ⊗≫ Ri ◁ (bu.hom ▷ aZ) ⊗≫ Ri ◁
          (bu.inv ▷ aZ) ⊗≫ (Ri ≫ cI) ◁ (tl.inv ▷ aZ) ⊗≫ (Ri ≫ cI) ◁ th.hom ⊗≫ 𝟙 (Ri ≫ cI ≫ aI ≫ H)
        = 𝟙 (c ≫ U ≫ H) ⊗≫ c ◁ (m2.hom ▷ H) ⊗≫ m3.inv ▷ (aI ≫ H) ⊗≫ (Ri ≫ cI) ◁ th.inv ⊗≫ (Ri ≫ cI) ◁ (tl.hom ▷ aZ) ⊗≫ Ri ◁ (bu.hom ▷ aZ) ⊗≫ Ri ◁
              (bu.inv ▷ aZ) ⊗≫ (Ri ≫ cI) ◁ (tl.inv ▷ aZ) ⊗≫ (Ri ≫ cI) ◁ th.hom ⊗≫ 𝟙 (Ri ≫ cI ≫ aI ≫ H) := rfl
      _ = 𝟙 (c ≫ U ≫ H) ⊗≫ c ◁ (m2.hom ▷ H) ⊗≫ m3.inv ▷ (aI ≫ H) ⊗≫ (Ri ≫ cI) ◁ th.inv ⊗≫ (Ri ≫ cI) ◁ (tl.hom ▷ aZ) ⊗≫ (Ri ◁ ((bu.hom ≫ bu.inv) ▷ aZ))
            ⊗≫ (Ri ≫ cI) ◁ (tl.inv ▷ aZ) ⊗≫ (Ri ≫ cI) ◁ th.hom ⊗≫ 𝟙 (Ri ≫ cI ≫ aI ≫ H) := by bicategory
      _ = 𝟙 (c ≫ U ≫ H) ⊗≫ c ◁ (m2.hom ▷ H) ⊗≫ m3.inv ▷ (aI ≫ H) ⊗≫ (Ri ≫ cI) ◁ th.inv ⊗≫ (Ri ≫ cI) ◁ (tl.hom ▷ aZ) ⊗≫ (Ri ◁ (𝟙 (cI ≫ K1) ▷ aZ))
            ⊗≫ (Ri ≫ cI) ◁ (tl.inv ▷ aZ) ⊗≫ (Ri ≫ cI) ◁ th.hom ⊗≫ 𝟙 (Ri ≫ cI ≫ aI ≫ H) := by rw [Iso.hom_inv_id]
      _ = 𝟙 (c ≫ U ≫ H) ⊗≫ c ◁ (m2.hom ▷ H) ⊗≫ m3.inv ▷ (aI ≫ H) ⊗≫ (Ri ≫ cI) ◁ th.inv ⊗≫ ((Ri ≫ cI) ◁ ((tl.hom ≫ tl.inv) ▷ aZ)) ⊗≫ (Ri ≫ cI) ◁ th.hom
            ⊗≫ 𝟙 (Ri ≫ cI ≫ aI ≫ H) := by bicategory
      _ = 𝟙 (c ≫ U ≫ H) ⊗≫ c ◁ (m2.hom ▷ H) ⊗≫ m3.inv ▷ (aI ≫ H) ⊗≫ (Ri ≫ cI) ◁ th.inv ⊗≫ ((Ri ≫ cI) ◁ (𝟙 (K) ▷ aZ)) ⊗≫ (Ri ≫ cI) ◁ th.hom ⊗≫ 𝟙
            (Ri ≫ cI ≫ aI ≫ H) := by rw [Iso.hom_inv_id]
      _ = 𝟙 (c ≫ U ≫ H) ⊗≫ c ◁ (m2.hom ▷ H) ⊗≫ m3.inv ▷ (aI ≫ H) ⊗≫ ((Ri ≫ cI) ◁ (th.inv ≫ th.hom)) ⊗≫ 𝟙 (Ri ≫ cI ≫ aI ≫ H) := by bicategory
      _ = 𝟙 (c ≫ U ≫ H) ⊗≫ c ◁ (m2.hom ▷ H) ⊗≫ m3.inv ▷ (aI ≫ H) ⊗≫ ((Ri ≫ cI) ◁ 𝟙 (aI ≫ H)) ⊗≫ 𝟙 (Ri ≫ cI ≫ aI ≫ H) := by rw [Iso.inv_hom_id]
      _ = 𝟙 (c ≫ U ≫ H) ⊗≫ c ◁ (m2.hom ▷ H) ⊗≫ m3.inv ▷ (aI ≫ H) ⊗≫ 𝟙 (Ri ≫ cI ≫ aI ≫ H) := by bicategory
  have hR : 𝟙 (c ≫ U ≫ H) ⊗≫ (c ≫ U) ◁ (id2.inv ▷ H) ⊗≫ c ◁ (m2.hom ▷ (H0 ≫ H)) ⊗≫ m3.inv ▷ (aI ≫ H0 ≫ H) ⊗≫ (Ri ≫ cI) ◁ (th0.inv ▷ H) ⊗≫ (Ri ≫ cI) ◁
        (tl0.hom ▷ (aI ≫ H)) ⊗≫ Ri ◁ (bu0.hom ▷ (aI ≫ H)) ⊗≫ 𝟙 (Ri ≫ cI ≫ aI ≫ H) =
      𝟙 (c ≫ U ≫ H) ⊗≫ c ◁ (m2.hom ▷ H) ⊗≫ m3.inv ▷ (aI ≫ H) ⊗≫ 𝟙 (Ri ≫ cI ≫ aI ≫ H) := by
    calc 𝟙 (c ≫ U ≫ H) ⊗≫ (c ≫ U) ◁ (id2.inv ▷ H) ⊗≫ c ◁ (m2.hom ▷ (H0 ≫ H)) ⊗≫ m3.inv ▷ (aI ≫ H0 ≫ H) ⊗≫ (Ri ≫ cI) ◁ (th0.inv ▷ H) ⊗≫ (Ri ≫ cI) ◁
          (tl0.hom ▷ (aI ≫ H)) ⊗≫ Ri ◁ (bu0.hom ▷ (aI ≫ H)) ⊗≫ 𝟙 (Ri ≫ cI ≫ aI ≫ H)
        = 𝟙 (c ≫ U ≫ H) ⊗≫ (c ≫ U) ◁ (id2.inv ▷ H) ⊗≫ c ◁ (m2.hom ▷ (H0 ≫ H)) ⊗≫ m3.inv ▷ (aI ≫ H0 ≫ H) ⊗≫ (Ri ≫ cI) ◁ (th0.inv ▷ H) ⊗≫ (Ri ≫ cI) ◁
              (tl0.hom ▷ (aI ≫ H)) ⊗≫ Ri ◁ (bu0.hom ▷ (aI ≫ H)) ⊗≫ 𝟙 (Ri ≫ cI ≫ aI ≫ H) := rfl
      _ = 𝟙 (c ≫ U ≫ H) ⊗≫ (c ≫ U) ◁ (id2.inv ▷ H) ⊗≫ c ◁ (m2.hom ▷ (H0 ≫ H)) ⊗≫ m3.inv ▷ (aI ≫ H0 ≫ H) ⊗≫ (Ri ≫ cI) ◁ (th0.inv ▷ H) ⊗≫ (Ri ≫ cI) ◁
            (tl0.hom ▷ (aI ≫ H)) ⊗≫ (Ri ◁ ((𝟙 (cI ≫ K10) ⊗≫ bu0.hom ⊗≫ 𝟙 (cI)) ▷ (aI ≫ H))) ⊗≫ 𝟙 (Ri ≫ cI ≫ aI ≫ H) := by bicategory
      _ = 𝟙 (c ≫ U ≫ H) ⊗≫ (c ≫ U) ◁ (id2.inv ▷ H) ⊗≫ c ◁ (m2.hom ▷ (H0 ≫ H)) ⊗≫ m3.inv ▷ (aI ≫ H0 ≫ H) ⊗≫ (Ri ≫ cI) ◁ (th0.inv ▷ H) ⊗≫ (Ri ≫ cI) ◁
            (tl0.hom ▷ (aI ≫ H)) ⊗≫ (Ri ◁ ((𝟙 (cI ≫ K10) ⊗≫ cI ◁ j.hom ⊗≫ 𝟙 (cI)) ▷ (aI ≫ H))) ⊗≫ 𝟙 (Ri ≫ cI ≫ aI ≫ H) := by rw [hb]
      _ = 𝟙 (c ≫ U ≫ H) ⊗≫ (c ≫ U) ◁ (id2.inv ▷ H) ⊗≫ c ◁ (m2.hom ▷ (H0 ≫ H)) ⊗≫ m3.inv ▷ (aI ≫ H0 ≫ H) ⊗≫ (Ri ≫ cI) ◁ (th0.inv ▷ H) ⊗≫ (Ri ≫ cI) ◁
            (tl0.hom ▷ (aI ≫ H)) ⊗≫ (Ri ≫ cI) ◁ (j.hom ▷ (aI ≫ H)) ⊗≫ ((Ri ≫ cI ≫ aI) ◁ (𝟙 (𝟙 w) ▷ H)) ⊗≫ 𝟙 (Ri ≫ cI ≫ aI ≫ H) := by bicategory
      _ = 𝟙 (c ≫ U ≫ H) ⊗≫ (c ≫ U) ◁ (id2.inv ▷ H) ⊗≫ c ◁ (m2.hom ▷ (H0 ≫ H)) ⊗≫ m3.inv ▷ (aI ≫ H0 ≫ H) ⊗≫ (Ri ≫ cI) ◁ (th0.inv ▷ H) ⊗≫ (Ri ≫ cI) ◁
            (tl0.hom ▷ (aI ≫ H)) ⊗≫ (Ri ≫ cI) ◁ (j.hom ▷ (aI ≫ H)) ⊗≫ ((Ri ≫ cI ≫ aI) ◁ ((id2.inv ≫ id2.hom) ▷ H)) ⊗≫ 𝟙 (Ri ≫ cI ≫ aI ≫ H) := by rw [Iso.inv_hom_id]
      _ = 𝟙 (c ≫ U ≫ H) ⊗≫ (c ≫ U) ◁ (id2.inv ▷ H) ⊗≫ c ◁ (m2.hom ▷ (H0 ≫ H)) ⊗≫ m3.inv ▷ (aI ≫ H0 ≫ H) ⊗≫ (Ri ≫ cI) ◁ (th0.inv ▷ H) ⊗≫ ((Ri ≫ cI) ◁
            ((𝟙 (K0 ≫ aI) ⊗≫ tl0.hom ▷ aI ⊗≫ j.hom ▷ aI ⊗≫ aI ◁ id2.inv ⊗≫ 𝟙 (aI ≫ H0)) ▷ H)) ⊗≫ (Ri ≫ cI ≫ aI) ◁ (id2.hom ▷ H) ⊗≫ 𝟙 (Ri ≫ cI ≫ aI
            ≫ H) := by bicategory
      _ = 𝟙 (c ≫ U ≫ H) ⊗≫ (c ≫ U) ◁ (id2.inv ▷ H) ⊗≫ c ◁ (m2.hom ▷ (H0 ≫ H)) ⊗≫ m3.inv ▷ (aI ≫ H0 ≫ H) ⊗≫ (Ri ≫ cI) ◁ (th0.inv ▷ H) ⊗≫ ((Ri ≫ cI) ◁
            ((𝟙 (K0 ≫ aI) ⊗≫ th0.hom ⊗≫ 𝟙 (aI ≫ H0)) ▷ H)) ⊗≫ (Ri ≫ cI ≫ aI) ◁ (id2.hom ▷ H) ⊗≫ 𝟙 (Ri ≫ cI ≫ aI ≫ H) := by rw [← hθ]
      _ = 𝟙 (c ≫ U ≫ H) ⊗≫ (c ≫ U) ◁ (id2.inv ▷ H) ⊗≫ c ◁ (m2.hom ▷ (H0 ≫ H)) ⊗≫ m3.inv ▷ (aI ≫ H0 ≫ H) ⊗≫ ((Ri ≫ cI) ◁ ((th0.inv ≫ th0.hom) ▷ H))
            ⊗≫ (Ri ≫ cI ≫ aI) ◁ (id2.hom ▷ H) ⊗≫ 𝟙 (Ri ≫ cI ≫ aI ≫ H) := by bicategory
      _ = 𝟙 (c ≫ U ≫ H) ⊗≫ (c ≫ U) ◁ (id2.inv ▷ H) ⊗≫ c ◁ (m2.hom ▷ (H0 ≫ H)) ⊗≫ m3.inv ▷ (aI ≫ H0 ≫ H) ⊗≫ ((Ri ≫ cI) ◁ (𝟙 (aI ≫ H0) ▷ H)) ⊗≫ (Ri
            ≫ cI ≫ aI) ◁ (id2.hom ▷ H) ⊗≫ 𝟙 (Ri ≫ cI ≫ aI ≫ H) := by rw [Iso.inv_hom_id]
      _ = 𝟙 (c ≫ U ≫ H) ⊗≫ (c ◁ (((U) ◁ (id2.inv) ≫ (m2.hom) ▷ (H0)) ▷ H)) ⊗≫ m3.inv ▷ (aI ≫ H0 ≫ H) ⊗≫ (Ri ≫ cI ≫ aI) ◁ (id2.hom ▷ H) ⊗≫ 𝟙 (Ri ≫ cI
            ≫ aI ≫ H) := by bicategory
      _ = 𝟙 (c ≫ U ≫ H) ⊗≫ (c ◁ (((m2.hom) ▷ (𝟙 w) ≫ (Rr ≫ aI) ◁ (id2.inv)) ▷ H)) ⊗≫ m3.inv ▷ (aI ≫ H0 ≫ H) ⊗≫ (Ri ≫ cI ≫ aI) ◁ (id2.hom ▷ H) ⊗≫ 𝟙
            (Ri ≫ cI ≫ aI ≫ H) := by rw [whisker_exchange]
      _ = 𝟙 (c ≫ U ≫ H) ⊗≫ c ◁ (m2.hom ▷ H) ⊗≫ (((((c ≫ Rr) ≫ aI) ◁ (id2.inv) ≫ (m3.inv ▷ aI) ▷ (H0)) ▷ H)) ⊗≫ (Ri ≫ cI ≫ aI) ◁ (id2.hom ▷ H) ⊗≫ 𝟙
            (Ri ≫ cI ≫ aI ≫ H) := by bicategory
      _ = 𝟙 (c ≫ U ≫ H) ⊗≫ c ◁ (m2.hom ▷ H) ⊗≫ ((((m3.inv ▷ aI) ▷ (𝟙 w) ≫ ((Ri ≫ cI) ≫ aI) ◁ (id2.inv)) ▷ H)) ⊗≫ (Ri ≫ cI ≫ aI) ◁ (id2.hom ▷ H) ⊗≫ 𝟙
            (Ri ≫ cI ≫ aI ≫ H) := by rw [whisker_exchange]
      _ = 𝟙 (c ≫ U ≫ H) ⊗≫ c ◁ (m2.hom ▷ H) ⊗≫ m3.inv ▷ (aI ≫ H) ⊗≫ ((Ri ≫ cI ≫ aI) ◁ ((id2.inv ≫ id2.hom) ▷ H)) ⊗≫ 𝟙 (Ri ≫ cI ≫ aI ≫ H) := by bicategory
      _ = 𝟙 (c ≫ U ≫ H) ⊗≫ c ◁ (m2.hom ▷ H) ⊗≫ m3.inv ▷ (aI ≫ H) ⊗≫ ((Ri ≫ cI ≫ aI) ◁ (𝟙 (𝟙 w) ▷ H)) ⊗≫ 𝟙 (Ri ≫ cI ≫ aI ≫ H) := by rw [Iso.inv_hom_id]
      _ = 𝟙 (c ≫ U ≫ H) ⊗≫ c ◁ (m2.hom ▷ H) ⊗≫ m3.inv ▷ (aI ≫ H) ⊗≫ 𝟙 (Ri ≫ cI ≫ aI ≫ H) := by bicategory
  exact hL.trans hR.symm

end SourcePassMirrorNaturalAbstract

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R' A Z : B}
  (c : unitObj B ⟶ R' ⊗ A) (c' : unitObj B ⟶ Z)

/-- **The source cells of the mirror route are natural in the second source**: `SourcePassSourceCellsNatural c c'` holds —
`sourcePassSourceCells c c'` satisfies the modification axiom against `sourcePassSourceCells c (𝟙 I)` between the squares
`(idNat c).symm ; sourcePassNatSqMid` of its source word and `sourcePassNatSqPre ; assocNat (𝟙 R') (𝟙 A) c'` of its target word (right
vertical `U_{R'} ⊗ (U_A ⊗ c')`). Proof: the merge `blockUnitMerge c c'` and the cell of `a` with `tensorIdLeft R' A c'` cancel against
`sourcePassNatSqPre` and the square of `a`, so the left side is `runitInvTensor R' A` followed by `DualPair.runitInvNat c` inverted;
on the right side the cell of `a` and the merge at the identity letter are unit constraints — the landed
`assocNat_id_id_id_hom R' A I` (the cell of `a` at three identities through `tensorIdLeft`, the unit constraint of `⊗` at
`(R' ⊗ A, I)` and `sourcePassIdLetter₂`) and the unit axiom of `⊗` at `(c, U_I)` for `blockUnitMerge c (𝟙 I)`
(`Pseudofunctor.map₂_right_unitor`, `unitors_equal`) — which remove the inserted identity letter; the abstract lemma
`sourceCells_abs`. No hypothesis is needed and no braiding is used. -/
theorem sourcePassSourceCellsNatural : SourcePassSourceCellsNatural c c' := by
  have hθ : (assocNat (𝟙 R') (𝟙 A) (𝟙 (unitObj B))).hom =
      ((tensorIdLeft R' A (𝟙 (unitObj B))).hom ≫ ((tensorFun B).mapId (R' ⊗ A, unitObj B)).hom) ▷ assoc R' A (unitObj B) ≫ (λ_ (assoc R' A
            (unitObj B))).hom ≫
        (ρ_ (assoc R' A (unitObj B))).inv ≫ assoc R' A (unitObj B) ◁ (sourcePassIdLetter₂ R' A).inv :=
    assocNat_id_id_id_hom R' A (unitObj B)
  have hb : (blockUnitMerge c (𝟙 (unitObj B))).hom = (c ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorFun B).mapId (R' ⊗ A, unitObj B)).hom ≫ (ρ_ (c ⊗ₘ 𝟙 (unitObj B))).hom := by
    have h : (tensorFun B).map₂ ((ρ_ c).hom ×ₘ (ρ_ (𝟙 (unitObj B))).hom) =
        ((tensorFun B).mapComp (c ×ₘ 𝟙 (unitObj B)) (𝟙 (R' ⊗ A) ×ₘ 𝟙 (unitObj B))).hom ≫
          (c ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorFun B).mapId (R' ⊗ A, unitObj B)).hom ≫ (ρ_ (c ⊗ₘ 𝟙 (unitObj B))).hom :=
      (tensorFun B).map₂_right_unitor (c ×ₘ 𝟙 (unitObj B))
    simp only [blockUnitMerge, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
    rw [unitors_equal, h]
    simp
  have hfl := SourcePassMirrorNaturalAbstract.sourceCells_abs (m2 := (runitInvTensor R' A)) (m3 := (DualPair.runitInvNat c)) (th := (assocNat (𝟙 R')
        (𝟙 A) c')) (th0 := (assocNat (𝟙 R') (𝟙 A) (𝟙 (unitObj B)))) (tl := (tensorIdLeft R' A c')) (tl0 := (tensorIdLeft R' A (𝟙 (unitObj B))))
        (bu := (blockUnitMerge c c')) (bu0 := (blockUnitMerge c (𝟙 (unitObj B)))) (id2 := (sourcePassIdLetter₂ R' A)) (j := ((tensorFun B).mapId
        (R' ⊗ A, unitObj B)))
    (Eq.trans (by bicategory) (Eq.trans hθ (by bicategory)))
    (Eq.trans (by bicategory) (Eq.trans hb (by bicategory)))
  unfold SourcePassSourceCellsNatural IsModif
  simp only [compNat_hom, idNat, sourcePassNatSqMid, sourcePassNatSqPre, sourcePassSourceCells, bicategoricalIsoComp, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  exact Eq.trans (by bicategory)
    (Eq.trans (congrArg (fun (t : c ≫ (𝟙 R' ⊗ₘ runitInv A) ≫ (𝟙 R' ⊗ₘ (𝟙 A ⊗ₘ c')) ⟶ (runitInv (unitObj B)) ≫ (c ⊗ₘ 𝟙 (unitObj B)) ≫ (assoc R' A
          (unitObj B)) ≫ (𝟙 R' ⊗ₘ (𝟙 A ⊗ₘ c'))) =>
      𝟙 (𝟙 (unitObj B) ≫ (c ≫ (𝟙 R' ⊗ₘ runitInv A) ≫ (𝟙 R' ⊗ₘ (𝟙 A ⊗ₘ c')))) ⊗≫ t ⊗≫ 𝟙 (((runitInv (unitObj B) ≫ (c ⊗ₘ 𝟙 (unitObj B))) ≫ assoc R' A
            (unitObj B)) ≫ (𝟙 R' ⊗ₘ (𝟙 A ⊗ₘ c')))) hfl) (by bicategory))

end BraidedMonoidalBicategory

end Cattrace
