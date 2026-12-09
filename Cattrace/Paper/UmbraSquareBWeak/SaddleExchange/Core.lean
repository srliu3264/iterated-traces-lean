import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.GlueR
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CoreAbstract
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CoreZ
import Cattrace.Bicategory.Monoidal.ThreeBlockBraiding
import Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitForms
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region5t
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftBraidXiForm.RNuSplit
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Parts

/-!
# (CORE): the pure-braid core of the saddle exchange

One theorem, proved, no `sorry` (proved by SHEAF G4 hand SX, 2026-12-02):

`sxCore (A A' : B) : SXCore A A'`, that is, `sxCoreZeta A A' = sxCoreFrame A A'`.

(CORE) is the proposition `SXCore A A'` of `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Parts`, numbered N2 in this block:
two isomorphisms `b_{A′⊗A,A} ⊙ a•_{A,A′,A} ⊙ (b_{A,A′} ⊗ U_A) ≅ (b_{A′,A} ⊗ U_A) ⊙ a_{A,A′,A} ⊙ b_{A,A′⊗A}` agree (`b` the braiding, `a`, `a•` the
associator and its adjoint inverse, `U_A` the identity 1-cell, `ν` the syllepsis) — `sxCoreZeta`: `Cattrace.ZigzagBraided.zbTheta A' A A` on the first two
letters, the square of `b` at `(U_A, b_{A,A′})` inverted, `U_A ⊗ ν_{A′,A}`; `sxCoreFrame`: `ν_{A′⊗A,A}⁻¹` and the counit of `a` inverted
inserted, `Cattrace.ZigzagBraided.zbTheta A' A A` on the inserted crossing, `ν_{A,A′} ⊗ U_A`, the counit of `a`, the square of `b` at `(b_{A′,A}, U_A)`
inverted, `ν_{A⊗A′,A}`. Two 0-cells, no dualizable datum.

**The class.** The theorem binds `SymmetricMonoidalBicategoryWeak`, the class over which the proposition is typed.

**Proof.** `Cattrace.SXCoreAbstract.core_main` (any bicategory; `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CoreAbstract`)
at the cells `hexSVarFirst A' A A`, `Cattrace.ZigzagBraided.zbSyllepsisRight`, `Cattrace.ZigzagBraided.zbHexR A A' A`, three squares of the braiding (`braidNat`),
`sxSyllepsisLeft A A' A`, the syllepses `ν_{A′⊗A,A}`, `ν_{A⊗A′,A}`, the units and counits of the associator at `(A, A′, A)` and
`(A′, A, A)`, `hexRVar₁ A A' A` and `syllepsisHexSStrands A' A A`. Its eight hypotheses are discharged by:

* `h1` — the modification axiom of the syllepsis at `(b_{A′,A}, U_A)`: `syllepsis_isModif (braid A' A) (𝟙 A)`
  (`Cattrace.Bicategory.Monoidal.ThreeBlockBraiding`);
* `h2` — `braidNat_counit_paste_weak A (syllepsis A' A)` (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region5t`);
* `h3` — the symmetry axiom in counit form, `syllepsis_symmetry_counit_form_right A A' A`
  (`Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitForms`);
* `h5` — `syllepsis_hexS_counit_form_varFirst A' A A` (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftBraidXiForm.RNuSplit`), between
  two re-bracketings by the tactic `bicategory`;
* `h8` — `sxGlueR A A' A` (`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.GlueR`);
* the two zigzags — `assocUnit_assocCounit_right A A' A`, `assocCounit_inv_assocUnit_inv_left_id A' A A`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles`);
* `hZ` — `Cattrace.SXCoreAbstract.core_pairingExchange` (`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CoreZ`) at
  `whiskerRightEquivCounit (syllepsis A' A) A`, `whiskerLeftEquivCounit A' (syllepsis A A)`, the counit and the unit of the associator
  at `(A′, A, A)` and `syllepsisHexSStrands A' A A`, with `assocUnit_assocCounit_right A' A A`,
  `assocCounit_inv_assocUnit_inv_right A' A A` and `syllepsis_symmetry_counit_form A' A A`
  (`Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitForms`); the formula of the strands' pairing is `syllepsisHexSStrands` unfolded.

**Source.** No document states it; the proposition is typed in `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Parts`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(CORE)** (N2, proved): `sxCoreZeta A A' = sxCoreFrame A A'`. The abstract theorem
`Cattrace.SXCoreAbstract.core_main`; every hypothesis is discharged by a fact named in the module docstring, `h5` and
the strands' formula `hσ` bridged by the coherence of `B`. -/
theorem sxCore (A A' : B) : SXCore A A' :=
  SXCoreAbstract.core_main (hexSVarFirst A' A A) (Cattrace.ZigzagBraided.zbSyllepsisRight A' A A) (Cattrace.ZigzagBraided.zbHexR A A' A)
    (braidNat (𝟙 A) (braid A' A)) (braidNat (𝟙 A) (braid A A')) (braidNat (braid A' A) (𝟙 A))
    (sxSyllepsisLeft A A' A) (Cattrace.ZigzagBraided.zbSyllepsisRight A A' A) (syllepsis (A' ⊗ A) A) (syllepsis (A ⊗ A') A)
    (assocCounit A A' A) (assocUnit A A' A) (assocCounit A' A A) (assocUnit A' A A) (hexRVar₁ A A' A)
    (syllepsisHexSStrands A' A A)
    (syllepsis_isModif (braid A' A) (𝟙 A))
    (braidNat_counit_paste_weak A (syllepsis A' A))
    (syllepsis_symmetry_counit_form_right A A' A)
    (by
      have h := syllepsis_hexS_counit_form_varFirst A' A A
      calc _ = _ := by bicategory
        _ = _ := h
        _ = _ := by bicategory)
    (sxGlueR A A' A)
    (assocUnit_assocCounit_right A A' A)
    (assocCounit_inv_assocUnit_inv_left_id A' A A)
    (fun σt hσt =>
      SXCoreAbstract.core_pairingExchange (whiskerRightEquivCounit (syllepsis A' A) A) (assocCounit A' A A) (assocUnit A' A A)
        (whiskerLeftEquivCounit A' (syllepsis A A)) (syllepsisHexSStrands A' A A)
        (by
          simp only [syllepsisHexSStrands, compCounit₂, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
            whiskerLeftIso_hom]
          bicategory)
        (assocUnit_assocCounit_right A' A A) (assocCounit_inv_assocUnit_inv_right A' A A)
        (syllepsis_symmetry_counit_form A' A A) σt hσt)

end TwoDualizableData

end Cattrace
