import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.ThetaNatBox
import Cattrace.Bicategory.ComponentModificationConj
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.ThetaNat
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.ComponentModification
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# (ν-RIGHT-BOX): `ν_{X,Y} ⊗ U` is a modification in a box on the third strand, in interchange cells

One theorem, stated and proved here, no `sorry` (proved by SHEAF G4 hand SXC, 2026-12-02): `sxSyllepsisRightBox X Y f`. For a box
`f : Z ⟶ Z'` the cell `Cattrace.ZigzagBraided.zbSyllepsisRight X Y Z : (b_{X,Y} ⊗ U_Z) ⊙ (b_{Y,X} ⊗ U_Z) ≅ 𝟙`
(`Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic`; `b` the braiding, `ν` the syllepsis, `U` an identity 1-cell) satisfies the
modification axiom `IsModif` (`Cattrace.Bicategory.ComponentModification`) between the pasting
`compNat (blockInterchange (braid X Y) f) (blockInterchange (braid Y X) f)` of two interchange squares and the identity square
`idNat (𝟙 (X ⊗ Y) ⊗ₘ f)`. In words: to insert the pair `(b ⊗ U) ⊙ (b′ ⊗ U)` behind the box and pass the box through both letters is to
insert the pair in front of the box. It is a box lemma of the saddle exchange (SX), the proposition `SaddleExchange d M P` of the
statement module (`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeStatements`): a hypothesis of the proof of (CURL-BOX) in
`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CurlBox`.

## Proof

`sxThetaNat_syllepsisRight (𝟙 X) (𝟙 Y) f` (`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.ThetaNat`) is the
modification axiom of the cell at the box `(U_X ⊗ U_Y) ⊗ f`. `ComponentModificationConj.isModif_conj`
(`Cattrace.Bicategory.ComponentModificationConj`) carries it to the box `U_{X⊗Y} ⊗ f` through the unit constraint
`tensorIdLeft X Y f` of `⊗`: each square `whiskerNatRight (braidNat (𝟙 X) (𝟙 Y)) f` is the interchange square between two unit
constraints (`sxThetaNatBox_interchange`, `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.ThetaNatBox`, at `(X, Y)` and at
`(Y, X)`, pasted by `ComponentModificationConj.compNat_conj`), and the identity squares are conjugate (`ComponentModificationConj.idNat_conj`).

**The class.** The theorem binds `SymmetricMonoidalBicategoryWeak`. Landed cells: `blockInterchange`
(`Cattrace.Bicategory.Monoidal.ShadowRearrangement`); `tensorIdLeft`, `compNat` (`Cattrace.Bicategory.Monoidal.Struct`); `idNat`
(`Cattrace.Bicategory.ComponentModification`).

**Source.** No document states it; it is a helper of the proof of (CURL-BOX), the proposition `SXCurlBox d P M` of
`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CurlHub`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(ν-RIGHT-BOX)**: `ν_{X,Y} ⊗ U` is a modification in a box `f` on the third strand, the squares written as interchange
cells. -/
theorem sxSyllepsisRightBox (X Y : B) {Z Z' : B} (f : Z ⟶ Z') :
    IsModif (compNat (blockInterchange (braid X Y) f) (blockInterchange (braid Y X) f))
      (idNat (𝟙 (X ⊗ Y) ⊗ₘ f))
      (Cattrace.ZigzagBraided.zbSyllepsisRight X Y Z').hom (Cattrace.ZigzagBraided.zbSyllepsisRight X Y Z).hom :=
  ComponentModificationConj.isModif_conj (tensorIdLeft X Y f) (tensorIdLeft X Y f)
    (ComponentModificationConj.compNat_conj (tensorIdLeft X Y f) (tensorIdLeft Y X f) (tensorIdLeft X Y f)
      (sxThetaNatBox_interchange X Y f) (sxThetaNatBox_interchange Y X f))
    (ComponentModificationConj.idNat_conj (tensorIdLeft X Y f))
    (sxThetaNat_syllepsisRight (𝟙 X) (𝟙 Y) f)

end TwoDualizableData

end Cattrace
