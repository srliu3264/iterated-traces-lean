import Cattrace.Bicategory.Monoidal.Weak.SourcePass.Reduction
import Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNaturalLetters
import Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNaturalAssembly
import Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNaturalBack
import Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNaturalSC
import Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNaturalAbsorb
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The mirror route of the source pass is natural in the second source

One theorem, proved, no `sorry` (proved by SHEAF G2 hands fc and sg for G4, 2026-12-02):

`sourcePassMirrorNatural : SourcePassMirrorNatural c c'`.

The proposition is that of its statement module, unchanged (`Cattrace.Bicategory.Monoidal.Weak.SourcePass.Reduction`),
the first of the four statements by which that module reduces the source pass of the head square to its event-free unit core: for
arbitrary sources `c : I ⟶ R' ⊗ A`, `c' : I ⟶ Z`, the mirror route `sourcePassMirror c c'`
(`Cattrace.Bicategory.Monoidal.Weak.SourcePass.Cells`) equals the frame `sourcePassFrameP₁ c c'`, then the mirror route at
`(c, 𝟙 I)` whiskered by the box `(c' ⊗ U_A) ⊗ U_{R'}`, then the frame `sourcePassFrameQ₁ c c'` inverted. No unit content, no syllepsis,
no duality 2-cell.

**The class.** The theorem binds `SymmetricMonoidalBicategoryWeak`, the class of the statement module.

**Proof.** `sourcePassMirrorNatural_of_blocks`
(`Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNaturalAssembly`) reads the statement as the modification axiom
of the route along `c'` and glues it from four blocks, whose squares are the letters of
`Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNaturalLetters`:

* `sourcePassBackNatural` (`Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNaturalBack`) — the first cell of the
  route, the strand `R'` carried back across the creation: the composition law and the unit axiom of the pseudonaturality cells of the
  braiding (`braidNat_id_comp_weak`, `braidNat_id_id_hom`, `braidNat_natural`);
* `sourcePassSourceCellsNatural` (`Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNaturalSC`) — the source cells
  `sourcePassSourceCells`;
* `sourcePassHex_isModif` at `(𝟙 R', 𝟙 A, c')` (`Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNaturalHex`) — the
  three hexagon cells `sourcePassHex`: `braidNat_interchange`, `hexRVar₁_isModif`, `hexSVar₁_isModif`;
* `sourcePassAbsorbNatural` (`Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNaturalAbsorb`) — the absorption of
  the block crossing at the two sources: the composition law `braidNat_comp_conj_weak` and `braidNat_natural`; the unit cell
  `braidUnitRunitInvIso` is the same cell on both sides.

**Source.** No document states it; the proposition is a step of the reduction of the source pass in its statement module.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R' A Z : B}
  (c : unitObj B ⟶ R' ⊗ A) (c' : unitObj B ⟶ Z)

/-- **The mirror route of the source pass is natural in the second source** (PROVED). -/
theorem sourcePassMirrorNatural : SourcePassMirrorNatural c c' :=
  sourcePassMirrorNatural_of_blocks c c' (sourcePassBackNatural R' A c') (sourcePassSourceCellsNatural c c')
    (sourcePassAbsorbNatural c c')

end BraidedMonoidalBicategory

end Cattrace
