import Cattrace.Paper.UmbraSquareBWeak.ScalarBoxSquareTrade
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ScalarBoxNatural
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSinkSquare
import Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSnd
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.LeftHalf

/-!
# The scalar box at the end of the box, read through the sink: the source side of the trade

One theorem, proved, no `sorry` (proved by SHEAF G4 hand RF, 2026-12-02):

`scBoxSinkSource dR dS s M N : ScBoxSinkSource dR dS s M N`,

the proposition of `Cattrace.Paper.UmbraSquareBWeak.ScalarBoxSquareTrade`, unchanged, for all events `dR : ShadowEvents R`,
`dS : ShadowEvents S`, every scalar `s : I ⟶ I` and all boxes `M : R ⟶ S`, `N : S ⟶ R`; no dualizable datum is involved. On the lower
shadow word of `dR` at the box `M ⊙ (dS.T ⊙ (N ⊙ [s]))`, with `[s] = Cattrace.ScalarBox.scalarBox s`: the re-bracketing of the box, the scalar box
into the sink (`dR.shPassSnk [s]` inverted), the sink isomorphism `bigSqSinkScalar dR.ev s : (U ⊗ [s]) ⊙ e ≅ e ⊙ s` whiskered into the
word (`ShadowEvents.shSinkMapSrc`), and the reading `dR.shTailIso s` of the scalar at the tail of the sink compose to the
re-bracketing of the box followed by `Cattrace.ScalarBox.scBoxEnd`, the cell that carries the scalar box out of the end of the box.

**The class.** The theorem binds `SymmetricMonoidalBicategoryWeak`; no law of the monoidal structure is used.

**Proof.** Both sides are the same cells in the same order: the right side by `Cattrace.ScalarBox.scBoxEnd_hom`
(`Cattrace.Bicategory.Monoidal.ScalarBoxNatural`), the factorization of `scBoxEnd` through `Cattrace.ScalarBox.scTail`; the left side by the
definitions of `shPassSnk`, `shSinkMapSrc`, `shTailIso`, `bigSqSinkScalar`, `scTail`. The two re-bracketings of the box agree by
definition; the rest is re-bracketing by the tactic `bicategory`.

**Source.** No document states it; it is used in the assembly of the route (a later module).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S) (s : unitObj B ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ R)

/-- **The source side of the trade** — `ScBoxSinkSource dR dS s M N` holds for all raw events, scalars and boxes. Steps:
`Cattrace.ScalarBox.scBoxEnd_hom` (the factorization of `scBoxEnd` through `scTail`), the definitions of `ShadowEvents.shPassSnk`,
`bigSqSinkScalar`, `ShadowEvents.shTailIso`, `Cattrace.ScalarBox.scTail`, coherence of `B`. -/
theorem scBoxSinkSource : ScBoxSinkSource dR dS s M N := by
  have h1 : (dR.shMapIso (α_ M (dS.T ≫ N) (Cattrace.ScalarBox.scalarBox s) ≪≫
        whiskerLeftIso M (α_ dS.T N (Cattrace.ScalarBox.scalarBox s)))).inv =
      (Cattrace.ScalarBox.shLoMapIso dR.coev dR.ev
        (whiskerLeftIso M (α_ dS.T N (Cattrace.ScalarBox.scalarBox s)).symm ≪≫ (α_ M (dS.T ≫ N) (Cattrace.ScalarBox.scalarBox s)).symm)).hom := rfl
  unfold ScBoxSinkSource
  rw [h1, Cattrace.ScalarBox.scBoxEnd_hom]
  simp only [ShadowEvents.shPassSnk, ShadowEvents.shSinkMapSrc, ShadowEvents.shTailIso, bigSqSinkScalar, Cattrace.ScalarBox.scTail,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, bicategoricalIsoComp]
  bicategory

end TwoDualizableData

end Cattrace
