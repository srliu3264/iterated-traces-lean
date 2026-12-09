import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.SigmaHead
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.KappaOuter
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.MergeSquare
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.SplitSquare
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.BoxSquare
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.AssocSquare
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.KappaInner
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.Stage
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The scalar-head square of the raw lower rotation at its second pair: the assembly

Two theorems, proved without hypothesis (by SHEAF G4 hand N3C, 2026-12-02). Raw lower events `dR : ShadowEvents R`,
`dS : ShadowEvents S`, 1-cells `M : R ⟶ S`, `N : S ⟶ R`, a scalar `s : I ⟶ I`; no shadow datum, no triangle 2-cell of a dual pair. The
propositions are those of `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.Stage`, where the declaration docstrings mark them (C_h),
(B_h), (A_h) and (S1-raw).

* `ShadowEvents.kappaInnerHeadSquareSnd dR dS s M N : KappaInnerHeadSquareSnd dR dS s M N` — (C_h): `κ_{R,S}(M, N)` at its inner source
  `s ⊙ C_S`, followed by the extraction `neckHeadLo` of the scalar from the necklace, is the head extraction `scHd` followed by
  `s ◁ κ_{R,S}(M, N)`. Proof: `kappaInnerHeadSquareSnd_of` applied to the four local squares `scalarHeadMergeSquareLo`,
  `scalarHeadAssocSquareLo`, `scalarHeadBoxSquareLo` and `scalarHeadSplitSquareLo`.
* **`ShadowEvents.scalarHeadSquareSnd dR dS s M N : ScalarHeadSquareSnd dR dS s M N`** — (S1-raw), the scalar-head square: the raw lower
  rotation `γ = κ_{R,S}(M, N) ≪≫ σ_{R,S}(M, N) ≪≫ κ_{S,R}(N, M)⁻¹` (`gammaLower`) at the source `s ⊙ C_S` of the second pair, followed by
  the re-bracketing of the scalar-headed source of the target word, is the head extraction `scHd` — the left scalar box in the box slot,
  past `M`, out through the source `C_R` — followed by `s ◁ γ`. Proof: `scalarHeadSquareSnd_of` applied to `kappaInnerHeadSquareSnd`,
  to (B_h) `sigmaHeadSquareSnd` and to (A_h) `kappaOuterHeadSquareSnd`.

**The class.** Typed over and binding `SymmetricMonoidalBicategoryWeak`.

**The facts used**, all of the route: `scalarHeadSquareSnd_of` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.Stage`);
`kappaInnerHeadSquareSnd_of` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.KappaInner`); `scalarHeadMergeSquareLo`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.MergeSquare`); `scalarHeadAssocSquareLo`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.AssocSquare`); `scalarHeadBoxSquareLo`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.BoxSquare`); `scalarHeadSplitSquareLo`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.SplitSquare`); `sigmaHeadSquareSnd`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.SigmaHead`); `kappaOuterHeadSquareSnd`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.KappaOuter`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowEvents

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S) (s : unitObj B ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ R)

/-- **Square (C_h) of (S1-raw)**: `κ_{R,S}(M, N)` at its inner source `s ≫ C_S`. -/
theorem kappaInnerHeadSquareSnd : KappaInnerHeadSquareSnd dR dS s M N :=
  kappaInnerHeadSquareSnd_of dR dS s M N (scalarHeadMergeSquareLo dR dS s M N) (scalarHeadAssocSquareLo dR dS s M N)
    (scalarHeadBoxSquareLo dR dS s M N) (scalarHeadSplitSquareLo dR dS s M N)

/-- **(S1-raw), the scalar-head square of the raw lower rotation at its second pair.** -/
theorem scalarHeadSquareSnd : ScalarHeadSquareSnd dR dS s M N :=
  scalarHeadSquareSnd_of dR dS s M N (kappaInnerHeadSquareSnd dR dS s M N) (sigmaHeadSquareSnd dR dS s M N)
    (kappaOuterHeadSquareSnd dR dS s M N)

end Cattrace.ShadowEvents
