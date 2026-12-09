import Cattrace.Paper.UmbraSquareBWeak.Leaves.CshOpen
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ShPassNatural
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerNatural
import Cattrace.Paper.UmbraSquareBWeak.FramesAgreeSourceOfCocycle
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.PenumbraFunctorsB

/-!
# The opening of the word of `csh` by the syllepsis is natural in the box

One theorem, proved, no `sorry` (proved by SHEAF G4 hand RF2, 2026-12-02):

`TwoDualizableData.bigSqCshOpen_natural d (θ : Z ⟶ Z') : d.csh.map θ ≫ bigSqCshOpen d Z' = bigSqCshOpen d Z ≫ (bigSqEvK d).shMap θ`.

`bigSqCshOpen d Z : d.csh.obj Z ⟶ (bigSqEvK d).sh Z` is the opening of `Cattrace.Paper.UmbraSquareBWeak.Leaves.CshOpen` — a
left unitor inverted, the syllepsis `ν_{A,A*}⁻¹` and one associator behind the box `Z` — and `bigSqEvK d` the pair of events of
`Cattrace.Paper.UmbraSquareBWeak.FramesAgreeSourceOfCocycle`; `d.csh.obj Z` is written `⟨⟨Z⟩` in the docstring of the theorem. The statement:
a 2-cell `θ` of the box commutes with the opening.

**The class.** The theorem binds `SymmetricMonoidalBicategoryWeak`.

**Proof.** The opening is a cell behind the box and `θ` a cell of the box: one interchange, the formal lemma `factor_exchange_behind_abs` of
`Cattrace.Paper.UmbraSquareBWeak.Leaves.ShPassNatural`, after unfolding `bigSqCshOpen` and `ShadowEvents.shMap`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerNatural`).

**Source.** No document states it; it is used in `Cattrace.Paper.UmbraSquareBWeak.Leaves.MidSourceFrame`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A)

/-- **The ν-opening of `⟨⟨Z⟩` is natural in the 2-cell of the box**: `⟨⟨θ⟩ ; bigSqCshOpen(Z') = bigSqCshOpen(Z) ; Sh_{(C, b′C*)}(θ)`.
One interchange (`factor_exchange_behind_abs`). -/
theorem bigSqCshOpen_natural {Z Z' : A ⟶ A} (θ : Z ⟶ Z') :
    d.csh.map θ ≫ bigSqCshOpen d Z' = bigSqCshOpen d Z ≫ (bigSqEvK d).shMap θ := by
  simp only [bigSqCshOpen, ShadowEvents.shMap]
  exact factor_exchange_behind_abs d.coev _ _

end TwoDualizableData

end Cattrace
