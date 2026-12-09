import Cattrace.Paper.ThreeFoldTwistingGamma1.Stage4Part1

/-!
# `twistC2`, the target word `C2` of `γ₁` (`def_3_fold_twisting_gamma1`), the part module `Words`

The `section Words` of `Cattrace.Paper.ThreeFoldTwistingGamma1` (weak-bound since G1's LATER in-place set, `coord/changes/later_inplace_set.md`
row 9), moved here BYTE FOR BYTE by the next in-place set (`coord/changes/next_inplace_set.md`, row S; SHEAF G4 hand S1, 2026-11-15T08:57:14Z), so that
`Cattrace.Paper.ThreeFoldTwistingMap.Stages` (`twistStage3a : twistC2 ⟶ …`) reaches `twistC2` without the quasistrict head and its cast kit
(`gamma1Xi`, `gamma1`, `tenStrandBraidCompat`). The head imports this module; `twistC2` is `gamma1S4Word0` of `Stage4Part1` under its own name.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section Words

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- The node's target `C2`: the figure's node C2 read as a word, its crossings `G2 = ⟦3 ▷ (4 7)⟧ ⊙ ⟦4 ▷ 7⟧` and
`G1 = ⟦8 ▷ 9⟧` explicit, the unit 1-cells and associators of `⊗` inserted as the canonical events require
(`gamma1S4Word0`). -/
abbrev twistC2 : unitObj B ⟶ unitObj B := gamma1S4Word0 d M N P

end Words

end TwoDualizableData

end Cattrace
