import Cattrace.Paper.ThreeFoldTwistingGamma2.Stage1Part1

/-!
# `twistC4`, the source word `C4` of `γ₂` (`def_3_fold_twisting_gamma2`), the part module `Words`

The `section Words` of `Cattrace.Paper.ThreeFoldTwistingGamma2` (weak-bound since G1's LATER in-place set, `coord/changes/later_inplace_set.md`
row 10), moved here BYTE FOR BYTE by the next in-place set (`coord/changes/next_inplace_set.md`, row S; SHEAF G4 hand S1, 2026-11-15T08:57:14Z), so that
`Cattrace.Paper.ThreeFoldTwistingMap.Stages` (`twistStage3b : … ⟶ twistC4`) reaches `twistC4` without the quasistrict head and its cast kit
(`gamma2Xi`, `gamma2`, `sixStrandBraidCompat`). The head imports this module; `twistC4` is `gamma2S1Word0` of `Stage1Part1` under its own name.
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

/-- The node's source `C4`: the figure's node C4 read as a word, its crossings `G2 = ⟦5 ▷ (6 7)⟧ ⊙ ⟦6 ▷ 7⟧` and
`G1 = ⟦8 ▷ 9⟧` explicit, the unit 1-cells and associators of `⊗` inserted as the canonical events require
(`gamma2S1Word0`; the `C2` word of γ₁ with the pairs `C*_7 ⊙ C_1`, `C*_2 ⊙ C_5` cancelled and the inherited
strands renamed). -/
abbrev twistC4 : unitObj B ⟶ unitObj B := gamma2S1Word0 d M N P

end Words

end TwoDualizableData

end Cattrace
