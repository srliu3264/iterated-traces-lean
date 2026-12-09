import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.LowerLevels
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevGen

/-!
# The nested-coevaluation identity of the sort_bot levels lemma: the instance on the route's cells (G1)

DAG node `lem_three_block_openings_sort_bot_levels` (G2; bc's plan §2 G1, the cut of 2026-11-14). The generic words and isos of
`SortBotLevelsCoevGen` instantiate to the landed level isos of `ThreeBlockCanonical/LowerLevels` (md5 daaac2d6) by `rfl`: the shadow
data enter only through `dR.coev`, `dS.coev`, `dP.coev`, `dS.ev`, `dP.ev`, the tail of the word is `(Q ⊗ 1) ⊙ b_{R,R'} ⊙ E'_R`, and
`k2 dR M = k2Gen dR.dual M`, `k3 dR dS M = k3Gen dS.coev M dR.dual`, `k5 dR = lunitInvNaturalityWeak dR.coev`, `k6 dR dS = k6Gen dS.coev
R dR.dual`, `k8 dR dS M = k8Gen (S ⊗ dS.dual) M dR.dual`, `blockClose dS S = blockCloseGen dS.ev S` are all definitional. This module
records those bridges; the identity itself follows in the same module once bc's `Conv : boxNWordGen ≅ nestedCoevTarget` is landed.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- The tail of the lower level words after the `P`-closing: `(Q ⊗ 1_{R'}) ⊙ b_{R,R'} ⊙ E'_R`. -/
abbrev lowerTail : P ⊗ dR.dual ⟶ unitObj B := (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev

/-- `kappaLower`'s (k5) is the generic naturality cell of `L•` at `C'_R`. -/
theorem k5_eq_lunitInvNaturalityWeak : k5 dR = lunitInvNaturalityWeak dR.coev := rfl

/-- `splitWord` is the generic word W1 at the route's letters. -/
theorem splitWord_eq_gen : splitWord dR dS dP M N Q = splitWordGen dR.coev dS.coev dP.coev dS.ev dP.ev M N (lowerTail dR Q) := rfl

/-- `coevWord` is the generic word W2 at the route's letters. -/
theorem coevWord_eq_gen : coevWord dR dS dP M N Q = coevWordGen dR.coev dS.coev dP.coev dS.ev dP.ev M N (lowerTail dR Q) := rfl

/-- `coevMoveP` is the generic `coevPGen` at the route's letters. -/
theorem coevMoveP_eq_gen :
    coevMoveP dR dS dP M N Q = coevPGen dR.coev dS.coev dP.coev dS.ev dP.ev M N (lowerTail dR Q) := rfl

/-- `coevMoveS` is the generic `coevSGen` at the route's letters. -/
theorem coevMoveS_eq_gen :
    coevMoveS dR dS dP M N Q = coevSGen dR.coev dS.coev dP.coev dS.ev dP.ev M N (lowerTail dR Q) := rfl

/-- `boxMoveN` is the generic `boxNGen` at the route's letters. -/
theorem boxMoveN_eq_gen :
    boxMoveN dR dS dP M N Q = boxNGen dR.coev dS.coev dP.coev dS.ev dP.ev M N (lowerTail dR Q) := rfl

end Cattrace.ShadowDatum
