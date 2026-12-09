import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.UpperLevels
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevGenMirror

/-!
# The nested-coevaluation identity of the sort_bot levels lemma, upper side: the instance on the route's cells (G1°)

DAG node `lem_three_block_openings_sort_bot_upper_levels` (G2 hand su; the mirror of lv's `SortBotLevelsCoev`, 4972dbc3). The generic words
and isos of `SortBotLevelsCoevGenMirror` instantiate to the landed level isos of `ThreeBlockCanonical/UpperLevels` (5aed4ff3): the shadow data
enter only through `dR.coev`, `dS.coev`, `dP.coev`, `dS.ev`, `dP.ev`, the tail of the word is `(1 ⊗ Q) ⊙ b_{R',R} ⊙ E'_R`, and `k3Mirror dR dS M
= k3MirrorGen dR.dual dS.coev M`, `k5Mirror dR = runitInvNaturalityWeak dR.coev`, `k6Mirror dR dS = k16Gen dR.dual R dS.coev`, `k8Mirror dR dS M
= k8MirrorGen dR.dual M (dS.dual ⊗ S)`, `blockCloseMirror dS S = blockCloseMirrorGen dS.ev S` are definitional, so `splitWordMirror_eq_gen`,
`coevWordMirror_eq_gen`, `coevMovePMirror_eq_gen`, `boxMoveNMirror_eq_gen` are `rfl`. The one difference from the lower side: `k2Mirror dR M`
(the `tensorLeftComp` sandwich of `R•`'s naturality) and rightB's `k2MirrorGen dR.dual M` (a `postcompNaturality` cell of `tensorLeft`) are
equal but not definitionally — `coevMoveSMirror_eq_gen` rewrites the one occurrence with the landed bridge `k2Mirror_eq_k2MirrorGen`
(`KappaMirrorGenericCells2`). The identity itself is `SortBotLevelsCoevEqMirror`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- The tail of the upper level words after the `P`-closing: `(1_{R'} ⊗ Q) ⊙ b_{R',R} ⊙ E'_R`. Mirror of lv's `lowerTail`. -/
abbrev upperTail : dR.dual ⊗ P ⟶ unitObj B := (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev

/-- `kappaMirror`'s (k5°) is the generic naturality cell of `R•` at `C'_R`. -/
theorem k5Mirror_eq_runitInvNaturalityWeak : k5Mirror dR = runitInvNaturalityWeak dR.coev := rfl

/-- `splitWordMirror` is the generic word W1° at the route's letters. -/
theorem splitWordMirror_eq_gen :
    splitWordMirror dR dS dP M N Q = splitWordGenMirror dR.coev dS.coev dP.coev dS.ev dP.ev M N (upperTail dR Q) := rfl

/-- `coevWordMirror` is the generic word W2° at the route's letters. -/
theorem coevWordMirror_eq_gen :
    coevWordMirror dR dS dP M N Q = coevWordGenMirror dR.coev dS.coev dP.coev dS.ev dP.ev M N (upperTail dR Q) := rfl

/-- `coevMovePMirror` is the generic `coevPGenMirror` at the route's letters. -/
theorem coevMovePMirror_eq_gen :
    coevMovePMirror dR dS dP M N Q = coevPGenMirror dR.coev dS.coev dP.coev dS.ev dP.ev M N (upperTail dR Q) := rfl

/-- `coevMoveSMirror` is the generic `coevSGenMirror` at the route's letters: definitional except at (k2°), where `k2Mirror dR M` is rewritten
to rightB's `k2MirrorGen dR.dual M` by the landed `k2Mirror_eq_k2MirrorGen`. -/
theorem coevMoveSMirror_eq_gen :
    coevMoveSMirror dR dS dP M N Q = coevSGenMirror dR.coev dS.coev dP.coev dS.ev dP.ev M N (upperTail dR Q) := by
  unfold coevMoveSMirror coevSGenMirror
  rw [k2Mirror_eq_k2MirrorGen]
  rfl

/-- `boxMoveNMirror` is the generic `boxNGenMirror` at the route's letters. -/
theorem boxMoveNMirror_eq_gen :
    boxMoveNMirror dR dS dP M N Q = boxNGenMirror dR.coev dS.coev dP.coev dS.ev dP.ev M N (upperTail dR Q) := rfl

end Cattrace.ShadowDatum
