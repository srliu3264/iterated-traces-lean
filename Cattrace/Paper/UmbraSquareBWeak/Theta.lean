import Cattrace.Paper.PenumbraFunctorsB
import Cattrace.Paper.PenumbraMapsB
import Cattrace.Bicategory.Monoidal.TwoDualizableWeak
import Cattrace.Bicategory.Monoidal.UnitEndomorphismCategoryWeak
import Cattrace.Bicategory.Monoidal.ShadowIsomorphism
import Cattrace.Bicategory.Monoidal.ShadowIsomorphismUpper
import Cattrace.Paper.ShadowOfSymmetricMonoidalWeak
import Cattrace.Paper.DualShadowWeak
import Cattrace.Bicategory.Monoidal.DualTriangleCompare
import Cattrace.Bicategory.Monoidal.DualTriangleCompareMirror

universe w v u

open CategoryTheory
open scoped Cattrace.MonoidalBicategory Cattrace.EndMonoidal

namespace Cattrace

open MonoidalBicategory

namespace UmbraOfSymmetricMonoidal

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]
  (data : ∀ A : B, TwoDualizableDataWeak A)

/-- The shadow isomorphism `θ_{M,N} : ⟨M ⊙ N⟩_R ≅ ⟨N ⊙ M⟩_S` of the first shadow `⟨−⟩` of the weak Theorem 6.18 (the weak twin of
`UmbraOfSymmetricMonoidal.theta`): the `θ` of Proposition 6.11 in weak form (`prop_shadow_weak`; Figure 6.13; `ShadowDatum.thetaLower`,
node `def_shadow_isomorphism_either_side_lower`) at the 1-dualizability data `(A*, C, E, △_A, △_{A*})` of `data R`, `data S` read as lower
one-sided data (`(data A).toOneDualizableData.toShadowDatum`): insert the triangle `△_S` after `M`, rearrange by `γ` (every cell of it
genuine), remove the triangle `△_R` before `M`. `⟨−⟩_A = PenumbraFunctorsB.sh data A` is `shadowFunctor` of that datum by `rfl`
(`TwoDualizableData.sh_eq_shadowFunctor`); it is the `θ` of `TwoDualizableData.shShadowStructure_weak data` (`shShadowStructure_weak_θ`). -/
abbrev theta_weak {R S : B} (M : R ⟶ S) (N : S ⟶ R) :
    (PenumbraFunctorsB.sh data R).obj (M ≫ N) ≅ (PenumbraFunctorsB.sh data S).obj (N ≫ M) :=
  ShadowDatum.thetaLower (data R).toOneDualizableData.toShadowDatum
    (data S).toOneDualizableData.toShadowDatum M N

/-- The shadow isomorphism `θ'_{M,N} : ⟨⟨M ⊙ N⟩⟩_R ≅ ⟨⟨N ⊙ M⟩⟩_S` of the second shadow `⟨⟨−⟩⟩` of the weak Theorem 6.18 (the weak twin of
`UmbraOfSymmetricMonoidal.thetaDsh`; the paper's "Proposition 6.11 implies", line 1244; `lem_dual_shadow_weak`): `θ^{up}` of the upper
side (`ShadowDatum.thetaUpper`, node `def_shadow_isomorphism_either_side_upper`) at the upper data `(A*, E*, C*, △*_A, △*_{A*})` of
`def_triangle_star` (`(data A).upperShadowDatum`): insert the triangle `△*_S` after `M`, rearrange by `γ^{up}`, remove `△*_R` before `M`.
`⟨⟨−⟩⟩_A = PenumbraFunctorsB.dsh data A` is `shadowFunctor` of that datum by `rfl` (`TwoDualizableData.dsh_eq_upper_shadowFunctor`); it is
the `θ` of `TwoDualizableData.dshShadowStructure_weak data` (`dshShadowStructure_weak_θ`). -/
abbrev thetaDsh_weak {R S : B} (M : R ⟶ S) (N : S ⟶ R) :
    (PenumbraFunctorsB.dsh data R).obj (M ≫ N) ≅ (PenumbraFunctorsB.dsh data S).obj (N ≫ M) :=
  ShadowDatum.thetaUpper (data R).upperShadowDatum (data S).upperShadowDatum M N

end UmbraOfSymmetricMonoidal

end Cattrace
