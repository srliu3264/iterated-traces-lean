import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Reduction.LambdaEsh
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.Bridges

/-!
# `lem_right_composite_core_reduction`, part (R4'): `λ_esh` split at `(P ⊙ T' ⊙ N, M)`

`lambdaEsh f g = [G1] ; [G2]-[G6]` is side-independent (`lcr_lambdaEsh_split`); on the right it is read at `f = P ⊙ T' ⊙ N`, `g = M`:
`[G1]` is the cancellation `P_C` of the pair `C*_7 ⊙ C_1` between `X_{P ⊙ T' ⊙ N}` and `X_M`, i.e. `𝔙'(P_C)` up to the associators.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- (R4') `λ_esh (P ⊙ T' ⊙ N) M = [G1] ; [G2]-[G6]` with `[G1] = P_C` on the pair under `E*_8 ◁ (b' ◁ (X_{P ⊙ T' ⊙ N} ◁ −))`. -/
theorem rcr_lambdaEsh_split :
    d.lambdaEsh (P ≫ (d.upperShadowDatum.T ≫ N)) M =
      (𝟙 ((d.evDual ≫ (braid d.dual A ≫ (((P ≫ (d.upperShadowDatum.T ≫ N)) ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫
          (d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ (((P ≫ (d.upperShadowDatum.T ≫ N)) ⊗ₘ 𝟙 d.dual) ◁
          (d.coevCounit ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))))) ≫
      lcrLambdaTail d (P ≫ (d.upperShadowDatum.T ≫ N)) M :=
  lcr_lambdaEsh_split d (P ≫ (d.upperShadowDatum.T ≫ N)) M

end TwoDualizableData

end Cattrace
