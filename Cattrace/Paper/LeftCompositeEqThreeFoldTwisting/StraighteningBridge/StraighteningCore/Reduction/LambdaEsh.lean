import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Reduction.SlotCells

/-!
# `lem_left_composite_core_reduction`, part (R4): `λ_esh` split at the cancellation

`lambdaEsh f g = [G1] ; [G2]-[G6]`: the cancellation `P_C` of the pair `C*_2 ⊙ C_5` (whiskered, with the leading glue), then
`lcrLambdaTail f g` — by unfolding (`lambdaEsh`'s own `⊗≫` chain). PLAN.md §2.1 (R4).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N : A ⟶ A)

/-- (R4) `λ_esh = [G1] ; [G2]-[G6]`: the first two links of `lambdaEsh` (the glue and the cancellation of the pair) followed by
`lcrLambdaTail`. -/
theorem lcr_lambdaEsh_split (f g : A ⟶ A) :
    d.lambdaEsh f g =
      (𝟙 ((d.evDual ≫ (braid d.dual A ≫ ((f ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫
          (d.coev ≫ ((g ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ((f ⊗ₘ 𝟙 d.dual) ◁
          (d.coevCounit ▷ ((g ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))))) ≫
      lcrLambdaTail d f g := by
  simp only [lambdaEsh, lcrLambdaTail, bicategoricalComp, Category.id_comp, Category.assoc]
  erw [Category.id_comp]

end TwoDualizableData

end Cattrace
