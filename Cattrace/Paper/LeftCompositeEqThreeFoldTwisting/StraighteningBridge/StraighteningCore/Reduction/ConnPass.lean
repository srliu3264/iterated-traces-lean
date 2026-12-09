import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningCells
import Cattrace.Paper.CompareThreeShadowsPentagonBraid

/-!
# `lem_left_composite_core_reduction`, part (R5): `conn` passes the cancellation `P_C`

`(W₊ ◁ (R• ◁ ((Z₀ ⊗ C_1) ◁ conn))) ; frame-open⁻¹ ; (pentLFrameA).map P_C = 𝔚⁰(P_C) ; (W₊ ◁ (R• ◁ ((1 ⊗ C_1) ◁ conn))) ; frame-open⁻¹`: the two
cells act on disjoint factors (`conn` on `W⁰` after the slot block, `P_C ⊗ 1` on the slot block), the interchange law; the frame
equality `pentLFrameA_obj` is `rfl`, so the `eqToIso` is an identity. PLAN.md §2.1 (R5).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- (R5) `conn` and the cancellation `P_C` commute: the interchange law on the factor after the slot block. -/
theorem lcr_conn_pass :
    (pentLWplus d M N P ◁ (runitInv (A ⊗ d.dual) ◁ (((d.coevDual ≫ d.coev) ⊗ₘ d.coev) ◁ (conn d M N P).hom))) ≫
        (eqToIso (pentLFrameA_obj d M N P (d.coevDual ≫ d.coev))).inv ≫ (pentLFrameA d M N P).map d.coevCounit =
      (pentLWplus d M N P ◁ (runitInv (A ⊗ d.dual) ◁
          ((tensorFun B).map₂ (d.coevCounit ×ₘ 𝟙 d.coev) ▷ openW0 d M N))) ≫
        (pentLWplus d M N P ◁ (runitInv (A ⊗ d.dual) ◁ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ◁ (conn d M N P).hom))) ≫
        (eqToIso (pentLFrameA_obj d M N P (𝟙 (A ⊗ d.dual)))).inv := by
  show (pentLWplus d M N P ◁ (runitInv (A ⊗ d.dual) ◁ (((d.coevDual ≫ d.coev) ⊗ₘ d.coev) ◁ (conn d M N P).hom))) ≫
      𝟙 _ ≫ (pentLWplus d M N P ◁ (runitInv (A ⊗ d.dual) ◁
        ((tensorFun B).map₂ (d.coevCounit ×ₘ 𝟙 d.coev) ▷ pentLWprime d M N P))) =
    (pentLWplus d M N P ◁ (runitInv (A ⊗ d.dual) ◁
        ((tensorFun B).map₂ (d.coevCounit ×ₘ 𝟙 d.coev) ▷ openW0 d M N))) ≫
      (pentLWplus d M N P ◁ (runitInv (A ⊗ d.dual) ◁ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ◁ (conn d M N P).hom))) ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id, ← whiskerLeft_comp, whisker_exchange]

end TwoDualizableData

end Cattrace
