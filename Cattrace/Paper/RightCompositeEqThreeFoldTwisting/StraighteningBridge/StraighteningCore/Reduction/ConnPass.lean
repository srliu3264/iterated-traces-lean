import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningCells

/-!
# `lem_right_composite_core_reduction`, part (R5'): `conn'` passes the cancellation `P_C`

`conn'` acts on the prefix `W⁰'` of the frame, `P_C` on the slot block after `(U_X ⊗ C*_2) ⊙ R_X`: the interchange law. The frame
equality `pentRFrameA_obj` is `rfl`, `frameAOpenR` is its `eqToIso` at `Z₀`, so both `eqToIso` are `𝟙`; the one at `𝟙 X` is kept
in the statement so that the composites stay syntactically typed (as on the left). The mirror of `lcr_conn_pass`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- (R5') `(conn' ▷ rest(Z₀)) ; frame-open⁻¹ ; 𝔚'_A(P_C) = 𝔚⁰'(P_C) ; (conn' ▷ rest(𝟙)) ; (eqToIso (pentRFrameA_obj 𝟙))⁻¹`. -/
theorem rcr_conn_pass :
    ((connR d M N P).hom ▷ (((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ (d.coevDual ≫ d.coev) ≫
        (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ≫ (frameAOpenR d M N P).inv ≫
      (pentRFrameA d M N P).map d.coevCounit =
    (openW0R d N P ◁ (((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ◁
        (d.coevCounit ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))))) ≫
      ((connR d M N P).hom ▷ (((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ 𝟙 (A ⊗ d.dual) ≫
        (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ≫
      (eqToIso (pentRFrameA_obj d M N P (𝟙 (A ⊗ d.dual)))).inv := by
  show _ ≫ 𝟙 _ ≫ _ = _ ≫ _ ≫ 𝟙 _
  rw [pentRFrameA_map]
  erw [Category.id_comp, Category.comp_id, ← whisker_exchange]
  rfl

end TwoDualizableData

end Cattrace
