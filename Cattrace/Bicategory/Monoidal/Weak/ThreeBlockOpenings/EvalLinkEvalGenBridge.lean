import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGen
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkEvalSlot

/-!
# The evaluation link: `evalSlot` is `evalGen` at the evaluator `E'_R`

For `lem_three_block_openings_eval_link_post` (EVAL_LINK_PLAN.md §5e): the P-evaluation `evalSlot dR g` of `EvalLinkEvalSlot` is the generic
`evalGen dR.ev g` (`EvalGen`) followed by `υ_I⁻¹ : r_I ⟶ l_I` (`k18 dR = (runitNat dR.ev).symm` by definition). Through this bridge the bottom
route's evaluations become `evalGen` at the evaluators `E'_R`, `(U_{R'} ⊗ bcP) ⊙ E'_R`, `L3P ⊙ (E'_R ⊗ E'_P) ⊙ L_I`. Over `[SymmetricMonoidalBicategoryWeak B]`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R : B} (dR : ShadowDatum .lower R)

/-- `evalSlot dR g = evalGen dR.ev g ⊗≫ (E'_R ⊗ g) ◁ υ_I⁻¹`. -/
theorem evalSlot_eq_evalGen {A : B} (g : A ⟶ unitObj B) :
    evalSlot dR g = evalGen dR.ev g ⊗≫ (dR.ev ⊗ₘ g) ◁ unitorsAgreeIso.inv ⊗≫ 𝟙 _ := by
  simp only [evalSlot, evalGen, k18, Iso.symm_hom]
  bicategory

end Cattrace.ShadowDatum
