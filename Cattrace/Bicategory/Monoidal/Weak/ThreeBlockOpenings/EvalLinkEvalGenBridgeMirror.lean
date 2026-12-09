import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkEvalSlotMirror

/-!
# The evaluation link, upper side: `evalSlotMirror` is `evalGenMirror` at the evaluator `E'_R` (the mirror of `EvalLinkEvalGenBridge`)

For `lem_three_block_openings_eval_link_upper`: the mirror of `Weak/ThreeBlockOpenings/EvalLinkEvalGenBridge.lean` (rightB, 2026-11-14, md5 bea77099)
under the dictionary (`evalSlot ↦ evalSlotMirror`, `evalGen ↦ evalGenMirror`, `k18 ↦ k18Mirror = (lunitNat E'_R).symm`, `υ_I⁻¹ ↦ υ_I`): the
P-evaluation `evalSlotMirror dR g` of `EvalLinkEvalSlotMirror` is the generic `evalGenMirror dR.ev g` followed by `υ_I : l_I ⟶ r_I`. Through this
bridge the bottom route's evaluations become `evalGenMirror` at the evaluators `E'_R`, `(bcP° ⊗ U_{R'}) ⊙ E'_R`, `L3P° ⊙ (E'_P ⊗ E'_R) ⊙ R_I`.
Over `[SymmetricMonoidalBicategoryWeak B]`. G1 hand ED (text protocol for G2), 2026-11-15.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R : B} (dR : ShadowDatum .upper R)

/-- Mirror of `evalSlot_eq_evalGen` (`EvalLinkEvalGenBridge.lean` l. 24): `evalSlotMirror dR g = evalGenMirror dR.ev g ⊗≫ (g ⊗ E'_R) ◁ υ_I`. -/
theorem evalSlotMirror_eq_evalGenMirror {A : B} (g : A ⟶ unitObj B) :
    evalSlotMirror dR g =
      evalGenMirror dR.ev g ⊗≫
      (g ⊗ₘ dR.ev) ◁ unitorsAgreeIso.hom ⊗≫
      𝟙 _ := by
  simp only [evalSlotMirror, evalGenMirror, k18Mirror, Iso.symm_hom]
  bicategory

end Cattrace.ShadowDatum
