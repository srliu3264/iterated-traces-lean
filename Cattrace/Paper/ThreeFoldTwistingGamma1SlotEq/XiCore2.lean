import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiA2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Jump
import Cattrace.Bicategory.Monoidal.SlotUnitForms.MergeAssoc
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCore
import Cattrace.Bicategory.Monoidal.SlotUnitForms.MergeAssocStacked
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpBundle
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCore2Src
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpXiStretchT

/-!
# `g1eAXiCore2` (DAG node `lem_gamma1_slot_eq_xi_core_2`)

The statement of this module is one open square of `lem_3_fold_twisting_gamma1_eq_slot`'s bridge programs, stated here in a module of its own (one module per node); the generated parts import it. Proof (natural language):

1. Both sides are the stacked L1''(T) (G3's jumpsUnderSource_eq_srcAcrossT at the stacking Tw = A ⊗ A*: crossUnder, crossBlock₂T/₃T/₄T, mergeUnder₂/₃/₄ and the brick srcAcrossBlock₂T with the regroup end letters) spliced by the head (C_c, C_1, β1^Z) and the tail: xiCore2_lhs_splice for the five cells gD16, gD17, gD18, gK7T, gK8T and gK7T', xiCore2_rhs_splice for the seven cells gJ14 … gJ20 (whiskered isos unfolded, `bicategory` for the structural bookkeeping).

2. The emitted cells are these generic cells at (A, A*, A, A*, A, A*), Tw = (Obj.atom A).tensor (.atom d.dual), S = C_5 = d.coev, E = E*_8 = d.evDual; the identifications of the emitted cells and of the hoisted transports (g1eAD… Aux) hold by rfl; mergeUnder_assoc (MergeAssocStacked) and the bricks srcAcrossBlock₂T (JumpBundle) are the stacked inputs.

3. Hence the statement is xiCore2_generic applied to L1''(T) (h : xiLT … KT = xiRT …); L1''(T) rests on L1'' and the same unit coherence lemmas.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false

noncomputable section

/-- **The core of the Ξ block (A2)** (G3: the stacked L1''(T) at `T = A ⊗ A*`, whiskered by the context): the slot steps 16-18 on the carry's word 6 of
word 15 (`E*_8` right after `C_5`), then `E*_8` across `β4^Z` and past `C_5` (`k7`, `k8`) = `E*_8` past `C_5` (`k'7`) then γ₁'s Jumps 14-20 on that word.
LOCAL ONLY placeholder. -/
theorem g1eAXiCore2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1eAD16x6 d M N P).hom ≫ (g1eAD17x6 d M N P).hom ≫ (g1eAD18x6 d M N P).hom ≫ (g1eACarry18Step7 d M N P).hom ≫ (g1eACarry18Step8 d M N P).hom =
      (g1eACarry15Step7 d M N P).hom ≫ (g1eAXi2J14x7 d M N P).hom ≫ (g1eAXi2J15x7 d M N P).hom ≫ (g1eAXi2J16x7 d M N P).hom ≫ (g1eAXi2J17x7 d M N P).hom ≫ (g1eAXi2J18x7 d M N P).hom ≫ (g1eAXi2J19x7 d M N P).hom ≫ (g1eAXi2J20x7 d M N P).hom := by
  have h : xiLT A d.dual A d.dual ((Obj.atom A).tensor (.atom d.dual)) d.coev d.evDual (g1eASrcAcross2 d M N P) =
      xiRT A d.dual A d.dual ((Obj.atom A).tensor (.atom d.dual)) d.coev d.evDual := by
    rw [g1eASrcAcross2_eq_srcAcrossBlock₂T]
    exact jumpsUnderSource_eq_srcAcrossT A d.dual A d.dual ((Obj.atom A).tensor (.atom d.dual)) d.coev d.evDual
  exact xiCore2_generic ((Obj.atom A).tensor (.atom d.dual)) d.coev d.evDual (g1eASrcAcross2 d M N P) _ _ _ _ h

end

end TwoDualizableData

end Cattrace
