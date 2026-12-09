import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.J.J1.S17.P2
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# lcj1s17: part N14 of the generated module chain (G4 emitter)
A brick with its proof — the delivered body (`core_tile.BRICK_BODIES` / `NB_BODIES`) or the instance of its landed generic statement (`core_generic.instance_proof`): see its docstring and the proof's first comment.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-- **Brick** (a named `sorry`, AGENTS.md §5: its source, the generic shape it instantiates and its proof follow): the chain `HRm['k3', 'jE8'] ; top_past_cross['nrmlE6_1', 'Eb']` followed by the new run's steps 3-2 (none) equals the old run's steps 4-4 (top_past_cross['nrmlE6_1', 'Eb']) followed by the chain transported.

SOURCE: the (MN⁺) square of lifted hand move 0, part …MN.Plus.M0, module N0: a critical pair of the hand's chain (the `lcp0NC<n>` cells) with the N_full run's steps named in the statement (`lcj1s17NC9`, `lcj1s17NC11`, `lcj1w30Step4`, `lcj1s17NC15`); frozen for its prover as scratch/mn_bricks_v2/M0_N0.lean (statement md5 ce2bc135cc6d604278d0bbfa8ce82f3e, the text from `theorem` to `:= by`; the manifest scratch/mn_bricks_v2/MANIFEST.md); DAG node lem_mnplus_brick_lcj1s17NB14.

GENERIC SHAPE: none (no generic family: the manifest's `–` row).

PROOF: see the manifest scratch/mn_bricks_v2/MANIFEST.md and PLAN.md §7.39 (f) for this brick's route. -/
theorem lcj1s17NB14 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (lcj1s17NC9 d M N P).hom ≫ (lcj1s17NC11 d M N P).hom =
      (lcj1w30Step4 d M N P).hom ≫ (lcj1s17NC15 d M N P).hom := by
  -- Route E, pure CAST square (every step a cast under R0): both sides are casts, IsCast.ext (designer's es_brick.py)
  have hL : IsCast ((lcj1s17NC9 d M N P).hom ≫ (lcj1s17NC11 d M N P).hom) := by
    unfold lcj1s17NC9 lcj1s17NC11
    kit_closure
  have hR : IsCast ((lcj1w30Step4 d M N P).hom ≫ (lcj1s17NC15 d M N P).hom) := by
    unfold lcj1w30Step4 lcj1s17NC15
    kit_closure
  exact IsCast.ext hL hR

end

end TwoDualizableData

end Cattrace
