import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.J.J1.S17.P1
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.J.J1.S17.N7.ES1

/-!
# lcj1s17: part N7 of the generated module chain (G4 emitter)
A brick with its proof — the delivered body (`core_tile.BRICK_BODIES` / `NB_BODIES`) or the instance of its landed generic statement (`core_generic.instance_proof`): see its docstring and the proof's first comment.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- **Brick** (a named `sorry`, AGENTS.md §5: its source, the generic shape it instantiates and its proof follow): the chain `HRm['k3', 'jE8'] ; smart_swap['E6', 'Eb']` followed by the new run's steps 2-1 (none) equals the old run's steps 2-3 (slide_overTop['E6']; smart_swap['E6', 'Eb']) followed by the chain transported.

SOURCE: the (MN⁺) square of lifted hand move 0, part …MN.Plus.M0, module N0: a critical pair of the hand's chain (the `lcp0NC<n>` cells) with the N_full run's steps named in the statement (`lcj1s17NC3`, `lcj1s17NC4`, `lcj1w30Step2`, `lcj1w30Step3`, `lcj1s17NC9`, `lcj1s17NC11`, `lcj1s17NC12`); frozen for its prover as scratch/mn_bricks_v2/M0_N0.lean (statement md5 58878ff82e195c72287ba713a1787743, the text from `theorem` to `:= by`; the manifest scratch/mn_bricks_v2/MANIFEST.md); DAG node lem_mnplus_brick_lcj1s17NB7.

GENERIC SHAPE: none (no generic family: the manifest's `–` row).

PROOF: see the manifest scratch/mn_bricks_v2/MANIFEST.md and PLAN.md §7.39 (f) for this brick's route. -/
theorem lcj1s17NB7 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (lcj1s17NC3 d M N P).hom ≫ (lcj1s17NC4 d M N P).hom =
      (lcj1w30Step2 d M N P).hom ≫ (lcj1w30Step3 d M N P).hom ≫ (lcj1s17NC9 d M N P).hom ≫ (lcj1s17NC11 d M N P).hom ≫ (lcj1s17NC12 d M N P).hom := by
  -- the five cast steps erased (`es1_*_isCast`, `S17.N7.ES1`), the Σ-core `lcj1s17NB7ES1` closes the square
  rw [(es1_lcj1s17NC3_isCast d M N P : IsCast (lcj1s17NC3 d M N P).hom).eq_eqToHom,
    (es1_lcj1w30Step2_isCast d M N P : IsCast (lcj1w30Step2 d M N P).hom).eq_eqToHom,
    (es1_lcj1s17NC9_isCast d M N P : IsCast (lcj1s17NC9 d M N P).hom).eq_eqToHom,
    (es1_lcj1s17NC11_isCast d M N P : IsCast (lcj1s17NC11 d M N P).hom).eq_eqToHom,
    (es1_lcj1s17NC12_isCast d M N P : IsCast (lcj1s17NC12 d M N P).hom).eq_eqToHom]
  exact CastConj.square_of_castConj (W := (lcj1s17NC4 d M N P).hom)
    (CastConj.comp_left (IsCast.eqToHom _) (CastConj.refl _))
    (CastConj.comp_left (IsCast.eqToHom _) ((lcj1s17NB7ES1 d M N P).comp_right
      (IsCast.comp (IsCast.eqToHom _) (IsCast.comp (IsCast.eqToHom _) (IsCast.eqToHom _)))))

end

end TwoDualizableData

end Cattrace
