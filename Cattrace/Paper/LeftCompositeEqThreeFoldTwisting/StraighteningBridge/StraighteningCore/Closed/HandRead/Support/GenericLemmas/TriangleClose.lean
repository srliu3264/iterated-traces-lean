import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.GenericLemmas.Defs

/-!
# Part H: the cube lemma (7) `hsGen_triangleClose` (body by group 3)

Statement text as in `GENERIC_LEMMAS.lean` (frozen); the body as spliced by `gen_generic.py` (BODIES, OPTS).
-/

universe u v w

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option linter.unusedVariables false

noncomputable section

/-- **Triangle close** (rung `hsL_C20`, rows C19-C20 `k2⁻¹`, `k1⁻¹` against the engine's `(lowerTriangleOpen d R).symm` and its atomic boxes
`u`, `T`, `w`): the hand's merge of the seven factors followed by the engine's three-box split is the inner merge alone; with `hsGenMergeT`
and `lowerTriangleOpen d R` this is the whole content of the rung (the rest is cancellation). -/
theorem hsGen_triangleClose {A : B} (d : TwoDualizableData A) (u w : A ⟶ A) (R : B) :
    (hsGenTriangleMergeHand d u w R).hom ≫ (tensorRightComp₃ u d.T w R).inv = (hsGenTriangleMergeEngine d u w R).hom := by
  simp only [hsGenTriangleMergeHand, hsGenTriangleMergeEngine, tensorRightComp₃, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.comp_id,
    Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, whiskerLeft_hom_inv, whiskerLeft_comp,
    comp_whiskerRight, id_whiskerRight, whiskerLeft_id]

end

end TwoDualizableData

end Cattrace
