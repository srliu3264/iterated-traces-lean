import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.GenericLemmas.SinkAcrossCross.L
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.GenericLemmas.SinkAcrossCross.R

/-!
# Part H: the cube lemma (2) `hsGen_sinkAcrossCross` (body by group 2)

Statement text as in `GENERIC_LEMMAS.lean` (frozen); the body (group 2's, spliced by `gen_generic.py`) is cut in two at its `trans`
(`SinkAcrossCross.L`, `SinkAcrossCross.R`), so that each module carries one `bicategory` call.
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

/-- **Sink across a crossing with bundle growth = `across_block_eq_across_pieces`** (rungs `hsL_A7`, row A7 `k14`; mirror `hsL_C7`, row C7
`k14⁻¹`): the hand's `braidNat (a ≫ (U_X ⊗ E) ≫ R_X) (𝟙 Z)` equals, through the dictionaries, the engine's three moves `slide E overTop`
(`slideOverTop`), `top_sink_past_cross E b` (`topPairUnnest`, `runitNat`, `blockInterchange`, `rebr`) and the hexagon merge `'s'`
(`hexSVar₁ X (Y₁ ⊗ Y₂) Z`, `rebr`): `⟦X ▷ Z⟧` grows to `⟦(X Y₁ Y₂) ▷ Z⟧`. -/
theorem hsGen_sinkAcrossCross (X Y₁ Y₂ Z : B) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) :
    (hsGenAcrossHand X Y₁ Y₂ Z E).hom ≫ (hsGenAcrossDict1 X Y₁ Y₂ Z E).hom =
      (hsGenAcrossDict0 X Y₁ Y₂ Z E).hom ≫ (hsGenAcrossStep1 X Y₁ Y₂ Z E ≪≫ hsGenAcrossStep2 X Y₁ Y₂ Z E ≪≫ hsGenAcrossStep3 X Y₁ Y₂ Z E).hom :=
  (hsGen_sinkAcrossCross_L X Y₁ Y₂ Z E).trans (hsGen_sinkAcrossCross_R X Y₁ Y₂ Z E)

end

end TwoDualizableData

end Cattrace
