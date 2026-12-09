import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenStart
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sASteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeASlotSteps5
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeAPentSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BetaA
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeA
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BetaSwap
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BlockSwapSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjPentLnASteps7
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainTop
import Cattrace.Paper.CompareThreeShadowsPentagonWords
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.KC.P84
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross

/-!
# rcL_sideA_leaf: the κ-square of the cast step `rcLpentLnAOpStep88` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR133` (κ of the word before) and `kR134` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcLSideALeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The step is a cast (kit). -/
theorem rcLpentLnAOpStep88_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcLpentLnAOpStep88 d M N P) := by
  unfold rcLpentLnAOpStep88
  kit_closure

/-- The two κ-runs are empty (`kR133C`, `kR134C` are `Iso.refl`): the end words are the step's own source and target, equal by the step's cast. -/
theorem castEnd_rcLpentLnAOpStep88 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideALeaf.kR133Word0 d M N P = RcLSideALeaf.kR134Word0 d M N P :=
  (rcLpentLnAOpStep88_isCast d M N P).choose

/-- **κ-square of the cast step `rcLpentLnAOpStep88`** (engine kind `None`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLpentLnAOpStep88 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLpentLnAOpStep88 d M N P).hom ≫ (RcLSideALeaf.kR134C d M N P).hom = (RcLSideALeaf.kR133C d M N P).hom ≫ eqToHom (castEnd_rcLpentLnAOpStep88 d M N P) := by
  simp only [kR133C, kR134C]
  exact IsCast.ext (IsCast.comp (rcLpentLnAOpStep88_isCast d M N P) ((IsCast.id _))) (IsCast.comp ((IsCast.id _)) (IsCast.eqToHom _))


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
