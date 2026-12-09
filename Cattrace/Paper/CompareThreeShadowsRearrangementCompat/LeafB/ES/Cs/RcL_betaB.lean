import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenStart
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.RhoBOpen
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.FrameOpen
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sBSteps5
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeBSlotSteps7
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeBPentSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjPentLnBSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BetaB
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeB
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainTop
import Cattrace.Paper.CompareThreeShadowsPentagonCells
import Cattrace.Paper.CompareThreeShadowsPentagonWords
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB.ES.KC.P81
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross

/-!
# rcL_sideB_leaf: the κ-square of the cast step `rcL_betaB` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR156` (κ of the word before) and `kR157` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcLSideBLeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/- The step's IsCastIso is the landed fact `Cattrace.isCast_rcL_betaB` (Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainTop): cited, not restated. -/

/-- The two κ-runs are empty (`kR156C`, `kR157C` are `Iso.refl`): the end words are the step's own source and target, equal by the step's cast. -/
theorem castEnd_rcL_betaB (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideBLeaf.kR156Word0 d M N P = RcLSideBLeaf.kR157Word0 d M N P :=
  (Cattrace.isCast_rcL_betaB d M N P).choose

/-- **κ-square of the cast step `rcL_betaB`** (engine kind `whole`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcL_betaB (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcL_betaB d M N P).hom ≫ (RcLSideBLeaf.kR157C d M N P).hom = (RcLSideBLeaf.kR156C d M N P).hom ≫ eqToHom (castEnd_rcL_betaB d M N P) := by
  simp only [kR156C, kR157C]
  exact IsCast.ext (IsCast.comp (Cattrace.isCast_rcL_betaB d M N P) ((IsCast.id _))) (IsCast.comp ((IsCast.id _)) (IsCast.eqToHom _))


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
