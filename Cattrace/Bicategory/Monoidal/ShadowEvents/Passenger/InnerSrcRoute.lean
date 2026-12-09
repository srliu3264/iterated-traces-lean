import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.SourceFrame
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassMirror
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.SrcCellsInner
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.KappaSteps
import Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSnd
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSource
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCellsComp
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The inner source passenger on the source words of the tails of `κ`: the passenger isos `ksiPass_j` and the propositions `KsiSq_j`

One theorem, twenty-one cells and thirteen propositions, no `sorry` (typed by SHEAF G4 hand PS2, 2026-12-02; the text is generated
by the hand's script `lean/.sandbox/G4/passenger_PK/gen/gen_inner_src.py`, from the tails `kappaTail_j`). `κ` is
`kappaLower dR dS M N`, the first factor of the raw lower rearrangement `Γ = κ ; σ ; κ⁻¹` of the shadow (`gammaLower`; raw event
data `dR : ShadowEvents R`, `dS : ShadowEvents S`, boxes `M : R ⟶ S`, `N : S ⟶ R`), and (k1)–(k20) are its twenty cells in the
order of its tails `kappaTail_j` (`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink`); `kappaStep_j` is
the j-th of them as a step (`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.KappaSteps`). The INNER SOURCE PASSENGER is a
1-cell `z : S ⟶ S` in the source `C'_S ⊙ (z ⊗ U_{S'})` of the second datum (`dS.withSource (dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual))`); it
travels through the word to the box `N`, which it joins from the left (`z ≫ N`).

* `ksiPass_j dR dS z M N`, j = 2, …, 20, is the passenger iso on the source word of the tail (kj): `Passenger.passHead`
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassMirror`) of the box letter, its merge and the LEFT ROUTE, which starts
  at the source letter (the tensorator that gives the passenger letter up, inverted) and crosses the letters between the source
  letter and the box (`Passenger.passCrossL`) by the landed generic cells at the passenger — `k6Gen`, `k9Gen`, `k10Gen`, `k11Gen`,
  `blockInterchange`, all inverted; whiskered by the letters before the source letter and by the rest of the word, and
  re-bracketed.
* `ksiPass₁` is the left side of `KappaPassInnerSrc` (`….Passenger.SourceFrame`): (LC), the zigzag passenger iso `Cattrace.ZigzagBraided.passLoSrc`
  (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger`), inverted, under the shadow `sh_R`. `ksiPass₂₁` is the passenger
  iso on the necklace; `ksiPass₂₁_eq_neck`: it is `neckPassSrcIn` of `….Passenger.SourceFrame`.
* `KsiSq_j`, j = 1, …, 13: the passenger square of the step (kj),
  `ksiPass_j ; (kappaStep_j at z ⊙ N) = (kappaStep_j at the source with z) ; ksiPass_{j+1}`, stated as a PROPOSITION and not
  proved in this module. They are proved in `….Passenger.InnerSrcHead` (j = 1), `….Passenger.InnerSrcSource` (j = 2, …, 7),
  `….Passenger.InnerSrcCube` (j = 8), `….Passenger.InnerSrcMoves` (j = 9, …, 12) and `….Passenger.InnerSrcMerge` (j = 13);
  `….Passenger.InnerSrcSquare` proves `KappaPassInnerSrc` from `KsiSq₁`.

**The class.** Typed over and bound to `SymmetricMonoidalBicategoryWeak`.

**Source.** No document states it; it is the agents' (the passenger calculus of G4's direct route for the weak big square).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowEvents
open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S)

variable (z : S ⟶ S) (M : R ⟶ S) (N : S ⟶ R)

set_option linter.unusedSimpArgs false

/-- The passenger iso of the inner source on the source word of the tail (k1): the left side of `KappaPassInnerSrc`. -/
def ksiPass₁ :
    dR.coev ≫ (((M ≫ ((MonoidalBicategory.triangleOneCell (dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) dS.ev) ≫ N)) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) ≅
      dR.coev ≫ (((M ≫ (dS.T ≫ (z ≫ N))) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) :=
  dR.shMapIso (whiskerLeftIso M (whiskerRightIso (Cattrace.ZigzagBraided.passLoSrc dS.coev dS.ev z).symm N ≪≫ α_ dS.T z N))

/-- The passenger iso of the inner source on the source word of the tail (k2). -/
def ksiPass₂ :
    dR.coev ≫ (((M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ≫ ((((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      dR.coev ≫ (((M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ≫ (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ ((z ≫ N) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) :=
  Iso.refl (dR.coev ≫ (((M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ≫ ((((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≪⊗≫
    whiskerLeftIso ((dR.coev) ≫ ((M ⊗ₘ 𝟙 dR.dual) ≫ ((lunitInv S ⊗ₘ 𝟙 dR.dual)))) (whiskerRightIso (Passenger.passHead (N ⊗ₘ 𝟙 dR.dual) (tensorRightComp z N dR.dual) (Passenger.passCrossL (runit S ⊗ₘ 𝟙 dR.dual) (k9Gen z dR.dual).symm (Passenger.passCrossL ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) (k10Gen dS.ev z dR.dual).symm (Passenger.passCrossL (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) (k11Gen dS.dual S z dR.dual).symm (passMerge₁₀ dS.coev (z ⊗ₘ 𝟙 dS.dual) S dR.dual).symm))))
      ((braid R dR.dual) ≫ ((dR.ev)))) ≪⊗≫
    Iso.refl (dR.coev ≫ (((M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ≫ (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ ((z ≫ N) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))

/-- The passenger iso of the inner source on the source word of the tail (k3). -/
def ksiPass₃ :
    dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ ((z ≫ N) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) :=
  Iso.refl (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≪⊗≫
    whiskerLeftIso ((dR.coev) ≫ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)))) (whiskerRightIso (Passenger.passHead (N ⊗ₘ 𝟙 dR.dual) (tensorRightComp z N dR.dual) (Passenger.passCrossL (runit S ⊗ₘ 𝟙 dR.dual) (k9Gen z dR.dual).symm (Passenger.passCrossL ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) (k10Gen dS.ev z dR.dual).symm (Passenger.passCrossL (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) (k11Gen dS.dual S z dR.dual).symm (passMerge₁₀ dS.coev (z ⊗ₘ 𝟙 dS.dual) S dR.dual).symm))))
      ((braid R dR.dual) ≫ ((dR.ev)))) ≪⊗≫
    Iso.refl (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ ((z ≫ N) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))

/-- The passenger iso of the inner source on the source word of the tail (k4). -/
def ksiPass₄ :
    dR.coev ≫ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      dR.coev ≫ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ ((z ≫ N) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) :=
  Iso.refl (dR.coev ≫ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≪⊗≫
    whiskerLeftIso ((dR.coev) ≫ ((lunitInv R ⊗ₘ 𝟙 dR.dual))) (whiskerRightIso (Passenger.passHead (N ⊗ₘ 𝟙 dR.dual) (tensorRightComp z N dR.dual) (Passenger.passCrossL (runit S ⊗ₘ 𝟙 dR.dual) (k9Gen z dR.dual).symm (Passenger.passCrossL ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) (k10Gen dS.ev z dR.dual).symm (Passenger.passCrossL (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) (k11Gen dS.dual S z dR.dual).symm (Passenger.passCrossL ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (k10Gen M (z ⊗ₘ 𝟙 dS.dual) dR.dual).symm (passMerge₁₀ dS.coev (z ⊗ₘ 𝟙 dS.dual) R dR.dual).symm)))))
      ((braid R dR.dual) ≫ ((dR.ev)))) ≪⊗≫
    Iso.refl (dR.coev ≫ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ ((z ≫ N) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))

/-- The passenger iso of the inner source on the source word of the tail (k5). -/
def ksiPass₅ :
    (dR.coev ≫ lunitInv (R ⊗ dR.dual)) ≫ (assocInv (unitObj B) R dR.dual ≫ (((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) ≅
      (dR.coev ≫ lunitInv (R ⊗ dR.dual)) ≫ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ ((z ≫ N) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) :=
  Iso.refl ((dR.coev ≫ lunitInv (R ⊗ dR.dual)) ≫ (assocInv (unitObj B) R dR.dual ≫ (((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≪⊗≫
    whiskerLeftIso ((dR.coev) ≫ ((lunitInv (R ⊗ dR.dual)) ≫ ((assocInv (unitObj B) R dR.dual)))) (whiskerRightIso (Passenger.passHead (N ⊗ₘ 𝟙 dR.dual) (tensorRightComp z N dR.dual) (Passenger.passCrossL (runit S ⊗ₘ 𝟙 dR.dual) (k9Gen z dR.dual).symm (Passenger.passCrossL ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) (k10Gen dS.ev z dR.dual).symm (Passenger.passCrossL (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) (k11Gen dS.dual S z dR.dual).symm (Passenger.passCrossL ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (k10Gen M (z ⊗ₘ 𝟙 dS.dual) dR.dual).symm (passMerge₁₀ dS.coev (z ⊗ₘ 𝟙 dS.dual) R dR.dual).symm)))))
      ((braid R dR.dual) ≫ ((dR.ev)))) ≪⊗≫
    Iso.refl ((dR.coev ≫ lunitInv (R ⊗ dR.dual)) ≫ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ ((z ≫ N) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))

/-- The passenger iso of the inner source on the source word of the tail (k6). -/
def ksiPass₆ :
    lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ ((assocInv (unitObj B) R dR.dual ≫ (((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ ((assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ ((z ≫ N) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) :=
  Iso.refl (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ ((assocInv (unitObj B) R dR.dual ≫ (((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≪⊗≫
    whiskerLeftIso ((lunitInv (unitObj B)) ≫ ((𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ ((assocInv (unitObj B) R dR.dual)))) (whiskerRightIso (Passenger.passHead (N ⊗ₘ 𝟙 dR.dual) (tensorRightComp z N dR.dual) (Passenger.passCrossL (runit S ⊗ₘ 𝟙 dR.dual) (k9Gen z dR.dual).symm (Passenger.passCrossL ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) (k10Gen dS.ev z dR.dual).symm (Passenger.passCrossL (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) (k11Gen dS.dual S z dR.dual).symm (Passenger.passCrossL ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (k10Gen M (z ⊗ₘ 𝟙 dS.dual) dR.dual).symm (passMerge₁₀ dS.coev (z ⊗ₘ 𝟙 dS.dual) R dR.dual).symm)))))
      ((braid R dR.dual) ≫ ((dR.ev)))) ≪⊗≫
    Iso.refl (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ ((assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ ((z ≫ N) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))

/-- The passenger iso of the inner source on the source word of the tail (k7). -/
def ksiPass₇ :
    lunitInv (unitObj B) ≫ (((𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ ((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ 𝟙 (R ⊗ dR.dual))) ≫ (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      lunitInv (unitObj B) ≫ (((𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))) ≫ (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ ((z ≫ N) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) :=
  Iso.refl (lunitInv (unitObj B) ≫ (((𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ ((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ 𝟙 (R ⊗ dR.dual))) ≫ (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≪⊗≫
    whiskerLeftIso ((lunitInv (unitObj B)) ≫ ((𝟙 (unitObj B) ⊗ₘ dR.coev))) (whiskerRightIso (Passenger.passHead (N ⊗ₘ 𝟙 dR.dual) (tensorRightComp z N dR.dual) (Passenger.passCrossL (runit S ⊗ₘ 𝟙 dR.dual) (k9Gen z dR.dual).symm (Passenger.passCrossL ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) (k10Gen dS.ev z dR.dual).symm (Passenger.passCrossL (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) (k11Gen dS.dual S z dR.dual).symm (Passenger.passCrossL ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (k10Gen M (z ⊗ₘ 𝟙 dS.dual) dR.dual).symm (Passenger.passCrossL (assocInv (S ⊗ dS.dual) R dR.dual) (k6Gen (z ⊗ₘ 𝟙 dS.dual) R dR.dual).symm (tensorRightComp dS.coev (z ⊗ₘ 𝟙 dS.dual) (R ⊗ dR.dual)).symm))))))
      ((braid R dR.dual) ≫ ((dR.ev)))) ≪⊗≫
    Iso.refl (lunitInv (unitObj B) ≫ (((𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))) ≫ (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ ((z ≫ N) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))

/-- The passenger iso of the inner source on the source word of the tail (k8). -/
def ksiPass₈ :
    lunitInv (unitObj B) ≫ ((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ dR.coev) ≫ ((assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ ((z ≫ N) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) :=
  Iso.refl (lunitInv (unitObj B) ≫ ((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ dR.coev) ≫ ((assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≪⊗≫
    whiskerLeftIso ((lunitInv (unitObj B))) (whiskerRightIso (Passenger.passHead (N ⊗ₘ 𝟙 dR.dual) (tensorRightComp z N dR.dual) (Passenger.passCrossL (runit S ⊗ₘ 𝟙 dR.dual) (k9Gen z dR.dual).symm (Passenger.passCrossL ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) (k10Gen dS.ev z dR.dual).symm (Passenger.passCrossL (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) (k11Gen dS.dual S z dR.dual).symm (Passenger.passCrossL ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) (k10Gen M (z ⊗ₘ 𝟙 dS.dual) dR.dual).symm (Passenger.passCrossL (assocInv (S ⊗ dS.dual) R dR.dual) (k6Gen (z ⊗ₘ 𝟙 dS.dual) R dR.dual).symm (compTensorRightId dR.coev dS.coev (z ⊗ₘ 𝟙 dS.dual)).symm))))))
      ((braid R dR.dual) ≫ ((dR.ev)))) ≪⊗≫
    Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ ((z ≫ N) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))

/-- The passenger iso of the inner source on the source word of the tail (k9). -/
def ksiPass₉ :
    lunitInv (unitObj B) ≫ ((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (((runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) ≫ (braid R dR.dual ≫ dR.ev)) ≅
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (((runit S ⊗ₘ 𝟙 dR.dual) ≫ ((z ≫ N) ⊗ₘ 𝟙 dR.dual)) ≫ (braid R dR.dual ≫ dR.ev)) :=
  Iso.refl (lunitInv (unitObj B) ≫ ((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (((runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) ≫ (braid R dR.dual ≫ dR.ev))) ≪⊗≫
    whiskerLeftIso ((lunitInv (unitObj B))) (whiskerRightIso (Passenger.passHead (N ⊗ₘ 𝟙 dR.dual) (tensorRightComp z N dR.dual) (Passenger.passCrossL (runit S ⊗ₘ 𝟙 dR.dual) (k9Gen z dR.dual).symm (Passenger.passCrossL ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) (k10Gen dS.ev z dR.dual).symm (Passenger.passCrossL (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) (k11Gen dS.dual S z dR.dual).symm (Passenger.passCrossL (assocInv (S ⊗ dS.dual) S dR.dual) (k6Gen (z ⊗ₘ 𝟙 dS.dual) S dR.dual).symm (Passenger.passCrossL (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (blockInterchange (z ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).symm (compTensorRightId dR.coev dS.coev (z ⊗ₘ 𝟙 dS.dual)).symm))))))
      ((braid R dR.dual) ≫ ((dR.ev)))) ≪⊗≫
    Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (((runit S ⊗ₘ 𝟙 dR.dual) ≫ ((z ≫ N) ⊗ₘ 𝟙 dR.dual)) ≫ (braid R dR.dual ≫ dR.ev)))

/-- The passenger iso of the inner source on the source word of the tail (k10). -/
def ksiPass₁₀ :
    lunitInv (unitObj B) ≫ ((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (((z ≫ N) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) :=
  Iso.refl (lunitInv (unitObj B) ≫ ((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≪⊗≫
    whiskerLeftIso ((lunitInv (unitObj B))) (whiskerRightIso (Passenger.passHead ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual) (passMerge₁₀ z N (unitObj B) dR.dual) (Passenger.passCrossL ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) (k10Gen dS.ev z dR.dual).symm (Passenger.passCrossL (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) (k11Gen dS.dual S z dR.dual).symm (Passenger.passCrossL (assocInv (S ⊗ dS.dual) S dR.dual) (k6Gen (z ⊗ₘ 𝟙 dS.dual) S dR.dual).symm (Passenger.passCrossL (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (blockInterchange (z ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).symm (compTensorRightId dR.coev dS.coev (z ⊗ₘ 𝟙 dS.dual)).symm)))))
      ((runit R ⊗ₘ 𝟙 dR.dual) ≫ ((braid R dR.dual) ≫ ((dR.ev))))) ≪⊗≫
    Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (((z ≫ N) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))

/-- The passenger iso of the inner source on the source word of the tail (k11). -/
def ksiPass₁₁ :
    lunitInv (unitObj B) ≫ ((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((z ≫ N) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) :=
  Iso.refl (lunitInv (unitObj B) ≫ ((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≪⊗≫
    whiskerLeftIso ((lunitInv (unitObj B))) (whiskerRightIso (Passenger.passHead ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) (passMerge₁₀ z N (dS.dual ⊗ S) dR.dual) (Passenger.passCrossL (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) (k11Gen dS.dual S z dR.dual).symm (Passenger.passCrossL (assocInv (S ⊗ dS.dual) S dR.dual) (k6Gen (z ⊗ₘ 𝟙 dS.dual) S dR.dual).symm (Passenger.passCrossL (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (blockInterchange (z ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).symm (compTensorRightId dR.coev dS.coev (z ⊗ₘ 𝟙 dS.dual)).symm))))
      (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ ((braid R dR.dual) ≫ ((dR.ev)))))) ≪⊗≫
    Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((z ≫ N) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))

/-- The passenger iso of the inner source on the source word of the tail (k12). -/
def ksiPass₁₂ :
    lunitInv (unitObj B) ≫ ((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((assocInv (S ⊗ dS.dual) S dR.dual ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((assocInv (S ⊗ dS.dual) S dR.dual ≫ ((((z ≫ N) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) :=
  Iso.refl (lunitInv (unitObj B) ≫ ((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((assocInv (S ⊗ dS.dual) S dR.dual ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≪⊗≫
    whiskerLeftIso ((lunitInv (unitObj B))) (whiskerRightIso (Passenger.passHead (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) (passMerge₁₂ z N dS.dual S dR.dual) (Passenger.passCrossL (assocInv (S ⊗ dS.dual) S dR.dual) (k6Gen (z ⊗ₘ 𝟙 dS.dual) S dR.dual).symm (Passenger.passCrossL (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (blockInterchange (z ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).symm (compTensorRightId dR.coev dS.coev (z ⊗ₘ 𝟙 dS.dual)).symm)))
      ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ ((braid R dR.dual) ≫ ((dR.ev))))))) ≪⊗≫
    Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((assocInv (S ⊗ dS.dual) S dR.dual ≫ ((((z ≫ N) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))

/-- The passenger iso of the inner source on the source word of the tail (k13). -/
def ksiPass₁₃ :
    lunitInv (unitObj B) ≫ ((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ dR.coev) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (((z ≫ N) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) :=
  Iso.refl (lunitInv (unitObj B) ≫ ((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ dR.coev) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≪⊗≫
    whiskerLeftIso ((lunitInv (unitObj B))) (whiskerRightIso (Passenger.passHead ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) (passMerge₁₀ z N dS.dual (S ⊗ dR.dual)) (Passenger.passCrossL (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (blockInterchange (z ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).symm (compTensorRightId dR.coev dS.coev (z ⊗ₘ 𝟙 dS.dual)).symm))
      ((assocInv (R ⊗ dS.dual) S dR.dual) ≫ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ ((braid R dR.dual) ≫ ((dR.ev)))))))) ≪⊗≫
    Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (((z ≫ N) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))

/-- The passenger iso of the inner source on the source word of the tail (k14). -/
def ksiPass₁₄ :
    lunitInv (unitObj B) ≫ ((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual) ≫ dR.ev) ≅
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (((z ≫ N) ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual) ≫ dR.ev) :=
  Iso.refl (lunitInv (unitObj B) ≫ ((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual) ≫ dR.ev)) ≪⊗≫
    whiskerLeftIso ((lunitInv (unitObj B))) (whiskerRightIso (Passenger.passHead ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (tensorIdCompRight (M ⊗ₘ 𝟙 dR.dual) (z ⊗ₘ 𝟙 dS.dual) (N ⊗ₘ 𝟙 dS.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorRightComp z N dS.dual) (Iso.refl (M ⊗ₘ 𝟙 dR.dual)))) (compTensorRightId dR.coev dS.coev (z ⊗ₘ 𝟙 dS.dual)).symm)
      ((assocInv (R ⊗ dS.dual) S dR.dual) ≫ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ ((braid R dR.dual) ≫ ((dR.ev)))))))) ≪⊗≫
    Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (((z ≫ N) ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual) ≫ dR.ev))

/-- The passenger iso of the inner source on the source word of the tail (k15). -/
def ksiPass₁₅ :
    lunitInv (unitObj B) ≫ ((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ ((𝟙 dR.dual ⊗ₘ assoc R dS.dual S) ≫ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ≅
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (((z ≫ N) ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ ((𝟙 dR.dual ⊗ₘ assoc R dS.dual S) ≫ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) :=
  Iso.refl (lunitInv (unitObj B) ≫ ((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ ((𝟙 dR.dual ⊗ₘ assoc R dS.dual S) ≫ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev))) ≪⊗≫
    whiskerLeftIso ((lunitInv (unitObj B))) (whiskerRightIso (Passenger.passHead ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (tensorIdCompRight (M ⊗ₘ 𝟙 dR.dual) (z ⊗ₘ 𝟙 dS.dual) (N ⊗ₘ 𝟙 dS.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorRightComp z N dS.dual) (Iso.refl (M ⊗ₘ 𝟙 dR.dual)))) (compTensorRightId dR.coev dS.coev (z ⊗ₘ 𝟙 dS.dual)).symm)
      ((assocInv (R ⊗ dS.dual) S dR.dual) ≫ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ≫ ((𝟙 dR.dual ⊗ₘ assoc R dS.dual S) ≫ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ ((𝟙 dR.dual ⊗ₘ runit R) ≫ ((dR.ev)))))))) ≪⊗≫
    Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (((z ≫ N) ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ ((𝟙 dR.dual ⊗ₘ assoc R dS.dual S) ≫ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)))

/-- The passenger iso of the inner source on the source word of the tail (k16). -/
def ksiPass₁₆ :
    lunitInv (unitObj B) ≫ ((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ ((assoc dR.dual R (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev))) ≫ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ≅
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (((z ≫ N) ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ ((assoc dR.dual R (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev))) ≫ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) :=
  Iso.refl (lunitInv (unitObj B) ≫ ((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ ((assoc dR.dual R (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev))) ≫ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev))) ≪⊗≫
    whiskerLeftIso ((lunitInv (unitObj B))) (whiskerRightIso (Passenger.passHead ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (tensorIdCompRight (M ⊗ₘ 𝟙 dR.dual) (z ⊗ₘ 𝟙 dS.dual) (N ⊗ₘ 𝟙 dS.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorRightComp z N dS.dual) (Iso.refl (M ⊗ₘ 𝟙 dR.dual)))) (compTensorRightId dR.coev dS.coev (z ⊗ₘ 𝟙 dS.dual)).symm)
      ((assocInv (R ⊗ dS.dual) S dR.dual) ≫ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ≫ ((assocInv dR.dual (R ⊗ dS.dual) S) ≫ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ ((assoc (dR.dual ⊗ R) dS.dual S) ≫ ((assoc dR.dual R (dS.dual ⊗ S)) ≫ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ ((𝟙 dR.dual ⊗ₘ runit R) ≫ ((dR.ev))))))))))) ≪⊗≫
    Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (((z ≫ N) ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ ((assoc dR.dual R (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev))) ≫ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)))

/-- The passenger iso of the inner source on the source word of the tail (k17). -/
def ksiPass₁₇ :
    lunitInv (unitObj B) ≫ ((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (rightTwoUnitorTgt dR.dual R ≫ dR.ev) ≅
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (((z ≫ N) ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (rightTwoUnitorTgt dR.dual R ≫ dR.ev) :=
  Iso.refl (lunitInv (unitObj B) ≫ ((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (rightTwoUnitorTgt dR.dual R ≫ dR.ev)) ≪⊗≫
    whiskerLeftIso ((lunitInv (unitObj B))) (whiskerRightIso (Passenger.passHead ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (tensorIdCompRight (M ⊗ₘ 𝟙 dR.dual) (z ⊗ₘ 𝟙 dS.dual) (N ⊗ₘ 𝟙 dS.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorRightComp z N dS.dual) (Iso.refl (M ⊗ₘ 𝟙 dR.dual)))) (compTensorRightId dR.coev dS.coev (z ⊗ₘ 𝟙 dS.dual)).symm)
      ((assocInv (R ⊗ dS.dual) S dR.dual) ≫ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ≫ ((assocInv dR.dual (R ⊗ dS.dual) S) ≫ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ ((assoc (dR.dual ⊗ R) dS.dual S) ≫ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ ((rightTwoUnitorTgt dR.dual R) ≫ ((dR.ev)))))))))) ≪⊗≫
    Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (((z ≫ N) ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (rightTwoUnitorTgt dR.dual R ≫ dR.ev))

/-- The passenger iso of the inner source on the source word of the tail (k18). -/
def ksiPass₁₈ :
    lunitInv (unitObj B) ≫ ((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (runit (dR.dual ⊗ R) ≫ dR.ev) ≅
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (((z ≫ N) ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (runit (dR.dual ⊗ R) ≫ dR.ev) :=
  Iso.refl (lunitInv (unitObj B) ≫ ((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (runit (dR.dual ⊗ R) ≫ dR.ev)) ≪⊗≫
    whiskerLeftIso ((lunitInv (unitObj B))) (whiskerRightIso (Passenger.passHead ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (tensorIdCompRight (M ⊗ₘ 𝟙 dR.dual) (z ⊗ₘ 𝟙 dS.dual) (N ⊗ₘ 𝟙 dS.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorRightComp z N dS.dual) (Iso.refl (M ⊗ₘ 𝟙 dR.dual)))) (compTensorRightId dR.coev dS.coev (z ⊗ₘ 𝟙 dS.dual)).symm)
      ((assocInv (R ⊗ dS.dual) S dR.dual) ≫ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ≫ ((assocInv dR.dual (R ⊗ dS.dual) S) ≫ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ ((assoc (dR.dual ⊗ R) dS.dual S) ≫ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ ((runit (dR.dual ⊗ R)) ≫ ((dR.ev)))))))))) ≪⊗≫
    Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (((z ≫ N) ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (runit (dR.dual ⊗ R) ≫ dR.ev))

/-- The passenger iso of the inner source on the source word of the tail (k19). -/
def ksiPass₁₉ :
    lunitInv (unitObj B) ≫ ((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B)) ≅
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (((z ≫ N) ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B)) :=
  Iso.refl (lunitInv (unitObj B) ≫ ((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B))) ≪⊗≫
    whiskerLeftIso ((lunitInv (unitObj B))) (whiskerRightIso (Passenger.passHead ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (tensorIdCompRight (M ⊗ₘ 𝟙 dR.dual) (z ⊗ₘ 𝟙 dS.dual) (N ⊗ₘ 𝟙 dS.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorRightComp z N dS.dual) (Iso.refl (M ⊗ₘ 𝟙 dR.dual)))) (compTensorRightId dR.coev dS.coev (z ⊗ₘ 𝟙 dS.dual)).symm)
      ((assocInv (R ⊗ dS.dual) S dR.dual) ≫ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ≫ ((assocInv dR.dual (R ⊗ dS.dual) S) ≫ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ ((assoc (dR.dual ⊗ R) dS.dual S) ≫ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ ((dR.ev ⊗ₘ 𝟙 (unitObj B)) ≫ ((runit (unitObj B))))))))))) ≪⊗≫
    Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (((z ≫ N) ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B)))

/-- The passenger iso of the inner source on the source word of the tail (k20). -/
def ksiPass₂₀ :
    lunitInv (unitObj B) ≫ ((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ ((dR.ev ⊗ₘ dS.ev) ≫ runit (unitObj B)) ≅
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (((z ≫ N) ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ ((dR.ev ⊗ₘ dS.ev) ≫ runit (unitObj B)) :=
  Iso.refl (lunitInv (unitObj B) ≫ ((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ ((dR.ev ⊗ₘ dS.ev) ≫ runit (unitObj B))) ≪⊗≫
    whiskerLeftIso ((lunitInv (unitObj B))) (whiskerRightIso (Passenger.passHead ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (tensorIdCompRight (M ⊗ₘ 𝟙 dR.dual) (z ⊗ₘ 𝟙 dS.dual) (N ⊗ₘ 𝟙 dS.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorRightComp z N dS.dual) (Iso.refl (M ⊗ₘ 𝟙 dR.dual)))) (compTensorRightId dR.coev dS.coev (z ⊗ₘ 𝟙 dS.dual)).symm)
      ((assocInv (R ⊗ dS.dual) S dR.dual) ≫ ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ≫ ((assocInv dR.dual (R ⊗ dS.dual) S) ≫ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ ((assoc (dR.dual ⊗ R) dS.dual S) ≫ ((dR.ev ⊗ₘ dS.ev) ≫ ((runit (unitObj B)))))))))) ≪⊗≫
    Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (((z ≫ N) ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ ((dR.ev ⊗ₘ dS.ev) ≫ runit (unitObj B)))

/-- The passenger iso of the inner source on the necklace. -/
def ksiPass₂₁ :
    lunitInv (unitObj B) ≫ ((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) ≅
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (((z ≫ N) ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) :=
  Iso.refl (lunitInv (unitObj B) ≫ ((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≪⊗≫
    whiskerLeftIso ((lunitInv (unitObj B))) (whiskerRightIso (Passenger.passHead ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (tensorIdCompRight (M ⊗ₘ 𝟙 dR.dual) (z ⊗ₘ 𝟙 dS.dual) (N ⊗ₘ 𝟙 dS.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorRightComp z N dS.dual) (Iso.refl (M ⊗ₘ 𝟙 dR.dual)))) (compTensorRightId dR.coev dS.coev (z ⊗ₘ 𝟙 dS.dual)).symm)
      ((cyclicShift R dR.dual S dS.dual) ≫ ((dR.ev ⊗ₘ dS.ev) ≫ ((lunit (unitObj B)))))) ≪⊗≫
    Iso.refl (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (((z ≫ N) ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))

/-- `ksiPass₂₁` is the necklace passenger iso `neckPassSrcIn` of the source frame. -/
theorem ksiPass₂₁_eq_neck : ksiPass₂₁ dR dS z M N = neckPassSrcIn dR dS z M N := by
  apply Iso.ext
  simp only [ksiPass₂₁, neckPassSrcIn, Passenger.passHead, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp]
  bicategory

/-- **The passenger square of the step (k1)**, inner source (a proposition; NOT proved here). -/
def KsiSq₁ : Prop :=
  (ksiPass₁ dR dS z M N).hom ≫ (kappaStep₁ dR dS M (z ≫ N)).hom =
      (kappaStep₁ dR (dS.withSource (dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual))) M N).hom ≫ (ksiPass₂ dR dS z M N).hom

/-- **The passenger square of the step (k2)**, inner source (a proposition; NOT proved here). -/
def KsiSq₂ : Prop :=
  (ksiPass₂ dR dS z M N).hom ≫ (kappaStep₂ dR dS M (z ≫ N)).hom =
      (kappaStep₂ dR (dS.withSource (dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual))) M N).hom ≫ (ksiPass₃ dR dS z M N).hom

/-- **The passenger square of the step (k3)**, inner source (a proposition; NOT proved here). -/
def KsiSq₃ : Prop :=
  (ksiPass₃ dR dS z M N).hom ≫ (kappaStep₃ dR dS M (z ≫ N)).hom =
      (kappaStep₃ dR (dS.withSource (dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual))) M N).hom ≫ (ksiPass₄ dR dS z M N).hom

/-- **The passenger square of the step (k4)**, inner source (a proposition; NOT proved here). -/
def KsiSq₄ : Prop :=
  (ksiPass₄ dR dS z M N).hom ≫ (kappaStep₄ dR dS M (z ≫ N)).hom =
      (kappaStep₄ dR (dS.withSource (dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual))) M N).hom ≫ (ksiPass₅ dR dS z M N).hom

/-- **The passenger square of the step (k5)**, inner source (a proposition; NOT proved here). -/
def KsiSq₅ : Prop :=
  (ksiPass₅ dR dS z M N).hom ≫ (kappaStep₅ dR dS M (z ≫ N)).hom =
      (kappaStep₅ dR (dS.withSource (dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual))) M N).hom ≫ (ksiPass₆ dR dS z M N).hom

/-- **The passenger square of the step (k6)**, inner source (a proposition; NOT proved here). -/
def KsiSq₆ : Prop :=
  (ksiPass₆ dR dS z M N).hom ≫ (kappaStep₆ dR dS M (z ≫ N)).hom =
      (kappaStep₆ dR (dS.withSource (dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual))) M N).hom ≫ (ksiPass₇ dR dS z M N).hom

/-- **The passenger square of the step (k7)**, inner source (a proposition; NOT proved here). -/
def KsiSq₇ : Prop :=
  (ksiPass₇ dR dS z M N).hom ≫ (kappaStep₇ dR dS M (z ≫ N)).hom =
      (kappaStep₇ dR (dS.withSource (dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual))) M N).hom ≫ (ksiPass₈ dR dS z M N).hom

/-- **The passenger square of the step (k8)**, inner source (a proposition; NOT proved here). -/
def KsiSq₈ : Prop :=
  (ksiPass₈ dR dS z M N).hom ≫ (kappaStep₈ dR dS M (z ≫ N)).hom =
      (kappaStep₈ dR (dS.withSource (dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual))) M N).hom ≫ (ksiPass₉ dR dS z M N).hom

/-- **The passenger square of the step (k9)**, inner source (a proposition; NOT proved here). -/
def KsiSq₉ : Prop :=
  (ksiPass₉ dR dS z M N).hom ≫ (kappaStep₉ dR dS M (z ≫ N)).hom =
      (kappaStep₉ dR (dS.withSource (dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual))) M N).hom ≫ (ksiPass₁₀ dR dS z M N).hom

/-- **The passenger square of the step (k10)**, inner source (a proposition; NOT proved here). -/
def KsiSq₁₀ : Prop :=
  (ksiPass₁₀ dR dS z M N).hom ≫ (kappaStep₁₀ dR dS M (z ≫ N)).hom =
      (kappaStep₁₀ dR (dS.withSource (dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual))) M N).hom ≫ (ksiPass₁₁ dR dS z M N).hom

/-- **The passenger square of the step (k11)**, inner source (a proposition; NOT proved here). -/
def KsiSq₁₁ : Prop :=
  (ksiPass₁₁ dR dS z M N).hom ≫ (kappaStep₁₁ dR dS M (z ≫ N)).hom =
      (kappaStep₁₁ dR (dS.withSource (dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual))) M N).hom ≫ (ksiPass₁₂ dR dS z M N).hom

/-- **The passenger square of the step (k12)**, inner source (a proposition; NOT proved here). -/
def KsiSq₁₂ : Prop :=
  (ksiPass₁₂ dR dS z M N).hom ≫ (kappaStep₁₂ dR dS M (z ≫ N)).hom =
      (kappaStep₁₂ dR (dS.withSource (dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual))) M N).hom ≫ (ksiPass₁₃ dR dS z M N).hom

/-- **The passenger square of the step (k13)**, inner source (a proposition; NOT proved here). -/
def KsiSq₁₃ : Prop :=
  (ksiPass₁₃ dR dS z M N).hom ≫ (kappaStep₁₃ dR dS M (z ≫ N)).hom =
      (kappaStep₁₃ dR (dS.withSource (dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual))) M N).hom ≫ (ksiPass₁₄ dR dS z M N).hom

end Cattrace.ShadowEvents
