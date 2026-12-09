import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Cut
import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Frame
import Cattrace.Bicategory.Monoidal.Weak.SourcePass.Cells
import Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.SourceCellsLowerSquareAbstract
import Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.SourceCellsLowerSquareLetters
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaHalfOpen
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Necklace
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevExtractEq
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPext
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevGen
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesConvCubes
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesClosing
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.CoherentDualPair
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower

/-!
# The source cells of the lower opening at the braided events: the square of the lower source cells of the head square

One theorem, proved, no `sorry` (proved by SHEAF G1 hand HS for G4, 2026-12-02):

`headSourceCellsLowerSquare (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S) (M : R ⟶ S) (N : S ⟶ R) : HeadSourceCellsLowerSquare dR dS M N`.

The proposition is that of its statement module, unchanged (`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Cut`, where it is labelled (RB):
one of the block squares of the right side of the head square, consumed by `kappaHeadRightSide_of_blocks`). Raw events: no datum, no
triangle 2-cell of a duality.

**In words.** `R' = dR.dual`, `S' = dS.dual`; `I` the unit 0-cell, `U_X` the identity 1-cell, `b` the braiding, `a•` the adjoint inverse of the
associator, `L•`, `R•` the adjoint inverses of the unitors, `⊙` the composition of 1-cells in diagrammatic order; `c_R = dR.coev`,
`c_S = dS.coev` the sources; `ĉ_R = c_R ⊙ b_{R',R}`, `ĉ_S = c_S ⊙ b_{S',S}` the braided sources (those of `dR.braided`, `dS.braided`);
`c_M = c_R ⊙ (U_{R'} ⊗ M)`, `c″ = c_S ⊙ (U_{S'} ⊗ N)` the sources with the boxes read in (`headSrc`); `x′ = c_M ⊙ b_{R',S}`. Both sides are
2-isomorphisms from `ĉ_R ⊙ (M ⊗ U_{R'}) ⊙ (L•_S ⊗ U_{R'}) ⊙ ((ĉ_S ⊗ U_S) ⊗ U_{R'}) ⊙ (((N ⊗ U_{S'}) ⊗ U_S) ⊗ U_{R'})` to
`L•_I ⊙ (ĉ_S ⊗ ĉ_R) ⊙ ((N ⊗ U_{S'}) ⊗ (M ⊗ U_{R'})) ⊙ a•_{R⊗S',S,R'}`.
* LEFT, `headSourceChainLower dR dS M N`: the source cells k2–k8, k12, k13 of the lower opening (`ShadowEvents.headSourceChain`) at the
  braided events. k2, k3 carry `L•_S` and the source block `ĉ_S ⊗ U_S` past `M`; k4–k7 carry them past the source `ĉ_R` and merge the two
  sources; k8 carries `a•` past `M`; k12 carries `a•` past the box `N ⊗ U_{S'}`; k13 merges the two boxes.
* RIGHT, seven cells: `M` carried back across the braiding (`braidNat (𝟙 R') M` inverted, behind `c_R`); the box `N` carried back through the
  pair crossing `b_{S',R}` (`headThetaN dR dS N` inverted); the lower source cells at the sources `x′`, `c″` (`headLowerCells dR dS M N`);
  `sourcePassLowerFin c_M c″` (the cell `Swallowtail.lunitInvIsoRunitInv : L•_I ≅ R•_I`, written `υ_I` here, and a tensorator); the frame
  cells `headFrameB dR dS` (`a•` past `b_{S',R}`, and the merge of the two pair crossings); the tensorator `headSrcSplit dR dS M N`;
  `neckBridgeHead dS dR N M` (the two boxes through the pair crossings, the tensorator merging the pair braidings into the braided sources,
  `υ_I⁻¹`).

**The class.** Typed over and binds `SymmetricMonoidalBicategoryWeak`, the class of the proposition. NO FACT ABOUT THE BRAIDING is
used: the four braidings enter as 1-cells and the two cells `braidNat (𝟙 R') M`, `braidNat (𝟙 S') N` as 2-isomorphisms; each occurs twice
on the right side, once with each exponent, and not on the left side. No syllepsis, no unit trivialization of the braiding.

**Proof.** `HeadSourceCellsLowerSquareAbstract.square_abs`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.SourceCellsLowerSquareAbstract`; any bicategory, one letter per 1-cell and per cell):
both sides are brought to one normal form — the 2-isomorphism `φ : ĉ_R ⊙ (M ⊗ U_{R'}) ≅ x′` (`braidNat (𝟙 R') M` inverted behind `c_R`); the
cells `lunitInvTensor S R'`, the naturality of `L•` at `x′`, `k6Gen ĉ_S S R'`; k12; a chain of tensorators.
(1) Left side. k2–k8 are the cells of the landed extraction `coevExtract ĉ_R ĉ_S M`
(`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevGen`). By the landed `coevExtract_eq_pext`
(`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevExtractEq`) it is the prefix extraction `pext` at the composite prefix
`ĉ_R ⊙ (M ⊗ U_{R'})` followed by two tensorators; `pext` is natural in its prefix (the landed `pext_natural`, at `φ`), and `pext x′ ĉ_S` is
its four cells (`pext_hom`; both in `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPext`).
(2) Right side. `headThetaN dR dS N` is the square `n = headBoxCross dS N : c″ ⊙ b_{S',R} ≅ ĉ_S ⊙ (N ⊗ U_{S'})` lifted twice, into the strands
`(− ⊗ U_S) ⊗ U_{R'}` (by `rfl`). The cells of `a•` past `c″` (in `headLowerCells`) and past `b_{S',R}` (in `headFrameB`) are exchanged for the
cells of `a•` past `ĉ_S` and past `N ⊗ U_{S'}` (k12) along that square, by the landed `k6Gen_cube`
(`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesConvCubes`). `υ_I` of `sourcePassLowerFin` meets `υ_I⁻¹` of
`neckBridgeHead` after one interchange. The other cells enter by their texts (unfolding and re-bracketing).
(3) The two chains of tensorators agree: `MonoidalBicategory.headSourceCellsLower_tensorators`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.SourceCellsLowerSquareLetters`); there `φ` and `n` cancel against the two boxes of
`neckBoxes`.
(4) The two sides of the proposition are unfolded (`headSourceChainLower`, `ShadowEvents.headSourceChain`) and compared with the two sides
of `square_abs` by the tactic `bicategory` (re-bracketing only).

**Source.** No document states it. The square is a block of the head square of the bridge between the mirror necklace and the lower
necklace, in the direct route for the weak big square: `kappaHeadSquarePrime_of_squares` (the statement module) gives
`KappaHeadSquarePrime dR dS M N` from seven block squares, this one among them, and the source pass square.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S) (M : R ⟶ S) (N : S ⟶ R)

/-- **(RB), the source cells of the lower opening** (PROVED). Raw events, no syllepsis, no unit trivialization, no triangle 2-cell. -/
theorem headSourceCellsLowerSquare : HeadSourceCellsLowerSquare dR dS M N := by
  unfold HeadSourceCellsLowerSquare
  have key := Cattrace.HeadSourceCellsLowerSquareAbstract.square_abs
    -- the cells of the left side
    (k2Gen dR.dual M).hom (k3Gen (dS.coev ≫ braid dS.dual S) M dR.dual).hom (lunitInvTensor R dR.dual).hom
    (lunitInvNaturalityWeak (dR.coev ≫ braid dR.dual R)).hom (k6Gen (dS.coev ≫ braid dS.dual S) R dR.dual).hom
    (unitBlockMerge (dS.coev ≫ braid dS.dual S) (dR.coev ≫ braid dR.dual R)).hom
    (k8Gen (S ⊗ dS.dual) M dR.dual).hom (k6Gen (N ⊗ₘ 𝟙 dS.dual) S dR.dual).hom
    (unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom
    -- φ and the four cells of the prefix extraction at x′
    ((α_ dR.coev (braid dR.dual R) (M ⊗ₘ 𝟙 dR.dual)).hom ≫ dR.coev ◁ (braidNat (𝟙 dR.dual) M).inv ≫
      (α_ dR.coev (𝟙 dR.dual ⊗ₘ M) (braid dR.dual S)).inv)
    (lunitInvTensor S dR.dual).hom (lunitInvNaturalityWeak (headSrc dR M ≫ braid dR.dual S)).hom
    (k6Gen (dS.coev ≫ braid dS.dual S) S dR.dual).hom
    -- the tensorators of the left side
    (blockUnitMerge (dS.coev ≫ braid dS.dual S) (dR.coev ≫ braid dR.dual R))
    (blockInterchange (dS.coev ≫ braid dS.dual S) (headSrc dR M ≫ braid dR.dual S))
    (tensorLeftComp (S ⊗ dS.dual) (dR.coev ≫ braid dR.dual R) (M ⊗ₘ 𝟙 dR.dual))
    ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (S ⊗ dS.dual)))
      (α_ dR.coev (braid dR.dual R) (M ⊗ₘ 𝟙 dR.dual) ≪≫ whiskerLeftIso dR.coev (braidNat (𝟙 dR.dual) M).symm ≪≫
        (α_ dR.coev (𝟙 dR.dual ⊗ₘ M) (braid dR.dual S)).symm)))
    -- the landed extraction and the prefix extractions
    (coevExtract (dR.coev ≫ braid dR.dual R) (dS.coev ≫ braid dS.dual S) M).hom
    (pext ((dR.coev ≫ braid dR.dual R) ≫ (M ⊗ₘ 𝟙 dR.dual)) (dS.coev ≫ braid dS.dual S)).hom
    (pext (headSrc dR M ≫ braid dR.dual S) (dS.coev ≫ braid dS.dual S)).hom
    -- the cells of the right side
    (headThetaN dR dS N).inv
    ((α_ dR.coev (𝟙 dR.dual ⊗ₘ M) (braid dR.dual S)).hom ▷
        ((lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ ((headSrc dS N ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ (headLowerCells dR dS M N).hom)
    (sourcePassLowerFin (headSrc dR M) (headSrc dS N)).hom (headFrameB dR dS).hom (headSrcSplit dR dS M N).hom
    (neckBridgeHead dS dR N M).hom
    (rightStrandLift (rightStrandLift (headBoxCross dS N) S) dR.dual)
    (rightStrandLift (headBoxCross dS N) (S ⊗ dR.dual))
    (k6Gen (headSrc dS N) S dR.dual).hom (unitBlockMerge (headSrc dS N) (headSrc dR M ≫ braid dR.dual S)).hom
    (Swallowtail.lunitInvIsoRunitInv (B := B)) (sourcePassSplit (headSrc dR M) (headSrc dS N)).hom
    (k6Gen (braid dS.dual R) S dR.dual).hom (unitBlockMerge (braid dS.dual R) (braid dR.dual S)).hom
    (neckBoxes dS.dual dR.dual N M).hom (neckSrc dS dR).hom
    -- hCE: the text of the landed extraction
    (by
      simp only [coevExtract, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
      bicategory)
    -- hCEP: the landed `coevExtract_eq_pext`
    (by
      rw [coevExtract_eq_pext]
      bicategory)
    -- hnat: the landed `pext_natural`
    (pext_natural _ (dS.coev ≫ braid dS.dual S))
    -- hPX': the text of `pext`
    (by
      rw [pext_hom]
      bicategory)
    -- hθ: `headThetaN` is the square `headBoxCross` lifted twice
    rfl
    -- hhlc: the text of `headLowerCells`
    (by
      simp only [headLowerCells, sourcePassSourceCellsLower, k6Gen, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
        Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
      bicategory)
    -- hfin: the text of `sourcePassLowerFin`
    rfl
    -- hBf: the text of `headFrameB`
    (by
      simp only [headFrameB, k6Gen, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
        whiskerRightIso_hom]
      bicategory)
    -- hnbh: the text of `neckBridgeHead`
    (by
      simp only [neckBridgeHead, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
        whiskerRightIso_hom]
      bicategory)
    -- hcube: the landed `k6Gen_cube` along `headBoxCross dS N`
    (k6Gen_cube (headBoxCross dS N) S dR.dual)
    -- hT: the identity of tensorators
    (headSourceCellsLower_tensorators dS.coev (braid dS.dual S) (N ⊗ₘ 𝟙 dS.dual) (𝟙 dS.dual ⊗ₘ N) (braid dS.dual R)
      (braidNat (𝟙 dS.dual) N).hom dR.coev (braid dR.dual R) (M ⊗ₘ 𝟙 dR.dual) (𝟙 dR.dual ⊗ₘ M) (braid dR.dual S)
      (braidNat (𝟙 dR.dual) M).hom (headBoxCross dS N)
      (α_ dR.coev (braid dR.dual R) (M ⊗ₘ 𝟙 dR.dual) ≪≫ whiskerLeftIso dR.coev (braidNat (𝟙 dR.dual) M).symm ≪≫
        (α_ dR.coev (𝟙 dR.dual ⊗ₘ M) (braid dR.dual S)).symm)
      rfl
      (by simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, Category.assoc])
      (sourcePassSplit (headSrc dR M) (headSrc dS N)).hom (headSrcSplit dR dS M N).hom
      (neckBoxes dS.dual dR.dual N M).hom (neckSrc dS dR).hom rfl rfl rfl rfl)
  -- the two sides of `key` between the words of the statement (re-bracketed at both ends)
  have key' := congrArg
    (fun t : (dR.coev ≫ braid dR.dual R) ≫ (M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual) ≫
          (((dS.coev ≫ braid dS.dual S) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ⟶
        lunitInv (unitObj B) ≫ ((dS.coev ≫ braid dS.dual S) ⊗ₘ (dR.coev ≫ braid dR.dual R)) ≫
          ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual =>
      𝟙 (dR.coev ≫ braid dR.dual R ≫ (M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual) ≫
          (((dS.coev ≫ braid dS.dual S) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ⊗≫ t ⊗≫
        𝟙 ((lunitInv (unitObj B) ≫ ((dS.coev ≫ braid dS.dual S) ⊗ₘ (dR.coev ≫ braid dR.dual R)) ≫
          ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ assocInv (R ⊗ dS.dual) S dR.dual)) key
  beta_reduce at key'
  apply Iso.ext
  simp only [headSourceChainLower, ShadowEvents.headSourceChain, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine Eq.trans ?_ (key'.trans ?_) <;> bicategory

end ShadowEventsUpper

end Cattrace
