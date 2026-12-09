import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Cut
import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Frame
import Cattrace.Bicategory.Monoidal.Weak.SourcePass.Cells
import Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.SourceCellsMirrorSquareAbstract
import Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.SourceCellsMirrorSquareTensorator
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaHalfOpen
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevExtractEqMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPextMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevGenMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotCellsComp2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockUnitMergeComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitBlockMergeComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCells2
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.StrongTransWhisker
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The source cells of the mirror opening are the source cells of the source pass at the sources with the boxes read in

One theorem, proved, no `sorry` (proved by SHEAF G2 hand fc for G4, 2026-12-02):

`headSourceCellsMirrorSquare : HeadSourceCellsMirrorSquare dR dS M N`.

The proposition is that of its statement module, unchanged (`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Cut`), one of the
block squares into which that module cuts the head square of the bridge: for raw upper events `dR`, `dS` and boxes `M : R ⟶ S`,
`N : S ⟶ R`, the chain `headSourceChain dR dS M N` — the cells k2°, k3°, k4°–k8°, k12°, k13° of the mirror opening, from the word
`c_R ⊙ (U_{R'} ⊗ M) ⊙ (U_{R'} ⊗ R•_S) ⊙ (U_{R'} ⊗ (U_S ⊗ c_S)) ⊙ (U_{R'} ⊗ (U_S ⊗ (U_{S'} ⊗ N)))` to the word
`R•_I ⊙ (c_R ⊗ c_S) ⊙ ((U_{R'} ⊗ M) ⊗ (U_{S'} ⊗ N)) ⊙ a_{R',S,S'⊗R}` — equals the tensorator `headMergeN`, then
`sourcePassSourceCells (headSrc dR M) (headSrc dS N)` (`Cattrace.Bicategory.Monoidal.Weak.SourcePass.Cells`: the same
source cells at arbitrary sources, here `c_M = c_R ⊙ (U_{R'} ⊗ M)` and `c″ = c_S ⊙ (U_{S'} ⊗ N)`), then the tensorator
`headSrcSplit dS dR N M` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Frame`). Structure cells of `⊗` at arbitrary 1-cells: no
braiding, no syllepsis, no unit trivialization of the braiding, no triangle 2-cell of the events.

**The class.** The theorem binds `SymmetricMonoidalBicategoryWeak`, the class of the statement module. The landed theorems cited in
steps 2 and 3 below are stated over `MonoidalBicategoryWeak`; of the events only the sources `dR.coev`, `dS.coev` enter, as 1-cells.

**Proof.**

1. The cells k2°–k8° of the events are the generic cells of the extraction `coevExtractMirror c_R c_S M`
   (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevGenMirror`): `k2MirrorGen`, `k8MirrorGen`
   (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCells2`), `k3MirrorGen`
   (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCells`), `runitInvTensor`, the pseudonaturality of `R•` at `c_R`,
   `k16Gen` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells`) and `blockUnitMerge`; k12° is
   `k16Gen R' S (U_{S'} ⊗ N)`. Each identification is definitional, except k2°, which is unfolded through `tensorLeft_mapComp_eq`.
2. `coevExtractMirror_eq_pext` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevExtractEqMirror`): the
   extraction at `M` is the prefix extraction `pextMirror` at the composite prefix `c_M`
   (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPextMirror`, with its form `pextMirror_hom`), followed by the
   tensorator `tensorRightComp c_R (U_{R'} ⊗ M)` inverted and the merge `unitBlockMerge c_R c_S` — the source cells are natural in the
   first source along `M`.
3. On the other side the source cells are natural in the second source along `U_{S'} ⊗ N`: the cell of `a` at the composite source
   `c″` is the paste of the cells at `c_S` and at the box (`k16Gen_comp`,
   `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotCellsComp2`); the merge `blockUnitMerge c_M c″` splits at it
   (`blockUnitMerge_comp_right`, `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockUnitMergeComp`); the merge
   `unitBlockMerge c_M c_S` splits at the composite prefix (`unitBlockMerge_comp_left`,
   `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitBlockMergeComp`); the merge `blockUnitMerge c_M c_S` is the interchange
   followed by `unitBlockMerge c_M c_S` (the definition of `blockInterchange`); and the tensorator is associative
   (`compTensorRightId_compTensorLeftId_mapComp`,
   `Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.SourceCellsMirrorSquareTensorator`).
4. The pasting `KappaHeadSourceCellsMirrorAbstract.sourceCellsMirror_abs` (any bicategory, one letter per 1-cell and per cell;
   `Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.SourceCellsMirrorSquareAbstract`): two inverse pairs of tensorators and
   five interchanges. The tactic `bicategory` proves the re-bracketings between the words of the statement and its right-nested words.

**Source.** No document states it; the proposition is a comparison of two pastings of this formalization.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory Cattrace.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S) (M : R ⟶ S) (N : S ⟶ R)

/-- **The source cells of the mirror opening** (PROVED). Raw events, no braiding, no syllepsis, no triangle 2-cell. -/
theorem headSourceCellsMirrorSquare : HeadSourceCellsMirrorSquare dR dS M N := by
  unfold HeadSourceCellsMirrorSquare
  -- (1) the cells of the mirror opening are the generic cells
  have e2 : k2Mirror dR M = k2MirrorGen dR.dual M := by
    ext
    simp only [k2Mirror, k2MirrorGen, postcompNaturality, Iso.trans_hom, tensorLeft_mapComp_eq]
    rfl
  have e3 : k3Mirror dR dS M = k3MirrorGen dR.dual dS.coev M := rfl
  have e5 : k5Mirror dR = runitInvNaturalityWeak dR.coev := rfl
  have e6 : k6Mirror dR dS = k16Gen dR.dual R dS.coev := rfl
  have e8 : k8Mirror dR dS M = k8MirrorGen dR.dual M (dS.dual ⊗ S) := rfl
  have e12 : k12Mirror dR dS N = k16Gen dR.dual S (𝟙 dS.dual ⊗ₘ N) := rfl
  have rowL : (headSourceChain dR dS M N).hom =
      𝟙 _ ⊗≫ (coevExtractMirror dR.coev dS.coev M).hom ▷ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ N))) ⊗≫
        (runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S))) ◁
          (k16Gen dR.dual S (𝟙 dS.dual ⊗ₘ N)).hom ⊗≫
        (runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev)) ◁
          (blockUnitMerge (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N)).hom ▷ assoc dR.dual S (dS.dual ⊗ R) ⊗≫
        𝟙 (halfOpenHeadMirror dR dS M N ≫ assoc dR.dual S (dS.dual ⊗ R)) := by
    simp only [headSourceChain, coevExtractMirror, e2, e3, e5, e6, e8, e12, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  -- the source cells at the sources with the boxes read in, in the same generic cells
  have f3 : (DualPair.runitInvNat (headSrc dR M)).inv = (runitInvNaturalityWeak (dR.coev ≫ (𝟙 dR.dual ⊗ₘ M))).hom := rfl
  have f4 : (assocNat (𝟙 dR.dual) (𝟙 S) (headSrc dS N)).symm ≪≫
        whiskerRightIso (tensorIdLeft dR.dual S (headSrc dS N)) (assoc dR.dual S (dS.dual ⊗ R)) =
      k16Gen dR.dual S (dS.coev ≫ (𝟙 dS.dual ⊗ₘ N)) := rfl
  have rowR : (sourcePassSourceCells (headSrc dR M) (headSrc dS N)).hom =
      𝟙 _ ⊗≫
        (dR.coev ≫ (𝟙 dR.dual ⊗ₘ M)) ◁
          (runitInvTensor dR.dual S).hom ▷ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (dS.coev ≫ (𝟙 dS.dual ⊗ₘ N)))) ⊗≫
        (runitInvNaturalityWeak (dR.coev ≫ (𝟙 dR.dual ⊗ₘ M))).hom ▷
          (assoc dR.dual S (unitObj B) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (dS.coev ≫ (𝟙 dS.dual ⊗ₘ N))))) ⊗≫
        (runitInv (unitObj B) ≫ ((dR.coev ≫ (𝟙 dR.dual ⊗ₘ M)) ⊗ₘ 𝟙 (unitObj B))) ◁
          (k16Gen dR.dual S (dS.coev ≫ (𝟙 dS.dual ⊗ₘ N))).hom ⊗≫
        runitInv (unitObj B) ◁
          (blockUnitMerge (dR.coev ≫ (𝟙 dR.dual ⊗ₘ M)) (dS.coev ≫ (𝟙 dS.dual ⊗ₘ N))).hom ▷
            assoc dR.dual S (dS.dual ⊗ R) ⊗≫
        𝟙 ((runitInv (unitObj B) ≫ (headSrc dR M ⊗ₘ headSrc dS N)) ≫ assoc dR.dual S (dS.dual ⊗ R)) := by
    unfold sourcePassSourceCells
    rw [f4]
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, f3, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  -- (3) the facts at the composite sources
  have hBI : (blockInterchange (dR.coev ≫ (𝟙 dR.dual ⊗ₘ M)) dS.coev).inv ≫
        (unitBlockMerge (dR.coev ≫ (𝟙 dR.dual ⊗ₘ M)) dS.coev).hom =
      (blockUnitMerge (dR.coev ≫ (𝟙 dR.dual ⊗ₘ M)) dS.coev).hom := by
    simp only [blockInterchange, Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hTC := compTensorRightId_compTensorLeftId_mapComp dR.coev dS.coev (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N)
  -- (4) the abstract pasting
  have key := Cattrace.KappaHeadSourceCellsMirrorAbstract.sourceCellsMirror_abs
    (m2 := runitInvTensor dR.dual S) (m3 := runitInvNaturalityWeak (dR.coev ≫ (𝟙 dR.dual ⊗ₘ M)))
    (KC := k16Gen dR.dual S dS.coev) (KCG := k16Gen dR.dual S (dS.coev ≫ (𝟙 dS.dual ⊗ₘ N)))
    (K := k16Gen dR.dual S (𝟙 dS.dual ⊗ₘ N))
    (HM := tensorLeftComp dR.dual (𝟙 S ⊗ₘ dS.coev) (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≪≫
      (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 dR.dual)) (tensorLeftComp S dS.coev (𝟙 dS.dual ⊗ₘ N))))
    (TL := tensorLeftComp (dR.dual ⊗ S) dS.coev (𝟙 dS.dual ⊗ₘ N))
    (BI := (blockInterchange (dR.coev ≫ (𝟙 dR.dual ⊗ₘ M)) dS.coev).symm)
    (BU := blockUnitMerge (dR.coev ≫ (𝟙 dR.dual ⊗ₘ M)) dS.coev)
    (BUG := blockUnitMerge (dR.coev ≫ (𝟙 dR.dual ⊗ₘ M)) (dS.coev ≫ (𝟙 dS.dual ⊗ₘ N)))
    (UBM := unitBlockMerge (dR.coev ≫ (𝟙 dR.dual ⊗ₘ M)) dS.coev)
    (CT := compTensorLeftId (dR.coev ≫ (𝟙 dR.dual ⊗ₘ M)) dS.coev (𝟙 dS.dual ⊗ₘ N))
    (T := tensorRightComp dR.coev (𝟙 dR.dual ⊗ₘ M) (dS.dual ⊗ S)) (UB := unitBlockMerge dR.coev dS.coev)
    (CR := compTensorRightId dS.coev dR.coev (𝟙 dR.dual ⊗ₘ M))
    (U13 := blockUnitMerge (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N)) (SP := headSrcSplit dS dR N M)
    (hKCG := by
      rw [k16Gen_comp dR.dual S dS.coev (𝟙 dS.dual ⊗ₘ N)]
      simp only [Iso.trans_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv]
      bicategory)
    (hBUG := by
      rw [blockUnitMerge_comp_right (dR.coev ≫ (𝟙 dR.dual ⊗ₘ M)) dS.coev (𝟙 dS.dual ⊗ₘ N)]
      bicategory)
    (hBU := by
      rw [← hBI]
      simp only [Iso.symm_hom]
      bicategory)
    (hUBM := by
      rw [unitBlockMerge_comp_left dR.coev (𝟙 dR.dual ⊗ₘ M) dS.coev]
      bicategory)
    (hTC := by
      have h := congrArg (fun θ =>
        𝟙 ((dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))) ⊗≫ θ ⊗≫
          𝟙 ((dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)))) hTC
      beta_reduce at h
      refine Eq.trans ?_ (h.trans ?_)
      · simp only [headSrcSplit]
        bicategory
      · bicategory)
  have key' := congrArg (fun θ =>
    𝟙 (dR.coev ≫ headMirrorFactors dR dS M N) ⊗≫ θ ⊗≫
      𝟙 (halfOpenHeadMirror dR dS M N ≫ assoc dR.dual S (dS.dual ⊗ R))) key
  beta_reduce at key'
  apply Iso.ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [rowL, rowR, coevExtractMirror_eq_pext, pextMirror_hom]
  simp only [headMergeN, whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom] at key' ⊢
  refine Eq.trans ?_ (key'.trans ?_) <;> bicategory

end ShadowEventsUpper

end Cattrace
