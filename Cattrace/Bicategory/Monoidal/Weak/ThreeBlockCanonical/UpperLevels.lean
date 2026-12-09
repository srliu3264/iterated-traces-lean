import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.Upper
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCellsUpper
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningUpper
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracket
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCells2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells

/-!
# The level isomorphisms of the canonical upper opening (part module of `def_three_block_canonical_forms_upper`)

The mirror of `Weak.ThreeBlockCanonical.LowerLevels` under the design's dictionary (CANONICAL_FORMS.md v3.3 §5: the dual on the LEFT,
`a ↔ a•`, `L ↔ R`, `b_{X,Y} ↔ b_{Y,X}`, the slot `U_{P⊗P'} ⊗ (−)` ↔ `(−) ⊗ U_{P'⊗P}`, every landed cell ↔ its `…Mirror`): DAG node
`def_three_block_canonical_forms_upper`, `lean.parts` — the genuine isomorphisms between the level words of `…ThreeBlockCanonical.Upper`:
`splitIsoMirror`, `coevLevelMirror`, `boxLevelMirror`, `evalLevelTopMirror`, `evalLevelBotMirror`, and the canonical openings `canonicalOpenMirror`,
`canonicalOpenBotMirror`. Every cell is one of the landed mirror cells of `ShadowRearrangementUpper` (k1°-k20°), `ShadowThreeBlockOpeningCellsUpper`
(w*°, `innerOpenMirror`, `closeOpenMirror`, `strandShift*Mirror`), `ShadowThreeBlockOpeningUpper` (`omegaTopTailMirror`, `omegaBotTailMirror`),
`Strands` (the upper skeletons) or the mirror toolkit bricks (`KappaMirrorGenericCells`, `KappaMirrorGenericCells2`), glued by `≪⊗≫` RIGHT-NESTED
exactly as the lower file glues (see its header; this header lists only what differs). Over `[SymmetricMonoidalBicategoryWeak B]`, at `j = 1`,
upper shadow data. Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14, read for the upper side; steps S1°-S3° of
`lem_shadow_three_block_openings_agree_upper_weak`.

## Gluing differences from the lower file
* `splitIsoMirror`: `eqToIso (mirrorShadowFunctor_obj …)` (`Sh°_R` unfolded: `C'_R ⊙ (U_{R'} ⊗ box) ⊙ b_{R',R} ⊙ E'_R`), `k1Mirror dR dP (M ⊙ T_S ⊙ N) Q`, `w1Mirror dR dS M N`.
* `evalTailUpper dR dS` (k14°-k20° of `kappaMirror` as one cell): `k14Mirror`, `pentagonInvPairMirror S S' R R'`, `k16Mirror`, `leftTwoUnitorAssocInv R R'`,
  `k18Mirror`, `blockUnitMerge E'_S E'_R`, `unitorsAgreeIso` (not inverted upstairs), ending at `cyclicShiftMirror R R' S S' ⊙ (E'_S ⊗ E'_R) ⊙ R_I`.
* `evalCloseTopMirror`: the `P`-closing `U_{R'} ⊗ blockCloseMirror dP R` split by `tensorLeftComp⁻¹` twice (the slot is on the left upstairs), `evalTailUpper dR dP`,
  `omegaTopTailMirror`, then `(tensorFun B).map₂Iso (closeRebracketMirror⁻¹ ×ₘ refl)` and `tensorRightComp⁻¹` splitting `(−) ⊗ U_{R⊗R'}` into the skeleton's cells.
* `evalCloseBotMirror` (five sub-isos as downstairs): `slotCloseSplitMirror` (`tensorLeftComp⁻¹` inside `U_{R'} ⊗ (−)`, `tensorRightComp⁻¹` outside); `slotToCarriedMirror`
  (`k8MirrorGen R' g Bx°`⁻¹ ×3 moving `a_{R',−,Bx°}` first, then inside `U_{R'} ⊗ (−)`: `pentagonInvPairMirror S S' P Bx°` split by `tensorLeftComp⁻¹` ×3, `k6Gen E'_S P Bx°`
  — rightB's remark: the mirror of `k16Gen` IS `k6Gen` — and `leftTwoUnitorAssocInv P Bx°`, each in a `tensorLeftComp ≪≫ map₂Iso ≪≫ tensorLeftComp⁻¹` sandwich);
  `boxPastCloseMirror` (`k9MirrorGen`, `k10MirrorGen E'_S`, `k11MirrorGen S S'` at `f° = blockCloseMirror dP R`); `prefixRegroupMirror` (`pentShiftRight R' S (S'⊗P) Bx°`,
  the cancelled `(U ⊗ a•) ⊙ (U ⊗ a)` by `tensorLeftComp ≪≫ map₂Iso (refl ×ₘ assocCounit) ≪≫ mapId`, `k16Gen R' S −` twice — the mirror of `k6Gen`); then `evalTailUpper dR dS`,
  `omegaBotTailMirror`, `botAssemblyMirror⁻¹` (the word being `cyclicShiftThreeMirrorFirst ⊙ evaluations`).
* `coevLevelMirror = coevMovePMirror ≪≫ coevMoveSMirror`, `boxLevelMirror = boxMoveNMirror ≪≫ boxMoveQMirror` (text generated as downstairs): the slot is the RIGHT
  factor `(−) ⊗ U_{P'⊗P}` (lifts by `tensorRightComp`, the cells through `C'_P`… through `C'_R` by `compTensorRightId`/`tensorIdCompRight`), the cells are rightB's
  `k2MirrorGen R'`, `k3MirrorGen R' C'_P`, `k8MirrorGen R' − (P'⊗P)` (first factor first), `k9/k10/k11/k12MirrorGen`, the joins `blockUnitMerge`, the passive block by
  `blockInterchange⁻¹` as `omegaTopOpenRestMirror`; merges by `tensorRightComp₃`/`tensorLeftComp₃`.
* `canonicalOpenMirror`, `canonicalOpenBotMirror`: the five levels with `assemblyTopMirror`/`assemblyBotMirror` of Upper.lean.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- `splitIsoMirror : Cl°_1 ≅ W1°`: `Sh°_R` unfolded, (k1°) at the outer block `(F, T_P, Q)`, (w1°) at `F`. Mirror of `splitIso`. -/
def splitIsoMirror : closedFormMirror dR dS dP M N Q ≅ splitWordMirror dR dS dP M N Q :=
  eqToIso (mirrorShadowFunctor_obj dR ((M ≫ (dS.T ≫ N)) ≫ (dP.T ≫ Q))) ≪⊗≫
    whiskerLeftIso dR.coev (whiskerRightIso (k1Mirror dR dP (M ≫ (dS.T ≫ N)) Q) (braid dR.dual R ≫ dR.ev)) ≪⊗≫
    whiskerLeftIso dR.coev (whiskerRightIso (w1Mirror dR dS M N)
      ((𝟙 dR.dual ⊗ₘ runitInv P) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫
        (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫
    Iso.refl _

/-! ### The evaluation of one pair at the bare strand, upper side -/

/-- The evaluation tail of a pair `S` inside the pair `R`, the group (k14°)-(k20°) of `kappaMirror` as ONE cell: `a_{R',S,S'⊗R} ⊙ (U ⊗ a•_{S,S',R})
⊙ (U ⊗ (E'_S ⊗ U_R)) ⊙ (U ⊗ L_R) ⊙ b_{R',R} ⊙ E'_R ≅ P°_{R,S} ⊙ (E'_S ⊗ E'_R) ⊙ R_I`. Mirror of `evalTailLower`. -/
def evalTailUpper {R S : B} (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) :
    assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫
        (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev ≅
      cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    -- k14°
    whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R)) (whiskerRightIso (k14Mirror dR dS) dR.ev) ≪⊗≫
    -- k15°
    whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
      (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R)))
        (whiskerRightIso (pentagonInvPairMirror S dS.dual R dR.dual)
          (((dS.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev))) ≪⊗≫
    -- k16°
    whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
      (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R)))
        (whiskerLeftIso (assoc S (dS.dual ⊗ R) dR.dual)
          (whiskerLeftIso (𝟙 S ⊗ₘ assoc dS.dual R dR.dual)
            (whiskerLeftIso (assocInv S dS.dual (R ⊗ dR.dual))
              (whiskerRightIso (k16Mirror dR dS) ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)))))) ≪⊗≫
    -- k17°
    whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
      (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R)))
        (whiskerLeftIso (assoc S (dS.dual ⊗ R) dR.dual)
          (whiskerLeftIso (𝟙 S ⊗ₘ assoc dS.dual R dR.dual)
            (whiskerLeftIso (assocInv S dS.dual (R ⊗ dR.dual))
              (whiskerLeftIso (dS.ev ⊗ₘ 𝟙 (R ⊗ dR.dual))
                (whiskerRightIso (leftTwoUnitorAssocInv R dR.dual) dR.ev)))))) ≪⊗≫
    -- k18°
    whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
      (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R)))
        (whiskerLeftIso (assoc S (dS.dual ⊗ R) dR.dual)
          (whiskerLeftIso (𝟙 S ⊗ₘ assoc dS.dual R dR.dual)
            (whiskerLeftIso (assocInv S dS.dual (R ⊗ dR.dual))
              (whiskerLeftIso (dS.ev ⊗ₘ 𝟙 (R ⊗ dR.dual)) (k18Mirror dR)))))) ≪⊗≫
    -- k19°
    whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
      (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R)))
        (whiskerLeftIso (assoc S (dS.dual ⊗ R) dR.dual)
          (whiskerLeftIso (𝟙 S ⊗ₘ assoc dS.dual R dR.dual)
            (whiskerLeftIso (assocInv S dS.dual (R ⊗ dR.dual))
              (whiskerRightIso (blockUnitMerge dS.ev dR.ev) (lunit (unitObj B))))))) ≪⊗≫
    -- k20°
    whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
      (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R)))
        (whiskerLeftIso (assoc S (dS.dual ⊗ R) dR.dual)
          (whiskerLeftIso (𝟙 S ⊗ₘ assoc dS.dual R dR.dual)
            (whiskerLeftIso (assocInv S dS.dual (R ⊗ dR.dual))
              (whiskerLeftIso (dS.ev ⊗ₘ dR.ev) unitorsAgreeIso))))) ≪⊗≫
    Iso.refl _

/-! ### W3° → W4°: the evaluations collected in the top order -/

/-- The common prefix of W3° and W4°: `R•_I ⊙ (R•_I ⊗ U_I) ⊙ ((C'_R ⊗ C'_S) ⊗ C'_P) ⊙ (((U_{R'} ⊗ M) ⊗ (U_{S'} ⊗ N)) ⊗ (U_{P'} ⊗ Q))`. -/
abbrev levelPrefixMirror : unitObj B ⟶ ((dR.dual ⊗ S) ⊗ (dS.dual ⊗ P)) ⊗ (dP.dual ⊗ R) :=
  runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫
    (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))

/-- `closingWordMirror ≅ closedSkeletonTopMirror ⊙ ((E'_S ⊗ E'_P) ⊗ E'_R) ⊙ (R_I ⊗ U_I) ⊙ R_I`. Mirror of `evalCloseTop`. -/
def evalCloseTopMirror :
    closingWordMirror dR dS dP ≅
      closedSkeletonTopMirror R dR.dual P dP.dual S dS.dual ≫ ((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫
        (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    -- the closing word of `P` split into its three slot factors
    whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R))
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R))
        (whiskerLeftIso (assoc dR.dual P (dP.dual ⊗ R))
          (whiskerRightIso (tensorLeftComp dR.dual (assocInv P dP.dual R) ((dP.ev ⊗ₘ 𝟙 R) ≫ lunit R)).symm
            (braid dR.dual R ≫ dR.ev)))) ≪⊗≫
    whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R))
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R))
        (whiskerLeftIso (assoc dR.dual P (dP.dual ⊗ R))
          (whiskerLeftIso (𝟙 dR.dual ⊗ₘ assocInv P dP.dual R)
            (whiskerRightIso (tensorLeftComp dR.dual (dP.ev ⊗ₘ 𝟙 R) (lunit R)).symm
              (braid dR.dual R ≫ dR.ev))))) ≪⊗≫
    -- k14°-k20° at the pair `P`
    whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R))
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) (evalTailUpper dR dP)) ≪⊗≫
    -- the closing word of `S` through the shift and closed
    whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) (omegaTopTailMirror dR dS dP) ≪⊗≫
    -- the regrouping read back as the skeleton's cells
    whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R))
      (whiskerLeftIso (cyclicShiftMirror R dR.dual (S ⊗ (dS.dual ⊗ P)) dP.dual)
        (whiskerRightIso
          ((tensorFun B).map₂Iso (Iso.prod (closeRebracketMirror P dP.dual S dS.dual).symm (Iso.refl (𝟙 (R ⊗ dR.dual)))))
          (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)))) ≪⊗≫
    whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R))
      (whiskerLeftIso (cyclicShiftMirror R dR.dual (S ⊗ (dS.dual ⊗ P)) dP.dual)
        (whiskerRightIso
          (tensorRightComp (assocInv S dS.dual P ⊗ₘ 𝟙 dP.dual) (assoc (S ⊗ dS.dual) P dP.dual) (R ⊗ dR.dual)).symm
          (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)))) ≪⊗≫
    Iso.refl _

/-- `evalLevelTopMirror : W3° ≅ W4°` (top order): `evalCloseTopMirror` whiskered after the common prefix. Mirror of `evalLevelTop`. -/
def evalLevelTopMirror : boxWordMirror dR dS dP M N Q ≅ evalWordTopMirror dR dS dP M N Q :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (evalCloseTopMirror dR dS dP))))

/-! ### W1° → W2° and W2° → W3° (CELL_ORDER.md §1-§2 mirrored) -/

/-- CELL_ORDER §1a mirrored: the coevaluation of `P` to the front at the seven factors of `F°` (25 cells): `k2MirrorGen` at f₇ … f₁, `k3MirrorGen dP.coev`
at f₇ … f₁, `runitInvTensor R' R`, `k5Mirror dR`, `k6Mirror dR dP`, `blockUnitMerge C'_R C'_P`, `k8MirrorGen (−) (P' ⊗ P)` at f₁ … f₇ (first factor
first, as adjacency forces). Mirror of `coevMoveP`. -/
def coevMovePMirror :
    splitWordMirror dR dS dP M N Q ≅
      runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dP.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ runitInv S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ lunit S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev :=
  Iso.refl _ ≪⊗≫
    -- k2MirrorGen at f°7
    whiskerLeftIso (dR.coev) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M)) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ runitInv S)) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev))) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S)) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S))) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ lunit S)) (whiskerRightIso (k2MirrorGen dR.dual N) ((𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)))))))) ≪⊗≫
    -- k2MirrorGen at f°6
    whiskerLeftIso (dR.coev) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M)) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ runitInv S)) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev))) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S)) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S))) (whiskerRightIso (k2MirrorGen dR.dual (lunit S)) ((𝟙 dR.dual ⊗ₘ (N ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))))))) ≪⊗≫
    -- k2MirrorGen at f°5
    whiskerLeftIso (dR.coev) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M)) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ runitInv S)) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev))) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S)) (whiskerRightIso (k2MirrorGen dR.dual (dS.ev ⊗ₘ 𝟙 S)) ((𝟙 dR.dual ⊗ₘ (lunit S ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 dR.dual ⊗ₘ (N ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)))))) ≪⊗≫
    -- k2MirrorGen at f°4
    whiskerLeftIso (dR.coev) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M)) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ runitInv S)) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev))) (whiskerRightIso (k2MirrorGen dR.dual (assocInv S dS.dual S)) ((𝟙 dR.dual ⊗ₘ ((dS.ev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 dR.dual ⊗ₘ (lunit S ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 dR.dual ⊗ₘ (N ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))))) ≪⊗≫
    -- k2MirrorGen at f°3
    whiskerLeftIso (dR.coev) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M)) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ runitInv S)) (whiskerRightIso (k2MirrorGen dR.dual (𝟙 S ⊗ₘ dS.coev)) ((𝟙 dR.dual ⊗ₘ (assocInv S dS.dual S ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 dR.dual ⊗ₘ ((dS.ev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 dR.dual ⊗ₘ (lunit S ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 dR.dual ⊗ₘ (N ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)))) ≪⊗≫
    -- k2MirrorGen at f°2
    whiskerLeftIso (dR.coev) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M)) (whiskerRightIso (k2MirrorGen dR.dual (runitInv S)) ((𝟙 dR.dual ⊗ₘ ((𝟙 S ⊗ₘ dS.coev) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 dR.dual ⊗ₘ (assocInv S dS.dual S ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 dR.dual ⊗ₘ ((dS.ev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 dR.dual ⊗ₘ (lunit S ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 dR.dual ⊗ₘ (N ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫
    -- k2MirrorGen at f°1
    whiskerLeftIso (dR.coev) (whiskerRightIso (k2MirrorGen dR.dual M) ((𝟙 dR.dual ⊗ₘ (runitInv S ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 dR.dual ⊗ₘ ((𝟙 S ⊗ₘ dS.coev) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 dR.dual ⊗ₘ (assocInv S dS.dual S ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 dR.dual ⊗ₘ ((dS.ev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 dR.dual ⊗ₘ (lunit S ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 dR.dual ⊗ₘ (N ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫
    -- k3MirrorGen at f°7
    whiskerLeftIso (dR.coev) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ runitInv R)) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (unitObj B)))) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ (runitInv S ⊗ₘ 𝟙 (unitObj B)))) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ ((𝟙 S ⊗ₘ dS.coev) ⊗ₘ 𝟙 (unitObj B)))) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ (assocInv S dS.dual S ⊗ₘ 𝟙 (unitObj B)))) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ ((dS.ev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 (unitObj B)))) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ (lunit S ⊗ₘ 𝟙 (unitObj B)))) (whiskerRightIso (k3MirrorGen dR.dual dP.coev N) ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))))))))) ≪⊗≫
    -- k3MirrorGen at f°6
    whiskerLeftIso (dR.coev) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ runitInv R)) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (unitObj B)))) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ (runitInv S ⊗ₘ 𝟙 (unitObj B)))) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ ((𝟙 S ⊗ₘ dS.coev) ⊗ₘ 𝟙 (unitObj B)))) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ (assocInv S dS.dual S ⊗ₘ 𝟙 (unitObj B)))) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ ((dS.ev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 (unitObj B)))) (whiskerRightIso (k3MirrorGen dR.dual dP.coev (lunit S)) ((𝟙 dR.dual ⊗ₘ (N ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)))))))) ≪⊗≫
    -- k3MirrorGen at f°5
    whiskerLeftIso (dR.coev) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ runitInv R)) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (unitObj B)))) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ (runitInv S ⊗ₘ 𝟙 (unitObj B)))) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ ((𝟙 S ⊗ₘ dS.coev) ⊗ₘ 𝟙 (unitObj B)))) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ (assocInv S dS.dual S ⊗ₘ 𝟙 (unitObj B)))) (whiskerRightIso (k3MirrorGen dR.dual dP.coev (dS.ev ⊗ₘ 𝟙 S)) ((𝟙 dR.dual ⊗ₘ (lunit S ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ (N ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))))))) ≪⊗≫
    -- k3MirrorGen at f°4
    whiskerLeftIso (dR.coev) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ runitInv R)) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (unitObj B)))) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ (runitInv S ⊗ₘ 𝟙 (unitObj B)))) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ ((𝟙 S ⊗ₘ dS.coev) ⊗ₘ 𝟙 (unitObj B)))) (whiskerRightIso (k3MirrorGen dR.dual dP.coev (assocInv S dS.dual S)) ((𝟙 dR.dual ⊗ₘ ((dS.ev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ (lunit S ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ (N ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)))))) ≪⊗≫
    -- k3MirrorGen at f°3
    whiskerLeftIso (dR.coev) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ runitInv R)) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (unitObj B)))) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ (runitInv S ⊗ₘ 𝟙 (unitObj B)))) (whiskerRightIso (k3MirrorGen dR.dual dP.coev (𝟙 S ⊗ₘ dS.coev)) ((𝟙 dR.dual ⊗ₘ (assocInv S dS.dual S ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ ((dS.ev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ (lunit S ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ (N ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))))) ≪⊗≫
    -- k3MirrorGen at f°2
    whiskerLeftIso (dR.coev) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ runitInv R)) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (unitObj B)))) (whiskerRightIso (k3MirrorGen dR.dual dP.coev (runitInv S)) ((𝟙 dR.dual ⊗ₘ ((𝟙 S ⊗ₘ dS.coev) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ (assocInv S dS.dual S ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ ((dS.ev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ (lunit S ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ (N ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)))) ≪⊗≫
    -- k3MirrorGen at f°1
    whiskerLeftIso (dR.coev) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ runitInv R)) (whiskerRightIso (k3MirrorGen dR.dual dP.coev M) ((𝟙 dR.dual ⊗ₘ (runitInv S ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ ((𝟙 S ⊗ₘ dS.coev) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ (assocInv S dS.dual S ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ ((dS.ev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ (lunit S ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ (N ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫
    -- k4°: runitInvTensor
    whiskerLeftIso (dR.coev) (whiskerRightIso (runitInvTensor dR.dual R) ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ (runitInv S ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ ((𝟙 S ⊗ₘ dS.coev) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ (assocInv S dS.dual S ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ ((dS.ev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ (lunit S ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ (N ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫
    -- k5°
    whiskerRightIso (k5Mirror dR) (assoc dR.dual R (unitObj B) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.coev)) ≫ (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ (runitInv S ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ ((𝟙 S ⊗ₘ dS.coev) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ (assocInv S dS.dual S ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ ((dS.ev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ (lunit S ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ (N ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev) ≪⊗≫
    -- k6°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ 𝟙 (unitObj B))) (whiskerRightIso (k6Mirror dR dP) ((𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ (runitInv S ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ ((𝟙 S ⊗ₘ dS.coev) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ (assocInv S dS.dual S ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ ((dS.ev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ (lunit S ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ (N ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫
    -- k7°: blockUnitMerge
    whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockUnitMerge dR.coev dP.coev) (assoc dR.dual R (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ (runitInv S ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ ((𝟙 S ⊗ₘ dS.coev) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ (assocInv S dS.dual S ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ ((dS.ev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ (lunit S ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ (N ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫
    -- k8MirrorGen at f°1
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dP.coev)) (whiskerRightIso (k8MirrorGen dR.dual M (dP.dual ⊗ P)) ((𝟙 dR.dual ⊗ₘ (runitInv S ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ ((𝟙 S ⊗ₘ dS.coev) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ (assocInv S dS.dual S ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ ((dS.ev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ (lunit S ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ (N ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫
    -- k8MirrorGen at f°2
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dP.coev)) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerRightIso (k8MirrorGen dR.dual (runitInv S) (dP.dual ⊗ P)) ((𝟙 dR.dual ⊗ₘ ((𝟙 S ⊗ₘ dS.coev) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ (assocInv S dS.dual S ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ ((dS.ev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ (lunit S ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ (N ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)))) ≪⊗≫
    -- k8MirrorGen at f°3
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dP.coev)) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ runitInv S) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerRightIso (k8MirrorGen dR.dual (𝟙 S ⊗ₘ dS.coev) (dP.dual ⊗ P)) ((𝟙 dR.dual ⊗ₘ (assocInv S dS.dual S ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ ((dS.ev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ (lunit S ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ (N ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))))) ≪⊗≫
    -- k8MirrorGen at f°4
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dP.coev)) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ runitInv S) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerRightIso (k8MirrorGen dR.dual (assocInv S dS.dual S) (dP.dual ⊗ P)) ((𝟙 dR.dual ⊗ₘ ((dS.ev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ (lunit S ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ (N ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)))))) ≪⊗≫
    -- k8MirrorGen at f°5
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dP.coev)) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ runitInv S) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerRightIso (k8MirrorGen dR.dual (dS.ev ⊗ₘ 𝟙 S) (dP.dual ⊗ P)) ((𝟙 dR.dual ⊗ₘ (lunit S ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ (N ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))))))) ≪⊗≫
    -- k8MirrorGen at f°6
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dP.coev)) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ runitInv S) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerRightIso (k8MirrorGen dR.dual (lunit S) (dP.dual ⊗ P)) ((𝟙 dR.dual ⊗ₘ (N ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)))))))) ≪⊗≫
    -- k8MirrorGen at f°7
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dP.coev)) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ runitInv S) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ lunit S) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerRightIso (k8MirrorGen dR.dual N (dP.dual ⊗ P)) ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))))))))) ≪⊗≫
    Iso.refl _

/-- CELL_ORDER §1b mirrored: the coevaluation of `S` to the front inside the RIGHT slot `(−) ⊗ U_{P'⊗P}` — `innerOpenMirror`'s cells after (w1°) lifted
(`tensorRightComp ≪≫ map₂Iso (c ×ₘ refl) ≪≫ tensorRightComp⁻¹`; `k5°` and `blockUnitMerge C'_R C'_S` through `C'_P` by `compTensorRightId`/`tensorIdCompRight`),
then the two merges `coevWordMirror` asks for. Mirror of `coevMoveS`. -/
def coevMoveSMirror :
    runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dP.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ runitInv S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ lunit S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev ≅
      coevWordMirror dR dS dP M N Q :=
  Iso.refl _ ≪⊗≫
    -- lift k2Mirror dR M
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dP.coev)) (whiskerRightIso (tensorRightComp ((𝟙 dR.dual ⊗ₘ M)) ((𝟙 dR.dual ⊗ₘ runitInv S)) (dP.dual ⊗ P) ≪≫ (tensorFun B).map₂Iso (Iso.prod (k2Mirror dR M) (Iso.refl (𝟙 (dP.dual ⊗ P)))) ≪≫ (tensorRightComp ((𝟙 dR.dual ⊗ₘ runitInv R)) ((𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (unitObj B)))) (dP.dual ⊗ P)).symm) (((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ lunit S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫
    -- lift k3Mirror dR dS M
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dP.coev)) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ runitInv R) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerRightIso (tensorRightComp ((𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (unitObj B)))) ((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev))) (dP.dual ⊗ P) ≪≫ (tensorFun B).map₂Iso (Iso.prod (k3Mirror dR dS M) (Iso.refl (𝟙 (dP.dual ⊗ P)))) ≪≫ (tensorRightComp ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev))) ((𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S)))) (dP.dual ⊗ P)).symm) (((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ lunit S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)))) ≪⊗≫
    -- lift runitInvTensor R' R
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dP.coev)) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (runitInvTensor dR.dual R) (Iso.refl (𝟙 (dP.dual ⊗ P)))) ≪≫ (tensorRightComp (runitInv (dR.dual ⊗ R)) (assoc dR.dual R (unitObj B)) (dP.dual ⊗ P)).symm) (((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ lunit S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫
    -- k5° through C'_R
    whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (compTensorRightId dP.coev dR.coev (runitInv (dR.dual ⊗ R)) ≪≫ (tensorFun B).map₂Iso (Iso.prod (k5Mirror dR) (Iso.refl dP.coev)) ≪≫ (tensorIdCompRight dP.coev (runitInv (unitObj B)) (dR.coev ⊗ₘ 𝟙 (unitObj B))).symm) ((assoc dR.dual R (unitObj B) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ lunit S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫
    -- lift k6Mirror dR dS
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((dR.coev ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ dP.coev)) (whiskerRightIso (tensorRightComp (assoc dR.dual R (unitObj B)) ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev))) (dP.dual ⊗ P) ≪≫ (tensorFun B).map₂Iso (Iso.prod (k6Mirror dR dS) (Iso.refl (𝟙 (dP.dual ⊗ P)))) ≪≫ (tensorRightComp ((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.coev)) (assoc dR.dual R (dS.dual ⊗ S)) (dP.dual ⊗ P)).symm) (((𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ lunit S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)))) ≪⊗≫
    -- blockUnitMerge C'_R C'_S through C'_P
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerRightIso (compTensorRightId dP.coev (dR.coev ⊗ₘ 𝟙 (unitObj B)) (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.coev) ≪≫ (tensorFun B).map₂Iso (Iso.prod (blockUnitMerge dR.coev dS.coev) (Iso.refl dP.coev))) ((assoc dR.dual R (dS.dual ⊗ S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ lunit S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫
    -- lift k8Mirror dR dS M
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)) (whiskerRightIso (tensorRightComp (assoc dR.dual R (dS.dual ⊗ S)) ((𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S)))) (dP.dual ⊗ P) ≪≫ (tensorFun B).map₂Iso (Iso.prod (k8Mirror dR dS M) (Iso.refl (𝟙 (dP.dual ⊗ P)))) ≪≫ (tensorRightComp (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S))) (assoc dR.dual S (dS.dual ⊗ S)) (dP.dual ⊗ P)).symm) (((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ lunit S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)))) ≪⊗≫
    -- merge: the S-closing word in the slot
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)) (whiskerLeftIso ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso ((assoc dR.dual S (dS.dual ⊗ S) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerRightIso (tensorRightComp₃ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) (𝟙 dR.dual ⊗ₘ lunit S) (dP.dual ⊗ P) ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorLeftComp₃ dR.dual (assocInv S dS.dual S) (dS.ev ⊗ₘ 𝟙 S) (lunit S)) (Iso.refl (𝟙 (dP.dual ⊗ P))))) (((𝟙 dR.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)))))) ≪⊗≫
    -- merge: the P-closing word
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)) (whiskerLeftIso ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso ((assoc dR.dual S (dS.dual ⊗ S) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ blockCloseMirror dS S) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso (assoc dR.dual P (dP.dual ⊗ P)) (whiskerRightIso (tensorLeftComp₃ dR.dual (assocInv P dP.dual P) (dP.ev ⊗ₘ 𝟙 P) (lunit P)) ((𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))))))))) ≪⊗≫
    Iso.refl _

/-- `coevLevelMirror : W1° ≅ W2°`. Mirror of `coevLevel`. -/
def coevLevelMirror : splitWordMirror dR dS dP M N Q ≅ coevWordMirror dR dS dP M N Q :=
  coevMovePMirror dR dS dP M N Q ≪≫ coevMoveSMirror dR dS dP M N Q

/-- CELL_ORDER §2a mirrored: the box `N` before the closing word of `S`, inside the right slot — the `S`-closing split back, the lifted
`k9MirrorGen`, `k10MirrorGen E'_S`, `k11MirrorGen S S'`, `k12MirrorGen S S'` at `N`, the lifted join `blockUnitMerge (U_{R'} ⊗ M) (U_{S'} ⊗ N)`, the
`S`-closing re-merged at the carried `P`. Mirror of `boxMoveN`. -/
def boxMoveNMirror :
    coevWordMirror dR dS dP M N Q ≅
      runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev :=
  Iso.refl _ ≪⊗≫
    -- the S-closing word split in the slot
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)) (whiskerLeftIso ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso ((assoc dR.dual S (dS.dual ⊗ S) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (tensorLeftComp₃ dR.dual (assocInv S dS.dual S) (dS.ev ⊗ₘ 𝟙 S) (lunit S)).symm (Iso.refl (𝟙 (dP.dual ⊗ P)))) ≪≫ (tensorRightComp₃ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) (𝟙 dR.dual ⊗ₘ lunit S) (dP.dual ⊗ P)).symm) (((𝟙 dR.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)))))) ≪⊗≫
    -- lift k9MirrorGen N
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)) (whiskerLeftIso ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso ((assoc dR.dual S (dS.dual ⊗ S) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerRightIso (tensorRightComp ((𝟙 dR.dual ⊗ₘ lunit S)) ((𝟙 dR.dual ⊗ₘ N)) (dP.dual ⊗ P) ≪≫ (tensorFun B).map₂Iso (Iso.prod (k9MirrorGen dR.dual N) (Iso.refl (𝟙 (dP.dual ⊗ P)))) ≪≫ (tensorRightComp ((𝟙 dR.dual ⊗ₘ (𝟙 (unitObj B) ⊗ₘ N))) ((𝟙 dR.dual ⊗ₘ lunit P)) (dP.dual ⊗ P)).symm) (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)))))))) ≪⊗≫
    -- lift k10MirrorGen E'_S N
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)) (whiskerLeftIso ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso ((assoc dR.dual S (dS.dual ⊗ S) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerRightIso (tensorRightComp ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S))) ((𝟙 dR.dual ⊗ₘ (𝟙 (unitObj B) ⊗ₘ N))) (dP.dual ⊗ P) ≪≫ (tensorFun B).map₂Iso (Iso.prod (k10MirrorGen dR.dual dS.ev N) (Iso.refl (𝟙 (dP.dual ⊗ P)))) ≪≫ (tensorRightComp ((𝟙 dR.dual ⊗ₘ (𝟙 (S ⊗ dS.dual) ⊗ₘ N))) ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 P))) (dP.dual ⊗ P)).symm) (((𝟙 dR.dual ⊗ₘ lunit P) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))))))) ≪⊗≫
    -- lift k11MirrorGen S S' N
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)) (whiskerLeftIso ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso ((assoc dR.dual S (dS.dual ⊗ S) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerRightIso (tensorRightComp ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S)) ((𝟙 dR.dual ⊗ₘ (𝟙 (S ⊗ dS.dual) ⊗ₘ N))) (dP.dual ⊗ P) ≪≫ (tensorFun B).map₂Iso (Iso.prod (k11MirrorGen dR.dual S dS.dual N) (Iso.refl (𝟙 (dP.dual ⊗ P)))) ≪≫ (tensorRightComp ((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ N)))) ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual P)) (dP.dual ⊗ P)).symm) (((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ lunit P) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)))))) ≪⊗≫
    -- lift k12MirrorGen S S' N
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)) (whiskerLeftIso ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerRightIso (tensorRightComp (assoc dR.dual S (dS.dual ⊗ S)) ((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ N)))) (dP.dual ⊗ P) ≪≫ (tensorFun B).map₂Iso (Iso.prod (k12MirrorGen dR.dual S dS.dual N) (Iso.refl (𝟙 (dP.dual ⊗ P)))) ≪≫ (tensorRightComp ((𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))) (assoc dR.dual S (dS.dual ⊗ P)) (dP.dual ⊗ P)).symm) (((𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ lunit P) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))))) ≪⊗≫
    -- lift blockUnitMerge (U_{R'} ⊗ M) (U_{S'} ⊗ N)
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)) (whiskerRightIso (tensorRightComp ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) (dP.dual ⊗ P) ≪≫ (tensorFun B).map₂Iso (Iso.prod (blockUnitMerge (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N)) (Iso.refl (𝟙 (dP.dual ⊗ P))))) ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ lunit P) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)))) ≪⊗≫
    -- merge: the S-closing word at the carried P
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)) (whiskerLeftIso ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerRightIso (tensorRightComp₃ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 P)) (𝟙 dR.dual ⊗ₘ lunit P) (dP.dual ⊗ P) ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorLeftComp₃ dR.dual (assocInv S dS.dual P) (dS.ev ⊗ₘ 𝟙 P) (lunit P)) (Iso.refl (𝟙 (dP.dual ⊗ P))))) (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)))))) ≪⊗≫
    Iso.refl _

/-- CELL_ORDER §2b mirrored: the box `Q` before the closing word of `P` — the `P`-closing split, `k9MirrorGen`, `k10MirrorGen E'_P`, `k11MirrorGen P P'`,
`k12MirrorGen P P'` at `Q`, the passive block `U_{P'} ⊗ Q` back past the two `S`-closing slot factors (`omegaTopOpenRestMirror`'s two `blockInterchange⁻¹`),
the join `blockUnitMerge`, the `P`-closing merged at `R` into `closingWordMirror`'s form. Mirror of `boxMoveQ`. -/
def boxMoveQMirror :
    runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev ≅
      boxWordMirror dR dS dP M N Q :=
  Iso.refl _ ≪⊗≫
    -- the P-closing word split
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)) (whiskerLeftIso ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso (assoc dR.dual P (dP.dual ⊗ P)) (whiskerRightIso ((tensorLeftComp₃ dR.dual (assocInv P dP.dual P) (dP.ev ⊗ₘ 𝟙 P) (lunit P)).symm) ((𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)))))))) ≪⊗≫
    -- k9MirrorGen Q
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)) (whiskerLeftIso ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso (assoc dR.dual P (dP.dual ⊗ P)) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P)) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P))) (whiskerRightIso (k9MirrorGen dR.dual Q) (braid dR.dual R ≫ dR.ev)))))))))) ≪⊗≫
    -- k10MirrorGen E'_P Q
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)) (whiskerLeftIso ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso (assoc dR.dual P (dP.dual ⊗ P)) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P)) (whiskerRightIso (k10MirrorGen dR.dual dP.ev Q) ((𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))))))) ≪⊗≫
    -- k11MirrorGen P P' Q
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)) (whiskerLeftIso ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso (assoc dR.dual P (dP.dual ⊗ P)) (whiskerRightIso (k11MirrorGen dR.dual P dP.dual Q) ((𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))))))) ≪⊗≫
    -- k12MirrorGen P P' Q
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)) (whiskerLeftIso ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerRightIso (k12MirrorGen dR.dual P dP.dual Q) ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))))) ≪⊗≫
    -- blockInterchange⁻¹: the passive block past the S-closing
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)) (whiskerLeftIso ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerLeftIso ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerRightIso ((blockInterchange (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) (𝟙 dP.dual ⊗ₘ Q)).symm) (assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))))) ≪⊗≫
    -- blockInterchange⁻¹: the passive block past a
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)) (whiskerLeftIso ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P))) (whiskerRightIso ((blockInterchange (assoc dR.dual S (dS.dual ⊗ P)) (𝟙 dP.dual ⊗ₘ Q)).symm) (((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))) ≪⊗≫
    -- blockUnitMerge: the three-block box
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)) (whiskerRightIso (blockUnitMerge ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) (𝟙 dP.dual ⊗ₘ Q)) ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))) ≪⊗≫
    -- merge: the P-closing word at R
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)) (whiskerLeftIso ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) (whiskerLeftIso ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) (whiskerLeftIso (assoc dR.dual P (dP.dual ⊗ R)) (whiskerRightIso (tensorLeftComp₃ dR.dual (assocInv P dP.dual R) (dP.ev ⊗ₘ 𝟙 R) (lunit R)) (braid dR.dual R ≫ dR.ev)))))))) ≪⊗≫
    Iso.refl _

/-- `boxLevelMirror : W2° ≅ W3°`. Mirror of `boxLevel`. -/
def boxLevelMirror : coevWordMirror dR dS dP M N Q ≅ boxWordMirror dR dS dP M N Q :=
  boxMoveNMirror dR dS dP M N Q ≪≫ boxMoveQMirror dR dS dP M N Q

/-! ### W3° → W4°': the evaluations collected in the bottom order (SB's split, mirrored: the strand/E-level regrouping only) -/

/-- The closing word of `S` (carried `P`, in the slot `(U_{R'} ⊗ (−)) ⊗ U_{P'⊗R}`) split into its three factors. Mirror of `slotCloseSplit`. -/
def slotCloseSplitMirror :
    ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≅
      ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫
        ((𝟙 dR.dual ⊗ₘ lunit P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) :=
  (tensorFun B).map₂Iso (Iso.prod (tensorLeftComp dR.dual (assocInv S dS.dual P) ((dS.ev ⊗ₘ 𝟙 P) ≫ lunit P)).symm
      (Iso.refl (𝟙 (dP.dual ⊗ R)))) ≪≫
    (tensorRightComp (𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) (𝟙 dR.dual ⊗ₘ ((dS.ev ⊗ₘ 𝟙 P) ≫ lunit P)) (dP.dual ⊗ R)).symm ≪≫
    whiskerLeftIso ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) ⊗ₘ 𝟙 (dP.dual ⊗ R))
      ((tensorFun B).map₂Iso (Iso.prod (tensorLeftComp dR.dual (dS.ev ⊗ₘ 𝟙 P) (lunit P)).symm (Iso.refl (𝟙 (dP.dual ⊗ R)))) ≪≫
        (tensorRightComp (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 P)) (𝟙 dR.dual ⊗ₘ lunit P) (dP.dual ⊗ R)).symm)

/-- The three slot cells of the `S`-closing read at the carried block `X° = P ⊗ Bx°` (`Bx° = P' ⊗ R`): `a_{R',−,Bx°}` moved before them (`k8MirrorGen⁻¹` ×3),
then inside `U_{R'} ⊗ (−)`: `pentagonInvPairMirror S S' P Bx°` split into four, `k6Gen E'_S P Bx°` (the mirror of `k16Gen`) and `leftTwoUnitorAssocInv P Bx°`.
Mirror of `slotToCarried`. -/
def slotToCarriedMirror :
    ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫
        ((𝟙 dR.dual ⊗ₘ lunit P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual P (dP.dual ⊗ R) ≅
      assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫
        (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual (P ⊗ (dP.dual ⊗ R))) ≫
        (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 (P ⊗ (dP.dual ⊗ R)))) ≫ (𝟙 dR.dual ⊗ₘ lunit (P ⊗ (dP.dual ⊗ R))) :=
  Iso.refl _ ≪⊗≫
    -- `a` before `L_P`, before `E'_S ⊗ U_P`, before `a•_{S,S',P}`
    whiskerLeftIso ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) ⊗ₘ 𝟙 (dP.dual ⊗ R))
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (dP.dual ⊗ R))
        (k8MirrorGen dR.dual (lunit P) (dP.dual ⊗ R)).symm) ≪⊗≫
    whiskerLeftIso ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) ⊗ₘ 𝟙 (dP.dual ⊗ R))
      (whiskerRightIso (k8MirrorGen dR.dual (dS.ev ⊗ₘ 𝟙 P) (dP.dual ⊗ R)).symm
        (𝟙 dR.dual ⊗ₘ (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)))) ≪⊗≫
    whiskerRightIso (k8MirrorGen dR.dual (assocInv S dS.dual P) (dP.dual ⊗ R)).symm
      ((𝟙 dR.dual ⊗ₘ ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)))) ≪⊗≫
    -- the pentagonator at the slot's `a•_{S,S',P}`, split into four factors inside `U_{R'} ⊗ (−)`
    whiskerLeftIso (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R))
      (whiskerRightIso
        ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 dR.dual)) (pentagonInvPairMirror S dS.dual P (dP.dual ⊗ R))) ≪≫
          (tensorLeftComp dR.dual (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))
            ((𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)) ≫
              assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R))).symm ≪≫
          whiskerLeftIso (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))
            ((tensorLeftComp dR.dual (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))
                (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)) ≫ assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R))).symm ≪≫
              whiskerLeftIso (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)))
                (tensorLeftComp dR.dual (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R))) (assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R))).symm))
        ((𝟙 dR.dual ⊗ₘ ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))))) ≪⊗≫
    -- `a•_{S⊗S',P,Bx°} ⊙ ((E'_S ⊗ U_P) ⊗ U)` read as `(E'_S ⊗ U_{X°}) ⊙ a•_{I,P,Bx°}`
    whiskerLeftIso (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R))
      (whiskerLeftIso (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))
        (whiskerLeftIso (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)))
          (whiskerLeftIso (𝟙 dR.dual ⊗ₘ assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)))
            (whiskerRightIso
              (tensorLeftComp dR.dual (assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R)) ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≪≫
                (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 dR.dual)) (k6Gen dS.ev P (dP.dual ⊗ R))) ≪≫
                (tensorLeftComp dR.dual (dS.ev ⊗ₘ 𝟙 (P ⊗ (dP.dual ⊗ R))) (assocInv (unitObj B) P (dP.dual ⊗ R))).symm)
              (𝟙 dR.dual ⊗ₘ (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))))))) ≪⊗≫
    -- the triangle: `a•_{I,P,Bx°} ⊙ (L_P ⊗ U)` is `L_{X°}`
    whiskerLeftIso (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R))
      (whiskerLeftIso (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))
        (whiskerLeftIso (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)))
          (whiskerLeftIso (𝟙 dR.dual ⊗ₘ assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)))
            (whiskerLeftIso (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 (P ⊗ (dP.dual ⊗ R))))
              (tensorLeftComp dR.dual (assocInv (unitObj B) P (dP.dual ⊗ R)) (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≪≫
                (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 dR.dual)) (leftTwoUnitorAssocInv P (dP.dual ⊗ R)))))))) ≪⊗≫
    Iso.refl _

/-- The closing word of `P` (`f° = blockCloseMirror dP R : X° ⟶ R`) moved before the `S`-closing at the carried block: `k9MirrorGen`, `k10MirrorGen`,
`k11MirrorGen`. Mirror of `boxPastClose`. -/
def boxPastCloseMirror :
    (𝟙 dR.dual ⊗ₘ assocInv S dS.dual (P ⊗ (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 (P ⊗ (dP.dual ⊗ R)))) ≫
        (𝟙 dR.dual ⊗ₘ lunit (P ⊗ (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R) ≅
      (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫
        (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (𝟙 dR.dual ⊗ₘ assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)))
      (whiskerLeftIso (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 (P ⊗ (dP.dual ⊗ R)))) (k9MirrorGen dR.dual (blockCloseMirror dP R))) ≪⊗≫
    whiskerLeftIso (𝟙 dR.dual ⊗ₘ assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)))
      (whiskerRightIso (k10MirrorGen dR.dual dS.ev (blockCloseMirror dP R)) (𝟙 dR.dual ⊗ₘ lunit R)) ≪⊗≫
    whiskerRightIso (k11MirrorGen dR.dual S dS.dual (blockCloseMirror dP R))
      ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R)) ≪⊗≫
    Iso.refl _

/-- The associators before the `S`-closing regrouped to the bottom-aligned form: `pentShiftRight R' S (S'⊗P) Bx°`, the cancelled
`(U ⊗ a•) ⊙ (U ⊗ a)`, then `a_{R'⊗S,−}`-naturality (`k16Gen R' S`, the mirror of `k6Gen`) past `a_{S',P,Bx°}` and past the `P`-closing.
Mirror of `prefixRegroup`. -/
def prefixRegroupMirror :
    (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ≫
        (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ≫
        (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) ≅
      assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫
        (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ≫ assoc dR.dual S (dS.dual ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (pentShiftRight dR.dual S (dS.dual ⊗ P) (dP.dual ⊗ R))
      ((𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ≫
        (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)))) ≪⊗≫
    -- `(U ⊗ a•) ⊙ (U ⊗ a)` cancelled
    whiskerLeftIso (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R))
      (whiskerLeftIso (assoc dR.dual S ((dS.dual ⊗ P) ⊗ (dP.dual ⊗ R)))
        (whiskerRightIso
          (tensorLeftComp dR.dual (assocInv S (dS.dual ⊗ P) (dP.dual ⊗ R)) (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ≪≫
            (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 dR.dual)) (assocCounit S (dS.dual ⊗ P) (dP.dual ⊗ R))) ≪≫
            (tensorFun B).mapId (dR.dual, S ⊗ ((dS.dual ⊗ P) ⊗ (dP.dual ⊗ R))))
          ((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ≫
            (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)))))) ≪⊗≫
    -- `a_{R',S,−}` past `a_{S',P,Bx°}`, then past the `P`-closing
    whiskerLeftIso (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R))
      (whiskerRightIso (k16Gen dR.dual S (assoc dS.dual P (dP.dual ⊗ R)))
        (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)))) ≪⊗≫
    whiskerLeftIso (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R))
      (whiskerLeftIso (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))
        (k16Gen dR.dual S (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) ≪⊗≫
    Iso.refl _

/-- `closingWordMirror ≅ closedSkeletonBotMirror ⊙ ((E'_S ⊗ E'_P) ⊗ E'_R) ⊙ (R_I ⊗ U_I) ⊙ R_I` (SB's split, mirrored). Mirror of `evalCloseBot`. -/
def evalCloseBotMirror :
    closingWordMirror dR dS dP ≅
      closedSkeletonBotMirror R dR.dual P dP.dual S dS.dual ≫ ((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫
        (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R))
      (whiskerRightIso (slotCloseSplitMirror dR dS dP)
        (assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫
    whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R))
      (whiskerRightIso (slotToCarriedMirror dR dS dP) ((𝟙 dR.dual ⊗ₘ blockCloseMirror dP R) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫
    whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R))
      (whiskerLeftIso (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R))
        (whiskerLeftIso (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))
          (whiskerLeftIso (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)))
            (whiskerRightIso (boxPastCloseMirror dR dS dP) (braid dR.dual R ≫ dR.ev))))) ≪⊗≫
    whiskerRightIso (prefixRegroupMirror dR dS dP)
      ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev) ≪⊗≫
    whiskerLeftIso (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R))
      (whiskerLeftIso (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))
        (whiskerLeftIso (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) (evalTailUpper dR dS))) ≪⊗≫
    whiskerLeftIso (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R))
      (whiskerLeftIso (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) (omegaBotTailMirror dR dS dP)) ≪⊗≫
    whiskerRightIso (botAssemblyMirror R dR.dual P dP.dual S dS.dual).symm
      (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) ≪⊗≫
    Iso.refl _

/-- `evalLevelBotMirror : W3° ≅ W4°'` (bottom order). Mirror of `evalLevelBot`. -/
def evalLevelBotMirror : boxWordMirror dR dS dP M N Q ≅ evalWordBotMirror dR dS dP M N Q :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (evalCloseBotMirror dR dS dP))))

/-! ### The canonical openings, upper side -/

/-- `Ω°^{top} = canonicalOpenMirror : Cl°_1 ≅ Φ°_3^{[1]}`. Mirror of `canonicalOpen`. -/
def canonicalOpenMirror : closedFormMirror dR dS dP M N Q ≅ necklaceThreeMirror dR dS dP M N Q :=
  splitIsoMirror dR dS dP M N Q ≪≫ coevLevelMirror dR dS dP M N Q ≪≫ boxLevelMirror dR dS dP M N Q ≪≫
    evalLevelTopMirror dR dS dP M N Q ≪≫ assemblyTopMirror dR dS dP M N Q

/-- `Ω°^{bot} = canonicalOpenBotMirror : Cl°_1 ≅ Φ°_3^{[1]}`. Mirror of `canonicalOpenBot`. -/
def canonicalOpenBotMirror : closedFormMirror dR dS dP M N Q ≅ necklaceThreeMirror dR dS dP M N Q :=
  splitIsoMirror dR dS dP M N Q ≪≫ coevLevelMirror dR dS dP M N Q ≪≫ boxLevelMirror dR dS dP M N Q ≪≫
    evalLevelBotMirror dR dS dP M N Q ≪≫ assemblyBotMirror dR dS dP M N Q

end Cattrace.ShadowDatum
