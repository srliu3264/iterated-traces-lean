import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.UpperLevels
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortTopUpperKappa
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsSortTopExchange

/-!
# Sorting the upper top opening, helper: the shapes of `kappaMirror` and `omegaTopOpenMirror` (DRAFT, G3 hand MF for G2's claim)

The mirror of `ThreeBlockOpeningsSortTopKappa` (hand MS) for `lem_three_block_openings_sort_top_upper`: `kappaMirror`
(`ShadowRearrangementUpper`) glues its twenty cells by `≪⊗≫` in one flat chain; here it is read in groups — (k1°), the
P-pair's coevaluation moves (k2°)-(k8°), the box moves (k9°)-(k12°), (k13°), the evaluation tail (k14°)-(k20°) — and the
tail is bc's `evalTailUpper` (`ThreeBlockCanonical.UpperLevels`) whiskered under the first three factors; the box moves are
G2's cell `qMovesMirror` on the closing word; `omegaTopOpenMirror` is read as its first cell, G2's slot group `slotLiftMirror`
(the S-pair opened inside the slot `(−) ⊗ C'_P`) and `omegaTopOpenRestMirror`, whose five cells are G2's cell
`restMovesMirror` (the three DEFINITIONS of `Weak.ThreeBlockOpenings.SortTopUpperKappa`, G2 hand su; this module holds the
THEOREMS that module leaves to the proof of `lhs_reorderedMirror`). Every cell verbatim (the κ° text generated from
`ShadowRearrangementUpper` at its `-- kN°` markers);
re-associating a `≪⊗≫` chain is `Category.assoc` alone. Mirror dictionary: `L ↔ R`, `a ↔ a•`, the slot `U ⊗ (−) ↔ (−) ⊗ U`,
`unitBlockMerge ↔ blockUnitMerge`, `compTensorLeftId ↔ compTensorRightId`, `tensorIdCompLeft ↔ tensorIdCompRight`,
`tensorLeftComp ↔ tensorRightComp`, `blockInterchange f g ↔ (blockInterchange g f).symm`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (M : R ⟶ S) (N : S ⟶ R)

/-- `kappaMirror` with its chain grouped: `e0° ≪⊗≫ k1° ≪⊗≫ [k2° … k8°] ≪⊗≫ [k9° … k12°] ≪⊗≫ k13° ≪⊗≫ [k14° … k20°]`, every cell
verbatim. Mirror of `kappaLower_assoc`. -/
theorem kappaMirror_assoc :
    kappaMirror dR dS M N =
      eqToIso (mirrorShadowFunctor_obj dR (M ≫ (dS.T ≫ N))) ≪⊗≫
    whiskerLeftIso dR.coev (whiskerRightIso (k1Mirror dR dS M N) (braid dR.dual R ≫ dR.ev)) ≪⊗≫
      (whiskerLeftIso dR.coev (whiskerRightIso (k2Mirror dR M)
      ((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫
        (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫
        braid dR.dual R ≫ dR.ev)) ≪⊗≫
    whiskerLeftIso dR.coev (whiskerLeftIso (𝟙 dR.dual ⊗ₘ runitInv R) (whiskerRightIso (k3Mirror dR dS M)
      ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫
        (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫
    whiskerLeftIso dR.coev (whiskerRightIso (runitInvTensor dR.dual R)
      ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev)) ≫ (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫
        (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫
        (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫
    whiskerRightIso (k5Mirror dR)
      (assoc dR.dual R (unitObj B) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev)) ≫
        (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫
        (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫
        braid dR.dual R ≫ dR.ev) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ 𝟙 (unitObj B))
      (whiskerRightIso (k6Mirror dR dS)
        ((𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫
          (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫
          braid dR.dual R ≫ dR.ev))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockUnitMerge dR.coev dS.coev)
      (assoc dR.dual R (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫
        (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫
        (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerRightIso (k8Mirror dR dS M)
        ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫
          (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R ≫ dR.ev)))) ≪⊗≫
      (whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ S))
          (whiskerLeftIso (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S)
            (whiskerLeftIso (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S))
              (whiskerRightIso (k9Mirror dR N) (braid dR.dual R ≫ dR.ev))))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ S))
          (whiskerLeftIso (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S)
            (whiskerRightIso (k10Mirror dR dS N)
              ((𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ S))
          (whiskerRightIso (k11Mirror dR dS N)
            ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫
              braid dR.dual R ≫ dR.ev))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S))
        (whiskerRightIso (k12Mirror dR dS N)
          ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫
            (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerRightIso (blockUnitMerge (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N))
        (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫
          (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫
      (whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
          (whiskerRightIso (k14Mirror dR dS) dR.ev)))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
          (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R)))
            (whiskerRightIso (pentagonInvPairMirror S dS.dual R dR.dual)
              (((dS.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
          (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R)))
            (whiskerLeftIso (assoc S (dS.dual ⊗ R) dR.dual)
              (whiskerLeftIso (𝟙 S ⊗ₘ assoc dS.dual R dR.dual)
                (whiskerLeftIso (assocInv S dS.dual (R ⊗ dR.dual))
                  (whiskerRightIso (k16Mirror dR dS)
                    ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev))))))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
          (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R)))
            (whiskerLeftIso (assoc S (dS.dual ⊗ R) dR.dual)
              (whiskerLeftIso (𝟙 S ⊗ₘ assoc dS.dual R dR.dual)
                (whiskerLeftIso (assocInv S dS.dual (R ⊗ dR.dual))
                  (whiskerLeftIso (dS.ev ⊗ₘ 𝟙 (R ⊗ dR.dual))
                    (whiskerRightIso (leftTwoUnitorAssocInv R dR.dual) dR.ev))))))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
          (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R)))
            (whiskerLeftIso (assoc S (dS.dual ⊗ R) dR.dual)
              (whiskerLeftIso (𝟙 S ⊗ₘ assoc dS.dual R dR.dual)
                (whiskerLeftIso (assocInv S dS.dual (R ⊗ dR.dual))
                  (whiskerLeftIso (dS.ev ⊗ₘ 𝟙 (R ⊗ dR.dual)) (k18Mirror dR))))))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
          (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R)))
            (whiskerLeftIso (assoc S (dS.dual ⊗ R) dR.dual)
              (whiskerLeftIso (𝟙 S ⊗ₘ assoc dS.dual R dR.dual)
                (whiskerLeftIso (assocInv S dS.dual (R ⊗ dR.dual))
                  (whiskerRightIso (blockUnitMerge dS.ev dR.ev) (lunit (unitObj B)))))))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
          (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R)))
            (whiskerLeftIso (assoc S (dS.dual ⊗ R) dR.dual)
              (whiskerLeftIso (𝟙 S ⊗ₘ assoc dS.dual R dR.dual)
                (whiskerLeftIso (assocInv S dS.dual (R ⊗ dR.dual))
                  (whiskerLeftIso (dS.ev ⊗ₘ dR.ev) unitorsAgreeIso))))))))) ≪⊗≫
      Iso.refl _ := by
  unfold kappaMirror
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Category.assoc]

/-- The evaluation tail (k14°)-(k20°) of `kappaMirror` is bc's `evalTailUpper dR dS` whiskered under `R•_I ⊙ (C'_R ⊗ C'_S) ⊙
((1 ⊗ M) ⊗ (1 ⊗ N))` (same cells, same order; the gluings differ by associators). Mirror of `kappaTail_eq_evalTailLower`. -/
theorem kappaMirrorTail_eq_evalTailUpper :
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
          (whiskerRightIso (k14Mirror dR dS) dR.ev)))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
          (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R)))
            (whiskerRightIso (pentagonInvPairMirror S dS.dual R dR.dual)
              (((dS.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
          (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R)))
            (whiskerLeftIso (assoc S (dS.dual ⊗ R) dR.dual)
              (whiskerLeftIso (𝟙 S ⊗ₘ assoc dS.dual R dR.dual)
                (whiskerLeftIso (assocInv S dS.dual (R ⊗ dR.dual))
                  (whiskerRightIso (k16Mirror dR dS)
                    ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev))))))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
          (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R)))
            (whiskerLeftIso (assoc S (dS.dual ⊗ R) dR.dual)
              (whiskerLeftIso (𝟙 S ⊗ₘ assoc dS.dual R dR.dual)
                (whiskerLeftIso (assocInv S dS.dual (R ⊗ dR.dual))
                  (whiskerLeftIso (dS.ev ⊗ₘ 𝟙 (R ⊗ dR.dual))
                    (whiskerRightIso (leftTwoUnitorAssocInv R dR.dual) dR.ev))))))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
          (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R)))
            (whiskerLeftIso (assoc S (dS.dual ⊗ R) dR.dual)
              (whiskerLeftIso (𝟙 S ⊗ₘ assoc dS.dual R dR.dual)
                (whiskerLeftIso (assocInv S dS.dual (R ⊗ dR.dual))
                  (whiskerLeftIso (dS.ev ⊗ₘ 𝟙 (R ⊗ dR.dual)) (k18Mirror dR))))))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
          (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R)))
            (whiskerLeftIso (assoc S (dS.dual ⊗ R) dR.dual)
              (whiskerLeftIso (𝟙 S ⊗ₘ assoc dS.dual R dR.dual)
                (whiskerLeftIso (assocInv S dS.dual (R ⊗ dR.dual))
                  (whiskerRightIso (blockUnitMerge dS.ev dR.ev) (lunit (unitObj B)))))))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
          (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R)))
            (whiskerLeftIso (assoc S (dS.dual ⊗ R) dR.dual)
              (whiskerLeftIso (𝟙 S ⊗ₘ assoc dS.dual R dR.dual)
                (whiskerLeftIso (assocInv S dS.dual (R ⊗ dR.dual))
                  (whiskerLeftIso (dS.ev ⊗ₘ dR.ev) unitorsAgreeIso)))))))) =
      Iso.refl _ ≪⊗≫
        whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
          (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) (evalTailUpper dR dS))) ≪⊗≫ Iso.refl _ := by
  ext
  simp only [evalTailUpper, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.id_comp, Category.comp_id]
  bicategory

/-! ### The box moves (k9°)-(k12°) of `kappaMirror` are `qMovesMirror` under the prefix -/


/-- `kappaMirror`'s (k9°)-(k12°) are `qMovesMirror` under `R•_I ⊙ (C'_R ⊗ C'_S) ⊙ ((1 ⊗ M) ⊗ U)`. Mirror of `qMoves_whisker`. -/
theorem qMovesMirror_whisker :
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ S))
          (whiskerLeftIso (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S)
            (whiskerLeftIso (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S))
              (whiskerRightIso (k9Mirror dR N) (braid dR.dual R ≫ dR.ev))))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ S))
          (whiskerLeftIso (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S)
            (whiskerRightIso (k10Mirror dR dS N)
              ((𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ S))
          (whiskerRightIso (k11Mirror dR dS N)
            ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫
              braid dR.dual R ≫ dR.ev))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S))
        (whiskerRightIso (k12Mirror dR dS N)
          ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫
            (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))) =
      Iso.refl _ ≪⊗≫
        whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
          (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) (qMovesMirror dR dS N))) ≪⊗≫ Iso.refl _ := by
  ext
  simp only [qMovesMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.id_comp, Category.comp_id]
  bicategory

/-! ### The shape of `omegaTopOpenMirror`: the first cell, the slot group, the rest -/

variable {P : B} (dP : ShadowDatum .upper P) (N' : S ⟶ P) (Q : P ⟶ R)


/-- `omegaTopOpenMirror` with its chain grouped: the first cell (the inverse of (k13°)), the slot group `slotLiftMirror` under
`R•_I`, and `omegaTopOpenRestMirror`; every cell verbatim. Mirror of `omegaTopOpen_eq`. -/
theorem omegaTopOpenMirror_eq (M : R ⟶ S) (N : S ⟶ P) :
    omegaTopOpenMirror dR dS dP M N Q =
      Iso.refl _ ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dP.coev)
        (whiskerRightIso
          (blockUnitMerge (𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) (𝟙 dP.dual ⊗ₘ Q)).symm
          (cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)))) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (slotLiftMirror dR dS dP M N) ((𝟙 (dR.dual ⊗ P) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ≪⊗≫
      omegaTopOpenRestMirror dR dS dP M N Q := by
  unfold omegaTopOpenMirror
  ext
  simp only [slotLiftMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, comp_whiskerRight, whiskerLeft_comp,
    Category.id_comp, Category.comp_id, Category.assoc]
  bicategory


/-- `omegaTopOpenRestMirror` is `restMovesMirror` under the three leading factors, with `P^{mir} ⊙ (E'_P ⊗ E'_R) ⊙ R_I` behind.
Mirror of `restMoves_whisker`. -/
theorem restMovesMirror_whisker (M : R ⟶ S) (N : S ⟶ P) :
    omegaTopOpenRestMirror dR dS dP M N Q =
      Iso.refl _ ≪⊗≫
        whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))
          (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)
            (whiskerRightIso (restMovesMirror dR dS dP Q M N) (cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))) ≪⊗≫ Iso.refl _ := by
  unfold omegaTopOpenRestMirror
  ext
  simp only [restMovesMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, comp_whiskerRight, whiskerLeft_comp,
    Category.id_comp, Category.comp_id, Category.assoc]
  bicategory

end Cattrace.ShadowDatum
