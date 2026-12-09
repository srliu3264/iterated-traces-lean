import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.LowerLevels
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpening

/-!
# Sorting the top opening, helper: the shape of `kappaLower` (DRAFT, hand MS)

`kappaLower` (`ShadowRearrangement`) glues its twenty cells by `≪⊗≫` in one flat chain. For `lem_three_block_openings_sort_top` the
chain is read in groups — (k1), the P-pair's coevaluation moves (k2)-(k8) (Part A, `ThreeBlockOpeningsSortTopPrefix`), the box moves
(k9)-(k13), the evaluation tail (k14)-(k20) — and the tail is bc's `evalTailLower` (`ThreeBlockCanonical.LowerLevels`) whiskered under the
first three factors. Re-associating a `≪⊗≫` chain is `Category.assoc` alone: the coherence cell inserted between two consecutive cells
is determined by their 1-cells, so both associations contain the same cells in the same order.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (M : R ⟶ S) (N : S ⟶ R)

/-- `kappaLower` with its chain grouped: `e0 ≪⊗≫ k1 ≪⊗≫ [k2 … k8] ≪⊗≫ [k9 … k12] ≪⊗≫ k13 ≪⊗≫ [k14 … k20]`, every cell verbatim. -/
theorem kappaLower_assoc :
    kappaLower dR dS M N =
      eqToIso (shadowFunctor_lower_obj dR (M ≫ (dS.T ≫ N))) ≪⊗≫
      whiskerLeftIso dR.coev (whiskerRightIso (k1 dR dS M N) (braid R dR.dual ≫ dR.ev)) ≪⊗≫
      (whiskerLeftIso dR.coev (whiskerRightIso (k2 dR M)
        (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
          ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫
          braid R dR.dual ≫ dR.ev)) ≪⊗≫
      whiskerLeftIso dR.coev (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (k3 dR dS M)
        ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
          (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≪⊗≫
      whiskerLeftIso dR.coev (whiskerRightIso (lunitInvTensor R dR.dual)
        (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫
          (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
          (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫
      whiskerRightIso (k5 dR)
        (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫
          ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
          ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫
          braid R dR.dual ≫ dR.ev) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ dR.coev)
        (whiskerRightIso (k6 dR dS)
          (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
            ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫
            braid R dR.dual ≫ dR.ev))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (unitBlockMerge dS.coev dR.coev)
        (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫
          (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
          (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
        (whiskerRightIso (k8 dR dS M)
          ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
            (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ≪⊗≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
        (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
          (whiskerLeftIso (assocInv (S ⊗ dS.dual) S dR.dual)
            (whiskerLeftIso (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)
              (whiskerLeftIso ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)
                (whiskerRightIso (k9 dR N) (braid R dR.dual ≫ dR.ev))))))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
        (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
          (whiskerLeftIso (assocInv (S ⊗ dS.dual) S dR.dual)
            (whiskerLeftIso (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)
              (whiskerRightIso (k10 dR dS N)
                ((runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
        (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
          (whiskerLeftIso (assocInv (S ⊗ dS.dual) S dR.dual)
            (whiskerRightIso (k11 dR dS N)
              (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫
                braid R dR.dual ≫ dR.ev))))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
        (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
          (whiskerRightIso (k12 dR dS N)
            ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
              (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
        (whiskerRightIso (unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual))
          (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
            ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≪⊗≫
      (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
        (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
          (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
            (whiskerRightIso (k14 dR dS) dR.ev)))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
        (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
          (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
            (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual)
              (whiskerRightIso (pentagonInvPair dR.dual R dS.dual S)
                ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)))))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
        (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
          (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
            (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual)
              (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S)
                (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S)
                  (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S)
                    (whiskerRightIso (k16 dR dS)
                      ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev))))))))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
        (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
          (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
            (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual)
              (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S)
                (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S)
                  (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S)
                    (whiskerLeftIso (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev)
                      (whiskerRightIso (rightTwoUnitor dR.dual R).symm dR.ev))))))))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
        (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
          (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
            (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual)
              (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S)
                (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S)
                  (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S)
                    (whiskerLeftIso (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) (k18 dR))))))))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
        (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
          (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
            (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual)
              (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S)
                (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S)
                  (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S)
                    (whiskerRightIso (unitBlockMerge dR.ev dS.ev) (runit (unitObj B)))))))))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
        (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
          (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
            (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual)
              (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S)
                (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S)
                  (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S)
                    (whiskerLeftIso (dR.ev ⊗ₘ dS.ev) unitorsAgreeIso.symm))))))))) ≪⊗≫
      Iso.refl _ := by
  unfold kappaLower
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Category.assoc]

/-- The evaluation tail (k14)-(k20) of `kappaLower` is bc's `evalTailLower dR dS` whiskered under `L•_I ⊙ (C'_S ⊗ C'_R) ⊙ ((N ⊗ 1) ⊗ (M ⊗ 1))`
(same cells, same order; the gluings differ by associators). -/
theorem kappaTail_eq_evalTailLower :
    (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
        (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
          (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
            (whiskerRightIso (k14 dR dS) dR.ev)))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
        (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
          (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
            (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual)
              (whiskerRightIso (pentagonInvPair dR.dual R dS.dual S)
                ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)))))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
        (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
          (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
            (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual)
              (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S)
                (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S)
                  (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S)
                    (whiskerRightIso (k16 dR dS)
                      ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev))))))))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
        (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
          (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
            (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual)
              (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S)
                (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S)
                  (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S)
                    (whiskerLeftIso (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev)
                      (whiskerRightIso (rightTwoUnitor dR.dual R).symm dR.ev))))))))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
        (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
          (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
            (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual)
              (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S)
                (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S)
                  (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S)
                    (whiskerLeftIso (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) (k18 dR))))))))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
        (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
          (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
            (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual)
              (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S)
                (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S)
                  (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S)
                    (whiskerRightIso (unitBlockMerge dR.ev dS.ev) (runit (unitObj B)))))))))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
        (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
          (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
            (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual)
              (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S)
                (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S)
                  (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S)
                    (whiskerLeftIso (dR.ev ⊗ₘ dS.ev) unitorsAgreeIso.symm))))))))) =
      Iso.refl _ ≪⊗≫
        whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
          (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (evalTailLower dR dS))) ≪⊗≫ Iso.refl _ := by
  ext
  simp only [evalTailLower, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv, Category.id_comp, Category.comp_id]
  bicategory

/-! ### The box moves (k9)-(k12) of `kappaLower` as one cell on the closing word -/

/-- The group (k9)-(k12) of `kappaLower` (the box `N` moved back through the closing word of `S`) as ONE cell on the seven trailing
factors: `a•_{S⊗S',S,R'} ⊙ (a ⊗ 1) ⊙ ((U ⊗ E'_S) ⊗ 1) ⊙ (R_S ⊗ 1) ⊙ (N ⊗ 1) ⊙ b ⊙ E'_R ≅ ((N ⊗ U_{S'}) ⊗ U_{S⊗R'}) ⊙ a•_{R⊗S',S,R'} ⊙ …`;
`kappaLower`'s (k9)-(k12) are this cell under the first three factors (`qMoves_whisker`). -/
def qMoves : assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev ≅ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev :=
  Iso.refl _ ≪⊗≫
  whiskerLeftIso (assocInv (S ⊗ dS.dual) S dR.dual)
    (whiskerLeftIso (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)
      (whiskerLeftIso ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)
        (whiskerRightIso (k9 dR N) (braid R dR.dual ≫ dR.ev)))) ≪⊗≫
  whiskerLeftIso (assocInv (S ⊗ dS.dual) S dR.dual)
    (whiskerLeftIso (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)
      (whiskerRightIso (k10 dR dS N)
        ((runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≪⊗≫
  whiskerLeftIso (assocInv (S ⊗ dS.dual) S dR.dual)
    (whiskerRightIso (k11 dR dS N)
      (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫
        braid R dR.dual ≫ dR.ev)) ≪⊗≫
  whiskerRightIso (k12 dR dS N)
    ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
      (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≪⊗≫ Iso.refl _

/-- `kappaLower`'s (k9)-(k12) are `qMoves` under `L•_I ⊙ (C'_S ⊗ C'_R) ⊙ (U ⊗ (M ⊗ 1))`. -/
theorem qMoves_whisker :
    (whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
            (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
              (whiskerLeftIso (assocInv (S ⊗ dS.dual) S dR.dual)
                (whiskerLeftIso (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)
                  (whiskerLeftIso ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)
                    (whiskerRightIso (k9 dR N) (braid R dR.dual ≫ dR.ev))))))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
            (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
              (whiskerLeftIso (assocInv (S ⊗ dS.dual) S dR.dual)
                (whiskerLeftIso (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)
                  (whiskerRightIso (k10 dR dS N)
                    ((runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
            (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
              (whiskerLeftIso (assocInv (S ⊗ dS.dual) S dR.dual)
                (whiskerRightIso (k11 dR dS N)
                  (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫
                    braid R dR.dual ≫ dR.ev))))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
            (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
              (whiskerRightIso (k12 dR dS N)
                ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
                  (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))))) =
      Iso.refl _ ≪⊗≫
        whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
          (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (qMoves dR dS N))) ≪⊗≫ Iso.refl _ := by
  ext
  simp only [qMoves, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv, Category.id_comp, Category.comp_id]
  bicategory


/-! ### The shape of `omegaTopOpen`: the first cell, the slot group, the rest -/

variable {P : B} (dP : ShadowDatum .lower P) (N' : S ⟶ P) (Q : P ⟶ R)

/-- The slot group of `omegaTopOpen` (its cells 2-5) as ONE cell on the two factors `(C'_P ⊗ C'_R) ⊙ (U ⊗ (F ⊗ 1))`, `F = M ⊙ (T_S ⊙ N)`:
isolate `C'_R ⊙ (F ⊗ 1)` in the slot `C'_P ⊗ (−)` (`compTensorLeftId`), open the pair `S` inside (`innerOpen dR dS M N` in the slot), take `L•_I`
out (`tensorIdCompLeft⁻¹`) and `C'_S ⊗ C'_R` out (`compTensorLeftId⁻¹`). -/
def slotLift (M : R ⟶ S) (N : S ⟶ P) :
    (dP.coev ⊗ₘ dR.coev) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual)) ≅
      (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫
        (𝟙 (P ⊗ dP.dual) ⊗ₘ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫ (blockClose dS P ⊗ₘ 𝟙 dR.dual))) :=
  compTensorLeftId dP.coev dR.coev ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) ≪⊗≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl dP.coev) (innerOpen dR dS M N)) ≪⊗≫
    (tensorIdCompLeft dP.coev (lunitInv (unitObj B)) ((dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫ (blockClose dS P ⊗ₘ 𝟙 dR.dual))).symm ≪⊗≫
    whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))
      (compTensorLeftId dP.coev (dS.coev ⊗ₘ dR.coev) (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫ (blockClose dS P ⊗ₘ 𝟙 dR.dual))).symm ≪⊗≫
    Iso.refl _

/-- `omegaTopOpen` with its chain grouped: the first cell (the inverse of (k13)), the slot group `slotLift` under `L•_I`, and
`omegaTopOpenRest`; every cell verbatim. -/
theorem omegaTopOpen_eq (M : R ⟶ S) (N : S ⟶ P) :
    omegaTopOpen dR dS dP M N Q =
      Iso.refl _ ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ dR.coev)
        (whiskerRightIso
          (unitBlockMerge (Q ⊗ₘ 𝟙 dP.dual) ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual)).symm
          (cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (slotLift dR dS dP M N) (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ≪⊗≫
      omegaTopOpenRest dR dS dP M N Q := by
  unfold omegaTopOpen
  ext
  simp only [slotLift, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv, comp_whiskerRight, whiskerLeft_comp,
    Category.id_comp, Category.comp_id, Category.assoc]
  bicategory

/-- `omegaTopOpenRest`'s five cells as ONE cell on the factors `(U ⊗ (box ⊙ a• ⊙ (blockClose dS P ⊗ 1))) ⊙ ((Q ⊗ 1_{P'}) ⊗ U_{P⊗R'})`: the
slot word split in two (`tensorLeftComp⁻¹` twice), the passive block `Q ⊗ 1` past the `S`-closing and past `a•` (`blockInterchange`), the
three-block box (`unitBlockMerge`). `omegaTopOpenRest` is this cell under `L•_I ⊙ (U_I ⊗ L•_I) ⊙ (C'_P ⊗ (C'_S ⊗ C'_R))` with the shift word
and the evaluations behind (`restMoves_whisker`). -/
def restMoves (M : R ⟶ S) (N : S ⟶ P) : (𝟙 (P ⊗ dP.dual) ⊗ₘ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫ (blockClose dS P ⊗ₘ 𝟙 dR.dual))) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≅ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) :=
  Iso.refl _ ≪⊗≫
  whiskerRightIso
    (tensorLeftComp (P ⊗ dP.dual) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
      (assocInv (P ⊗ dS.dual) S dR.dual ≫ (blockClose dS P ⊗ₘ 𝟙 dR.dual))).symm
    (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual))) ≪⊗≫
  whiskerLeftIso (𝟙 (P ⊗ dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))
    (whiskerRightIso
      (tensorLeftComp (P ⊗ dP.dual) (assocInv (P ⊗ dS.dual) S dR.dual)
        (blockClose dS P ⊗ₘ 𝟙 dR.dual)).symm
      (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)))) ≪⊗≫
  whiskerLeftIso (𝟙 (P ⊗ dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))
    (whiskerLeftIso (𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual)
      ((blockInterchange (Q ⊗ₘ 𝟙 dP.dual) (blockClose dS P ⊗ₘ 𝟙 dR.dual)))) ≪⊗≫
  whiskerLeftIso (𝟙 (P ⊗ dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))
    (whiskerRightIso
      (blockInterchange (Q ⊗ₘ 𝟙 dP.dual) (assocInv (P ⊗ dS.dual) S dR.dual))
      ((𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)))) ≪⊗≫
  whiskerRightIso
    (unitBlockMerge (Q ⊗ₘ 𝟙 dP.dual) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))
    ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫
      (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual))) ≪⊗≫ Iso.refl _

/-- `omegaTopOpenRest` is `restMoves` under the three leading factors, with `cyclicShift ⊙ (E'_R ⊗ E'_P) ⊙ L_I` behind. -/
theorem restMoves_whisker (M : R ⟶ S) (N : S ⟶ P) :
    omegaTopOpenRest dR dS dP M N Q =
      Iso.refl _ ≪⊗≫
        whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))
          (whiskerLeftIso (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))
            (whiskerRightIso (restMoves dR dS dP Q M N) (cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))))) ≪⊗≫ Iso.refl _ := by
  unfold omegaTopOpenRest
  ext
  simp only [restMoves, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv, comp_whiskerRight, whiskerLeft_comp,
    Category.id_comp, Category.comp_id, Category.assoc]
  bicategory

end Cattrace.ShadowDatum
