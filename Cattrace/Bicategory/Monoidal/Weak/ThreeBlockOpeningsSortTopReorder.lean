import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsSortTopPrefix
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsSortTopKappa
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsSortTopExchange

/-!
# Sorting the top opening, Part B1: the left route re-ordered (DRAFT, hand MS)

`κ^{(a)}_1 ; ω^{top}_1` with its cells in the order of the canonical opening: (k1), the P-pair's coevaluation moves (k2)-(k8), the slot
group of `omegaTopOpen` (the S-pair opened inside the box, `slotLift`), the box moves of `Q` (`qMoves`), the passive-block moves of
`omegaTopOpenRest` (`restMoves`), the evaluation tail (`evalTailLower dR dP`), `omegaTopClose`. From `kappaLower`'s order by: (k13) and
`omegaTopOpen`'s first cell (its inverse) cancel through the tail (`exchangeCancelIso₂`); the slot group passes the tail and the `Q`-moves,
and `restMoves` passes the tail (`whisker_exchange`, cells on disjoint factors); the rest is coherence.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory Cattrace.Bicategory
open scoped CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

set_option maxHeartbeats 1600000 in
/-- PART B1: the left route with its cells in the canonical order. -/
theorem lhs_reordered :
    kappaTop dR dS dP M N Q ≪≫ omegaTop dR dS dP M N Q =
      eqToIso (shadowFunctor_lower_obj dR ((M ≫ (dS.T ≫ N)) ≫ (dP.T ≫ Q))) ≪⊗≫
      whiskerLeftIso dR.coev (whiskerRightIso (k1 dR dP (M ≫ (dS.T ≫ N)) Q) (braid R dR.dual ≫ dR.ev)) ≪⊗≫
      (whiskerLeftIso dR.coev (whiskerRightIso (k2 dR (M ≫ (dS.T ≫ N)))
        (((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫
          ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫
          braid R dR.dual ≫ dR.ev)) ≪⊗≫
      whiskerLeftIso dR.coev (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (k3 dR dP (M ≫ (dS.T ≫ N)))
        ((assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫
          (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≪⊗≫
      whiskerLeftIso dR.coev (whiskerRightIso (lunitInvTensor R dR.dual)
        (((dP.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ (M ≫ (dS.T ≫ N))) ⊗ₘ 𝟙 dR.dual) ≫
          (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫
          (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫
      whiskerRightIso (k5 dR)
        (assocInv (unitObj B) R dR.dual ≫ ((dP.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫
          ((𝟙 (P ⊗ dP.dual) ⊗ₘ (M ≫ (dS.T ≫ N))) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫
          ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫
          braid R dR.dual ≫ dR.ev) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ dR.coev)
        (whiskerRightIso (k6 dR dP)
          (((𝟙 (P ⊗ dP.dual) ⊗ₘ (M ≫ (dS.T ≫ N))) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫
            ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫
            braid R dR.dual ≫ dR.ev))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (unitBlockMerge dP.coev dR.coev)
        (assocInv (P ⊗ dP.dual) R dR.dual ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ (M ≫ (dS.T ≫ N))) ⊗ₘ 𝟙 dR.dual) ≫
          (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫
          (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ dR.coev)
        (whiskerRightIso (k8 dR dP (M ≫ (dS.T ≫ N)))
          ((assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫
            (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (slotLift dR dS dP M N) (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) (whiskerLeftIso (𝟙 (P ⊗ dP.dual) ⊗ₘ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫ (blockClose dS P ⊗ₘ 𝟙 dR.dual))) (qMoves dR dP Q)))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) (whiskerRightIso (restMoves dR dS dP Q M N) (assocInv (R ⊗ dP.dual) P dR.dual ≫ (assoc R dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) (whiskerLeftIso ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) (whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) (evalTailLower dR dP)))))) ≪⊗≫
      omegaTopClose dR dS dP M N Q := by
  rw [show kappaTop dR dS dP M N Q = kappaLower dR dP (M ≫ (dS.T ≫ N)) Q from rfl, kappaLower_assoc, omegaTop, omegaTopOpen_eq,
    kappaTail_eq_evalTailLower, qMoves_whisker, restMoves_whisker, bicat_trans_right, bicat_trans_right, bicat_trans_right]
  congr 1
  congr 1
  generalize (whiskerLeftIso dR.coev (whiskerRightIso (k2 dR (M ≫ (dS.T ≫ N)))
        (((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫
          ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫
          braid R dR.dual ≫ dR.ev)) ≪⊗≫
      whiskerLeftIso dR.coev (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (k3 dR dP (M ≫ (dS.T ≫ N)))
        ((assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫
          (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≪⊗≫
      whiskerLeftIso dR.coev (whiskerRightIso (lunitInvTensor R dR.dual)
        (((dP.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ (M ≫ (dS.T ≫ N))) ⊗ₘ 𝟙 dR.dual) ≫
          (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫
          (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫
      whiskerRightIso (k5 dR)
        (assocInv (unitObj B) R dR.dual ≫ ((dP.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫
          ((𝟙 (P ⊗ dP.dual) ⊗ₘ (M ≫ (dS.T ≫ N))) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫
          ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫
          braid R dR.dual ≫ dR.ev) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ dR.coev)
        (whiskerRightIso (k6 dR dP)
          (((𝟙 (P ⊗ dP.dual) ⊗ₘ (M ≫ (dS.T ≫ N))) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫
            ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫
            braid R dR.dual ≫ dR.ev))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (unitBlockMerge dP.coev dR.coev)
        (assocInv (P ⊗ dP.dual) R dR.dual ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ (M ≫ (dS.T ≫ N))) ⊗ₘ 𝟙 dR.dual) ≫
          (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫
          (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ dR.coev)
        (whiskerRightIso (k8 dR dP (M ≫ (dS.T ≫ N)))
          ((assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫
            (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) = A
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv, Category.id_comp, Category.comp_id, Category.assoc]
  calc _ = A.hom ⊗≫ (lunitInv (unitObj B)) ◁ ((dP.coev ⊗ₘ dR.coev) ◁ ((𝟙 (P ⊗ dP.dual) ⊗ₘ ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual)) ◁ (qMoves dR dP Q).hom)) ⊗≫
        ((lunitInv (unitObj B)) ◁ ((dP.coev ⊗ₘ dR.coev) ◁ ((unitBlockMerge (Q ⊗ₘ 𝟙 dP.dual) ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual)).hom ▷ (assocInv (R ⊗ dP.dual) P dR.dual ≫ (assoc R dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≫ (lunitInv (unitObj B)) ◁ ((dP.coev ⊗ₘ dR.coev) ◁ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual)) ◁ (evalTailLower dR dP).hom)) ≫ (lunitInv (unitObj B)) ◁ ((dP.coev ⊗ₘ dR.coev) ◁ ((unitBlockMerge (Q ⊗ₘ 𝟙 dP.dual) ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual)).inv ▷ (cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))))) ⊗≫
        (lunitInv (unitObj B)) ◁ ((slotLift dR dS dP M N).hom ▷ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ (cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)))) ⊗≫ (lunitInv (unitObj B)) ◁ ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁ ((restMoves dR dS dP Q M N).hom ▷ (cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))))) ⊗≫ (omegaTopClose dR dS dP M N Q).hom := by
        bicategory
    _ = A.hom ⊗≫ (lunitInv (unitObj B)) ◁ ((dP.coev ⊗ₘ dR.coev) ◁ ((𝟙 (P ⊗ dP.dual) ⊗ₘ ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual)) ◁ (qMoves dR dP Q).hom)) ⊗≫ (lunitInv (unitObj B)) ◁ ((dP.coev ⊗ₘ dR.coev) ◁ (((𝟙 (P ⊗ dP.dual) ⊗ₘ ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual)) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual))) ◁ (evalTailLower dR dP).hom)) ⊗≫
        (lunitInv (unitObj B)) ◁ ((slotLift dR dS dP M N).hom ▷ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ (cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)))) ⊗≫ (lunitInv (unitObj B)) ◁ ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁ ((restMoves dR dS dP Q M N).hom ▷ (cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))))) ⊗≫ (omegaTopClose dR dS dP M N Q).hom := by
        rw [whiskerLeft₂_exchange_cancel]
    _ = A.hom ⊗≫ (lunitInv (unitObj B)) ◁ ((dP.coev ⊗ₘ dR.coev) ◁ ((𝟙 (P ⊗ dP.dual) ⊗ₘ ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual)) ◁ (qMoves dR dP Q).hom)) ⊗≫
        ((lunitInv (unitObj B)) ◁ (((dP.coev ⊗ₘ dR.coev) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual))) ◁ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ◁ (evalTailLower dR dP).hom)) ≫ (lunitInv (unitObj B)) ◁ ((slotLift dR dS dP M N).hom ▷ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ (cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))))) ⊗≫ (lunitInv (unitObj B)) ◁ ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁ ((restMoves dR dS dP Q M N).hom ▷ (cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))))) ⊗≫ (omegaTopClose dR dS dP M N Q).hom := by
        bicategory
    _ = A.hom ⊗≫ (lunitInv (unitObj B)) ◁ ((dP.coev ⊗ₘ dR.coev) ◁ ((𝟙 (P ⊗ dP.dual) ⊗ₘ ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual)) ◁ (qMoves dR dP Q).hom)) ⊗≫
        ((lunitInv (unitObj B)) ◁ ((slotLift dR dS dP M N).hom ▷ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ (assocInv (R ⊗ dP.dual) P dR.dual ≫ (assoc R dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≫ (lunitInv (unitObj B)) ◁ (((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫ (blockClose dS P ⊗ₘ 𝟙 dR.dual)))) ◁ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ◁ (evalTailLower dR dP).hom))) ⊗≫ (lunitInv (unitObj B)) ◁ ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁ ((restMoves dR dS dP Q M N).hom ▷ (cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))))) ⊗≫ (omegaTopClose dR dS dP M N Q).hom := by
        rw [whiskerLeft_exchange_under]
    _ = A.hom ⊗≫ ((lunitInv (unitObj B)) ◁ (((dP.coev ⊗ₘ dR.coev) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual))) ◁ (qMoves dR dP Q).hom) ≫ (lunitInv (unitObj B)) ◁ ((slotLift dR dS dP M N).hom ▷ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ (assocInv (R ⊗ dP.dual) P dR.dual ≫ (assoc R dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ⊗≫
        (lunitInv (unitObj B)) ◁ ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁ ((𝟙 (P ⊗ dP.dual) ⊗ₘ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫ (blockClose dS P ⊗ₘ 𝟙 dR.dual))) ◁ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ◁ (evalTailLower dR dP).hom)))) ⊗≫ (lunitInv (unitObj B)) ◁ ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁ ((restMoves dR dS dP Q M N).hom ▷ (cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))))) ⊗≫ (omegaTopClose dR dS dP M N Q).hom := by
        bicategory
    _ = A.hom ⊗≫ ((lunitInv (unitObj B)) ◁ ((slotLift dR dS dP M N).hom ▷ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≫ (lunitInv (unitObj B)) ◁ (((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫ (blockClose dS P ⊗ₘ 𝟙 dR.dual)))) ◁ (qMoves dR dP Q).hom)) ⊗≫
        (lunitInv (unitObj B)) ◁ ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁ ((𝟙 (P ⊗ dP.dual) ⊗ₘ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫ (blockClose dS P ⊗ₘ 𝟙 dR.dual))) ◁ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ◁ (evalTailLower dR dP).hom)))) ⊗≫ (lunitInv (unitObj B)) ◁ ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁ ((restMoves dR dS dP Q M N).hom ▷ (cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))))) ⊗≫ (omegaTopClose dR dS dP M N Q).hom := by
        rw [whiskerLeft_exchange_under]
    _ = A.hom ⊗≫ (lunitInv (unitObj B)) ◁ ((slotLift dR dS dP M N).hom ▷ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫ (lunitInv (unitObj B)) ◁ ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁ ((𝟙 (P ⊗ dP.dual) ⊗ₘ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫ (blockClose dS P ⊗ₘ 𝟙 dR.dual))) ◁ (qMoves dR dP Q).hom))) ⊗≫
        ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))) ◁ (((𝟙 (P ⊗ dP.dual) ⊗ₘ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫ (blockClose dS P ⊗ₘ 𝟙 dR.dual))) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual))) ◁ (evalTailLower dR dP).hom) ≫ (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))) ◁ ((restMoves dR dS dP Q M N).hom ▷ (cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)))) ⊗≫ (omegaTopClose dR dS dP M N Q).hom := by
        bicategory
    _ = A.hom ⊗≫ (lunitInv (unitObj B)) ◁ ((slotLift dR dS dP M N).hom ▷ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫ (lunitInv (unitObj B)) ◁ ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁ ((𝟙 (P ⊗ dP.dual) ⊗ₘ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫ (blockClose dS P ⊗ₘ 𝟙 dR.dual))) ◁ (qMoves dR dP Q).hom))) ⊗≫
        ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))) ◁ ((restMoves dR dS dP Q M N).hom ▷ (assocInv (R ⊗ dP.dual) P dR.dual ≫ (assoc R dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≫ (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))) ◁ ((((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual))) ◁ (evalTailLower dR dP).hom)) ⊗≫ (omegaTopClose dR dS dP M N Q).hom := by
        rw [whiskerLeft_exchange_under]
    _ = _ := by
        bicategory

end Cattrace.ShadowDatum
