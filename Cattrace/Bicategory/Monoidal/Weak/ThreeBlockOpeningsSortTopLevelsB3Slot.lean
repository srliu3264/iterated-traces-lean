import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsSortTopLevels

/-!
# Sorting the top opening, Part B3 (slot cells): bc's `coevMoveS`/`boxMoveN` cells without the P-closing tail (hand MS)

Every cell of `coevMoveS` but its last (`mergeP`) and every cell of `boxMoveN` acts inside the slot `Hom(I ⊗ I, U_{P⊗P'} ⊗ (P ⊗ R'))` and
is whiskered on the right by the P-closing tail (split in `coevMoveS`, merged in `boxMoveN`). `slotS` and `slotN` are these cells with
that whisker stripped (`coevMoveS_eq`/`boxMoveN_eq` read off, cell for cell), and `tailMergeP` is `mergeP` at the slot's end: the
P-closing tail `T` (split) ≅ `Tm` (merged). Then `coevMoveS = L•_I ◁ (slotS ▷ T) ⊙ L•_I ◁ (slot ◁ tailMergeP)` and
`boxMoveN = L•_I ◁ (slotN ▷ Tm)` up to re-association (`coevMoveS_slot`, `boxMoveN_slot`, Part B3b), so that `mergeP` and `boxMoveQ`'s
`splitP` cancel by one whisker exchange (`exchangeIso`) and the whole of B3 is the slot identity `slotS ≪⊗≫ slotN = …` (Part B3a).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- The slot part of W1a (`coevMoveP`'s target): `C'_P ⊗ C'_R` then the seven slot factors of the pair `S`, right-nested. -/
abbrev slotW1a : unitObj B ⊗ unitObj B ⟶ (P ⊗ dP.dual) ⊗ (P ⊗ dR.dual) :=
  (dP.coev ⊗ₘ dR.coev) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ≫
    (𝟙 (P ⊗ dP.dual) ⊗ₘ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)) ≫
    (𝟙 (P ⊗ dP.dual) ⊗ₘ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (runit S ⊗ₘ 𝟙 dR.dual)) ≫
    (𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dR.dual))

/-- The slot part of W2 (`coevWord`): the three coevaluations, `M` under `U_{S⊗S'}`, the `S`-closing word merged at `S`, the box `N`. -/
abbrev slotW2 : unitObj B ⊗ unitObj B ⟶ (P ⊗ dP.dual) ⊗ (P ⊗ dR.dual) :=
  (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫
    (𝟙 (P ⊗ dP.dual) ⊗ₘ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (S ⊗ dS.dual) S dR.dual) ≫
    (𝟙 (P ⊗ dP.dual) ⊗ₘ (blockClose dS S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dR.dual))

/-- The slot part of `boxMoveN`'s target (= `boxMoveQ`'s source): the three coevaluations, the joined boxes, the `S`-closing at the
carried `P`. -/
abbrev slotW3 : unitObj B ⊗ unitObj B ⟶ (P ⊗ dP.dual) ⊗ (P ⊗ dR.dual) :=
  (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫
    (𝟙 (P ⊗ dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫
    (𝟙 (P ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual))

/-- The P-closing tail, split (κ's and `coevMoveS`'s form). -/
abbrev tailSplit : (P ⊗ dP.dual) ⊗ (P ⊗ dR.dual) ⟶ unitObj B :=
  assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫
    (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev

/-- The P-closing tail, merged (`coevWord`'s and `boxMoveN`'s form). -/
abbrev tailMerged : (P ⊗ dP.dual) ⊗ (P ⊗ dR.dual) ⟶ unitObj B :=
  assocInv (P ⊗ dP.dual) P dR.dual ≫ (blockClose dP P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev

/-- bc's `mergeP` at the slot's end: the three P-closing factors merged (`tensorRightComp₃`), `tailSplit ≅ tailMerged`. -/
def tailMergeP : tailSplit dR dP Q ≅ tailMerged dR dP Q :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (P ⊗ dP.dual) P dR.dual)
      (whiskerRightIso (tensorRightComp₃ (assoc P dP.dual P) (𝟙 P ⊗ₘ dP.ev) (runit P) dR.dual)
        ((Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫
    Iso.refl _

/-- `coevMoveS`'s first eight cells (the seven lifts of `innerOpen`'s coevaluation part and `mergeS`) in the slot, without the
tail whisker: `slotW1a ≅ slotW2`. -/
def slotS : slotW1a dR dS dP M N ≅ slotW2 dR dS dP M N :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((dP.coev ⊗ₘ dR.coev)) (whiskerRightIso (tensorLeftComp (P ⊗ dP.dual) ((M ⊗ₘ 𝟙 dR.dual)) ((lunitInv S ⊗ₘ 𝟙 dR.dual)) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ dP.dual))) (k2 dR M)) ≪≫ (tensorLeftComp (P ⊗ dP.dual) ((lunitInv R ⊗ₘ 𝟙 dR.dual)) (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual))).symm) ((𝟙 (P ⊗ dP.dual) ⊗ₘ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (runit S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dR.dual)))) ≪⊗≫
    whiskerLeftIso ((dP.coev ⊗ₘ dR.coev)) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (lunitInv R ⊗ₘ 𝟙 dR.dual))) (whiskerRightIso (tensorLeftComp (P ⊗ dP.dual) (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ dP.dual))) (k3 dR dS M)) ≪≫ (tensorLeftComp (P ⊗ dP.dual) (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual))).symm) ((𝟙 (P ⊗ dP.dual) ⊗ₘ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (runit S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dR.dual))))) ≪⊗≫
    whiskerLeftIso ((dP.coev ⊗ₘ dR.coev)) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ dP.dual))) (lunitInvTensor R dR.dual)) ≪≫ (tensorLeftComp (P ⊗ dP.dual) (lunitInv (R ⊗ dR.dual)) (assocInv (unitObj B) R dR.dual)).symm) ((𝟙 (P ⊗ dP.dual) ⊗ₘ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (runit S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dR.dual)))) ≪⊗≫
    whiskerRightIso (compTensorLeftId dP.coev dR.coev (lunitInv (R ⊗ dR.dual)) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl dP.coev) (k5 dR)) ≪≫ (tensorIdCompLeft dP.coev (lunitInv (unitObj B)) (𝟙 (unitObj B) ⊗ₘ dR.coev)).symm) ((𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (unitObj B) R dR.dual) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (runit S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dR.dual))) ≪⊗≫
    whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((dP.coev ⊗ₘ (𝟙 (unitObj B) ⊗ₘ dR.coev))) (whiskerRightIso (tensorLeftComp (P ⊗ dP.dual) (assocInv (unitObj B) R dR.dual) (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ dP.dual))) (k6 dR dS)) ≪≫ (tensorLeftComp (P ⊗ dP.dual) ((dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))) (assocInv (S ⊗ dS.dual) R dR.dual)).symm) ((𝟙 (P ⊗ dP.dual) ⊗ₘ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (runit S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dR.dual))))) ≪⊗≫
    whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerRightIso (compTensorLeftId dP.coev (𝟙 (unitObj B) ⊗ₘ dR.coev) (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl dP.coev) (unitBlockMerge dS.coev dR.coev))) ((𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (S ⊗ dS.dual) R dR.dual) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (runit S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dR.dual)))) ≪⊗≫
    whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))) (whiskerRightIso (tensorLeftComp (P ⊗ dP.dual) (assocInv (S ⊗ dS.dual) R dR.dual) (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ dP.dual))) (k8 dR dS M)) ≪≫ (tensorLeftComp (P ⊗ dP.dual) ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) (assocInv (S ⊗ dS.dual) S dR.dual)).symm) ((𝟙 (P ⊗ dP.dual) ⊗ₘ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (runit S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dR.dual))))) ≪⊗≫
    whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (S ⊗ dS.dual) S dR.dual)) (whiskerRightIso (tensorLeftComp₃ (P ⊗ dP.dual) (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) (runit S ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ dP.dual))) (tensorRightComp₃ (assoc S dS.dual S) (𝟙 S ⊗ₘ dS.ev) (runit S) dR.dual))) ((𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dR.dual))))))) ≪⊗≫
  Iso.refl _

/-- `boxMoveN`'s seven cells (`splitS`, the four lifted `k9Gen`-`k12Gen` at `N`, the lifted join, `mergeS'`) in the slot, without the
tail whisker: `slotW2 ≅ slotW3`. -/
def slotN : slotW2 dR dS dP M N ≅ slotW3 dR dS dP M N :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (S ⊗ dS.dual) S dR.dual)) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ dP.dual))) (tensorRightComp₃ (assoc S dS.dual S) (𝟙 S ⊗ₘ dS.ev) (runit S) dR.dual).symm) ≪≫ (tensorLeftComp₃ (P ⊗ dP.dual) (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) (runit S ⊗ₘ 𝟙 dR.dual)).symm) ((𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dR.dual))))))) ≪⊗≫
    whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (S ⊗ dS.dual) S dR.dual)) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual))) ((tensorLeftComp (P ⊗ dP.dual) ((runit S ⊗ₘ 𝟙 dR.dual)) ((N ⊗ₘ 𝟙 dR.dual)) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ dP.dual))) (k9Gen N dR.dual)) ≪≫ (tensorLeftComp (P ⊗ dP.dual) (((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ((runit P ⊗ₘ 𝟙 dR.dual))).symm))))))) ≪⊗≫
    whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (S ⊗ dS.dual) S dR.dual)) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual))) (whiskerRightIso (tensorLeftComp (P ⊗ dP.dual) (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) (((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ dP.dual))) (k10Gen dS.ev N dR.dual)) ≪≫ (tensorLeftComp (P ⊗ dP.dual) (((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual)) (((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual))).symm) ((𝟙 (P ⊗ dP.dual) ⊗ₘ (runit P ⊗ₘ 𝟙 dR.dual)))))))) ≪⊗≫
    whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (S ⊗ dS.dual) S dR.dual)) (whiskerRightIso (tensorLeftComp (P ⊗ dP.dual) ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)) (((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual)) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ dP.dual))) (k11Gen dS.dual S N dR.dual)) ≪≫ (tensorLeftComp (P ⊗ dP.dual) ((((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ((assoc P dS.dual S ⊗ₘ 𝟙 dR.dual))).symm) ((𝟙 (P ⊗ dP.dual) ⊗ₘ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (runit P ⊗ₘ 𝟙 dR.dual))))))) ≪⊗≫
    whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))) (whiskerRightIso (tensorLeftComp (P ⊗ dP.dual) (assocInv (S ⊗ dS.dual) S dR.dual) ((((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ dP.dual))) (k12Gen dS.dual S N dR.dual)) ≪≫ (tensorLeftComp (P ⊗ dP.dual) (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) (assocInv (P ⊗ dS.dual) S dR.dual)).symm) ((𝟙 (P ⊗ dP.dual) ⊗ₘ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (runit P ⊗ₘ 𝟙 dR.dual)))))) ≪⊗≫
    whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))) (whiskerRightIso (tensorLeftComp (P ⊗ dP.dual) ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ dP.dual))) (unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)))) ((𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (runit P ⊗ₘ 𝟙 dR.dual))))) ≪⊗≫
    whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) (whiskerLeftIso ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))) (whiskerLeftIso ((𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual)) ((tensorLeftComp₃ (P ⊗ dP.dual) (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) (runit P ⊗ₘ 𝟙 dR.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (P ⊗ dP.dual))) (tensorRightComp₃ (assoc P dS.dual S) (𝟙 P ⊗ₘ dS.ev) (runit P) dR.dual))))))) ≪⊗≫
  Iso.refl _

end Cattrace.ShadowDatum
