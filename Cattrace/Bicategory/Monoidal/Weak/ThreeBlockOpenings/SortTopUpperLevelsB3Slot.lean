import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortTopUpperLevels

/-!
# Sorting the upper top opening, Part B3° (slot forms): the slot words and the slot cells of `coevMoveSMirror`, `boxMoveNMirror`

Part of `lem_three_block_openings_sort_top_upper_levels` (G3 hand MF, for G2): the MIRROR of MS's landed `ThreeBlockOpeningsSortTopLevelsB3Slot`
(md5 670be118) under the dictionary of `def_shadow_functor_either_side`. The slot is `(−) ⊗ U_{P'⊗P}` (the lower's `U_{P⊗P'} ⊗ (−)`): the words
`slotW1aMirror` (W1a°'s slot part), `slotW2Mirror` (`coevWordMirror`'s), `slotW3Mirror` (`boxMoveNMirror`'s target), the P-closing tails `tailSplitMirror`
/ `tailMergedMirror`, bc's `mergeP°` as `tailMergePMirror`, and the cells of `coevMoveSMirror_eq` (first eight) and `boxMoveNMirror_eq`
(`SortTopUpperLevels`) with the tail whisker stripped: `slotSMirror`, `slotNMirror`. The cell texts are GENERATED from `coevMoveSMirror_eq` /
`boxMoveNMirror_eq` by removing the outer `R•_I ◁` and the tail whisker, exactly as MS's `slotS`/`slotN` are the stripped cells of `coevMoveS_eq` /
`boxMoveN_eq` (checked on the landed lower text, 15 cells, before generating). Every cell genuine.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- The slot part of W1a° (`coevMovePMirror`'s target): `C'_R ⊗ C'_P` then the seven slot factors of the pair `S`, right-nested, in the slot
`(−) ⊗ U_{P'⊗P}`. Mirror of `slotW1a`. -/
abbrev slotW1aMirror : unitObj B ⊗ unitObj B ⟶ (dR.dual ⊗ P) ⊗ (dP.dual ⊗ P) :=
  (dR.coev ⊗ₘ dP.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ runitInv S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫
    ((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫
    ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ lunit S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫
    ((𝟙 dR.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))

/-- The slot part of W2° (`coevWordMirror`): the three coevaluations, `M` under `U_{S'⊗S}`, the `S`-closing word merged at `S`, the box `N`.
Mirror of `slotW2`. -/
abbrev slotW2Mirror : unitObj B ⊗ unitObj B ⟶ (dR.dual ⊗ P) ⊗ (dP.dual ⊗ P) :=
  (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫
    (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ (assoc dR.dual S (dS.dual ⊗ S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫
    ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))

/-- The slot part of `boxMoveNMirror`'s target (= `boxMoveQMirror`'s source): the three coevaluations, the joined boxes, the `S`-closing at the
carried `P`. Mirror of `slotW3`. -/
abbrev slotW3Mirror : unitObj B ⊗ unitObj B ⟶ (dR.dual ⊗ P) ⊗ (dP.dual ⊗ P) :=
  (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫
    (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫
    ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ P))

/-- The P-closing tail, split (κ°'s and `coevMoveSMirror`'s form). Mirror of `tailSplit`. -/
abbrev tailSplitMirror : (dR.dual ⊗ P) ⊗ (dP.dual ⊗ P) ⟶ unitObj B :=
  assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev

/-- The P-closing tail, merged (`coevWordMirror`'s and `boxMoveNMirror`'s form). Mirror of `tailMerged`. -/
abbrev tailMergedMirror : (dR.dual ⊗ P) ⊗ (dP.dual ⊗ P) ⟶ unitObj B :=
  assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev

/-- bc's `mergeP°` at the slot's end: the three P-closing factors merged (`tensorLeftComp₃`), `tailSplitMirror ≅ tailMergedMirror`. Mirror of
`tailMergeP`. -/
def tailMergePMirror : tailSplitMirror dR dP Q ≅ tailMergedMirror dR dP Q :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc dR.dual P (dP.dual ⊗ P)) (whiskerRightIso (tensorLeftComp₃ dR.dual (assocInv P dP.dual P) (dP.ev ⊗ₘ 𝟙 P) (lunit P)) ((𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫
    Iso.refl _

/-- `coevMoveSMirror`'s first eight cells (the seven lifts of `innerOpenMirror`'s coevaluation part and `mergeS°`) in the slot, without the
tail whisker: `slotW1aMirror ≅ slotW2Mirror`. Mirror of `slotS`. -/
def slotSMirror : slotW1aMirror dR dS dP M N ≅ slotW2Mirror dR dS dP M N :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (dR.coev ⊗ₘ dP.coev) (whiskerRightIso (tensorRightComp (𝟙 dR.dual ⊗ₘ M) (𝟙 dR.dual ⊗ₘ runitInv S) (dP.dual ⊗ P) ≪≫ (tensorFun B).map₂Iso (Iso.prod (k2Mirror dR M) (Iso.refl (𝟙 (dP.dual ⊗ P)))) ≪≫ (tensorRightComp (𝟙 dR.dual ⊗ₘ runitInv R) (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (unitObj B))) (dP.dual ⊗ P)).symm) (((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ lunit S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)))) ≪⊗≫
    whiskerLeftIso (dR.coev ⊗ₘ dP.coev) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ runitInv R) ⊗ₘ 𝟙 (dP.dual ⊗ P)) (whiskerRightIso (tensorRightComp (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (unitObj B))) (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) (dP.dual ⊗ P) ≪≫ (tensorFun B).map₂Iso (Iso.prod (k3Mirror dR dS M) (Iso.refl (𝟙 (dP.dual ⊗ P)))) ≪≫ (tensorRightComp (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev)) (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) (dP.dual ⊗ P)).symm) (((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ lunit S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))))) ≪⊗≫
    whiskerLeftIso (dR.coev ⊗ₘ dP.coev) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (runitInvTensor dR.dual R) (Iso.refl (𝟙 (dP.dual ⊗ P)))) ≪≫ (tensorRightComp (runitInv (dR.dual ⊗ R)) (assoc dR.dual R (unitObj B)) (dP.dual ⊗ P)).symm) (((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ lunit S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)))) ≪⊗≫
    whiskerRightIso (compTensorRightId dP.coev dR.coev (runitInv (dR.dual ⊗ R)) ≪≫ (tensorFun B).map₂Iso (Iso.prod (k5Mirror dR) (Iso.refl dP.coev)) ≪≫ (tensorIdCompRight dP.coev (runitInv (unitObj B)) (dR.coev ⊗ₘ 𝟙 (unitObj B))).symm) ((assoc dR.dual R (unitObj B) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ lunit S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ dP.coev) (whiskerRightIso (tensorRightComp (assoc dR.dual R (unitObj B)) (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev)) (dP.dual ⊗ P) ≪≫ (tensorFun B).map₂Iso (Iso.prod (k6Mirror dR dS) (Iso.refl (𝟙 (dP.dual ⊗ P)))) ≪≫ (tensorRightComp (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.coev) (assoc dR.dual R (dS.dual ⊗ S)) (dP.dual ⊗ P)).symm) (((𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ lunit S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerRightIso (compTensorRightId dP.coev (dR.coev ⊗ₘ 𝟙 (unitObj B)) (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.coev) ≪≫ (tensorFun B).map₂Iso (Iso.prod (blockUnitMerge dR.coev dS.coev) (Iso.refl dP.coev))) ((assoc dR.dual R (dS.dual ⊗ S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ lunit S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) (whiskerRightIso (tensorRightComp (assoc dR.dual R (dS.dual ⊗ S)) (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) (dP.dual ⊗ P) ≪≫ (tensorFun B).map₂Iso (Iso.prod (k8Mirror dR dS M) (Iso.refl (𝟙 (dP.dual ⊗ P)))) ≪≫ (tensorRightComp ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) (assoc dR.dual S (dS.dual ⊗ S)) (dP.dual ⊗ P)).symm) (((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ lunit S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) (whiskerRightIso (tensorRightComp₃ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) (𝟙 dR.dual ⊗ₘ lunit S) (dP.dual ⊗ P) ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorLeftComp₃ dR.dual (assocInv S dS.dual S) (dS.ev ⊗ₘ 𝟙 S) (lunit S)) (Iso.refl (𝟙 (dP.dual ⊗ P))))) ((𝟙 dR.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)))))) ≪⊗≫
  Iso.refl _

/-- `boxMoveNMirror`'s seven cells (`splitS°`, the four lifted `k9MirrorGen`-`k12MirrorGen` at `N`, the lifted join, `mergeS'°`) in the slot,
without the tail whisker: `slotW2Mirror ≅ slotW3Mirror`. Mirror of `slotN`. -/
def slotNMirror : slotW2Mirror dR dS dP M N ≅ slotW3Mirror dR dS dP M N :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (tensorLeftComp₃ dR.dual (assocInv S dS.dual S) (dS.ev ⊗ₘ 𝟙 S) (lunit S)).symm (Iso.refl (𝟙 (dP.dual ⊗ P)))) ≪≫ (tensorRightComp₃ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) (𝟙 dR.dual ⊗ₘ lunit S) (dP.dual ⊗ P)).symm) ((𝟙 dR.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) (tensorRightComp (𝟙 dR.dual ⊗ₘ lunit S) (𝟙 dR.dual ⊗ₘ N) (dP.dual ⊗ P) ≪≫ (tensorFun B).map₂Iso (Iso.prod (k9MirrorGen dR.dual N) (Iso.refl (𝟙 (dP.dual ⊗ P)))) ≪≫ (tensorRightComp (𝟙 dR.dual ⊗ₘ (𝟙 (unitObj B) ⊗ₘ N)) (𝟙 dR.dual ⊗ₘ lunit P) (dP.dual ⊗ P)).symm)))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) (whiskerRightIso (tensorRightComp (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) (𝟙 dR.dual ⊗ₘ (𝟙 (unitObj B) ⊗ₘ N)) (dP.dual ⊗ P) ≪≫ (tensorFun B).map₂Iso (Iso.prod (k10MirrorGen dR.dual dS.ev N) (Iso.refl (𝟙 (dP.dual ⊗ P)))) ≪≫ (tensorRightComp (𝟙 dR.dual ⊗ₘ (𝟙 (S ⊗ dS.dual) ⊗ₘ N)) (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 P)) (dP.dual ⊗ P)).symm) ((𝟙 dR.dual ⊗ₘ lunit P) ⊗ₘ 𝟙 (dP.dual ⊗ P))))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ S) ⊗ₘ 𝟙 (dP.dual ⊗ P)) (whiskerRightIso (tensorRightComp (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) (𝟙 dR.dual ⊗ₘ (𝟙 (S ⊗ dS.dual) ⊗ₘ N)) (dP.dual ⊗ P) ≪≫ (tensorFun B).map₂Iso (Iso.prod (k11MirrorGen dR.dual S dS.dual N) (Iso.refl (𝟙 (dP.dual ⊗ P)))) ≪≫ (tensorRightComp (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ N))) (𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) (dP.dual ⊗ P)).symm) (((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ lunit P) ⊗ₘ 𝟙 (dP.dual ⊗ P))))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) (whiskerRightIso (tensorRightComp (assoc dR.dual S (dS.dual ⊗ S)) (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ N))) (dP.dual ⊗ P) ≪≫ (tensorFun B).map₂Iso (Iso.prod (k12MirrorGen dR.dual S dS.dual N) (Iso.refl (𝟙 (dP.dual ⊗ P)))) ≪≫ (tensorRightComp (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) (assoc dR.dual S (dS.dual ⊗ P)) (dP.dual ⊗ P)).symm) (((𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ lunit P) ⊗ₘ 𝟙 (dP.dual ⊗ P)))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) (whiskerRightIso (tensorRightComp ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) (dP.dual ⊗ P) ≪≫ (tensorFun B).map₂Iso (Iso.prod (blockUnitMerge (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N)) (Iso.refl (𝟙 (dP.dual ⊗ P))))) ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((𝟙 dR.dual ⊗ₘ lunit P) ⊗ₘ 𝟙 (dP.dual ⊗ P))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ P)) (tensorRightComp₃ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 P)) (𝟙 dR.dual ⊗ₘ lunit P) (dP.dual ⊗ P) ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorLeftComp₃ dR.dual (assocInv S dS.dual P) (dS.ev ⊗ₘ 𝟙 P) (lunit P)) (Iso.refl (𝟙 (dP.dual ⊗ P)))))))) ≪⊗≫
  Iso.refl _

end Cattrace.ShadowDatum
