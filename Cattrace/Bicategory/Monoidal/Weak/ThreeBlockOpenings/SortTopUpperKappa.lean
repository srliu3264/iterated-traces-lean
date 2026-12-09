import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningUpper

/-!
# Sorting the upper top opening, helper: the grouped cells of `κ°` and `ω°^{top}` (DEFINITIONS only)

Part module of `lem_three_block_openings_sort_top_upper` (G2; design `lean/.sandbox/G2/residue_design/CANONICAL_FORMS.md` v3.4,
md5 aab8048c, §3 (i), §5 the mirror dictionary, §6 the module cut; UPPER_NOTES.md §1): the three DEFINITIONS of
`Weak.ThreeBlockOpeningsSortTopKappa` (G3 hand MS: `slotLift`, `qMoves`, `restMoves`) read through the mirror dictionary of
`def_shadow_functor_either_side`. No new notion — each is one group of consecutive cells of a LANDED upper isomorphism, given a
name so that the re-ordered left route (`lhs_reorderedMirror`, the statement module `Weak.ThreeBlockOpeningsSortTopUpper`) can
be written cell by cell:

* `qMovesMirror` = the group (k9°)-(k12°) of `kappaMirror` (`ShadowRearrangementUpper`) on the seven trailing factors;
* `slotLiftMirror` = the cells 2-5 of `omegaTopOpenMirror` (`ShadowThreeBlockOpeningUpper`) on the two factors they act on;
* `restMovesMirror` = the five cells of `omegaTopOpenRestMirror` at factor level.

The THEOREMS of MS's module (`kappaLower_assoc`, `kappaTail_eq_evalTailLower`, `qMoves_whisker`, `omegaTopOpen_eq`,
`restMoves_whisker`: the chains regrouped, every cell verbatim) are the tools of the proof of `lhs_reorderedMirror` (node
`lem_three_block_openings_sort_top_upper_reorder`) and are written with that proof, not here.

Dictionary used (UPPER_NOTES.md §1; the header of `ShadowThreeBlockOpeningUpper`): the box in the SECOND slot `1_{R'} ⊗ (−)`
(so `tensorRightComp ↔ tensorLeftComp` inside the box and the slot `C'_P ⊗ (−)` ↔ `(−) ⊗ C'_P`, so `compTensorLeftId ↔
compTensorRightId`, `tensorIdCompLeft ↔ tensorIdCompRight`, `tensorLeftComp ↔ tensorRightComp` outside it), `unitBlockMerge ↔
blockUnitMerge`, `blockInterchange f g ↔ (blockInterchange g f).symm`, `innerOpen ↔ innerOpenMirror`, `blockClose ↔ blockCloseMirror`,
`k9`-`k12 ↔ k9Mirror`-`k12Mirror`, `L•_I ↔ R•_I`, `a• ↔ a`, `b_{X,Y} ↔ b_{Y,X}`, tensor factors reversed (left-nested words),
`Iso.prod (refl C'_P) (−) ↔ Iso.prod (−) (refl C'_P)`. Over `[SymmetricMonoidalBicategoryWeak B]`; every cell genuine, none a cast.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (N : S ⟶ R)

/-! ### The box moves (k9°)-(k12°) of `kappaMirror` as one cell on the closing word -/

/-- The group (k9°)-(k12°) of `kappaMirror` (the box `N` moved back through the closing word of `S`, inside the slot `1_{R'} ⊗ (−)`)
as ONE cell on the seven trailing factors: `a_{R',S,S'⊗S} ⊙ (1 ⊗ a•_{S,S',S}) ⊙ (1 ⊗ (E'_S ⊗ U_S)) ⊙ (1 ⊗ L_S) ⊙ (1 ⊗ N) ⊙ b_{R',R} ⊙ E'_R ≅
(U_{R'⊗S} ⊗ (U_{S'} ⊗ N)) ⊙ a_{R',S,S'⊗R} ⊙ (1 ⊗ a•_{S,S',R}) ⊙ (1 ⊗ (E'_S ⊗ U_R)) ⊙ (1 ⊗ L_R) ⊙ b_{R',R} ⊙ E'_R`; `kappaMirror`'s (k9°)-(k12°)
are this cell under the first three factors `R•_I ⊙ (C'_R ⊗ C'_S) ⊙ ((1 ⊗ M) ⊗ U_{S'⊗S})`. Mirror of `qMoves` (MS) cell by cell:
`k9 dR N ↦ k9Mirror dR N`, `k10 dR dS N ↦ k10Mirror dR dS N`, `k11 ↦ k11Mirror`, `k12 ↦ k12Mirror`, the whiskering 1-cells read through the
dictionary (`assocInv (S⊗S') S R' ↦ assoc R' S (S'⊗S)`, `a_{S,S',S} ⊗ 1 ↦ 1 ⊗ a•_{S,S',S}`, `(U_S ⊗ E'_S) ⊗ 1 ↦ 1 ⊗ (E'_S ⊗ U_S)`, `R_− ⊗ 1 ↦
1 ⊗ L_−`, `braid R R' ↦ braid R' R`). -/
def qMovesMirror :
    assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫
        (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R ≫ dR.ev ≅
      (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫
        (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev :=
  Iso.refl _ ≪⊗≫
  whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ S))
    (whiskerLeftIso (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S)
      (whiskerLeftIso (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S))
        (whiskerRightIso (k9Mirror dR N) (braid dR.dual R ≫ dR.ev)))) ≪⊗≫
  whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ S))
    (whiskerLeftIso (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S)
      (whiskerRightIso (k10Mirror dR dS N)
        ((𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫
  whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ S))
    (whiskerRightIso (k11Mirror dR dS N)
      ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫
        braid dR.dual R ≫ dR.ev)) ≪⊗≫
  whiskerRightIso (k12Mirror dR dS N)
    ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫
      (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev) ≪⊗≫ Iso.refl _

/-! ### The shape of `omegaTopOpenMirror`: the slot group, the rest -/

variable {P : B} (dP : ShadowDatum .upper P) (Q : P ⟶ R)

/-- The slot group of `omegaTopOpenMirror` (its cells 2-5) as ONE cell on the two factors `(C'_R ⊗ C'_P) ⊙ ((1 ⊗ F) ⊗ U_{P'⊗P})`,
`F = M ⊙ (T_S ⊙ N)`: isolate `C'_R ⊙ (1 ⊗ F)` in the slot `(−) ⊗ C'_P` (`compTensorRightId`), open the pair `S` inside
(`innerOpenMirror dR dS M N` in the slot), take `R•_I` out (`tensorIdCompRight⁻¹`) and `C'_R ⊗ C'_S` out (`compTensorRightId⁻¹`).
Mirror of `slotLift` (MS) cell by cell: `compTensorLeftId C'_P C'_R (F ⊗ 1) ↦ compTensorRightId C'_P C'_R (1 ⊗ F)`, `map₂Iso (Iso.prod
(refl C'_P) (innerOpen dR dS M N)) ↦ map₂Iso (Iso.prod (innerOpenMirror dR dS M N) (refl C'_P))`, `(tensorIdCompLeft C'_P L•_I −)⁻¹ ↦
(tensorIdCompRight C'_P R•_I −)⁻¹`, `(U_I ⊗ L•_I) ◁ (compTensorLeftId C'_P (C'_S ⊗ C'_R) −)⁻¹ ↦ (R•_I ⊗ U_I) ◁ (compTensorRightId C'_P
(C'_R ⊗ C'_S) −)⁻¹` — exactly the cells 2-5 of the landed `omegaTopOpenMirror`. -/
def slotLiftMirror (M : R ⟶ S) (N : S ⟶ P) :
    (dR.coev ⊗ₘ dP.coev) ≫ ((𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≅
      (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫
        ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ assoc dR.dual S (dS.dual ⊗ P) ≫
            (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) :=
  compTensorRightId dP.coev dR.coev (𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) ≪⊗≫
    (tensorFun B).map₂Iso (Iso.prod (innerOpenMirror dR dS M N) (Iso.refl dP.coev)) ≪⊗≫
    (tensorIdCompRight dP.coev (runitInv (unitObj B))
      ((dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ assoc dR.dual S (dS.dual ⊗ P) ≫
        (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P))).symm ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))
      (compTensorRightId dP.coev (dR.coev ⊗ₘ dS.coev)
        (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ assoc dR.dual S (dS.dual ⊗ P) ≫
          (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P))).symm ≪⊗≫
    Iso.refl _

/-- `omegaTopOpenRestMirror`'s five cells as ONE cell on the factors `((boxes ⊙ a ⊙ (1 ⊗ f°)) ⊗ U_{P'⊗P}) ⊙ (U_{R'⊗P} ⊗ (1_{P'} ⊗ Q))`,
`f° = blockCloseMirror dS P`: the slot word split in two (`tensorRightComp⁻¹` twice), the passive block `1 ⊗ Q` past `1 ⊗ f°` and past
`a` (`blockInterchange⁻¹`), the three-block box (`blockUnitMerge`). `omegaTopOpenRestMirror` is this cell under
`R•_I ⊙ (R•_I ⊗ U_I) ⊙ ((C'_R ⊗ C'_S) ⊗ C'_P)` with the shift word and the evaluations behind. Mirror of `restMoves` (MS) cell by
cell: `(tensorLeftComp U_{P⊗P'} boxes (a• ⊙ (f ⊗ 1)))⁻¹ ↦ (tensorRightComp boxes (a ⊙ (1 ⊗ f°)) U_{P'⊗P})⁻¹`, `(tensorLeftComp U a• (f ⊗
1))⁻¹ ↦ (tensorRightComp a (1 ⊗ f°) U)⁻¹`, `blockInterchange (Q ⊗ 1) (f ⊗ 1) ↦ (blockInterchange (1 ⊗ f°) (1 ⊗ Q)).symm`,
`blockInterchange (Q ⊗ 1) a• ↦ (blockInterchange a (1 ⊗ Q)).symm`, `unitBlockMerge (Q ⊗ 1) boxes ↦ blockUnitMerge boxes (1 ⊗ Q)` —
exactly the five cells of the landed `omegaTopOpenRestMirror`. -/
def restMovesMirror (M : R ⟶ S) (N : S ⟶ P) :
    ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ assoc dR.dual S (dS.dual ⊗ P) ≫
          (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫
        (𝟙 (dR.dual ⊗ P) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≅
      (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫
        (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫
        ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) :=
  Iso.refl _ ≪⊗≫
  whiskerRightIso
    (tensorRightComp ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))
      (assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P)) (dP.dual ⊗ P)).symm
    (𝟙 (dR.dual ⊗ P) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≪⊗≫
  whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P))
    (whiskerRightIso
      (tensorRightComp (assoc dR.dual S (dS.dual ⊗ P)) (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P)
        (dP.dual ⊗ P)).symm
      (𝟙 (dR.dual ⊗ P) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ≪⊗≫
  whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P))
    (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ P))
      (blockInterchange (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) (𝟙 dP.dual ⊗ₘ Q)).symm) ≪⊗≫
  whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P))
    (whiskerRightIso
      (blockInterchange (assoc dR.dual S (dS.dual ⊗ P)) (𝟙 dP.dual ⊗ₘ Q)).symm
      ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) ≪⊗≫
  whiskerRightIso
    (blockUnitMerge ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) (𝟙 dP.dual ⊗ₘ Q))
    ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫
      ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) ≪⊗≫ Iso.refl _

end Cattrace.ShadowDatum
