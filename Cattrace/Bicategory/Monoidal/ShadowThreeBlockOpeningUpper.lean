import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCellsUpper
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracketUpper

/-!
# The partial openings `ω°^{top}`, `ω°^{bot}` of the three-block necklace (upper side, on the mirror functor)

DAG node `def_shadow_three_block_necklace_upper`, paragraph PARTIAL OPENINGS: `ω°^{top}_1 : Ψ°^{top}_1 ⇒ Φ°_3^{[1]}`
opens the pair `S` inside the top block `1_R ⊗ (M ⊙ (T_S ⊙ N))` of the mirrored two-block necklace
`Ψ°^{top}_1 = Φ^{mir}_{R,P}(M ⊙ T_S ⊙ N, Q)`, the new block taking the middle place; `ω°^{bot}_1 : Ψ°^{bot}_1 ⇒
Φ°_3^{[1]}` opens the pair `P` inside the bottom block `1_S ⊗ (N ⊙ (T_P ⊙ Q))` of `Ψ°^{bot}_1 = Φ^{mir}_{R,S}(M, N ⊙
T_P ⊙ Q)`, the new block taking the last place. This module is the lower module
`Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpening` read through the mirror dictionary of
`def_shadow_functor_either_side`, declaration by declaration: each is a composite of the invertible constraint
cells of `Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCellsUpper` (the node's (w1°)-(w5°)), glued by `≪⊗≫`:

* `omegaTopOpenMirror` ((w1°)-(w3°) and the tensorators distributing the passive block): the top block
  `C'_R ⊙ (1 ⊗ (M ⊙ T_S ⊙ N))` is isolated inside `(−) ⊗ C'_P`, opened by `innerOpenMirror dR dS M N`, and the
  result distributed into the word, `C'_S` joining `C'_R ⊗ C'_P` and `R•_I` giving `R•_I ⊙ (R•_I ⊗ U_I)`.
* `omegaTopCloseMirror` ((w4°), (w5°)): the closing word `f° = blockCloseMirror dS P` crosses the mirrored cyclic
  shift (`strandShiftSecondMirror`, landing on `P^{(3)mir} = cyclicShiftThreeMirror`) and is closed at the
  evaluations (`closeOpenMirror dP dS`), `E'_S` joining `E'_P ⊗ E'_R` and `R_I` giving `(R_I ⊗ U_I) ⊙ R_I`.
* `omegaTopMirror := omegaTopOpenMirror ≪≫ omegaTopCloseMirror`.
* `omegaBotOpenMirror` ((w1°)-(w3°) with the passive block distributed): the block `C'_S ⊙ (1_S ⊗ (N ⊙ T_P ⊙ Q))`
  (the lower side's bottom block, here the last tensor factor) is isolated inside `C'_R ⊗ (−)`, opened by
  `innerOpenMirror dS dP N Q`, and the result distributed, `C'_P` joining `C'_R ⊗ C'_S` on the right and `R•_I`
  giving `R•_I ⊙ (U_I ⊗ R•_I)`.
* `omegaBotCloseMirror` ((w4°), through `omegaBotTailMirror`): the closing word `f°' = blockCloseMirror dP R` crosses
  the mirrored cyclic shift in its first slot (`strandShiftFirstMirror`, giving
  `cyclicShiftMirror (P ⊗ (P' ⊗ R)) R' S S'`), is closed at the evaluations (`closeOpenMirror dR dP`), and the
  evaluations are regrouped (`evalTailMirror`).
* `omegaBotRebracketFrontMirror`, `omegaBotRebracketBackMirror` ((w5°)): the associator words of that route
  identified with those of `P^{(3)mir} = cyclicShiftThreeMirror` (`runitInvUnitSplit`, the naturality of `a` at the
  coevaluations and the boxes, `rebracketPreMirror`, `braidNat` at the rebracketing of the five strands under the
  braiding, `rebracketPostAMirror`, `rebracketPostBMirror` of
  `Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracketUpper`).
* `omegaBotMirror := omegaBotOpenMirror ≪≫ omegaBotCloseMirror ≪≫ omegaBotRebracketFrontMirror ≪≫
  omegaBotRebracketBackMirror`.

The fixed choices (the node's "a fixed choice" in (w5°)) are those of the cells module, of `cyclicShiftThreeMirror`
and of the rebracketing module; as on the lower side, `P^{(3)mir}` is aligned with the block the lower side calls the
top block (the mirror dictionary is applied to the whole configuration, `P^{(3)mir}` included), so `ω°^{top}` needs
no associator-level cell beyond `strandShiftSecondMirror` and the whole of (w5°) falls on `ω°^{bot}`. Under the
mirror dictionary the lower module's `unitBlockMerge ↔ blockUnitMerge`, `compTensorLeftId ↔ compTensorRightId`,
`tensorIdCompLeft ↔ tensorIdCompRight`, `tensorLeftComp ↔ tensorRightComp`, `blockInterchange f g ↔
(blockInterchange g f).symm`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- The second part of `omegaTopOpenMirror`: with `(C'_R ⊗ C'_S) ⊗ C'_P` in place, the rest of the opened top block
`(boxes ⊙ a ⊙ (1 ⊗ f°)) ⊗ U_{P'⊗P}` is split into three factors (`tensorRightComp⁻¹`) and the passive block
`U ⊗ (1_P ⊗ Q)` moved back past `1 ⊗ f°` and `a` (`blockInterchange⁻¹`) to merge with the boxes
(`blockUnitMerge`), giving the three-block boxes `((1_R ⊗ M) ⊗ (1_S ⊗ N)) ⊗ (1_P ⊗ Q)`. Mirror of
`omegaTopOpenRest`. -/
def omegaTopOpenRestMirror :
    runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
        ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫
        ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ assoc dR.dual S (dS.dual ⊗ P) ≫
            (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫
        (𝟙 (dR.dual ⊗ P) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫
        cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) ≅
      runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
        ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫
        (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫
        (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫
        ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫
        cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))
      (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)
        (whiskerRightIso
          (tensorRightComp ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))
            (assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P)) (dP.dual ⊗ P)).symm
          ((𝟙 (dR.dual ⊗ P) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫
            cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))
      (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)
        (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P))
          (whiskerRightIso
            (tensorRightComp (assoc dR.dual S (dS.dual ⊗ P)) (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P)
              (dP.dual ⊗ P)).symm
            ((𝟙 (dR.dual ⊗ P) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫
              cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))
      (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)
        (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P))
          (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ P))
            (whiskerRightIso
              (blockInterchange (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) (𝟙 dP.dual ⊗ₘ Q)).symm
              (cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))
      (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)
        (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P))
          (whiskerRightIso
            (blockInterchange (assoc dR.dual S (dS.dual ⊗ P)) (𝟙 dP.dual ⊗ₘ Q)).symm
            (((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫
              cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))
      (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)
        (whiskerRightIso
          (blockUnitMerge ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) (𝟙 dP.dual ⊗ₘ Q))
          ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫
            ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫
            cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))) ≪⊗≫
    Iso.refl _

/-- The first half of `ω°^{top}_1`: `Ψ°^{top}_1 ≅ R•_I ⊙ (R•_I ⊗ U_I) ⊙ ((C'_R ⊗ C'_S) ⊗ C'_P) ⊙ (((1_R ⊗ M) ⊗ (1_S ⊗ N))
⊗ (1_P ⊗ Q)) ⊙ (a_{R',S,S'⊗P} ⊗ U_{P'⊗R}) ⊙ ((1_R ⊗ f°) ⊗ U_{P'⊗R}) ⊙ P^{mir}_{R,P} ⊙ (E'_P ⊗ E'_R) ⊙ R_I`,
`f° = blockCloseMirror dS P`: `blockUnitMerge⁻¹` and `compTensorRightId` isolate `C'_R ⊙ (1 ⊗ box)` inside
`(−) ⊗ C'_P`, `innerOpenMirror dR dS M N` opens it, `tensorIdCompRight⁻¹`, `compTensorRightId⁻¹`,
`tensorRightComp⁻¹` distribute the opened word, and `blockInterchange⁻¹`, `blockUnitMerge` put the passive block
`1_P ⊗ Q` back beside the two others. Mirror of `omegaTopOpen`. -/
def omegaTopOpenMirror :
    passengerTopMirror dR dS dP M N Q ≅
      runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
        ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫
        (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫
        (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫
        ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫
        cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    -- the passive block `1_P ⊗ Q` moved after the top block
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dP.coev)
      (whiskerRightIso
        (blockUnitMerge (𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) (𝟙 dP.dual ⊗ₘ Q)).symm
        (cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)))) ≪⊗≫
    -- `C'_R ⊙ (1 ⊗ box)` isolated inside `(−) ⊗ C'_P`
    whiskerLeftIso (runitInv (unitObj B))
      (whiskerRightIso (compTensorRightId dP.coev dR.coev (𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))))
        ((𝟙 (dR.dual ⊗ P) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫
          cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ≪⊗≫
    -- (w1°)-(w3°): the inner opening
    whiskerLeftIso (runitInv (unitObj B))
      (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (innerOpenMirror dR dS M N) (Iso.refl dP.coev)))
        ((𝟙 (dR.dual ⊗ P) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫
          cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ≪⊗≫
    -- the opened word distributed: `R•_I` out
    whiskerLeftIso (runitInv (unitObj B))
      (whiskerRightIso
        (tensorIdCompRight dP.coev (runitInv (unitObj B))
          ((dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫
            assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P))).symm
        ((𝟙 (dR.dual ⊗ P) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫
          cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ≪⊗≫
    -- `C'_R ⊗ C'_S` out
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))
      (whiskerRightIso
        (compTensorRightId dP.coev (dR.coev ⊗ₘ dS.coev)
          (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫
            assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P))).symm
        ((𝟙 (dR.dual ⊗ P) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫
          cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)))) ≪⊗≫
    omegaTopOpenRestMirror dR dS dP M N Q

/-- The tail of `ω°^{top}_1` ((w4°), (w5°)): `((1_R ⊗ f°) ⊗ U_{P'⊗R}) ⊙ P^{mir}_{R,P} ⊙ (E'_P ⊗ E'_R) ⊙ R_I ≅
P^{mir(P')}_{R,Y} ⊙ (rebr° ⊗ U_{R⊗R'}) ⊙ ((E'_S ⊗ E'_P) ⊗ E'_R) ⊙ (R_I ⊗ U_I) ⊙ R_I` with `Y = S ⊗ (S' ⊗ P)`,
`f° = blockCloseMirror dS P`, `rebr° = a_{S,S'⊗P,P'} ⊙ (U_S ⊗ a_{S',P,P'}) ⊙ a•_{S,S',P⊗P'}`: `f°` crosses the
mirrored cyclic shift (`strandShiftSecondMirror`), is isolated inside `(−) ⊗ E'_R` (`tensorIdCompRight`) and
closed there (`closeOpenMirror dP dS`), and the result is distributed (`tensorIdCompRight⁻¹`,
`compTensorRightId⁻¹`, `tensorRightComp₃`). Mirror of `omegaTopTail`. -/
def omegaTopTailMirror :
    ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ cyclicShiftMirror R dR.dual P dP.dual ≫
        (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) ≅
      cyclicShiftMirror R dR.dual (S ⊗ (dS.dual ⊗ P)) dP.dual ≫
        ((assoc S (dS.dual ⊗ P) dP.dual ≫ (𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ≫
            assocInv S dS.dual (P ⊗ dP.dual)) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫
        ((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso
      (strandShiftSecondMirror R dR.dual P dP.dual (S ⊗ (dS.dual ⊗ P)) (blockCloseMirror dS P))
      ((dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirror R dR.dual (S ⊗ (dS.dual ⊗ P)) dP.dual)
      (whiskerRightIso (tensorIdCompRight dR.ev (blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) dP.ev)
        (runit (unitObj B))) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirror R dR.dual (S ⊗ (dS.dual ⊗ P)) dP.dual)
      (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (closeOpenMirror dP dS) (Iso.refl dR.ev)))
        (runit (unitObj B))) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirror R dR.dual (S ⊗ (dS.dual ⊗ P)) dP.dual)
      (whiskerRightIso
        (tensorIdCompRight dR.ev (assoc S (dS.dual ⊗ P) dP.dual)
          ((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ≫ assocInv S dS.dual (P ⊗ dP.dual) ≫
            (dS.ev ⊗ₘ dP.ev) ≫ runit (unitObj B))).symm
        (runit (unitObj B))) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirror R dR.dual (S ⊗ (dS.dual ⊗ P)) dP.dual)
      (whiskerLeftIso (assoc S (dS.dual ⊗ P) dP.dual ⊗ₘ 𝟙 (R ⊗ dR.dual))
        (whiskerRightIso
          (tensorIdCompRight dR.ev (𝟙 S ⊗ₘ assoc dS.dual P dP.dual)
            (assocInv S dS.dual (P ⊗ dP.dual) ≫ (dS.ev ⊗ₘ dP.ev) ≫ runit (unitObj B))).symm
          (runit (unitObj B)))) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirror R dR.dual (S ⊗ (dS.dual ⊗ P)) dP.dual)
      (whiskerLeftIso (assoc S (dS.dual ⊗ P) dP.dual ⊗ₘ 𝟙 (R ⊗ dR.dual))
        (whiskerLeftIso ((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual))
          (whiskerRightIso
            (tensorIdCompRight dR.ev (assocInv S dS.dual (P ⊗ dP.dual))
              ((dS.ev ⊗ₘ dP.ev) ≫ runit (unitObj B))).symm
            (runit (unitObj B))))) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirror R dR.dual (S ⊗ (dS.dual ⊗ P)) dP.dual)
      (whiskerLeftIso (assoc S (dS.dual ⊗ P) dP.dual ⊗ₘ 𝟙 (R ⊗ dR.dual))
        (whiskerLeftIso ((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual))
          (whiskerLeftIso (assocInv S dS.dual (P ⊗ dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual))
            (whiskerRightIso (compTensorRightId dR.ev (dS.ev ⊗ₘ dP.ev) (runit (unitObj B))).symm
              (runit (unitObj B)))))) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirror R dR.dual (S ⊗ (dS.dual ⊗ P)) dP.dual)
      (whiskerRightIso
        (tensorRightComp₃ (assoc S (dS.dual ⊗ P) dP.dual) (𝟙 S ⊗ₘ assoc dS.dual P dP.dual)
          (assocInv S dS.dual (P ⊗ dP.dual)) (R ⊗ dR.dual))
        (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ≪⊗≫
    Iso.refl _

/-- The second half of `ω°^{top}_1`: `omegaTopTailMirror` whiskered into the word after the three-block boxes and
`a_{R',S,S'⊗P} ⊗ U_{P'⊗R}`; the result is `Φ°_3^{[1]}` with `P^{(3)mir}_{[1]} = cyclicShiftThreeMirror` unfolded.
Mirror of `omegaTopClose`. -/
def omegaTopCloseMirror :
    runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
        ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫
        (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫
        (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫
        ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫
        cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) ≅
      necklaceThreeMirror dR dS dP M N Q :=
  whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))
    (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)
      (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R))
          (omegaTopTailMirror dR dS dP))))) ≪⊗≫
    Iso.refl _

/-- The partial opening `ω°^{top}_1 : Ψ°^{top}_1 ≅ Φ°_3^{[1]}` (the node's PARTIAL OPENINGS, upper side): the pair `S`
inside the top block of `Ψ°^{top}_1 = Φ^{mir}_{R,P}(M ⊙ (T_S ⊙ N), Q)` is opened by the cells (w1°)-(w5°),
`omegaTopOpenMirror` then `omegaTopCloseMirror`. `ω°^{top}_2 = omegaTopMirror dS dP dR N Q M`,
`ω°^{top}_3 = omegaTopMirror dP dR dS Q M N`. Mirror of `omegaTop`. -/
def omegaTopMirror : passengerTopMirror dR dS dP M N Q ≅ necklaceThreeMirror dR dS dP M N Q :=
  omegaTopOpenMirror dR dS dP M N Q ≪≫ omegaTopCloseMirror dR dS dP M N Q


/-! ### `ω°^{bot}` -/

/-- The evaluations of the route of `ω°^{bot}` regrouped: `(E'_S ⊗ (E'_P ⊗ E'_R)) ⊙ (U_I ⊗ R_I) ⊙ R_I ≅
a•_{S⊗S',P⊗P',R⊗R'} ⊙ ((E'_S ⊗ E'_P) ⊗ E'_R) ⊙ (R_I ⊗ U_I) ⊙ R_I` (`runitUnitMerge`, the naturality of `a•` at
`(E'_S, E'_P, E'_R)`). Mirror of `evalTail`. -/
def evalTailMirror :
    (dS.ev ⊗ₘ (dP.ev ⊗ₘ dR.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≫ runit (unitObj B) ≅
      assocInv (S ⊗ dS.dual) (P ⊗ dP.dual) (R ⊗ dR.dual) ≫ ((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫
        (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B) :=
  whiskerLeftIso (dS.ev ⊗ₘ (dP.ev ⊗ₘ dR.ev)) runitUnitMerge ≪⊗≫
    whiskerRightIso (assocInvNat dS.ev dP.ev dR.ev)
      ((runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) ≪⊗≫
    Iso.refl _

/-- The second part of `omegaBotOpenMirror`: the passive block `(1_R ⊗ M) ⊗ U_{S'⊗R}` moved back past `U ⊗ (1 ⊗ f°')`
and `a` (`blockInterchange`) to merge with the boxes of the opened block (`unitBlockMerge`), giving
`(1_R ⊗ M) ⊗ ((1_S ⊗ N) ⊗ (1_P ⊗ Q))`. Mirror of `omegaBotOpenRest`. -/
def omegaBotOpenRestMirror :
    runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫
        (dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) ≫
        (𝟙 (dR.dual ⊗ R) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ≫
        (𝟙 (dR.dual ⊗ R) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫
        (𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ≫
        ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R)) ≫
        cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) ≅
      runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫
        (dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) ≫
        ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ≫
        (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫
        (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ≫
        cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B))
      (whiskerLeftIso (dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev))
        (whiskerLeftIso (𝟙 (dR.dual ⊗ R) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)))
          (whiskerLeftIso (𝟙 (dR.dual ⊗ R) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))
            (whiskerRightIso
              (blockInterchange (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))
              (cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B))
      (whiskerLeftIso (dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev))
        (whiskerLeftIso (𝟙 (dR.dual ⊗ R) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)))
          (whiskerRightIso
            (blockInterchange (𝟙 dR.dual ⊗ₘ M) (assoc dS.dual P (dP.dual ⊗ R)))
            ((𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ≫
              cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B))
      (whiskerLeftIso (dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev))
        (whiskerRightIso
          (unitBlockMerge (𝟙 dR.dual ⊗ₘ M) ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)))
          ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫
            (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ≫
            cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))) ≪⊗≫
    Iso.refl _

/-- The first half of `ω°^{bot}_1`: `Ψ°^{bot}_1 ≅ R•_I ⊙ (U_I ⊗ R•_I) ⊙ (C'_R ⊗ (C'_S ⊗ C'_P)) ⊙ ((1_R ⊗ M) ⊗ ((1_S ⊗ N)
⊗ (1_P ⊗ Q))) ⊙ (U_{R'⊗S} ⊗ a_{S',P,P'⊗R}) ⊙ (U_{R'⊗S} ⊗ (1_S ⊗ f°')) ⊙ P^{mir}_{R,S} ⊙ (E'_S ⊗ E'_R) ⊙ R_I`,
`f°' = blockCloseMirror dP R`: `unitBlockMerge⁻¹` and `compTensorLeftId` isolate `C'_S ⊙ (1_S ⊗ box')` inside
`C'_R ⊗ (−)`, `innerOpenMirror dS dP N Q` opens it, `tensorIdCompLeft⁻¹`, `compTensorLeftId⁻¹`, `tensorLeftComp⁻¹`
distribute the opened word, and `omegaBotOpenRestMirror` puts the passive block `1_R ⊗ M` back beside the two
others. Mirror of `omegaBotOpen`. -/
def omegaBotOpenMirror :
    passengerBotMirror dR dS dP M N Q ≅
      runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫
        (dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) ≫
        ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ≫
        (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫
        (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ≫
        cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    -- the passive block `1_R ⊗ M` moved after the opened block
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerRightIso
        (unitBlockMerge (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q)))).symm
        (cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)))) ≪⊗≫
    -- `C'_S ⊙ (1_S ⊗ box')` isolated inside `C'_R ⊗ (−)`
    whiskerLeftIso (runitInv (unitObj B))
      (whiskerRightIso (compTensorLeftId dR.coev dS.coev (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q))))
        (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R)) ≫
          cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ≪⊗≫
    -- (w1°)-(w3°): the inner opening
    whiskerLeftIso (runitInv (unitObj B))
      (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl dR.coev) (innerOpenMirror dS dP N Q)))
        (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R)) ≫
          cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ≪⊗≫
    -- the opened word distributed: `R•_I` out
    whiskerLeftIso (runitInv (unitObj B))
      (whiskerRightIso
        (tensorIdCompLeft dR.coev (runitInv (unitObj B))
          ((dS.coev ⊗ₘ dP.coev) ≫ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫
            assoc dS.dual P (dP.dual ⊗ R) ≫ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))).symm
        (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R)) ≫
          cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ≪⊗≫
    -- `C'_S ⊗ C'_P` out
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B))
      (whiskerRightIso
        (compTensorLeftId dR.coev (dS.coev ⊗ₘ dP.coev)
          (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫
            assoc dS.dual P (dP.dual ⊗ R) ≫ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))).symm
        (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R)) ≫
          cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)))) ≪⊗≫
    -- the boxes, `a`, `1_S ⊗ f°'` as separate factors
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B))
      (whiskerLeftIso (dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev))
        (whiskerRightIso
          ((tensorLeftComp (dR.dual ⊗ R) ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))
              (assoc dS.dual P (dP.dual ⊗ R) ≫ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))).symm ≪≫
            whiskerLeftIso (𝟙 (dR.dual ⊗ R) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)))
              (tensorLeftComp (dR.dual ⊗ R) (assoc dS.dual P (dP.dual ⊗ R))
                (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)).symm)
          (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R)) ≫
            cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))) ≪⊗≫
    omegaBotOpenRestMirror dR dS dP M N Q

/-- The tail of `ω°^{bot}_1` ((w4°)): `(U_{R'⊗S} ⊗ (1_S ⊗ f°')) ⊙ P^{mir}_{R,S} ⊙ (E'_S ⊗ E'_R) ⊙ R_I ≅ P^{mir(R')}_{Y°,S} ⊙
(U_{S⊗S'} ⊗ φ°) ⊙ a•_{S⊗S',P⊗P',R⊗R'} ⊙ ((E'_S ⊗ E'_P) ⊗ E'_R) ⊙ (R_I ⊗ U_I) ⊙ R_I` with `Y° = P ⊗ (P' ⊗ R)`,
`f°' = blockCloseMirror dP R`, `φ° = a_{P,P'⊗R,R'} ⊙ (U_P ⊗ a_{P',R,R'}) ⊙ a•_{P,P',R⊗R'}`: `f°'` crosses the mirrored
cyclic shift (`strandShiftFirstMirror`), is isolated inside `E'_S ⊗ (−)` (`tensorIdCompLeft`) and closed there
(`closeOpenMirror dR dP`), the result is distributed (`tensorIdCompLeft⁻¹`, `compTensorLeftId⁻¹`, `tensorLeftComp₃`)
and the evaluations regrouped (`evalTailMirror`). Mirror of `omegaBotTail`. -/
def omegaBotTailMirror :
    (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫
        (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) ≅
      cyclicShiftMirror (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual ≫
        (𝟙 (S ⊗ dS.dual) ⊗ₘ (assoc P (dP.dual ⊗ R) dR.dual ≫ (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) ≫
            assocInv P dP.dual (R ⊗ dR.dual))) ≫
        assocInv (S ⊗ dS.dual) (P ⊗ dP.dual) (R ⊗ dR.dual) ≫ ((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫
        (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso
      (strandShiftFirstMirror R dR.dual S dS.dual (P ⊗ (dP.dual ⊗ R)) (blockCloseMirror dP R))
      ((dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirror (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual)
      (whiskerRightIso (tensorIdCompLeft dS.ev (blockCloseMirror dP R ⊗ₘ 𝟙 dR.dual) dR.ev)
        (runit (unitObj B))) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirror (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual)
      (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl dS.ev) (closeOpenMirror dR dP)))
        (runit (unitObj B))) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirror (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual)
      (whiskerRightIso
        ((tensorIdCompLeft dS.ev (assoc P (dP.dual ⊗ R) dR.dual)
            ((𝟙 P ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv P dP.dual (R ⊗ dR.dual) ≫
              (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))).symm ≪≫
          whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ assoc P (dP.dual ⊗ R) dR.dual)
            ((tensorIdCompLeft dS.ev (𝟙 P ⊗ₘ assoc dP.dual R dR.dual)
                (assocInv P dP.dual (R ⊗ dR.dual) ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))).symm ≪≫
              whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (𝟙 P ⊗ₘ assoc dP.dual R dR.dual))
                ((tensorIdCompLeft dS.ev (assocInv P dP.dual (R ⊗ dR.dual))
                    ((dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))).symm ≪≫
                  whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ assocInv P dP.dual (R ⊗ dR.dual))
                    (compTensorLeftId dS.ev (dP.ev ⊗ₘ dR.ev) (runit (unitObj B))).symm)))
        (runit (unitObj B))) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirror (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual)
      (whiskerRightIso
        (tensorLeftComp₃ (S ⊗ dS.dual) (assoc P (dP.dual ⊗ R) dR.dual) (𝟙 P ⊗ₘ assoc dP.dual R dR.dual)
          (assocInv P dP.dual (R ⊗ dR.dual)))
        ((dS.ev ⊗ₘ (dP.ev ⊗ₘ dR.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≫ runit (unitObj B))) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirror (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual)
      (whiskerLeftIso
        (𝟙 (S ⊗ dS.dual) ⊗ₘ (assoc P (dP.dual ⊗ R) dR.dual ≫ (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) ≫
            assocInv P dP.dual (R ⊗ dR.dual)))
        (evalTailMirror dR dS dP)) ≪⊗≫
    Iso.refl _

/-- The common suffix of the words of `ω°^{bot}_1` after the braiding: `(U_{S⊗S'} ⊗ φ°) ⊙ a•_{S⊗S',P⊗P',R⊗R'} ⊙
((E'_S ⊗ E'_P) ⊗ E'_R) ⊙ (R_I ⊗ U_I) ⊙ R_I`, `φ°` the associators of `closeOpenMirror dR dP`. Mirror of
`omegaBotSuffix`. -/
abbrev omegaBotSuffixMirror : (S ⊗ dS.dual) ⊗ ((P ⊗ (dP.dual ⊗ R)) ⊗ dR.dual) ⟶ unitObj B :=
  (𝟙 (S ⊗ dS.dual) ⊗ₘ (assoc P (dP.dual ⊗ R) dR.dual ≫ (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) ≫
      assocInv P dP.dual (R ⊗ dR.dual))) ≫
    assocInv (S ⊗ dS.dual) (P ⊗ dP.dual) (R ⊗ dR.dual) ≫ ((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫
    (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)

/-- (w5°) for `ω°^{bot}_1`, before the braiding: the word of the route of `ω°^{bot}` (after `omegaBotTailMirror`)
brought to the shape of `Φ°_3^{[1]}` up to the braiding of `R'`: `runitInvUnitSplit` at the unit end, the naturality
of `a` at `(C'_R, C'_S, C'_P)` and at the three boxes, `rebracketPreMirror` for the associators before the braiding,
and `braidNat U_{R'} ρ°` crossing the braiding with the rebracketing `ρ° = a_{S,S'⊗P,P'⊗R} ⊙ (U_S ⊗ a_{S',P,P'⊗R})` of
the five strands. Mirror of `omegaBotRebracketFront`. -/
def omegaBotRebracketFrontMirror :
    runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫
        (dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) ≫
        ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ≫
        (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫
        cyclicShiftMirror (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual ≫ omegaBotSuffixMirror dR dS dP ≅
      runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
        ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫
        (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫
        (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫
        assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ≫
        braid dR.dual ((S ⊗ (dS.dual ⊗ P)) ⊗ (dP.dual ⊗ R)) ≫
        ((assoc S (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ⊗ₘ 𝟙 dR.dual) ≫
        assoc S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))) dR.dual ≫
        (𝟙 S ⊗ₘ assoc dS.dual (P ⊗ (dP.dual ⊗ R)) dR.dual) ≫
        assocInv S dS.dual ((P ⊗ (dP.dual ⊗ R)) ⊗ dR.dual) ≫ omegaBotSuffixMirror dR dS dP :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso runitInvUnitSplit
      ((dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) ≫
        ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ≫
        (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫
        cyclicShiftMirror (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual ≫ omegaBotSuffixMirror dR dS dP) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))
      (whiskerRightIso (assocNat dR.coev dS.coev dP.coev).symm
        (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ≫
          (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫
          cyclicShiftMirror (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual ≫ omegaBotSuffixMirror dR dS dP))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))
      (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)
        (whiskerRightIso
          (assocNat (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N) (𝟙 dP.dual ⊗ₘ Q)).symm
          ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫
            cyclicShiftMirror (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual ≫ omegaBotSuffixMirror dR dS dP)))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))
      (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)
        (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))
          (whiskerRightIso (rebracketPreMirror (dP.dual ⊗ R) P dS.dual S dR.dual)
            (braid dR.dual (S ⊗ (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R)))) ≫
              assoc S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))) dR.dual ≫
              (𝟙 S ⊗ₘ assoc dS.dual (P ⊗ (dP.dual ⊗ R)) dR.dual) ≫
              assocInv S dS.dual ((P ⊗ (dP.dual ⊗ R)) ⊗ dR.dual) ≫ omegaBotSuffixMirror dR dS dP))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))
      (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)
        (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))
          (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R))
            (whiskerLeftIso (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R))
              (whiskerRightIso
                (braidNat (𝟙 dR.dual)
                  (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))))
                (assoc S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))) dR.dual ≫
                  (𝟙 S ⊗ₘ assoc dS.dual (P ⊗ (dP.dual ⊗ R)) dR.dual) ≫
                  assocInv S dS.dual ((P ⊗ (dP.dual ⊗ R)) ⊗ dR.dual) ≫
                  omegaBotSuffixMirror dR dS dP))))))) ≪⊗≫
    Iso.refl _

/-- (w5°) for `ω°^{bot}_1`, after the braiding: `rebracketPostAMirror` and `rebracketPostBMirror` at
`(R', R, P', P, S', S)`, whiskered after the braiding of `Φ°_3^{[1]}`; the result is `Φ°_3^{[1]}` with
`P^{(3)mir}_{[1]} = cyclicShiftThreeMirror` unfolded. Mirror of `omegaBotRebracketBack`. -/
def omegaBotRebracketBackMirror :
    runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
        ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫
        (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫
        (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫
        assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ≫
        braid dR.dual ((S ⊗ (dS.dual ⊗ P)) ⊗ (dP.dual ⊗ R)) ≫
        ((assoc S (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ⊗ₘ 𝟙 dR.dual) ≫
        assoc S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))) dR.dual ≫
        (𝟙 S ⊗ₘ assoc dS.dual (P ⊗ (dP.dual ⊗ R)) dR.dual) ≫
        assocInv S dS.dual ((P ⊗ (dP.dual ⊗ R)) ⊗ dR.dual) ≫ omegaBotSuffixMirror dR dS dP ≅
      necklaceThreeMirror dR dS dP M N Q :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))
      (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)
        (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))
          (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R))
            (whiskerLeftIso (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R))
              (whiskerLeftIso (braid dR.dual ((S ⊗ (dS.dual ⊗ P)) ⊗ (dP.dual ⊗ R)))
                (whiskerRightIso
                  (rebracketPostAMirror dR.dual R dP.dual P dS.dual S ≪≫
                    rebracketPostBMirror dR.dual R dP.dual P dS.dual S)
                  (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
                    runit (unitObj B))))))))) ≪⊗≫
    Iso.refl _

/-- The second half of `ω°^{bot}_1` before the rebracketing: `omegaBotTailMirror` whiskered into the word of
`omegaBotOpenMirror`. Mirror of `omegaBotClose`. -/
def omegaBotCloseMirror :
    runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫
        (dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) ≫
        ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ≫
        (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫
        (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ≫
        cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) ≅
      runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫
        (dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) ≫
        ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ≫
        (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫
        cyclicShiftMirror (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual ≫ omegaBotSuffixMirror dR dS dP :=
  whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B))
    (whiskerLeftIso (dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev))
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)))
        (whiskerLeftIso (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))
          (omegaBotTailMirror dR dS dP))))) ≪⊗≫
    Iso.refl _

/-- The partial opening `ω°^{bot}_1 : Ψ°^{bot}_1 ≅ Φ°_3^{[1]}` (the node's PARTIAL OPENINGS, upper side): the pair `P`
inside the block `1_S ⊗ (N ⊙ (T_P ⊙ Q))` of `Ψ°^{bot}_1 = Φ^{mir}_{R,S}(M, N ⊙ (T_P ⊙ Q))` (the lower side's bottom
block, here the last tensor factor) is opened by the cells (w1°)-(w5°): `omegaBotOpenMirror` ((w1°)-(w3°)),
`omegaBotCloseMirror` ((w4°)), `omegaBotRebracketFrontMirror` and `omegaBotRebracketBackMirror` ((w5°)).
`ω°^{bot}_2 = omegaBotMirror dS dP dR N Q M`, `ω°^{bot}_3 = omegaBotMirror dP dR dS Q M N`. Mirror of `omegaBot`. -/
def omegaBotMirror : passengerBotMirror dR dS dP M N Q ≅ necklaceThreeMirror dR dS dP M N Q :=
  omegaBotOpenMirror dR dS dP M N Q ≪≫ omegaBotCloseMirror dR dS dP M N Q ≪≫
    omegaBotRebracketFrontMirror dR dS dP M N Q ≪≫ omegaBotRebracketBackMirror dR dS dP M N Q

end ShadowDatum

end Cattrace
