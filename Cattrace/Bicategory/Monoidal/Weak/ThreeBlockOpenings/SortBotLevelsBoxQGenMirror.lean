import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevMirror

/-!
# Sorting the bottom opening, upper side: the generic `boxMoveQMirror` (`boxQGenMirror`) and the level word W3° with free letters

DAG node `lem_three_block_openings_sort_bot_upper_levels` (G2 hand su): the mirror of bc's `SortBotLevelsBoxQGen` (f70e9b31) under the
design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), generated from the landed text (`gen/gen_all.py`: `boxQGenMirror` by letter
substitution on `UpperLevels.boxMoveQMirror` (5aed4ff3), checked identical to the token mirror of bc's `boxQGen`). On su's base
`SortBotLevelsCoevGenMirror` (letters `cR cS cP eS eP M N`), with `Q : P ⟶ R` explicit and `tail' : R' ⊗ R ⟶ V` for the rest after `Q` (so
`tail = (𝟙 R' ⊗ₘ Q) ≫ tail'`): `boxWordGenMirror` = `Upper.boxWordMirror` with free letters and `boxQGenMirror : boxNWordGenMirror … ((𝟙 R' ⊗ₘ Q) ≫
tail') ≅ boxWordGenMirror …` = `UpperLevels.boxMoveQMirror`'s text with the letters free — the `P`-closing split, `k9MirrorGen R' Q`,
`k10MirrorGen R' eP Q`, `k11MirrorGen R' P P' Q`, `k12MirrorGen R' P P' Q`, the two `blockInterchange`s past the slot's `S`-closing, the join
`blockUnitMerge ((1⊗M)⊗(1⊗N)) (1⊗Q)`, the `P`-closing merged at `R`. The instance bridges `boxWordMirror_eq_gen`, `boxMoveQMirror_eq_gen` are
`rfl` (as bc's). Over `[MonoidalBicategoryWeak B]`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Gen

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]
variable {R R' S S' P P' V : B} (cR : unitObj B ⟶ R' ⊗ R) (cS : unitObj B ⟶ S' ⊗ S) (cP : unitObj B ⟶ P' ⊗ P)
  (eS : S ⊗ S' ⟶ unitObj B) (eP : P ⊗ P' ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R) (tail' : R' ⊗ R ⟶ V)

/-- The level word W3° (`Upper.boxWordMirror` = `levelPrefixMirror ⊙ closingWordMirror`) with free letters: the boxes joined, the `S`-closing in the
slot `(−) ⊗ U_{Bx}` at `P`, the `P`-closing at `R`, then `tail'` (`b_{R',R} ⊙ E'_R` at the instance). Mirror of bc's `boxWordGen`. -/
abbrev boxWordGenMirror : unitObj B ⟶ V :=
  runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((cR ⊗ₘ cS) ⊗ₘ cP) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ (𝟙 P' ⊗ₘ Q)) ≫ (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ R)) ≫ ((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 (P' ⊗ R)) ≫ assoc R' P (P' ⊗ R) ≫ (𝟙 R' ⊗ₘ blockCloseMirrorGen eP R) ≫ tail'

/-- `boxMoveQMirror` (`UpperLevels`) with free letters, generated from the landed text by letter substitution (`gen/gen_all.py` in this hand's sandbox),
so that `boxMoveQMirror dR dS dP M N Q = boxQGenMirror dR.coev dS.coev dP.coev dS.ev dP.ev M N Q (braid dR.dual R ≫ dR.ev)` is an instance by `rfl`
(`SortBotLevelsCoevMirror`). CELL_ORDER §2b mirrored: the box `Q` before the closing word of `P` — the `P`-closing split, `k9MirrorGen`, `k10MirrorGen E'_P`, `k11MirrorGen P P'`,
`k12MirrorGen P P'` at `Q`, the passive block `U_{P'} ⊗ Q` back past the two `S`-closing slot factors (`omegaTopOpenRestMirror`'s two `blockInterchange⁻¹`),
the join `blockUnitMerge`, the `P`-closing merged at `R` into `closingWordMirror`'s form. Mirror of `boxMoveQ`. -/
def boxQGenMirror :
    boxNWordGenMirror cR cS cP eS eP M N ((𝟙 R' ⊗ₘ Q) ≫ tail') ≅
      boxWordGenMirror cR cS cP eS eP M N Q tail' :=
  Iso.refl _ ≪⊗≫
    -- the P-closing word split
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cR ⊗ₘ cS) ⊗ₘ cP)) (whiskerLeftIso ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (assoc R' P (P' ⊗ P)) (whiskerRightIso ((tensorLeftComp₃ R' (assocInv P P' P) (eP ⊗ₘ 𝟙 P) (lunit P)).symm) ((𝟙 R' ⊗ₘ Q) ≫ tail')))))))) ≪⊗≫
    -- k9MirrorGen Q
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cR ⊗ₘ cS) ⊗ₘ cP)) (whiskerLeftIso ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (assoc R' P (P' ⊗ P)) (whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv P P' P)) (whiskerLeftIso ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P))) (whiskerRightIso (k9MirrorGen R' Q) (tail')))))))))) ≪⊗≫
    -- k10MirrorGen E'_P Q
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cR ⊗ₘ cS) ⊗ₘ cP)) (whiskerLeftIso ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (assoc R' P (P' ⊗ P)) (whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv P P' P)) (whiskerRightIso (k10MirrorGen R' eP Q) ((𝟙 R' ⊗ₘ lunit R) ≫ tail'))))))))) ≪⊗≫
    -- k11MirrorGen P P' Q
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cR ⊗ₘ cS) ⊗ₘ cP)) (whiskerLeftIso ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (assoc R' P (P' ⊗ P)) (whiskerRightIso (k11MirrorGen R' P P' Q) ((𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail')))))))) ≪⊗≫
    -- k12MirrorGen P P' Q
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cR ⊗ₘ cS) ⊗ₘ cP)) (whiskerLeftIso ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso (((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerRightIso (k12MirrorGen R' P P' Q) ((𝟙 R' ⊗ₘ assocInv P P' R) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail'))))))) ≪⊗≫
    -- blockInterchange⁻¹: the passive block past the S-closing
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cR ⊗ₘ cS) ⊗ₘ cP)) (whiskerLeftIso ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerLeftIso ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerRightIso ((blockInterchange (𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) (𝟙 P' ⊗ₘ Q)).symm) (assoc R' P (P' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv P P' R) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail')))))) ≪⊗≫
    -- blockInterchange⁻¹: the passive block past a
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cR ⊗ₘ cS) ⊗ₘ cP)) (whiskerLeftIso ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P))) (whiskerRightIso ((blockInterchange (assoc R' S (S' ⊗ P)) (𝟙 P' ⊗ₘ Q)).symm) (((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 (P' ⊗ R)) ≫ assoc R' P (P' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv P P' R) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail'))))) ≪⊗≫
    -- blockUnitMerge: the three-block box
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cR ⊗ₘ cS) ⊗ₘ cP)) (whiskerRightIso (blockUnitMerge ((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) (𝟙 P' ⊗ₘ Q)) ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ R)) ≫ ((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 (P' ⊗ R)) ≫ assoc R' P (P' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv P P' R) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail')))) ≪⊗≫
    -- merge: the P-closing word at R
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (whiskerLeftIso (((cR ⊗ₘ cS) ⊗ₘ cP)) (whiskerLeftIso ((((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ (𝟙 P' ⊗ₘ Q))) (whiskerLeftIso ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ R))) (whiskerLeftIso (((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 (P' ⊗ R))) (whiskerLeftIso (assoc R' P (P' ⊗ R)) (whiskerRightIso (tensorLeftComp₃ R' (assocInv P P' R) (eP ⊗ₘ 𝟙 R) (lunit R)) (tail')))))))) ≪⊗≫
    Iso.refl _

end Gen

end Cattrace.MonoidalBicategory

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- `boxWordMirror` is the generic word W3° at the route's letters. -/
theorem boxWordMirror_eq_gen :
    boxWordMirror dR dS dP M N Q = boxWordGenMirror dR.coev dS.coev dP.coev dS.ev dP.ev M N Q (braid dR.dual R ≫ dR.ev) := rfl

/-- `boxMoveQMirror` is the generic `boxQGenMirror` at the route's letters. -/
theorem boxMoveQMirror_eq_gen :
    boxMoveQMirror dR dS dP M N Q = boxQGenMirror dR.coev dS.coev dP.coev dS.ev dP.ev M N Q (braid dR.dual R ≫ dR.ev) := rfl

end Cattrace.ShadowDatum
