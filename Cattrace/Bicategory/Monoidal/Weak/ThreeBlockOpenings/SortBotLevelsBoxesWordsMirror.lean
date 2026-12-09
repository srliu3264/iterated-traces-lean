import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsQhalfMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsConvMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxQGenMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsTailMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsRenestMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsRenestJoinMirror

/-!
# MIRROR — The Boxes identity (H-C), part 1: the generic words and twins, and the generic statement

DAG node `lem_three_block_openings_sort_bot_upper_levels_boxes` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of rj's
`SortBotLevelsBoxesWords` (decbc8f1), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; the closing words at the strands `R'`/`S'` with the factors reversed).
The Lean text is authoritative; the paragraph below is rj's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). PREPARED 2026-11-14 for the batch after G1's green.

DAG node `lem_three_block_openings_sort_bot_levels_boxes` (G2 hand rj). With the letters free (`cR cS cP eS eP M N Q tail'`, as in
`SortBotLevelsBoxQGen` / `SortBotLevelsQhalf`): the carried `S`-closing `carriedCloseGen X`, the conversion `convSlotGen Bx` (the slot form of
the `S`-closing read at the carried block, i.e. `slotCloseSplitGenMirror`, `slotToCarriedGenMirror`, `prefixRegroupNoFMirror` at `Bx` — the part of
`nestedCoevConvMirror` that depends on the block), `boxPastCloseGen` (`LowerLevels.boxPastClose` with the letters free; rfl bridge), `convCanonGen`
(`evalCloseBotHeadMirror` without its `evalTailUpper`: `convSlotGen (R ⊗ P')`, `boxPastCloseGen`, `k12MirrorGen` at `f'`), the target word `w3ppGen`, and
the generic Boxes identity `boxesGen` is stated and proved in the sibling `SortBotLevelsBoxesCore`; the instance `boxes_identity_mirror` follows in `SortBotLevelsBoxes`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Gen

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Closing

variable {S S' P P' : B} (eS : S ⊗ S' ⟶ unitObj B) (eP : P ⊗ P' ⟶ unitObj B)

/-- Mirror of `carriedCloseGen` (`SortBotLevelsBoxesWords`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The carried `S`-closing at the block `X`: `a_{X⊗S',S,R'} ⊙ (a_{X,S',S} ⊗ 1) ⊙ ((U_X ⊗ E'_S) ⊗ 1) ⊙ (L_X ⊗ 1) : (X ⊗ S') ⊗ (S ⊗ R') ⟶ X ⊗ R'`. -/
abbrev carriedCloseGenMirror (X R' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ X) ⟶
      R' ⊗ X :=
  assoc R' S (S' ⊗ X) ≫ (𝟙 R' ⊗ₘ assocInv S S' X) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 X)) ≫ (𝟙 R' ⊗ₘ lunit X)

/-- Mirror of `convSlotGen` (`SortBotLevelsBoxesWords`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The conversion of the `S`-closing from its slot form at the block `Bx` to the carried form: `slotCloseSplitGenMirror`, `slotToCarriedGenMirror`,
`prefixRegroupNoFMirror` at `Bx` (the block-dependent part of `nestedCoevConvMirror`, (ii)):
`(U_{Bx} ⊗ a_{By,S,R'}) ⊙ (U_{Bx} ⊗ (f'_S ⊗ 1)) ⊙ a_{Bx,P,R'} ≅ a_{Bx,By,Bz} ⊙ (a_{Bx,P,S'} ⊗ U_{Bz}) ⊙ carriedCloseGenMirror (Bx ⊗ P)`. -/
def convSlotGenMirror (Bx R' : B) :
    (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 Bx) ≫ ((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 Bx) ≫ assoc R' P Bx ≅
      assoc (R' ⊗ S) (S' ⊗ P) Bx ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P Bx) ≫ carriedCloseGenMirror eS (P ⊗ Bx) R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 Bx) (whiskerRightIso (slotCloseSplitGenMirror (Bx := Bx) (R' := R') eS) (assoc R' P Bx)) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 Bx) (slotToCarriedGenMirror (Bx := Bx) (R' := R') eS) ≪⊗≫
    whiskerRightIso (prefixRegroupNoFMirror (Bx := Bx) (P := P) (S := S) (S' := S') (R' := R')) ((𝟙 R' ⊗ₘ assocInv S S' (P ⊗ Bx)) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ Bx))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ Bx))) ≪⊗≫
    Iso.refl _

/-- Mirror of `boxPastCloseGen` (`SortBotLevelsBoxesWords`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `LowerLevels.boxPastClose` with the letters free: the carried `S`-closing at `(R ⊗ P') ⊗ P` passes `f' = blockCloseMirrorGen eP R`
(`k9MirrorGen`, `k10MirrorGen eS`, `k11MirrorGen S' S` at `f'`). -/
def boxPastCloseGenMirror (R R' : B) :
    (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ R))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ R)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ R))) ≫ (𝟙 R' ⊗ₘ blockCloseMirrorGen eP R) ≅
      (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ blockCloseMirrorGen eP R))) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ R))) (whiskerLeftIso (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ R)))) (k9MirrorGen R' (blockCloseMirrorGen eP R))) ≪⊗≫
    whiskerLeftIso (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ R))) (whiskerRightIso (k10MirrorGen R' eS (blockCloseMirrorGen eP R)) (𝟙 R' ⊗ₘ lunit R)) ≪⊗≫
    whiskerRightIso (k11MirrorGen R' S S' (blockCloseMirrorGen eP R)) ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R)) ≪⊗≫
    Iso.refl _

end Closing

variable {R R' S S' P P' V : B} (cR : unitObj B ⟶ R' ⊗ R) (cS : unitObj B ⟶ S' ⊗ S) (cP : unitObj B ⟶ P' ⊗ P) (eS : S ⊗ S' ⟶ unitObj B)
  (eP : P ⊗ P' ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R) (tail' : R' ⊗ R ⟶ V)

/-- Mirror of `closingSuffixGen` (`SortBotLevelsBoxesWords`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The suffix of `boxWordGenMirror` after the joined box: the closing part of W3. -/
abbrev closingSuffixGenMirror :
    ((R' ⊗ S) ⊗ (S' ⊗ P)) ⊗ (P' ⊗ R) ⟶
      V :=
  (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ R)) ≫ ((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 (P' ⊗ R)) ≫ assoc R' P (P' ⊗ R) ≫ (𝟙 R' ⊗ₘ blockCloseMirrorGen eP R) ≫ tail'

/-- Mirror of `w3ppSuffixGen` (`SortBotLevelsBoxesWords`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The suffix of W3' (the word before `omegaBotTailMirror`) after the joined box, before the evaluation of the carried closing. -/
abbrev w3ppSuffixGenMirror :
    ((R' ⊗ S) ⊗ (S' ⊗ P)) ⊗ (P' ⊗ R) ⟶
      V :=
  assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ R) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ R)) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ blockCloseMirrorGen eP R)) ≫ carriedCloseGenMirror eS R R' ≫ tail'

/-- Mirror of `w3ppGen` (`SortBotLevelsBoxesWords`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). W3' before the evaluation of the carried closing, with free letters (`qhalfTargetGenMirror` renested). -/
abbrev w3ppGenMirror :
    unitObj B ⟶
      V :=
  runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((cR ⊗ₘ cS) ⊗ₘ cP) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ (𝟙 P' ⊗ₘ Q)) ≫ w3ppSuffixGenMirror eS eP tail'

/-- Mirror of `convCanonGen` (`SortBotLevelsBoxesWords`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `evalCloseBotHeadMirror` without its `evalTailUpper`, with the letters free: `convSlotGenMirror (R ⊗ P')`, then `boxPastCloseGenMirror`, then `k12MirrorGen` at `f'`. -/
def convCanonGenMirror :
    closingSuffixGenMirror eS eP tail' ≅
      w3ppSuffixGenMirror eS eP tail' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (convSlotGenMirror eS (P' ⊗ R) R') ((𝟙 R' ⊗ₘ blockCloseMirrorGen eP R) ≫ tail') ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ R)) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ R)) (whiskerLeftIso (assoc R' S (S' ⊗ (P ⊗ (P' ⊗ R)))) (whiskerRightIso (boxPastCloseGenMirror eS eP R R') tail'))) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ R)) (whiskerLeftIso (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ R)) (whiskerRightIso (k12MirrorGen R' S S' (blockCloseMirrorGen eP R)) ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ lunit R) ≫ tail'))) ≪⊗≫
    Iso.refl _


end Gen

end Cattrace.MonoidalBicategory

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B} (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S)
  (dP : ShadowDatum .upper P)

/-- Mirror of `boxPastClose_eq_gen` (`SortBotLevelsBoxesWords`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `LowerLevels.boxPastClose` is the generic twin at the route's letters. -/
theorem boxPastCloseMirror_eq_gen :
    boxPastCloseMirror dR dS dP =
      boxPastCloseGenMirror dS.ev dP.ev R dR.dual :=
  rfl

end Cattrace.ShadowDatum
