import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevFrameMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevClosingMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPeelAssocMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevBoxCutMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.WordSplitRightNested
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevCoreGlue

/-!
# MIRROR — The core glue (G1, step (E)): the frame of the core at the rebracketed prefix

DAG node `lem_three_block_openings_sort_bot_upper_levels_coev` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of lv's
`SortBotLevelsCoevCoreGlue` (26e3d35d), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; (E) the core glue of `leftComposite_closed_core`'s coev half, part `CoreGlue`, on the upper side).
The Lean text is authoritative; the paragraph below is lv's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). Prepared in su's sandbox (lean/.sandbox/G2/sort_upper) to land right behind the lower module.

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). The right side of `remainderGen_eq_core` (E0, `core_rhs_eq`) starts
with `pextMirror` at the eight-letter prefix `sPrefixGen₀` (right-nested) followed by its split `splitLeftGen₀`; the bricks B1 (`pext_closing`) and
B2 (`pextF₂_assocInv`) read `pextMirror` at the same letters bracketed as `(sPrefixGen₂ ⊙ a) ⊙ (a ⊙ e ⊙ r)`. `rcons` of `WordSplitRightNested`
relates the two: `sPrefixWordGen₀ = rcons w₁ w₂` with `w₁ = sPrefixWordGen₂ ⊙ a`, `w₂ = a ⊙ e ⊙ r`, the rebracketing is `rconsIso w₁ w₂`,
`pextMirror_natural` moves it behind `pextMirror`, and `map₂_rconsIso_wordSplitIso` turns `U_A ⊗ rconsIso` against `splitLeftGen₀` into the splits of
`w₁`, `w₂` (the inverse slot merges `tensorLeftComp A Φ₁ (a ⊙ e ⊙ r)`, `tensorLeftComp A Φ₂ a`, `tensorLeftComp₃ A a e r`, `splitLeftGen₂`).
Source: Campbell–Ponto, proof of Proposition 6.11.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
open Cattrace.Pseudofunctor.StrongTrans (Word)
open Cattrace.Pseudofunctor.StrongTrans.Word (rcons rconsIso)
open Cattrace.Pseudofunctor (wordSplitIso wordSplit wordSplitRcons map₂_rconsIso_wordSplitIso)

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Words

variable {R R' S S' P P' : B} (cR : unitObj B ⟶ R' ⊗ R) (cS : unitObj B ⟶ S' ⊗ S) (eS : S ⊗ S' ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P)

/-- Mirror of `sPrefixWordGen₁` (`SortBotLevelsCoevCoreGlue`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The moved prefix extended by `a`, as a word: `w₁ = sPrefixWordGen₂Mirror ⊙ a_{P⊗S',S,R'}`. -/
def sPrefixWordGenMirror₁ :
    Word (unitObj B) (R' ⊗ (S ⊗ (S' ⊗ P))) :=
  .comp (sPrefixWordGen₂Mirror cR cS M N) (.of (assoc R' S (S' ⊗ P)))

/-- Mirror of `sClosingWordGen` (`SortBotLevelsCoevCoreGlue`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The `S`-closing letters at the carried `P`, as a word: `w₂ = (a_{P,S',S} ⊗ U) ⊙ ((U ⊗ eS) ⊗ U) ⊙ (L_P ⊗ U)`. -/
def sClosingWordGenMirror :
    Word (R' ⊗ (S ⊗ (S' ⊗ P))) (R' ⊗ P) :=
  .comp (.of (𝟙 R' ⊗ₘ assocInv S S' P)) (.comp (.of (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P))) (.of (𝟙 R' ⊗ₘ lunit P)))

theorem sPrefixWordGen₁Mirror_eval :
    (sPrefixWordGenMirror₁ cR cS M N).eval =
      sPrefixGen₂Mirror cR cS M N ≫ assoc R' S (S' ⊗ P) :=
  rfl

theorem sClosingWordGenMirror_eval :
    (sClosingWordGenMirror eS (P := P) (S := S) (S' := S') (R' := R')).eval =
      (𝟙 R' ⊗ₘ assocInv S S' P) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) :=
  rfl

/-- Mirror of `rcons_sPrefixWordGen` (`SortBotLevelsCoevCoreGlue`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The eight-letter prefix is the right-nested concatenation of `w₁` and `w₂`. -/
theorem rcons_sPrefixWordGen_mirror :
    rcons (sPrefixWordGenMirror₁ cR cS M N) (sClosingWordGenMirror eS) =
      sPrefixWordGen₀Mirror cR cS eS M N :=
  rfl

/-- Mirror of `prefixRebracket` (`SortBotLevelsCoevCoreGlue`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The rebracketing `sPrefixGen₀Mirror ⟶ (sPrefixGen₂Mirror ⊙ a) ⊙ (a ⊙ e ⊙ r)` (associators of `B` only). -/
def prefixRebracketMirror :
    sPrefixGen₀Mirror cR cS eS M N ⟶
      (sPrefixGen₂Mirror cR cS M N ≫ assoc R' S (S' ⊗ P)) ≫ (𝟙 R' ⊗ₘ assocInv S S' P) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) :=
  (rconsIso (sPrefixWordGenMirror₁ cR cS M N) (sClosingWordGenMirror eS)).inv

/-- Mirror of `prefixRebracketInv` (`SortBotLevelsCoevCoreGlue`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The inverse rebracketing `(sPrefixGen₂Mirror ⊙ a) ⊙ (a ⊙ e ⊙ r) ⟶ sPrefixGen₀Mirror`. -/
def prefixRebracketInvMirror :
    (sPrefixGen₂Mirror cR cS M N ≫ assoc R' S (S' ⊗ P)) ≫ (𝟙 R' ⊗ₘ assocInv S S' P) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ⟶
      sPrefixGen₀Mirror cR cS eS M N :=
  (rconsIso (sPrefixWordGenMirror₁ cR cS M N) (sClosingWordGenMirror eS)).hom

end Words

section Front

variable {R R' S S' P P' V : B} (cR : unitObj B ⟶ R' ⊗ R) (cS : unitObj B ⟶ S' ⊗ S) (cP : unitObj B ⟶ P' ⊗ P) (eS : S ⊗ S' ⟶ unitObj B)
  (eP : P ⊗ P' ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P) (tail : R' ⊗ P ⟶ V)

/-- Mirror of `prefixRebracket_inv_hom` (`SortBotLevelsCoevCoreGlue`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The rebracketing and its inverse cancel. -/
theorem prefixRebracketMirror_inv_hom :
    prefixRebracketMirror cR cS eS M N ≫ prefixRebracketInvMirror cR cS eS M N =
      𝟙 _ :=
  Iso.inv_hom_id (rconsIso (sPrefixWordGenMirror₁ cR cS M N) (sClosingWordGenMirror eS))

/-- Mirror of `slotL_prefixRebracket_hom_inv` (`SortBotLevelsCoevCoreGlue`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `U_A ⊗ (−)` applied to the rebracketing and to its inverse cancels (`slotLMirror`, `SortBotLevelsCoevBoxCutSlot`). -/
theorem slotLMirror_prefixRebracket_hom_inv :
    slotLMirror (P' ⊗ P) (prefixRebracketMirror cR cS eS M N) ≫ slotLMirror (P' ⊗ P) (prefixRebracketInvMirror cR cS eS M N) =
      𝟙 _ := by
  rw [← slotLMirror_comp, prefixRebracketMirror_inv_hom, slotLMirror_id]

/-- Mirror of `pext_sPrefixGen₀_eq` (`SortBotLevelsCoevCoreGlue`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `pextMirror_natural` at the rebracketing, solved for `pextMirror` at `sPrefixGen₀Mirror`. -/
theorem pext_sPrefixGen₀_eq_mirror :
    (pextMirror (sPrefixGen₀Mirror cR cS eS M N) cP).hom =
      prefixRebracketMirror cR cS eS M N ▷ ((𝟙 R' ⊗ₘ runitInv P) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP))) ≫ (pextMirror ((sPrefixGen₂Mirror cR cS M N ≫ assoc R' S (S' ⊗ P)) ≫ (𝟙 R' ⊗ₘ assocInv S S' P) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P)) cP).hom ≫ runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ (slotLMirror (P' ⊗ P) (prefixRebracketInvMirror cR cS eS M N) ▷ assoc R' P (P' ⊗ P))) := by
  have hN := pextMirror_natural (C := cP) (prefixRebracketMirror cR cS eS M N)
  rw [show (tensorFun B).map₂ (prefixRebracketMirror cR cS eS M N ×ₘ 𝟙 (𝟙 (P' ⊗ P))) = slotLMirror (P' ⊗ P) (prefixRebracketMirror cR cS eS M N) from rfl] at hN
  rw [reassoc_of% hN, ← whiskerLeft_comp, ← whiskerLeft_comp, ← comp_whiskerRight, slotLMirror_prefixRebracket_hom_inv, id_whiskerRight, whiskerLeft_id, whiskerLeft_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Mirror of `core_front_rebracket` (`SortBotLevelsCoevCoreGlue`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **(G1) The front of the core at the rebracketed prefix.** `pextMirror` at `sPrefixGen₀Mirror` followed by `splitLeftGen₀Mirror` is the rebracketing
`sPrefixGen₀Mirror ⟶ (sPrefixGen₂Mirror ⊙ a) ⊙ (a ⊙ e ⊙ r)`, `pextMirror` at the rebracketed prefix (`pextMirror_natural`), and the split of the rebracketed
word `w₁ ⊙ w₂` (`map₂_rconsIso_wordSplitIso`): the inverse slot merges `tensorLeftComp A Φ₁ (a ⊙ e ⊙ r)`, `tensorLeftComp A Φ₂ a`,
`splitLeftGen₂Mirror`, `tensorLeftComp A a (e ⊙ r)`, `tensorLeftComp A e r`. -/
theorem core_front_rebracket_mirror :
    (𝟙 (sPrefixGen₀Mirror cR cS eS M N ≫ (𝟙 R' ⊗ₘ runitInv P) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail) ⊗≫ (pextMirror (sPrefixGen₀Mirror cR cS eS M N) cP).hom ▷ pClosingTailGenMirror eP tail ⊗≫ runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((splitLeftGen₀Mirror cR cS eS M N (P' ⊗ P)).hom ▷ pCloseTailGenMirror eP tail)) ⊗≫ 𝟙 (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cP) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((cR ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc R' P (P' ⊗ P) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail) : sPrefixGen₀Mirror cR cS eS M N ≫ (𝟙 R' ⊗ₘ runitInv P) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail ⟶ runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cP) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((cR ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc R' P (P' ⊗ P) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail) =
      (𝟙 (sPrefixGen₀Mirror cR cS eS M N ≫ (𝟙 R' ⊗ₘ runitInv P) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail) ⊗≫ prefixRebracketMirror cR cS eS M N ▷ ((𝟙 R' ⊗ₘ runitInv P) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ pClosingTailGenMirror eP tail) ⊗≫ (pextMirror ((sPrefixGen₂Mirror cR cS M N ≫ assoc R' S (S' ⊗ P)) ≫ (𝟙 R' ⊗ₘ assocInv S S' P) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P)) cP).hom ▷ pClosingTailGenMirror eP tail ⊗≫ runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((tensorRightComp (sPrefixGen₂Mirror cR cS M N ≫ assoc R' S (S' ⊗ P)) ((𝟙 R' ⊗ₘ assocInv S S' P) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P)) (P' ⊗ P)).inv ▷ pCloseTailGenMirror eP tail)) ⊗≫ runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ (((tensorRightComp (sPrefixGen₂Mirror cR cS M N) (assoc R' S (S' ⊗ P)) (P' ⊗ P)).inv ▷ (((𝟙 R' ⊗ₘ assocInv S S' P) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P)) ⊗ₘ 𝟙 (P' ⊗ P))) ▷ pCloseTailGenMirror eP tail)) ⊗≫ runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((((splitLeftGen₂Mirror cR cS M N (P' ⊗ P)).hom ▷ (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P))) ▷ (((𝟙 R' ⊗ₘ assocInv S S' P) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P)) ⊗ₘ 𝟙 (P' ⊗ P))) ▷ pCloseTailGenMirror eP tail)) ⊗≫ runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ (((((runitInv (unitObj B) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((cR ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P))) ◁ (tensorRightComp (𝟙 R' ⊗ₘ assocInv S S' P) ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P)) (P' ⊗ P)).inv) ▷ pCloseTailGenMirror eP tail)) ⊗≫ runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ (((((runitInv (unitObj B) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((cR ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P))) ◁ (((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ (tensorRightComp (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) (𝟙 R' ⊗ₘ lunit P) (P' ⊗ P)).inv)) ▷ pCloseTailGenMirror eP tail)) ⊗≫ 𝟙 (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cP) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((cR ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc R' P (P' ⊗ P) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail) : sPrefixGen₀Mirror cR cS eS M N ≫ (𝟙 R' ⊗ₘ runitInv P) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail ⟶ runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cP) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((cR ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc R' P (P' ⊗ P) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail) := by
  have hS : slotLMirror (P' ⊗ P) (prefixRebracketInvMirror cR cS eS M N) ≫ (splitLeftGen₀Mirror cR cS eS M N (P' ⊗ P)).hom = (wordSplitIso (tensorRight (P' ⊗ P)) (.comp (sPrefixWordGenMirror₁ cR cS M N) (sClosingWordGenMirror eS))).hom ≫ (wordSplitRcons (tensorRight (P' ⊗ P)) (sPrefixWordGenMirror₁ cR cS M N) (sClosingWordGenMirror eS)).hom :=
      map₂_rconsIso_wordSplitIso (tensorRight (P' ⊗ P)) (sPrefixWordGenMirror₁ cR cS M N) (sClosingWordGenMirror eS)
  calc _ = 𝟙 (sPrefixGen₀Mirror cR cS eS M N ≫ (𝟙 R' ⊗ₘ runitInv P) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail) ⊗≫
        prefixRebracketMirror cR cS eS M N ▷ ((𝟙 R' ⊗ₘ runitInv P) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ≫ pClosingTailGenMirror eP tail) ⊗≫
        (pextMirror ((sPrefixGen₂Mirror cR cS M N ≫ assoc R' S (S' ⊗ P)) ≫ (𝟙 R' ⊗ₘ assocInv S S' P) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P)) cP).hom ▷ pClosingTailGenMirror eP tail ⊗≫
        runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((slotLMirror (P' ⊗ P) (prefixRebracketInvMirror cR cS eS M N) ≫ (splitLeftGen₀Mirror cR cS eS M N (P' ⊗ P)).hom) ▷ pCloseTailGenMirror eP tail)) ⊗≫
        𝟙 (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cP) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((cR ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv S S' P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit P) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc R' P (P' ⊗ P) ≫ (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail) := by
        rw [pext_sPrefixGen₀_eq_mirror]
        bicategory
    _ = _ := by
        rw [hS, splitLeftGen₂Mirror_hom]
        dsimp only [wordSplitIso, wordSplitRcons, rcons, wordSplit, Word.eval, Word.map, tensorRight_map, tensorRight_obj, sPrefixWordGenMirror₁, sClosingWordGenMirror, sPrefixWordGen₂Mirror]
        simp only [tensorRight_mapComp_eq, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, Category.id_comp, Category.comp_id, whiskerLeft_id, id_whiskerRight, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
        bicategory

end Front

section Expand

variable {R R' S S' P P' V : B} (cR : unitObj B ⟶ R' ⊗ R) (cS : unitObj B ⟶ S' ⊗ S) (cP : unitObj B ⟶ P' ⊗ P) (eS : S ⊗ S' ⟶ unitObj B)
  (eP : P ⊗ P' ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P) (tail : R' ⊗ P ⟶ V)

set_option maxHeartbeats 1600000 in
/-- Mirror of `pext_closing_hom` (`SortBotLevelsCoevCoreGlue`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **(G2a) B1 at the letters of (E), hom level**: `pext_closing_mirror` at `Φ₁ = sPrefixGen₂Mirror ⊙ a`, `C = C'_P`, `E = eS` (cb). -/
theorem pext_closing_hom_mirror :
    (pextMirror ((sPrefixGen₂Mirror cR cS M N ≫ assoc R' S (S' ⊗ P)) ≫ (𝟙 R' ⊗ₘ assocInv S S' P) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P)) cP).hom =
      (𝟙 (((sPrefixGen₂Mirror cR cS M N ≫ assoc R' S (S' ⊗ P)) ≫ (𝟙 R' ⊗ₘ assocInv S S' P) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P)) ≫ (𝟙 R' ⊗ₘ runitInv P) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP))) ⊗≫ (sPrefixGen₂Mirror cR cS M N ≫ assoc R' S (S' ⊗ P)) ◁ ((𝟙 R' ⊗ₘ assocInv S S' P) ◁ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ◁ ((k9MirrorGen R' (runitInv P)).hom ▷ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP))))) ⊗≫ (sPrefixGen₂Mirror cR cS M N ≫ assoc R' S (S' ⊗ P)) ◁ ((𝟙 R' ⊗ₘ assocInv S S' P) ◁ ((k10MirrorGen R' eS (runitInv P)).hom ▷ ((𝟙 R' ⊗ₘ lunit (P ⊗ unitObj B)) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP))))) ⊗≫ (sPrefixGen₂Mirror cR cS M N ≫ assoc R' S (S' ⊗ P)) ◁ ((k11MirrorGen R' S S' (runitInv P)).hom ▷ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ unitObj B))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ unitObj B)) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)))) ⊗≫ (sPrefixGen₂Mirror cR cS M N ≫ assoc R' S (S' ⊗ P)) ◁ ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ runitInv P))) ◁ ((𝟙 R' ⊗ₘ assocInv S S' (P ⊗ unitObj B)) ◁ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ unitObj B))) ◁ (k9MirrorGen R' (𝟙 P ⊗ₘ cP)).hom))) ⊗≫ (sPrefixGen₂Mirror cR cS M N ≫ assoc R' S (S' ⊗ P)) ◁ ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ runitInv P))) ◁ ((𝟙 R' ⊗ₘ assocInv S S' (P ⊗ unitObj B)) ◁ ((k10MirrorGen R' eS (𝟙 P ⊗ₘ cP)).hom ▷ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P)))))) ⊗≫ (sPrefixGen₂Mirror cR cS M N ≫ assoc R' S (S' ⊗ P)) ◁ ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ runitInv P))) ◁ ((k11MirrorGen R' S S' (𝟙 P ⊗ₘ cP)).hom ▷ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P)))))) ⊗≫ (pextF₂Mirror cP (sPrefixGen₂Mirror cR cS M N ≫ assoc R' S (S' ⊗ P))).hom ▷ ((𝟙 R' ⊗ₘ assocInv S S' (P ⊗ (P' ⊗ P))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ (P' ⊗ P)))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ (P' ⊗ P)))) ⊗≫ runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ (((sPrefixGen₂Mirror cR cS M N ≫ assoc R' S (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ (slotToCarriedGenMirror (Bx := P' ⊗ P) (R' := R') eS).inv)) ⊗≫ runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((((sPrefixGen₂Mirror cR cS M N ≫ assoc R' S (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ (tensorRightComp₃ (𝟙 R' ⊗ₘ assocInv S S' P) (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) (𝟙 R' ⊗ₘ lunit P) (P' ⊗ P)).hom ≫ (tensorRightComp (sPrefixGen₂Mirror cR cS M N ≫ assoc R' S (S' ⊗ P)) ((𝟙 R' ⊗ₘ assocInv S S' P) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P)) (P' ⊗ P)).hom) ▷ assoc R' P (P' ⊗ P))) ⊗≫ 𝟙 (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cP) ≫ (((sPrefixGen₂Mirror cR cS M N ≫ assoc R' S (S' ⊗ P)) ≫ (𝟙 R' ⊗ₘ assocInv S S' P) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc R' P (P' ⊗ P)) : ((sPrefixGen₂Mirror cR cS M N ≫ assoc R' S (S' ⊗ P)) ≫ (𝟙 R' ⊗ₘ assocInv S S' P) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P)) ≫ (𝟙 R' ⊗ₘ runitInv P) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP)) ⟶ runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cP) ≫ (((sPrefixGen₂Mirror cR cS M N ≫ assoc R' S (S' ⊗ P)) ≫ (𝟙 R' ⊗ₘ assocInv S S' P) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc R' P (P' ⊗ P)) := by
  rw [pext_closing_mirror]
  simp only [Iso.trans_hom, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, Iso.symm_hom, Category.id_comp, Category.comp_id]
  bicategory

set_option maxHeartbeats 1600000 in
/-- Mirror of `pextF₂_assocInv_hom` (`SortBotLevelsCoevCoreGlue`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **(G2b) B2 at the letters of (E), hom level**: `pextF₂Mirror_assocInv` at `Φ₂ = sPrefixGen₂Mirror` (DC). -/
theorem pextF₂Mirror_assocInv_hom :
    (pextF₂Mirror cP (sPrefixGen₂Mirror cR cS M N ≫ assoc R' S (S' ⊗ P))).hom =
      (𝟙 ((sPrefixGen₂Mirror cR cS M N ≫ assoc R' S (S' ⊗ P)) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ runitInv P))) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ cP))))) ⊗≫ sPrefixGen₂Mirror cR cS M N ◁ ((k12MirrorGen R' S S' (runitInv P)).hom ▷ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ cP))))) ⊗≫ sPrefixGen₂Mirror cR cS M N ◁ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ runitInv P)) ◁ (k12MirrorGen R' S S' (𝟙 P ⊗ₘ cP)).hom) ⊗≫ (pextF₁Mirror cP (sPrefixGen₂Mirror cR cS M N)).hom ▷ assoc R' S (S' ⊗ (P ⊗ (P' ⊗ P))) ⊗≫ runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((sPrefixGen₂Mirror cR cS M N ⊗ₘ 𝟙 (P' ⊗ P)) ◁ (prefixRegroupNoFMirror (Bx := P' ⊗ P) (P := P) (S := S) (S' := S') (R' := R')).inv)) ⊗≫ runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((tensorRightComp (sPrefixGen₂Mirror cR cS M N) (assoc R' S (S' ⊗ P)) (P' ⊗ P)).hom ▷ (assoc R' (S ⊗ (S' ⊗ P)) (P' ⊗ P) ≫ (𝟙 R' ⊗ₘ assoc S (S' ⊗ P) (P' ⊗ P)) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ assoc S' P (P' ⊗ P)))))) ⊗≫ 𝟙 (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cP) ≫ ((sPrefixGen₂Mirror cR cS M N ≫ assoc R' S (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc R' (S ⊗ (S' ⊗ P)) (P' ⊗ P) ≫ (𝟙 R' ⊗ₘ assoc S (S' ⊗ P) (P' ⊗ P)) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ assoc S' P (P' ⊗ P)))) : (sPrefixGen₂Mirror cR cS M N ≫ assoc R' S (S' ⊗ P)) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ runitInv P))) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ cP)))) ⟶ runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cP) ≫ ((sPrefixGen₂Mirror cR cS M N ≫ assoc R' S (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc R' (S ⊗ (S' ⊗ P)) (P' ⊗ P) ≫ (𝟙 R' ⊗ₘ assoc S (S' ⊗ P) (P' ⊗ P)) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ assoc S' P (P' ⊗ P)))) := by
  rw [pextF₂Mirror_assocInv]
  simp only [Iso.trans_hom, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, Iso.symm_hom, Category.id_comp, Category.comp_id]
  bicategory

end Expand

end Cattrace.MonoidalBicategory
