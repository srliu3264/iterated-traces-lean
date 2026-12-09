import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevFrame
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevClosing
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPeelAssoc
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevBoxCut
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.WordSplitRightNested

/-!
# The core glue (G1, step (E)): the frame of the core at the rebracketed prefix

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). The right side of `remainderGen_eq_core` (E0, `core_rhs_eq`) starts
with `pext` at the eight-letter prefix `sPrefixGen₀` (right-nested) followed by its split `splitLeftGen₀`; the bricks B1 (`pext_closing`) and
B2 (`pextF₂_assocInv`) read `pext` at the same letters bracketed as `(sPrefixGen₂ ⊙ a•) ⊙ (a ⊙ e ⊙ r)`. `rcons` of `WordSplitRightNested`
relates the two: `sPrefixWordGen₀ = rcons w₁ w₂` with `w₁ = sPrefixWordGen₂ ⊙ a•`, `w₂ = a ⊙ e ⊙ r`, the rebracketing is `rconsIso w₁ w₂`,
`pext_natural` moves it behind `pext`, and `map₂_rconsIso_wordSplitIso` turns `U_A ⊗ rconsIso` against `splitLeftGen₀` into the splits of
`w₁`, `w₂` (the inverse slot merges `tensorLeftComp A Φ₁ (a ⊙ e ⊙ r)`, `tensorLeftComp A Φ₂ a•`, `tensorLeftComp₃ A a e r`, `splitLeftGen₂`).
Source: Campbell–Ponto, proof of Proposition 6.11.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod
open Cattrace.Pseudofunctor.StrongTrans (Word)
open Cattrace.Pseudofunctor.StrongTrans.Word (rcons rconsIso)
open Cattrace.Pseudofunctor (wordSplitIso wordSplit wordSplitRcons map₂_rconsIso_wordSplitIso)

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Words

variable {R R' S S' P P' : B} (cR : unitObj B ⟶ R ⊗ R') (cS : unitObj B ⟶ S ⊗ S') (eS : S' ⊗ S ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P)

/-- The moved prefix extended by `a•`, as a word: `w₁ = sPrefixWordGen₂ ⊙ a•_{P⊗S',S,R'}`. -/
def sPrefixWordGen₁ : Word (unitObj B) (((P ⊗ S') ⊗ S) ⊗ R') :=
  .comp (sPrefixWordGen₂ cR cS M N) (.of (assocInv (P ⊗ S') S R'))

/-- The `S`-closing letters at the carried `P`, as a word: `w₂ = (a_{P,S',S} ⊗ U) ⊙ ((U ⊗ eS) ⊗ U) ⊙ (R_P ⊗ U)`. -/
def sClosingWordGen : Word (((P ⊗ S') ⊗ S) ⊗ R') (P ⊗ R') :=
  .comp (.of (assoc P S' S ⊗ₘ 𝟙 R')) (.comp (.of ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) (.of (runit P ⊗ₘ 𝟙 R')))

theorem sPrefixWordGen₁_eval :
    (sPrefixWordGen₁ cR cS M N).eval = sPrefixGen₂ cR cS M N ≫ assocInv (P ⊗ S') S R' := rfl

theorem sClosingWordGen_eval :
    (sClosingWordGen eS (P := P) (S := S) (S' := S') (R' := R')).eval =
      (assoc P S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') := rfl

/-- The eight-letter prefix is the right-nested concatenation of `w₁` and `w₂`. -/
theorem rcons_sPrefixWordGen :
    rcons (sPrefixWordGen₁ cR cS M N) (sClosingWordGen eS) = sPrefixWordGen₀ cR cS eS M N := rfl

/-- The rebracketing `sPrefixGen₀ ⟶ (sPrefixGen₂ ⊙ a•) ⊙ (a ⊙ e ⊙ r)` (associators of `B` only). -/
def prefixRebracket :
    sPrefixGen₀ cR cS eS M N ⟶
      (sPrefixGen₂ cR cS M N ≫ assocInv (P ⊗ S') S R') ≫
        (assoc P S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') :=
  (rconsIso (sPrefixWordGen₁ cR cS M N) (sClosingWordGen eS)).inv

/-- The inverse rebracketing `(sPrefixGen₂ ⊙ a•) ⊙ (a ⊙ e ⊙ r) ⟶ sPrefixGen₀`. -/
def prefixRebracketInv :
    (sPrefixGen₂ cR cS M N ≫ assocInv (P ⊗ S') S R') ≫
        (assoc P S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ⟶
      sPrefixGen₀ cR cS eS M N :=
  (rconsIso (sPrefixWordGen₁ cR cS M N) (sClosingWordGen eS)).hom

end Words

section Front

variable {R R' S S' P P' V : B} (cR : unitObj B ⟶ R ⊗ R') (cS : unitObj B ⟶ S ⊗ S') (cP : unitObj B ⟶ P ⊗ P')
  (eS : S' ⊗ S ⟶ unitObj B) (eP : P' ⊗ P ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P) (tail : P ⊗ R' ⟶ V)

/-- The rebracketing and its inverse cancel. -/
theorem prefixRebracket_inv_hom :
    prefixRebracket cR cS eS M N ≫ prefixRebracketInv cR cS eS M N = 𝟙 _ :=
  Iso.inv_hom_id (rconsIso (sPrefixWordGen₁ cR cS M N) (sClosingWordGen eS))

/-- `U_A ⊗ (−)` applied to the rebracketing and to its inverse cancels (`slotL`, `SortBotLevelsCoevBoxCutSlot`). -/
theorem slotL_prefixRebracket_hom_inv :
    slotL (P ⊗ P') (prefixRebracket cR cS eS M N) ≫ slotL (P ⊗ P') (prefixRebracketInv cR cS eS M N) = 𝟙 _ := by
  rw [← slotL_comp, prefixRebracket_inv_hom, slotL_id]

/-- `pext_natural` at the rebracketing, solved for `pext` at `sPrefixGen₀`. -/
theorem pext_sPrefixGen₀_eq :
    (pext (sPrefixGen₀ cR cS eS M N) cP).hom =
      prefixRebracket cR cS eS M N ▷ ((lunitInv P ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')) ≫
        (pext ((sPrefixGen₂ cR cS M N ≫ assocInv (P ⊗ S') S R') ≫
          (assoc P S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R')) cP).hom ≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁
          (slotL (P ⊗ P') (prefixRebracketInv cR cS eS M N) ▷ assocInv (P ⊗ P') P R')) := by
  have hN := pext_natural (C := cP) (prefixRebracket cR cS eS M N)
  rw [show (tensorFun B).map₂ (𝟙 (𝟙 (P ⊗ P')) ×ₘ prefixRebracket cR cS eS M N) =
      slotL (P ⊗ P') (prefixRebracket cR cS eS M N) from rfl] at hN
  rw [reassoc_of% hN, ← whiskerLeft_comp, ← whiskerLeft_comp, ← comp_whiskerRight, slotL_prefixRebracket_hom_inv,
    id_whiskerRight, whiskerLeft_id, whiskerLeft_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- **(G1) The front of the core at the rebracketed prefix.** `pext` at `sPrefixGen₀` followed by `splitLeftGen₀` is the rebracketing
`sPrefixGen₀ ⟶ (sPrefixGen₂ ⊙ a•) ⊙ (a ⊙ e ⊙ r)`, `pext` at the rebracketed prefix (`pext_natural`), and the split of the rebracketed
word `w₁ ⊙ w₂` (`map₂_rconsIso_wordSplitIso`): the inverse slot merges `tensorLeftComp A Φ₁ (a ⊙ e ⊙ r)`, `tensorLeftComp A Φ₂ a•`,
`splitLeftGen₂`, `tensorLeftComp A a (e ⊙ r)`, `tensorLeftComp A e r`. -/
theorem core_front_rebracket :
    (𝟙 (sPrefixGen₀ cR cS eS M N ≫ (lunitInv P ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail) ⊗≫ (pext (sPrefixGen₀ cR cS eS M N) cP).hom ▷ pClosingTailGen eP tail ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁ ((splitLeftGen₀ cR cS eS M N (P ⊗ P')).hom ▷ pCloseTailGen eP tail)) ⊗≫ 𝟙 (lunitInv (unitObj B) ≫ (cP ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (P ⊗ P') ⊗ₘ lunitInv (unitObj B)) ≫ (𝟙 (P ⊗ P') ⊗ₘ (cS ⊗ₘ cR)) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ assocInv (P ⊗ S') S R') ≫ (𝟙 (P ⊗ P') ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (runit P ⊗ₘ 𝟙 R')) ≫ assocInv (P ⊗ P') P R' ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail) :
        sPrefixGen₀ cR cS eS M N ≫ (lunitInv P ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail ⟶
          lunitInv (unitObj B) ≫ (cP ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (P ⊗ P') ⊗ₘ lunitInv (unitObj B)) ≫ (𝟙 (P ⊗ P') ⊗ₘ (cS ⊗ₘ cR)) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ assocInv (P ⊗ S') S R') ≫ (𝟙 (P ⊗ P') ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (runit P ⊗ₘ 𝟙 R')) ≫ assocInv (P ⊗ P') P R' ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail) =
    (𝟙 (sPrefixGen₀ cR cS eS M N ≫ (lunitInv P ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail) ⊗≫ prefixRebracket cR cS eS M N ▷ ((lunitInv P ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ pClosingTailGen eP tail) ⊗≫
        (pext ((sPrefixGen₂ cR cS M N ≫ assocInv (P ⊗ S') S R') ≫
          (assoc P S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R')) cP).hom ▷ pClosingTailGen eP tail ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁
          ((tensorLeftComp (P ⊗ P') (sPrefixGen₂ cR cS M N ≫ assocInv (P ⊗ S') S R')
            ((assoc P S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R'))).inv ▷ pCloseTailGen eP tail)) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁
          (((tensorLeftComp (P ⊗ P') (sPrefixGen₂ cR cS M N) (assocInv (P ⊗ S') S R')).inv ▷
            (𝟙 (P ⊗ P') ⊗ₘ ((assoc P S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R')))) ▷ pCloseTailGen eP tail)) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁
          ((((splitLeftGen₂ cR cS M N (P ⊗ P')).hom ▷ (𝟙 (P ⊗ P') ⊗ₘ assocInv (P ⊗ S') S R')) ▷
            (𝟙 (P ⊗ P') ⊗ₘ ((assoc P S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R')))) ▷ pCloseTailGen eP tail)) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁
          (((((𝟙 (P ⊗ P') ⊗ₘ lunitInv (unitObj B)) ≫ (𝟙 (P ⊗ P') ⊗ₘ (cS ⊗ₘ cR)) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫
              (𝟙 (P ⊗ P') ⊗ₘ ((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')))) ≫ (𝟙 (P ⊗ P') ⊗ₘ assocInv (P ⊗ S') S R')) ◁
            (tensorLeftComp (P ⊗ P') (assoc P S' S ⊗ₘ 𝟙 R') (((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R'))).inv) ▷
              pCloseTailGen eP tail)) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁
          (((((𝟙 (P ⊗ P') ⊗ₘ lunitInv (unitObj B)) ≫ (𝟙 (P ⊗ P') ⊗ₘ (cS ⊗ₘ cR)) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫
              (𝟙 (P ⊗ P') ⊗ₘ ((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')))) ≫ (𝟙 (P ⊗ P') ⊗ₘ assocInv (P ⊗ S') S R')) ◁
            ((𝟙 (P ⊗ P') ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ◁
              (tensorLeftComp (P ⊗ P') ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') (runit P ⊗ₘ 𝟙 R')).inv)) ▷ pCloseTailGen eP tail)) ⊗≫ 𝟙 (lunitInv (unitObj B) ≫ (cP ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (P ⊗ P') ⊗ₘ lunitInv (unitObj B)) ≫ (𝟙 (P ⊗ P') ⊗ₘ (cS ⊗ₘ cR)) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ assocInv (P ⊗ S') S R') ≫ (𝟙 (P ⊗ P') ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (runit P ⊗ₘ 𝟙 R')) ≫ assocInv (P ⊗ P') P R' ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail) :
        sPrefixGen₀ cR cS eS M N ≫ (lunitInv P ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail ⟶
          lunitInv (unitObj B) ≫ (cP ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (P ⊗ P') ⊗ₘ lunitInv (unitObj B)) ≫ (𝟙 (P ⊗ P') ⊗ₘ (cS ⊗ₘ cR)) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ assocInv (P ⊗ S') S R') ≫ (𝟙 (P ⊗ P') ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (runit P ⊗ₘ 𝟙 R')) ≫ assocInv (P ⊗ P') P R' ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail) := by
  have hS : slotL (P ⊗ P') (prefixRebracketInv cR cS eS M N) ≫ (splitLeftGen₀ cR cS eS M N (P ⊗ P')).hom =
      (wordSplitIso (tensorLeft (P ⊗ P')) (.comp (sPrefixWordGen₁ cR cS M N) (sClosingWordGen eS))).hom ≫
        (wordSplitRcons (tensorLeft (P ⊗ P')) (sPrefixWordGen₁ cR cS M N) (sClosingWordGen eS)).hom :=
    map₂_rconsIso_wordSplitIso (tensorLeft (P ⊗ P')) (sPrefixWordGen₁ cR cS M N) (sClosingWordGen eS)
  calc _ = 𝟙 (sPrefixGen₀ cR cS eS M N ≫ (lunitInv P ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail) ⊗≫ prefixRebracket cR cS eS M N ▷ ((lunitInv P ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ pClosingTailGen eP tail) ⊗≫
        (pext ((sPrefixGen₂ cR cS M N ≫ assocInv (P ⊗ S') S R') ≫
          (assoc P S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R')) cP).hom ▷ pClosingTailGen eP tail ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁
          ((slotL (P ⊗ P') (prefixRebracketInv cR cS eS M N) ≫ (splitLeftGen₀ cR cS eS M N (P ⊗ P')).hom) ▷
            pCloseTailGen eP tail)) ⊗≫ 𝟙 (lunitInv (unitObj B) ≫ (cP ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (P ⊗ P') ⊗ₘ lunitInv (unitObj B)) ≫ (𝟙 (P ⊗ P') ⊗ₘ (cS ⊗ₘ cR)) ≫ (𝟙 (P ⊗ P') ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((N ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R'))) ≫ (𝟙 (P ⊗ P') ⊗ₘ assocInv (P ⊗ S') S R') ≫ (𝟙 (P ⊗ P') ⊗ₘ (assoc P S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (runit P ⊗ₘ 𝟙 R')) ≫ assocInv (P ⊗ P') P R' ≫ (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail) := by
        rw [pext_sPrefixGen₀_eq]
        bicategory
    _ = _ := by
        rw [hS, splitLeftGen₂_hom]
        dsimp only [wordSplitIso, wordSplitRcons, rcons, wordSplit, Word.eval, Word.map, tensorLeft_map, tensorLeft_obj,
          sPrefixWordGen₁, sClosingWordGen, sPrefixWordGen₂]
        simp only [tensorLeft_mapComp_eq, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom,
          Category.id_comp, Category.comp_id, whiskerLeft_id, id_whiskerRight, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
        bicategory

end Front

section Expand

variable {R R' S S' P P' V : B} (cR : unitObj B ⟶ R ⊗ R') (cS : unitObj B ⟶ S ⊗ S') (cP : unitObj B ⟶ P ⊗ P')
  (eS : S' ⊗ S ⟶ unitObj B) (eP : P' ⊗ P ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P) (tail : P ⊗ R' ⟶ V)

set_option maxHeartbeats 1600000 in
/-- **(G2a) B1 at the letters of (E), hom level**: `pext_closing` at `Φ₁ = sPrefixGen₂ ⊙ a•`, `C = C'_P`, `E = eS` (cb). -/
theorem pext_closing_hom :
    (pext ((sPrefixGen₂ cR cS M N ≫ assocInv (P ⊗ S') S R') ≫ (assoc P S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R')) cP).hom =
      (𝟙 (((sPrefixGen₂ cR cS M N ≫ assocInv (P ⊗ S') S R') ≫ (assoc P S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R')) ≫ (lunitInv P ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')) ⊗≫
        (sPrefixGen₂ cR cS M N ≫ assocInv (P ⊗ S') S R') ◁ ((assoc P S' S ⊗ₘ 𝟙 R') ◁ (((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') ◁ ((k9Gen (lunitInv P) R').hom ▷ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')))) ⊗≫
        (sPrefixGen₂ cR cS M N ≫ assocInv (P ⊗ S') S R') ◁ ((assoc P S' S ⊗ₘ 𝟙 R') ◁ ((k10Gen eS (lunitInv P) R').hom ▷ ((runit (unitObj B ⊗ P) ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')))) ⊗≫
        (sPrefixGen₂ cR cS M N ≫ assocInv (P ⊗ S') S R') ◁ ((k11Gen S' S (lunitInv P) R').hom ▷ (((𝟙 (unitObj B ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit (unitObj B ⊗ P) ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R'))) ⊗≫
        (sPrefixGen₂ cR cS M N ≫ assocInv (P ⊗ S') S R') ◁ ((((lunitInv P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ ((assoc (unitObj B ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ (((𝟙 (unitObj B ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ◁ (k9Gen (cP ⊗ₘ 𝟙 P) R').hom))) ⊗≫
        (sPrefixGen₂ cR cS M N ≫ assocInv (P ⊗ S') S R') ◁ ((((lunitInv P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ ((assoc (unitObj B ⊗ P) S' S ⊗ₘ 𝟙 R') ◁ ((k10Gen eS (cP ⊗ₘ 𝟙 P) R').hom ▷ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R')))) ⊗≫
        (sPrefixGen₂ cR cS M N ≫ assocInv (P ⊗ S') S R') ◁ ((((lunitInv P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁ ((k11Gen S' S (cP ⊗ₘ 𝟙 P) R').hom ▷ (((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R')))) ⊗≫
        (pextF₂ cP (sPrefixGen₂ cR cS M N ≫ assocInv (P ⊗ S') S R')).hom ▷ ((assoc ((P ⊗ P') ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 ((P ⊗ P') ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit ((P ⊗ P') ⊗ P) ⊗ₘ 𝟙 R')) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁ ((𝟙 (P ⊗ P') ⊗ₘ (sPrefixGen₂ cR cS M N ≫ assocInv (P ⊗ S') S R')) ◁ (slotToCarriedGen (Bx := P ⊗ P') (R' := R') eS).inv)) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁ (((𝟙 (P ⊗ P') ⊗ₘ (sPrefixGen₂ cR cS M N ≫ assocInv (P ⊗ S') S R')) ◁ (tensorLeftComp₃ (P ⊗ P') (assoc P S' S ⊗ₘ 𝟙 R') ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') (runit P ⊗ₘ 𝟙 R')).hom ≫ (tensorLeftComp (P ⊗ P') (sPrefixGen₂ cR cS M N ≫ assocInv (P ⊗ S') S R') ((assoc P S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R'))).hom) ▷ assocInv (P ⊗ P') P R')) ⊗≫ 𝟙 (lunitInv (unitObj B) ≫ (cP ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((sPrefixGen₂ cR cS M N ≫ assocInv (P ⊗ S') S R') ≫ (assoc P S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') P R') :
        ((sPrefixGen₂ cR cS M N ≫ assocInv (P ⊗ S') S R') ≫ (assoc P S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R')) ≫ (lunitInv P ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ⟶ lunitInv (unitObj B) ≫ (cP ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((sPrefixGen₂ cR cS M N ≫ assocInv (P ⊗ S') S R') ≫ (assoc P S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R'))) ≫ assocInv (P ⊗ P') P R') := by
  rw [pext_closing]
  simp only [Iso.trans_hom, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, Iso.symm_hom, Category.id_comp,
    Category.comp_id, Category.assoc]
  bicategory

set_option maxHeartbeats 1600000 in
/-- **(G2b) B2 at the letters of (E), hom level**: `pextF₂_assocInv` at `Φ₂ = sPrefixGen₂` (DC). -/
theorem pextF₂_assocInv_hom :
    (pextF₂ cP (sPrefixGen₂ cR cS M N ≫ assocInv (P ⊗ S') S R')).hom =
      (𝟙 ((sPrefixGen₂ cR cS M N ≫ assocInv (P ⊗ S') S R') ≫ (((lunitInv P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ ((((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ⊗≫
        sPrefixGen₂ cR cS M N ◁ ((k12Gen S' S (lunitInv P) R').hom ▷ ((((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ⊗≫
        sPrefixGen₂ cR cS M N ◁ (((lunitInv P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ R')) ◁ (k12Gen S' S (cP ⊗ₘ 𝟙 P) R').hom) ⊗≫
        (pextF₁ cP (sPrefixGen₂ cR cS M N)).hom ▷ assocInv (((P ⊗ P') ⊗ P) ⊗ S') S R' ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁ ((𝟙 (P ⊗ P') ⊗ₘ sPrefixGen₂ cR cS M N) ◁ (prefixRegroupNoF (Bx := P ⊗ P') (P := P) (S := S) (S' := S') (R' := R')).inv)) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp (P ⊗ P') (sPrefixGen₂ cR cS M N) (assocInv (P ⊗ S') S R')).hom ▷ (assocInv (P ⊗ P') ((P ⊗ S') ⊗ S) R' ≫ (assocInv (P ⊗ P') (P ⊗ S') S ⊗ₘ 𝟙 R') ≫ ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')))) ⊗≫ 𝟙 (lunitInv (unitObj B) ≫ (cP ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (P ⊗ P') ⊗ₘ (sPrefixGen₂ cR cS M N ≫ assocInv (P ⊗ S') S R')) ≫ assocInv (P ⊗ P') ((P ⊗ S') ⊗ S) R' ≫ (assocInv (P ⊗ P') (P ⊗ S') S ⊗ₘ 𝟙 R') ≫ ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) :
        (sPrefixGen₂ cR cS M N ≫ assocInv (P ⊗ S') S R') ≫ (((lunitInv P ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ ((((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ⟶ lunitInv (unitObj B) ≫ (cP ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (P ⊗ P') ⊗ₘ (sPrefixGen₂ cR cS M N ≫ assocInv (P ⊗ S') S R')) ≫ assocInv (P ⊗ P') ((P ⊗ S') ⊗ S) R' ≫ (assocInv (P ⊗ P') (P ⊗ S') S ⊗ₘ 𝟙 R') ≫ ((assocInv (P ⊗ P') P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) := by
  rw [pextF₂_assocInv]
  simp only [Iso.trans_hom, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, Iso.symm_hom, Category.id_comp,
    Category.comp_id, Category.assoc]
  bicategory

end Expand

end Cattrace.MonoidalBicategory
