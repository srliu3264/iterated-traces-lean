import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.EvalIsCast

/-! # `ThreeFoldBraidCompat.RebrSubst`: P4 of the `rebr` re-founding — `rebr_subst`, stated and proved

G2 worker (p45 hand), 2026-10-30, against the FROZEN statements of `lean/.sandbox/G4/quasistrict/PLAN_BOOKKEEPING_LEAF.md` §2 (P4),
G4's ruling `RULING_layering_linearity.md` (a) and the record `coord/changes/rebr_refounding.md` (node
`lem_3_fold_braid_compat_assoc_bookkeeping`). This module imports `ThreeFoldBraidCompat.EvalIsCast` (Syntax → Canonical → Cells →
EvalIsCast: `Obj`, `Word`, `Obj.eval_fill_subst`, `Cell`, `rebr`, `Word.eval_eq_of_braids_eq`, `rebr_eq_cast`) and states and proves
`rebr_subst` under its full name `Cattrace.BraidedMonoidalBicategory.rebr_subst`, with the statement text byte-identical to Words.lean
l.433 (the landed library) = G4's ported Words.lean l.128, where it is still a named `sorry`: Words.lean imports this module and drops
that copy; the 92 users see the law unchanged. No quasistrict field is used here: P4 is `HEq`/cast algebra once `rebr` is a cast.

Compiled 2026-10-30 against G1's seven sandbox class/tool modules and G4's ported chain (`port/set/…/ThreeFoldBraidCompat/`: Syntax
1695467f, Canonical a0cabe3a, Cells 7a6e4548, EvalIsCast 673b26b7), in a private overlay. Intended twins (G4's set resolves them):
`rebr_subst` here vs the named sorry of Words.lean (same name, same statement: the sorry is deleted); `Word.eval_subst_fill_heq` here vs
the landed `tbc_eval_fill_subst σ X w` (`SlotUnitForms/TransportBraidCell.lean` l.268, same fact, binders arranged as the plan writes
them; downstream of Words, so it becomes the one-line alias `Word.eval_subst_fill_heq σ X` in the set). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- Two casts (`eqToIso`) between heterogeneously equal 1-cells, in hom-categories with equal endpoints, are heterogeneously equal
(frozen statement P4; proof `subst`/`cases`). -/
theorem heq_eqToIso_of_heq {X₁ X₂ Y₁ Y₂ : B} (hX : X₁ = X₂) (hY : Y₁ = Y₂) {A₁ A₂ : X₁ ⟶ Y₁} {B₁ B₂ : X₂ ⟶ Y₂}
    (p : A₁ = A₂) (q : B₁ = B₂) (h : HEq A₁ B₁) : HEq (eqToIso p) (eqToIso q) := by
  subst hX hY
  cases eq_of_heq h
  subst p; subst q
  rfl

section Struct

variable [BraidedMonoidalBicategoryStruct B]

/-- **The 1-cell of a word with the hole refined is the 1-cell with the hole filled by the 0-cell of the refinement**, up to the
equality of endpoints `Obj.eval_fill_subst` (frozen statement P4): induction on the word; each letter's 1-cell is a congruence
(`𝟙`, `≫`, `⊗ₘ`, `assoc`, `assocInv`, `braid`) in the endpoints, heterogeneously equal by `subst`. (The same fact as
`tbc_eval_fill_subst` of `SlotUnitForms/TransportBraidCell`, which is downstream of Words.lean; the set makes that one an alias.) -/
theorem Word.eval_subst_fill_heq (σ : Obj (Option B)) (X : B) {s t : Obj (Option B)} (w : Word s t) :
    HEq ((w.subst σ).fill X).eval (w.fill (σ.fill X).eval).eval := by
  have hid : ∀ {a a' : B} (_ : a = a'), HEq (𝟙 a) (𝟙 a') := by
    intro a a' ha; subst ha; rfl
  have hcomp : ∀ {a a' b b' c c' : B} (_ : a = a') (_ : b = b') (_ : c = c') {f : a ⟶ b} {f' : a' ⟶ b'} {g : b ⟶ c}
      {g' : b' ⟶ c'} (_ : HEq f f') (_ : HEq g g'), HEq (f ≫ g) (f' ≫ g') := by
    intro a a' b b' c c' ha hb hc f f' g g' hf hg; subst ha hb hc; cases eq_of_heq hf; cases eq_of_heq hg; rfl
  have htens : ∀ {a a' b b' c c' d d' : B} (_ : a = a') (_ : b = b') (_ : c = c') (_ : d = d') {f : a ⟶ b} {f' : a' ⟶ b'}
      {g : c ⟶ d} {g' : c' ⟶ d'} (_ : HEq f f') (_ : HEq g g'), HEq (f ⊗ₘ g) (f' ⊗ₘ g') := by
    intro a a' b b' c c' d d' ha hb hc hd f f' g g' hf hg; subst ha hb hc hd; cases eq_of_heq hf; cases eq_of_heq hg; rfl
  have hassoc : ∀ {a a' b b' c c' : B} (_ : a = a') (_ : b = b') (_ : c = c'),
      HEq (MonoidalBicategory.assoc a b c) (MonoidalBicategory.assoc a' b' c') := by
    intro a a' b b' c c' ha hb hc; subst ha hb hc; rfl
  have hassocInv : ∀ {a a' b b' c c' : B} (_ : a = a') (_ : b = b') (_ : c = c'),
      HEq (MonoidalBicategory.assocInv a b c) (MonoidalBicategory.assocInv a' b' c') := by
    intro a a' b b' c c' ha hb hc; subst ha hb hc; rfl
  have hbraid : ∀ {a a' b b' : B} (_ : a = a') (_ : b = b'),
      HEq (BraidedMonoidalBicategory.braid a b) (BraidedMonoidalBicategory.braid a' b') := by
    intro a a' b b' ha hb; subst ha hb; rfl
  induction w with
  | id s => exact hid (Obj.eval_fill_subst σ X s)
  | assoc s t r => exact hassoc (Obj.eval_fill_subst σ X s) (Obj.eval_fill_subst σ X t) (Obj.eval_fill_subst σ X r)
  | assocInv s t r => exact hassocInv (Obj.eval_fill_subst σ X s) (Obj.eval_fill_subst σ X t) (Obj.eval_fill_subst σ X r)
  | braid s t => exact hbraid (Obj.eval_fill_subst σ X s) (Obj.eval_fill_subst σ X t)
  | @comp s t r f g ihf ihg =>
      exact hcomp (Obj.eval_fill_subst σ X s) (Obj.eval_fill_subst σ X t) (Obj.eval_fill_subst σ X r) ihf ihg
  | @whiskerL p s t f ih =>
      exact htens (Obj.eval_fill_subst σ X p) (Obj.eval_fill_subst σ X p) (Obj.eval_fill_subst σ X s)
        (Obj.eval_fill_subst σ X t) (hid (Obj.eval_fill_subst σ X p)) ih
  | @whiskerR s t f q ih =>
      exact htens (Obj.eval_fill_subst σ X s) (Obj.eval_fill_subst σ X t) (Obj.eval_fill_subst σ X q)
        (Obj.eval_fill_subst σ X q) ih (hid (Obj.eval_fill_subst σ X q))

end Struct

section Coherence

variable [BraidedMonoidalBicategory B]

/-- **The bookkeeping cell of refined words is the bookkeeping cell of the words with the bundle substituted** (DAG node
`lem_3_fold_braid_compat_assoc_bookkeeping`, the law `rebr_subst`; statement text as in Words.lean l.433). Under the quasistrict
fields `rebr` is the cast `eqToIso (Word.eval_eq_of_braids_eq …)` (`rebr_eq_cast`, from `Cell.eval_isCast`): the two cells are
`eqToIso`s between 1-cells that are heterogeneously equal by `Word.eval_subst_fill_heq` (endpoints equal by `Obj.eval_fill_subst`),
hence heterogeneously equal (`heq_eqToIso_of_heq`). Stated as a heterogeneous equality: for concrete words the two types are
definitionally equal and `eq_of_heq` gives the equation of the cells. -/
theorem rebr_subst (σ : Obj (Option B)) (X : B) {s t : Obj (Option B)} (w₁ w₂ : Word s t)
    (h : ((w₁.subst σ).fill X).braids = ((w₂.subst σ).fill X).braids)
    (h' : (w₁.fill (σ.fill X).eval).braids = (w₂.fill (σ.fill X).eval).braids) :
    HEq (rebr ((w₁.subst σ).fill X) ((w₂.subst σ).fill X) h)
      (rebr (w₁.fill (σ.fill X).eval) (w₂.fill (σ.fill X).eval) h') := by
  rw [rebr_eq_cast, rebr_eq_cast]
  exact heq_eqToIso_of_heq (Obj.eval_fill_subst σ X s) (Obj.eval_fill_subst σ X t) _ _ (Word.eval_subst_fill_heq σ X w₁)

end Coherence

end Cattrace.BraidedMonoidalBicategory
