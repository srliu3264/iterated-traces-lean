import Mathlib.Logic.Relation
import Cattrace.Combinatorics.MatsumotoFin

/-!
# The combinatorial carrier of the Σ-gallery coherence theorem: strand routing, strand poset, linear extensions, Σ-moves, galleries

Defs module (G2 worker s2core, 2026-11-12; names in lean/.sandbox/G2/truthcheck/s2_core/formal/NAMES.md), the combinatorial half of the
carrier of `lem_necklace_sigma_coherence` (node A): the index types are G1's `Cattrace.Combinatorics.MatsumotoFin` (`Ev`, `Pos`, `adjSwap`,
`wordProd`, `inversions`, `invLength`, `IsReducedWord`, `sortPair`, `exchangedFrom`, `BraidStep`, `MatsumotoStep` — used, not redefined). On top:
the strand `Routing` of a necklace, its strand poset `Prec` (the transitive closure of "an output strand of `e` is an input strand of `e'`",
decidable through the computable closure `reach`), event orders `Order n = Equiv.Perm (Ev n)` (position ↦ event), `IsLinearExtension`,
`Admissible` (adjacent `P`-incomparable events), the Σ-move `swapPos` (right action), galleries `Gallery n = List (Pos n)` (G1's words) with
`applyGallery`, the predicate `IsGallery`, `swappedPairs` (= G1's `exchangedFrom`), `IsReducedGallery`, `Incomparable`. No bicategory here;
the semantic layer is `Cattrace.Bicategory.Monoidal.NecklaceSigma.Formal`; the theorems about galleries of linear extensions are node D
(`lem_linear_extension_gallery`, module `Cattrace.Combinatorics.LinearExtensionGallery`). The one fact a definition needs: `reach_iff`.
-/

namespace Cattrace.NecklaceSigma

/-! ## 1. The index types are G1's (`Cattrace.Combinatorics.MatsumotoFin`): `Ev`, `Pos`, `adjSwap`, `wordProd`, `inversions`,
`invLength`, `IsReducedWord`, `sortPair`, `exchangedFrom`, `BraidStep`, `MatsumotoStep` — used, not redefined. -/

open Cattrace.Combinatorics

/-- Strands. -/
abbrev Strand (m : ℕ) := Fin m

variable {n m : ℕ}

/-! ## 2. Routing and the strand poset -/

/-- The strand routing of a necklace: every event lists the strands it consumes and the strands it creates, in order (bottom to top);
the word's own input and output strands. Sources have no inputs, sinks no outputs, boxes one strand in and one out; a bundled event may
have several. -/
structure Routing (n m : ℕ) where
  inputs : Ev n → List (Strand m)
  outputs : Ev n → List (Strand m)
  wordIn : List (Strand m)
  wordOut : List (Strand m)

namespace Routing

variable (r : Routing n m)

/-- The event that creates a strand, if any (else the strand is a word input). -/
def srcOf (s : Strand m) : Option (Ev n) := (List.finRange (n + 1)).find? fun e => s ∈ r.outputs e

/-- The event that consumes a strand, if any (else the strand is a word output). -/
def tgtOf (s : Strand m) : Option (Ev n) := (List.finRange (n + 1)).find? fun e => s ∈ r.inputs e

/-- Each strand is created exactly once (by an event or as a word input) and consumed exactly once (by an event or as a word output). -/
def Consistent : Prop :=
  (∀ s : Strand m, r.wordIn.count s + ((List.finRange (n + 1)).map fun e => (r.outputs e).count s).sum = 1) ∧
  (∀ s : Strand m, r.wordOut.count s + ((List.finRange (n + 1)).map fun e => (r.inputs e).count s).sum = 1)

/-- `e` is directly before `e'`: an output strand of `e` is an input strand of `e'`. -/
def directlyBefore (e e' : Ev n) : Bool := (r.outputs e).any fun s => r.tgtOf s == some e'

/-- The strand poset `P`: the transitive closure of `directlyBefore` (so `C1 <_P E6` only through `M`). -/
def Prec : Ev n → Ev n → Prop := Relation.TransGen fun e e' => r.directlyBefore e e' = true

/-- One step of the computable closure. -/
def reachStep (R : Ev n → Ev n → Bool) : Ev n → Ev n → Bool := fun e e' =>
  R e e' || (List.finRange (n + 1)).any fun k => R e k && r.directlyBefore k e'

/-- The computable transitive closure of `directlyBefore` (`n + 1` iterations suffice). -/
def reach : Ev n → Ev n → Bool := (r.reachStep)^[n + 1] r.directlyBefore

/-- CR helper: one step of the closure, read as a proposition. -/
private theorem reachStep_eq_true_CR (R : Ev n → Ev n → Bool) (e e' : Ev n) :
    r.reachStep R e e' = true ↔ R e e' = true ∨ ∃ k, R e k = true ∧ r.directlyBefore k e' = true := by
  simp only [reachStep, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, Bool.and_eq_true, true_and]

/-- CR helper: the row of `e` after one step depends on the row of `e` before it only. -/
private theorem reachStep_congr_CR (R R' : Ev n → Ev n → Bool) {e : Ev n} (h : ∀ x, R e x = R' e x)
    (e' : Ev n) : r.reachStep R e e' = r.reachStep R' e e' := by
  simp only [reachStep, h]

/-- CR helper (soundness): what the `i`-th iterate reaches is `Prec`. -/
private theorem iterate_reachStep_prec_CR (i : ℕ) (e e' : Ev n)
    (h : (r.reachStep^[i] r.directlyBefore) e e' = true) : r.Prec e e' := by
  induction i generalizing e' with
  | zero => exact Relation.TransGen.single h
  | succ i ih =>
    rw [Function.iterate_succ_apply'] at h
    rcases (r.reachStep_eq_true_CR _ e e').mp h with h | ⟨k, hk, hk'⟩
    · exact ih e' h
    · exact Relation.TransGen.tail (ih k hk) hk'

/-- CR helper: the iterates grow with `i`. -/
private theorem iterate_reachStep_mono_CR {i j : ℕ} (hij : i ≤ j) (e e' : Ev n)
    (h : (r.reachStep^[i] r.directlyBefore) e e' = true) :
    (r.reachStep^[j] r.directlyBefore) e e' = true := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    rw [Function.iterate_succ_apply']
    exact (r.reachStep_eq_true_CR _ e e').mpr (Or.inl ih)

/-- CR helper (completeness, unbounded): a `Prec` chain is reached by some iterate. -/
private theorem prec_iterate_reachStep_CR {e e' : Ev n} (h : r.Prec e e') :
    ∃ i, (r.reachStep^[i] r.directlyBefore) e e' = true := by
  unfold Prec at h
  induction h with
  | single h => exact ⟨0, h⟩
  | tail _ hk ih =>
    obtain ⟨i, hi⟩ := ih
    refine ⟨i + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact (r.reachStep_eq_true_CR _ _ _).mpr (Or.inr ⟨_, hi, hk⟩)

/-- CR helper: a row that does not change in one step never changes again. -/
private theorem iterate_reachStep_stable_CR {e : Ev n} {j : ℕ}
    (hj : ∀ x, (r.reachStep^[j + 1] r.directlyBefore) e x = (r.reachStep^[j] r.directlyBefore) e x)
    {m : ℕ} (hm : j ≤ m) (x : Ev n) :
    (r.reachStep^[m] r.directlyBefore) e x = (r.reachStep^[j] r.directlyBefore) e x := by
  induction m, hm using Nat.le_induction generalizing x with
  | base => rfl
  | succ m _ ih =>
    rw [← hj x, Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact r.reachStep_congr_CR _ _ ih x

/-- CR helper: a row that changes in one step grows strictly. -/
private theorem iterate_reachStep_card_CR (e : Ev n) (i : ℕ)
    (hne : ¬ ∀ x, (r.reachStep^[i + 1] r.directlyBefore) e x = (r.reachStep^[i] r.directlyBefore) e x) :
    (Finset.univ.filter fun x => (r.reachStep^[i] r.directlyBefore) e x = true).card <
      (Finset.univ.filter fun x => (r.reachStep^[i + 1] r.directlyBefore) e x = true).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun x hx => ?_, fun heq => hne fun x => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact r.iterate_reachStep_mono_CR (Nat.le_succ i) e x hx
  · have hx := Finset.ext_iff.mp heq x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Bool.eq_iff_iff.mpr hx.symm

/-- CR helper: among `n + 1` events a row stabilizes within `n + 1` steps (the rows grow strictly until one does). -/
private theorem exists_stable_CR (e : Ev n) :
    ∃ j ≤ n + 1, ∀ x, (r.reachStep^[j + 1] r.directlyBefore) e x = (r.reachStep^[j] r.directlyBefore) e x := by
  by_contra hcon
  have key : ∀ k ≤ n + 2,
      k ≤ (Finset.univ.filter fun x => (r.reachStep^[k] r.directlyBefore) e x = true).card := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := r.iterate_reachStep_card_CR e k fun h => hcon ⟨k, by omega, h⟩
      omega
  have h1 := key (n + 2) le_rfl
  have h2 : (Finset.univ.filter fun x => (r.reachStep^[n + 2] r.directlyBefore) e x = true).card ≤ n + 1 := by
    calc _ ≤ (Finset.univ : Finset (Ev n)).card := Finset.card_filter_le _ _
      _ = n + 1 := Finset.card_fin (n + 1)
  omega

/-- CR helper: every iterate is within the `(n + 1)`-th, which is `reach`. -/
private theorem iterate_reachStep_reach_CR (e e' : Ev n) (m : ℕ)
    (h : (r.reachStep^[m] r.directlyBefore) e e' = true) : r.reach e e' = true := by
  unfold reach
  rcases Nat.lt_or_ge (n + 1) m with hm | hm
  · obtain ⟨j, hj, hstab⟩ := r.exists_stable_CR e
    rw [r.iterate_reachStep_stable_CR hstab hj e']
    rw [r.iterate_reachStep_stable_CR hstab (by omega : j ≤ m) e'] at h
    exact h
  · exact r.iterate_reachStep_mono_CR hm e e' h

/-- **`reach` decides `Prec`** (fact; proof with the node): the iterated closure after `n + 1` steps is the transitive closure, since a
chain of `directlyBefore` steps between two of `n + 1` events can be shortened to length `≤ n + 1`. -/
theorem reach_iff (e e' : Ev n) : r.reach e e' = true ↔ r.Prec e e' := by
  constructor
  · intro h
    exact r.iterate_reachStep_prec_CR (n + 1) e e' h
  · intro h
    obtain ⟨m, hm⟩ := r.prec_iterate_reachStep_CR h
    exact r.iterate_reachStep_reach_CR e e' m hm

instance : DecidableRel r.Prec := fun e e' => decidable_of_iff (r.reach e e' = true) (r.reach_iff e e')

/-- The routing is acyclic: no event is before itself. -/
def Acyclic : Prop := ∀ e, ¬ r.Prec e e

end Routing

/-! ## 3. Orders, linear extensions, Σ-moves, galleries -/

/-- An event order (a necklace word's order of events): position ↦ event; `ℓ.symm e` is the position of `e`. -/
abbrev Order (n : ℕ) := Equiv.Perm (Ev n)

variable (r : Routing n m)

/-- A linear extension of the strand poset. -/
def IsLinearExtension (ℓ : Order n) : Prop := ∀ e e', r.Prec e e' → ℓ.symm e < ℓ.symm e'

instance (ℓ : Order n) : Decidable (IsLinearExtension r ℓ) := by unfold IsLinearExtension; infer_instance

/-- The Σ-move at position `i` is admissible: the two adjacent events are `P`-incomparable (disjoint strands). -/
def Admissible (ℓ : Order n) (i : Pos n) : Prop :=
  ¬ r.Prec (ℓ i.castSucc) (ℓ i.succ) ∧ ¬ r.Prec (ℓ i.succ) (ℓ i.castSucc)

instance (ℓ : Order n) (i : Pos n) : Decidable (Admissible r ℓ i) := by unfold Admissible; infer_instance

/-- The order after the Σ-move at `i`: the events at slots `i`, `i + 1` exchanged (right action on positions). -/
def swapPos (ℓ : Order n) (i : Pos n) : Order n := ℓ * adjSwap i

/-- A gallery: a word of positions (the same type as G1's words). -/
abbrev Gallery (n : ℕ) := List (Pos n)

/-- The order at the end of a gallery. -/
def applyGallery (ℓ : Order n) (g : Gallery n) : Order n := ℓ * wordProd g

/-- `g` is a gallery from `ℓ`: every position admissible at the order reached before it (every intermediate order is then a linear
extension when `ℓ` is one: node D, D1). -/
inductive IsGallery : Order n → Gallery n → Prop
  | nil (ℓ : Order n) : IsGallery ℓ []
  | cons {ℓ : Order n} {g : Gallery n} (i : Pos n) (hi : Admissible r ℓ i) (hg : IsGallery (swapPos ℓ i) g) : IsGallery ℓ (i :: g)

/-- The pairs of events a gallery exchanges, in order and with multiplicity: G1's `exchangedFrom ℓ g` (the reading of SWAP_CHECK.md); the
pairs of odd multiplicity are `inversions (wordProd g)⁻¹` read through `ℓ` (G1's `count_exchanged_odd_iff`). -/
abbrev swappedPairs (ℓ : Order n) (g : Gallery n) : List (Ev n × Ev n) := exchangedFrom ℓ g

/-- A reduced gallery: no pair exchanged twice (equivalently its word is reduced). -/
def IsReducedGallery (g : Gallery n) : Prop := IsReducedWord g

/-- `applyGallery` unfolds along a cons (G1's `wordProd_cons`). -/
theorem applyGallery_cons (ℓ : Order n) (i : Pos n) (g : Gallery n) :
    applyGallery ℓ (i :: g) = applyGallery (swapPos ℓ i) g := by
  simp only [applyGallery, swapPos, wordProd_cons, mul_assoc]

/-- Two events are incomparable in the strand poset (disjoint strands, no strand path between them). -/
def Incomparable (a b : Ev n) : Prop := ¬ r.Prec a b ∧ ¬ r.Prec b a

end Cattrace.NecklaceSigma
