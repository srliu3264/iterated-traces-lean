import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Logic.Relation

/-!
# Matsumoto's theorem and Tits' word problem for the symmetric group on adjacent transpositions

DAG node `lem_matsumoto_adjacent_transpositions` (G2, 2026-11-12), the combinatorial half of
`lem_necklace_sigma_coherence`. Source: a WANTED document (`literature/LIST.md`, wanted table):
A. Björner and F. Brenti, *Combinatorics of Coxeter Groups* (GTM 231, 2005), Theorem 3.3.1
(Matsumoto's theorem) and §3.3 (Tits' solution of the word problem); originals H. Matsumoto, C. R.
Acad. Sci. Paris 258 (1964) 3419-3422, and J. Tits, *Le problème des mots dans les groupes de
Coxeter* (1969). The node's proof is agent-written (the standard exchange-condition argument,
specialized to `S_{n+1}`, node steps P1-P4); the docstrings below carry it, claim by claim, as
`AGENTS.md` §5 asks. All proved 2026-11-13, G3 hands MS/MF.

## Mathlib (v4.35.0), checked 2026-11-12

* `Mathlib/GroupTheory/Coxeter/{Basic,Length,Inversion,Matrix}.lean`: Coxeter systems
  (`CoxeterSystem`, `simple`, `wordProd`, `alternatingWord`, `braidWord`, `wordProd_braidWord_eq`,
  `IsReduced`, `length`, `IsLeftDescent`, `rightInvSeq`, `CoxeterMatrix.Aₙ`). Matsumoto's theorem is
  a TODO there (`Basic.lean`, module docstring, "State and prove Matsumoto's theorem"), the word
  problem is absent, and no Coxeter system on `Equiv.Perm (Fin (n+1))` is constructed (type `Aₙ`
  is only a matrix; `CoxeterSystem` is used outside its directory only in
  `Geometry/Group/WordMetric.lean`, `WordProd.lean`). So the node is stated directly over
  `Equiv.Perm (Fin (n+1))` with its own elementary notions; it is not a Mathlib leaf.
* `Equiv.Perm.mclosure_swap_castSucc_succ : Submonoid.closure (Set.range fun i : Fin n ↦
  swap i.castSucc i.succ) = ⊤` (`GroupTheory/Perm/Sign.lean`): every permutation of `Fin (n+1)` is a
  product of adjacent transpositions, i.e. has a word; the convention of letters `Fin n` acting on
  `Fin (n+1)` through `castSucc`/`succ` is taken from it.
* `Equiv.Perm.finPairsLT`, `signAux` (`GroupTheory/Perm/Sign.lean`): the sign as a product over the
  pairs `a > b`, the only inversion-set-like object in Mathlib; no inversion number, no reduced
  words for adjacent transpositions, no exchange condition.

## Conventions (shared with G2's `Cattrace.Bicategory.Monoidal.NecklaceSigma.Formal`, NAMES.md)

* `n` is the number of ADJACENT POSITIONS; `Ev n = Fin (n+1)` are the objects (events) and
  `Pos n = Fin n` the positions, position `i` being the pair of slots `i.castSucc`, `i.succ`. The
  letter `i : Pos n` is the adjacent transposition `adjSwap i = Equiv.swap i.castSucc i.succ`
  (the node's `s_i = swap i (i+1)`, `S_{n+1} = Equiv.Perm (Fin (n+1))`).
* A word is `w : List (Pos n)`; its product is `wordProd w = adjSwap i₁ * ⋯ * adjSwap i_k`
  (`List.prod`), the node's `π(w)`. Mathlib's `*` on `Equiv.Perm` is composition,
  `(σ * τ) x = σ (τ x)`, so `wordProd (i :: w) = adjSwap i * wordProd w`, and a word acts on an
  arrangement `ℓ : Equiv.Perm (Ev n)` (position ↦ object; G2's `Order n`) by `ℓ ↦ ℓ * wordProd w`
  (G2's `applyGallery`): the letters are applied in reading order, the letter `i` exchanging the
  two objects at positions `i`, `i+1` of the current arrangement.
* `inversions σ` is the set of pairs of POSITIONS `(a, b)`, `a < b`, with `σ b < σ a` (the standard
  inversion set), `invLength σ` its cardinality, the node's `ℓ(σ) = |Inv(σ)|`; a word is
  `IsReducedWord` when its length is `invLength` of its product.
* `exchangedFrom ℓ w` lists the pairs of OBJECTS exchanged along `w` starting from the arrangement
  `ℓ`, one entry per letter in reading order, each pair sorted (G2's `swappedPairs`); `exchanged w`
  is the case `ℓ = 1`, where objects are original positions. A pair of objects ends in the reversed
  order iff it was exchanged an odd number of times, and the objects `x < y` are reversed by
  `σ = wordProd w` (arrangement `σ`, object `x` at position `σ⁻¹ x`) iff `σ⁻¹ y < σ⁻¹ x`: so the
  exchanged pairs of odd multiplicity are `inversions (wordProd w)⁻¹` (claim (C1)); since
  `invLength σ⁻¹ = invLength σ`, `IsReducedWord` does not see the inverse.
* The moves are relations on `List (Pos n)`: `BraidStep` is one braid relation
  `(i, j, i) ↔ (j, i, j)` for `|i − j| = 1` or one commutation `(i, j) ↔ (j, i)` for `|i − j| ≥ 2`,
  anywhere in the word (both symmetric by construction); `MatsumotoStep` has the same two
  constructors `braid`, `comm` and the deletion `delete : (i, i) → ()`. `Relation.ReflTransGen
  BraidStep` is "connected by a finite sequence of braid relations and commutations";
  `Relation.ReflTransGen MatsumotoStep` adds deletions, `Relation.EqvGen MatsumotoStep` also
  insertions.

Nothing here is category theory; the directory `Cattrace/Combinatorics/` is new (the node's
`lean_proposal`). This module imports nothing of the project and nothing of the project imports it
yet: its users `lem_necklace_sigma_coherence` (S5, S7) and `lem_linear_extension_gallery` (D2-D5,
module `Cattrace.Combinatorics.LinearExtensionGallery`, which also imports G2's `Formal` and proves
the agreement of the two `wordProd`s) are not stated yet.
-/

namespace Cattrace.Combinatorics

open Equiv

/-- The objects (G2's events) permuted by the words: `n + 1` of them. -/
abbrev Ev (n : ℕ) := Fin (n + 1)

/-- The adjacent positions: position `i` is the pair of slots `i.castSucc`, `i.succ` of `Ev n`. -/
abbrev Pos (n : ℕ) := Fin n

variable {n : ℕ}

/-- The adjacent transposition `s_i = (i, i+1)` of `Ev n = Fin (n+1)`, for the letter `i : Pos n`
(the node's `s_i = Equiv.swap i (i+1)`; the generators of `Equiv.Perm.mclosure_swap_castSucc_succ`). -/
def adjSwap (i : Pos n) : Perm (Ev n) := Equiv.swap i.castSucc i.succ

/-- The product `π(w) = s_{i₁} ⋯ s_{i_k}` of a word `w = [i₁, …, i_k]` (Mathlib's `*` is
composition, so `wordProd (i :: w) = adjSwap i * wordProd w`; a word acts on an arrangement
`ℓ : Perm (Ev n)` by `ℓ * wordProd w`, the letters applied in reading order). -/
def wordProd (w : List (Pos n)) : Perm (Ev n) := (w.map adjSwap).prod

@[simp] theorem wordProd_nil : wordProd ([] : List (Pos n)) = 1 := rfl

@[simp] theorem wordProd_cons (i : Pos n) (w : List (Pos n)) :
    wordProd (i :: w) = adjSwap i * wordProd w := by
  simp [wordProd]

theorem wordProd_append (w w' : List (Pos n)) : wordProd (w ++ w') = wordProd w * wordProd w' := by
  simp [wordProd]

/-- The inversion set `Inv(σ)` of a permutation of `Ev n`: the pairs of positions `(a, b)` with
`a < b` and `σ b < σ a`. -/
def inversions (σ : Perm (Ev n)) : Finset (Ev n × Ev n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ σ p.2 < σ p.1

/-- The inversion number `ℓ(σ) = |Inv(σ)|`, the Coxeter length of `σ` with respect to the adjacent
transpositions (`isReducedWord_iff_nodup_exchanged`, `exists_isReducedWord`). -/
def invLength (σ : Perm (Ev n)) : ℕ := (inversions σ).card

/-- A word is reduced when its length is the inversion number of its product. -/
def IsReducedWord (w : List (Pos n)) : Prop := w.length = invLength (wordProd w)

/-- The pair `{a, b}` written with its smaller element first. -/
def sortPair (a b : Ev n) : Ev n × Ev n := if a ≤ b then (a, b) else (b, a)

/-- The pairs of objects exchanged along a word `w` applied to the arrangement `ℓ` (position ↦
object), one per letter, in reading order: the first letter `i` exchanges the objects
`ℓ i.castSucc`, `ℓ i.succ` at positions `i`, `i+1`, and the rest of the word acts on the arrangement
`ℓ * adjSwap i`. -/
def exchangedFrom (ℓ : Perm (Ev n)) : List (Pos n) → List (Ev n × Ev n)
  | [] => []
  | i :: w => sortPair (ℓ i.castSucc) (ℓ i.succ) :: exchangedFrom (ℓ * adjSwap i) w

/-- The pairs of objects (original positions) exchanged along a word, from the identity
arrangement: `exchangedFrom 1 w`. -/
def exchanged (w : List (Pos n)) : List (Ev n × Ev n) := exchangedFrom 1 w

/-- One braid relation or one commutation, anywhere in a word (both directions): `braid` replaces
the factor `(i, j, i)` by `(j, i, j)` when `|i − j| = 1`, `comm` replaces `(i, j)` by `(j, i)` when
`|i − j| ≥ 2`. -/
inductive BraidStep : List (Pos n) → List (Pos n) → Prop
  /-- The braid relation `s_i s_j s_i = s_j s_i s_j` for `|i − j| = 1`. -/
  | braid (u v : List (Pos n)) (i j : Pos n) (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
      BraidStep (u ++ i :: j :: i :: v) (u ++ j :: i :: j :: v)
  /-- The commutation `s_i s_j = s_j s_i` for `|i − j| ≥ 2`. -/
  | comm (u v : List (Pos n)) (i j : Pos n) (h : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) :
      BraidStep (u ++ i :: j :: v) (u ++ j :: i :: v)

/-- The moves of Tits' word problem: a braid relation, a commutation, or one deletion `(i, i) → ()`
anywhere in a word (the constructors `braid`, `comm`, `delete` of G2's NAMES.md). -/
inductive MatsumotoStep : List (Pos n) → List (Pos n) → Prop
  /-- The braid relation `s_i s_j s_i = s_j s_i s_j` for `|i − j| = 1`. -/
  | braid (u v : List (Pos n)) (i j : Pos n) (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
      MatsumotoStep (u ++ i :: j :: i :: v) (u ++ j :: i :: j :: v)
  /-- The commutation `s_i s_j = s_j s_i` for `|i − j| ≥ 2`. -/
  | comm (u v : List (Pos n)) (i j : Pos n) (h : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) :
      MatsumotoStep (u ++ i :: j :: v) (u ++ j :: i :: v)
  /-- The deletion `s_i s_i = 1`. -/
  | delete (u v : List (Pos n)) (i : Pos n) : MatsumotoStep (u ++ i :: i :: v) (u ++ v)

/-- A braid relation or commutation is a Matsumoto step. -/
theorem BraidStep.toMatsumotoStep {w w' : List (Pos n)} (h : BraidStep w w') : MatsumotoStep w w' := by
  cases h with
  | braid u v i j hij => exact MatsumotoStep.braid u v i j hij
  | comm u v i j hij => exact MatsumotoStep.comm u v i j hij

/-- A Matsumoto step that keeps the length is a braid relation or a commutation (a deletion
shortens the word by two). -/
theorem MatsumotoStep.braidStep_of_length_eq {w w' : List (Pos n)} (h : MatsumotoStep w w')
    (hl : w.length = w'.length) : BraidStep w w' := by
  cases h with
  | braid u v i j hij => exact BraidStep.braid u v i j hij
  | comm u v i j hij => exact BraidStep.comm u v i j hij
  | delete u v i => simp at hl; omega

/-! ### Soundness of the moves -/

/-- The braid relation of three distinct points: `(a b)(b c)(a b) = (b c)(a b)(b c)` (both are `(a c)`). -/
private theorem ms_swap_braid {a b c : Ev n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Equiv.swap a b * Equiv.swap b c * Equiv.swap a b =
      Equiv.swap b c * Equiv.swap a b * Equiv.swap b c := by
  rw [Equiv.swap_mul_swap_mul_swap hab hac, Equiv.swap_comm a b, Equiv.swap_comm b c,
    Equiv.swap_mul_swap_mul_swap hbc.symm hac.symm, Equiv.swap_comm]

/-- `s_i s_j s_i = s_j s_i s_j` for `|i − j| = 1`. -/
private theorem ms_adjSwap_braid (i j : Pos n) (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    adjSwap i * adjSwap j * adjSwap i = adjSwap j * adjSwap i * adjSwap j := by
  unfold adjSwap
  rcases h with h | h
  · have hb : i.succ = j.castSucc := Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; exact h)
    rw [hb]
    exact ms_swap_braid (Fin.ne_of_val_ne (by simp only [Fin.val_castSucc]; omega))
      (Fin.castSucc_lt_succ (i := j)).ne (Fin.ne_of_val_ne (by simp only [Fin.val_castSucc, Fin.val_succ]; omega))
  · have hb : j.succ = i.castSucc := Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; exact h)
    rw [hb]
    exact (ms_swap_braid (Fin.ne_of_val_ne (by simp only [Fin.val_castSucc]; omega))
      (Fin.castSucc_lt_succ (i := i)).ne
      (Fin.ne_of_val_ne (by simp only [Fin.val_castSucc, Fin.val_succ]; omega))).symm

/-- `s_i s_j = s_j s_i` for `|i − j| ≥ 2`: the two swaps move disjoint pairs of points. -/
private theorem ms_adjSwap_mul_adjSwap_comm (i j : Pos n)
    (h : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) : adjSwap i * adjSwap j = adjSwap j * adjSwap i := by
  have h1 : i.castSucc ≠ j.castSucc := Fin.ne_of_val_ne (by simp only [Fin.val_castSucc]; omega)
  have h2 : i.castSucc ≠ j.succ :=
    Fin.ne_of_val_ne (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
  have h3 : i.succ ≠ j.castSucc :=
    Fin.ne_of_val_ne (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
  have h4 : i.succ ≠ j.succ := Fin.ne_of_val_ne (by simp only [Fin.val_succ]; omega)
  unfold adjSwap
  rw [Equiv.swap_mul_eq_mul_swap, Equiv.swap_inv, Equiv.swap_apply_of_ne_of_ne h1 h2,
    Equiv.swap_apply_of_ne_of_ne h3 h4]

/-- A braid relation or commutation does not change the product: `s_i s_j s_i = s_j s_i s_j` for
`|i − j| = 1` and `s_i s_j = s_j s_i` for `|i − j| ≥ 2`, as permutations of `Ev n` (the two relations
of the Coxeter presentation of type `A_n`, checked on the three, resp. four, points the letters
move: `Equiv.swap_apply_of_ne_of_ne`, `Equiv.swap_mul_swap_mul_swap`), and `wordProd_append`. -/
theorem BraidStep.wordProd_eq {w w' : List (Pos n)} (h : BraidStep w w') : wordProd w = wordProd w' := by
  cases h with
  | braid u v i j hij =>
    rw [wordProd_append, wordProd_append]
    congr 1
    simp only [wordProd_cons, ← mul_assoc, ms_adjSwap_braid i j hij]
  | comm u v i j hij =>
    rw [wordProd_append, wordProd_append]
    congr 1
    simp only [wordProd_cons, ← mul_assoc]
    rw [ms_adjSwap_mul_adjSwap_comm i j hij]

/-- A braid relation or commutation does not change the length of the word. -/
theorem BraidStep.length_eq {w w' : List (Pos n)} (h : BraidStep w w') : w.length = w'.length := by
  cases h <;> simp

/-- The braid relations and commutations are symmetric moves. -/
theorem BraidStep.symm {w w' : List (Pos n)} (h : BraidStep w w') : BraidStep w' w := by
  cases h with
  | braid u v i j hij => exact BraidStep.braid u v j i hij.symm
  | comm u v i j hij => exact BraidStep.comm u v j i hij.symm

/-- A Matsumoto step does not change the product (`BraidStep.wordProd_eq`, and `s_i s_i = 1`:
`Equiv.swap_mul_self`). -/
theorem MatsumotoStep.wordProd_eq {w w' : List (Pos n)} (h : MatsumotoStep w w') :
    wordProd w = wordProd w' := by
  cases h with
  | braid u v i j hij => exact (BraidStep.braid u v i j hij).wordProd_eq
  | comm u v i j hij => exact (BraidStep.comm u v i j hij).wordProd_eq
  | delete u v i =>
    rw [wordProd_append, wordProd_append]
    congr 1
    simp only [wordProd_cons, ← mul_assoc, adjSwap, Equiv.swap_mul_self, one_mul]

/-- A Matsumoto step never lengthens the word. -/
theorem MatsumotoStep.length_le {w w' : List (Pos n)} (h : MatsumotoStep w w') :
    w'.length ≤ w.length := by
  cases h with
  | braid u v i j hij => simp
  | comm u v i j hij => simp
  | delete u v i => simp; omega

/-- Along a sequence of braid relations and commutations the product and the length are constant;
so every intermediate word of a Matsumoto path between reduced words of `σ` is a reduced word of
`σ` (the clause "every intermediate word a reduced word of the same permutation" of (C2)). -/
theorem reflTransGen_braidStep_invariants {w w' : List (Pos n)}
    (h : Relation.ReflTransGen BraidStep w w') :
    wordProd w = wordProd w' ∧ w.length = w'.length := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | tail _ hbc ih => exact ⟨ih.1.trans hbc.wordProd_eq, ih.2.trans hbc.length_eq⟩

/-- Along a sequence of Matsumoto steps the product is constant and the length never increases. -/
theorem reflTransGen_matsumotoStep_invariants {w w' : List (Pos n)}
    (h : Relation.ReflTransGen MatsumotoStep w w') :
    wordProd w = wordProd w' ∧ w'.length ≤ w.length := by
  induction h with
  | refl => exact ⟨rfl, le_rfl⟩
  | tail _ hbc ih => exact ⟨ih.1.trans hbc.wordProd_eq, hbc.length_le.trans ih.2⟩

/-! ### (C1) Length and exchanged pairs -/

private theorem ms_mem_inversions_iff (σ : Perm (Ev n)) (p q : Ev n) :
    (p, q) ∈ inversions σ ↔ p < q ∧ σ q < σ p := by
  simp [inversions]

/-- The pair of positions `(i, i+1)` is an inversion of `σ` iff `σ (i+1) < σ i`. -/
private theorem ms_adj_mem_inversions_iff (σ : Perm (Ev n)) (i : Pos n) :
    (i.castSucc, i.succ) ∈ inversions σ ↔ σ i.succ < σ i.castSucc := by
  rw [ms_mem_inversions_iff]
  exact and_iff_right Fin.castSucc_lt_succ

/-- `s_i` preserves the order of every pair of positions `p < q` other than `(i, i+1)`. -/
private theorem ms_adjSwap_lt_adjSwap {i : Pos n} {p q : Ev n} (hpq : p < q)
    (hne : (p, q) ≠ (i.castSucc, i.succ)) : adjSwap i p < adjSwap i q := by
  have hne' : ¬ (p.val = i.val ∧ q.val = i.val + 1) := by
    intro h
    apply hne
    rw [Prod.mk.injEq, Fin.ext_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    exact h
  rw [Fin.lt_def] at hpq ⊢
  simp only [adjSwap, Equiv.swap_apply_def]
  split_ifs <;> simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at * <;> omega

/-- The image under `s_i` of a sorted pair is never the pair `(i, i+1)`. -/
private theorem ms_adjSwap_pair_ne {i : Pos n} {p q : Ev n} (hpq : p < q) :
    (adjSwap i p, adjSwap i q) ≠ (i.castSucc, i.succ) := by
  intro h
  simp only [Prod.mk.injEq, adjSwap, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left,
    Equiv.swap_apply_right] at h
  obtain ⟨rfl, rfl⟩ := h
  rw [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at hpq
  omega

/-- The inversions of `σ s_i` other than `(i, i+1)` correspond to those of `σ` under `(p, q) ↦
`(s_i p, s_i q)` (an involution preserving the order of such pairs). -/
private theorem ms_card_erase_inversions_mul_adjSwap (σ : Perm (Ev n)) (i : Pos n) :
    ((inversions (σ * adjSwap i)).erase (i.castSucc, i.succ)).card =
      ((inversions σ).erase (i.castSucc, i.succ)).card := by
  apply Finset.card_nbij' (fun p : Ev n × Ev n => (adjSwap i p.1, adjSwap i p.2))
    (fun p : Ev n × Ev n => (adjSwap i p.1, adjSwap i p.2))
  · rintro ⟨p, q⟩ hpq
    simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff,
      ms_mem_inversions_iff, Perm.mul_apply] at hpq ⊢
    exact ⟨⟨ms_adjSwap_lt_adjSwap hpq.1.1 hpq.2, hpq.1.2⟩, ms_adjSwap_pair_ne hpq.1.1⟩
  · rintro ⟨p, q⟩ hpq
    simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff,
      ms_mem_inversions_iff, Perm.mul_apply] at hpq ⊢
    refine ⟨⟨ms_adjSwap_lt_adjSwap hpq.1.1 hpq.2, ?_⟩, ms_adjSwap_pair_ne hpq.1.1⟩
    simpa [adjSwap, Equiv.swap_apply_self] using hpq.1.2
  · rintro ⟨p, q⟩ _
    simp [adjSwap, Equiv.swap_apply_self]
  · rintro ⟨p, q⟩ _
    simp [adjSwap, Equiv.swap_apply_self]

/-- (C1, length, the descent case) if `σ (i+1) < σ i` then `ℓ(σ s_i) + 1 = ℓ(σ)`: the pair `(i, i+1)`
is removed from the inversion set. -/
private theorem ms_invLength_mul_adjSwap_of_lt (σ : Perm (Ev n)) (i : Pos n)
    (h : σ i.succ < σ i.castSucc) : invLength (σ * adjSwap i) + 1 = invLength σ := by
  have hmem : (i.castSucc, i.succ) ∈ inversions σ := (ms_adj_mem_inversions_iff σ i).2 h
  have hnot : (i.castSucc, i.succ) ∉ inversions (σ * adjSwap i) := by
    rw [ms_adj_mem_inversions_iff, Perm.mul_apply, Perm.mul_apply, adjSwap,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact not_lt.mpr h.le
  unfold invLength
  rw [← Finset.card_erase_add_one hmem, ← ms_card_erase_inversions_mul_adjSwap,
    Finset.erase_eq_of_notMem hnot]

/-- (C1, length, the ascent case) if `σ i < σ (i+1)` then `ℓ(σ s_i) = ℓ(σ) + 1`: the pair `(i, i+1)`
is added to the inversion set. -/
private theorem ms_invLength_mul_adjSwap_of_gt (σ : Perm (Ev n)) (i : Pos n)
    (h : σ i.castSucc < σ i.succ) : invLength (σ * adjSwap i) = invLength σ + 1 := by
  have hnot : (i.castSucc, i.succ) ∉ inversions σ := by
    rw [ms_adj_mem_inversions_iff]
    exact not_lt.mpr h.le
  have hmem : (i.castSucc, i.succ) ∈ inversions (σ * adjSwap i) := by
    rw [ms_adj_mem_inversions_iff, Perm.mul_apply, Perm.mul_apply, adjSwap,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact h
  unfold invLength
  rw [← Finset.card_erase_add_one hmem, ms_card_erase_inversions_mul_adjSwap,
    Finset.erase_eq_of_notMem hnot]

/-- `ℓ(σ⁻¹) = ℓ(σ)`: `(p, q) ↦ (σ⁻¹ q, σ⁻¹ p)` and `(p, q) ↦ (σ q, σ p)` are inverse bijections
`Inv(σ⁻¹) → Inv(σ)`. -/
private theorem ms_invLength_inv (σ : Perm (Ev n)) : invLength σ⁻¹ = invLength σ := by
  unfold invLength
  apply Finset.card_nbij' (fun p : Ev n × Ev n => (σ⁻¹ p.2, σ⁻¹ p.1))
    (fun p : Ev n × Ev n => (σ p.2, σ p.1))
  · rintro ⟨p, q⟩ hpq
    simp only [Finset.mem_coe, ms_mem_inversions_iff, Perm.inv_def, Equiv.apply_symm_apply] at hpq ⊢
    exact ⟨hpq.2, hpq.1⟩
  · rintro ⟨p, q⟩ hpq
    simp only [Finset.mem_coe, ms_mem_inversions_iff, Perm.inv_def, Equiv.symm_apply_apply] at hpq ⊢
    exact ⟨hpq.2, hpq.1⟩
  · rintro ⟨p, q⟩ _
    simp
  · rintro ⟨p, q⟩ _
    simp

private theorem ms_adjSwap_inv (i : Pos n) : (adjSwap i)⁻¹ = adjSwap i := rfl

/-- (C1, length) `ℓ(σ s_i) = ℓ(σ) ± 1`: `Inv(σ s_i)` is `Inv(σ)` with the pair of positions
`(i, i+1)` added if `σ i < σ (i+1)` and removed otherwise, the other pairs corresponding under
`s_i` (node step P1, first clause). -/
theorem invLength_mul_adjSwap (σ : Perm (Ev n)) (i : Pos n) :
    invLength (σ * adjSwap i) = invLength σ + 1 ∨ invLength (σ * adjSwap i) + 1 = invLength σ := by
  rcases lt_or_gt_of_ne (σ.injective.ne (Fin.castSucc_lt_succ (i := i)).ne) with h | h
  · exact Or.inl (ms_invLength_mul_adjSwap_of_gt σ i h)
  · exact Or.inr (ms_invLength_mul_adjSwap_of_lt σ i h)

/-- (C1, length, left version) `ℓ(s_i σ) = ℓ(σ) ± 1`: `Inv(s_i σ)` is `Inv(σ)` with the pair of
positions `(σ⁻¹ i, σ⁻¹ (i+1))` (sorted) added or removed. -/
theorem invLength_adjSwap_mul (σ : Perm (Ev n)) (i : Pos n) :
    invLength (adjSwap i * σ) = invLength σ + 1 ∨ invLength (adjSwap i * σ) + 1 = invLength σ := by
  have h := invLength_mul_adjSwap σ⁻¹ i
  rwa [← ms_invLength_inv (adjSwap i * σ), ← ms_invLength_inv σ, mul_inv_rev, ms_adjSwap_inv]

/-- `ℓ(σ⁻¹) = ℓ(σ)`: `(a, b) ↦ (σ b, σ a)` is a bijection `Inv(σ) → Inv(σ⁻¹)`. -/
theorem invLength_inv (σ : Perm (Ev n)) : invLength σ⁻¹ = invLength σ := by
  exact ms_invLength_inv σ

/-- `ℓ(π(w)) ≤ |w|`: induction on `w` with `invLength_adjSwap_mul`, from `ℓ(1) = 0`. -/
theorem invLength_wordProd_le (w : List (Pos n)) : invLength (wordProd w) ≤ w.length := by
  induction w with
  | nil =>
    simp only [wordProd_nil, List.length_nil, invLength, nonpos_iff_eq_zero, Finset.card_eq_zero]
    exact Finset.filter_eq_empty_iff.mpr fun p _ h => lt_asymm h.1 (by simpa using h.2)
  | cons i w ih =>
    rcases invLength_adjSwap_mul (wordProd w) i with h | h <;>
      simp only [wordProd_cons, List.length_cons] <;> omega

/-! #### Helpers of hand MF for (C1): sorted pairs, the toggle of one adjacent swap, parity -/

private theorem mf_mem_inversions (σ : Perm (Ev n)) (p : Ev n × Ev n) :
    p ∈ inversions σ ↔ p.1 < p.2 ∧ σ p.2 < σ p.1 := by
  unfold inversions
  rw [Finset.mem_filter]
  simp

private theorem mf_sortPair_comm (a b : Ev n) : sortPair a b = sortPair b a := by
  unfold sortPair
  rcases lt_trichotomy a b with h | rfl | h
  · simp [le_of_lt h, not_le.mpr h]
  · simp
  · simp [le_of_lt h, not_le.mpr h]

private theorem mf_sortPair_map (f : Perm (Ev n)) (a b : Ev n) :
    sortPair (f (sortPair a b).1) (f (sortPair a b).2) = sortPair (f a) (f b) := by
  by_cases h : a ≤ b
  · have e : sortPair a b = (a, b) := by simp [sortPair, h]
    rw [e]
  · have e : sortPair a b = (b, a) := by simp [sortPair, h]
    rw [e]
    exact mf_sortPair_comm _ _

private theorem mf_swap_sortPair (a b : Ev n) :
    swap (sortPair a b).1 (sortPair a b).2 = swap a b := by
  by_cases h : a ≤ b
  · have e : sortPair a b = (a, b) := by simp [sortPair, h]
    rw [e]
  · have e : sortPair a b = (b, a) := by simp [sortPair, h]
    rw [e]
    exact swap_comm _ _

private theorem mf_sortPair_fst_lt_snd {a b : Ev n} (h : a ≠ b) :
    (sortPair a b).1 < (sortPair a b).2 := by
  unfold sortPair
  split_ifs with hab
  · exact lt_of_le_of_ne hab h
  · exact not_le.mp hab

private theorem mf_eq_sortPair_iff {x y a b : Ev n} (hxy : x < y) :
    (x, y) = sortPair a b ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  unfold sortPair
  split_ifs with hab
  · simp only [Prod.mk.injEq]
    constructor
    · exact Or.inl
    · rintro (h | ⟨rfl, rfl⟩)
      · exact h
      · exact absurd hab (not_le.mpr hxy)
  · simp only [Prod.mk.injEq]
    constructor
    · exact Or.inr
    · rintro (⟨rfl, rfl⟩ | h)
      · exact absurd hxy.le hab
      · exact h

/-- The swap of two adjacent values `c`, `d = c + 1` reverses the order of `a`, `b` iff
`{a, b} = {c, d}`. -/
private theorem mf_swap_lt_iff {c d a b : Ev n} (hcd : d.val = c.val + 1) :
    swap c d b < swap c d a ↔ (b < a ↔ ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))) := by
  simp only [swap_apply_def, Fin.lt_def, Fin.ext_iff] at *
  split_ifs <;> omega

/-- The toggle (C1): `Inv(s_i τ)` is `Inv(τ)` with the pair of positions `sortPair (τ⁻¹ i) (τ⁻¹ (i+1))`
added or removed. -/
private theorem mf_mem_inversions_adjSwap_mul (τ : Perm (Ev n)) (i : Pos n) (p : Ev n × Ev n) :
    p ∈ inversions (adjSwap i * τ) ↔
      (p ∈ inversions τ ↔ p ≠ sortPair (τ⁻¹ i.castSucc) (τ⁻¹ i.succ)) := by
  obtain ⟨x, y⟩ := p
  have hcd : (i.succ : Ev n).val = (i.castSucc : Ev n).val + 1 := by simp
  have hne : τ⁻¹ i.castSucc ≠ τ⁻¹ i.succ := fun h =>
    (Fin.castSucc_lt_succ (i := i)).ne (τ⁻¹.injective h)
  simp only [mf_mem_inversions, Perm.mul_apply, adjSwap, ne_eq]
  by_cases hxy : x < y
  · have key := mf_swap_lt_iff (a := τ x) (b := τ y) hcd
    rw [mf_eq_sortPair_iff hxy]
    simp only [Perm.eq_inv_iff_eq, hxy, true_and]
    exact key
  · constructor
    · rintro ⟨h, -⟩
      exact absurd h hxy
    · intro h
      have h' : (x, y) = sortPair (τ⁻¹ i.castSucc) (τ⁻¹ i.succ) := by
        by_contra hne'
        exact hxy (h.mpr hne').1
      have := mf_sortPair_fst_lt_snd hne
      rw [← h'] at this
      exact absurd this hxy

private theorem mf_inversions_one (p : Ev n × Ev n) : p ∉ inversions (1 : Perm (Ev n)) := by
  rw [mf_mem_inversions]
  simp only [Perm.one_apply]
  exact fun h => lt_asymm h.1 h.2

private theorem mf_length_exchangedFrom (ℓ : Perm (Ev n)) (w : List (Pos n)) :
    (exchangedFrom ℓ w).length = w.length := by
  induction w generalizing ℓ with
  | nil => rfl
  | cons j w ih => simp [exchangedFrom, ih]

private theorem mf_exchangedFrom_mul (τ μ : Perm (Ev n)) (w : List (Pos n)) :
    exchangedFrom (τ * μ) w = (exchangedFrom μ w).map fun p => sortPair (τ p.1) (τ p.2) := by
  induction w generalizing μ with
  | nil => rfl
  | cons j w ih =>
    rw [exchangedFrom, exchangedFrom, List.map_cons, mul_assoc, ih, Perm.mul_apply, Perm.mul_apply,
      mf_sortPair_map]

/-- (C1) relative to an arrangement: `p` is exchanged an odd number of times along `w` from `ℓ`
iff its order in `ℓ * wordProd w` differs from its order in `ℓ`. -/
private theorem mf_count_exchangedFrom_odd (ℓ : Perm (Ev n)) (w : List (Pos n)) (p : Ev n × Ev n) :
    (exchangedFrom ℓ w).count p % 2 = 1 ↔
      (p ∈ inversions (ℓ * wordProd w)⁻¹ ↔ p ∉ inversions ℓ⁻¹) := by
  induction w generalizing ℓ with
  | nil => simp [exchangedFrom]
  | cons j w ih =>
    rw [exchangedFrom, List.count_cons, wordProd_cons, ← mul_assoc]
    have ht := mf_mem_inversions_adjSwap_mul ℓ⁻¹ j p
    rw [inv_inv] at ht
    have hinv : (ℓ * adjSwap j)⁻¹ = adjSwap j * ℓ⁻¹ := by
      rw [mul_inv_rev, adjSwap, swap_inv]
    have ih' := ih (ℓ * adjSwap j)
    rw [hinv, ht] at ih'
    by_cases hq : sortPair (ℓ j.castSucc) (ℓ j.succ) = p
    · rw [ite_eq_left (beq_iff_eq.mpr hq)]
      have h1 : ∀ c : ℕ, (c + 1) % 2 = 1 ↔ ¬ c % 2 = 1 := by intro c; omega
      rw [h1, ih']
      subst hq
      simp only [ne_eq, not_true_eq_false, iff_false]
      tauto
    · rw [ite_eq_right (by simpa using hq), Nat.add_zero, ih']
      have hne : p ≠ sortPair (ℓ j.castSucc) (ℓ j.succ) := fun h => hq h.symm
      simp only [ne_eq, hne, not_false_eq_true, iff_true]

/-- The exchanged pairs from an arrangement `ℓ` are the images under `ℓ` of those from the identity
arrangement (the objects at positions `a, b` of `ℓ` are `ℓ a, ℓ b`): by induction on `w`, since
`(ℓ * adjSwap i) x = ℓ (adjSwap i x)`. -/
theorem exchangedFrom_eq_map (ℓ : Perm (Ev n)) (w : List (Pos n)) :
    exchangedFrom ℓ w = (exchanged w).map fun p => sortPair (ℓ p.1) (ℓ p.2) := by
  rw [exchanged, ← mf_exchangedFrom_mul, mul_one]

/-- (C1, exchanged pairs) a pair of objects is exchanged an odd number of times along `w` iff the
word reverses it: `(exchanged w).count p` is odd iff `p ∈ inversions (wordProd w)⁻¹` (node step
P1: each exchange of a pair flips its order in the arrangement and nothing else does, so a pair
exchanged an even number of times ends in its original order; the objects `x < y` are reversed by
`σ = wordProd w` iff `σ⁻¹ y < σ⁻¹ x`. By induction on `w` through `exchangedFrom_eq_map`: the map
`p ↦ sortPair (s_i p.1) (s_i p.2)` is a bijection of sorted pairs carrying `inversions (wordProd w)⁻¹`
onto `inversions (wordProd (i :: w))⁻¹` with the pair `(i, i+1)` toggled). -/
theorem count_exchanged_odd_iff (w : List (Pos n)) (p : Ev n × Ev n) :
    (exchanged w).count p % 2 = 1 ↔ p ∈ inversions (wordProd w)⁻¹ := by
  rw [exchanged, mf_count_exchangedFrom_odd, one_mul, inv_one]
  simp only [mf_inversions_one, not_false_eq_true, iff_true]

/-! #### Helpers of hand MF for the reduced words: subsets, splitting a word at an exchanged pair,
deleting a letter, shortening a non-reduced word -/

private theorem mf_inversions_subset_toFinset (w : List (Pos n)) :
    inversions (wordProd w)⁻¹ ⊆ (exchanged w).toFinset := by
  intro p hp
  rw [List.mem_toFinset, ← List.count_pos_iff]
  have := (count_exchanged_odd_iff w p).mpr hp
  omega

private theorem mf_toFinset_subset_inversions {w : List (Pos n)} (hnd : (exchanged w).Nodup) :
    (exchanged w).toFinset ⊆ inversions (wordProd w)⁻¹ := by
  intro p hp
  rw [List.mem_toFinset] at hp
  rw [← count_exchanged_odd_iff, List.count_eq_one_of_mem hnd hp]

/-- (C1, reduced words) a word is reduced iff no pair of objects is exchanged twice: `|w| =
|exchanged w| ≥ |{pairs of odd multiplicity}| = |Inv(π(w)⁻¹)| = ℓ(π(w))` by
`count_exchanged_odd_iff` and `invLength_inv`, with equality iff every pair occurs at most once
(node step P1, last clause). -/
theorem isReducedWord_iff_nodup_exchanged (w : List (Pos n)) :
    IsReducedWord w ↔ (exchanged w).Nodup := by
  have hlen : (exchanged w).length = w.length := mf_length_exchangedFrom 1 w
  have hinv : invLength (wordProd w) = (inversions (wordProd w)⁻¹).card :=
    (invLength_inv (wordProd w)).symm
  have hsub := Finset.card_le_card (mf_inversions_subset_toFinset w)
  have hle := List.toFinset_card_le (exchanged w)
  constructor
  · intro hw
    have hcard : (exchanged w).toFinset.card = (exchanged w).length := by
      unfold IsReducedWord at hw
      omega
    exact Multiset.coe_nodup.mp (Multiset.toFinset_card_eq_card_iff_nodup.mp
      (by rw [Multiset.coe_card]; exact hcard))
  · intro hnd
    have heq : (exchanged w).toFinset = inversions (wordProd w)⁻¹ :=
      Finset.Subset.antisymm (mf_toFinset_subset_inversions hnd) (mf_inversions_subset_toFinset w)
    unfold IsReducedWord
    rw [hinv, ← heq, List.toFinset_card_of_nodup hnd, hlen]

/-- (C1, reduced words) the pairs exchanged along a reduced word are exactly the inversions of
`π(w)⁻¹`, each once: `count_exchanged_odd_iff` with `isReducedWord_iff_nodup_exchanged`. -/
theorem IsReducedWord.toFinset_exchanged {w : List (Pos n)} (hw : IsReducedWord w) :
    (exchanged w).toFinset = inversions (wordProd w)⁻¹ := by
  exact Finset.Subset.antisymm
    (mf_toFinset_subset_inversions ((isReducedWord_iff_nodup_exchanged w).mp hw))
    (mf_inversions_subset_toFinset w)

/-- A pair exchanged along `w` from `ℓ` is exchanged by some letter `j` of `w = u ++ j :: v`, the
objects at positions `j`, `j+1` of the arrangement `ℓ * wordProd u` reached after `u`. -/
private theorem mf_mem_exchangedFrom {ℓ : Perm (Ev n)} {w : List (Pos n)} {p : Ev n × Ev n}
    (hp : p ∈ exchangedFrom ℓ w) :
    ∃ u j v, w = u ++ j :: v ∧
      p = sortPair ((ℓ * wordProd u) j.castSucc) ((ℓ * wordProd u) j.succ) := by
  induction w generalizing ℓ with
  | nil => simp [exchangedFrom] at hp
  | cons j w ih =>
    rw [exchangedFrom, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨[], j, w, rfl, by simp⟩
    · obtain ⟨u, j', v, rfl, hp'⟩ := ih hp
      exact ⟨j :: u, j', v, rfl, by rw [hp', wordProd_cons, mul_assoc]⟩

/-- Deleting the letter `j` of `u ++ j :: v` multiplies the product on the left by the swap of the
two objects that letter exchanged (node step P2: the later letters are conjugated). -/
private theorem mf_wordProd_delete (ℓ : Perm (Ev n)) (u : List (Pos n)) (j : Pos n)
    (v : List (Pos n)) :
    ℓ * wordProd (u ++ v) =
      swap ((ℓ * wordProd u) j.castSucc) ((ℓ * wordProd u) j.succ) * (ℓ * wordProd (u ++ j :: v)) := by
  rw [wordProd_append, wordProd_append, wordProd_cons]
  have h : ℓ * wordProd u * adjSwap j =
      swap ((ℓ * wordProd u) j.castSucc) ((ℓ * wordProd u) j.succ) * (ℓ * wordProd u) :=
    mul_swap_eq_swap_mul _ _ _
  have e : ℓ * (wordProd u * (adjSwap j * wordProd v)) = (ℓ * wordProd u * adjSwap j) * wordProd v := by
    simp only [mul_assoc]
  rw [e, h]
  simp only [mul_assoc]
  rw [swap_mul_self_mul]

/-- A word along which some pair is exchanged twice has a word of the same product two letters
shorter (Tits' deletion, node step P4). -/
private theorem mf_shorten (ℓ : Perm (Ev n)) (w : List (Pos n))
    (hw : ¬ (exchangedFrom ℓ w).Nodup) :
    ∃ w' : List (Pos n), w'.length + 2 = w.length ∧ wordProd w' = wordProd w := by
  induction w generalizing ℓ with
  | nil => exact absurd List.nodup_nil hw
  | cons j w ih =>
    rw [exchangedFrom, List.nodup_cons, not_and_or, not_not] at hw
    rcases hw with hq | hw
    · obtain ⟨u, j', v, rfl, hq'⟩ := mf_mem_exchangedFrom hq
      refine ⟨u ++ v, by simp only [List.length_append, List.length_cons]; omega, ?_⟩
      have hd := mf_wordProd_delete (ℓ * adjSwap j) u j' v
      rw [← mf_swap_sortPair, ← hq', mf_swap_sortPair] at hd
      have hm : ℓ * adjSwap j = swap (ℓ j.castSucc) (ℓ j.succ) * ℓ := mul_swap_eq_swap_mul ℓ _ _
      rw [hm] at hd
      simp only [mul_assoc] at hd
      rw [swap_mul_self_mul] at hd
      apply mul_left_cancel (a := ℓ)
      rw [wordProd_cons, ← mul_assoc, hm, mul_assoc, ← hd, swap_mul_self_mul]
    · obtain ⟨w', hl, hp⟩ := ih (ℓ * adjSwap j) hw
      exact ⟨j :: w', by simp only [List.length_cons]; omega, by rw [wordProd_cons, wordProd_cons, hp]⟩

private theorem mf_exists_isReducedWord_of_length (m : ℕ) :
    ∀ w : List (Pos n), w.length = m →
      ∃ w' : List (Pos n), IsReducedWord w' ∧ wordProd w' = wordProd w := by
  refine Nat.strong_induction_on m ?_
  intro m ih w hw
  by_cases hnd : (exchanged w).Nodup
  · exact ⟨w, (isReducedWord_iff_nodup_exchanged w).mpr hnd, rfl⟩
  · obtain ⟨w'', hl, hp⟩ := mf_shorten 1 w hnd
    obtain ⟨w', hr, hp'⟩ := ih w''.length (by omega) w'' rfl
    exact ⟨w', hr, hp'.trans hp⟩

/-- Every permutation of `Ev n` has a word (`Equiv.Perm.mclosure_swap_castSucc_succ`). -/
private theorem mf_exists_word (σ : Perm (Ev n)) : ∃ w : List (Pos n), wordProd w = σ := by
  have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin n => swap (Fin.castSucc i) i.succ) := by
    rw [Perm.mclosure_swap_castSucc_succ]
    exact Submonoid.mem_top σ
  refine Submonoid.closure_induction (motive := fun x _ => ∃ w : List (Pos n), wordProd w = x)
    ?_ ?_ ?_ hσ
  · rintro x ⟨i, rfl⟩
    exact ⟨[i], by simp [wordProd, adjSwap]⟩
  · exact ⟨[], rfl⟩
  · rintro x y _ _ ⟨w, rfl⟩ ⟨w', rfl⟩
    exact ⟨w ++ w', wordProd_append w w'⟩

/-- Every permutation has a reduced word: insertion sort writes `σ` as a product of exactly `ℓ(σ)`
adjacent transpositions, one per inversion (or: `Equiv.Perm.mclosure_swap_castSucc_succ` gives a
word, and a shortest word of `σ` is reduced by `invLength_wordProd_le` and the exchange condition
`exchange_right`, which shortens a non-reduced word). -/
theorem exists_isReducedWord (σ : Perm (Ev n)) :
    ∃ w : List (Pos n), IsReducedWord w ∧ wordProd w = σ := by
  obtain ⟨w, rfl⟩ := mf_exists_word σ
  exact mf_exists_isReducedWord_of_length w.length w rfl

/-! ### (C4) The exchange condition -/

/-! #### Helpers of hand MF for the exchange condition -/

/-- If the objects `i`, `i+1` are reversed by `σ` then `s_i` is a left descent of `σ`: deleting from
a reduced word of `σ` the letter that exchanges them gives a word of `s_i σ` one letter shorter. -/
private theorem mf_invLength_adjSwap_mul_lt (σ : Perm (Ev n)) (i : Pos n)
    (h : (i.castSucc, i.succ) ∈ inversions σ⁻¹) : invLength (adjSwap i * σ) < invLength σ := by
  obtain ⟨w, hw, rfl⟩ := exists_isReducedWord σ
  rw [← hw.toFinset_exchanged, List.mem_toFinset] at h
  obtain ⟨u, j, v, rfl, hp⟩ := mf_mem_exchangedFrom h
  have hd := mf_wordProd_delete 1 u j v
  simp only [one_mul] at hd hp
  rw [← mf_swap_sortPair, ← hp] at hd
  dsimp only at hd
  have hd' : wordProd (u ++ v) = adjSwap i * wordProd (u ++ j :: v) := hd
  have hle := invLength_wordProd_le (u ++ v)
  rw [hd'] at hle
  unfold IsReducedWord at hw
  simp only [List.length_append, List.length_cons] at hw hle
  omega

/-- The converse: a left descent reverses the objects `i`, `i+1` (else `s_i` would be a left descent
of `s_i σ`, by `mf_invLength_adjSwap_mul_lt`, against `ℓ(s_i σ) < ℓ(σ)`). -/
private theorem mf_mem_inversions_inv_of_lt {σ : Perm (Ev n)} {i : Pos n}
    (hi : invLength (adjSwap i * σ) < invLength σ) : (i.castSucc, i.succ) ∈ inversions σ⁻¹ := by
  by_contra h
  have h' : (i.castSucc, i.succ) ∈ inversions (adjSwap i * σ)⁻¹ := by
    simp only [mf_mem_inversions, mul_inv_rev, Perm.mul_apply, adjSwap, swap_inv, swap_apply_left,
      swap_apply_right, not_and] at h ⊢
    have h2 := h (Fin.castSucc_lt_succ (i := i))
    refine ⟨Fin.castSucc_lt_succ (i := i), lt_of_le_of_ne (not_lt.mp h2) fun e => ?_⟩
    exact (Fin.castSucc_lt_succ (i := i)).ne (σ⁻¹.injective e)
  have := mf_invLength_adjSwap_mul_lt (adjSwap i * σ) i h'
  rw [adjSwap, swap_mul_self_mul] at this
  exact lt_asymm hi this

/-- The exchange condition with the deleted letter exhibited as a split `w = u ++ j :: v`. -/
private theorem mf_exchange_left_split {w : List (Pos n)} (hw : IsReducedWord w) (i : Pos n)
    (hi : invLength (adjSwap i * wordProd w) < invLength (wordProd w)) :
    ∃ u j v, w = u ++ j :: v ∧ IsReducedWord (u ++ v) ∧
      wordProd (u ++ v) = adjSwap i * wordProd w := by
  have hmem := mf_mem_inversions_inv_of_lt hi
  rw [← hw.toFinset_exchanged, List.mem_toFinset] at hmem
  obtain ⟨u, j, v, hwuv, hp⟩ := mf_mem_exchangedFrom hmem
  subst hwuv
  have hd := mf_wordProd_delete 1 u j v
  simp only [one_mul] at hd hp
  rw [← mf_swap_sortPair, ← hp] at hd
  dsimp only at hd
  have hd' : wordProd (u ++ v) = adjSwap i * wordProd (u ++ j :: v) := hd
  refine ⟨u, j, v, rfl, ?_, hd'⟩
  unfold IsReducedWord at hw ⊢
  rw [hd']
  simp only [List.length_append, List.length_cons] at hw ⊢
  rcases invLength_adjSwap_mul (wordProd (u ++ j :: v)) i with h1 | h1 <;> omega

/-- (C4, exchange condition, left) if `s_i` is a left descent of `π(w)`, `ℓ(s_i π(w)) < ℓ(π(w))`, and
`w` is reduced, then deleting one letter of `w` gives a reduced word of `s_i π(w)` (node step P2: the
objects at positions `i`, `i+1` of the final arrangement are reversed by `w`, so some letter of `w`
exchanges exactly that pair of objects, the first time; removing it leaves the letters before it
unchanged and conjugates the later ones by the swap of two adjacent values, so the shortened word
has product `s_i π(w)` and length `ℓ(π(w)) − 1`, hence is reduced). -/
theorem exchange_left {w : List (Pos n)} (hw : IsReducedWord w) (i : Pos n)
    (hi : invLength (adjSwap i * wordProd w) < invLength (wordProd w)) :
    ∃ k, k < w.length ∧ IsReducedWord (w.eraseIdx k) ∧
      wordProd (w.eraseIdx k) = adjSwap i * wordProd w := by
  obtain ⟨u, j, v, rfl, hr, hp⟩ := mf_exchange_left_split hw i hi
  have he : (u ++ j :: v).eraseIdx u.length = u ++ v := by
    rw [List.eraseIdx_append_of_length_le le_rfl, Nat.sub_self, List.eraseIdx_cons_zero]
  refine ⟨u.length, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons]
    omega
  · rw [he]
    exact hr
  · rw [he]
    exact hp

/-- (C4, equivalent form) if `s_i` is a left descent of `π(w)` then `π(w)` has a reduced word
beginning with `i`: `i :: w.eraseIdx k` for the `k` of `exchange_left`. -/
theorem exists_isReducedWord_cons {w : List (Pos n)} (hw : IsReducedWord w) (i : Pos n)
    (hi : invLength (adjSwap i * wordProd w) < invLength (wordProd w)) :
    ∃ w' : List (Pos n), IsReducedWord (i :: w') ∧ wordProd (i :: w') = wordProd w := by
  obtain ⟨k, -, hr, hp⟩ := exchange_left hw i hi
  have hprod : wordProd (i :: w.eraseIdx k) = wordProd w := by
    rw [wordProd_cons, hp, adjSwap, swap_mul_self_mul]
  refine ⟨w.eraseIdx k, ?_, hprod⟩
  unfold IsReducedWord at hr ⊢
  rw [hprod, List.length_cons, hr, hp]
  rcases invLength_adjSwap_mul (wordProd w) i with h1 | h1 <;> omega

private theorem mf_wordProd_reverse (w : List (Pos n)) : wordProd w.reverse = (wordProd w)⁻¹ := by
  induction w with
  | nil => simp
  | cons j w ih =>
    rw [wordProd_cons j w, mul_inv_rev, List.reverse_cons, wordProd_append, ih, wordProd_cons j [],
      wordProd_nil, mul_one, adjSwap, swap_inv]

private theorem mf_isReducedWord_reverse {w : List (Pos n)} (hw : IsReducedWord w) :
    IsReducedWord w.reverse := by
  unfold IsReducedWord at hw ⊢
  rw [List.length_reverse, mf_wordProd_reverse, invLength_inv, hw]

/-- (C4, exchange condition, right) if `s_i` is a right descent of `π(w)` and `w` is reduced, then
deleting one letter of `w` gives a reduced word of `π(w) s_i` (the left version for the reversed
word: `wordProd w.reverse = (wordProd w)⁻¹` since each `adjSwap i` is an involution, and
`invLength_inv`). -/
theorem exchange_right {w : List (Pos n)} (hw : IsReducedWord w) (i : Pos n)
    (hi : invLength (wordProd w * adjSwap i) < invLength (wordProd w)) :
    ∃ k, k < w.length ∧ IsReducedWord (w.eraseIdx k) ∧
      wordProd (w.eraseIdx k) = wordProd w * adjSwap i := by
  have hi' : invLength (adjSwap i * wordProd w.reverse) < invLength (wordProd w.reverse) := by
    have e : adjSwap i * (wordProd w)⁻¹ = (wordProd w * adjSwap i)⁻¹ := by
      rw [mul_inv_rev, adjSwap, swap_inv]
    rw [mf_wordProd_reverse, e, invLength_inv, invLength_inv]
    exact hi
  obtain ⟨u, j, v, huv, hr, hp⟩ := mf_exchange_left_split (mf_isReducedWord_reverse hw) i hi'
  have hw' : w = v.reverse ++ j :: u.reverse := by
    rw [← List.reverse_reverse w, huv, List.reverse_append, List.reverse_cons, List.append_assoc,
      List.singleton_append]
  subst hw'
  have he : (v.reverse ++ j :: u.reverse).eraseIdx v.reverse.length = v.reverse ++ u.reverse := by
    rw [List.eraseIdx_append_of_length_le le_rfl, Nat.sub_self, List.eraseIdx_cons_zero]
  have hrev : v.reverse ++ u.reverse = (u ++ v).reverse := List.reverse_append.symm
  refine ⟨v.reverse.length, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons]
    omega
  · rw [he, hrev]
    exact mf_isReducedWord_reverse hr
  · rw [he, hrev, mf_wordProd_reverse, hp, mul_inv_rev, mf_wordProd_reverse, inv_inv, adjSwap,
      swap_inv]

/-- (C4, equivalent form, right) if `s_i` is a right descent of `π(w)` then `π(w)` has a reduced
word ending with `i`. -/
theorem exists_isReducedWord_concat {w : List (Pos n)} (hw : IsReducedWord w) (i : Pos n)
    (hi : invLength (wordProd w * adjSwap i) < invLength (wordProd w)) :
    ∃ w' : List (Pos n), IsReducedWord (w' ++ [i]) ∧ wordProd (w' ++ [i]) = wordProd w := by
  obtain ⟨k, -, hr, hp⟩ := exchange_right hw i hi
  have hprod : wordProd (w.eraseIdx k ++ [i]) = wordProd w := by
    rw [wordProd_append, hp, wordProd_cons, wordProd_nil, mul_one, adjSwap, mul_swap_mul_self]
  refine ⟨w.eraseIdx k, ?_, hprod⟩
  unfold IsReducedWord at hr ⊢
  rw [hprod, List.length_append, List.length_singleton, hr, hp]
  rcases invLength_mul_adjSwap (wordProd w) i with h1 | h1 <;> omega

/-! ### Helpers for (C2) and (C3): the descent criterion and the dihedral argument -/

private theorem ms_adjSwap_castSucc (i : Pos n) : adjSwap i i.castSucc = i.succ :=
  Equiv.swap_apply_left _ _

private theorem ms_adjSwap_succ (i : Pos n) : adjSwap i i.succ = i.castSucc :=
  Equiv.swap_apply_right _ _

private theorem ms_adjSwap_apply_of_ne (i : Pos n) {x : Ev n} (h1 : x.val ≠ i.val)
    (h2 : x.val ≠ i.val + 1) : adjSwap i x = x :=
  Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by rw [Fin.val_castSucc]; exact h1))
    (Fin.ne_of_val_ne (by rw [Fin.val_succ]; exact h2))

private theorem ms_adjSwap_mul_adjSwap_mul (i : Pos n) (σ : Perm (Ev n)) :
    adjSwap i * (adjSwap i * σ) = σ :=
  Equiv.swap_mul_self_mul _ _ _

/-- Cancelling a common first letter. -/
private theorem ms_cons_inj {i : Pos n} {u v : List (Pos n)}
    (h : wordProd (i :: u) = wordProd (i :: v)) : wordProd u = wordProd v := by
  rw [wordProd_cons, wordProd_cons] at h
  exact mul_left_cancel h

private theorem ms_wordProd_eq_of_cons_eq {j : Pos n} {t u : List (Pos n)}
    (h : wordProd (j :: t) = wordProd u) : wordProd t = adjSwap j * wordProd u := by
  rw [← h, wordProd_cons, ms_adjSwap_mul_adjSwap_mul]

/-- The descent criterion on the right: `ℓ(σ s_i) < ℓ(σ)` iff `σ (i+1) < σ i`
(`ms_invLength_mul_adjSwap_of_lt`, `ms_invLength_mul_adjSwap_of_gt`). -/
private theorem ms_invLength_mul_adjSwap_lt_iff (σ : Perm (Ev n)) (i : Pos n) :
    invLength (σ * adjSwap i) < invLength σ ↔ σ i.succ < σ i.castSucc := by
  rcases lt_or_gt_of_ne (σ.injective.ne (Fin.castSucc_lt_succ (i := i)).ne) with h | h
  · have := ms_invLength_mul_adjSwap_of_gt σ i h
    exact ⟨fun h' => by omega, fun h' => absurd h' (not_lt.mpr h.le)⟩
  · have := ms_invLength_mul_adjSwap_of_lt σ i h
    exact ⟨fun _ => h, fun _ => by omega⟩

/-- The descent criterion on the left: `ℓ(s_i σ) < ℓ(σ)` iff the value `i+1` sits at an earlier
position than the value `i`, `σ⁻¹ (i+1) < σ⁻¹ i` (through `invLength_inv`). -/
private theorem ms_invLength_adjSwap_mul_lt_iff (σ : Perm (Ev n)) (i : Pos n) :
    invLength (adjSwap i * σ) < invLength σ ↔ σ⁻¹ i.succ < σ⁻¹ i.castSucc := by
  rw [← invLength_inv (adjSwap i * σ), ← invLength_inv σ, mul_inv_rev, ms_adjSwap_inv,
    ms_invLength_mul_adjSwap_lt_iff]

/-- The tail of a reduced word `i :: u` is reduced, and `s_i` is a left descent of the product
(`invLength_wordProd_le`, `invLength_adjSwap_mul`). -/
private theorem ms_isReducedWord_tail {i : Pos n} {u : List (Pos n)} (h : IsReducedWord (i :: u)) :
    IsReducedWord u ∧ invLength (adjSwap i * wordProd (i :: u)) < invLength (wordProd (i :: u)) := by
  have h1 := invLength_wordProd_le u
  have h2 := invLength_adjSwap_mul (wordProd u) i
  unfold IsReducedWord at h ⊢
  rw [wordProd_cons, List.length_cons] at h
  rw [wordProd_cons, ms_adjSwap_mul_adjSwap_mul]
  exact ⟨by omega, by omega⟩

/-- Two reduced words of one permutation have the same length. -/
private theorem ms_length_eq_of_reduced {w w' : List (Pos n)} (hw : IsReducedWord w)
    (hw' : IsReducedWord w') (h : wordProd w = wordProd w') : w.length = w'.length := by
  unfold IsReducedWord at hw hw'
  rw [hw, hw', h]

/-- A braid relation or commutation carries reduced words to reduced words. -/
private theorem ms_isReducedWord_of_braidStep {w w' : List (Pos n)} (h : BraidStep w w')
    (hw : IsReducedWord w) : IsReducedWord w' := by
  unfold IsReducedWord at hw ⊢
  rw [← h.length_eq, ← h.wordProd_eq]
  exact hw

/-- Braid relations and commutations lift along a common first letter. -/
private theorem ms_reflTransGen_braidStep_cons (i : Pos n) {u v : List (Pos n)}
    (h : Relation.ReflTransGen BraidStep u v) :
    Relation.ReflTransGen BraidStep (i :: u) (i :: v) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    refine ih.tail ?_
    cases hbc with
    | braid u' v' a b hab => exact BraidStep.braid (i :: u') v' a b hab
    | comm u' v' a b hab => exact BraidStep.comm (i :: u') v' a b hab

/-- Matsumoto steps lift along a common first letter. -/
private theorem ms_reflTransGen_matsumotoStep_cons (i : Pos n) {u v : List (Pos n)}
    (h : Relation.ReflTransGen MatsumotoStep u v) :
    Relation.ReflTransGen MatsumotoStep (i :: u) (i :: v) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    refine ih.tail ?_
    cases hbc with
    | braid u' v' a b hab => exact MatsumotoStep.braid (i :: u') v' a b hab
    | comm u' v' a b hab => exact MatsumotoStep.comm (i :: u') v' a b hab
    | delete u' v' a => exact MatsumotoStep.delete (i :: u') v' a

/-- The bookkeeping of the dihedral argument: from reduced words `i :: u` of `π`, `j :: t₂` of
`s_i π` and `i :: t₃` of `s_j s_i π`, the word `i :: j :: i :: t₃` is a reduced word of `π`. -/
private theorem ms_reduced_of_three {i j : Pos n} {u t₂ t₃ : List (Pos n)}
    (hu : IsReducedWord (i :: u)) (ht₂ : IsReducedWord (j :: t₂))
    (ht₂p : wordProd (j :: t₂) = wordProd u) (ht₃ : IsReducedWord (i :: t₃))
    (ht₃p : wordProd (i :: t₃) = wordProd t₂) :
    IsReducedWord (i :: j :: i :: t₃) ∧ wordProd (i :: j :: i :: t₃) = wordProd (i :: u) := by
  have hp : wordProd (i :: j :: i :: t₃) = wordProd (i :: u) := by
    rw [wordProd_cons i (j :: i :: t₃), wordProd_cons j (i :: t₃), ht₃p, ← wordProd_cons, ht₂p,
      ← wordProd_cons]
  have h2 := (ms_isReducedWord_tail ht₂).1
  have h4 := (ms_isReducedWord_tail hu).1
  refine ⟨?_, hp⟩
  unfold IsReducedWord at hu ht₂ ht₃ h2 h4 ⊢
  rw [hp, ← hu]
  rw [ht₂p] at ht₂
  rw [ht₃p] at ht₃
  simp only [List.length_cons] at *
  omega

/-- The far case of the dihedral argument (node step P3): if `i :: u` and `j :: u'` are reduced words
of `π` with `|i − j| ≥ 2`, then `π` has a reduced word beginning with `i, j`: `s_j` stays a left
descent of `s_i π` (the values `j`, `j+1` are not moved by `s_i`), so `exists_isReducedWord_cons`
gives a reduced word `j :: t` of `s_i π`. -/
private theorem ms_exists_reduced_far {i j : Pos n} {u u' : List (Pos n)}
    (hu : IsReducedWord (i :: u)) (hu' : IsReducedWord (j :: u'))
    (hπ : wordProd (i :: u) = wordProd (j :: u')) (hij : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) :
    ∃ t, IsReducedWord (i :: j :: t) ∧ wordProd (i :: j :: t) = wordProd (i :: u) := by
  obtain ⟨hu_red, -⟩ := ms_isReducedWord_tail hu
  obtain ⟨-, hj⟩ := ms_isReducedWord_tail hu'
  rw [← hπ] at hj
  rw [ms_invLength_adjSwap_mul_lt_iff, wordProd_cons, mul_inv_rev, ms_adjSwap_inv, Perm.mul_apply,
    Perm.mul_apply,
    ms_adjSwap_apply_of_ne i (x := j.succ) (by rw [Fin.val_succ]; omega) (by rw [Fin.val_succ]; omega),
    ms_adjSwap_apply_of_ne i (x := j.castSucc) (by rw [Fin.val_castSucc]; omega)
      (by rw [Fin.val_castSucc]; omega)] at hj
  have hj' : invLength (adjSwap j * wordProd u) < invLength (wordProd u) := by
    rwa [ms_invLength_adjSwap_mul_lt_iff]
  obtain ⟨t, ht, htp⟩ := exists_isReducedWord_cons hu_red j hj'
  have hp : wordProd (i :: j :: t) = wordProd (i :: u) := by
    rw [wordProd_cons, htp, wordProd_cons]
  refine ⟨t, ?_, hp⟩
  unfold IsReducedWord at hu hu_red ht ⊢
  rw [hp, ← hu]
  rw [htp] at ht
  simp only [List.length_cons] at *
  omega

/-- The adjacent case of the dihedral argument (node step P3): if `i :: u` and `j :: u'` are reduced
words of `π` with `|i − j| = 1`, then `π` has a reduced word beginning with `i, j, i`. With
`ρ = π⁻¹ s_i = (s_i π)⁻¹` the positions of the values after `s_i`, the two descents say that the
three values `m, m+1, m+2` (`m = min i j`) sit at decreasing positions; then `s_j` is a left descent
of `s_i π` and `s_i` one of `s_j s_i π`, and `exists_isReducedWord_cons` twice gives the word. -/
private theorem ms_exists_reduced_adj {i j : Pos n} {u u' : List (Pos n)}
    (hu : IsReducedWord (i :: u)) (hu' : IsReducedWord (j :: u'))
    (hπ : wordProd (i :: u) = wordProd (j :: u')) (hij : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    ∃ t, IsReducedWord (i :: j :: i :: t) ∧ wordProd (i :: j :: i :: t) = wordProd (i :: u) := by
  obtain ⟨hu_red, hi⟩ := ms_isReducedWord_tail hu
  obtain ⟨-, hj⟩ := ms_isReducedWord_tail hu'
  rw [← hπ] at hj
  rw [ms_invLength_adjSwap_mul_lt_iff, wordProd_cons, mul_inv_rev, ms_adjSwap_inv, Perm.mul_apply,
    Perm.mul_apply] at hi hj
  rw [ms_adjSwap_succ, ms_adjSwap_castSucc] at hi
  rcases hij with h | h
  · -- `j = i + 1`
    have e1 : j.castSucc = i.succ := Fin.ext (by rw [Fin.val_castSucc, Fin.val_succ]; omega)
    rw [e1, ms_adjSwap_succ,
      ms_adjSwap_apply_of_ne i (x := j.succ) (by rw [Fin.val_succ]; omega)
        (by rw [Fin.val_succ]; omega)] at hj
    have hj' : invLength (adjSwap j * wordProd u) < invLength (wordProd u) := by
      rw [ms_invLength_adjSwap_mul_lt_iff, e1]
      exact hj.trans hi
    obtain ⟨t₂, ht₂, ht₂p⟩ := exists_isReducedWord_cons hu_red j hj'
    have hi' : invLength (adjSwap i * wordProd t₂) < invLength (wordProd t₂) := by
      rw [ms_invLength_adjSwap_mul_lt_iff, ms_wordProd_eq_of_cons_eq ht₂p, mul_inv_rev,
        ms_adjSwap_inv, Perm.mul_apply, Perm.mul_apply, ← e1, ms_adjSwap_castSucc,
        ms_adjSwap_apply_of_ne j (x := i.castSucc) (by rw [Fin.val_castSucc]; omega)
          (by rw [Fin.val_castSucc]; omega)]
      exact hj
    obtain ⟨t₃, ht₃, ht₃p⟩ := exists_isReducedWord_cons (ms_isReducedWord_tail ht₂).1 i hi'
    exact ⟨t₃, ms_reduced_of_three hu ht₂ ht₂p ht₃ ht₃p⟩
  · -- `i = j + 1`
    have e1 : i.castSucc = j.succ := Fin.ext (by rw [Fin.val_castSucc, Fin.val_succ]; omega)
    rw [← e1, ms_adjSwap_castSucc,
      ms_adjSwap_apply_of_ne i (x := j.castSucc) (by rw [Fin.val_castSucc]; omega)
        (by rw [Fin.val_castSucc]; omega)] at hj
    have hj' : invLength (adjSwap j * wordProd u) < invLength (wordProd u) := by
      rw [ms_invLength_adjSwap_mul_lt_iff, ← e1]
      exact hi.trans hj
    obtain ⟨t₂, ht₂, ht₂p⟩ := exists_isReducedWord_cons hu_red j hj'
    have hi' : invLength (adjSwap i * wordProd t₂) < invLength (wordProd t₂) := by
      rw [ms_invLength_adjSwap_mul_lt_iff, ms_wordProd_eq_of_cons_eq ht₂p, mul_inv_rev,
        ms_adjSwap_inv, Perm.mul_apply, Perm.mul_apply, e1, ms_adjSwap_succ,
        ms_adjSwap_apply_of_ne j (x := i.succ) (by rw [Fin.val_succ]; omega)
          (by rw [Fin.val_succ]; omega)]
      exact hj
    obtain ⟨t₃, ht₃, ht₃p⟩ := exists_isReducedWord_cons (ms_isReducedWord_tail ht₂).1 i hi'
    exact ⟨t₃, ms_reduced_of_three hu ht₂ ht₂p ht₃ ht₃p⟩

/-! ### (C2) Matsumoto and (C3) Tits -/

/-- **Matsumoto's theorem for the symmetric group** (node `lem_matsumoto_adjacent_transpositions`,
claim (C2); Björner–Brenti Theorem 3.3.1, Matsumoto 1964): any two reduced words `w`, `w'` of the
same permutation of `Ev n = Fin (n+1)` are connected by a finite sequence of braid relations
`(i, i+1, i) ↔ (i+1, i, i+1)` and commutations `(i, j) ↔ (j, i)`, `|i − j| ≥ 2`; every intermediate
word is a reduced word of the same permutation (`reflTransGen_braidStep_invariants`).

**Proof** (node step P3, by induction on `ℓ(π)`, `π = π(w) = π(w')`, then on the words). If `w` is
empty so is `w'`. Otherwise let `i`, `j` be the first letters of `w`, `w'`. Both are left descents of
`π`: `ℓ(s_i π) = |w| − 1` since the tail of `w` is a word of `s_i π` of length `|w| − 1 ≥ ℓ(s_i π)`
(`invLength_wordProd_le`) and `ℓ(s_i π) ≥ ℓ(π) − 1` (`invLength_adjSwap_mul`); so the tails are
reduced words of `s_i π`, `s_j π`. If `i = j`, the tails are reduced words of one permutation and
are connected by induction; prepend `i` to every word of the path (a `BraidStep` inside a word is a
`BraidStep` of the word with `u` lengthened). If `i ≠ j`: let `W = ⟨s_i, s_j⟩`, dihedral of order 4
(`|i − j| ≥ 2`) or 6 (`|i − j| = 1`), with longest element `w₀ = s_i s_j` resp. `s_i s_j s_i`, whose
reduced words are exactly `(i, j)`, `(j, i)` resp. `(i, j, i)`, `(j, i, j)`. Since `s_i` and `s_j`
are both left descents of `π`, `π` has a reduced word beginning with a reduced word of `w₀`
(the standard argument, Björner–Brenti Thm 3.3.1 / Lemma 1.4.x: write `π = u ρ` with `u ∈ W` of
maximal length among those with `ℓ(u ρ) = ℓ(u) + ℓ(ρ)`; if `u ≠ w₀` some `s ∈ {s_i, s_j}` is not
a left descent of `u`, `ℓ(s u) = ℓ(u) + 1`, and `s` is a left descent of `π` — of the one of `s_i`,
`s_j` not yet absorbed — so `ℓ(s u ρ) = ℓ(π) − 1` and, by the exchange condition applied inside
`u ρ`, the deleted letter cannot lie in `u` (else `ℓ(su) < ℓ(u)`), so it lies in `ρ` and
`π = (s u) ρ'` with `ℓ(π) = ℓ(s u) + ℓ(ρ')`, contradicting the maximality of `u`). By induction on
the length of the words of `s_i π` (resp. `s_j π`), `w` is connected to a reduced word of `π`
beginning with the spelling of `w₀` that starts with `i` followed by a reduced word `t` of
`w₀⁻¹ π`, and `w'` to one beginning with the spelling starting with `j` followed by `t'`; the two
spellings differ by one `comm` resp. one `braid`, and `t`, `t'` are connected by induction. All
intermediate words are reduced words of `π`. -/
theorem matsumoto_adjacentTranspositions {w w' : List (Pos n)} (hw : IsReducedWord w)
    (hw' : IsReducedWord w') (h : wordProd w = wordProd w') :
    Relation.ReflTransGen BraidStep w w' := by
  suffices H : ∀ N : ℕ, ∀ w w' : List (Pos n), w.length = N → IsReducedWord w → IsReducedWord w' →
      wordProd w = wordProd w' → Relation.ReflTransGen BraidStep w w' from
    H _ w w' rfl hw hw' h
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
  intro w w' hN hw hw' h
  rcases w with _ | ⟨i, u⟩
  · rcases w' with _ | ⟨j, u'⟩
    · exact Relation.ReflTransGen.refl
    · exfalso
      have h0 := invLength_wordProd_le ([] : List (Pos n))
      unfold IsReducedWord at hw'
      rw [h] at h0
      simp only [List.length_nil, List.length_cons] at h0 hw'
      omega
  · rcases w' with _ | ⟨j, u'⟩
    · exfalso
      have h0 := invLength_wordProd_le ([] : List (Pos n))
      unfold IsReducedWord at hw
      rw [← h] at h0
      simp only [List.length_nil, List.length_cons] at h0 hw
      omega
    · obtain ⟨hu, -⟩ := ms_isReducedWord_tail hw
      obtain ⟨hu', -⟩ := ms_isReducedWord_tail hw'
      have hlen : u.length < N := by
        rw [← hN]
        simp
      have hlen' : u'.length < N := by
        rw [← hN]
        have e : (i :: u).length = (j :: u').length := by
          unfold IsReducedWord at hw hw'
          rw [hw, hw', h]
        simp only [List.length_cons] at e ⊢
        omega
      by_cases hij : i = j
      · subst hij
        exact ms_reflTransGen_braidStep_cons i (ih u.length hlen u u' rfl hu hu' (ms_cons_inj h))
      · have hcases : (i.val + 1 = j.val ∨ j.val + 1 = i.val) ∨
            (i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) := by
          have := Fin.val_ne_of_ne hij
          omega
        rcases hcases with hadj | hfar
        · -- `|i − j| = 1`: through the reduced word `i :: j :: i :: t` of `π` and one braid relation
          obtain ⟨t, ht, htp⟩ := ms_exists_reduced_adj hw hw' h hadj
          have hstep : BraidStep (i :: j :: i :: t) (j :: i :: j :: t) := BraidStep.braid [] t i j hadj
          have ht' : IsReducedWord (j :: i :: j :: t) := ms_isReducedWord_of_braidStep hstep ht
          have h1 : Relation.ReflTransGen BraidStep (i :: u) (i :: j :: i :: t) :=
            ms_reflTransGen_braidStep_cons i (ih u.length hlen u (j :: i :: t) rfl hu
              (ms_isReducedWord_tail ht).1 (ms_cons_inj htp.symm))
          have hq : wordProd (i :: j :: t) = wordProd u' :=
            ms_cons_inj (hstep.wordProd_eq.symm.trans (htp.trans h))
          have hq_red : IsReducedWord (i :: j :: t) := (ms_isReducedWord_tail ht').1
          have hlenq : (i :: j :: t).length < N := by
            rw [ms_length_eq_of_reduced hq_red hu' hq]
            exact hlen'
          have h3 : Relation.ReflTransGen BraidStep (j :: i :: j :: t) (j :: u') :=
            ms_reflTransGen_braidStep_cons j (ih _ hlenq (i :: j :: t) u' rfl hq_red hu' hq)
          exact (h1.tail hstep).trans h3
        · -- `|i − j| ≥ 2`: through the reduced word `i :: j :: t` of `π` and one commutation
          obtain ⟨t, ht, htp⟩ := ms_exists_reduced_far hw hw' h hfar
          have hstep : BraidStep (i :: j :: t) (j :: i :: t) := BraidStep.comm [] t i j hfar
          have ht' : IsReducedWord (j :: i :: t) := ms_isReducedWord_of_braidStep hstep ht
          have h1 : Relation.ReflTransGen BraidStep (i :: u) (i :: j :: t) :=
            ms_reflTransGen_braidStep_cons i (ih u.length hlen u (j :: t) rfl hu
              (ms_isReducedWord_tail ht).1 (ms_cons_inj htp.symm))
          have hq : wordProd (i :: t) = wordProd u' :=
            ms_cons_inj (hstep.wordProd_eq.symm.trans (htp.trans h))
          have hq_red : IsReducedWord (i :: t) := (ms_isReducedWord_tail ht').1
          have hlenq : (i :: t).length < N := by
            rw [ms_length_eq_of_reduced hq_red hu' hq]
            exact hlen'
          have h3 : Relation.ReflTransGen BraidStep (j :: i :: t) (j :: u') :=
            ms_reflTransGen_braidStep_cons j (ih _ hlenq (i :: t) u' rfl hq_red hu' hq)
          exact (h1.tail hstep).trans h3

/-- **Tits' solution of the word problem for the symmetric group** (node
`lem_matsumoto_adjacent_transpositions`, claim (C3); Tits 1969, Björner–Brenti §3.3): every word
is connected to a reduced word of its permutation by a finite sequence of braid relations,
commutations and deletions `(i, i) → ()`, the length never increasing
(`reflTransGen_matsumotoStep_invariants`).

**Proof** (node step P4, by induction on `w` from the left). For `w = i :: v` the induction
hypothesis connects `v` to a reduced word `v'` of `π(v)`, hence `w` to `i :: v'` (the steps lifted
along the first letter). If `i :: v'` is reduced, take `w' = i :: v'`. Otherwise
`ℓ(s_i π(v')) ≠ |v'| + 1 = ℓ(π(v')) + 1`, so by `invLength_adjSwap_mul` `s_i` is a left descent of
`π(v')`, and by `exists_isReducedWord_cons` `π(v')` has a reduced word `i :: t`, connected to `v'` by
`matsumoto_adjacentTranspositions` (`BraidStep.toMatsumotoStep`); so `w` is connected to `i :: i :: t`,
and one `delete` gives `t`, a reduced word (the tail of a reduced word) with product
`s_i π(v') = π(w)` (`MatsumotoStep.wordProd_eq`).
Proof route changed by G3 hand MS, 2026-11-13T21:21:16Z (was the prefix/concat argument). -/
theorem tits_adjacentTranspositions (w : List (Pos n)) :
    ∃ w' : List (Pos n), IsReducedWord w' ∧ wordProd w' = wordProd w ∧
      Relation.ReflTransGen MatsumotoStep w w' := by
  induction w with
  | nil =>
    refine ⟨[], ?_, rfl, Relation.ReflTransGen.refl⟩
    exact (Nat.le_zero.mp (invLength_wordProd_le ([] : List (Pos n)))).symm
  | cons i v ih =>
    obtain ⟨v', hv', hp, hpath⟩ := ih
    have hpath' : Relation.ReflTransGen MatsumotoStep (i :: v) (i :: v') :=
      ms_reflTransGen_matsumotoStep_cons i hpath
    by_cases hred : IsReducedWord (i :: v')
    · exact ⟨i :: v', hred, by rw [wordProd_cons, wordProd_cons, hp], hpath'⟩
    · -- `i :: v'` is not reduced, so `s_i` is a left descent of `π(v')`: a reduced word `i :: t` of
      -- `π(v')` (`exists_isReducedWord_cons`), connected to `v'` by `matsumoto_adjacentTranspositions`,
      -- and one deletion
      have hdesc : invLength (adjSwap i * wordProd v') < invLength (wordProd v') := by
        have h1 := invLength_adjSwap_mul (wordProd v') i
        unfold IsReducedWord at hred hv'
        rw [wordProd_cons, List.length_cons] at hred
        omega
      obtain ⟨t, ht, htp⟩ := exists_isReducedWord_cons hv' i hdesc
      have hm : Relation.ReflTransGen MatsumotoStep v' (i :: t) :=
        Relation.ReflTransGen.lift (r := BraidStep) (p := MatsumotoStep) id
          (fun _ _ hab => hab.toMatsumotoStep) _ _
          (matsumoto_adjacentTranspositions hv' ht htp.symm)
      have hdel : MatsumotoStep (i :: i :: t) t := MatsumotoStep.delete [] t i
      refine ⟨t, (ms_isReducedWord_tail ht).1, ?_, ?_⟩
      · rw [ms_wordProd_eq_of_cons_eq htp, wordProd_cons, hp]
      · exact ((hpath'.trans (ms_reflTransGen_matsumotoStep_cons i hm)).tail hdel)

/-- **The word problem** (claim (C3), second clause): two words have the same permutation iff they
are connected by braid relations, commutations, deletions and insertions. `←`:
`MatsumotoStep.wordProd_eq` along the equivalence closure; `→`: reduce both words
(`tits_adjacentTranspositions`) and connect the two reduced words
(`matsumoto_adjacentTranspositions`, through `BraidStep.toMatsumotoStep`). -/
theorem wordProd_eq_iff_eqvGen_matsumotoStep (w w' : List (Pos n)) :
    wordProd w = wordProd w' ↔ Relation.EqvGen MatsumotoStep w w' := by
  constructor
  · intro h
    obtain ⟨w₁, hw₁, hp₁, hpath₁⟩ := tits_adjacentTranspositions w
    obtain ⟨w₁', hw₁', hp₁', hpath₁'⟩ := tits_adjacentTranspositions w'
    have hm : Relation.ReflTransGen MatsumotoStep w₁ w₁' :=
      Relation.ReflTransGen.lift (r := BraidStep) (p := MatsumotoStep) id
        (fun _ _ hab => hab.toMatsumotoStep) _ _
        (matsumoto_adjacentTranspositions hw₁ hw₁' (hp₁.trans (h.trans hp₁'.symm)))
    have toEqv : ∀ {a b : List (Pos n)}, Relation.ReflTransGen MatsumotoStep a b →
        Relation.EqvGen MatsumotoStep a b := by
      intro a b hab
      induction hab with
      | refl => exact Relation.EqvGen.refl _
      | tail _ hbc ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hbc)
    have e1 : Relation.EqvGen MatsumotoStep w w₁ := toEqv hpath₁
    have e2 : Relation.EqvGen MatsumotoStep w₁ w₁' := toEqv hm
    have e3 : Relation.EqvGen MatsumotoStep w' w₁' := toEqv hpath₁'
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ e1 e2) (Relation.EqvGen.symm _ _ e3)
  · intro h
    induction h with
    | rel a b hab => exact hab.wordProd_eq
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Cattrace.Combinatorics
