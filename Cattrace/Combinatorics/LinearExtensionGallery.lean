import Cattrace.Combinatorics.NecklaceGallery

/-!
# Galleries of linear extensions of the strand poset (`lem_linear_extension_gallery`, node D)

Statements by the G2 worker s2core (2026-11-12), proofs by the G2 hand lv (2026-11-17): the refinement of Matsumoto's theorem and Tits' word
problem (`Cattrace.Combinatorics.MatsumotoFin`, node C) to the galleries of linear extensions of a finite poset — the strand poset of a necklace
(`Cattrace.Combinatorics.NecklaceGallery`). Every theorem's docstring carries its proof in words (dag/nodes/lem_linear_extension_gallery.json,
steps Q1–Q5); the Lean proofs cite G3's `MatsumotoFin` (`exchangedFrom_eq_map`, `IsReducedWord.toFinset_exchanged`, `exists_isReducedWord`,
`MatsumotoStep.wordProd_eq`, `tits_adjacentTranspositions`, `matsumoto_adjacentTranspositions`) and never restate it. SOURCE: Björner–Brenti, Combinatorics of Coxeter Groups, Thm 3.3.1 (wanted, literature/LIST.md) for the Coxeter input; the poset
refinement is folklore (the linear extensions are the chambers of the braid arrangement in the open order cone), formulated by G1 hand L and G2 s2core.
-/

namespace Cattrace.NecklaceSigma

open Cattrace.Combinatorics

variable {n m : ℕ} (r : Routing n m)

/-! ## Helpers (G2 hand lv): `sortPair`, the order of positions under an adjacent swap -/

/-- Incomparability of a sorted pair is incomparability of the pair. -/
private theorem lg_incomparable_sortPair (a b : Ev n) :
    Incomparable r (sortPair a b).1 (sortPair a b).2 ↔ Incomparable r a b := by
  unfold sortPair
  split_ifs
  · exact Iff.rfl
  · exact and_comm

/-- An adjacent swap `swap a b` (`a + 1 = b`) keeps the order of two positions `p < q` unless `(p, q) = (a, b)`. -/
private theorem lg_swap_lt_swap {a b p q : Ev n} (hab : a.val + 1 = b.val) (hpq : p < q) (hne : ¬ (p = a ∧ q = b)) :
    Equiv.swap a b p < Equiv.swap a b q := by
  simp only [Equiv.swap_apply_def]
  split_ifs <;> simp only [Fin.ext_iff, Fin.lt_def, not_and] at * <;> omega

/-- **D1**: an admissible Σ-move keeps a linear extension a linear extension (Q1: comparable pairs are never adjacent-exchanged). -/
theorem isLinearExtension_swapPos {ℓ : Order n} {i : Pos n} (hℓ : IsLinearExtension r ℓ) (hi : Admissible r ℓ i) :
    IsLinearExtension r (swapPos ℓ i) := by
  intro e e' h
  have hp := hℓ e e' h
  have key : ∀ x, (swapPos ℓ i).symm x = Equiv.swap i.castSucc i.succ (ℓ.symm x) := fun x => by
    simp only [swapPos, adjSwap, Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap]
  rw [key, key]
  refine lg_swap_lt_swap (by simp) hp ?_
  rintro ⟨h1, h2⟩
  rw [ℓ.symm_apply_eq] at h1 h2
  rw [h1, h2] at h
  exact hi.1 h

/-- **D1, along a gallery**: every order a gallery reaches from a linear extension is a linear extension (induction on `IsGallery` with D1). -/
theorem IsGallery.isLinearExtension_applyGallery {ℓ : Order n} {g : Gallery n} (hℓ : IsLinearExtension r ℓ) (hg : IsGallery r ℓ g) :
    IsLinearExtension r (applyGallery ℓ g) := by
  induction hg with
  | nil ℓ => simpa only [applyGallery, wordProd_nil, mul_one] using hℓ
  | cons i hi _ ih => rw [applyGallery_cons]; exact ih (isLinearExtension_swapPos r hℓ hi)

/-- **D1, the characterization**: a word is a gallery from `ℓ` iff every pair it exchanges is `P`-incomparable (admissibility of a swap is the
incomparability of the exchanged pair; no hypothesis on `ℓ`). -/
theorem isGallery_iff_incomparable_swappedPairs (ℓ : Order n) (g : Gallery n) :
    IsGallery r ℓ g ↔ ∀ p ∈ swappedPairs ℓ g, Incomparable r p.1 p.2 := by
  induction g generalizing ℓ with
  | nil =>
    refine ⟨fun _ p hp => ?_, fun _ => IsGallery.nil ℓ⟩
    simp [swappedPairs, exchangedFrom] at hp
  | cons i g ih =>
    constructor
    · intro h p hp
      cases h with
      | cons _ hi hg =>
        simp only [swappedPairs, exchangedFrom, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact (lg_incomparable_sortPair r _ _).2 hi
        · exact (ih (swapPos ℓ i)).1 hg p hp
    · intro h
      refine IsGallery.cons i ?_ ((ih (swapPos ℓ i)).2 fun p hp => h p ?_)
      · exact (lg_incomparable_sortPair r _ _).1 (h _ (by simp [swappedPairs, exchangedFrom]))
      · simp only [swappedPairs, exchangedFrom, List.mem_cons]
        exact Or.inr hp

/-- **D2**: between two linear extensions `ℓ` and `ℓ * π` every inverted pair is incomparable — `(a, b) ∈ inversions π⁻¹` (G1's position pairs;
the events `ℓ a`, `ℓ b` are ordered differently by the two extensions) implies `Incomparable r (ℓ a) (ℓ b)` (Q2). -/
theorem incomparable_of_mem_inversions {ℓ : Order n} {π : Equiv.Perm (Ev n)} (hℓ : IsLinearExtension r ℓ)
    (hℓ' : IsLinearExtension r (ℓ * π)) {a b : Ev n} (h : (a, b) ∈ inversions π⁻¹) : Incomparable r (ℓ a) (ℓ b) := by
  have h' : a < b ∧ π⁻¹ b < π⁻¹ a := by simpa [inversions] using h
  have key : ∀ x, (ℓ * π).symm (ℓ x) = π⁻¹ x := fun x => by
    simp [Equiv.Perm.mul_def, Equiv.Perm.inv_def]
  refine ⟨fun hab => ?_, fun hba => ?_⟩
  · have := hℓ' _ _ hab
    rw [key, key] at this
    exact absurd this (not_lt.2 h'.2.le)
  · have := hℓ _ _ hba
    simp only [Equiv.symm_apply_apply] at this
    exact absurd this (not_lt.2 h'.1.le)

/-- **D2, reduced words are galleries**: a reduced word of the permutation between two linear extensions is a gallery from the first
(its exchanged pairs are exactly the inversions, each once — G1's `IsReducedWord.toFinset_exchanged` — all incomparable by D2) (Q2). -/
theorem isGallery_of_isReducedWord {ℓ : Order n} {g : Gallery n} (hℓ : IsLinearExtension r ℓ)
    (hℓ' : IsLinearExtension r (applyGallery ℓ g)) (hg : IsReducedWord g) : IsGallery r ℓ g := by
  rw [isGallery_iff_incomparable_swappedPairs]
  intro p hp
  simp only [swappedPairs, exchangedFrom_eq_map, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  have hq' : q ∈ inversions (wordProd g)⁻¹ := by
    rw [← hg.toFinset_exchanged]
    exact List.mem_toFinset.2 hq
  exact (lg_incomparable_sortPair r _ _).2 (incomparable_of_mem_inversions r hℓ hℓ' (a := q.1) (b := q.2) hq')

/-! ## Helpers: the pairs a word exchanges, under concatenation and under Tits' moves -/

/-- `exchangedFrom` along a concatenation: the second word acts on the order the first one reaches. -/
private theorem lg_exchangedFrom_append (ℓ : Order n) (u v : Gallery n) :
    exchangedFrom ℓ (u ++ v) = exchangedFrom ℓ u ++ exchangedFrom (ℓ * wordProd u) v := by
  induction u generalizing ℓ with
  | nil => simp [exchangedFrom]
  | cons i u ih => simp [exchangedFrom, ih, mul_assoc]

/-- Replacing a middle factor by one with the same product whose exchanged pairs (from any order) are among the factor's keeps
a gallery a gallery (`isGallery_iff_incomparable_swappedPairs`). -/
private theorem lg_isGallery_middle {ℓ : Order n} {u w₁ w₂ v : Gallery n} (hg : IsGallery r ℓ (u ++ (w₁ ++ v)))
    (hw : wordProd w₁ = wordProd w₂)
    (hm : ∀ ℓ' : Order n, ∀ p ∈ exchangedFrom ℓ' w₂, p ∈ exchangedFrom ℓ' w₁) : IsGallery r ℓ (u ++ (w₂ ++ v)) := by
  rw [isGallery_iff_incomparable_swappedPairs] at hg ⊢
  intro p hp
  apply hg
  simp only [swappedPairs, lg_exchangedFrom_append, List.mem_append] at hp ⊢
  rcases hp with hp | hp | hp
  · exact Or.inl hp
  · exact Or.inr (Or.inl (hm _ p hp))
  · rw [hw]
    exact Or.inr (Or.inr hp)

/-- The three pairs a braid relation `(i, j, i)` or `(j, i, j)` exchanges, `i + 1 = j`: the same three, in the opposite order. -/
private theorem lg_exchangedFrom_braid (ℓ : Order n) (i j : Pos n) (hij : i.val + 1 = j.val) :
    exchangedFrom ℓ [i, j, i] =
        [sortPair (ℓ i.castSucc) (ℓ i.succ), sortPair (ℓ i.castSucc) (ℓ j.succ), sortPair (ℓ i.succ) (ℓ j.succ)] ∧
      exchangedFrom ℓ [j, i, j] =
        [sortPair (ℓ i.succ) (ℓ j.succ), sortPair (ℓ i.castSucc) (ℓ j.succ), sortPair (ℓ i.castSucc) (ℓ i.succ)] := by
  have hb : j.castSucc = i.succ := Fin.ext (by simp [hij])
  have hab : i.castSucc ≠ i.succ := by simp [Fin.ext_iff]
  have hac : i.castSucc ≠ j.succ := by simp [Fin.ext_iff]; omega
  have hbc : i.succ ≠ j.succ := by simp [Fin.ext_iff]; omega
  simp only [exchangedFrom, adjSwap, hb, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, Equiv.swap_apply_of_ne_of_ne hab hac, and_self]

/-- The two pairs a commutation `(i, j)` or `(j, i)` exchanges, `i + 2 ≤ j`: the same two, in the opposite order. -/
private theorem lg_exchangedFrom_comm (ℓ : Order n) (i j : Pos n) (hij : i.val + 2 ≤ j.val) :
    exchangedFrom ℓ [i, j] = [sortPair (ℓ i.castSucc) (ℓ i.succ), sortPair (ℓ j.castSucc) (ℓ j.succ)] ∧
      exchangedFrom ℓ [j, i] = [sortPair (ℓ j.castSucc) (ℓ j.succ), sortPair (ℓ i.castSucc) (ℓ i.succ)] := by
  have h1 : j.castSucc ≠ i.castSucc := by simp [Fin.ext_iff]; omega
  have h2 : j.castSucc ≠ i.succ := by simp [Fin.ext_iff]; omega
  have h3 : j.succ ≠ i.castSucc := by simp [Fin.ext_iff]; omega
  have h4 : j.succ ≠ i.succ := by simp [Fin.ext_iff]; omega
  simp only [exchangedFrom, adjSwap, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2,
    Equiv.swap_apply_of_ne_of_ne h3 h4, Equiv.swap_apply_of_ne_of_ne h1.symm h3.symm,
    Equiv.swap_apply_of_ne_of_ne h2.symm h4.symm, and_self]

private theorem lg_mem_braid (i j : Pos n) (hij : i.val + 1 = j.val ∨ j.val + 1 = i.val) (ℓ : Order n) :
    ∀ p ∈ exchangedFrom ℓ [j, i, j], p ∈ exchangedFrom ℓ [i, j, i] := by
  intro p hp
  rcases hij with h | h
  · rw [(lg_exchangedFrom_braid ℓ i j h).2] at hp
    rw [(lg_exchangedFrom_braid ℓ i j h).1]
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp ⊢
    tauto
  · rw [(lg_exchangedFrom_braid ℓ j i h).1] at hp
    rw [(lg_exchangedFrom_braid ℓ j i h).2]
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp ⊢
    tauto

private theorem lg_mem_comm (i j : Pos n) (hij : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) (ℓ : Order n) :
    ∀ p ∈ exchangedFrom ℓ [j, i], p ∈ exchangedFrom ℓ [i, j] := by
  intro p hp
  rcases hij with h | h
  · rw [(lg_exchangedFrom_comm ℓ i j h).2] at hp
    rw [(lg_exchangedFrom_comm ℓ i j h).1]
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp ⊢
    tauto
  · rw [(lg_exchangedFrom_comm ℓ j i h).1] at hp
    rw [(lg_exchangedFrom_comm ℓ j i h).2]
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp ⊢
    tauto

/-- One Tits move (braid relation, commutation or deletion) preserves galleries: the product of the replaced factor is unchanged
(G1's `MatsumotoStep.wordProd_eq`) and the pairs the new factor exchanges are among the old factor's. -/
private theorem lg_isGallery_matsumotoStep {ℓ : Order n} {g g' : Gallery n} (hg : IsGallery r ℓ g) (h : MatsumotoStep g g') :
    IsGallery r ℓ g' := by
  cases h with
  | braid u v i j hij =>
    exact lg_isGallery_middle r (u := u) (w₁ := [i, j, i]) (w₂ := [j, i, j]) (v := v) hg
      (MatsumotoStep.wordProd_eq (MatsumotoStep.braid [] [] i j hij)) (lg_mem_braid i j hij)
  | comm u v i j hij =>
    exact lg_isGallery_middle r (u := u) (w₁ := [i, j]) (w₂ := [j, i]) (v := v) hg
      (MatsumotoStep.wordProd_eq (MatsumotoStep.comm [] [] i j hij)) (lg_mem_comm i j hij)
  | delete u v i =>
    exact lg_isGallery_middle r (u := u) (w₁ := [i, i]) (w₂ := []) (v := v) hg
      (MatsumotoStep.wordProd_eq (MatsumotoStep.delete [] [] i)) (fun _ p hp => by simp [exchangedFrom] at hp)

/-- **D3, braid relations and commutations preserve galleries**: a `BraidStep` acts inside a window on three pairwise exchanged (hence
pairwise incomparable) events or on two disjoint admissible pairs, and ends in the same order (Q3). -/
theorem IsGallery.braidStep {ℓ : Order n} {g g' : Gallery n} (hg : IsGallery r ℓ g) (h : BraidStep g g') : IsGallery r ℓ g' := by
  exact lg_isGallery_matsumotoStep r hg h.toMatsumotoStep

/-- **D3/D4, Tits' moves preserve galleries**: a deletion removes a pair exchanged twice in a row; the other moves as `IsGallery.braidStep` (Q4). -/
theorem IsGallery.matsumotoStep {ℓ : Order n} {g g' : Gallery n} (hg : IsGallery r ℓ g) (h : MatsumotoStep g g') : IsGallery r ℓ g' := by
  exact lg_isGallery_matsumotoStep r hg h

/-- **D4, along a Tits path**: every word of a `ReflTransGen MatsumotoStep` path from a gallery is a gallery (induction with `IsGallery.matsumotoStep`). -/
theorem IsGallery.reflTransGen_matsumotoStep {ℓ : Order n} {g g' : Gallery n} (hg : IsGallery r ℓ g)
    (h : Relation.ReflTransGen MatsumotoStep g g') : IsGallery r ℓ g' := by
  induction h with
  | refl => exact hg
  | tail _ hstep ih => exact ih.matsumotoStep r hstep

/-- **D5, connected**: two linear extensions are joined by a reduced gallery (a reduced word of the permutation between them, G1's
`exists_isReducedWord`, is a gallery by D2) (Q5). -/
theorem exists_reduced_gallery {ℓ ℓ' : Order n} (hℓ : IsLinearExtension r ℓ) (hℓ' : IsLinearExtension r ℓ') :
    ∃ g : Gallery n, IsGallery r ℓ g ∧ applyGallery ℓ g = ℓ' ∧ IsReducedWord g := by
  obtain ⟨w, hw, hwp⟩ := exists_isReducedWord (ℓ⁻¹ * ℓ')
  have he : applyGallery ℓ w = ℓ' := by simp [applyGallery, hwp]
  refine ⟨w, isGallery_of_isReducedWord r hℓ ?_ hw, he, hw⟩
  rw [he]
  exact hℓ'

/-! ## Helpers: Tits paths and Matsumoto paths through galleries, as `EqvGen` of the restricted relation -/

/-- Along a Tits path from a gallery every step joins two galleries (`IsGallery.reflTransGen_matsumotoStep`). -/
private theorem lg_eqvGen_of_tits {ℓ : Order n} {g w : Gallery n} (hg : IsGallery r ℓ g)
    (h : Relation.ReflTransGen MatsumotoStep g w) :
    Relation.EqvGen (fun w w' => MatsumotoStep w w' ∧ IsGallery r ℓ w ∧ IsGallery r ℓ w') g w := by
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | tail hab hbc ih =>
    have hb := hg.reflTransGen_matsumotoStep r hab
    exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ ⟨hbc, hb, hb.matsumotoStep r hbc⟩)

/-- Along a Matsumoto path (braid relations and commutations) from a gallery every step joins two galleries, and the end is a gallery. -/
private theorem lg_eqvGen_of_braid {ℓ : Order n} {w w' : Gallery n} (hw : IsGallery r ℓ w)
    (h : Relation.ReflTransGen BraidStep w w') :
    Relation.EqvGen (fun w w' => MatsumotoStep w w' ∧ IsGallery r ℓ w ∧ IsGallery r ℓ w') w w' ∧ IsGallery r ℓ w' := by
  induction h with
  | refl => exact ⟨Relation.EqvGen.refl _, hw⟩
  | tail hab hbc ih =>
    exact ⟨Relation.EqvGen.trans _ _ _ ih.1 (Relation.EqvGen.rel _ _ ⟨hbc.toMatsumotoStep, ih.2, ih.2.braidStep r hbc⟩),
      ih.2.braidStep r hbc⟩

/-- **D5, simply connected**: two galleries from `ℓ` with the same end are connected by Tits' moves through galleries from `ℓ` (the words have
the same permutation, G1's `wordProd_eq_iff_eqvGen_matsumotoStep`; every intermediate word is a gallery by D4) — the homotopy of the chamber
complex of the braid arrangement in the order cone, by squares (`comm`), hexagons (`braid`) and backtracking (`delete`) (Q5). -/
theorem gallery_homotopic {ℓ : Order n} {g g' : Gallery n} (hg : IsGallery r ℓ g) (hg' : IsGallery r ℓ g')
    (he : applyGallery ℓ g = applyGallery ℓ g') :
    Relation.EqvGen (fun w w' => MatsumotoStep w w' ∧ IsGallery r ℓ w ∧ IsGallery r ℓ w') g g' := by
  have hp : wordProd g = wordProd g' := mul_left_cancel (a := ℓ) he
  obtain ⟨w, hw, hwp, hgw⟩ := tits_adjacentTranspositions g
  obtain ⟨w', hw', hwp', hgw'⟩ := tits_adjacentTranspositions g'
  have hb : Relation.ReflTransGen BraidStep w w' :=
    matsumoto_adjacentTranspositions hw hw' (by rw [hwp, hwp', hp])
  exact Relation.EqvGen.trans _ _ _ (lg_eqvGen_of_tits r hg hgw)
    (Relation.EqvGen.trans _ _ _ (lg_eqvGen_of_braid r (hg.reflTransGen_matsumotoStep r hgw) hb).1
      (Relation.EqvGen.symm _ _ (lg_eqvGen_of_tits r hg' hgw')))

end Cattrace.NecklaceSigma
