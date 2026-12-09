import Cattrace.Bicategory.Monoidal.NecklaceSigma.SwapWindowIndependence
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SwapWindowIndependence.Steps
import Cattrace.Bicategory.Monoidal.QuasistrictInterchangerLaws
import Cattrace.Combinatorics.LinearExtensionGallery

/-!
# Coherence of Σ-galleries, kit: the generic lemmas of the square (S2) and the hexagon (S3) parts

KIT module of the part `Cattrace.Bicategory.Monoidal.NecklaceSigmaCoherence.SwapCells` (G2 hand et, 2026-11-17): every proved generic
helper of the square and the hexagon that mentions neither `swapCell_square` nor `swapCell_hexagon` — the order-list cuts (`orderList_swapPos`,
`orderList_eq_take_pair_drop`, the far cuts), `exists_perm_append_of_subset`, the two-event block `IsSpelledBy.two_eq_window`, the hom-level
square core `swap_disjoint_comm`/`_cast`, the depth lemmas D2 `swap_conj_cast_partners` (with G1 `box_under_block`) and D1
`braid_whiskerLeft_tensorHom_id_whiskerRight_braid`, and `swapCellSp_eq_of_layout` (B4 at any layout). Cited by s2core's A1/A2 assembly
(`IsSpelledBy.two_eq_window`, `orderList_swapPos`, `orderList_eq_take_pair_drop`, `exists_perm_append_of_subset`): their statements are FROZEN.
No `sorry` of its own; the inherited ones are the carrier's (`sigma_swap_layout_independent`, `Chain.eval_eq`, `windowFirst/Second_isSpelledBy`,
`IsSpelledBy.word_comp/comp`, `exists_word_of_perm`).
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
open Cattrace.BraidedMonoidalBicategory Cattrace.SyllepticMonoidalBicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {n m : ℕ} {r : Routing n m}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ### Spelled 1-cells: endpoints are nodup, and a spelling of `es ++ es'` splits -/

/- The generic spelling lemmas this part used (`Chain.Nodup.src_nodup/tgt_nodup`, `IsSpelledBy.src_nodup/id/split`, `Spelling.isSpelledBy`) are in
`NecklaceSigma.Formal` since its proofs-only re-land (e4831160, 2026-11-17 20:31Z); `IsSpelledBy.tgt_nodup` is in `SwapWindowIndependence.Steps`. -/

/-! ### Lists: the event list of a swapped order; a sublist's complement in a permutation -/

section Lists

theorem orderList_length (ℓ : Order n) : (orderList ℓ).length = n + 1 := by
  simp [orderList]

theorem orderList_getElem (ℓ : Order n) (k : ℕ) (hk : k < (orderList ℓ).length) :
    (orderList ℓ)[k] = ℓ ⟨k, by simpa [orderList] using hk⟩ := by
  simp [orderList]

/-- The event list of `swapPos ℓ i`: the events of `ℓ` with positions `i`, `i+1` exchanged. -/
theorem orderList_swapPos (ℓ : Order n) (i : Pos n) :
    orderList (swapPos ℓ i) = (orderList ℓ).take i.val ++ [ℓ i.succ, ℓ i.castSucc] ++ (orderList ℓ).drop (i.val + 2) := by
  have hi : i.val + 1 < n + 1 := Nat.succ_lt_succ i.isLt
  apply List.ext_getElem
  · simp only [List.length_append, List.length_take, List.length_drop, List.length_cons, List.length_nil, orderList_length]; omega
  · intro k hk hk'
    rw [orderList_getElem]
    simp only [swapPos, adjSwap, Equiv.Perm.mul_apply]
    rcases lt_trichotomy k i.val with h | h | h
    · rw [List.getElem_append_left (by simp only [List.length_append, List.length_take, List.length_cons, List.length_nil, orderList_length]; omega),
        List.getElem_append_left (by simp only [List.length_take, orderList_length]; omega), List.getElem_take, orderList_getElem,
        Equiv.swap_apply_of_ne_of_ne]
      · exact fun e => by have := congrArg Fin.val e; simp at this; omega
      · exact fun e => by have := congrArg Fin.val e; simp at this; omega
    · subst h
      rw [List.getElem_append_left (by simp only [List.length_append, List.length_take, List.length_cons, List.length_nil, orderList_length]; omega),
        List.getElem_append_right (by simp only [List.length_take, orderList_length]; omega)]
      simp only [List.length_take, orderList_length, min_eq_left (by omega : i.val ≤ n + 1), Nat.sub_self, List.getElem_cons_zero]
      congr 1; exact Equiv.swap_apply_left _ _
    · rcases Nat.lt_or_ge k (i.val + 2) with h2 | h2
      · have hk1 : k = i.val + 1 := by omega
        subst hk1
        rw [List.getElem_append_left (by simp only [List.length_append, List.length_take, List.length_cons, List.length_nil, orderList_length]; omega),
          List.getElem_append_right (by simp only [List.length_take, orderList_length]; omega)]
        simp only [List.length_take, orderList_length, min_eq_left (by omega : i.val ≤ n + 1), Nat.add_sub_cancel_left,
          List.getElem_cons_succ, List.getElem_cons_zero]
        congr 1; exact Equiv.swap_apply_right _ _
      · rw [List.getElem_append_right (by simp only [List.length_append, List.length_take, List.length_cons, List.length_nil, orderList_length]; omega),
          List.getElem_drop, orderList_getElem]
        simp only [List.length_append, List.length_take, List.length_cons, List.length_nil, orderList_length, min_eq_left (by omega : i.val ≤ n + 1)]
        congr 1
        · rw [Equiv.swap_apply_of_ne_of_ne]
          · congr 1; omega
          · exact fun e => by have := congrArg Fin.val e; simp at this; omega
          · exact fun e => by have := congrArg Fin.val e; simp at this; omega

/-- A nodup sublist `s ⊆ l` has a complement: `l ~ s ++ t` (`List.Nodup.subperm`, `List.subperm_iff`, `List.Sublist.exists_perm_append`). -/
theorem exists_perm_append_of_subset {α : Type} [DecidableEq α] {s l : List α} (hs : s.Nodup) (h : s ⊆ l) : ∃ t, l.Perm (s ++ t) := by
  obtain ⟨l', hl', hsub⟩ := List.subperm_iff.1 (hs.subperm h)
  obtain ⟨t, ht⟩ := hsub.exists_perm_append
  exact ⟨t, (hl'.symm.trans ht).trans (List.Perm.append_right t (List.Perm.refl _))⟩


/-- The event list cut at a pair: `take i ++ [ℓ i, ℓ (i+1)] ++ drop (i+2)`. -/
theorem orderList_eq_take_pair_drop (ℓ : Order n) (i : Pos n) :
    orderList ℓ = (orderList ℓ).take i.val ++ [ℓ i.castSucc, ℓ i.succ] ++ (orderList ℓ).drop (i.val + 2) := by
  have hi : i.val + 1 < n + 1 := Nat.succ_lt_succ i.isLt
  apply List.ext_getElem
  · simp only [List.length_append, List.length_take, List.length_drop, List.length_cons, List.length_nil, orderList_length]; omega
  · intro k hk hk'
    rcases lt_trichotomy k i.val with h | h | h
    · rw [List.getElem_append_left (by simp only [List.length_append, List.length_take, List.length_cons, List.length_nil, orderList_length]; omega),
        List.getElem_append_left (by simp only [List.length_take, orderList_length]; omega), List.getElem_take]
    · subst h
      rw [List.getElem_append_left (by simp only [List.length_append, List.length_take, List.length_cons, List.length_nil, orderList_length]; omega),
        List.getElem_append_right (by simp only [List.length_take, orderList_length]; omega)]
      simp only [List.length_take, orderList_length, min_eq_left (by omega : i.val ≤ n + 1), Nat.sub_self, List.getElem_cons_zero, orderList_getElem]
      rfl
    · rcases Nat.lt_or_ge k (i.val + 2) with h2 | h2
      · have hk1 : k = i.val + 1 := by omega
        subst hk1
        rw [List.getElem_append_left (by simp only [List.length_append, List.length_take, List.length_cons, List.length_nil, orderList_length]; omega),
          List.getElem_append_right (by simp only [List.length_take, orderList_length]; omega)]
        simp only [List.length_take, orderList_length, min_eq_left (by omega : i.val ≤ n + 1), Nat.add_sub_cancel_left,
          List.getElem_cons_succ, List.getElem_cons_zero, orderList_getElem]
        rfl
      · rw [List.getElem_append_right (by simp only [List.length_append, List.length_take, List.length_cons, List.length_nil, orderList_length]; omega),
          List.getElem_drop, orderList_getElem, orderList_getElem]
        simp only [List.length_append, List.length_take, List.length_cons, List.length_nil, orderList_length, min_eq_left (by omega : i.val ≤ n + 1)]
        congr 1; ext; simp; omega

/-- A far position is fixed by the adjacent swap at `i`. -/
theorem swapPos_apply_far (ℓ : Order n) (i : Pos n) (x : Ev n) (h1 : x.val ≠ i.val) (h2 : x.val ≠ i.val + 1) : swapPos ℓ i x = ℓ x := by
  simp only [swapPos, adjSwap, Equiv.Perm.mul_apply]
  rw [Equiv.swap_apply_of_ne_of_ne]
  · exact fun e => h1 (by have := congrArg Fin.val e; simpa using this)
  · exact fun e => h2 (by have := congrArg Fin.val e; simpa using this)

section Far

variable (ℓ : Order n) {i j : Pos n} (hij : i.val + 2 ≤ j.val)
include hij

theorem swapPos_castSucc_far : swapPos ℓ i j.castSucc = ℓ j.castSucc := swapPos_apply_far ℓ i _ (by simp; omega) (by simp; omega)
theorem swapPos_succ_far : swapPos ℓ i j.succ = ℓ j.succ := swapPos_apply_far ℓ i _ (by simp; omega) (by simp; omega)
theorem swapPos_castSucc_far' : swapPos ℓ j i.castSucc = ℓ i.castSucc := swapPos_apply_far ℓ j _ (by simp; omega) (by simp; omega)
theorem swapPos_succ_far' : swapPos ℓ j i.succ = ℓ i.succ := swapPos_apply_far ℓ j _ (by simp; omega) (by simp; omega)

/-- The suffix after the first pair, cut at the second pair. -/
theorem drop_orderList_cut :
    (orderList ℓ).drop (i.val + 2) =
      ((orderList ℓ).drop (i.val + 2)).take (j.val - (i.val + 2)) ++ [ℓ j.castSucc, ℓ j.succ] ++ (orderList ℓ).drop (j.val + 2) := by
  have hj : j.val < n := j.isLt
  have h1 : (orderList ℓ).drop j.val = [ℓ j.castSucc, ℓ j.succ] ++ (orderList ℓ).drop (j.val + 2) := by
    conv_lhs => rw [orderList_eq_take_pair_drop ℓ j]
    rw [List.append_assoc, List.drop_left' (by simp only [List.length_take, orderList_length]; omega)]
  rw [List.append_assoc, ← h1,
    show (orderList ℓ).drop j.val = ((orderList ℓ).drop (i.val + 2)).drop (j.val - (i.val + 2)) by
      rw [List.drop_drop]; congr 1; omega,
    List.take_append_drop]

/-- The event list cut at a far pair: the events before `i`, the pair at `i`, the events between, as a cut of `take j`. -/
theorem take_orderList_far :
    (orderList ℓ).take j.val =
      (orderList ℓ).take i.val ++ ([ℓ i.castSucc, ℓ i.succ] ++ ((orderList ℓ).drop (i.val + 2)).take (j.val - (i.val + 2))) := by
  have hj : j.val < n := j.isLt
  have hL : orderList ℓ = ((orderList ℓ).take i.val ++ ([ℓ i.castSucc, ℓ i.succ] ++ ((orderList ℓ).drop (i.val + 2)).take (j.val - (i.val + 2)))) ++
      (orderList ℓ).drop j.val := by
    conv_lhs => rw [orderList_eq_take_pair_drop ℓ i]
    rw [show (orderList ℓ).drop j.val = ((orderList ℓ).drop (i.val + 2)).drop (j.val - (i.val + 2)) by rw [List.drop_drop]; congr 1; omega]
    simp only [List.append_assoc, List.take_append_drop]
  conv_lhs => rw [hL]
  rw [List.take_left' (by simp only [List.length_append, List.length_take, List.length_cons, List.length_nil, List.length_drop, orderList_length]; omega)]

/-- `take j` of the order swapped at `i`, `i + 2 ≤ j`: the swapped pair and the events between. -/
theorem take_orderList_swapPos_far :
    (orderList (swapPos ℓ i)).take j.val =
      (orderList ℓ).take i.val ++ ([ℓ i.succ, ℓ i.castSucc] ++ ((orderList ℓ).drop (i.val + 2)).take (j.val - (i.val + 2))) := by
  have hj : j.val < n := j.isLt
  have hX : orderList (swapPos ℓ i) = ((orderList ℓ).take i.val ++ ([ℓ i.succ, ℓ i.castSucc] ++ ((orderList ℓ).drop (i.val + 2)).take (j.val - (i.val + 2)))) ++
      (orderList ℓ).drop j.val := by
    rw [orderList_swapPos ℓ i, show (orderList ℓ).drop j.val = ((orderList ℓ).drop (i.val + 2)).drop (j.val - (i.val + 2)) by
      rw [List.drop_drop]; congr 1; omega]
    simp only [List.append_assoc, List.take_append_drop]
  rw [hX, List.take_left' (by simp only [List.length_append, List.length_take, List.length_cons, List.length_nil, List.length_drop, orderList_length]; omega)]

/-- `drop (j + 2)` of the order swapped at `i`, `i + 2 ≤ j`: the swap is before the cut. -/
theorem drop_orderList_swapPos_far : (orderList (swapPos ℓ i)).drop (j.val + 2) = (orderList ℓ).drop (j.val + 2) := by
  have hj : j.val < n := j.isLt
  have h2 : (orderList (swapPos ℓ i)).drop (i.val + 2) = (orderList ℓ).drop (i.val + 2) := by
    rw [orderList_swapPos ℓ i, List.drop_left' (by simp only [List.length_append, List.length_take, List.length_cons, List.length_nil, orderList_length]; omega)]
  have h3 := congrArg (List.drop (j.val + 2 - (i.val + 2))) h2
  simp only [List.drop_drop] at h3
  rwa [show i.val + 2 + (j.val + 2 - (i.val + 2)) = j.val + 2 by omega] at h3

/-- `take i` of the order swapped at `j`, `i + 2 ≤ j`: the swap is after the cut. -/
theorem take_orderList_swapPos_far' : (orderList (swapPos ℓ j)).take i.val = (orderList ℓ).take i.val := by
  have hj : j.val < n := j.isLt
  rw [orderList_swapPos ℓ j, List.append_assoc, List.take_append_of_le_length (by simp only [List.length_take, orderList_length]; omega), List.take_take,
    min_eq_left (by omega)]

/-- `drop (i + 2)` of the order swapped at `j`, `i + 2 ≤ j`: the events between, then the swapped pair, then the rest. -/
theorem drop_orderList_swapPos_far' :
    (orderList (swapPos ℓ j)).drop (i.val + 2) =
      ((orderList ℓ).drop (i.val + 2)).take (j.val - (i.val + 2)) ++ ([ℓ j.succ, ℓ j.castSucc] ++ (orderList ℓ).drop (j.val + 2)) := by
  rw [orderList_swapPos ℓ j, take_orderList_far ℓ hij]
  simp only [List.append_assoc]
  rw [← List.append_assoc ((orderList ℓ).take i.val),
    List.drop_left' (by simp only [List.length_append, List.length_take, List.length_cons, List.length_nil, orderList_length]; omega)]

end Far

end Lists

/-! ### A spelled two-event block is a standard window between braid words -/

section Block

variable {I : Interp r B}

/-- **Normal form of a spelled block of two events** `[e₁, e₂]` whose second does not consume the first's outputs: it is a braid word onto the
standard arrangement, the standard window `windowFirst e₁ e₂ ρ`, and a braid word back (the rest `ρ` is the complement of `e₂`'s inputs in the
rest of `e₁`'s placement; the two arrangements are nodup). `IsSpelledBy.eq` against `windowFirst_isSpelledBy`. -/
theorem IsSpelledBy.two_eq_window {e₁ e₂ : Ev n} {β γ : List (Strand m)} {D : tensorStrands I.obj β ⟶ tensorStrands I.obj γ}
    (hD : IsSpelledBy I [e₁, e₂] D) (hdisj : ∀ s ∈ r.outputs e₁, s ∉ r.inputs e₂) :
    ∃ (ρ : List (Strand m)) (u : tensorStrands I.obj β ⟶ tensorStrands I.obj (windowIn (r := r) e₁ e₂ ρ))
      (v : tensorStrands I.obj (windowOut (r := r) e₁ e₂ ρ) ⟶ tensorStrands I.obj γ),
      IsBraidWord I.obj u ∧ IsBraidWord I.obj v ∧ (windowIn (r := r) e₁ e₂ ρ).Nodup ∧ (windowOut (r := r) e₁ e₂ ρ).Nodup ∧
        D = u ≫ windowFirst I e₁ e₂ ρ ≫ v := by
  obtain ⟨c, hc, hn, rfl⟩ := hD
  cases c with
  | cons _ rest₁ pre₁ post₁ c₁ =>
    cases c₁ with
    | cons _ rest₂ pre₂ post₂ c₂ =>
      cases c₂ with
      | nil β' =>
        -- the braid words and the nodup stackings of the chain
        cases hc with
        | cons _ _ _ _ _ hpre₁ hpost₁ hc₁ =>
          cases hc₁ with
          | cons _ _ _ _ _ hpre₂ hpost₂ hc₂ =>
            cases hc₂ with
            | nil _ hβ' =>
              cases hn with
              | cons _ _ _ _ _ hβ hn₁ =>
                cases hn₁ with
                | cons _ _ _ _ _ hσ₁ hn₂ =>
                  cases hn₂ with
                  | nil _ hσ₂ hγ =>
                    -- arrangements as permutations
                    have p₁ := hpre₁.perm      -- in e₁ ++ rest₁ ~ β
                    have q₁ := hpost₁.perm     -- σ₁ ~ out e₁ ++ rest₁
                    have p₂ := hpre₂.perm      -- in e₂ ++ rest₂ ~ σ₁
                    have q₂ := hpost₂.perm     -- σ₂ ~ out e₂ ++ rest₂
                    have pβ' := hβ'.perm       -- γ ~ σ₂
                    have hin₂ : (r.inputs e₂).Nodup := (List.nodup_append.1 (p₂.nodup_iff.2 hσ₁)).1
                    have hsub : r.inputs e₂ ⊆ rest₁ := by
                      intro s hs
                      have : s ∈ r.outputs e₁ ++ rest₁ := q₁.subset (p₂.subset (List.mem_append_left _ hs))
                      rcases List.mem_append.1 this with h | h
                      · exact absurd hs (hdisj s h)
                      · exact h
                    obtain ⟨ρ, hρ⟩ := exists_perm_append_of_subset hin₂ hsub   -- rest₁ ~ in e₂ ++ ρ
                    have hwin : (windowIn (r := r) e₁ e₂ ρ).Perm β :=
                      (List.Perm.append_left (r.inputs e₁) hρ.symm).trans p₁
                    have hrest₂ : rest₂.Perm (r.outputs e₁ ++ ρ) := by
                      have h1 : (r.inputs e₂ ++ rest₂).Perm (r.inputs e₂ ++ (r.outputs e₁ ++ ρ)) := by
                        refine p₂.trans (q₁.trans ?_)
                        refine (List.Perm.append_left _ hρ).trans ?_
                        rw [← List.append_assoc, ← List.append_assoc]
                        exact List.Perm.append_right ρ List.perm_append_comm
                      exact (List.perm_append_left_iff _).1 h1
                    have hwout : (windowOut (r := r) e₁ e₂ ρ).Perm γ := by
                      refine List.Perm.trans ?_ (pβ'.trans q₂).symm
                      refine List.Perm.trans ?_ (List.Perm.append_left (r.outputs e₂) hrest₂.symm)
                      show (r.outputs e₁ ++ (r.outputs e₂ ++ ρ)).Perm (r.outputs e₂ ++ (r.outputs e₁ ++ ρ))
                      rw [← List.append_assoc, ← List.append_assoc]
                      exact List.Perm.append_right ρ List.perm_append_comm
                    have hwin_nd : (windowIn (r := r) e₁ e₂ ρ).Nodup := hwin.nodup_iff.2 hβ
                    have hwout_nd : (windowOut (r := r) e₁ e₂ ρ).Nodup := hwout.nodup_iff.2 hγ
                    obtain ⟨wu, hwu⟩ := exists_word_of_perm hwin.symm hwin_nd
                    obtain ⟨wv, hwv⟩ := exists_word_of_perm hwout hγ
                    refine ⟨ρ, arrWordCell I.obj β wu ≫ eqToHom (congrArg (tensorStrands I.obj) hwu),
                      arrWordCell I.obj _ wv ≫ eqToHom (congrArg (tensorStrands I.obj) hwv), ⟨wu, hwu, rfl⟩, ⟨wv, hwv, rfl⟩, hwin_nd, hwout_nd, ?_⟩
                    have hW := windowFirst_isSpelledBy I e₁ e₂ ρ hwin_nd hwout_nd hdisj
                    have hD' : IsSpelledBy I [e₁, e₂]
                        ((arrWordCell I.obj β wu ≫ eqToHom (congrArg (tensorStrands I.obj) hwu)) ≫ windowFirst I e₁ e₂ ρ ≫
                          (arrWordCell I.obj _ wv ≫ eqToHom (congrArg (tensorStrands I.obj) hwv))) := by
                      have h1 := IsSpelledBy.word_comp ⟨wu, hwu, rfl⟩ hβ hW
                      have h2 := IsSpelledBy.comp_word h1 ⟨wv, hwv, rfl⟩ hγ
                      simpa only [Category.assoc] using h2
                    exact IsSpelledBy.eq ⟨_, Chain.WF.cons _ _ _ _ _ hpre₁ hpost₁ (Chain.WF.cons _ _ _ _ _ hpre₂ hpost₂ (Chain.WF.nil _ hβ')),
                      Chain.Nodup.cons _ _ _ _ _ hβ (Chain.Nodup.cons _ _ _ _ _ hσ₁ (Chain.Nodup.nil _ hσ₂ hγ)), rfl⟩ hD'

end Block

/-! ### The hom-level cores (carrier-independent): the square at a joint layout -/

section Cores

variable {C : Type u} [Bicategory.{w, v} C]

/-- **The square at a joint layout** (the hom-level core of S2). Two 2-cells `σ : u ⟶ u'`, `τ : v ⟶ v'` acting on disjoint factors of the
word `P ≫ u ≫ M ≫ v ≫ S` commute: `σ` first (whiskered by `P` and by `M ≫ v ≫ S`), then `τ` (whiskered by `P ≫ u' ≫ M` and `S`), equals `τ` first
then `σ`; the associators move the whiskers between the two bracketings. One `whisker_exchange` of `σ ▷ M` against `τ ▷ S`, `bicategory` for the
rest. In the quasistrict setting the associators are the strictness casts of the two windows' `eval_first`/`eval_second`. -/
theorem swap_disjoint_comm {a₀ a₁ a₂ a₃ a₄ a₅ : C} (P : a₀ ⟶ a₁) {u u' : a₁ ⟶ a₂} (σ : u ⟶ u') (M : a₂ ⟶ a₃) {v v' : a₃ ⟶ a₄} (τ : v ⟶ v')
    (S : a₄ ⟶ a₅) :
    P ◁ (σ ▷ (M ≫ v ≫ S)) ≫ P ◁ (α_ u' M (v ≫ S)).inv ≫ (α_ P (u' ≫ M) (v ≫ S)).inv ≫ (P ≫ u' ≫ M) ◁ (τ ▷ S) ≫
        (α_ P (u' ≫ M) (v' ≫ S)).hom ≫ P ◁ (α_ u' M (v' ≫ S)).hom =
      P ◁ (α_ u M (v ≫ S)).inv ≫ (α_ P (u ≫ M) (v ≫ S)).inv ≫ (P ≫ u ≫ M) ◁ (τ ▷ S) ≫ (α_ P (u ≫ M) (v' ≫ S)).hom ≫
        P ◁ (α_ u M (v' ≫ S)).hom ≫ P ◁ (σ ▷ (M ≫ v' ≫ S)) := by
  have ex := whisker_exchange (σ ▷ M) (τ ▷ S)
  calc _ = P ◁ ((α_ u M (v ≫ S)).inv ≫ (σ ▷ M) ▷ (v ≫ S) ≫ (u' ≫ M) ◁ (τ ▷ S) ≫ (α_ u' M (v' ≫ S)).hom) := by
        bicategory
    _ = P ◁ ((α_ u M (v ≫ S)).inv ≫ (u ≫ M) ◁ (τ ▷ S) ≫ (σ ▷ M) ▷ (v' ≫ S) ≫ (α_ u' M (v' ≫ S)).hom) := by
        rw [reassoc_of% ex]
    _ = _ := by bicategory


/-- **The square at a joint layout, strict form**: the associators of `swap_disjoint_comm` as the `eqToHom` casts of the strictness
equations (the form `swapCellSp` produces; the proofs of the equations are irrelevant). -/
theorem swap_disjoint_comm_cast [Bicategory.Strict C] {a₀ a₁ a₂ a₃ a₄ a₅ : C} (P : a₀ ⟶ a₁) {u u' : a₁ ⟶ a₂} (σ : u ⟶ u') (M : a₂ ⟶ a₃)
    {v v' : a₃ ⟶ a₄} (τ : v ⟶ v') (S : a₄ ⟶ a₅)
    (e₁ : P ≫ u' ≫ M ≫ v ≫ S = (P ≫ u' ≫ M) ≫ v ≫ S) (e₂ : (P ≫ u' ≫ M) ≫ v' ≫ S = P ≫ u' ≫ M ≫ v' ≫ S)
    (e₃ : P ≫ u ≫ M ≫ v ≫ S = (P ≫ u ≫ M) ≫ v ≫ S) (e₄ : (P ≫ u ≫ M) ≫ v' ≫ S = P ≫ u ≫ M ≫ v' ≫ S) :
    P ◁ (σ ▷ (M ≫ v ≫ S)) ≫ eqToHom e₁ ≫ (P ≫ u' ≫ M) ◁ (τ ▷ S) ≫ eqToHom e₂ =
      eqToHom e₃ ≫ (P ≫ u ≫ M) ◁ (τ ▷ S) ≫ eqToHom e₄ ≫ P ◁ (σ ▷ (M ≫ v' ≫ S)) := by
  have h := swap_disjoint_comm P σ M τ S
  simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, Bicategory.whiskerLeft_eqToHom, eqToHom_trans,
    eqToHom_trans_assoc] at h
  simpa only [Category.assoc] using h

end Cores

section Depth

/-! ### The depth lemmas for the hexagon (S3): a swap cell whiskered by braid letters is the swap cell under the block -/

/-- **G1: a box conjugated by the block braids acts under the block** (QS.2 `braid_natural_id_fst`, `braid_braid_eq_id`, cubical strictness). -/
theorem box_under_block {U C C' R : B} (h₀ : C ⟶ C') :
    (braid U C ⊗ₘ 𝟙 R) ≫ eqToHom (tensorObj_assoc C U R) ≫ (h₀ ⊗ₘ 𝟙 (U ⊗ R)) ≫ eqToHom (tensorObj_assoc C' U R).symm ≫
        (braid C' U ⊗ₘ 𝟙 R) =
      eqToHom (tensorObj_assoc U C R) ≫ (𝟙 U ⊗ₘ (h₀ ⊗ₘ 𝟙 R)) ≫ eqToHom (tensorObj_assoc U C' R).symm := by
  have h1 : braid U C ≫ (h₀ ⊗ₘ 𝟙 U) ≫ braid C' U = 𝟙 U ⊗ₘ h₀ := by
    rw [← Bicategory.Strict.assoc, ← braid_natural_id_fst h₀, Bicategory.Strict.assoc, braid_braid_eq_id, Bicategory.Strict.comp_id]
  calc (braid U C ⊗ₘ 𝟙 R) ≫ eqToHom (tensorObj_assoc C U R) ≫ (h₀ ⊗ₘ 𝟙 (U ⊗ R)) ≫ eqToHom (tensorObj_assoc C' U R).symm ≫
          (braid C' U ⊗ₘ 𝟙 R)
      = (braid U C ⊗ₘ 𝟙 R) ≫ ((h₀ ⊗ₘ 𝟙 U) ⊗ₘ 𝟙 R) ≫ (braid C' U ⊗ₘ 𝟙 R) := by
        rw [tensorHom_id_id_assoc]; simp only [Bicategory.Strict.assoc]
    _ = (braid U C ≫ (h₀ ⊗ₘ 𝟙 U) ≫ braid C' U) ⊗ₘ 𝟙 R := by rw [comp_tensorHom_id, comp_tensorHom_id]
    _ = (𝟙 U ⊗ₘ h₀) ⊗ₘ 𝟙 R := by rw [h1]
    _ = _ := id_tensorHom_id_assoc U h₀ R

/-- `Σ_{f,g} = (blockInterchange f g).inv` (the swap "f first → g first"), from `blockInterchange_eq_interchanger_symm`. -/
theorem interchanger_hom_eq_blockInterchange_inv {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (interchanger f g).hom = (blockInterchange f g).inv := by
  rw [blockInterchange_eq_interchanger_symm]; rfl

/-- The source 1-cells of D2: the window with `f` first, whiskered by the cast partners `β₁`, `β₂`, is the window of `β₁ ≫ k ≫ β₂`. -/
theorem swap_conj_src_eq {A A' Y₁ Y₂ Y₃ Y₄ : B} (f : A ⟶ A') {β₁ : Y₁ ⟶ Y₂} {k : Y₂ ⟶ Y₃} {β₂ : Y₃ ⟶ Y₄}
    (hβ₁ : IsCastIso (blockInterchange f β₁)) :
    (𝟙 A ⊗ₘ β₁) ≫ ((f ⊗ₘ 𝟙 Y₂) ≫ (𝟙 A' ⊗ₘ k)) ≫ (𝟙 A' ⊗ₘ β₂) = (f ⊗ₘ 𝟙 Y₁) ≫ (𝟙 A' ⊗ₘ (β₁ ≫ k ≫ β₂)) := by
  obtain ⟨e₁, -⟩ := hβ₁
  rw [id_tensorHom_comp, id_tensorHom_comp]
  simp only [Bicategory.Strict.assoc]
  rw [← Bicategory.Strict.assoc, e₁]
  simp only [Bicategory.Strict.assoc]

/-- The target 1-cells of D2. -/
theorem swap_conj_tgt_eq {A A' Y₁ Y₂ Y₃ Y₄ : B} (f : A ⟶ A') {β₁ : Y₁ ⟶ Y₂} {k : Y₂ ⟶ Y₃} {β₂ : Y₃ ⟶ Y₄}
    (hβ₂ : IsCastIso (blockInterchange f β₂)) :
    (𝟙 A ⊗ₘ β₁) ≫ ((𝟙 A ⊗ₘ k) ≫ (f ⊗ₘ 𝟙 Y₃)) ≫ (𝟙 A' ⊗ₘ β₂) = (𝟙 A ⊗ₘ (β₁ ≫ k ≫ β₂)) ≫ (f ⊗ₘ 𝟙 Y₄) := by
  obtain ⟨e₂, -⟩ := hβ₂
  rw [id_tensorHom_comp, id_tensorHom_comp]
  simp only [Bicategory.Strict.assoc]
  conv_rhs => rw [← Bicategory.Strict.assoc, e₂]
  simp only [Bicategory.Strict.assoc]

/-- **D2 (general form): the swap cell of `f` with `k`, whiskered by cast partners `β₁`, `β₂` of `f` (braid words, casts), is the swap cell of
`f` with `β₁ ≫ k ≫ β₂`** — (C, right) twice, the two outer interchangers casts. -/
theorem swap_conj_cast_partners {A A' Y₁ Y₂ Y₃ Y₄ : B} (f : A ⟶ A') {β₁ : Y₁ ⟶ Y₂} (k : Y₂ ⟶ Y₃) {β₂ : Y₃ ⟶ Y₄}
    (hβ₁ : IsCastIso (blockInterchange f β₁)) (hβ₂ : IsCastIso (blockInterchange f β₂)) :
    (𝟙 A ⊗ₘ β₁) ◁ ((blockInterchange f k).inv ▷ (𝟙 A' ⊗ₘ β₂)) =
      eqToHom (swap_conj_src_eq f hβ₁) ≫ (blockInterchange f (β₁ ≫ k ≫ β₂)).inv ≫ eqToHom (swap_conj_tgt_eq f hβ₂).symm := by
  have h1 : (blockInterchange f β₁).inv = eqToHom hβ₁.inv.choose := hβ₁.inv.eq_eqToHom
  have h2 : (blockInterchange f β₂).inv = eqToHom hβ₂.inv.choose := hβ₂.inv.eq_eqToHom
  rw [← interchanger_hom_eq_blockInterchange_inv f (β₁ ≫ k ≫ β₂), interchanger_comp_right_eqToHom, interchanger_comp_right_eqToHom,
    interchanger_hom_eq_blockInterchange_inv, interchanger_hom_eq_blockInterchange_inv, interchanger_hom_eq_blockInterchange_inv, h1, h2]
  simp only [Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom, whiskerLeft_comp, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- A 1-cell conjugated by the block braids acts under the block: `b_{U,Y} ≫ (s ⊗ 𝟙 U) ≫ b_{Y',U} = 𝟙 U ⊗ s` (QS.2, `braid_braid_eq_id`). -/
theorem braid_comp_tensorHom_id_comp_braid {U Y Y' : B} (s : Y ⟶ Y') : braid U Y ≫ (s ⊗ₘ 𝟙 U) ≫ braid Y' U = 𝟙 U ⊗ₘ s := by
  rw [← Bicategory.Strict.assoc, ← braid_natural_id_fst s, Bicategory.Strict.assoc, braid_braid_eq_id, Bicategory.Strict.comp_id]

/-- Whiskering by a 1-cell equal to the identity is a cast conjugation. -/
theorem whiskerRight_eq_id_cast {a b : B} {f g : a ⟶ b} (η : f ⟶ g) {u : b ⟶ b} (hu : u = 𝟙 b) :
    η ▷ u = eqToHom (by rw [hu, Bicategory.Strict.comp_id]) ≫ η ≫ eqToHom (by rw [hu, Bicategory.Strict.comp_id]) := by
  subst hu
  simp only [Bicategory.whiskerRight_id, Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv]

/-- Two right whiskerings are one, through the strictness casts. -/
theorem whiskerRight_whiskerRight_cast {a b c d : B} {f g : a ⟶ b} (η : f ⟶ g) (u : b ⟶ c) (v : c ⟶ d) :
    (η ▷ u) ▷ v = eqToHom (Bicategory.Strict.assoc f u v) ≫ η ▷ (u ≫ v) ≫ eqToHom (Bicategory.Strict.assoc g u v).symm := by
  rw [Bicategory.whiskerRight_comp, Bicategory.Strict.associator_eqToIso, Bicategory.Strict.associator_eqToIso]
  simp only [eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- A left whiskering of a right whiskering is the right whiskering of the left one, through the strictness casts. -/
theorem whiskerLeft_whiskerRight_cast {a b c d : B} (u : a ⟶ b) {f g : b ⟶ c} (η : f ⟶ g) (v : c ⟶ d) :
    u ◁ (η ▷ v) = eqToHom (Bicategory.Strict.assoc u f v).symm ≫ (u ◁ η) ▷ v ≫ eqToHom (Bicategory.Strict.assoc u g v) := by
  rw [Bicategory.whisker_assoc, Bicategory.Strict.associator_eqToIso, Bicategory.Strict.associator_eqToIso]
  simp only [eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- **D1 (general form): a 2-cell `θ` on the strands `Y`, whiskered by the braids moving the block `U` from the top to the bottom and back, is
`𝟙 U ⊗ θ`** — (F, right strand) `id_tensor_map₂_whiskerRight_braid`, then `braid_braid_eq_id`. -/
theorem braid_whiskerLeft_tensorHom_id_whiskerRight_braid {U Y Y' : B} {s t : Y ⟶ Y'} (θ : s ⟶ t) :
    braid U Y ◁ ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 U)) ▷ braid Y' U) =
      eqToHom (braid_comp_tensorHom_id_comp_braid s) ≫ (tensorFun B).map₂ (𝟙 (𝟙 U) ×ₘ θ) ≫
        eqToHom (braid_comp_tensorHom_id_comp_braid t).symm := by
  have F := id_tensor_map₂_whiskerRight_braid (X := U) θ
  have F' : braid U Y ◁ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 U)) =
      eqToHom (braid_natural_id_fst s).symm ≫ (tensorFun B).map₂ (𝟙 (𝟙 U) ×ₘ θ) ▷ braid U Y' ≫ eqToHom (braid_natural_id_fst t) := by
    rw [F]; simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [whiskerLeft_whiskerRight_cast, F', Bicategory.comp_whiskerRight, Bicategory.comp_whiskerRight, Bicategory.eqToHom_whiskerRight,
    Bicategory.eqToHom_whiskerRight, whiskerRight_whiskerRight_cast, whiskerRight_eq_id_cast _ (braid_braid_eq_id U Y')]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

end Depth

/-- **The swap cell of a window is the whiskered standard swap of ANY layout** (B4, `sigma_swap_layout_independent`) whose pair is the
events at `i`, `i + 1` (given as `c`, `d` with the equations, so that the lemma applies at `swapPos ℓ i'` as well). -/
theorem swapCellSp_eq_of_layout {I : Interp r B} {ℓ : Order n} {sp : Spelling I ℓ} {i : Pos n} {sp' : Spelling I (swapPos ℓ i)}
    (W : SwapWindow sp i sp') {c d : Ev n} (hc : ℓ i.castSucc = c) (hd : ℓ i.succ = d) {ρ : List (Strand m)}
    {P : tensorStrands I.obj r.wordIn ⟶ tensorStrands I.obj (windowIn (r := r) c d ρ)}
    {S : tensorStrands I.obj (windowOut (r := r) c d ρ) ⟶ tensorStrands I.obj r.wordOut}
    (hP : IsSpelledBy I ((orderList ℓ).take i.val) P) (hS : IsSpelledBy I ((orderList ℓ).drop (i.val + 2)) S)
    (disj₁ : ∀ s ∈ r.outputs c, s ∉ r.inputs d) (disj₂ : ∀ s ∈ r.outputs d, s ∉ r.inputs c)
    (e₁ : sp.eval = P ≫ windowFirst I c d ρ ≫ S) (e₂ : sp'.eval = P ≫ windowSecond I c d ρ ≫ S) :
    swapCellSp W = eqToHom e₁ ≫ (P ◁ (standardSwap I c d ρ ▷ S)) ≫ eqToHom e₂.symm := by
  subst hc hd
  exact sigma_swap_layout_independent W ⟨ρ, P, S, hP, hS, disj₁, disj₂, e₁, e₂⟩

end Cattrace.MonoidalBicategory.NecklaceSigma
