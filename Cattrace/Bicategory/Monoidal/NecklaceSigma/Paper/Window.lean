import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.Spelling
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.WordAppend

/-!
# The core-instance encoding kit, layer W (module 3): the carrier window of a Σ step between two paper words

`Window.ofWords`: a core's Σ step exchanges two consecutive event letters, `p.append (.ev e₁ l₁ (.ev e₂ l₂ q))` to
`p.append (.ev e₂ l₂' (.ev e₁ l₁' q))`; the carrier's `SwapWindow` between their spellings at the position `i = |p.events|` has the
rest `ρ` (the strands of neither event, emitted), prefix `(toChain p).eval` then the braid word onto the standard layout `windowIn`,
suffix the braid word from `windowOut` then `(toChain q).eval`, spelled by `Chain.withEnd`/`Chain.withStart`; its two evaluation equations
are S0 (`Chain.eval_eq`) between the word's chain and the window chain (`windowFirst_isSpelledBy`/`windowSecond_isSpelledBy`). All
hypotheses are closed facts the core decides. Node `lem_necklace_sigma_kit_windows`; written against G2's eval_eq/nil Formal (d40796a4).
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma.Paper

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
open scoped Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {n m : ℕ} {r : Routing n m}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

theorem drop_append_length_add {α : Type} (l₁ l₂ : List α) (k : ℕ) : (l₁ ++ l₂).drop (l₁.length + k) = l₂.drop k := by
  induction l₁ with
  | nil => simp
  | cons a l ih => rw [List.cons_append, List.length_cons, Nat.add_right_comm, List.drop_succ_cons, ih]

/-- THE WINDOW OF A Σ STEP (W3). -/
def Window.ofWords {J : PaperInterp r B} {ℓ : Order n} {i : Pos n} {e₁ e₂ : Ev n} {α τ₁ τ₂ ω : List (Strand m)}
    (p : PWord J r.wordIn α)
    (l₁ : Letter J.obj (r.inputs e₁) (r.outputs e₁) (J.pcell e₁) α τ₁) (l₂ : Letter J.obj (r.inputs e₂) (r.outputs e₂) (J.pcell e₂) τ₁ ω)
    (l₂' : Letter J.obj (r.inputs e₂) (r.outputs e₂) (J.pcell e₂) α τ₂) (l₁' : Letter J.obj (r.inputs e₁) (r.outputs e₁) (J.pcell e₁) τ₂ ω)
    (q : PWord J ω r.wordOut)
    (h : (p.append (.ev e₁ l₁ (.ev e₂ l₂ q))).events = orderList ℓ) (hn : ∀ s ∈ (p.append (.ev e₁ l₁ (.ev e₂ l₂ q))).stacks, List.Nodup s)
    (h' : (p.append (.ev e₂ l₂' (.ev e₁ l₁' q))).events = orderList (swapPos ℓ i))
    (hn' : ∀ s ∈ (p.append (.ev e₂ l₂' (.ev e₁ l₁' q))).stacks, List.Nodup s)
    (hi : i.val = p.events.length) (he₁ : ℓ i.castSucc = e₁) (he₂ : ℓ i.succ = e₂)
    (ρ : List (Strand m)) (hα : α.Perm (windowIn (r := r) e₁ e₂ ρ)) (hω : ω.Perm (windowOut (r := r) e₁ e₂ ρ))
    (hin : (windowIn (r := r) e₁ e₂ ρ).Nodup) (hout : (windowOut (r := r) e₁ e₂ ρ).Nodup)
    (disj₁ : ∀ s ∈ r.outputs e₁, s ∉ r.inputs e₂) (disj₂ : ∀ s ∈ r.outputs e₂, s ∉ r.inputs e₁) :
    SwapWindow (Spelling.ofPaper (p.append (.ev e₁ l₁ (.ev e₂ l₂ q))) h hn) i
      (Spelling.ofPaper (p.append (.ev e₂ l₂' (.ev e₁ l₁' q))) h' hn') := by
  subst he₁ he₂
  exact {
  ρ := ρ
  prefix_ := (PWord.toChain p).eval ≫ permCell J.toInterp.obj hα hin
  suffix_ := permCell J.toInterp.obj hω.symm (hω.nodup_iff.2 hout) ≫ (PWord.toChain q).eval
  prefix_spelled := by
    have hp : ∀ s ∈ p.stacks, List.Nodup s := fun s hs => hn s (PWord.mem_stacks_append_left _ _ hs)
    have ht : (orderList ℓ).take i.val = p.events := by rw [← h, PWord.events_append, hi, List.take_left]
    rw [ht]
    exact IsSpelledBy.comp_word ⟨_, PWord.toChain_wf p, PWord.toChain_nodup p hp, rfl⟩ (permCell_isBraidWord _ _ _) hin
  suffix_spelled := by
    have hq : ∀ s ∈ q.stacks, List.Nodup s := fun s hs =>
      hn s (PWord.mem_stacks_append_right _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs)))
    have hd : (orderList ℓ).drop (i.val + 2) = q.events := by rw [← h, PWord.events_append, hi, drop_append_length_add]; rfl
    rw [hd]
    exact IsSpelledBy.word_comp (permCell_isBraidWord _ _ _) hout ⟨_, PWord.toChain_wf q, PWord.toChain_nodup q hq, rfl⟩
  disj₁ := disj₁
  disj₂ := disj₂
  eval_first := by
    have hp : ∀ s ∈ p.stacks, List.Nodup s := fun s hs => hn s (PWord.mem_stacks_append_left _ _ hs)
    have hq : ∀ s ∈ q.stacks, List.Nodup s := fun s hs =>
      hn s (PWord.mem_stacks_append_right _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs)))
    obtain ⟨cW, hwf, hnd, hev⟩ := windowFirst_isSpelledBy J.toInterp _ _ ρ hin hout disj₁
    have hpw : (p.append (.ev _ l₁ (.ev _ l₂ q))).events = p.events ++ ([ℓ i.castSucc, ℓ i.succ] ++ q.events) := by
      rw [PWord.events_append]; rfl
    have key := Chain.eval_eq (chainCastEvents hpw (PWord.toChain _))
      (Chain.append ((PWord.toChain p).withEnd (permCell J.toInterp.obj hα hin))
        (Chain.append cW ((PWord.toChain q).withStart (permCell J.toInterp.obj hω.symm (hω.nodup_iff.2 hout)))))
      (chainCastEvents_wf _ _ (PWord.toChain_wf _))
      (Chain.WF.append ((PWord.toChain_wf p).withEnd (permCell_isBraidWord _ _ _))
        (Chain.WF.append hwf (Chain.WF.withStart (permCell_isBraidWord _ _ _) (PWord.toChain_wf q))))
      (chainCastEvents_nodup _ _ (PWord.toChain_nodup _ hn))
      (Chain.Nodup.append ((PWord.toChain_nodup p hp).withEnd _ hin)
        (Chain.Nodup.append hnd (Chain.Nodup.withStart _ hout (PWord.toChain_nodup q hq))))
    rw [chainCastEvents_eval, Chain.append_eval, Chain.append_eval, Chain.withEnd_eval, Chain.withStart_eval, ← hev] at key
    show (chainCastEvents h (PWord.toChain _)).eval = _
    rw [chainCastEvents_eval, key]
  eval_second := by
    have hp : ∀ s ∈ p.stacks, List.Nodup s := fun s hs => hn' s (PWord.mem_stacks_append_left _ _ hs)
    have hq : ∀ s ∈ q.stacks, List.Nodup s := fun s hs =>
      hn' s (PWord.mem_stacks_append_right _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs)))
    obtain ⟨cW, hwf, hnd, hev⟩ := windowSecond_isSpelledBy J.toInterp _ _ ρ hin hout disj₂
    have hpw : (p.append (.ev _ l₂' (.ev _ l₁' q))).events = p.events ++ ([ℓ i.succ, ℓ i.castSucc] ++ q.events) := by
      rw [PWord.events_append]; rfl
    have key := Chain.eval_eq (chainCastEvents hpw (PWord.toChain _))
      (Chain.append ((PWord.toChain p).withEnd (permCell J.toInterp.obj hα hin))
        (Chain.append cW ((PWord.toChain q).withStart (permCell J.toInterp.obj hω.symm (hω.nodup_iff.2 hout)))))
      (chainCastEvents_wf _ _ (PWord.toChain_wf _))
      (Chain.WF.append ((PWord.toChain_wf p).withEnd (permCell_isBraidWord _ _ _))
        (Chain.WF.append hwf (Chain.WF.withStart (permCell_isBraidWord _ _ _) (PWord.toChain_wf q))))
      (chainCastEvents_nodup _ _ (PWord.toChain_nodup _ hn'))
      (Chain.Nodup.append ((PWord.toChain_nodup p hp).withEnd _ hin)
        (Chain.Nodup.append hnd (Chain.Nodup.withStart _ hout (PWord.toChain_nodup q hq))))
    rw [chainCastEvents_eval, Chain.append_eval, Chain.append_eval, Chain.withEnd_eval, Chain.withStart_eval, ← hev] at key
    show (chainCastEvents h' (PWord.toChain _)).eval = _
    rw [chainCastEvents_eval, key] }

end Cattrace.MonoidalBicategory.NecklaceSigma.Paper
