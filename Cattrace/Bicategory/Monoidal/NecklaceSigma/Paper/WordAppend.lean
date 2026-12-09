import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.PaperWord

/-!
# The core-instance encoding kit: concatenation of paper words

`PWord.append`, structural on the first word, so that a core's word equals any of its decompositions `p.append (.ev e₁ l₁ (.ev e₂ l₂ q))`
by `rfl`; its events, evaluation and stackings. Node `lem_necklace_sigma_kit_windows` (layer W's `Window.ofWords` splits a word so).
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma.Paper

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
open scoped Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {n m : ℕ} {r : Routing n m}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- Two paper words concatenated (structural on the first). -/
def PWord.append {J : PaperInterp r B} : ∀ {σ τ υ : List (Strand m)}, PWord J σ τ → PWord J τ υ → PWord J σ υ
  | _, _, _, .nil _, w' => w'
  | _, _, _, .ev e l w, w' => .ev e l (PWord.append w w')
  | _, _, _, .brd f hf w, w' => .brd f hf (PWord.append w w')

theorem PWord.events_append {J : PaperInterp r B} {σ τ υ : List (Strand m)} (w : PWord J σ τ) (w' : PWord J τ υ) :
    (w.append w').events = w.events ++ w'.events := by
  induction w with
  | nil σ => rfl
  | ev e l w ih => rw [PWord.append, PWord.events, PWord.events, ih, List.cons_append]
  | brd f hf w ih => rw [PWord.append, PWord.events, PWord.events, ih]

theorem PWord.eval_append {J : PaperInterp r B} {σ τ υ : List (Strand m)} (w : PWord J σ τ) (w' : PWord J τ υ) :
    (w.append w').eval = w.eval ≫ w'.eval := by
  induction w with
  | nil σ => rw [PWord.append, PWord.eval_nil, Category.id_comp]
  | ev e l w ih => rw [PWord.append, PWord.eval_ev, PWord.eval_ev, ih, Category.assoc]
  | brd f hf w ih => rw [PWord.append, PWord.eval_brd, PWord.eval_brd, ih, Category.assoc]

/-- A stacking of the first word is a stacking of the concatenation. -/
theorem PWord.mem_stacks_append_left {J : PaperInterp r B} {σ τ υ : List (Strand m)} (w : PWord J σ τ) (w' : PWord J τ υ)
    {s : List (Strand m)} (hs : s ∈ w.stacks) : s ∈ (w.append w').stacks := by
  induction w with
  | nil σ =>
    rw [PWord.stacks, List.mem_singleton] at hs
    subst hs; exact PWord.start_mem_stacks w'
  | ev e l w ih =>
    rw [PWord.stacks, List.mem_cons] at hs
    rw [PWord.append, PWord.stacks, List.mem_cons]
    exact hs.imp id (ih w')
  | brd f hf w ih =>
    rw [PWord.stacks, List.mem_cons] at hs
    rw [PWord.append, PWord.stacks, List.mem_cons]
    exact hs.imp id (ih w')

/-- A stacking of the second word is a stacking of the concatenation. -/
theorem PWord.mem_stacks_append_right {J : PaperInterp r B} {σ τ υ : List (Strand m)} (w : PWord J σ τ) (w' : PWord J τ υ)
    {s : List (Strand m)} (hs : s ∈ w'.stacks) : s ∈ (w.append w').stacks := by
  induction w with
  | nil σ => exact hs
  | ev e l w ih => rw [PWord.append, PWord.stacks, List.mem_cons]; exact Or.inr (ih w' hs)
  | brd f hf w ih => rw [PWord.append, PWord.stacks, List.mem_cons]; exact Or.inr (ih w' hs)

end Cattrace.MonoidalBicategory.NecklaceSigma.Paper
