import Cattrace.Bicategory.Monoidal.NecklaceSigma.Formal
import Cattrace.Bicategory.Monoidal.NecklaceSigma.JumpCross

/-!
# The core-instance encoding kit, layer P: the engine's paper words as spellings (node `lem_necklace_sigma_core_instance_kit`)

Piece 1 — the data. The paper's 0-cells `paperObj` (top strand bare), a cast-free `PaperInterp` (the events' cells as the paper
writes them) with its carrier `Interp`, and `Letter`: an event's cell in one of the eight placement idioms of the engine, under
`k` wrappers `𝟙 (obj s) ⊗ₘ (·)` (`Letter.under`), whose `eval` is letter for letter the engine's text. Contract:
`lean/.sandbox/G3/core_rcR_sideA_RA/kit/INTERFACE.md` v4 (98f175e5). Quasistrict `B` throughout, as the carrier (`Formal.lean`).
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma.Paper

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
  Cattrace.BraidedMonoidalBicategory
open scoped Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {n m : ℕ}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The paper's tensor word of a nonempty stacking read from the strand `s` upwards: `obj s ⊗ (obj t ⊗ (… ⊗ obj z))`, the top strand bare.
Reducible (`abbrev`, like the carrier's `nestObj`): `simp`'s `Category.comp_id`/`assoc` and its `rfl` close must see through it on concrete stackings. -/
abbrev nestTop (obj : Strand m → B) (s : Strand m) : List (Strand m) → B
  | [] => obj s
  | t :: τ => obj s ⊗ nestTop obj t τ

/-- The paper's 0-cell of a stacking (bottom strand first): `[] ↦ unitObj B`, otherwise `nestTop` — NO inner unit, unlike the
carrier's `tensorStrands`. Reducible, as `nestTop`. -/
abbrev paperObj (obj : Strand m → B) : List (Strand m) → B
  | [] => unitObj B
  | s :: τ => nestTop obj s τ

theorem nestTop_eq_nestObj (obj : Strand m → B) (τ : List (Strand m)) :
    ∀ s : Strand m, nestTop obj s τ = nestObj ((s :: τ).map obj) (unitObj B) := by
  induction τ with
  | nil => intro s; exact (tensorObj_unit (obj s)).symm
  | cons t τ ih =>
    intro s
    show obj s ⊗ nestTop obj t τ = obj s ⊗ nestObj ((t :: τ).map obj) (unitObj B)
    rw [ih t]

/-- The paper's word and the carrier's inner-unit word of a stacking are the same 0-cell (strict unit `tensorObj_unit`). -/
theorem paperObj_eq_tensorStrands (obj : Strand m → B) (σ : List (Strand m)) : paperObj obj σ = tensorStrands obj σ := by
  cases σ with
  | nil => rfl
  | cons s τ => exact nestTop_eq_nestObj obj τ s

/-- A paper interpretation of a routing: the strands' 0-cells and each event's 1-cell AS THE PAPER WRITES IT, between `paperObj`s
(`d.coev : unitObj B ⟶ A ⊗ d.dual`, `d.ev`, a box `M : A ⟶ A`, …). A core defines `pcell` by a `match` on its concrete events, so
that every branch's expected type reduces to the paper's and NO cast is written. -/
structure PaperInterp (r : Routing n m) (B : Type u) [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] where
  obj : Strand m → B
  pcell : ∀ e : Ev n, paperObj obj (r.inputs e) ⟶ paperObj obj (r.outputs e)

variable {r : Routing n m}

/-- The carrier's interpretation of a paper interpretation: the same cells between the inner-unit words. -/
def PaperInterp.toInterp (J : PaperInterp r B) : Interp r B where
  obj := J.obj
  cell e := eqToHom (paperObj_eq_tensorStrands J.obj _).symm ≫ J.pcell e ≫ eqToHom (paperObj_eq_tensorStrands J.obj _)

/-- One wrapper `𝟙 (obj s) ⊗ₘ (·)` on a 1-cell between the paper words of two NONEMPTY stackings (on `s :: σ` the paper's word is
`obj s ⊗ paperObj σ` only when `σ ≠ []`). -/
def whiskerNest (obj : Strand m → B) (s : Strand m) : {σ τ : List (Strand m)} → σ ≠ [] → τ ≠ [] →
    (paperObj obj σ ⟶ paperObj obj τ) → (paperObj obj (s :: σ) ⟶ paperObj obj (s :: τ))
  | _ :: _, _ :: _, _, _, f => 𝟙 (obj s) ⊗ₘ f
  | [], _, h, _, _ => absurd rfl h
  | _ :: _, [], _, h, _ => absurd rfl h

/-- The eight placement idioms of the engine's letters (emitters classify letters by them; `Letter`'s constructors carry them). -/
inductive Idiom | bottomSrc | topSrc | bareSrc | bottomSink | topSink | bareSink | box | topBox
  deriving DecidableEq, Repr

/-- A LETTER of a paper word: an event's cell `c : paperObj ins ⟶ paperObj outs` in one of the eight idioms, on the stacking `σ`
(bottom first), producing the stacking `τ`; `under s` is one wrapper `𝟙 (obj s) ⊗ₘ (·)` (the depth `k` = the number of wrappers;
bottom idioms act on the strands at indices `k, k+1, …`, `topSrc` inserts above the strand at `k`, `topSink` consumes the two strands
above it, `topBox` acts ON it). The indices fix the shapes: a source has no inputs and two outputs, a sink two inputs and no
outputs, a box one and one. A fused composite letter is NOT a letter: the core inlines its factors (INTERFACE v4, Q-d). -/
inductive Letter (obj : Strand m → B) : (ins outs : List (Strand m)) → (paperObj obj ins ⟶ paperObj obj outs) →
    List (Strand m) → List (Strand m) → Type (max u v)
  | bottomSrc (z₁ z₂ r : Strand m) (ρ : List (Strand m)) (c : paperObj obj [] ⟶ paperObj obj [z₁, z₂]) :
      Letter obj [] [z₁, z₂] c (r :: ρ) (z₁ :: z₂ :: r :: ρ)
  | topSrc (z z₁ z₂ : Strand m) (c : paperObj obj [] ⟶ paperObj obj [z₁, z₂]) : Letter obj [] [z₁, z₂] c [z] [z, z₁, z₂]
  | bareSrc (z₁ z₂ : Strand m) (c : paperObj obj [] ⟶ paperObj obj [z₁, z₂]) : Letter obj [] [z₁, z₂] c [] [z₁, z₂]
  | bottomSink (y₁ y₂ r : Strand m) (ρ : List (Strand m)) (c : paperObj obj [y₁, y₂] ⟶ paperObj obj []) :
      Letter obj [y₁, y₂] [] c (y₁ :: y₂ :: r :: ρ) (r :: ρ)
  | topSink (z y₁ y₂ : Strand m) (c : paperObj obj [y₁, y₂] ⟶ paperObj obj []) : Letter obj [y₁, y₂] [] c [z, y₁, y₂] [z]
  | bareSink (y₁ y₂ : Strand m) (c : paperObj obj [y₁, y₂] ⟶ paperObj obj []) : Letter obj [y₁, y₂] [] c [y₁, y₂] []
  | box (x x' r : Strand m) (ρ : List (Strand m)) (c : paperObj obj [x] ⟶ paperObj obj [x']) :
      Letter obj [x] [x'] c (x :: r :: ρ) (x' :: r :: ρ)
  | topBox (x x' : Strand m) (c : paperObj obj [x] ⟶ paperObj obj [x']) : Letter obj [x] [x'] c [x] [x']
  | under (s : Strand m) {ins outs : List (Strand m)} {c : paperObj obj ins ⟶ paperObj obj outs} {σ τ : List (Strand m)}
      (hσ : σ ≠ []) (hτ : τ ≠ []) (l : Letter obj ins outs c σ τ) : Letter obj ins outs c (s :: σ) (s :: τ)

/-- The TEXT of a letter: exactly the engine's 1-cell for its idiom (`lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc`, `runitInv z ≫ (𝟙 z ⊗ₘ S)`,
`assocInv ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R`, `(𝟙 z ⊗ₘ F) ≫ runit z`, `M ⊗ₘ 𝟙 R`, bare letters), under its wrappers. -/
def Letter.eval {obj : Strand m → B} : ∀ {ins outs : List (Strand m)} {c : paperObj obj ins ⟶ paperObj obj outs}
    {σ τ : List (Strand m)}, Letter obj ins outs c σ τ → (paperObj obj σ ⟶ paperObj obj τ)
  | _, _, _, _, _, .bottomSrc z₁ z₂ r ρ c =>
      lunitInv (paperObj obj (r :: ρ)) ≫ (c ⊗ₘ 𝟙 (paperObj obj (r :: ρ))) ≫ assoc (obj z₁) (obj z₂) (paperObj obj (r :: ρ))
  | _, _, _, _, _, .topSrc z _ _ c => runitInv (obj z) ≫ (𝟙 (obj z) ⊗ₘ c)
  | _, _, _, _, _, .bareSrc _ _ c => c
  | _, _, _, _, _, .bottomSink y₁ y₂ r ρ c =>
      assocInv (obj y₁) (obj y₂) (paperObj obj (r :: ρ)) ≫ (c ⊗ₘ 𝟙 (paperObj obj (r :: ρ))) ≫ lunit (paperObj obj (r :: ρ))
  | _, _, _, _, _, .topSink z _ _ c => (𝟙 (obj z) ⊗ₘ c) ≫ runit (obj z)
  | _, _, _, _, _, .bareSink _ _ c => c
  | _, _, _, _, _, .box _ _ r ρ c => c ⊗ₘ 𝟙 (paperObj obj (r :: ρ))
  | _, _, _, _, _, .topBox _ _ c => c
  | _, _, _, _, _, .under s hσ hτ l => whiskerNest obj s hσ hτ l.eval

/-- The depth of a letter: its number of wrappers. -/
def Letter.depth {obj : Strand m → B} : ∀ {ins outs : List (Strand m)} {c : paperObj obj ins ⟶ paperObj obj outs}
    {σ τ : List (Strand m)}, Letter obj ins outs c σ τ → ℕ
  | _, _, _, _, _, .under _ _ _ l => l.depth + 1
  | _, _, _, _, _, _ => 0

/-- The idiom of a letter. -/
def Letter.idiom {obj : Strand m → B} : ∀ {ins outs : List (Strand m)} {c : paperObj obj ins ⟶ paperObj obj outs}
    {σ τ : List (Strand m)}, Letter obj ins outs c σ τ → Idiom
  | _, _, _, _, _, .bottomSrc _ _ _ _ _ => .bottomSrc
  | _, _, _, _, _, .topSrc _ _ _ _ => .topSrc
  | _, _, _, _, _, .bareSrc _ _ _ => .bareSrc
  | _, _, _, _, _, .bottomSink _ _ _ _ _ => .bottomSink
  | _, _, _, _, _, .topSink _ _ _ _ => .topSink
  | _, _, _, _, _, .bareSink _ _ _ => .bareSink
  | _, _, _, _, _, .box _ _ _ _ _ => .box
  | _, _, _, _, _, .topBox _ _ _ => .topBox
  | _, _, _, _, _, .under _ _ _ l => l.idiom


/-! ### Piece 2 — paper words -/

/-- A PAPER WORD over `J` from the stacking `σ` to the stacking `υ`: event letters (`ev`), braid block letters (`brd`: the paper's
braid 1-cell `f` as it stands — an adjacent crossing at depth `k`, or a block braid — with the adjacent-letter word `bw` certifying
it: `hf` says `f` IS the carrier's `arrWordCell` word between the `paperObj` casts, so the chain's braid cells are `IsBraidWord`),
and `nil`. Identity slot letters are no letters (erased); fused composite letters are inlined by the core. `PWord.eval` is letter
for letter the engine's text: a core proves `kXWord0 d M N P = pw.eval` by `simp only [Category.assoc, Category.comp_id, …]`.
`hf` is EXISTENTIAL (`IsBraidWord` of the carrier, as `Chain.WF` needs): an adjacent crossing cites the kit's `isBraidWord_paperCross`,
a block braid the carrier's `IsBraidWord.blockBraid` through the kit's cast wrapper (G3 LB's point (1), 2026-11-17 19:28Z). -/
inductive PWord (J : PaperInterp r B) : List (Strand m) → List (Strand m) → Type (max u v)
  | nil (σ : List (Strand m)) : PWord J σ σ
  | ev {σ τ υ : List (Strand m)} (e : Ev n) (l : Letter J.obj (r.inputs e) (r.outputs e) (J.pcell e) σ τ) (w : PWord J τ υ) :
      PWord J σ υ
  | brd {σ σ' υ : List (Strand m)} (f : paperObj J.obj σ ⟶ paperObj J.obj σ')
      (hf : IsBraidWord J.obj (eqToHom (paperObj_eq_tensorStrands J.obj σ).symm ≫ f ≫ eqToHom (paperObj_eq_tensorStrands J.obj σ')))
      (w : PWord J σ' υ) : PWord J σ υ

/-- The 1-cell of a paper word: its letters composed, the engine's text. -/
def PWord.eval {J : PaperInterp r B} : ∀ {σ τ : List (Strand m)}, PWord J σ τ → (paperObj J.obj σ ⟶ paperObj J.obj τ)
  | _, _, .nil _ => 𝟙 _
  | _, _, .ev _ l w => l.eval ≫ w.eval
  | _, _, .brd f _ w => f ≫ w.eval

/-- The events of a paper word, in order. -/
def PWord.events {J : PaperInterp r B} : ∀ {σ τ : List (Strand m)}, PWord J σ τ → List (Ev n)
  | _, _, .nil _ => []
  | _, _, .ev e _ w => e :: w.events
  | _, _, .brd _ _ w => w.events

/-- Every stacking of a paper word, the start included (for the `Nodup` decision). -/
def PWord.stacks {J : PaperInterp r B} : ∀ {σ τ : List (Strand m)}, PWord J σ τ → List (List (Strand m))
  | σ, _, .nil _ => [σ]
  | σ, _, .ev _ _ w => σ :: w.stacks
  | σ, _, .brd _ _ w => σ :: w.stacks

/-- The number of letters (events and braid blocks). -/
def PWord.length {J : PaperInterp r B} : ∀ {σ τ : List (Strand m)}, PWord J σ τ → ℕ
  | _, _, .nil _ => 0
  | _, _, .ev _ _ w => w.length + 1
  | _, _, .brd _ _ w => w.length + 1

@[simp] theorem PWord.eval_nil {J : PaperInterp r B} (σ : List (Strand m)) : (PWord.nil (J := J) σ).eval = 𝟙 _ := rfl
@[simp] theorem PWord.eval_ev {J : PaperInterp r B} {σ τ υ : List (Strand m)} (e : Ev n)
    (l : Letter J.obj (r.inputs e) (r.outputs e) (J.pcell e) σ τ) (w : PWord J τ υ) : (PWord.ev e l w).eval = l.eval ≫ w.eval := rfl
@[simp] theorem PWord.eval_brd {J : PaperInterp r B} {σ σ' υ : List (Strand m)} (f : paperObj J.obj σ ⟶ paperObj J.obj σ')
    (hf : IsBraidWord J.obj (eqToHom (paperObj_eq_tensorStrands J.obj σ).symm ≫ f ≫ eqToHom (paperObj_eq_tensorStrands J.obj σ')))
    (w : PWord J σ' υ) : (PWord.brd f hf w).eval = f ≫ w.eval := rfl


/-! ### Piece 3a — the kit's braid words (shifted words, block rotations) and the chain of a paper word -/

/-- A word shifted one strand up acts under the bottom strand. -/
theorem applyWord_map_succ {α : Type} (s : α) (σ : List α) (w : List ℕ) :
    applyWord (s :: σ) (w.map Nat.succ) = s :: applyWord σ w := by
  induction w generalizing σ with
  | nil => rfl
  | cons k w ih => exact ih (swapAdj k σ)

/-- The braid cell of a shifted word is the cell of the word under `𝟙 (obj s) ⊗ₘ ·` (Gray: `id_tensorHom_comp`). -/
theorem arrWordCell_map_succ (obj : Strand m → B) (s : Strand m) (σ : List (Strand m)) (w : List ℕ) :
    arrWordCell obj (s :: σ) (w.map Nat.succ) =
      (𝟙 (obj s) ⊗ₘ arrWordCell obj σ w) ≫ eqToHom (congrArg (tensorStrands obj) (applyWord_map_succ s σ w).symm) := by
  induction w generalizing σ with
  | nil =>
    show 𝟙 (tensorStrands obj (s :: σ)) = (𝟙 (obj s) ⊗ₘ 𝟙 (tensorStrands obj σ)) ≫ eqToHom _
    exact (id_tensorHom_id _ _).symm.trans (Category.comp_id _).symm
  | cons k w ih =>
    show (𝟙 (obj s) ⊗ₘ letterCell obj k σ) ≫ arrWordCell obj (s :: swapAdj k σ) (w.map Nat.succ) = _
    rw [ih, ← Category.assoc, ← id_tensorHom_comp]
    rfl

/-- The word moving a block of `a` strands from height `k` to the bottom: the word for `k` strands below, shifted under the
lowest strand, then that strand bubbled up past the block (letters `0, 1, …, a-1`). -/
def rotDownWord : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, a => (rotDownWord k a).map Nat.succ ++ List.range a

/-- The word moving a block of `a` strands from the bottom back to height `k`: the reverse word. -/
def rotUpWord (k a : ℕ) : List ℕ := (rotDownWord k a).reverse

/-- The letters `0, …, |l|-1` bubble the bottom strand up past the block `l`. -/
theorem applyWord_range_cons {α : Type} (s : α) (l rest : List α) :
    applyWord (s :: (l ++ rest)) (List.range l.length) = l ++ s :: rest := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih =>
    rw [List.length_cons, List.range_succ_eq_map]
    show applyWord (x :: s :: (l ++ rest)) ((List.range l.length).map Nat.succ) = _
    rw [applyWord_map_succ, ih]
    rfl

theorem applyWord_rotDownWord {α : Type} (below block R : List α) :
    applyWord (below ++ block ++ R) (rotDownWord below.length block.length) = block ++ (below ++ R) := by
  induction below with
  | nil => rfl
  | cons s below ih =>
    rw [List.length_cons]
    show applyWord (s :: (below ++ block ++ R)) ((rotDownWord below.length block.length).map Nat.succ ++ List.range block.length) = _
    rw [applyWord_append, applyWord_map_succ, ih, applyWord_range_cons]
    rfl

theorem swapAdj_swapAdj {α : Type} : ∀ (k : ℕ) (σ : List α), swapAdj k (swapAdj k σ) = σ
  | 0, [] => rfl
  | 0, [_] => rfl
  | 0, _ :: _ :: _ => rfl
  | _ + 1, [] => rfl
  | k + 1, a :: τ => congrArg (a :: ·) (swapAdj_swapAdj k τ)

theorem applyWord_reverse {α : Type} (σ : List α) (w : List ℕ) : applyWord (applyWord σ w) w.reverse = σ := by
  induction w generalizing σ with
  | nil => rfl
  | cons k w ih =>
    rw [List.reverse_cons, applyWord_append]
    show applyWord (applyWord (applyWord (swapAdj k σ) w) w.reverse) [k] = σ
    rw [ih]
    exact swapAdj_swapAdj k σ

theorem applyWord_rotUpWord {α : Type} (below block R : List α) :
    applyWord (block ++ (below ++ R)) (rotUpWord below.length block.length) = below ++ block ++ R := by
  have h := applyWord_reverse (below ++ block ++ R) (rotDownWord below.length block.length)
  rwa [applyWord_rotDownWord] at h

/-! The rotation cells are RECURSIVE composites of adjacent crossings (one wrapper per strand below, one bubble per strand),
so that `toChain_eval` is proved by induction on the letter without the carrier's `arrWordCell_append`; the words above
(`rotDownWord`, `rotUpWord`) document them. -/

/-- A single adjacent crossing is a braid word (the word `[0]`). -/
theorem letterCell_zero_isBraidWord (obj : Strand m → B) (σ : List (Strand m)) : IsBraidWord obj (letterCell obj 0 σ) := by
  refine ⟨[0], rfl, ?_⟩
  show letterCell obj 0 σ = (letterCell obj 0 σ ≫ 𝟙 _) ≫
    eqToHom (rfl : tensorStrands obj (swapAdj 0 σ) = tensorStrands obj (swapAdj 0 σ))
  simp only [eqToHom_refl, Category.comp_id]

/-- A braid word under one more strand is a braid word (the shifted word; `arrWordCell_map_succ`). -/
theorem isBraidWord_whiskerLeft (obj : Strand m → B) (s : Strand m) {σ τ : List (Strand m)}
    {f : tensorStrands obj σ ⟶ tensorStrands obj τ} (hf : IsBraidWord obj f) :
    IsBraidWord obj (σ := s :: σ) (τ := s :: τ)
      (𝟙 (obj s) ⊗ₘ f : obj s ⊗ tensorStrands obj σ ⟶ obj s ⊗ tensorStrands obj τ) := by
  obtain ⟨w, h, rfl⟩ := hf
  refine ⟨w.map Nat.succ, by rw [applyWord_map_succ, h], ?_⟩
  erw [id_tensorHom_comp (obj s) (arrWordCell obj σ w) (eqToHom (congrArg (tensorStrands obj) h)), id_tensorHom_eqToHom,
    arrWordCell_map_succ obj s σ w, Category.assoc, eqToHom_trans]
  rfl

/-- The strand `s` bubbled up past the block `block`: it crosses the block's strands one by one (the letters `0, …, |block|-1`),
built recursively on the block. -/
def bubbleUp (obj : Strand m → B) (s : Strand m) : (block rest : List (Strand m)) →
    (tensorStrands obj (s :: (block ++ rest)) ⟶ tensorStrands obj (block ++ s :: rest))
  | [], _ => 𝟙 _
  | y :: block, rest => letterCell obj 0 (s :: y :: (block ++ rest)) ≫ (𝟙 (obj y) ⊗ₘ bubbleUp obj s block rest)

/-- The strand `s` bubbled down past the block `block` (the reverse word), built recursively on the block. -/
def bubbleDown (obj : Strand m → B) (s : Strand m) : (block rest : List (Strand m)) →
    (tensorStrands obj (block ++ s :: rest) ⟶ tensorStrands obj (s :: (block ++ rest)))
  | [], _ => 𝟙 _
  | y :: block, rest => (𝟙 (obj y) ⊗ₘ bubbleDown obj s block rest) ≫ letterCell obj 0 (y :: s :: (block ++ rest))

/-- The bubbles are braid words (`IsBraidWord.comp` of the carrier). -/
theorem bubbleUp_isBraidWord (obj : Strand m → B) (s : Strand m) : ∀ (block rest : List (Strand m)),
    IsBraidWord obj (bubbleUp obj s block rest)
  | [], _ => IsBraidWord.id obj _
  | y :: block, rest =>
    (letterCell_zero_isBraidWord obj _).comp (isBraidWord_whiskerLeft obj y (bubbleUp_isBraidWord obj s block rest))

theorem bubbleDown_isBraidWord (obj : Strand m → B) (s : Strand m) : ∀ (block rest : List (Strand m)),
    IsBraidWord obj (bubbleDown obj s block rest)
  | [], _ => IsBraidWord.id obj _
  | y :: block, rest =>
    (isBraidWord_whiskerLeft obj y (bubbleDown_isBraidWord obj s block rest)).comp (letterCell_zero_isBraidWord obj _)

/-- The rotation cell: the block at height `|lower|` brought to the bottom, strand by strand. -/
def rotDown (obj : Strand m → B) : (lower block R : List (Strand m)) →
    (tensorStrands obj (lower ++ block ++ R) ⟶ tensorStrands obj (block ++ (lower ++ R)))
  | [], _, _ => 𝟙 _
  | s :: lower, block, R => (𝟙 (obj s) ⊗ₘ rotDown obj lower block R) ≫ bubbleUp obj s block (lower ++ R)

/-- The rotation back: the block at the bottom returned to height `|lower|`. -/
def rotUp (obj : Strand m → B) : (lower block R : List (Strand m)) →
    (tensorStrands obj (block ++ (lower ++ R)) ⟶ tensorStrands obj (lower ++ block ++ R))
  | [], _, _ => 𝟙 _
  | s :: lower, block, R => bubbleDown obj s block (lower ++ R) ≫ (𝟙 (obj s) ⊗ₘ rotUp obj lower block R)

/-- The rotations are braid words (`IsBraidWord.comp` of the carrier). -/
theorem rotDown_isBraidWord (obj : Strand m → B) : ∀ (lower block R : List (Strand m)),
    IsBraidWord obj (rotDown obj lower block R)
  | [], block, R => IsBraidWord.id obj _
  | s :: lower, block, R =>
    (isBraidWord_whiskerLeft obj s (rotDown_isBraidWord obj lower block R)).comp (bubbleUp_isBraidWord obj s block (lower ++ R))

theorem rotUp_isBraidWord (obj : Strand m → B) : ∀ (lower block R : List (Strand m)),
    IsBraidWord obj (rotUp obj lower block R)
  | [], block, R => IsBraidWord.id obj _
  | s :: lower, block, R =>
    (bubbleDown_isBraidWord obj s block (lower ++ R)).comp (isBraidWord_whiskerLeft obj s (rotUp_isBraidWord obj lower block R))

/-- The strands under a letter (its wrappers, and the strand a top idiom sits on), bottom first (`lower`; `Letter.below` is taken by the recursor). -/
def Letter.lower {obj : Strand m → B} : ∀ {ins outs : List (Strand m)} {c : paperObj obj ins ⟶ paperObj obj outs}
    {σ τ : List (Strand m)}, Letter obj ins outs c σ τ → List (Strand m)
  | _, _, _, _, _, .topSrc z _ _ _ => [z]
  | _, _, _, _, _, .topSink z _ _ _ => [z]
  | _, _, _, _, _, .under s _ _ l => s :: l.lower
  | _, _, _, _, _, _ => []

/-- The strands above a letter's block (the rest `R` of a bottom idiom; empty for bare and top idioms). -/
def Letter.upper {obj : Strand m → B} : ∀ {ins outs : List (Strand m)} {c : paperObj obj ins ⟶ paperObj obj outs}
    {σ τ : List (Strand m)}, Letter obj ins outs c σ τ → List (Strand m)
  | _, _, _, _, _, .bottomSrc _ _ r ρ _ => r :: ρ
  | _, _, _, _, _, .bottomSink _ _ r ρ _ => r :: ρ
  | _, _, _, _, _, .box _ _ r ρ _ => r :: ρ
  | _, _, _, _, _, .under _ _ _ l => l.upper
  | _, _, _, _, _, _ => []

/-- A letter's source stacking is `below ++ ins ++ above`. -/
theorem Letter.src_eq {obj : Strand m → B} : ∀ {ins outs : List (Strand m)} {c : paperObj obj ins ⟶ paperObj obj outs}
    {σ τ : List (Strand m)} (l : Letter obj ins outs c σ τ), σ = l.lower ++ ins ++ l.upper
  | _, _, _, _, _, .bottomSrc _ _ _ _ _ => rfl
  | _, _, _, _, _, .topSrc _ _ _ _ => rfl
  | _, _, _, _, _, .bareSrc _ _ _ => rfl
  | _, _, _, _, _, .bottomSink _ _ _ _ _ => rfl
  | _, _, _, _, _, .topSink _ _ _ _ => rfl
  | _, _, _, _, _, .bareSink _ _ _ => rfl
  | _, _, _, _, _, .box _ _ _ _ _ => rfl
  | _, _, _, _, _, .topBox _ _ _ => rfl
  | _, _, _, _, _, .under s _ _ l => congrArg (s :: ·) l.src_eq

/-- A letter's target stacking is `below ++ outs ++ above`. -/
theorem Letter.tgt_eq {obj : Strand m → B} : ∀ {ins outs : List (Strand m)} {c : paperObj obj ins ⟶ paperObj obj outs}
    {σ τ : List (Strand m)} (l : Letter obj ins outs c σ τ), τ = l.lower ++ outs ++ l.upper
  | _, _, _, _, _, .bottomSrc _ _ _ _ _ => rfl
  | _, _, _, _, _, .topSrc _ _ _ _ => rfl
  | _, _, _, _, _, .bareSrc _ _ _ => rfl
  | _, _, _, _, _, .bottomSink _ _ _ _ _ => rfl
  | _, _, _, _, _, .topSink _ _ _ _ => rfl
  | _, _, _, _, _, .bareSink _ _ _ => rfl
  | _, _, _, _, _, .box _ _ _ _ _ => rfl
  | _, _, _, _, _, .topBox _ _ _ => rfl
  | _, _, _, _, _, .under s _ _ l => congrArg (s :: ·) l.tgt_eq

/-- The chain of a paper word with an accumulated braid cell `β` in front (the braid letters read so far): heights as data —
every event letter becomes `Chain.cons e (below ++ above) pre post` with `pre` the accumulated braid then the rotation of the
letter's block to the bottom, `post` the rotation back; braid letters are folded into the accumulator; the word's end is `Chain.nil β`. -/
def PWord.toChainAux {J : PaperInterp r B} : ∀ {σ₀ σ τ : List (Strand m)},
    (tensorStrands J.obj σ₀ ⟶ tensorStrands J.obj σ) → (w : PWord J σ τ) → Chain J.toInterp w.events σ₀ τ
  | _, _, _, β, .nil _ => .nil β
  | _, _, _, β, .ev e l w =>
    .cons e (l.lower ++ l.upper)
      (β ≫ eqToHom (congrArg (tensorStrands J.obj) l.src_eq) ≫ rotDown J.obj l.lower (r.inputs e) l.upper)
      (rotUp J.obj l.lower (r.outputs e) l.upper ≫ eqToHom (congrArg (tensorStrands J.obj) l.tgt_eq.symm))
      (PWord.toChainAux (𝟙 _) w)
  | _, _, _, β, .brd f _ w =>
    PWord.toChainAux (β ≫ eqToHom (paperObj_eq_tensorStrands J.obj _).symm ≫ f ≫ eqToHom (paperObj_eq_tensorStrands J.obj _)) w
termination_by structural _ _ _ _ w => w

/-- The chain of a paper word (P1). -/
def PWord.toChain {J : PaperInterp r B} {σ τ : List (Strand m)} (w : PWord J σ τ) : Chain J.toInterp w.events σ τ :=
  PWord.toChainAux (𝟙 _) w

/-- P2 with an accumulator: the chain is well-formed when the accumulated braid is a braid word (`IsBraidWord.comp`, `.cast` of
the carrier). -/
theorem PWord.toChainAux_wf {J : PaperInterp r B} {σ₀ σ τ : List (Strand m)} (w : PWord J σ τ) :
    ∀ (β : tensorStrands J.obj σ₀ ⟶ tensorStrands J.obj σ), IsBraidWord J.obj β → (PWord.toChainAux β w).WF := by
  induction w generalizing σ₀ with
  | nil σ => intro β hβ; rw [PWord.toChainAux]; exact Chain.WF.nil (I := J.toInterp) β hβ
  | ev e l w ih =>
    intro β hβ; rw [PWord.toChainAux]
    exact Chain.WF.cons (I := J.toInterp) _ _ _ _ _
      (hβ.comp ((IsBraidWord.cast J.obj l.src_eq).comp (rotDown_isBraidWord _ _ _ _)))
      ((rotUp_isBraidWord _ _ _ _).comp (IsBraidWord.cast J.obj l.tgt_eq.symm)) (ih _ (IsBraidWord.id _ _))
  | brd f hf w ih => intro β hβ; rw [PWord.toChainAux]; exact ih _ (hβ.comp hf)

/-- P2: the chain of a paper word is well-formed. -/
theorem PWord.toChain_wf {J : PaperInterp r B} {σ τ : List (Strand m)} (w : PWord J σ τ) : (PWord.toChain w).WF :=
  PWord.toChainAux_wf w _ (IsBraidWord.id _ _)

/-- A word's start stacking is among its stackings. -/
theorem PWord.start_mem_stacks {J : PaperInterp r B} {σ τ : List (Strand m)} (w : PWord J σ τ) : σ ∈ w.stacks := by
  cases w <;> simp [PWord.stacks]

/-- P3 with an accumulator: nodup stackings give a nodup chain. -/
theorem PWord.toChainAux_nodup {J : PaperInterp r B} {σ₀ σ τ : List (Strand m)} (w : PWord J σ τ) :
    ∀ (β : tensorStrands J.obj σ₀ ⟶ tensorStrands J.obj σ), σ₀.Nodup → (∀ s ∈ w.stacks, List.Nodup s) →
      (PWord.toChainAux β w).Nodup := by
  induction w generalizing σ₀ with
  | nil σ => intro β hσ₀ hn; rw [PWord.toChainAux]; exact Chain.Nodup.nil (I := J.toInterp) β hσ₀ (hn σ (List.mem_singleton.2 rfl))
  | ev e l w ih =>
    intro β hσ₀ hn; rw [PWord.toChainAux]
    exact Chain.Nodup.cons (I := J.toInterp) _ _ _ _ _ hσ₀ (ih _ (hn _ (List.mem_cons_of_mem _ (PWord.start_mem_stacks w)))
      (fun s hs => hn s (List.mem_cons_of_mem _ hs)))
  | brd f hf w ih => intro β hσ₀ hn; rw [PWord.toChainAux]; exact ih _ hσ₀ (fun s hs => hn s (List.mem_cons_of_mem _ hs))

/-- P3: a paper word with nodup stackings has a nodup chain. -/
theorem PWord.toChain_nodup {J : PaperInterp r B} {σ τ : List (Strand m)} (w : PWord J σ τ)
    (hn : ∀ s ∈ w.stacks, List.Nodup s) : (PWord.toChain w).Nodup :=
  PWord.toChainAux_nodup w _ (hn σ (PWord.start_mem_stacks w)) hn

/-! ### Piece 3b — the paper's adjacent crossing as a braid word; whisker distribution -/

/-- `paperObj` of a nonempty stacking under one more strand. -/
theorem paperObj_cons (obj : Strand m → B) (s : Strand m) {σ : List (Strand m)} (hσ : σ ≠ []) :
    paperObj obj (s :: σ) = obj s ⊗ paperObj obj σ := by
  cases σ with
  | nil => exact absurd rfl hσ
  | cons t τ => rfl

/-- `whiskerNest` is `𝟙 (obj s) ⊗ₘ ·` between the `paperObj_cons` casts. -/
theorem whiskerNest_eq (obj : Strand m → B) (s : Strand m) {σ τ : List (Strand m)} (hσ : σ ≠ []) (hτ : τ ≠ [])
    (f : paperObj obj σ ⟶ paperObj obj τ) :
    whiskerNest obj s hσ hτ f = eqToHom (paperObj_cons obj s hσ) ≫ (𝟙 (obj s) ⊗ₘ f) ≫ eqToHom (paperObj_cons obj s hτ).symm := by
  cases σ with
  | nil => exact absurd rfl hσ
  | cons a σ =>
    cases τ with
    | nil => exact absurd rfl hτ
    | cons b τ => simp only [whiskerNest, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- `whiskerNest` distributes over composition (Gray: `id_tensorHom_comp`). -/
theorem whiskerNest_comp (obj : Strand m → B) (s : Strand m) {σ τ υ : List (Strand m)} (hσ : σ ≠ []) (hτ : τ ≠ []) (hυ : υ ≠ [])
    (f : paperObj obj σ ⟶ paperObj obj τ) (g : paperObj obj τ ⟶ paperObj obj υ) :
    whiskerNest obj s hσ hυ (f ≫ g) = whiskerNest obj s hσ hτ f ≫ whiskerNest obj s hτ hυ g := by
  cases σ with
  | nil => exact absurd rfl hσ
  | cons a σ =>
    cases τ with
    | nil => exact absurd rfl hτ
    | cons b τ =>
      cases υ with
      | nil => exact absurd rfl hυ
      | cons c υ => exact id_tensorHom_comp (obj s) f g

theorem swapAdj_ne_nil {α : Type} (k : ℕ) {σ : List α} (h : σ ≠ []) : swapAdj k σ ≠ [] := fun h' =>
  h (List.eq_nil_of_length_eq_zero ((swapAdj_perm σ k).length_eq.symm.trans (congrArg List.length h')))

/-- A 1-cell depending on an object, transported along an equality of objects (the kit's inner-unit bookkeeping). -/
theorem eqToHom_conj_fun {X X' : B} (h : X = X') (S T : B → B) (F : ∀ Y : B, S Y ⟶ T Y) :
    F X = eqToHom (congrArg S h) ≫ F X' ≫ eqToHom (congrArg T h).symm := by
  subst h; simp

/-- An identity between casts along one equality (the degenerate crossings). -/
theorem id_eq_eqToHom_conj {X Y : B} (h : X = Y) : 𝟙 X = eqToHom h ≫ 𝟙 Y ≫ eqToHom h.symm := by
  subst h; simp

/-- An identity whose object is a tensor, between casts (the padded identity letters `𝟙 ⊗ₘ 𝟙`). -/
theorem id_eq_eqToHom_conj_tensor {X Y Z : B} (h : X = Y ⊗ Z) : 𝟙 X = eqToHom h ≫ (𝟙 Y ⊗ₘ 𝟙 Z) ≫ eqToHom h.symm := by
  subst h; simp [id_tensorHom_id]

/-- The bare braiding of the two top strands is the carrier's unit-padded crossing between the unit casts
(`assocInv ≫ (braid ⊗ₘ 𝟙 I) ≫ assoc` on `X ⊗ (Y ⊗ I)`; quasistrict: `assoc`, `runit` are casts, `tensorHom_id_comp_runit`). -/
theorem braid_eq_unitCross_conj (X Y : B) :
    braid X Y = eqToHom (congrArg (X ⊗ ·) (tensorObj_unit Y)).symm ≫
      (assocInv X Y (unitObj B) ≫ (braid X Y ⊗ₘ 𝟙 (unitObj B)) ≫ assoc Y X (unitObj B)) ≫
        eqToHom (congrArg (Y ⊗ ·) (tensorObj_unit X)) := by
  have h1 : braid X Y ⊗ₘ 𝟙 (unitObj B) = (eqToHom (tensorObj_unit _) ≫ braid X Y) ≫ eqToHom (tensorObj_unit _).symm :=
    (comp_eqToHom_iff (tensorObj_unit (Y ⊗ X)) _ _).1
      (by rw [← runit_eqToHom, ← runit_eqToHom]; exact tensorHom_id_comp_runit _)
  rw [h1, assocInv_eqToHom, assoc_eqToHom]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The paper's adjacent crossing at depth `k`: the engine's `assocInv ≫ (braid ⊗ₘ 𝟙 R) ≫ assoc` on the strands `k, k+1` with the rest
`R` above, the bare `braid` when they are the top two, under `k` wrappers (the identity when `k+1` is out of range, as `letterCell`). -/
def paperCross (obj : Strand m → B) : (k : ℕ) → (σ : List (Strand m)) → (paperObj obj σ ⟶ paperObj obj (swapAdj k σ))
  | 0, a :: b :: r :: ρ =>
      assocInv (obj a) (obj b) (paperObj obj (r :: ρ)) ≫ (braid (obj a) (obj b) ⊗ₘ 𝟙 (paperObj obj (r :: ρ))) ≫
        assoc (obj b) (obj a) (paperObj obj (r :: ρ))
  | 0, [a, b] => braid (obj a) (obj b)
  | 0, [_] => 𝟙 _
  | 0, [] => 𝟙 _
  | k + 1, a :: b :: τ => whiskerNest obj a (List.cons_ne_nil _ _) (swapAdj_ne_nil k (List.cons_ne_nil _ _)) (paperCross obj k (b :: τ))
  | 1, [_] => 𝟙 _
  | _ + 2, [_] => 𝟙 _
  | _ + 1, [] => 𝟙 _

/-- The paper's adjacent crossing is the carrier's `letterCell` between the inner-unit casts. -/
theorem paperCross_eq_letterCell (obj : Strand m → B) : ∀ (k : ℕ) (σ : List (Strand m)),
    paperCross obj k σ =
      eqToHom (paperObj_eq_tensorStrands obj σ) ≫ letterCell obj k σ ≫ eqToHom (paperObj_eq_tensorStrands obj (swapAdj k σ)).symm
  | 0, a :: b :: r :: ρ =>
    eqToHom_conj_fun (paperObj_eq_tensorStrands obj (r :: ρ)) (fun Y => obj a ⊗ (obj b ⊗ Y)) (fun Y => obj b ⊗ (obj a ⊗ Y))
      (fun Y => assocInv (obj a) (obj b) Y ≫ (braid (obj a) (obj b) ⊗ₘ 𝟙 Y) ≫ assoc (obj b) (obj a) Y)
  | 0, [a, b] => braid_eq_unitCross_conj (obj a) (obj b)
  | 0, [a] => id_eq_eqToHom_conj (paperObj_eq_tensorStrands obj [a])
  | 0, [] => id_eq_eqToHom_conj (paperObj_eq_tensorStrands obj [])
  | k + 1, a :: b :: τ => by
    rw [paperCross, whiskerNest_eq, paperCross_eq_letterCell obj k (b :: τ)]
    simp only [letterCell, id_tensorHom_comp, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    try rfl
  | k + 1, [a] => by
    cases k <;> exact id_eq_eqToHom_conj_tensor (paperObj_eq_tensorStrands obj [a])
  | _ + 1, [] => id_eq_eqToHom_conj (paperObj_eq_tensorStrands obj [])

/-- `braid_word`, adjacent case: the paper's crossing at depth `k`, between the casts, is a braid word of the carrier (the word `[k]`). -/
theorem isBraidWord_paperCross (obj : Strand m → B) (k : ℕ) (σ : List (Strand m)) :
    IsBraidWord obj (eqToHom (paperObj_eq_tensorStrands obj σ).symm ≫ paperCross obj k σ ≫
      eqToHom (paperObj_eq_tensorStrands obj (swapAdj k σ))) := by
  refine ⟨[k], rfl, ?_⟩
  rw [paperCross_eq_letterCell]
  show _ = (letterCell obj k σ ≫ 𝟙 _) ≫ eqToHom (rfl : tensorStrands obj (swapAdj k σ) = tensorStrands obj (swapAdj k σ))
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]


/-! ### Piece 4b — the placed cell, cast transport lemmas, and the cast-fusing tactic -/

/-- The carrier's `placed` for the cell `c` of a paper interpretation: `c` between the inner-unit casts, whiskered by the rest. -/
def placedCell (obj : Strand m → B) {ins outs : List (Strand m)} (c : paperObj obj ins ⟶ paperObj obj outs) (rest : List (Strand m)) :
    tensorStrands obj (ins ++ rest) ⟶ tensorStrands obj (outs ++ rest) :=
  eqToHom (tensorStrands_append obj ins rest) ≫
    ((eqToHom (paperObj_eq_tensorStrands obj ins).symm ≫ c ≫ eqToHom (paperObj_eq_tensorStrands obj outs)) ⊗ₘ
      𝟙 (tensorStrands obj rest)) ≫
    eqToHom (tensorStrands_append obj outs rest).symm

theorem placed_toInterp (J : PaperInterp r B) (e : Ev n) (rest : List (Strand m)) :
    placed J.toInterp e rest = placedCell J.obj (J.pcell e) rest := rfl

/-- A right whisker transported along an equality of the whiskering object. -/
theorem tensorHom_id_congr {X X' P Q : B} (c : X ⟶ X') (h : P = Q) :
    c ⊗ₘ 𝟙 P = eqToHom (congrArg (X ⊗ ·) h) ≫ (c ⊗ₘ 𝟙 Q) ≫ eqToHom (congrArg (X' ⊗ ·) h).symm := by
  subst h; simp

/-- A left whisker transported along an equality of the whiskering object. -/
theorem id_tensorHom_congr {Y Y' P Q : B} (c : Y ⟶ Y') (h : P = Q) :
    𝟙 P ⊗ₘ c = eqToHom (congrArg (· ⊗ Y) h) ≫ (𝟙 Q ⊗ₘ c) ≫ eqToHom (congrArg (· ⊗ Y') h).symm := by
  subst h; simp

/-! A right whisker by the unit is the 1-cell between the `runit` casts: the library's `tensorHom_id_unit_eq`
(`Cattrace.Bicategory.Monoidal.NecklaceSigma.JumpCross`), used below. -/

/-- A left whisker by the unit is the 1-cell between the `lunit` casts (`id_tensorHom_comp_lunit`, `lunit_eqToHom`). The public
form of the private `Cattrace.TwoDualizableData.dc_unit_tensorHom` of `…RearrangementCompatRight.BlockSwapSort`, which the kit cannot
import. -/
theorem id_tensorHom_unit {X X' : B} (f : X ⟶ X') :
    𝟙 (unitObj B) ⊗ₘ f = eqToHom (unit_tensorObj X) ≫ f ≫ eqToHom (unit_tensorObj X').symm := by
  rw [← Category.assoc]
  exact (comp_eqToHom_iff (unit_tensorObj X') _ _).1 (by rw [← lunit_eqToHom, ← lunit_eqToHom]; exact id_tensorHom_comp_lunit f)

/-- Fuse and erase casts whose endpoints are definitionally equal (the kit's stackings differ by `++ []`, `[] ++`, cons/append
normal forms and the carrier's `tensorStrands` unfolding, which `simp`'s reducible matching does not see): `erw` matches at
default transparency. Staged single-lemma loops (a `first` over all lemmas costs one failing `erw` per lemma per step). -/
macro "fuse_casts" : tactic =>
  `(tactic| (repeat erw [Category.assoc]
             repeat erw [eqToHom_trans_assoc]
             repeat erw [eqToHom_trans]
             repeat erw [eqToHom_refl]
             repeat erw [Category.id_comp]
             repeat erw [Category.comp_id]))

/-- One pass of the whisker/cast normalization (see `cast_normalize`). -/
macro "cast_normalize_pass" : tactic =>
  `(tactic| (repeat erw [Category.assoc]
             repeat erw [assocInv_eqToHom]
             repeat erw [assoc_eqToHom]
             repeat erw [lunitInv_eqToHom]
             repeat erw [lunit_eqToHom]
             repeat erw [runitInv_eqToHom]
             repeat erw [runit_eqToHom]
             repeat erw [id_tensorHom_comp]
             repeat erw [comp_tensorHom_id]
             repeat erw [Category.assoc]
             repeat erw [id_tensorHom_eqToHom]
             repeat erw [eqToHom_tensorHom_id]
             repeat erw [id_tensorHom_id]
             repeat erw [tensorHom_id_id_assoc]
             repeat erw [id_tensorHom_id_assoc]
             repeat erw [tensorHom_id_unit_eq]
             repeat erw [id_tensorHom_unit]
             repeat erw [Category.assoc]
             repeat erw [id_tensorHom_eqToHom]
             repeat erw [eqToHom_tensorHom_id]))

/-- Normalize a composite of whiskered letters and casts: right-associate, turn the quasistrict structure 1-cells into casts,
distribute whiskers over composites, move casts out of whiskers, fuse and erase them (`erw` throughout: the kit's seams
`tensorStrands (s :: σ)` against `obj s ⊗ tensorStrands σ` are definitional but not syntactic, which stops `simp`). Two
passes, then the fusing. -/
macro "cast_normalize" : tactic =>
  `(tactic| (cast_normalize_pass
             cast_normalize_pass
             fuse_casts))


/-! ### Emitter helpers: the `braid_word` certificate for adjacent crossings, and the nested cancellations of the opening equations -/

/-- Transport of a braid-word certificate along an equality of the paper's letter text with the kit's crossing `paperCross`
(the paper parenthesizes `(assocInv ≫ (braid ⊗ₘ 𝟙 R)) ≫ assoc` on the left; `Category.assoc` is propositional). G3 LB's statement. -/
theorem isBraidWord_congr {obj : Strand m → B} {σ σ' : List (Strand m)} {f g : paperObj obj σ ⟶ paperObj obj σ'} (h : f = g)
    (hg : IsBraidWord obj (eqToHom (paperObj_eq_tensorStrands obj σ).symm ≫ g ≫ eqToHom (paperObj_eq_tensorStrands obj σ'))) :
    IsBraidWord obj (eqToHom (paperObj_eq_tensorStrands obj σ).symm ≫ f ≫ eqToHom (paperObj_eq_tensorStrands obj σ')) := h ▸ hg

/-- `braid_word k`: the `hf` of a `brd` letter whose text is the paper's adjacent crossing at depth `k` (v4.1 (e)). -/
macro "braid_word" k:term : tactic =>
  `(tactic| exact isBraidWord_congr (by simp only [paperCross, whiskerNest, swapAdj, paperObj, nestTop, Category.assoc])
      (isBraidWord_paperCross _ $k _))

/-! Opening helpers for the text equations of words with an inlined whiskered composite letter (v4.1 (d)): the Gray whisker laws
distribute, and these cancel the inverse pairs the inlining inserts, under a left whisker (G3 LB's statements). -/
theorem id_tensor_cancel {X Y Z : B} (f : Y ⟶ Z) (g : Z ⟶ Y) (hfg : f ≫ g = 𝟙 Y) :
    (𝟙 X ⊗ₘ f) ≫ (𝟙 X ⊗ₘ g) = 𝟙 (X ⊗ Y) := by
  rw [← id_tensorHom_comp, hfg, id_tensorHom_id]

theorem id_tensor_cancel_assoc {X Y Z W : B} (f : Y ⟶ Z) (g : Z ⟶ Y) (hfg : f ≫ g = 𝟙 Y) (h : X ⊗ Y ⟶ W) :
    (𝟙 X ⊗ₘ f) ≫ ((𝟙 X ⊗ₘ g) ≫ h) = h := by
  rw [← Category.assoc, id_tensor_cancel f g hfg, Category.id_comp]

theorem id_tensor_triple {X Y Y₁ Y₂ Y₃ : B} (a : Y ⟶ Y₁) (b : Y₁ ⟶ Y₂) (c : Y₂ ⟶ Y₃) (e : Y ⟶ Y₃) (habc : a ≫ b ≫ c = e) :
    (𝟙 X ⊗ₘ a) ≫ (𝟙 X ⊗ₘ b) ≫ (𝟙 X ⊗ₘ c) = 𝟙 X ⊗ₘ e := by
  rw [← id_tensorHom_comp, ← id_tensorHom_comp, habc]

theorem id_tensor_triple_assoc {X Y Y₁ Y₂ Y₃ W : B} (a : Y ⟶ Y₁) (b : Y₁ ⟶ Y₂) (c : Y₂ ⟶ Y₃) (e : Y ⟶ Y₃) (habc : a ≫ b ≫ c = e)
    (h : X ⊗ Y₃ ⟶ W) : (𝟙 X ⊗ₘ a) ≫ ((𝟙 X ⊗ₘ b) ≫ ((𝟙 X ⊗ₘ c) ≫ h)) = (𝟙 X ⊗ₘ e) ≫ h := by
  rw [← id_tensor_triple a b c e habc]; simp only [Category.assoc]

/-- A box factor of an opened composite: `(f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z` is the right-nested box between the associators (`tensorHom_id_id_assoc`). -/
theorem assoc_tensorHom_id_assocInv {X X' : B} (f : X ⟶ X') (Y Z : B) :
    assoc X Y Z ≫ (f ⊗ₘ 𝟙 (Y ⊗ Z)) ≫ assocInv X' Y Z = (f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z := by
  rw [tensorHom_id_id_assoc, assoc_eqToHom, assocInv_eqToHom]

end Cattrace.MonoidalBicategory.NecklaceSigma.Paper
