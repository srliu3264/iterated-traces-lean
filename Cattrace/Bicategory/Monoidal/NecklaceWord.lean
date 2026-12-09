import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.Symmetric
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words

/-!
# Necklace words as formal data: `NEvCore`, `NEv`, `NWord` and their evaluation (the junction emitter's formal words)

The formal counterpart of the engine's necklace words (dag/generators/three_fold_twisting/necklace.py): a word is a list of PLACED events —
each event with the strands below it (`pre`), its local data and its local 1-cell exactly as the emitter prints it — and `NWord.eval` is
the right-nested composite of the events' 1-cells, so that `NWord.eval` of the emitted term is, after unfolding, SYNTACTICALLY the landed
word text (`lcj<n>CWord<k>`, `lcj<n>w<i>Word<q>`, `lcl<k>AWord4`, …): the junction's words and runs become instances of statements over
`NWord` without any change to the landed modules (DESIGN_303839_ANSWER Addendum 10; the design approved by the lead 2026-10-27 ~02:10Z).
The crossings' cores are G3's formal braid words (`Word`, `ThreeFoldBraidCompat.Words`: associators, braidings, whiskers, composition over `Obj B`), so that the coherence cells `rebr`/`Word.transport` apply to them; their boundary objects are `Obj.eval`, which the route tactic reduces by `delta`.
'wr'/'cp' nodes) with their evaluation. Nothing here is a statement about B: these are datatypes with evaluation functions, the index
of the route predicate `IsNecklaceRoute` and the leaf `necklace_coherence` (NecklaceCoherence.lean).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- The stacking `[x₁, …, xₙ]` above an inner object, right-bracketed: `x₁ ⊗ (x₂ ⊗ (… ⊗ X))` (the engine's `obj`/`nest`). Reducible (`abbrev`), so that two words whose boundary objects agree only after evaluating `nestObj` (an event's `tgt` and the next event's `src`) have definitionally equal hom-categories at reducible transparency: `simp` can then rewrite the cells of the route constructors (`IsNecklaceRoute`). -/
abbrev nestObj : List B → B → B
  | [], X => X
  | x :: xs, X => x ⊗ nestObj xs X

/-- A 1-cell whiskered under the strands below it: `𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (… ⊗ₘ f))` (the engine's `nest`). Reducible for the same reason as `nestObj`. -/
abbrev nestHom : (pre : List B) → {X Y : B} → (X ⟶ Y) → (nestObj pre X ⟶ nestObj pre Y)
  | [], _, _, f => f
  | x :: xs, _, _, f => 𝟙 x ⊗ₘ nestHom xs f

/-- The local event (the engine's placement kinds `box`, `src`/`srctop`/`src0`, `sink`/`sinktop`/`sink0`, `cross`), typed between
the local objects it acts on; a placed event (`NEv`) is a local event with the strands below it. -/
inductive NEvCore : B → B → Type (max u v w)
  | box {X : B} (R : B) (g : X ⟶ X) : NEvCore (X ⊗ R) (X ⊗ R)
  | boxTop {X : B} (g : X ⟶ X) : NEvCore X X
  | src (z₁ z₂ R : B) (S : unitObj B ⟶ z₁ ⊗ z₂) : NEvCore R (z₁ ⊗ (z₂ ⊗ R))
  | srcTop (x z₁ z₂ : B) (S : unitObj B ⟶ z₁ ⊗ z₂) : NEvCore x (x ⊗ (z₁ ⊗ z₂))
  | src0 (z₁ z₂ : B) (S : unitObj B ⟶ z₁ ⊗ z₂) : NEvCore (unitObj B) (z₁ ⊗ z₂)
  | sink (y₁ y₂ R : B) (F : y₁ ⊗ y₂ ⟶ unitObj B) : NEvCore (y₁ ⊗ (y₂ ⊗ R)) R
  | sinkTop (x y₁ y₂ : B) (F : y₁ ⊗ y₂ ⟶ unitObj B) : NEvCore (x ⊗ (y₁ ⊗ y₂)) x
  | sink0 (y₁ y₂ : B) (F : y₁ ⊗ y₂ ⟶ unitObj B) : NEvCore (y₁ ⊗ y₂) (unitObj B)
  | cross {s t : BraidedMonoidalBicategory.Obj B} (w : BraidedMonoidalBicategory.Word s t) : NEvCore s.eval t.eval

/-- The local 1-cell of a local event (the engine's placement `local`). -/
def NEvCore.eval : {X Y : B} → NEvCore X Y → (X ⟶ Y)
  | _, _, .box R g => g ⊗ₘ 𝟙 R
  | _, _, .boxTop g => g
  | _, _, .src z₁ z₂ R S => lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R
  | _, _, .srcTop x _ _ S => runitInv x ≫ (𝟙 x ⊗ₘ S)
  | _, _, .src0 _ _ S => S
  | _, _, .sink y₁ y₂ R F => assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R
  | _, _, .sinkTop x _ _ F => (𝟙 x ⊗ₘ F) ≫ runit x
  | _, _, .sink0 _ _ F => F
  | _, _, .cross w => w.eval

/-- A placed event: a local event with the strands below it (`pre`). A structure without indices, so that re-nesting an event
(`NEv.under x e`, the strands below it extended by `x`) computes on a variable event: `(e.under x).eval = 𝟙 x ⊗ₘ e.eval` definitionally. -/
structure NEv where
  pre : List B
  X : B
  Y : B
  core : NEvCore X Y

/-- The stacking an event starts from. -/
abbrev NEv.src (e : NEv (B := B)) : B := nestObj e.pre e.X
/-- The stacking an event ends on. -/
abbrev NEv.tgt (e : NEv (B := B)) : B := nestObj e.pre e.Y

/-- The 1-cell of a placed event: the local cell under the strands below (`necklace.full`). -/
def NEv.eval (e : NEv (B := B)) : e.src ⟶ e.tgt := nestHom e.pre e.core.eval

/-- The event one strand deeper. -/
def NEv.under (x : B) (e : NEv (B := B)) : NEv (B := B) := { e with pre := x :: e.pre }

/-- A necklace word: a non-empty list of placed events, typed between its end stackings. -/
inductive NWord : B → B → Type (max u v w)
  | single (e : NEv (B := B)) : NWord e.src e.tgt
  | cons {Z : B} (e : NEv (B := B)) (w : NWord e.tgt Z) : NWord e.src Z

/-- The 1-cell of a word: the right-nested composite of its events' 1-cells (the emitter's `word_text`). -/
def NWord.eval : {X Y : B} → NWord X Y → (X ⟶ Y)
  | _, _, .single e => e.eval
  | _, _, .cons e w => e.eval ≫ w.eval

end MonoidalBicategory

end Cattrace
