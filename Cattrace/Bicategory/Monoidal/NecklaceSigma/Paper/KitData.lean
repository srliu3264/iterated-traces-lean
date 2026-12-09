import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.PaperWord

/-!
# The core-instance encoding kit, layer W (module 1): the kit-step records (node `lem_necklace_sigma_kit_windows`)

The data the cores' generators emit per Σ cell, consumed by `Sigma.ofKit`: the kind of the landed brick, its nesting, the two letters
in the ROUTE-SOURCE word's order, the positions. Contract kit/INTERFACE.md v4.1 layer W (parameters explicit, LB (3)); `argOrder` with
G1 RS's correction (V4_1_NOTES item 1).
-/

namespace Cattrace.MonoidalBicategory.NecklaceSigma.Paper

open Cattrace.Combinatorics Cattrace.NecklaceSigma

/-- The kinds of landed Σ bricks (`srcTopPastCore` = the K-row core form of `srcTopPast`; `sinkTopBoxTop` = RS's `boxTopSink`). -/
inductive KitKind
  | srcBottomPast | sinkBottomPast | blockInterchange | sinkTopEmptyPast | srcEmptyPast | sinkSrcSwapAbove | sinkSrcSwapBelow
  | srcTopPast | srcTopPastCore | sinkTopBoxTop | boxTopSrc | braidNat | unitBlockMerge
  deriving DecidableEq, Repr

/-- A lifting layer of a landed cell, inner to outer: `tlComp₂₂ X`, `tlComp₂₂Top X` (the strands `X` of the layer), the top-unitor
layer `α_ ≪≫ whiskerLeftIso (runitInv z) (·) ≪≫ (α_).symm`, and LC's `tensorRightComp` wrapper by the strands `R`. -/
inductive NestLayer (m : ℕ)
  | tlComp (X : List (Strand m)) | tlCompTop (X : List (Strand m)) | topUnitor (z : Strand m) | tensorRightComp (R : List (Strand m))
  deriving DecidableEq, Repr

/-- A letter's cell: an event, or a fused composite named by the emitter (inlined in the words; a `Sigma.ofKitFused` step). -/
inductive CellRef (n : ℕ)
  | event (e : Ev n) | fused (name : String)
  deriving DecidableEq, Repr

/-- A letter of the route-source word as the kit step refers to it: its idiom, its ABSOLUTE depth (wrapper count), its cell. -/
structure LetterRef (n : ℕ) where
  idiom : Idiom
  depth : ℕ
  cell : CellRef n
  deriving DecidableEq, Repr

/-- The strands BELOW a letter: its `under` wrappers (`depth`) and, for a top idiom (`topSrc`/`topSink`), the strand it sits on (the
letter's own `Letter.lower`, not an `under` wrapper). The landed bricks of the top rows are stated at the unit object with that strand as
a `tlComp` layer (G1 RS's step 105: `nest := [.tlComp [3], .topUnitor A, .tlComp [2]]`, first letter a `topSrc` at depth 1). -/
def LetterRef.lowerCount {n : ℕ} (l : LetterRef n) : ℕ :=
  l.depth + (if l.idiom = .topSrc ∨ l.idiom = .topSink then 1 else 0)

/-- The record of one Σ step: the brick's kind; `k` = the number of letters (braid letters included) BEFORE the swapped pair in the
route-source word (the cell's `whiskerLeftIso` count, a 2-cell whisker, not a strand depth); `nest` = the lifting layers of the two letters'
common strand depth (`nest.length ≤ first.depth`, `≤ second.depth`); the `.symm`/`.inv` flags (`liftedCell` applies `.symm` then `.inv`;
both set reads the brick's own hom, `rev = false`); the two letters in the ROUTE-SOURCE word's order (absolute strand depths); the
source/target word names; the first executed position and the positions in execution order (`[pos]` unless fused). -/
structure KitStep (n m : ℕ) where
  kind : KitKind
  k : ℕ
  nest : List (NestLayer m)
  symm : Bool
  inv : Bool
  first : LetterRef n
  second : LetterRef n
  src : String
  tgt : String
  pos : Pos n
  posList : List (Pos n)
  deriving Repr

/-- The step is read in the reversed direction of its brick (`symm xor inv`): the route-source word is then the brick's CODOMAIN word. -/
def KitStep.rev {n m : ℕ} (s : KitStep n m) : Bool := xor s.symm s.inv

/-- Which brick argument is the route-source word's FIRST letter when the step is read in the brick's own direction (`true`: the brick's
first argument). Read on the brick's DOMAIN word. Lines verified against the landed cells by G1 RS (RES: blockInterchange 27/27,
boxTopSrc 3/3, sinkTopBoxTop 1/1; `srcEmptyPast S S'` has domain `S ≫ (lunitInv Z ≫ (S' ⊗ₘ 𝟙 Z) ≫ assoc)` → S first; `sinkTopEmptyPast F E`
has domain `(𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ E) ≫ runit y₂)) ≫ F` → E first). -/
def KitKind.argOrderFwd : KitKind → Bool
  | .srcBottomPast => false      -- srcBottomPast S E : E first
  | .sinkBottomPast => false     -- sinkBottomPast F E : E first
  | .blockInterchange => false   -- blockInterchange f g : g first
  | .sinkTopEmptyPast => false   -- sinkTopEmptyPast F E : E first
  | .srcEmptyPast => true        -- srcEmptyPast S S' : S first
  | .sinkSrcSwapAbove => true    -- sinkSrcSwapAbove F' S : F' first
  | .sinkSrcSwapBelow => true    -- sinkSrcSwapBelow F S' : F first
  | .srcTopPast => true          -- srcTopPast F S : F first
  | .srcTopPastCore => true
  | .sinkTopBoxTop => false      -- sinkTopBoxTop P F : F first
  | .boxTopSrc => true           -- boxTopSrc X S : X first
  | .braidNat => true            -- braidNat f g : f first
  | .unitBlockMerge => true      -- unitBlockMerge f g : f first

/-- `argOrder kind rev`: with `rev := symm xor inv` the route-source word is the brick's CODOMAIN word, where the two letters stand in the
opposite order. -/
def KitKind.argOrder (k : KitKind) (rev : Bool) : Bool := if rev then !(k.argOrderFwd) else k.argOrderFwd

/-- A layer that wraps BOTH letters by strands below them (`tlComp`): the only layers the depth check counts. A `tlCompTop z` layer is the
strand a top idiom sits ON (its own `lower`, not an `under` wrapper), `topUnitor` is a 1-cell prefix layer and `tensorRightComp R` lifts
by strands above (G3 LB's step 61: `nest := [.tlCompTop [6], .tlComp [8]]` with a `topSink` at depth 1). -/
def NestLayer.isWrapper {m : ℕ} : NestLayer m → Bool
  | .tlComp _ => true
  | _ => false

/-- The number of `tlComp` layers of a nesting (a block layer counts once). -/
def wrapperCount {m : ℕ} (nest : List (NestLayer m)) : ℕ := (nest.filter NestLayer.isWrapper).length

/-- The record's well-formedness, decided: the `tlComp` layers do not outnumber the strands below either letter (`lowerCount`; a necessary
condition: a block layer counts once), `pos` the first of `posList`. `k` is a letter count, unrelated to the depths; both flags may be set
(G3 LB's 62 steps, G1 RS's 67, G1 LC's 65). -/
def KitStep.wellFormedB {n m : ℕ} (s : KitStep n m) : Bool :=
  (wrapperCount s.nest ≤ s.first.lowerCount) && (wrapperCount s.nest ≤ s.second.lowerCount) && (s.posList.head? == some s.pos)

end Cattrace.MonoidalBicategory.NecklaceSigma.Paper
