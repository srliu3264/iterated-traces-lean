import Cattrace.Combinatorics.NecklaceGallery

/-!
# `rcrRES_bridges_core` as an instance of `lem_necklace_sigma_coherence`: the combinatorial DATA (node `lem_rcrRES_bridges_core`, step (I))

The right straightening core's two routes read on the carrier of `Cattrace.Combinatorics.NecklaceGallery` (G1 hand RS, 2026-11-17; the data
file `lean/.sandbox/G1/cores_A/RS/data/res_core.json`, derived from the landed words of `…Closed/LD/R*.lean`, `LD/Bridge.lean`, `RES/Gen.lean`
and checked by thread simulation of every vertex word; hand A's truth check `lean/.sandbox/G1/tc_rcr/` agrees). Kit-independent: nothing
here depends on the Σ-dictionary (G3's core-instance encoding kit); the kit's `Routing.ofLists`/`Order.ofList` take these lists as they are.

## The eleven events `Ev 10 = Fin 11`, numbered in the order of the common start word `kL0Word0 = rcl1AWord4`
| e | name | Lean 1-cell | inputs (strands, bottom → top) | outputs |
|---|---|---|---|---|
| 0 | Ey | `d.evDual : I ⟶ A* ⊗ A` | — | 0 (A*), 1 (A) |
| 1 | E8 | `d.evDual` | — | 2 (A*), 3 (A) |
| 2 | Eb | `d.evDual` | — | 4 (A*), 5 (A) |
| 3 | Ca | `d.coevDual : A ⊗ A* ⟶ I` | 1 (A), 4 (A*) | — |
| 4 | N | `N : A ⟶ A` | 5 | 6 |
| 5 | Cc | `d.coev : I ⟶ A ⊗ A*` | — | 7 (A), 8 (A*) |
| 6 | Ed | `d.ev : A* ⊗ A ⟶ I` | 8 (A*), 6 (A) | — |
| 7 | P | `P : A ⟶ A` | 3 | 9 |
| 8 | C2 | `d.coevDual` | 9 (A), 0 (A*) | — |
| 9 | M | `M : A ⟶ A` | 7 | 10 |
| 10 | E6 | `d.ev` | 2 (A*), 10 (A) | — |

Strands `Strand 11 = Fin 11` (0-cell, creator → consumer): 0 A* Ey→C2, 1 A Ey→Ca, 2 A* E8→E6, 3 A E8→P, 4 A* Eb→Ca, 5 A Eb→N, 6 A N→Ed,
7 A Cc→M, 8 A* Cc→Ed, 9 A P→C2, 10 A M→E6. The words are 1-cells `I ⟶ I`: `wordIn = wordOut = []`. The strand poset `Prec` is the
transitive closure of Cc<Ed, Cc<M, E8<E6, E8<P, Eb<Ca, Eb<N, Ey<C2, Ey<Ca, M<E6, N<Ed, P<C2 (41 incomparable pairs).

## Orders and galleries
Start order (`kL0Word0`): Ey E8 Eb Ca N Cc Ed P C2 M E6 = the identity permutation. End order (`kL46Word0 = rcl28BWord4 =
gamma2SlotRS2Word0 d.TStar`): E8 P Ey C2 Eb Ca N Cc Ed M E6, i.e. position ↦ event `[1, 7, 0, 8, 2, 3, 4, 5, 6, 9, 10]`; 12 inversions.
A position `i : Pos 10 = Fin 10` exchanges the events at slots `i`, `i + 1` (`swapPos`, right action). The L route (the 8 Σ cells
rcl22PStep3/4/5, rcl23PStep3/4/5, rcl24M4, rcl25M4; a fused letter `d.T`/`d.TStar` counts as its two events, so 12 elementary swaps) is
REDUCED; the R route (rcbStep18–22 and GEN's 64 Σ cells, 74 elementary swaps) has 31 back-and-forth pairs. Every swap exchanges two
`Prec`-incomparable events (`IsGallery`), both galleries carry the start order to the end order. The galleries are the data the theorem's
`GalleryEval`s are indexed by; their event pairs (`exchangedFrom`) are recorded as theorems so that a reader can match the step inventory
(`data/res_core_steps.md`) without recomputing.
-/

namespace Cattrace.TwoDualizableData.RcrRES

open Cattrace.NecklaceSigma Cattrace.Combinatorics

/-- The input strands of the eleven events (bottom → top), indexed by the event number. -/
def rcrRESGalInputs : List (List (Strand 11)) := [[], [], [], [1, 4], [5], [], [8, 6], [3], [9, 0], [7], [2, 10]]

/-- The output strands of the eleven events (bottom → top), indexed by the event number. -/
def rcrRESGalOutputs : List (List (Strand 11)) := [[0, 1], [2, 3], [4, 5], [], [6], [7, 8], [], [9], [], [10], []]

/-- The strand routing of the right core's words (`Routing 10 11`: eleven events, eleven strands, closed words). -/
def rcrRESGalRouting : Routing 10 11 where
  inputs e := rcrRESGalInputs.getD (e : ℕ) []
  outputs e := rcrRESGalOutputs.getD (e : ℕ) []
  wordIn := []
  wordOut := []

/-- The start order: the events in the order of `kL0Word0` (the numbering), the identity permutation. -/
def rcrRESGalStart : Order 10 := 1

/-- The end order: position ↦ event of `kL46Word0` (E8 P Ey C2 Eb Ca N Cc Ed M E6), with its inverse (event ↦ position). -/
def rcrRESGalEnd : Order 10 where
  toFun := fun i => [1, 7, 0, 8, 2, 3, 4, 5, 6, 9, 10].getD (i : ℕ) 0
  invFun := fun e => [2, 0, 4, 5, 6, 7, 8, 1, 3, 9, 10].getD (e : ℕ) 0
  left_inv := by decide
  right_inv := by decide

/-- The L gallery: rcl22PStep3 (T = Cc·Ed ↔ P: positions 6, 5), rcl22PStep4 (N ↔ P: 4), rcl22PStep5 (TStar = Eb·Ca ↔ P: 3, 2),
rcl23PStep3 (T ↔ C2: 7, 6), rcl23PStep4 (N ↔ C2: 5), rcl23PStep5 (TStar ↔ C2: 4, 3), rcl24M4 (Ey ↔ E8: 0), rcl25M4 (Ey ↔ P: 1). -/
def rcrRESGalL : Gallery 10 := [6, 5, 4, 3, 2, 7, 6, 5, 4, 3, 0, 1]

/-- The R gallery: rcbStep18–22, then rcgStep1–3, 5–9, 11, 16–20, 24, 28, 29, 36–38, 40, 42, 43, 45, 47–50, 55–60, 64, 68–73, 75, 79, 83,
87, 89, 90, 92, 104, 105, 107–120, the five fused-letter swaps (rcgStep83, 109, 114, 117, 120: `d.TStar = Ey·C2`) as two positions each
(`data/res_core.json`, `routes.R.steps[].elementary_positions`). -/
def rcrRESGalR : Gallery 10 :=
  [1, 2, 3, 4, 5, 3, 2, 1, 0, 5, 4, 3, 2, 1, 8, 7, 6, 5, 4, 5, 7, 6, 9, 8, 7, 7, 8, 7, 7, 8, 7, 8, 9, 6, 7, 3, 2, 3, 4, 5, 6, 7, 5, 6, 7, 8,
   2, 5, 6, 7, 8, 9, 8, 9, 0, 1, 3, 4, 5, 6, 7, 8, 2, 3, 4, 5, 6, 2, 3, 4, 5, 1, 2, 3]

/-- Every strand is created once and consumed once. -/
theorem rcrRESGalRouting_consistent : rcrRESGalRouting.Consistent := by
  unfold Routing.Consistent; decide

/-- The strand poset is acyclic. -/
theorem rcrRESGalRouting_acyclic : rcrRESGalRouting.Acyclic := by
  unfold Routing.Acyclic; decide

/-- The start order is a linear extension of the strand poset. -/
theorem rcrRESGalStart_isLinearExtension : IsLinearExtension rcrRESGalRouting rcrRESGalStart := by decide

/-- The end order is a linear extension of the strand poset. -/
theorem rcrRESGalEnd_isLinearExtension : IsLinearExtension rcrRESGalRouting rcrRESGalEnd := by decide

/-- The L gallery carries the start order to the end order. -/
theorem rcrRESGalL_apply : applyGallery rcrRESGalStart rcrRESGalL = rcrRESGalEnd := by decide

set_option maxRecDepth 8192 in
/-- The R gallery carries the start order to the end order. -/
theorem rcrRESGalR_apply : applyGallery rcrRESGalStart rcrRESGalR = rcrRESGalEnd := by decide

/-- The L gallery is a gallery: every swap exchanges two `Prec`-incomparable adjacent events. -/
theorem rcrRESGalL_isGallery : IsGallery rcrRESGalRouting rcrRESGalStart rcrRESGalL := by
  repeat (first | exact IsGallery.nil _ | refine IsGallery.cons _ (by decide) ?_)

set_option maxRecDepth 8192 in
/-- The R gallery is a gallery: every one of its 74 swaps exchanges two `Prec`-incomparable adjacent events. -/
theorem rcrRESGalR_isGallery : IsGallery rcrRESGalRouting rcrRESGalStart rcrRESGalR := by
  repeat (first | exact IsGallery.nil _ | refine IsGallery.cons _ (by decide) ?_)

set_option maxRecDepth 8192 in
/-- The L gallery is reduced (12 swaps = the 12 inversions between the start and the end order). -/
theorem rcrRESGalL_reduced : IsReducedGallery rcrRESGalL := by
  unfold IsReducedGallery IsReducedWord; decide

/-- The event pairs the L gallery exchanges, in order (first, second), as `exchangedFrom` reads them: (Ed,P), (Cc,P), (N,P), (Ca,P),
(Eb,P), (Ed,C2), (Cc,C2), (N,C2), (Ca,C2), (Eb,C2), (Ey,E8), (Ey,P). -/
theorem rcrRESGalL_pairs : swappedPairs rcrRESGalStart rcrRESGalL =
    [(6, 7), (5, 7), (4, 7), (3, 7), (2, 7), (6, 8), (5, 8), (4, 8), (3, 8), (2, 8), (0, 1), (0, 7)] := by decide

end Cattrace.TwoDualizableData.RcrRES
