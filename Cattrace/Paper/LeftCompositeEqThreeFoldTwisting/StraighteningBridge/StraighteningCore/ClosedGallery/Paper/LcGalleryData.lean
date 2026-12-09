import Cattrace.Combinatorics.NecklaceGallery

    /-!
    # `lem_left_composite_closed_core_residue` (R2) as an instance of `lem_necklace_sigma_coherence`: the combinatorial DATA

    The left straightening core's two routes on the carrier `Cattrace.Combinatorics.NecklaceGallery` (G1 hand LC, 2026-11-17; the data files
    `lean/.sandbox/G1/cores_A/LC/data/left_core_instance.json` and `data/ra_interface/*.json`, checked by `check_left_core.py`). Kit-independent.
    Events `Ev 10` in the start order `openFrameG1 d M N' P (𝟙) = pentLnAWord0 d M N P (𝟙)` (after the opening casts): 0 E8 (evDual) 1 P 2 C1 (coev)
    3 M 4 E6 (ev) 5 Eb (evDual) 6 Ca (coevDual) 7 N 8 Cc (coev) 9 Ed (ev) 10 Ex (ev). Strands `Strand 11`: 0 C1.0 A (C1→M), 1 C1.1 A* (C1→Ex),
    2 Cc.0 A (Cc→Ex), 3 Cc.1 A* (Cc→Ed), 4 E8.0 A* (E8→E6), 5 E8.1 A (E8→P), 6 Eb.0 A* (Eb→Ca), 7 Eb.1 A (Eb→N), 8 M.0 A (M→E6), 9 N.0 A (N→Ed),
    10 P.0 A (P→Ca). The box `N' = T* ⊙ N ⊙ T` of the hand side is the events Eb Ca N Cc Ed; the slot's `T_A` is C1 Ex. End order (`twistC5Slot d M N P d.T`):
    E8 P Eb Ca N Cc Ed C1 Ex M E6 (17 inversions). Route L (the hand side `lcrHand ≫ eshSplit`, 9 fused Σ cells = 29 elementary swaps, not reduced:
    M|N' and E6|Ex go back and forth) and route R (the generated side pentLnA, pentLnB⁻¹, (B4Open)⁻¹, gamma2Slot stages 1, 3⁻¹, 2⁻¹: 61 elementary swaps)
    carry the start order to the end order; every swap exchanges two `Prec`-incomparable events.
    -/

    namespace Cattrace.TwoDualizableData.LcCore

    open Cattrace.NecklaceSigma Cattrace.Combinatorics

    /-- The input strands of the eleven events (bottom → top), indexed by the event number. -/
    def lcGalInputs : List (List (Strand 11)) := [[], [5], [], [0], [4, 8], [], [10, 6], [7], [], [3, 9], [1, 2]]

    /-- The output strands of the eleven events (bottom → top), indexed by the event number. -/
    def lcGalOutputs : List (List (Strand 11)) := [[4, 5], [10], [0, 1], [8], [], [6, 7], [], [9], [2, 3], [], []]

    /-- The strand routing of the left core's words (`Routing 10 11`: eleven events, eleven strands, closed words). -/
    def lcGalRouting : Routing 10 11 where
      inputs e := lcGalInputs.getD (e : ℕ) []
      outputs e := lcGalOutputs.getD (e : ℕ) []
      wordIn := []
      wordOut := []

    /-- The start order: the identity permutation (the events are numbered in the order of `pentLnAWord0`). -/
    def lcGalStart : Order 10 := 1

    /-- The end order: position ↦ event of `twistC5Slot d M N P d.T` (E8 P Eb Ca N Cc Ed C1 Ex M E6), with its inverse. -/
    def lcGalEnd : Order 10 where
      toFun := fun i => [0, 1, 5, 6, 7, 8, 9, 2, 10, 3, 4].getD (i : ℕ) 0
      invFun := fun e => [0, 1, 7, 9, 10, 2, 3, 4, 5, 6, 8].getD (e : ℕ) 0
      left_inv := by decide
      right_inv := by decide

    /-- The L gallery (hand side): the 9 fused Σ cells h1–h9 of HAND_CELLS.md as elementary swaps (`data/left_core_instance.json`). -/
    def lcGalL : Gallery 10 := [4, 5, 6, 7, 8, 3, 4, 5, 6, 7, 9, 7, 6, 5, 4, 3, 9, 9, 3, 4, 5, 6, 7, 8, 2, 3, 4, 5, 6]

    /-- The R gallery (generated side): pentLnA steps, pentLnB⁻¹, (B4Open)⁻¹, gamma2Slot stage 1, 3⁻¹, 2⁻¹ as elementary swaps. -/
    def lcGalR : Gallery 10 :=
      [7, 6, 5, 4, 3, 2, 1, 0, 2, 1, 5, 4, 3, 4, 7, 6, 5, 8, 7, 9, 8, 7, 6, 7, 3, 2, 5, 4, 3, 2, 3, 2, 1, 4, 3, 2, 7, 8, 9, 8, 9, 0, 1, 5, 6, 7, 8, 4, 3, 5, 4, 6, 5, 7, 6, 2, 3, 4, 2, 3, 1]

    /-- Every strand is created once and consumed once. -/
    theorem lcGalRouting_consistent : lcGalRouting.Consistent := by
      unfold Routing.Consistent; decide

    /-- The strand poset is acyclic. -/
    theorem lcGalRouting_acyclic : lcGalRouting.Acyclic := by
      unfold Routing.Acyclic; decide

    /-- The start order is a linear extension of the strand poset. -/
    theorem lcGalStart_isLinearExtension : IsLinearExtension lcGalRouting lcGalStart := by decide

    /-- The end order is a linear extension of the strand poset. -/
    theorem lcGalEnd_isLinearExtension : IsLinearExtension lcGalRouting lcGalEnd := by decide

    set_option maxRecDepth 8192 in
    /-- The L gallery carries the start order to the end order. -/
    theorem lcGalL_apply : applyGallery lcGalStart lcGalL = lcGalEnd := by decide

    set_option maxRecDepth 8192 in
    /-- The R gallery carries the start order to the end order. -/
    theorem lcGalR_apply : applyGallery lcGalStart lcGalR = lcGalEnd := by decide

    set_option maxRecDepth 8192 in
    /-- The L gallery is a gallery: every swap exchanges two `Prec`-incomparable adjacent events. -/
    theorem lcGalL_isGallery : IsGallery lcGalRouting lcGalStart lcGalL := by
      repeat (first | exact IsGallery.nil _ | refine IsGallery.cons _ (by decide) ?_)

    set_option maxRecDepth 8192 in
    /-- The R gallery is a gallery: every one of its 61 swaps exchanges two `Prec`-incomparable adjacent events. -/
    theorem lcGalR_isGallery : IsGallery lcGalRouting lcGalStart lcGalR := by
      repeat (first | exact IsGallery.nil _ | refine IsGallery.cons _ (by decide) ?_)

    set_option maxRecDepth 8192 in
    /-- The event pairs the L gallery exchanges, in order, each sorted as `exchangedFrom`'s `sortPair` does (lower event number first). -/
    theorem lcGalL_pairs : swappedPairs lcGalStart lcGalL = [(4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (4, 10), (3, 9), (3, 8), (3, 7), (3, 6), (3, 5), (4, 10), (4, 10), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9)] := by decide

    set_option maxRecDepth 8192 in
    /-- The event pairs the R gallery exchanges, in order, each sorted as `exchangedFrom`'s `sortPair` does. -/
    theorem lcGalR_pairs : swappedPairs lcGalStart lcGalR =
        [(7, 8), (6, 8), (5, 8), (4, 8), (3, 8), (2, 8), (1, 8), (0, 8), (1, 2), (0, 2), (4, 5), (3, 5), (1, 5), (1, 3), (6, 7), (4, 7), (1, 7), (6, 9), (4, 9), (6, 10), (4, 10), (9, 10), (1, 10), (1, 9), (3, 5), (0, 3), (7, 10), (5, 10), (0, 10), (3, 10), (0, 3), (0, 10), (0, 2), (3, 5), (5, 10), (2, 5), (1, 9), (4, 9), (6, 9), (4, 6), (4, 9), (0, 8), (5, 8), (3, 7), (1, 3), (3, 6), (3, 9), (7, 10), (2, 7), (1, 10), (1, 2), (6, 10), (2, 6), (9, 10), (2, 9), (7, 8), (1, 8), (6, 8), (1, 7), (6, 7), (1, 5)] := by decide

    end Cattrace.TwoDualizableData.LcCore
    