import Cattrace.Bicategory.Monoidal.NecklaceSigma.SwapWindowIndependence
import Cattrace.Combinatorics.LinearExtensionGallery
import Cattrace.Bicategory.Monoidal.NecklaceSigmaCoherence.SwapCells
import Cattrace.Bicategory.Monoidal.NecklaceSigmaCoherence.GalleriesStep

/-!
# Coherence of Σ-galleries (`lem_necklace_sigma_coherence`, node A): the statement

Statement skeleton (G2 worker s2core, 2026-11-12; named sorries with their proofs in words, dag/nodes/lem_necklace_sigma_coherence.json
S0–S8). Carrier: `Cattrace.Combinatorics.NecklaceGallery` (events, strand poset, linear extensions, galleries), G1's
`Cattrace.Combinatorics.MatsumotoFin` (node C), `Cattrace.Combinatorics.LinearExtensionGallery` (node D),
`Cattrace.Bicategory.Monoidal.NecklaceSigma.Formal` and `…SwapWindowIndependence` (node B). A path in the complex is a `GalleryEval sp g sp'`:
a gallery `g` with a spelling at every vertex and a `SwapWindow` at every edge; its 2-cell is `GalleryEval.eval`.
CLAIMS: (A1) two reduced galleries between the same spellings compose to the same 2-cell; (A2) any two galleries do; the relations used:
the square (two disjoint swaps commute), the hexagon (three pairwise incomparable events), the cancellation (`swapCellSp_comp_swapCellSp`).
(A3) is the instance clause for the bridge cores: their two sides, read as `GalleryEval`s between the same spellings, are equal by A2.
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
open scoped Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {n m : ℕ} {r : Routing n m}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- **A1 (reduced form)** (PROVED 2026-11-17, s2core; `GalleriesStep`): two REDUCED galleries from the spelling `sp` to the spelling `sp'` compose to the same 2-cell. PROOF (S5, S6):
`matsumoto_adjacentTranspositions` connects the two words by braid relations and commutations through reduced words;
`IsGallery.braidStep` keeps them galleries of linear extensions; each braid relation is `swapCell_hexagon`, each commutation
`swapCell_square`, the corner spellings identified by S0 and the windows transported by `swapCellSp_transport`. -/
theorem sigma_gallery_coherence_reduced {I : Interp r B} {ℓ ℓ' : Order n} {sp : Spelling I ℓ} {sp' : Spelling I ℓ'} {g g' : Gallery n}
    (G : GalleryEval sp g sp') (G' : GalleryEval sp g' sp') (hg : IsReducedGallery g) (hg' : IsReducedGallery g') :
    G.eval = G'.eval := by
  have hpath : Relation.ReflTransGen MatsumotoStep g g' :=
    reflTransGen_matsumotoStep_of_braidStep (matsumoto_adjacentTranspositions hg hg' (G.wordProd_eq G'))
  obtain ⟨G₀, e₀⟩ := GalleryEval.exists_of_reflTransGen G hpath
  rw [e₀, GalleryEval.eval_eq_of_same_word G₀ G', eqToHom_refl, Category.id_comp]

/-- **A2 (main form)** (PROVED 2026-11-17, s2core; `GalleriesStep`): ANY two galleries from the spelling `sp` to the spelling `sp'` compose to the same 2-cell. PROOF (S7):
`tits_adjacentTranspositions` reduces each word to a reduced one by braid relations, commutations and deletions through galleries
(`IsGallery.reflTransGen_matsumotoStep`); a deletion is `swapCellSp_comp_swapCellSp`; then A1. The instance clause A3 of the node: a bridge
core whose two sides are `GalleryEval`s between the same spellings (its Σ cells the swap cells of their windows by `eq_swapCellSp_of_spelled`,
its eqToHom segments the transports of B6) is this theorem. -/
theorem sigma_gallery_coherence {I : Interp r B} {ℓ ℓ' : Order n} {sp : Spelling I ℓ} {sp' : Spelling I ℓ'} {g g' : Gallery n}
    (G : GalleryEval sp g sp') (G' : GalleryEval sp g' sp') : G.eval = G'.eval := by
  obtain ⟨g₀, hred₀, -, hpath₀⟩ := tits_adjacentTranspositions g
  obtain ⟨g₀', hred₀', -, hpath₀'⟩ := tits_adjacentTranspositions g'
  obtain ⟨G₀, e₀⟩ := GalleryEval.exists_of_reflTransGen G hpath₀
  obtain ⟨G₀', e₀'⟩ := GalleryEval.exists_of_reflTransGen G' hpath₀'
  rw [e₀, e₀']
  exact sigma_gallery_coherence_reduced G₀ G₀' hred₀ hred₀'

end Cattrace.MonoidalBicategory.NecklaceSigma
