import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Strand
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Swaps
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Cast
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Comp
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Tensorator
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Bicategory.Monoidal.NecklaceSigma.HEqTransport
import Cattrace.Bicategory.Monoidal.NecklaceSigma.BraidSlide
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlide
import Cattrace.Bicategory.Monoidal.NecklaceSigma.BraidTransport
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlideTop
import Cattrace.Bicategory.Monoidal.NecklaceSigma.BraidFaces

/-!
# The Σ-commutation library (umbrella)

`Σ` is the landed interchanger `blockInterchange`; the parts: `Basic` (the Gray laws GM1–GM4 of `Σ` by name, the explicit
composition cocycle, far commutation, the Σ-hexagon in its three orientations with the rest of the word, the source and
sink movers), `Strand` (the laws under a strand, `tlComp₂₂ x`), `Swaps` (each engine swap cell is one `Σ` between unit and
associator bookkeeping), `Cast` (`Σ` at a cast), `Comp` (`Σ` against a composite of `n` 1-cells, `sigma_comp_list`,
and a composite box against one event, `sigma_comp_list_left`), `Tensorator` (the tensorator laws T1–T8 and the
cast-conjugation calculus `CastConj`), `Erase` (the erase+sort emitter's hom-level glue: composition and congruence of
cast conjugates, the merged-prefix lemmas, `square_of_castConj`, tactic `cast_conj`), `HEqTransport` (`CastConj.of_heq`, `CastConj.symm`,
the HEq congruences, `sigma_layer_heq`: the strand-law (GM4) transport that braid-separated Σ-cores need), `BraidSlide`
(`star_top`: the braid-separated Σ-core of TOP type proved once by induction on the nesting depth — box depth, insertion prefix
and Cross word as parameters; the emitter's BRAID_SLIDE step instantiates it). `SigmaPastCross` (`CastConj.sigma_past_cross_bundles` / `_above`: an interchanger passing a crossing, as a cast conjugacy — the
PERMUTED head class; `CastConj.cast_left` / `cast_right`). `SinkSlide` (the HEq tools `CastConj.of_heq_same`, `heq_eqToHom_whiskerLeft`, GM2 as HEqs, `heq_sinkBottomPast_hom` /
`_inv`, the wrapper lemma `CastConj.tlComp₂₂_whiskerLeft`, `slideOverT_core`). `BraidTransport` (the braid transport of `Σ` in its first
argument, the two cubical laws of the Gray tensorator as `CastConj`, the whisker re-associations `merge_nest` etc., the depth lifts
`tlComp₂₂_whiskerLeft_lift` / `inner_lift`: the Σ-core of a SIGMA step whose partner sits after a slide-created crossing, pilot 2 `lcj1s17NB7`). `SinkSlideTop` (G2's sink slide at the top). `BraidFaces` (the other faces of the braid slide: `star_bottom`, the
partner below both bundles; `star_in`, the partner inside the bundle the moved event passes, the slots exchanged by (F'); the chain of
faces `CastConj.whisker_chain` along the letters of a composite crossing). SIGMA_LIB.md; REQUIREMENTS.md §b5.
-/
