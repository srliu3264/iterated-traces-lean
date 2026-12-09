import Cattrace.Bicategory.Monoidal.QuasistrictInterchanger
import Cattrace.Bicategory.Monoidal.QuasistrictInterchangerLaws

/-!
# Layout independence of the swap cell, I: the elementary identity (Σ-b) in the kit's letters

DAG node `lem_sigma_swap_layout_independence` (stage 2, G3 hand LB, 2026-11-12), the semantic half of the interchanger-coherence
theorem `lem_necklace_sigma_coherence` (G2). SOURCE: Schommer-Pries, *The classification of two-dimensional extended topological
field theories*, Lemma `lma:QSbraidinggivenbyinterchange` (`literature/schommer-pries-classification-2d-etfts/src/chap2-SymBicat.tex`
l. 2413-2447): in a quasistrict symmetric monoidal 2-category the coherence cells `β_{(f,f')}` are determined by the interchangers
`φ^⊗` and the components `β_{a,b}`; Definition `def:quasistrict` (QS.2), (QS.3) (l. 2388-2409) for the casts. Derivation, kit normal
forms and edge cases: G1 hand L, `lean/.sandbox/G1/tc_rcLA/LAYOUT_INDEPENDENCE.md` (md5 3acc9b46), §§1-4.

## What is stated here
The kit's swap cell is `blockInterchange f g : (𝟙 X ⊗ₘ g) ≫ (f ⊗ₘ 𝟙 Y') ≅ (f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ g)` (ShadowRearrangement.lean l. 136), and
`(blockInterchange f g).inv = (interchanger f g).hom = Σ_{f,g}` reads "f first → g first" (`blockInterchange_eq_interchanger_symm`,
QuasistrictInterchangerLaws.lean l. 445). **Lemma (Σ-b)** `blockInterchange_inv_whiskerRight_braid`: for events `f : X ⟶ X'`,
`g : Y ⟶ Y'` on disjoint strands,
  `(blockInterchange f g).inv ▷ braid X' Y' = eqToHom p ≫ braid X Y ◁ (blockInterchange g f).hom ≫ eqToHom q`,
with `p : ((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ g)) ≫ braid X' Y' = braid X Y ≫ ((𝟙 Y ⊗ₘ f) ≫ (g ⊗ₘ 𝟙 X'))` (`interchanger_source_comp_braid`) and
`q : braid X Y ≫ ((g ⊗ₘ 𝟙 X) ≫ (𝟙 Y' ⊗ₘ f)) = ((𝟙 X ⊗ₘ g) ≫ (f ⊗ₘ 𝟙 Y')) ≫ braid X' Y'` (`braid_comp_interchanger_target`), the 1-cell
equalities of the (QS.2) fields `braid_natural_id_snd f`, `braid_natural_id_fst g` with `Category.assoc`. Reading: on the near side
of the crossing the reordering "f first → g first" is `(blockInterchange f g).inv`; on the far side the blocks are swapped and the
same reordering is `(blockInterchange g f).hom`; so Σ_{f,g} ▷ b = (b ◁ Σ_{g,f})⁻¹ modulo casts. Also stated: the inverse form
`blockInterchange_hom_whiskerRight_braid` (`.hom ▷ b = eqToHom q⁻¹ ≫ b ◁ .inv ≫ eqToHom p⁻¹`), the twin
`braid_whiskerLeft_blockInterchange` (`b ◁ (blockInterchange g f).inv = eqToHom q ≫ (blockInterchange f g).hom ▷ b ≫ eqToHom p`), and step B1's output in the kit's letters:
the two-argument naturality cell of the braiding is the swap cell seen through the crossing, in both spellings
(`braidNat_hom_eq_blockInterchange`, `braidNat_hom_eq_blockInterchange_whiskerRight`).
Every one is a one-line corollary of the landed interchanger forms `interchanger_whiskerRight_braid`,
`interchanger_inv_whiskerRight_braid`, `braid_whiskerLeft_interchanger`, `braidNat_hom_eq_interchanger`,
`braidNat_eq_interchanger_whiskerRight` (QuasistrictInterchanger.lean l. 371-493, themselves from `braidNat_eq_interchanger` l. 316 =
the node's proof step B1) with `blockInterchange_eq_interchanger_symm`. Nothing landed is restated.

## The claim in words (layout independence), and what waits
A LAYOUT of the transposition `(f, g)` is a spelling of the two-event window: the positions of f's and g's strands among the other
strands, the crossings between them (of other strands, or of f's block with g's), the depth (`𝟙 R ⊗ₘ f ⊗ₘ 𝟙 S`), and the kit kind
realizing it — the eight swap kinds of G1's census (`srcBottomPast`, `sinkBottomPast`, `blockInterchange`, `srcEmptyPast`,
`sinkTopEmptyPast`, `sinkSrcSwapAbove`, `sinkSrcSwapBelow`, `srcTopPast`), nested by `tlComp₂₂(Top)` and spliced by
`whiskerLeftIso`/`whiskerRightIso`/`α_`. CLAIM (B4): two kit swap cells spelling the same transposition of the same necklace word at
any two layouts agree after `eqToHom` conjugation, `Σ^{layout₁} = eqToHom h ≫ Σ^{layout₂} ≫ eqToHom h'`. Its ingredients are
landed: the kit normal forms (K) `srcBottomPast_hom_eq_sigma`, `sinkBottomPast_hom_eq_sigma`, `srcEmptyPast_hom_eq_sigma`,
`sinkTopEmptyPast_hom_eq_sigma`, `srcTopPastCore_hom_eq_sigma` (NecklaceSigma/Swaps.lean l. 43-118), the mixed kinds through
`sink_src_swap_core` (JumpCross.lean l. 718), `src_src_swap_core` (SrcSrcSwap.lean l. 39); depth in and out of `blockInterchange`:
`blockInterchange_tensorHom_id_eqToHom_conj` (D-i), `id_tensorHom_blockInterchange_eqToHom_conj` (D-ii),
`blockInterchange_tensorHom_id_id_tensorHom_eqToHom_conj` (D-iii) (QuasistrictInterchangerLaws.lean l. 499-520); a swap past a
crossing of OTHER strands: `braidNat_natural` (BraidingNaturality.lean l. 81) with the (QS.2) casts (B2, edge case (ii)); a swap past
the crossing of f's block with g's: (Σ-b) here (B1); nested or merged crossings split by `hexR_hom_eqToHom`/`hexS_hom_eqToHom` and
cancelled by `braid_braid_eq_id` (QS.1, edge case (iii)); fused letters: `blockInterchange_comp_right_hom`,
`blockInterchange_comp_left_hom` (NecklaceSigma/Basic.lean l. 66, 78) (B5); an identity event or a crossing component as event: a
cast (edge cases (i), (iv)). A source's or sink's OWN-leg crossing is not a layout change and not covered (edge case (vi)). The edge
cases are numbered as in G1's LAYOUT_INDEPENDENCE.md §4, (i)-(vi); the node lists (i)-(iv) and names the shared strand and the own-leg
crossing, (v) and (vi) here, without numbers.
RE-NESTING (B6, the proviso of the rcL_sideB truth check): the `eqToHom` segments between the Σ cells of a route are strict
equalities between two spellings of one word that may RE-BRACKET it, RE-WHISKER it (another depth `𝟙 R ⊗ₘ _ ⊗ₘ 𝟙 S`) or CHANGE THE
FRAME of a swap cell (the letters adjacent to it and the rest it is whiskered over, e.g. after a slide or a jump moved strands across
crossings); a swap cell whiskered at one spelling moves along such a segment to its cast-conjugate at the other, so swap cells are
compared up to these casts, and a route whose casts re-nest the word between its Σ cells is covered.
WAITING ITEMS (not in this module): B0, that all spellings of one word are equal 1-cells (the engine's `src_above` re-insertions
differ by a braid letter pushed by (QS.2)/(QS.3) to the consuming sink and absorbed there) — the test case is rcR_sideB's
`rcRpentRnBOpStep1` / `rcRbrBslotStep1` (rightB §0(a)); the kit-shape rows `*_eq_swapCell` over the formal carrier (G2's), and the two
(K) rows still missing in `_hom_eq_sigma` form, `sinkSrcSwapAbove_hom_eq_sigma` (NecklaceSlotOpenUnits.lean l. 52) and
`srcTopPast_hom_eq_sigma` (NecklaceSrcTop.lean l. 65).
The generic statement `sigma_swap_layout_independent` (B4 with the transport B6) needs a formal carrier for layouts — events over
`Fin n`, the strand poset, linear extensions, spellings, swap moves, galleries and their evaluation — which G2's drafter defines as
`Cattrace.Bicategory.Monoidal.NecklaceSigma.Formal` (NAMES.md, not landed on 2026-11-12); by the leads' decision it is stated over that
module once it lands (a re-landing of this module, or the drafter's module importing this one), not over an ad-hoc carrier here.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans Cattrace.MonoidalBicategory

namespace Cattrace

section SigmaB

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStruct B]

open MonoidalBicategory BraidedMonoidalBicategory

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

namespace MonoidalBicategory

/-- **Lemma (Σ-b)**, `lem_sigma_swap_layout_independence` B1: the swap cell `Σ_{f,g} = (blockInterchange f g).inv` ("f first → g first")
followed by the crossing `b_{X',Y'}` of the two events' blocks is the crossing `b_{X,Y}` followed by the swap cell on the far side,
`(blockInterchange g f).hom` (the blocks swapped by the crossing, the same reordering), conjugated by the casts `p`
(`interchanger_source_comp_braid`, from `braid_natural_id_snd f`) and `q` (`braid_comp_interchanger_target`, from `braid_natural_id_fst g`).
PROOF (Schommer-Pries, Lemma `lma:QSbraidinggivenbyinterchange`; node step B1): the braiding's naturality cell `braidNat f g` computed by
`StrongTrans.naturality_comp` along the two factorizations `(f ×ₘ 𝟙) ≫ (𝟙 ×ₘ g)` and `(𝟙 ×ₘ g) ≫ (f ×ₘ 𝟙)` of `f ×ₘ g` is, up to the
cubical and (QS.2) casts, `b ◁ Σ_{g,f}⁻¹` and `Σ_{f,g} ▷ b` respectively (`braidNat_eq_interchanger`, `braidNat_eq_interchanger_whiskerRight`);
equating gives `interchanger_whiskerRight_braid`, which is this statement with `Σ = (blockInterchange ·).inv`
(`blockInterchange_eq_interchanger_symm`). -/
theorem blockInterchange_inv_whiskerRight_braid {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (blockInterchange f g).inv ▷ braid X' Y' =
      eqToHom (interchanger_source_comp_braid f g) ≫ braid X Y ◁ (blockInterchange g f).hom ≫
        eqToHom (braid_comp_interchanger_target f g) := by
  rw [blockInterchange_eq_interchanger_symm f g, Iso.symm_inv, blockInterchange_hom_eq_interchanger_inv g f]
  exact interchanger_whiskerRight_braid f g

/-- (Σ-b) in the inverse form: `(blockInterchange f g).hom ▷ b_{X',Y'} = eqToHom q⁻¹ ≫ b_{X,Y} ◁ (blockInterchange g f).inv ≫ eqToHom p⁻¹`
(both sides of `blockInterchange_inv_whiskerRight_braid` inverted; `interchanger_inv_whiskerRight_braid`). -/
theorem blockInterchange_hom_whiskerRight_braid {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (blockInterchange f g).hom ▷ braid X' Y' =
      eqToHom (braid_comp_interchanger_target f g).symm ≫ braid X Y ◁ (blockInterchange g f).inv ≫
        eqToHom (interchanger_source_comp_braid f g).symm := by
  rw [blockInterchange_hom_eq_interchanger_inv f g, blockInterchange_eq_interchanger_symm g f, Iso.symm_inv]
  exact interchanger_inv_whiskerRight_braid f g

/-- The twin of (Σ-b), solved for the far side: `b_{X,Y} ◁ (blockInterchange g f).inv = eqToHom q ≫ (blockInterchange f g).hom ▷ b_{X',Y'} ≫
eqToHom p` — the far-side swap `Σ_{g,f} = (blockInterchange g f).inv` after the crossing is the near-side `Σ_{f,g}⁻¹ = (blockInterchange f g).hom`
before it (`braid_whiskerLeft_interchanger`). -/
theorem braid_whiskerLeft_blockInterchange {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    braid X Y ◁ (blockInterchange g f).inv =
      eqToHom (braid_comp_interchanger_target f g) ≫ (blockInterchange f g).hom ▷ braid X' Y' ≫
        eqToHom (interchanger_source_comp_braid f g) := by
  rw [blockInterchange_eq_interchanger_symm g f, Iso.symm_inv, blockInterchange_hom_eq_interchanger_inv f g]
  exact braid_whiskerLeft_interchanger f g

/-- Step B1's output in the kit's letters, first spelling: the two-argument naturality cell of the braiding is the far-side swap cell
`(blockInterchange g f).hom` whiskered by `b_{X,Y}`, between the casts `tensorHom_comp_braid_split f g` and `braid_comp_split_tensorHom f g`
(`braidNat_hom_eq_interchanger`; Schommer-Pries's "β_{(f,f')} is determined by φ^⊗"). -/
theorem braidNat_hom_eq_blockInterchange {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (braidNat f g).hom =
      eqToHom (tensorHom_comp_braid_split f g) ≫ braid X Y ◁ (blockInterchange g f).hom ≫
        eqToHom (braid_comp_split_tensorHom f g) := by
  rw [blockInterchange_hom_eq_interchanger_inv g f]
  exact braidNat_hom_eq_interchanger f g

/-- Step B1's output in the kit's letters, second spelling: the naturality cell of the braiding is the near-side swap cell
`(blockInterchange f g).inv` whiskered by `b_{X',Y'}`, between the casts `tensorHom_comp_braid_split' f g` and
`split_comp_braid_eq_braid_comp_tensorHom f g` (`braidNat_eq_interchanger_whiskerRight`). -/
theorem braidNat_hom_eq_blockInterchange_whiskerRight {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (braidNat f g).hom =
      eqToHom (tensorHom_comp_braid_split' f g) ≫ (blockInterchange f g).inv ▷ braid X' Y' ≫
        eqToHom (split_comp_braid_eq_braid_comp_tensorHom f g) := by
  rw [blockInterchange_eq_interchanger_symm f g, Iso.symm_inv, braidNat_eq_interchanger_whiskerRight f g]
  simp only [Iso.trans_hom, eqToIso.hom, whiskerRightIso_hom]

end MonoidalBicategory

end SigmaB

end Cattrace
