import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Bicategory.Monoidal.NecklaceSigma.BraidFaces
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaHexagonSrcTop
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkTopSrcSwapHex
import Cattrace.Bicategory.Monoidal.NecklaceSlotMoveSinkSrc.TopInsertRows
import Cattrace.Bicategory.Monoidal.NecklaceSlotMoveSinkSrc.TopSinkPastRows
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnnestTower
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit

/-!
# The Σ-commutation library, part 14: the top-insertion hexagons with a top sink (`NecklaceSigma.TopInsertHexRows`)

(G1 hand E, 2026-10-31, for RESIDUES' last two top-insertion squares: L-A `Sq/RcLblockSwapOpStep44` hex@7, window
`hex_bS44.txt`, and R-A `Sq/PentRPreStep2` hex@12, window `hex_pentR2_12.txt`; both windows generalized `d`-free, the dual pair
`A d.dual` as `y₁ y₂`, the coevaluations as `S, S'`, the dual coevaluation as `F, F₁, F₂`.) Two Σ-hexagons in the engine's
top-insertion spelling (D2's `SigmaHexagonSrcTop` row-1 pattern):

* **Row A** (`sigma_hexagon_src_sinkTop`): the bottom row `sigma_hexagon_src_rest S (srcTopPastCore F S') rest`, each of its
  bottom-spelled cells conjugated by casts to the top-spelled cell of the statement (the carried swap `(sinkSrcSwapBelow F S').symm`
  against `srcTopPastCore F S'`, `srcEmptyPast` against `srcBottomPast`, `sinkSrcSwapAbove` against `srcBottomPast` with the unitor
  (`SinkTopSrcSwapHex`), and the top carry `(tlComp₂₂ x₁ (srcTopPast F S')).symm` against `tlComp₂₂ x₁ (tlComp₂₂ x₂ (srcTopPastCore F S'))`),
  then `CastConj.square_of_castConj_W_eq`.
* **Row B** (`sigma_hexagon_src_sinkTopEmpty`): CR's landed row `sigma_hexagon_sink_top_src F₁ F₂ S rest` (`SinkTopSrcSwapHex`)
  rearranged: its first cell moved to the right and its last cell to the left, both inverted.

Private helpers: the cast fact `isCast_topSinkInsUnitSq`, the two conjugacies behind Row A's carried cell, and the rearrangement of a
hexagon equation in any category.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The unit square of a top-sink insertion (`topSinkInsUnitSq F`, TopInsertRows) is a cast (the sibling of D2's
`isCast_topSrcInsUnitSq`). -/
private theorem isCast_topSinkInsUnitSq {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) : IsCastIso (topSinkInsUnitSq F) := by
  unfold topSinkInsUnitSq
  kit_closure

/-- The inverted top-insertion swap `(sinkSrcSwapBelow F S').symm` against the top-sink core `srcTopPastCore F S'` (both
`srcTopEv y₁ y₂ S' ≫ sinkEv F (z₁ ⊗ z₂) ≅ F ≫ S'`): conjugate. Both are the bottom carry `sinkBottomPast F S'` under the unitor
`𝟙 y₁ ⊗ₘ runitInv y₂` up to casts: `sinkSrcSwapBelow_eq` (TopInsertRows) for the swap, with the tensorator, the associators, the unit square
`topSinkInsUnitSq F` and the unitor `λ_` as the casts; D2's `CastConj.sinkBottomPast_vs_srcTopPastCore` for the core. -/
private theorem CastConj.srcTopPastCore_vs_sinkSrcSwapBelow_inv {y₁ y₂ z₁ z₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B)
    (S' : unitObj B ⟶ z₁ ⊗ z₂) : CastConj (srcTopPastCore F S').hom (sinkSrcSwapBelow F S').inv := by
  refine CastConj.of_both (W := (𝟙 y₁ ⊗ₘ runitInv y₂) ◁ (sinkBottomPast F S').hom) ?_ ?_
  · exact CastConj.inv (W := whiskerLeftIso (𝟙 y₁ ⊗ₘ runitInv y₂) (sinkBottomPast F S').symm)
      (e := (srcTopPastCore F S').symm) (CastConj.sinkBottomPast_vs_srcTopPastCore F S')
  · rw [sinkSrcSwapBelow_eq]
    simp only [Iso.symm_inv, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, squarePaste_hom,
      Category.assoc]
    exact CastConj.comp_left (IsCast.whiskerRight (isCast_tensorLeftComp _ _ _).inv _)
      (CastConj.comp_left (IsCastIso.associator _ _ _) (CastConj.comp_right (CastConj.refl _)
        (IsCast.comp (IsCastIso.associator _ _ _).inv (IsCast.comp (IsCast.whiskerRight (isCast_topSinkInsUnitSq F) _)
          (IsCast.comp (IsCastIso.associator _ _ _) (IsCast.whiskerLeft _ (IsCastIso.leftUnitor _)))))))

/-- The carried cell of Row A: the bottom row's `tlComp₂₂ x₁ (tlComp₂₂ x₂ (srcTopPastCore F S'))` against the engine's top-sink
spelling `(tlComp₂₂ x₁ (srcTopPast F S')).symm`: conjugate (D2's `CastConj.tlComp₂₂_srcTopPastCore_vs_srcTopPast` at the inner strand
`x₂`, inverted, lifted by `CastConj.tlComp₂₂_congr` to the outer strand `x₁`). -/
private theorem CastConj.tlComp₂₂_srcTopPastCore_vs_srcTopPast_inv {x₁ x₂ y₁ y₂ z₁ z₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B)
    (S' : unitObj B ⟶ z₁ ⊗ z₂) :
    CastConj (tlComp₂₂ x₁ (tlComp₂₂ x₂ (srcTopPastCore F S'))).hom (tlComp₂₂ x₁ (srcTopPast (x := x₂) F S')).inv := by
  have h₂ : CastConj (tlComp₂₂ x₂ (srcTopPastCore F S')).hom (srcTopPast (x := x₂) F S').inv := by
    have h := CastConj.inv (W := tlComp₂₂ x₂ (srcTopPastCore F S').symm) (e := srcTopPast (x := x₂) F S')
      (CastConj.tlComp₂₂_srcTopPastCore_vs_srcTopPast F S')
    rwa [tlComp₂₂_symm_inv] at h
  rw [← tlComp₂₂_symm_hom]
  exact CastConj.tlComp₂₂_congr x₁ (e := (srcTopPast (x := x₂) F S').symm) h₂

/-- A hexagon equation `D ≫ A ≫ B = E ≫ G ≫ C` with its first and last cells invertible, read with the first cell moved to the
right and the last to the left: `A ≫ B ≫ C⁻¹ = D⁻¹ ≫ E ≫ G`. -/
private theorem hexagon_rearrange {C : Type*} [Category C] {a b c d e f : C} (D : a ≅ b) (A : b ⟶ c) (Bm : c ⟶ d)
    (Cc : e ≅ d) (E : a ⟶ f) (G : f ⟶ e) (h : D.hom ≫ A ≫ Bm = E ≫ G ≫ Cc.hom) :
    A ≫ Bm ≫ Cc.inv = D.inv ≫ E ≫ G := by
  rw [Iso.eq_inv_comp, reassoc_of% h, Iso.hom_inv_id, Category.comp_id]

/-- **Row A: a source from the top passes the top sink `F` and the source `S'` born under the sunk pair** (`RcLblockSwapOpStep44`'s
`C1, C2, Cc`, window `hex_bS44.txt`): the pair `y₁ y₂` on top, `S'` inserted under it (`srcTopEv`), `F` sinking the pair over `S'`'s
strands, `S` born at the top. Side: the carried swap `(sinkSrcSwapBelow F S').symm` (the bare `F` then the bare `S'`), `S` past the bare
`S'` (`srcEmptyPast`), `S` past the bare `F` (`sinkSrcSwapAbove`); κ: `S` past the sink letter (`srcBottomPast`), `S` past `S'`'s letter
(`srcBottomPast`), then the carried swap under `S`'s strands in the engine's top-sink spelling `(tlComp₂₂ x₁ (srcTopPast F S')).symm`.

Proof: the bottom row `sigma_hexagon_src_rest S (srcTopPastCore F S') rest` (Basic), both sides conjugated cell by cell
(`CastConj.square_of_castConj_W_eq`, Erase): the swap by `CastConj.srcTopPastCore_vs_sinkSrcSwapBelow_inv`, the pass of the bare `S'`
by D2's `CastConj.srcEmptyPast_vs_bottom` (SigmaHexagonSrcTop), the pass of the bare `F` by CR's `CastConj.sinkSrcSwapAbove_vs_bottom`
(SinkTopSrcSwapHex) with the unitor `𝟙 x₁ ⊗ₘ runit x₂` absorbed into the rest (`id_tensorHom_runit_comp_runitInv`), and the carried
cell by `CastConj.tlComp₂₂_srcTopPastCore_vs_srcTopPast_inv`; the associators closing the differing cells are casts. -/
theorem sigma_hexagon_src_sinkTop {y₁ y₂ z₁ z₂ x₁ x₂ T : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S' : unitObj B ⟶ z₁ ⊗ z₂)
    (S : unitObj B ⟶ x₁ ⊗ x₂) (rest : x₁ ⊗ (x₂ ⊗ (z₁ ⊗ z₂)) ⟶ T) :
    (𝟙 y₁ ⊗ₘ (runitInv y₂ ≫ (𝟙 y₂ ⊗ₘ S'))) ◁ ((α_ _ _ _).inv ≫
          (srcBottomPast S (assocInv y₁ y₂ (z₁ ⊗ z₂) ≫ (F ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ lunit (z₁ ⊗ z₂))).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
      ((α_ _ _ _).inv ≫ (srcBottomPast S (𝟙 y₁ ⊗ₘ (runitInv y₂ ≫ (𝟙 y₂ ⊗ₘ S')))).hom ▷
          ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (assocInv y₁ y₂ (z₁ ⊗ z₂) ≫ (F ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ lunit (z₁ ⊗ z₂)))) ≫ rest) ≫ (α_ _ _ _).hom) ≫
      (lunitInv (y₁ ⊗ y₂) ≫ (S ⊗ₘ 𝟙 (y₁ ⊗ y₂)) ≫ assoc x₁ x₂ (y₁ ⊗ y₂)) ◁ ((α_ _ _ _).inv ≫
          (tlComp₂₂ x₁ (srcTopPast F S')).inv ▷ rest ≫ (α_ _ _ _).hom) =
    ((α_ _ _ _).inv ≫ (sinkSrcSwapBelow F S').inv ▷
          ((lunitInv (z₁ ⊗ z₂) ≫ (S ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ assoc x₁ x₂ (z₁ ⊗ z₂)) ≫ rest) ≫ (α_ _ _ _).hom) ≫
      F ◁ ((α_ _ _ _).inv ≫ (srcEmptyPast S' S).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
      ((α_ _ _ _).inv ≫ (sinkSrcSwapAbove F S).hom ▷ ((𝟙 x₁ ⊗ₘ (runitInv x₂ ≫ (𝟙 x₂ ⊗ₘ S'))) ≫ rest) ≫ (α_ _ _ _).hom) := by
  have hv : (𝟙 x₁ ⊗ₘ runit x₂) ≫ (𝟙 x₁ ⊗ₘ (runitInv x₂ ≫ (𝟙 x₂ ⊗ₘ S'))) ≫ rest = (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ S')) ≫ rest := by
    rw [id_tensorHom_comp, Category.assoc, ← Category.assoc (𝟙 x₁ ⊗ₘ runit x₂), id_tensorHom_runit_comp_runitInv,
      Category.id_comp]
  have h₃ := CastConj.sinkSrcSwapAbove_vs_bottom F S ((𝟙 x₁ ⊗ₘ (runitInv x₂ ≫ (𝟙 x₂ ⊗ₘ S'))) ≫ rest)
  rw [hv] at h₃
  refine CastConj.square_of_castConj_W_eq ?_ ?_ (sigma_hexagon_src_rest S (srcTopPastCore F S') rest).symm
  · -- the κ chain against the bottom row's right side: the first four factors coincide, then the carried cell in its two
    -- spellings under `S`'s letter, with the closing associators as casts
    simp only [Category.assoc]
    refine CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _)
      (CastConj.comp (CastConj.refl _) ?_)))
    exact CastConj.whiskerLeft _ (CastConj.comp (CastConj.refl _) (CastConj.cast_right (CastConj.comp_right
      (CastConj.whiskerRight (CastConj.tlComp₂₂_srcTopPastCore_vs_srcTopPast_inv F S') rest) (IsCastIso.associator _ _ _))
      (IsCastIso.associator _ _ _)))
  · -- the side chain against the left side: the swap in its two spellings, then `srcEmptyPast S' S` vs `srcBottomPast S S'` under
    -- `F`, then the last three factors as `sinkSrcSwapAbove F S` vs `srcBottomPast S F` with the unitor absorbed
    simp only [Category.assoc]
    refine CastConj.comp (CastConj.refl _) (CastConj.comp
      (CastConj.whiskerRight (CastConj.srcTopPastCore_vs_sinkSrcSwapBelow_inv F S') _)
      (CastConj.comp (CastConj.refl _) (CastConj.comp ?_ h₃)))
    exact CastConj.whiskerLeft F (CastConj.comp (CastConj.refl _) (CastConj.cast_right (CastConj.comp_right
      (CastConj.whiskerRight (CastConj.srcEmptyPast_vs_bottom S S') rest) (IsCastIso.associator _ _ _))
      (IsCastIso.associator _ _ _)))

/-- **Row B: a source from the unit passes the top-sink pair** (`PentRPreStep2`'s `C7, C2, C1`, window `hex_pentR2_12.txt`): the
top sink `F₁` of the pair `y₁ y₂` over `W`, the bare sink `F₂ : W ⟶ 𝟙`, the bare source `S`. Side: the carried swap
`(sinkTopEmptyPast F₁ F₂).symm` (`F₂` as the top sink under the pair, then the bare `F₁`), `S` past the bare `F₁` (`sinkSrcSwapAbove`),
`S` past the top-sink letter (`srcBottomPast`); κ: `S` past the bare `F₂` (`sinkSrcSwapAbove`), `S` past the sink letter (`srcBottomPast`),
then the carried swap under `S`'s strands in the engine's spelling `(tlComp₂₂ x₁ (tlComp₂₂Top x₂ (sinkTopEmptyPast F₁ F₂))).symm`.

Proof: CR's landed row `sigma_hexagon_sink_top_src F₁ F₂ S rest` (SinkTopSrcSwapHex) is this hexagon with the carried swap on the
side and the carried cell on the κ side, both upright; `hexagon_rearrange` moves the swap to the κ side and the carried cell to the
side, inverting both. -/
theorem sigma_hexagon_src_sinkTopEmpty {y₁ y₂ W x₁ x₂ T : B} (F₁ : y₁ ⊗ y₂ ⟶ unitObj B) (F₂ : W ⟶ unitObj B)
    (S : unitObj B ⟶ x₁ ⊗ x₂) (rest : x₁ ⊗ x₂ ⟶ T) :
    (assocInv y₁ y₂ W ≫ (F₁ ⊗ₘ 𝟙 W) ≫ lunit W) ◁ ((α_ _ _ _).inv ≫ (sinkSrcSwapAbove F₂ S).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
      ((α_ _ _ _).inv ≫ (srcBottomPast S (assocInv y₁ y₂ W ≫ (F₁ ⊗ₘ 𝟙 W) ≫ lunit W)).hom ▷
          ((𝟙 x₁ ⊗ₘ ((𝟙 x₂ ⊗ₘ F₂) ≫ runit x₂)) ≫ rest) ≫ (α_ _ _ _).hom) ≫
      (lunitInv (y₁ ⊗ (y₂ ⊗ W)) ≫ (S ⊗ₘ 𝟙 (y₁ ⊗ (y₂ ⊗ W))) ≫ assoc x₁ x₂ (y₁ ⊗ (y₂ ⊗ W))) ◁ ((α_ _ _ _).inv ≫
          (tlComp₂₂ x₁ (tlComp₂₂Top x₂ (sinkTopEmptyPast F₁ F₂))).inv ▷ rest ≫ (α_ _ _ _).hom) =
    ((α_ _ _ _).inv ≫ (sinkTopEmptyPast F₁ F₂).inv ▷ (S ≫ rest) ≫ (α_ _ _ _).hom) ≫
      (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ F₂) ≫ runit y₂)) ◁ ((α_ _ _ _).inv ≫ (sinkSrcSwapAbove F₁ S).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
      ((α_ _ _ _).inv ≫ (srcBottomPast S (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ F₂) ≫ runit y₂))).hom ▷
          ((𝟙 x₁ ⊗ₘ ((𝟙 x₂ ⊗ₘ F₁) ≫ runit x₂)) ≫ rest) ≫ (α_ _ _ _).hom) := by
  refine hexagon_rearrange (((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkTopEmptyPast F₁ F₂) (S ≫ rest)) ≪≫ α_ _ _ _) _ _
    (whiskerLeftIso (lunitInv (y₁ ⊗ (y₂ ⊗ W)) ≫ (S ⊗ₘ 𝟙 (y₁ ⊗ (y₂ ⊗ W))) ≫ assoc x₁ x₂ (y₁ ⊗ (y₂ ⊗ W)))
      (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ x₁ (tlComp₂₂Top x₂ (sinkTopEmptyPast F₁ F₂))) rest) ≪≫ α_ _ _ _)) _ _ ?_
  simpa only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc] using
    sigma_hexagon_sink_top_src F₁ F₂ S rest

end Cattrace.MonoidalBicategory
