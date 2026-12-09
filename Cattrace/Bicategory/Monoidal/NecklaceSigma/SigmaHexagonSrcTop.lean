import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Bicategory.Monoidal.NecklaceSigma.BraidFaces
import Cattrace.Bicategory.Monoidal.NecklaceSlotMoveSinkSrc.TopInsertRows
import Cattrace.Bicategory.Monoidal.NecklaceSlotMoveSinkSrc.TopSinkPastRows
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnnestTower
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SortProper2
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkHexInvDown

/-!
# The Σ-commutation library, part 7: the hexagons of the top-insertion cells (G3 / D2_CORE, 2026-10-31)

When the first events of a necklace word are sources inserted into the EMPTY stacking, the engine spells their swaps with the
top-insertion cells — `srcEmptyPast S' S` (two sources at the top of the empty stacking), `srcTopPast F S` (a source inserted at
the top past the top-pair sink), the "both inserted at the top above `x`" composite
`α_ ≪≫ whiskerLeftIso (runitInv x) (tlComp₂₂ x (srcEmptyPast S' S)) ≪≫ (α_).symm` — not with the bottom carries `srcBottomPast`
of `sigma_hexagon_src_rest`. This module holds the Σ-hexagons in that spelling, one row per geometry, each proved from the
bottom row by conjugating the top-spelled cells to the bottom-spelled ones by casts (R0: the unit forms `topSrcUnit`,
`topSrcInsUnitSq`, the tensorator `tensorLeftComp`, the associators), then `CastConj.square_of_castConj_W_eq` — the source twin of
`sigma_hexagon_sink_top_iso` (SortProper2).

Rows (hand squares of the rcL/rcR side leaves, "side has 2 extra swaps" class; the generator `la_seqdiff/gen/gen_seqdiff.py` cites them):
* `sigma_hexagon_src_top`: three sources opening the word (`PentLPreStep2`'s `C1, C5, Cc`): `S₁` into the empty stacking, `S₂` below it,
  `S₃` below both; the third passes the second then the first, against: the second passes the first first.
Further rows (the sink-top sibling `srcTopPast F S` with its three-down lift, the mixed geometries of `blockSwapOpStep11/33/44`)
are added as they are proved.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ## The unit forms of a top source are casts -/

/-- The top-source unit form `topSrcUnit S : S ≅ srcEv S I ≫ (𝟙 z₁ ⊗ₘ runit z₂)` is a cast (R0: unitors, associators). -/
theorem isCast_topSrcUnit {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) : IsCastIso (topSrcUnit S) := by
  unfold topSrcUnit
  kit_closure

/-- The insert-kind unit square `topSrcInsUnitSq S : 𝟙 I ≫ srcEv S I ≅ S ≫ (𝟙 z₁ ⊗ₘ runitInv z₂)` is a cast. -/
theorem isCast_topSrcInsUnitSq {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) : IsCastIso (topSrcInsUnitSq S) := by
  unfold topSrcInsUnitSq
  kit_closure

/-- The bare source on its pair is the source inserted at the empty rest followed by the right unitor of the pair (the 1-cell
equation of the cast `topSrcUnit`). -/
theorem topSrcUnit_eq {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    S = (lunitInv (unitObj B) ≫ (S ⊗ₘ 𝟙 (unitObj B)) ≫ assoc z₁ z₂ (unitObj B)) ≫ (𝟙 z₁ ⊗ₘ runit z₂) :=
  (isCast_topSrcUnit S).choose

/-- `(𝟙 x₁ ⊗ₘ runit x₂) ≫ (𝟙 x₁ ⊗ₘ runitInv x₂)` is the identity 1-cell (strict unitors). -/
theorem id_tensorHom_runit_comp_runitInv (x₁ x₂ : B) :
    (𝟙 x₁ ⊗ₘ runit x₂) ≫ (𝟙 x₁ ⊗ₘ runitInv x₂) = 𝟙 (x₁ ⊗ (x₂ ⊗ unitObj B)) := by
  simp only [runit_eqToHom, runitInv_eqToHom, id_tensorHom_eqToHom, eqToHom_trans, eqToHom_refl]

/-! ## The top-spelled cells against the bottom-spelled ones -/

/-- The top-empty swap of two sources (`srcEmptyPast S' S`: `S'` bare, `S` inserted below it) is conjugate to the bottom carry of `S`
past `S'` at the unit (`srcBottomPast S S'`): `srcEmptyPast_eq`, the casts `λ_`, `topSrcInsUnitSq`, `tensorLeftComp`. -/
theorem CastConj.srcEmptyPast_vs_bottom {y₁ y₂ z : B} (S : unitObj B ⟶ y₁ ⊗ y₂) (S' : unitObj B ⟶ z) :
    CastConj (srcBottomPast S S').hom (srcEmptyPast S' S).hom := by
  rw [srcEmptyPast_eq]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, squarePaste_hom, Iso.symm_hom, Category.assoc]
  refine CastConj.comp_left (IsCast.whiskerRight (IsCastIso.leftUnitor _).inv _) (CastConj.comp_left (IsCastIso.associator _ _ _) ?_)
  refine CastConj.comp_right (CastConj.id_whiskerLeft_castConj _).symm ?_
  exact IsCast.comp (IsCastIso.associator _ _ _).inv (IsCast.comp (IsCast.whiskerRight (isCast_topSrcInsUnitSq S) _)
    (IsCast.comp (IsCastIso.associator _ _ _) (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _))))

/-- The engine's "both inserted at the top above `x₂`" wrapper, decomposed: the whiskered core `tlWhisk x₁ (tlComp₂₂ x₂ θ)` under the
unitor `runitInv x₂`, between the associator casts. -/
theorem tlComp₂₂_topWrap_hom {x₁ x₂ R R' R₁ : B} {E₁ : unitObj B ⟶ R'} {E₂ : R' ⟶ R₁} {E₁' : unitObj B ⟶ R} {E₂' : R ⟶ R₁}
    (θ : E₁ ≫ E₂ ≅ E₁' ≫ E₂') :
    (tlComp₂₂ x₁ (α_ _ _ _ ≪≫ whiskerLeftIso (runitInv x₂) (tlComp₂₂ x₂ θ) ≪≫ (α_ _ _ _).symm)).hom =
      (tlComp₂₂ x₁ (α_ (runitInv x₂) (𝟙 x₂ ⊗ₘ E₁) (𝟙 x₂ ⊗ₘ E₂))).hom ≫
        (𝟙 x₁ ⊗ₘ runitInv x₂) ◁ (tlWhisk x₁ (tlComp₂₂ x₂ θ)).hom ≫
        (tlComp₂₂ x₁ (α_ (runitInv x₂) (𝟙 x₂ ⊗ₘ E₁') (𝟙 x₂ ⊗ₘ E₂')).symm).hom := by
  simp only [tlComp₂₂_trans, tlComp₂₂_whiskerLeftIso, Iso.trans_hom, whiskerLeftIso_hom]

/-- The bottom row's carried swap `tlComp₂₂ x₁ (tlComp₂₂ x₂ θ)`, decomposed: the same core between the tensorator casts. -/
theorem tlComp₂₂_tlComp₂₂_hom {x₁ x₂ R R' R₁ : B} {E₁ : unitObj B ⟶ R'} {E₂ : R' ⟶ R₁} {E₁' : unitObj B ⟶ R} {E₂' : R ⟶ R₁}
    (θ : E₁ ≫ E₂ ≅ E₁' ≫ E₂') :
    (tlComp₂₂ x₁ (tlComp₂₂ x₂ θ)).hom =
      (tensorLeftComp x₁ _ _).hom ≫ (tlWhisk x₁ (tlComp₂₂ x₂ θ)).hom ≫ (tensorLeftComp x₁ _ _).inv := by
  generalize tlComp₂₂ x₂ θ = ψ
  simp only [tlComp₂₂, Iso.trans_hom, Iso.symm_hom]

/-- The middle of the wrapper: the core under the cancelling unitors `ρ`, `ρ•` is conjugate to the core. -/
theorem CastConj.topWrap_mid {x₁ x₂ Z T : B} {s t : x₁ ⊗ (x₂ ⊗ unitObj B) ⟶ Z} (core : s ⟶ t) (rest : Z ⟶ T) :
    CastConj (core ▷ rest) ((𝟙 x₁ ⊗ₘ runit x₂) ◁ (((𝟙 x₁ ⊗ₘ runitInv x₂) ◁ core) ▷ rest)) := by
  rw [Bicategory.whisker_assoc]
  simp only [whiskerLeft_comp]
  refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _))
    (CastConj.comp_right ?_ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv))
  refine CastConj.merge_θ ?_
  rw [id_tensorHom_runit_comp_runitInv]
  exact (CastConj.id_whiskerLeft_castConj _).symm

/-- A cell after the bare source `S₃` against a cell after the source at the unit: the unit form `topSrcUnit` (a cast) carries the
unitor `𝟙 x₁ ⊗ₘ runit x₂` into the second cell. -/
theorem CastConj.whiskerLeft_topSrcUnit {x₁ x₂ T : B} (S₃ : unitObj B ⟶ x₁ ⊗ x₂) {s t : x₁ ⊗ (x₂ ⊗ unitObj B) ⟶ T} {A : s ⟶ t}
    {s' t' : x₁ ⊗ x₂ ⟶ T} {Y : s' ⟶ t'} (h : CastConj A ((𝟙 x₁ ⊗ₘ runit x₂) ◁ Y)) :
    CastConj ((lunitInv (unitObj B) ≫ (S₃ ⊗ₘ 𝟙 (unitObj B)) ≫ assoc x₁ x₂ (unitObj B)) ◁ A) (S₃ ◁ Y) := by
  refine CastConj.of_both
    (W := ((lunitInv (unitObj B) ≫ (S₃ ⊗ₘ 𝟙 (unitObj B)) ≫ assoc x₁ x₂ (unitObj B)) ≫ (𝟙 x₁ ⊗ₘ runit x₂)) ◁ Y) ?_
    (CastConj.whiskerLeft_congr (topSrcUnit_eq S₃).symm (CastConj.refl Y))
  rw [Bicategory.comp_whiskerLeft (lunitInv (unitObj B) ≫ (S₃ ⊗ₘ 𝟙 (unitObj B)) ≫ assoc x₁ x₂ (unitObj B)) (𝟙 x₁ ⊗ₘ runit x₂) Y]
  exact CastConj.cast_left (IsCastIso.associator _ _ _)
    (CastConj.cast_right (CastConj.whiskerLeft_congr rfl h.symm) (IsCastIso.associator _ _ _).inv)

/-- The carried swap under the source's strands, in the engine's "both inserted at the top above `x₂`" spelling after the bare `S₃`,
against the bottom row's `tlComp₂₂ x₁ (tlComp₂₂ x₂ θ)` after the source at the unit: conjugate (the unit form, the tensorator, the
associators). -/
theorem CastConj.srcTopWrap_vs_bottom {x₁ x₂ R R' R₁ T : B} (S₃ : unitObj B ⟶ x₁ ⊗ x₂) {E₁ : unitObj B ⟶ R'} {E₂ : R' ⟶ R₁}
    {E₁' : unitObj B ⟶ R} {E₂' : R ⟶ R₁} (θ : E₁ ≫ E₂ ≅ E₁' ≫ E₂') (rest : x₁ ⊗ (x₂ ⊗ R₁) ⟶ T) :
    CastConj ((lunitInv (unitObj B) ≫ (S₃ ⊗ₘ 𝟙 (unitObj B)) ≫ assoc x₁ x₂ (unitObj B)) ◁
        ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ θ)).hom ▷ rest ≫ (α_ _ _ _).hom))
      (S₃ ◁ ((α_ _ _ _).inv ≫
        (tlComp₂₂ x₁ (α_ _ _ _ ≪≫ whiskerLeftIso (runitInv x₂) (tlComp₂₂ x₂ θ) ≪≫ (α_ _ _ _).symm)).hom ▷ rest ≫
        (α_ _ _ _).hom)) := by
  rw [tlComp₂₂_topWrap_hom θ, tlComp₂₂_tlComp₂₂_hom θ]
  refine CastConj.whiskerLeft_topSrcUnit S₃ ?_
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  refine CastConj.of_both (W := (tlWhisk x₁ (tlComp₂₂ x₂ θ)).hom ▷ rest) ?_ ?_
  · exact CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_left
      (IsCast.whiskerRight (isCast_tensorLeftComp _ _ _) _) (CastConj.comp_right (CastConj.refl _)
        (IsCast.comp (IsCast.whiskerRight (isCast_tensorLeftComp _ _ _).inv _) (IsCastIso.associator _ _ _))))
  · exact CastConj.comp_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv) (CastConj.comp_left
      (IsCast.whiskerLeft _ (IsCast.whiskerRight (isCast_tlComp₂₂_of x₁ _ (IsCastIso.associator _ _ _)) _))
      (CastConj.comp_right (CastConj.topWrap_mid _ _) (IsCast.comp
        (IsCast.whiskerLeft _ (IsCast.whiskerRight (isCast_tlComp₂₂_of x₁ _ (IsCastIso.associator _ _ _).symm) _))
        (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)))))

/-! ## Row 1: three sources opening the word -/

/-- **The Σ-hexagon of three sources opening the word** (`PentLPreStep2`'s `C1, C5, Cc`): `S₁` inserted into the empty stacking, `S₂`
below it, `S₃` below both. Side: `S₂` past `S₁` (`srcEmptyPast`), `S₃` past `S₁`-above (`srcBottomPast`), `S₃` past `S₂` (`srcEmptyPast`);
κ: `S₃` past `S₂` (`srcBottomPast`), `S₃` past `S₁` (`srcEmptyPast`), then `S₂` past `S₁` carried under `S₃`'s strands in the engine's
"both inserted at the top above `x₂`" spelling. Proof: `sigma_hexagon_src_rest S₃ (srcEmptyPast S₁ S₂) rest` (the bottom carries of
`S₃` at the unit) with the three top-spelled cells conjugated to the bottom ones (`CastConj.srcEmptyPast_vs_bottom`,
`CastConj.srcTopWrap_vs_bottom`), then `CastConj.square_of_castConj_W_eq`. -/
theorem sigma_hexagon_src_top {z₁ z₂ w₁ w₂ x₁ x₂ T : B} (S₁ : unitObj B ⟶ z₁ ⊗ z₂) (S₂ : unitObj B ⟶ w₁ ⊗ w₂)
    (S₃ : unitObj B ⟶ x₁ ⊗ x₂) (rest : x₁ ⊗ (x₂ ⊗ (w₁ ⊗ (w₂ ⊗ (z₁ ⊗ z₂)))) ⟶ T) :
    (α_ _ _ _).inv ≫ (srcEmptyPast S₁ S₂).hom ▷
          ((lunitInv (w₁ ⊗ (w₂ ⊗ (z₁ ⊗ z₂))) ≫ (S₃ ⊗ₘ 𝟙 (w₁ ⊗ (w₂ ⊗ (z₁ ⊗ z₂)))) ≫ assoc x₁ x₂ (w₁ ⊗ (w₂ ⊗ (z₁ ⊗ z₂)))) ≫ rest) ≫
        (α_ _ _ _).hom ≫
      S₂ ◁ ((α_ _ _ _).inv ≫ (srcBottomPast S₃ (𝟙 w₁ ⊗ₘ (runitInv w₂ ≫ (𝟙 w₂ ⊗ₘ S₁)))).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
      (α_ _ _ _).inv ≫ (srcEmptyPast S₂ S₃).hom ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 w₁ ⊗ₘ (runitInv w₂ ≫ (𝟙 w₂ ⊗ₘ S₁))))) ≫ rest) ≫
        (α_ _ _ _).hom =
    S₁ ◁ ((α_ _ _ _).inv ≫
          (srcBottomPast S₃ (lunitInv (z₁ ⊗ z₂) ≫ (S₂ ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ assoc w₁ w₂ (z₁ ⊗ z₂))).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
      (α_ _ _ _).inv ≫ (srcEmptyPast S₁ S₃).hom ▷
          ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (lunitInv (z₁ ⊗ z₂) ≫ (S₂ ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ assoc w₁ w₂ (z₁ ⊗ z₂)))) ≫ rest) ≫ (α_ _ _ _).hom ≫
      S₃ ◁ ((α_ _ _ _).inv ≫
          (tlComp₂₂ x₁ (α_ _ _ _ ≪≫ whiskerLeftIso (runitInv x₂) (tlComp₂₂ x₂ (srcEmptyPast S₁ S₂)) ≪≫ (α_ _ _ _).symm)).hom ▷ rest ≫
          (α_ _ _ _).hom) := by
  have L := sigma_hexagon_src_rest S₃ (srcEmptyPast S₁ S₂) rest
  refine CastConj.square_of_castConj_W_eq ?_ ?_ L
  · -- the side chain against the bottom row's left side, cell by cell: the first five cells coincide, then `srcEmptyPast S₂ S₃` vs
    -- `srcBottomPast S₃ S₂` under the right whisker and the closing associators (different target letters) as casts
    refine CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _)
      (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) ?_))))
    exact CastConj.cast_right (CastConj.comp_right (CastConj.whiskerRight_congr (CastConj.srcEmptyPast_vs_bottom S₃ S₂) rfl)
      (IsCastIso.associator _ _ _)) (IsCastIso.associator _ _ _)
  · -- the κ chain against the right side: the first two cells coincide, `srcEmptyPast S₁ S₃` vs `srcBottomPast S₃ S₁`, the associators,
    -- then the carried swap in its two spellings after the two spellings of `S₃`
    refine CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _)
      (CastConj.comp (CastConj.whiskerRight_congr (CastConj.srcEmptyPast_vs_bottom S₃ S₁) rfl) ?_))
    exact CastConj.cast_left (IsCastIso.associator _ _ _) (CastConj.comp_left (IsCastIso.associator _ _ _)
      (CastConj.srcTopWrap_vs_bottom S₃ (srcEmptyPast S₁ S₂) rest))

/-! ## Rows 2-3: a top sink and two top sources (the sink-top sibling, K5B's `rcRg1rAOpStep30`)

The cells are the top-spelled `srcTopPast F S`, the bottom carry `(tlComp₂₂ x (sinkBottomPast F E)).symm` under the strand `x`, and the
source wrapper at depth 0 and under `y₁ y₂`. The bottom row is the inverted sink hexagon one strand down
(`sigma_hexagon_sink_inv_under₁`, SinkHexInvDown), whose words start at `x ⊗ (y₁ ⊗ (y₂ ⊗ I))`: it is whiskered by the unitor
`𝟙 x ⊗ₘ (𝟙 y₁ ⊗ₘ runitInv y₂)` to start at `x ⊗ (y₁ ⊗ y₂)`, and then every cell is conjugated to the top-spelled one. -/

/-- `(𝟙 y₁ ⊗ₘ runitInv y₂) ≫ (𝟙 y₁ ⊗ₘ runit y₂)` is the identity 1-cell (strict unitors). -/
theorem id_tensorHom_runitInv_comp_runit (y₁ y₂ : B) :
    (𝟙 y₁ ⊗ₘ runitInv y₂) ≫ (𝟙 y₁ ⊗ₘ runit y₂) = 𝟙 (y₁ ⊗ y₂) := by
  simp only [runit_eqToHom, runitInv_eqToHom, id_tensorHom_eqToHom, eqToHom_trans, eqToHom_refl]

/-- The unitor `𝟙 y₁ ⊗ₘ runitInv y₂` followed by the sink letter with the empty rest `I` is the bare sink `F` (the 1-cell equation of
the cast `topSinkUnit F`, SortProper2's `isCast_topSinkUnit`). -/
theorem id_tensorHom_runitInv_comp_topSinkLetter {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) :
    (𝟙 y₁ ⊗ₘ runitInv y₂) ≫ (assocInv y₁ y₂ (unitObj B) ≫ (F ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B)) = F := by
  rw [← (isCast_topSinkUnit F).choose, ← Category.assoc, id_tensorHom_runitInv_comp_runit, Category.id_comp]

/-- A right whisker under a left whisker against a right whisker: conjugate when the whiskered cells are (`whisker_assoc_symm`,
the associators as casts). -/
theorem CastConj.whiskerLeft_whiskerRight_of {Z X Y T : B} {u : Z ⟶ X} {a b : X ⟶ Y} {c : a ⟶ b} {a' b' : Z ⟶ Y} {c' : a' ⟶ b'}
    (h : CastConj (u ◁ c) c') (r : Y ⟶ T) : CastConj (u ◁ (c ▷ r)) (c' ▷ r) := by
  rw [Bicategory.whisker_assoc_symm]
  exact CastConj.cast_left (IsCastIso.associator _ _ _).inv
    (CastConj.cast_right (CastConj.whiskerRight_congr h rfl) (IsCastIso.associator _ _ _))

/-- The same with two left-whisker layers against one. -/
theorem CastConj.whiskerLeft₂_whiskerRight_of {Z Z' X X' Y T : B} {u : Z ⟶ Z'} {v : Z' ⟶ X} {a b : X ⟶ Y} {c : a ⟶ b}
    {L : Z ⟶ X'} {a' b' : X' ⟶ Y} {c' : a' ⟶ b'} (h : CastConj (u ◁ (v ◁ c)) (L ◁ c')) (r : Y ⟶ T) :
    CastConj (u ◁ (v ◁ (c ▷ r))) (L ◁ (c' ▷ r)) := by
  rw [Bicategory.whisker_assoc_symm v c r, Bicategory.whisker_assoc_symm L c' r]
  simp only [whiskerLeft_comp]
  rw [Bicategory.whisker_assoc_symm u (v ◁ c) r]
  refine CastConj.cast_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv) ?_
  refine CastConj.cast_right ?_ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _))
  refine CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.cast_right ?_ (IsCastIso.associator _ _ _))
  refine CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right ?_ (IsCastIso.associator _ _ _))
  exact CastConj.whiskerRight_congr h rfl

/-- **Lifting a conjugacy one strand down.** `a ◁ σ.hom ~ e.hom` gives `(𝟙 x ⊗ₘ a) ◁ (tlComp₂₂ x σ).hom ~ (tlComp₂₂ x e).hom`:
`tlComp₂₂_whiskerLeftIso` reads the whiskered depth wrapper as the wrapper of the whiskered cell, `tlWhisk_congr` lifts the
conjugacy, the tensorators are casts. -/
theorem CastConj.whiskerLeft_tlComp₂₂_lift (x : B) {Y Y' Z Z' Z₁ Z₁' W : B} {a : Y ⟶ Y'} {b : Y' ⟶ Z} {c : Z ⟶ W} {b' : Y' ⟶ Z'}
    {c' : Z' ⟶ W} {σ : b ≫ c ≅ b' ≫ c'} {d : Y ⟶ Z₁} {f : Z₁ ⟶ W} {d' : Y ⟶ Z₁'} {f' : Z₁' ⟶ W} {e : d ≫ f ≅ d' ≫ f'}
    (h : CastConj (a ◁ σ.hom) e.hom) : CastConj ((𝟙 x ⊗ₘ a) ◁ (tlComp₂₂ x σ).hom) (tlComp₂₂ x e).hom := by
  have e₁ := congrArg Iso.hom (tlComp₂₂_whiskerLeftIso x a σ)
  simp only [tlComp₂₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom] at e₁
  have core : CastConj ((𝟙 x ⊗ₘ a) ◁ (tlWhisk x σ).hom) (tlWhisk x e).hom :=
    (CastConj.cast_left (isCast_tensorLeftComp _ _ _)
      (CastConj.cast_right (CastConj.tlWhisk_congr x (σ := whiskerLeftIso a σ) (e := e) h) (isCast_tensorLeftComp _ _ _).inv)).of_W_eq e₁
  simp only [tlComp₂₂, Iso.trans_hom, Iso.symm_hom, whiskerLeft_comp]
  exact CastConj.cast_left (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _)) (CastConj.comp_left (isCast_tensorLeftComp _ _ _)
    (CastConj.cast_right (CastConj.comp_right core (isCast_tensorLeftComp _ _ _).inv) (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _).inv)))

/-- The lift when the conjugate is itself whiskered: `a ◁ σ.hom ~ L ◁ e.hom` gives
`(𝟙 x ⊗ₘ a) ◁ (tlComp₂₂ x σ).hom ~ (𝟙 x ⊗ₘ L) ◁ (tlComp₂₂ x e).hom`. -/
theorem CastConj.whiskerLeft_tlComp₂₂_lift₂ (x : B) {Y Y' Z Z' Y₁ Z₁ Z₁' W : B} {a : Y ⟶ Y'} {b : Y' ⟶ Z} {c : Z ⟶ W} {b' : Y' ⟶ Z'}
    {c' : Z' ⟶ W} {σ : b ≫ c ≅ b' ≫ c'} {L : Y ⟶ Y₁} {d : Y₁ ⟶ Z₁} {f : Z₁ ⟶ W} {d' : Y₁ ⟶ Z₁'} {f' : Z₁' ⟶ W} {e : d ≫ f ≅ d' ≫ f'}
    (h : CastConj (a ◁ σ.hom) (L ◁ e.hom)) :
    CastConj ((𝟙 x ⊗ₘ a) ◁ (tlComp₂₂ x σ).hom) ((𝟙 x ⊗ₘ L) ◁ (tlComp₂₂ x e).hom) := by
  have h₁ := CastConj.whiskerLeft_tlComp₂₂_lift x (e := whiskerLeftIso L e) h
  rw [tlComp₂₂_whiskerLeftIso] at h₁
  simp only [whiskerLeftIso_hom] at h₁
  refine (CastConj.comp_left (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _))
    (CastConj.comp_right h₁ (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _).inv))).of_eq ?_
  simp only [tlComp₂₂, Iso.trans_hom, Iso.symm_hom, whiskerLeft_comp]

/-- The engine's "both inserted at the top above `y₂`" wrapper against the bottom carry whiskered by the unitor: `(𝟙 y₁ ⊗ₘ runitInv y₂) ◁
(tlComp₂₂ y₁ (tlComp₂₂ y₂ θ)).hom` and `(tlComp₂₂ y₁ (wrapper θ)).hom` are both the core `(𝟙 y₁ ⊗ₘ runitInv y₂) ◁ (tlWhisk y₁ (tlComp₂₂ y₂ θ)).hom`
between casts (`tlComp₂₂_topWrap_hom`, `tlComp₂₂_tlComp₂₂_hom`). -/
theorem CastConj.topWrap_vs_whiskerLeft {y₁ y₂ R R' R₁ : B} {E₁ : unitObj B ⟶ R'} {E₂ : R' ⟶ R₁} {E₁' : unitObj B ⟶ R}
    {E₂' : R ⟶ R₁} (θ : E₁ ≫ E₂ ≅ E₁' ≫ E₂') :
    CastConj ((𝟙 y₁ ⊗ₘ runitInv y₂) ◁ (tlComp₂₂ y₁ (tlComp₂₂ y₂ θ)).hom)
      (tlComp₂₂ y₁ (α_ _ _ _ ≪≫ whiskerLeftIso (runitInv y₂) (tlComp₂₂ y₂ θ) ≪≫ (α_ _ _ _).symm)).hom := by
  rw [tlComp₂₂_topWrap_hom θ, tlComp₂₂_tlComp₂₂_hom θ]
  simp only [whiskerLeft_comp]
  exact CastConj.of_both (W := (𝟙 y₁ ⊗ₘ runitInv y₂) ◁ (tlWhisk y₁ (tlComp₂₂ y₂ θ)).hom)
    (CastConj.comp_left (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _))
      (CastConj.comp_right (CastConj.refl _) (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _).inv)))
    (CastConj.comp_left (isCast_tlComp₂₂_of y₁ _ (IsCastIso.associator _ _ _))
      (CastConj.comp_right (CastConj.refl _) (isCast_tlComp₂₂_of y₁ _ (IsCastIso.associator _ _ _).symm)))

/-- The depth-0 wrapper after the top sink `(𝟙 x ⊗ₘ F) ≫ runit x` against the bottom carry after `𝟙 x ⊗ₘ F`: the unitors `runit x ≫ runitInv x`
cancel (strict), the layers merge. -/
theorem CastConj.topWrap₀_vs_whiskerLeft {x y₁ y₂ R R' R₁ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {E₁ : unitObj B ⟶ R'} {E₂ : R' ⟶ R₁}
    {E₁' : unitObj B ⟶ R} {E₂' : R ⟶ R₁} (θ : E₁ ≫ E₂ ≅ E₁' ≫ E₂') :
    CastConj ((𝟙 x ⊗ₘ F) ◁ (tlComp₂₂ x θ).hom)
      (((𝟙 x ⊗ₘ F) ≫ runit x) ◁ (α_ _ _ _ ≪≫ whiskerLeftIso (runitInv x) (tlComp₂₂ x θ) ≪≫ (α_ _ _ _).symm).hom) := by
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
  refine (CastConj.whiskerLeft_whiskerLeft (𝟙 x ⊗ₘ F) (runit x) _).symm.trans (CastConj.whiskerLeft (𝟙 x ⊗ₘ F) ?_)
  simp only [whiskerLeft_comp]
  refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _))
    (CastConj.comp_right ?_ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv))
  refine CastConj.merge_θ ?_
  rw [runit_comp_runitInv]
  exact (CastConj.id_whiskerLeft_castConj _).symm

/-- **The sink past a top source, in the two spellings.** The bottom carry `(sinkBottomPast F S).inv` whiskered by the unitor
`𝟙 y₁ ⊗ₘ runitInv y₂` is conjugate to `(srcTopPastCore F S).inv`: both are the interchanger `(interchanger F S).hom` up to casts
(`heq_sinkBottomPast_inv`, `heq_srcTopPastCore_inv`; the unitor is an `eqToHom`, `heq_eqToHom_whiskerLeft`), with the endpoint
equations `id_tensorHom_runitInv_comp_topSinkLetter` and `tensorHom_comp_id_tensorHom`. -/
theorem CastConj.sinkBottomPast_vs_srcTopPastCore {y₁ y₂ z₁ z₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ z₁ ⊗ z₂) :
    CastConj ((𝟙 y₁ ⊗ₘ runitInv y₂) ◁ (sinkBottomPast F S).inv) (srcTopPastCore F S).inv := by
  have h₁ : HEq ((𝟙 y₁ ⊗ₘ runitInv y₂) ◁ (sinkBottomPast F S).inv) (sinkBottomPast F S).inv := by
    rw [runitInv_eqToHom, id_tensorHom_eqToHom]
    exact heq_eqToHom_whiskerLeft _ _
  refine CastConj.of_heq_same ?_ ?_
    ((heq_srcTopPastCore_inv F S).trans ((heq_sinkBottomPast_inv F S).symm.trans h₁.symm))
  · exact (congrArg (· ≫ S) (id_tensorHom_runitInv_comp_topSinkLetter F)).symm.trans (Category.assoc _ _ _)
  · rw [← tensorHom_comp_id_tensorHom, Category.assoc]

/-- `srcTopPast F S` is its core under the strand `x` (`tlComp₂₂ x (srcTopPastCore F S).symm`) between casts: the unit of `R` at `x`
(`isCast_runitEquiv_unit`), the associators and the coherence of `≪⊗≫`. -/
theorem CastConj.tlComp₂₂_srcTopPastCore_vs_srcTopPast {x y₁ y₂ z₁ z₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ z₁ ⊗ z₂) :
    CastConj (tlComp₂₂ x (srcTopPastCore F S).symm).hom (srcTopPast (x := x) F S).hom := by
  simp only [srcTopPast, tlComp₂₂, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, Bicategory.id_whiskerRight, Category.id_comp, Category.comp_id, Category.assoc]
  iterate 4 (refine CastConj.comp_left (by kit_closure) ?_)
  exact CastConj.refl _

/-- `whiskerLeft_tlComp₂₂_lift` for an inverted cell (`tlComp₂₂_symm`). -/
theorem CastConj.whiskerLeft_tlComp₂₂_lift_inv (x : B) {Y Y' Z Z' Z₁ Z₁' W : B} {a : Y ⟶ Y'} {b : Y' ⟶ Z} {c : Z ⟶ W} {b' : Y' ⟶ Z'}
    {c' : Z' ⟶ W} {σ : b ≫ c ≅ b' ≫ c'} {d : Y ⟶ Z₁} {f : Z₁ ⟶ W} {d' : Y ⟶ Z₁'} {f' : Z₁' ⟶ W} {e : d ≫ f ≅ d' ≫ f'}
    (h : CastConj (a ◁ σ.inv) e.hom) : CastConj ((𝟙 x ⊗ₘ a) ◁ (tlComp₂₂ x σ).inv) (tlComp₂₂ x e).hom := by
  have h₁ := CastConj.whiskerLeft_tlComp₂₂_lift x (σ := σ.symm) (e := e) h
  rw [tlComp₂₂_symm] at h₁
  exact h₁

/-- **`srcTopPast` is the bottom carry of the sink, under the unitor.** `(𝟙 x ⊗ₘ (𝟙 y₁ ⊗ₘ runitInv y₂)) ◁ (tlComp₂₂ x (sinkBottomPast F S)).inv`
is conjugate to `(srcTopPast F S).hom` (the core conjugacy lifted one strand down, then the casts of `srcTopPast`). -/
theorem CastConj.srcTopPast_vs_bottom {x y₁ y₂ z₁ z₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ z₁ ⊗ z₂) :
    CastConj ((𝟙 x ⊗ₘ (𝟙 y₁ ⊗ₘ runitInv y₂)) ◁ (tlComp₂₂ x (sinkBottomPast F S)).inv) (srcTopPast (x := x) F S).hom :=
  (CastConj.tlComp₂₂_srcTopPastCore_vs_srcTopPast F S).trans
    (CastConj.whiskerLeft_tlComp₂₂_lift_inv x (e := (srcTopPastCore F S).symm) (CastConj.sinkBottomPast_vs_srcTopPastCore F S))

/-- **The Σ-hexagon of a top sink and two top sources** (K5B's `rcRg1rAOpStep30`, depth 0): the window `[(𝟙 x ⊗ₘ F) ≫ runit x]
[runitInv x ≫ (𝟙 x ⊗ₘ S)] [𝟙 x ⊗ₘ (lunitInv _ ≫ (S' ⊗ₘ 𝟙 _) ≫ assoc w₁ w₂ _)]` — the sink `F` on the top pair `(y₁, y₂)` under the strand
`x`, the source `S` inserted at the top, the source `S'` inserted under the top pair. Left = κ(w′): `srcTopPast F S`, the sink past `S'`'s
letter `(tlComp₂₂ x (sinkBottomPast F Eb)).symm`, the two sources swapped at the top under `y₁ y₂` (the wrapper); right = κ(w): the two
sources swapped at the top (the depth-0 wrapper), `srcTopPast F S'`, the sink past `S`'s letter. Proof: `sigma_hexagon_sink_inv_under₁ x F
(srcEmptyPast S S').symm rest` whiskered by the unitor `𝟙 x ⊗ₘ (𝟙 y₁ ⊗ₘ runitInv y₂)`, its cells conjugated to the top-spelled ones
(`CastConj.srcTopPast_vs_bottom`, `CastConj.topWrap_vs_whiskerLeft` lifted, `CastConj.topWrap₀_vs_whiskerLeft`), then
`CastConj.square_of_castConj_W_eq`. -/
theorem sigma_hexagon_sinktop_src_top {x y₁ y₂ z₁ z₂ w₁ w₂ T : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ z₁ ⊗ z₂)
    (S' : unitObj B ⟶ w₁ ⊗ w₂) (rest : x ⊗ (w₁ ⊗ (w₂ ⊗ (z₁ ⊗ z₂))) ⟶ T) :
    (α_ _ _ _).inv ≫ (srcTopPast F S).hom ▷
          ((𝟙 x ⊗ₘ (lunitInv (z₁ ⊗ z₂) ≫ (S' ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ assoc w₁ w₂ (z₁ ⊗ z₂))) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 x ⊗ₘ (𝟙 y₁ ⊗ₘ (runitInv y₂ ≫ (𝟙 y₂ ⊗ₘ S)))) ◁
          ((α_ _ _ _).inv ≫
            (tlComp₂₂ x (sinkBottomPast F (lunitInv (z₁ ⊗ z₂) ≫ (S' ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ assoc w₁ w₂ (z₁ ⊗ z₂)))).inv ▷ rest ≫
            (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫
          (tlComp₂₂ x (tlComp₂₂ y₁ (α_ _ _ _ ≪≫ whiskerLeftIso (runitInv y₂) (tlComp₂₂ y₂ (srcEmptyPast S S')) ≪≫
            (α_ _ _ _).symm))).hom ▷
            ((𝟙 x ⊗ₘ (assocInv y₁ y₂ (w₁ ⊗ (w₂ ⊗ (z₁ ⊗ z₂))) ≫ (F ⊗ₘ 𝟙 (w₁ ⊗ (w₂ ⊗ (z₁ ⊗ z₂)))) ≫
              lunit (w₁ ⊗ (w₂ ⊗ (z₁ ⊗ z₂))))) ≫ rest) ≫ (α_ _ _ _).hom =
      ((𝟙 x ⊗ₘ F) ≫ runit x) ◁
          ((α_ _ _ _).inv ≫
            (α_ _ _ _ ≪≫ whiskerLeftIso (runitInv x) (tlComp₂₂ x (srcEmptyPast S S')) ≪≫ (α_ _ _ _).symm).hom ▷ rest ≫
            (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (srcTopPast F S').hom ▷ ((𝟙 x ⊗ₘ (𝟙 w₁ ⊗ₘ (runitInv w₂ ≫ (𝟙 w₂ ⊗ₘ S)))) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 x ⊗ₘ (𝟙 y₁ ⊗ₘ (runitInv y₂ ≫ (𝟙 y₂ ⊗ₘ S')))) ◁
          ((α_ _ _ _).inv ≫ (tlComp₂₂ x (sinkBottomPast F (𝟙 w₁ ⊗ₘ (runitInv w₂ ≫ (𝟙 w₂ ⊗ₘ S))))).inv ▷ rest ≫
            (α_ _ _ _).hom) := by
  have L := sigma_hexagon_sink_inv_under₁ x F (srcEmptyPast S S').symm rest
  simp only [tlComp₂₂_symm, Iso.symm_inv] at L
  have hu : (𝟙 x ⊗ₘ (𝟙 y₁ ⊗ₘ runitInv y₂)) ≫
      (𝟙 x ⊗ₘ (assocInv y₁ y₂ (unitObj B) ≫ (F ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B))) = 𝟙 x ⊗ₘ F := by
    rw [tensorHom_comp_id_tensorHom, id_tensorHom_runitInv_comp_topSinkLetter]
  have hv : ∀ {Z : B} (E : unitObj B ⟶ Z), (𝟙 x ⊗ₘ (𝟙 y₁ ⊗ₘ runitInv y₂)) ≫ (𝟙 x ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E))) =
      𝟙 x ⊗ₘ (𝟙 y₁ ⊗ₘ (runitInv y₂ ≫ (𝟙 y₂ ⊗ₘ E))) := fun E => by
    rw [tensorHom_comp_id_tensorHom, tensorHom_comp_id_tensorHom]
  refine CastConj.square_of_castConj_W_eq ?_ ?_ (congrArg (fun z => (𝟙 x ⊗ₘ (𝟙 y₁ ⊗ₘ runitInv y₂)) ◁ z) L.symm)
  · simp only [whiskerLeft_comp, Category.assoc]
    refine CastConj.cast_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv)
      (CastConj.comp_left (IsCastIso.associator _ _ _).inv ?_)
    refine CastConj.comp (CastConj.whiskerLeft_whiskerRight_of (CastConj.srcTopPast_vs_bottom F S) _) ?_
    refine CastConj.cast_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _))
      (CastConj.comp_left (IsCastIso.associator _ _ _) ?_)
    refine CastConj.cast_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv))
      (CastConj.comp_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv) ?_)
    refine CastConj.comp (CastConj.merge_W (CastConj.whiskerLeft_congr (hv S) (CastConj.refl _))) ?_
    refine CastConj.cast_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)))
      (CastConj.comp_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)) ?_)
    refine CastConj.cast_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv)
      (CastConj.comp_left (IsCastIso.associator _ _ _).inv ?_)
    refine CastConj.cast_right ?_ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _))
    refine CastConj.comp_right ?_ (IsCastIso.associator _ _ _)
    exact CastConj.whiskerLeft_whiskerRight_of
      (CastConj.whiskerLeft_tlComp₂₂_lift x (CastConj.topWrap_vs_whiskerLeft (srcEmptyPast S S'))) _
  · simp only [whiskerLeft_comp, Category.assoc]
    refine CastConj.cast_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv))
      (CastConj.comp_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv) ?_)
    refine CastConj.comp (CastConj.whiskerLeft₂_whiskerRight_of (CastConj.merge_W
      ((CastConj.topWrap₀_vs_whiskerLeft F (srcEmptyPast S S')).trans (CastConj.whiskerLeft_congr hu (CastConj.refl _)))) _) ?_
    refine CastConj.cast_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)))
      (CastConj.comp_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)) ?_)
    refine CastConj.cast_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv)
      (CastConj.comp_left (IsCastIso.associator _ _ _).inv ?_)
    refine CastConj.comp (CastConj.whiskerLeft_whiskerRight_of (CastConj.srcTopPast_vs_bottom F S') _) ?_
    refine CastConj.cast_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _))
      (CastConj.comp_left (IsCastIso.associator _ _ _) ?_)
    refine CastConj.cast_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv))
      (CastConj.comp_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv) ?_)
    refine CastConj.cast_right ?_ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)))
    refine CastConj.comp_right ?_ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _))
    exact CastConj.merge_W (CastConj.whiskerLeft_congr (hv S') (CastConj.refl _))

/-- `sigma_hexagon_sinktop_src_top` under the strands `x₁ x₂ x₃` (K5B's `rcRg1rAOpStep30`: `x₁ x₂ x₃ = A d.dual A`, `x = d.dual`): every
cell lifted by `tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ _))`, every letter by `𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ _))`. The same proof from
`sigma_hexagon_sink_inv_under₄ x₁ x₂ x₃ x`, the conjugacies lifted by `CastConj.whiskerLeft_tlComp₂₂_lift(_inv/₂)`. -/
theorem sigma_hexagon_sinktop_src_top_under₃ (x₁ x₂ x₃ : B) {x y₁ y₂ z₁ z₂ w₁ w₂ T : B} (F : y₁ ⊗ y₂ ⟶ unitObj B)
    (S : unitObj B ⟶ z₁ ⊗ z₂) (S' : unitObj B ⟶ w₁ ⊗ w₂) (rest : x₁ ⊗ (x₂ ⊗ (x₃ ⊗ (x ⊗ (w₁ ⊗ (w₂ ⊗ (z₁ ⊗ z₂)))))) ⟶ T) :
    (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (srcTopPast F S)))).hom ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x ⊗ₘ (lunitInv (z₁ ⊗ z₂) ≫ (S' ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ assoc w₁ w₂ (z₁ ⊗ z₂)))))) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x ⊗ₘ (𝟙 y₁ ⊗ₘ (runitInv y₂ ≫ (𝟙 y₂ ⊗ₘ S))))))) ◁
          ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x (sinkBottomPast F (lunitInv (z₁ ⊗ z₂) ≫ (S' ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ assoc w₁ w₂ (z₁ ⊗ z₂))))))).inv ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x (tlComp₂₂ y₁ (α_ _ _ _ ≪≫ whiskerLeftIso (runitInv y₂) (tlComp₂₂ y₂ (srcEmptyPast S S')) ≪≫ (α_ _ _ _).symm)))))).hom ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x ⊗ₘ (assocInv y₁ y₂ (w₁ ⊗ (w₂ ⊗ (z₁ ⊗ z₂))) ≫ (F ⊗ₘ 𝟙 (w₁ ⊗ (w₂ ⊗ (z₁ ⊗ z₂)))) ≫ lunit (w₁ ⊗ (w₂ ⊗ (z₁ ⊗ z₂)))))))) ≫ rest) ≫ (α_ _ _ _).hom =
      (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ ((𝟙 x ⊗ₘ F) ≫ runit x)))) ◁
          ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (α_ _ _ _ ≪≫ whiskerLeftIso (runitInv x) (tlComp₂₂ x (srcEmptyPast S S')) ≪≫ (α_ _ _ _).symm)))).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (srcTopPast F S')))).hom ▷ ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x ⊗ₘ (𝟙 w₁ ⊗ₘ (runitInv w₂ ≫ (𝟙 w₂ ⊗ₘ S))))))) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x ⊗ₘ (𝟙 y₁ ⊗ₘ (runitInv y₂ ≫ (𝟙 y₂ ⊗ₘ S'))))))) ◁
          ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x (sinkBottomPast F (𝟙 w₁ ⊗ₘ (runitInv w₂ ≫ (𝟙 w₂ ⊗ₘ S)))))))).inv ▷ rest ≫ (α_ _ _ _).hom) := by
  have L := sigma_hexagon_sink_inv_under₄ x₁ x₂ x₃ x F (srcEmptyPast S S').symm rest
  simp only [tlComp₂₂_symm, Iso.symm_inv] at L
  have hu : (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x ⊗ₘ (𝟙 y₁ ⊗ₘ runitInv y₂))))) ≫
      (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x ⊗ₘ (assocInv y₁ y₂ (unitObj B) ≫ (F ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B)))))) =
      𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x ⊗ₘ F))) := by
    simp only [tensorHom_comp_id_tensorHom, id_tensorHom_runitInv_comp_topSinkLetter]
  have hv : ∀ {Z : B} (E : unitObj B ⟶ Z), (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x ⊗ₘ (𝟙 y₁ ⊗ₘ runitInv y₂))))) ≫
      (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)))))) =
      𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x ⊗ₘ (𝟙 y₁ ⊗ₘ (runitInv y₂ ≫ (𝟙 y₂ ⊗ₘ E)))))) := fun E => by
    simp only [tensorHom_comp_id_tensorHom]
  refine CastConj.square_of_castConj_W_eq ?_ ?_ (congrArg (fun z => (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 x ⊗ₘ (𝟙 y₁ ⊗ₘ runitInv y₂))))) ◁ z) L.symm)
  · simp only [whiskerLeft_comp, Category.assoc]
    refine CastConj.cast_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv)
      (CastConj.comp_left (IsCastIso.associator _ _ _).inv ?_)
    refine CastConj.comp (CastConj.whiskerLeft_whiskerRight_of (CastConj.whiskerLeft_tlComp₂₂_lift_inv x₁
      (CastConj.whiskerLeft_tlComp₂₂_lift_inv x₂ (CastConj.whiskerLeft_tlComp₂₂_lift_inv x₃
        (CastConj.srcTopPast_vs_bottom F S)))) _) ?_
    refine CastConj.cast_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _))
      (CastConj.comp_left (IsCastIso.associator _ _ _) ?_)
    refine CastConj.cast_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv))
      (CastConj.comp_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv) ?_)
    refine CastConj.comp (CastConj.merge_W (CastConj.whiskerLeft_congr (hv S) (CastConj.refl _))) ?_
    refine CastConj.cast_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)))
      (CastConj.comp_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)) ?_)
    refine CastConj.cast_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv)
      (CastConj.comp_left (IsCastIso.associator _ _ _).inv ?_)
    refine CastConj.cast_right ?_ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _))
    refine CastConj.comp_right ?_ (IsCastIso.associator _ _ _)
    exact CastConj.whiskerLeft_whiskerRight_of (CastConj.whiskerLeft_tlComp₂₂_lift x₁ (CastConj.whiskerLeft_tlComp₂₂_lift x₂
      (CastConj.whiskerLeft_tlComp₂₂_lift x₃ (CastConj.whiskerLeft_tlComp₂₂_lift x
        (CastConj.topWrap_vs_whiskerLeft (srcEmptyPast S S')))))) _
  · simp only [whiskerLeft_comp, Category.assoc]
    refine CastConj.cast_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv))
      (CastConj.comp_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv) ?_)
    refine CastConj.comp (CastConj.whiskerLeft₂_whiskerRight_of (CastConj.merge_W
      ((CastConj.whiskerLeft_tlComp₂₂_lift₂ x₁ (CastConj.whiskerLeft_tlComp₂₂_lift₂ x₂ (CastConj.whiskerLeft_tlComp₂₂_lift₂ x₃
        (CastConj.topWrap₀_vs_whiskerLeft F (srcEmptyPast S S'))))).trans
        (CastConj.whiskerLeft_congr hu (CastConj.refl _)))) _) ?_
    refine CastConj.cast_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)))
      (CastConj.comp_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)) ?_)
    refine CastConj.cast_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv)
      (CastConj.comp_left (IsCastIso.associator _ _ _).inv ?_)
    refine CastConj.comp (CastConj.whiskerLeft_whiskerRight_of (CastConj.whiskerLeft_tlComp₂₂_lift_inv x₁
      (CastConj.whiskerLeft_tlComp₂₂_lift_inv x₂ (CastConj.whiskerLeft_tlComp₂₂_lift_inv x₃
        (CastConj.srcTopPast_vs_bottom F S')))) _) ?_
    refine CastConj.cast_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _))
      (CastConj.comp_left (IsCastIso.associator _ _ _) ?_)
    refine CastConj.cast_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv))
      (CastConj.comp_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv) ?_)
    refine CastConj.cast_right ?_ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)))
    refine CastConj.comp_right ?_ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _))
    exact CastConj.merge_W (CastConj.whiskerLeft_congr (hv S') (CastConj.refl _))

/-! ## Row 4: three sources, the mover under the middle one's strands (RESIDUES' `blockSwapOpStep11`) -/

omit [SymmetricMonoidalBicategory B] in
/-- **Rotating a hexagon.** From `L₁ ≫ L₂ ≫ L₃ = R₁ ≫ R₂ ≫ R₃` and the inverses `R₁'` of `R₁`, `L₃'` of `L₃`: `R₁' ≫ L₁ ≫ L₂ = R₂ ≫ R₃ ≫ L₃'`
(a κ-square reads a hexagon with one cell of each side moved to the other side). -/
theorem hexagon_rotate {X Y : B} {a b c d e f : X ⟶ Y} {L₁ : a ⟶ b} {L₂ : b ⟶ c} {L₃ : c ⟶ d} {R₁ : a ⟶ e} {R₂ : e ⟶ f}
    {R₃ : f ⟶ d} (H : L₁ ≫ L₂ ≫ L₃ = R₁ ≫ R₂ ≫ R₃) {R₁' : e ⟶ a} (hR : R₁' ≫ R₁ = 𝟙 e) {L₃' : d ⟶ c} (hL : L₃ ≫ L₃' = 𝟙 c) :
    R₁' ≫ L₁ ≫ L₂ = R₂ ≫ R₃ ≫ L₃' := by
  have h := congrArg (fun z => R₁' ≫ z ≫ L₃') H
  simp only [Category.assoc] at h
  rw [hL, Category.comp_id, ← Category.assoc R₁' R₁, hR, Category.id_comp] at h
  exact h

/-- **The Σ-hexagon of three sources, the mover under the middle one's strands** (RESIDUES' `RcLblockSwapOpStep11`, hexagon at κ step 7):
`S₁` bare into the empty stacking, `S₂` inserted at the top above it, `S₃` inserted under `S₂`'s strands at the top of `S₁`'s pair. Left =
κ(w′): `S₃` emerges past `S₂` (`(srcBottomPast S₂ _).inv`), `S₃` passes `S₁` at the top (`srcEmptyPast S₁ S₃`), then the carried
`srcBottomPast S₂ _` (the undo's inverse); right = the side chain: the carried `srcEmptyPast S₁ S₂`, `S₃` passes `S₁` under `S₂`'s strands
(the wrapper), `S₃` emerges past `S₂` (`(srcEmptyPast S₃ S₂).inv`). In `Σ`-terms the mover is `S₂`, the box of `Σ_{S₂,S₁}`, `Σ_{S₂,top S₃}⁻¹`,
`Σ_{S₂,below S₁}`, passing the pair `(S₁, S₃)` which swaps by `srcEmptyPast S₁ S₃`: the row is `sigma_hexagon_src_rest S₂ (srcEmptyPast S₁ S₃)
rest` rotated (`hexagon_rotate`; the first κ cell is literally the inverse of the bottom row's first right cell) with the top-spelled cells
conjugated by `CastConj.srcEmptyPast_vs_bottom` and `CastConj.srcTopWrap_vs_bottom`. -/
theorem sigma_hexagon_src_top_mid {z₁ z₂ w₁ w₂ x₁ x₂ T : B} (S₁ : unitObj B ⟶ z₁ ⊗ z₂) (S₂ : unitObj B ⟶ w₁ ⊗ w₂)
    (S₃ : unitObj B ⟶ x₁ ⊗ x₂) (rest : w₁ ⊗ (w₂ ⊗ (x₁ ⊗ (x₂ ⊗ (z₁ ⊗ z₂)))) ⟶ T) :
    S₁ ◁ ((α_ _ _ _).inv ≫
          (srcBottomPast S₂ (lunitInv (z₁ ⊗ z₂) ≫ (S₃ ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ assoc x₁ x₂ (z₁ ⊗ z₂))).inv ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (srcEmptyPast S₁ S₃).hom ▷
          ((lunitInv (x₁ ⊗ (x₂ ⊗ (z₁ ⊗ z₂))) ≫ (S₂ ⊗ₘ 𝟙 (x₁ ⊗ (x₂ ⊗ (z₁ ⊗ z₂)))) ≫ assoc w₁ w₂ (x₁ ⊗ (x₂ ⊗ (z₁ ⊗ z₂)))) ≫ rest) ≫
        (α_ _ _ _).hom ≫
        S₃ ◁ ((α_ _ _ _).inv ≫ (srcBottomPast S₂ (𝟙 x₁ ⊗ₘ (runitInv x₂ ≫ (𝟙 x₂ ⊗ₘ S₁)))).hom ▷ rest ≫ (α_ _ _ _).hom) =
      (α_ _ _ _).inv ≫ (srcEmptyPast S₁ S₂).hom ▷
          ((𝟙 w₁ ⊗ₘ (𝟙 w₂ ⊗ₘ (lunitInv (z₁ ⊗ z₂) ≫ (S₃ ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ assoc x₁ x₂ (z₁ ⊗ z₂)))) ≫ rest) ≫ (α_ _ _ _).hom ≫
        S₂ ◁ ((α_ _ _ _).inv ≫
          (tlComp₂₂ w₁ (α_ _ _ _ ≪≫ whiskerLeftIso (runitInv w₂) (tlComp₂₂ w₂ (srcEmptyPast S₁ S₃)) ≪≫ (α_ _ _ _).symm)).hom ▷ rest ≫
          (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (srcEmptyPast S₃ S₂).inv ▷ ((𝟙 w₁ ⊗ₘ (𝟙 w₂ ⊗ₘ (𝟙 x₁ ⊗ₘ (runitInv x₂ ≫ (𝟙 x₂ ⊗ₘ S₁))))) ≫ rest) ≫
        (α_ _ _ _).hom := by
  have H := sigma_hexagon_src_rest S₂ (srcEmptyPast S₁ S₃) rest
  have H' : ((α_ _ _ _).inv ≫ (srcEmptyPast S₁ S₃).hom ▷
          ((lunitInv (x₁ ⊗ (x₂ ⊗ (z₁ ⊗ z₂))) ≫ (S₂ ⊗ₘ 𝟙 (x₁ ⊗ (x₂ ⊗ (z₁ ⊗ z₂)))) ≫ assoc w₁ w₂ (x₁ ⊗ (x₂ ⊗ (z₁ ⊗ z₂)))) ≫ rest) ≫
          (α_ _ _ _).hom) ≫
        (S₃ ◁ ((α_ _ _ _).inv ≫ (srcBottomPast S₂ (𝟙 x₁ ⊗ₘ (runitInv x₂ ≫ (𝟙 x₂ ⊗ₘ S₁)))).hom ▷ rest ≫ (α_ _ _ _).hom)) ≫
        ((α_ _ _ _).inv ≫ (srcBottomPast S₂ S₃).hom ▷ ((𝟙 w₁ ⊗ₘ (𝟙 w₂ ⊗ₘ (𝟙 x₁ ⊗ₘ (runitInv x₂ ≫ (𝟙 x₂ ⊗ₘ S₁))))) ≫ rest) ≫
          (α_ _ _ _).hom) =
      (S₁ ◁ ((α_ _ _ _).inv ≫
          (srcBottomPast S₂ (lunitInv (z₁ ⊗ z₂) ≫ (S₃ ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ assoc x₁ x₂ (z₁ ⊗ z₂))).hom ▷ rest ≫ (α_ _ _ _).hom)) ≫
        ((α_ _ _ _).inv ≫ (srcBottomPast S₂ S₁).hom ▷
          ((𝟙 w₁ ⊗ₘ (𝟙 w₂ ⊗ₘ (lunitInv (z₁ ⊗ z₂) ≫ (S₃ ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ assoc x₁ x₂ (z₁ ⊗ z₂)))) ≫ rest) ≫ (α_ _ _ _).hom) ≫
        ((lunitInv (unitObj B) ≫ (S₂ ⊗ₘ 𝟙 (unitObj B)) ≫ assoc w₁ w₂ (unitObj B)) ◁
          ((α_ _ _ _).inv ≫ (tlComp₂₂ w₁ (tlComp₂₂ w₂ (srcEmptyPast S₁ S₃))).hom ▷ rest ≫ (α_ _ _ _).hom)) := by
    simpa only [Category.assoc] using H
  have e := hexagon_rotate H'
    (R₁' := S₁ ◁ ((α_ _ _ _).inv ≫
      (srcBottomPast S₂ (lunitInv (z₁ ⊗ z₂) ≫ (S₃ ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ assoc x₁ x₂ (z₁ ⊗ z₂))).inv ▷ rest ≫ (α_ _ _ _).hom))
    (by simp only [← whiskerLeft_comp, Category.assoc, Iso.hom_inv_id_assoc, Bicategory.inv_hom_whiskerRight_assoc,
      Iso.inv_hom_id, Bicategory.whiskerLeft_id])
    (L₃' := (α_ _ _ _).inv ≫ (srcBottomPast S₂ S₃).inv ▷ ((𝟙 w₁ ⊗ₘ (𝟙 w₂ ⊗ₘ (𝟙 x₁ ⊗ₘ (runitInv x₂ ≫ (𝟙 x₂ ⊗ₘ S₁))))) ≫ rest) ≫
      (α_ _ _ _).hom)
    (by simp only [Category.assoc, Iso.hom_inv_id_assoc, Bicategory.hom_inv_whiskerRight_assoc, Iso.inv_hom_id])
  simp only [Category.assoc] at e
  refine CastConj.square_of_castConj_W_eq (CastConj.refl _) ?_ e
  refine CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.comp_left (IsCastIso.associator _ _ _).inv ?_)
  refine CastConj.comp (CastConj.whiskerRight_congr (CastConj.srcEmptyPast_vs_bottom S₂ S₁) rfl) ?_
  refine CastConj.cast_left (IsCastIso.associator _ _ _) (CastConj.comp_left (IsCastIso.associator _ _ _) ?_)
  refine CastConj.comp (CastConj.srcTopWrap_vs_bottom S₂ (srcEmptyPast S₁ S₃) rest) ?_
  refine CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.comp_left (IsCastIso.associator _ _ _).inv ?_)
  refine CastConj.cast_right ?_ (IsCastIso.associator _ _ _)
  refine CastConj.comp_right ?_ (IsCastIso.associator _ _ _)
  exact CastConj.whiskerRight_congr (CastConj.srcEmptyPast_vs_bottom S₂ S₃).inv rfl

end Cattrace.MonoidalBicategory
