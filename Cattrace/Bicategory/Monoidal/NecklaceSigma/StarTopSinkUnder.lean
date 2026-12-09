import Cattrace.Bicategory.Monoidal.NecklaceSigma.DepthCores
import Cattrace.Bicategory.Monoidal.NecklaceSigma.JumpCross
import Cattrace.Bicategory.Monoidal.NecklaceSigma.StarRenest
import Cattrace.Bicategory.Monoidal.Gray.SwallowtailRightSide

/-!
# The Σ-commutation library, part 10: the sink pair under a strand, and the sink insertion (`NecklaceSigma.StarTopSinkUnder`)
(G3 hand LEFT_HOLDER, 2026-10-31; asked by the rcL_sideA leaf heads `RcLbrAslotStep56/61/62` and `RcLpentLnAOpStep20/22`.) Two generic
rows completing `star_top_sink` / `star_top_src`, and the 1-cell bookkeeping the DEPTH heads of the κ pipeline need around them.
* §1 Depth-wrapper bookkeeping: `nestComp₂₂ P` carries a conjugacy of the inner cells (`nestComp₂₂_congr`), and a whisker on the RIGHT comes
  out of the wrapper (`nestComp₂₂_conj_whiskerRight`, the twin of `nestComp₂₂_conj_whiskerLeft`).
* §2 `star_top_sink_under`: the sink pair jumping UNDER the strand `w` — the engine's letter `a• ⊙ a• ⊙ (b_{y₁ ⊗ y₂, w} ⊗ 𝟙 R) ⊙ a ⊙ (𝟙 w ⊗ a)`
  — against the sink at depth 0 with `w` absorbed into the partner. This is the landed `DepthCores.sink_under_strand` in the heads' `.symm`
  orientation (the sink first, then the partner); nothing is re-proved.
* §3 `star_top_sink_ins`: the sink twin of `star_top_src_ins` — the partner is the unit-born sink `(𝟙 w ⊗ E) ≫ runit w` on the jumped strand
  `w` itself, the deeper side is the top-empty swap `tlComp₂₂Top w (sinkTopEmptyPast F E).symm`. Derived from `star_top_sink` at the
  partner `E` by the two `runit` bridges (`sinkBottomPast_whiskerRight_runit`, `CastConj.sinkTopEmptyPast_vs_bottom`), no new rows.
* §4 The crossing letters commute ON THE NOSE with any event on the rest (`overCross_comp_rest`, `underCross_comp_rest`, and under a prefix):
  the interchanger of a braid with anything is a cast (QS.3, `isCast_blockInterchange_braid_fst`). A head whose crossing letter is separated
  from the atom by inert letters on the rest moves it next to the atom with these before `star_top_sink`/`star_top_src`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

open Cattrace.CastConj Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ## §1 Depth-wrapper bookkeeping -/

/-- `nestComp₂₂ P` carries a conjugacy of the inner cells (`tlComp₂₂_congr` strand by strand). -/
theorem nestComp₂₂_congr (P : List B) {Y Z Z' Z₁ Z₁' W : B} {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W}
    {c : Y ⟶ Z₁} {d : Z₁ ⟶ W} {c' : Y ⟶ Z₁'} {d' : Z₁' ⟶ W} {σ : a ≫ b ≅ a' ≫ b'} {e : c ≫ d ≅ c' ≫ d'}
    (h : CastConj σ.hom e.hom) : CastConj (nestComp₂₂ P σ).hom (nestComp₂₂ P e).hom := by
  induction P with
  | nil => exact h
  | cons x xs ih => exact tlComp₂₂_congr x ih

/-- **A whisker on the right comes out of the depth wrapper**: the twin of `nestComp₂₂_conj_whiskerLeft` — the engine's
`α⁻¹ ≪≫ whiskerRightIso X v ≪≫ α` nested under `P` is conjugate to `(nestComp₂₂ P X).hom ▷ nestHom P v`
(`tlComp₂₂_whiskerRight_lift` strand by strand; the associators casts). -/
theorem nestComp₂₂_conj_whiskerRight (P : List B) {Y Z Z' W V : B} {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W}
    (X : a ≫ b ≅ a' ≫ b') (v : W ⟶ V) :
    CastConj (nestComp₂₂ P ((α_ a b v).symm ≪≫ whiskerRightIso X v ≪≫ α_ a' b' v)).hom ((nestComp₂₂ P X).hom ▷ nestHom P v) := by
  induction P with
  | nil =>
    simp only [nestComp₂₂, nestHom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
    exact (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right (CastConj.refl _) (IsCastIso.associator _ _ _))).symm
  | cons x xs ih =>
    simp only [nestComp₂₂, nestHom]
    exact (CastConj.tlComp₂₂_whiskerRight_lift x (nestComp₂₂ xs X) (nestHom xs v)).symm.trans
      (tlComp₂₂_congr x (e := (α_ _ _ _).symm ≪≫ whiskerRightIso (nestComp₂₂ xs X) (nestHom xs v) ≪≫ α_ _ _ _)
        (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right ih (IsCastIso.associator _ _ _))))

/-! ## §2 The sink pair jumping under a strand, in the heads' orientation -/

/-- **`star_top_sink_under`**: the sink `F : y₁ ⊗ y₂ ⟶ 𝟙` at depth 0 with the strand `w` absorbed into the partner (`sinkBottomPast F
(𝟙 w ⊗ₘ k)`) is conjugate to the pair's jump UNDER `w` — the engine's letter `a• ⊙ a• ⊙ (b_{y₁ ⊗ y₂, w} ⊗ 𝟙 R) ⊙ a ⊙ (𝟙 w ⊗ a)` — followed by
the sink one strand deeper (`tlComp₂₂ w (sinkBottomPast F k)`), under the common prefix `P`; the cells in the heads' `.symm` orientation
(the sink first, then the partner). This is `DepthCores.sink_under_strand` inverted (`CastConj.inv`, `nestComp₂₂_symm`, `tlComp₂₂_symm`);
the mirror of `star_top_sink`, whose crossing is `b_{w, y₁ ⊗ y₂}` with the deeper cell on the left. -/
theorem star_top_sink_under (P : List B) {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (w : B) {R R' : B} (k : R ⟶ R') :
    CastConj (nestComp₂₂ P (sinkBottomPast F (𝟙 w ⊗ₘ k)).symm).hom
      (nestHom P ((((assocInv y₁ y₂ (w ⊗ R)) ≫ (assocInv (y₁ ⊗ y₂) w R)) ≫ ((braid (y₁ ⊗ y₂) w) ⊗ₘ 𝟙 R)) ≫
          ((assoc w (y₁ ⊗ y₂) R) ≫ (𝟙 w ⊗ₘ (assoc y₁ y₂ R)))) ◁
        (nestComp₂₂ P (tlComp₂₂ w (sinkBottomPast F k).symm)).hom) := by
  have h := CastConj.inv (W := nestComp₂₂ P (sinkBottomPast F (𝟙 w ⊗ₘ k)))
    (e := whiskerLeftIso (nestHom P ((((assocInv y₁ y₂ (w ⊗ R)) ≫ (assocInv (y₁ ⊗ y₂) w R)) ≫ ((braid (y₁ ⊗ y₂) w) ⊗ₘ 𝟙 R)) ≫
          ((assoc w (y₁ ⊗ y₂) R) ≫ (𝟙 w ⊗ₘ (assoc y₁ y₂ R))))) (nestComp₂₂ P (tlComp₂₂ w (sinkBottomPast F k))))
    (by simpa only [whiskerLeftIso_hom] using sink_under_strand P F w k)
  rw [nestComp₂₂_symm, tlComp₂₂_symm, nestComp₂₂_symm]
  simpa only [Iso.symm_hom, whiskerLeftIso_inv] using h

/-! ## §3 The sink insertion: the partner a unit-born sink on the jumped strand itself -/

/-- The `.symm` sink mover with the unit cast `runit w` appended to its partner, under `P`, against the mover whiskered by the cast
(`sinkBottomPast_whiskerRight_runit` inverted and nested; `nestComp₂₂_conj_whiskerRight`). -/
theorem nest_sinkBottomPast_symm_runit (P : List B) {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {R w : B}
    (E₀ : R ⟶ w ⊗ unitObj B) :
    CastConj (nestComp₂₂ P (sinkBottomPast F (E₀ ≫ runit w)).symm).hom
      ((nestComp₂₂ P (sinkBottomPast F E₀).symm).hom ▷ nestHom P (runit w)) := by
  have h0 := CastConj.inv (W := whiskerRightIso (sinkBottomPast F E₀) (runit w)) (e := sinkBottomPast F (E₀ ≫ runit w))
    (by simpa only [whiskerRightIso_hom] using sinkBottomPast_whiskerRight_runit F E₀)
  have h1 : CastConj ((α_ _ _ (runit w)).symm ≪≫ whiskerRightIso (sinkBottomPast F E₀).symm (runit w) ≪≫ α_ _ _ (runit w)).hom
      (sinkBottomPast F (E₀ ≫ runit w)).symm.hom := by
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerRightIso_inv] at h0 ⊢
    exact CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.cast_right h0 (IsCastIso.associator _ _ _))
  exact CastConj.of_both (nestComp₂₂_congr P h1) (nestComp₂₂_conj_whiskerRight P _ (runit w))

/-- The top-empty swap `tlComp₂₂Top w (sinkTopEmptyPast F E).symm` under `P` against the bottom sink `tlComp₂₂ w (sinkBottomPast F E).symm`
whiskered by `runit w` (`CastConj.sinkTopEmptyPast_vs_bottom` inverted, `tlComp₂₂_congr`, `nestComp₂₂_conj_whiskerRight`). -/
theorem nest_tlComp₂₂Top_sinkTopEmpty (P : List B) {y₁ y₂ R : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (w : B) (E : R ⟶ unitObj B) :
    CastConj (nestComp₂₂ P (tlComp₂₂Top w (sinkTopEmptyPast F E).symm)).hom
      ((nestComp₂₂ P (tlComp₂₂ w (sinkBottomPast F E).symm)).hom ▷ nestHom P (runit w)) := by
  have hσ : CastConj (sinkBottomPast F E).symm.hom (sinkTopEmptyPast F E).symm.hom := by
    simp only [Iso.symm_hom]
    exact CastConj.inv (W := sinkBottomPast F E) (e := sinkTopEmptyPast F E) (CastConj.sinkTopEmptyPast_vs_bottom F E)
  have h1 := nestComp₂₂_conj_whiskerRight P (tlComp₂₂ w (sinkTopEmptyPast F E).symm) (runit w)
  have h2 := (nestComp₂₂_congr P (tlComp₂₂_congr w hσ)).whiskerRight (nestHom P (runit w))
  unfold tlComp₂₂Top
  exact CastConj.of_both h1.symm h2.symm

/-- **`star_top_sink_ins`**: `star_top_sink` with the partner the unit-born sink `(𝟙 w ⊗ E) ≫ runit w` on the strand `w` itself
(`E : R ⟶ 𝟙` the sink of the rest): the deeper side is the top-empty swap of the two sinks under `w` in the engine's spelling
`tlComp₂₂Top w (sinkTopEmptyPast F E).symm`, the other side the pair's jump over `w` (rest `R`) followed by `sinkBottomPast F ((𝟙 w ⊗ E) ≫
runit w)` at depth 0; under the common prefix `P`. `star_top_sink` at the partner `E`, the two `runit` bridges (`nest_sinkBottomPast_symm_runit`,
`nest_tlComp₂₂Top_sinkTopEmpty`), `whiskerLeft_whiskerRight`. The sink twin of `star_top_src_ins`. -/
theorem star_top_sink_ins (P : List B) {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (w : B) {R : B} (E : R ⟶ unitObj B) :
    CastConj (nestComp₂₂ P (tlComp₂₂Top w (sinkTopEmptyPast F E).symm)).hom
      (nestHom P ((((𝟙 w ⊗ₘ (assocInv y₁ y₂ R)) ≫ (assocInv w (y₁ ⊗ y₂) R)) ≫ ((braid w (y₁ ⊗ y₂)) ⊗ₘ 𝟙 R)) ≫
          ((assoc (y₁ ⊗ y₂) w R) ≫ (assoc y₁ y₂ (w ⊗ R)))) ◁
        (nestComp₂₂ P (sinkBottomPast F ((𝟙 w ⊗ₘ E) ≫ runit w)).symm).hom) := by
  have star := star_top_sink P F w E
  have hA := nest_tlComp₂₂Top_sinkTopEmpty P F w E
  have hB := nest_sinkBottomPast_symm_runit P F (𝟙 w ⊗ₘ E)
  have X1 := (CastConj.whiskerLeft_whiskerRight _ _ _).symm.trans (star.whiskerRight (nestHom P (runit w)))
  exact (CastConj.of_both X1.symm (CastConj.whiskerLeft_congr rfl hB).symm).trans hA

/-! ## §4 The crossing letters commute on the nose with the events on the rest -/

/-- **The over-crossing past an event on the rest**: `star_top_sink`'s letter (the strand `w` over the pair `(y₁, y₂)`, rest `R`) followed by
an event `g : R ⟶ R'` on the rest, spelled on the crossed strands, equals the event spelled on the uncrossed strands followed by the letter at
`R'` — a 1-cell equation: the interchanger of a braid with anything is a cast (QS.3, `isCast_blockInterchange_braid_fst`), the associators and
the re-nesting of the identities casts (`id_tensorHom_id_tensorHom_eq`). -/
theorem overCross_comp_rest (y₁ y₂ w : B) {R R' : B} (g : R ⟶ R') :
    ((((𝟙 w ⊗ₘ (assocInv y₁ y₂ R)) ≫ (assocInv w (y₁ ⊗ y₂) R)) ≫ ((braid w (y₁ ⊗ y₂)) ⊗ₘ 𝟙 R)) ≫
        ((assoc (y₁ ⊗ y₂) w R) ≫ (assoc y₁ y₂ (w ⊗ R)))) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (𝟙 w ⊗ₘ g))) =
      (𝟙 w ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ g))) ≫
        ((((𝟙 w ⊗ₘ (assocInv y₁ y₂ R')) ≫ (assocInv w (y₁ ⊗ y₂) R')) ≫ ((braid w (y₁ ⊗ y₂)) ⊗ₘ 𝟙 R')) ≫
          ((assoc (y₁ ⊗ y₂) w R') ≫ (assoc y₁ y₂ (w ⊗ R')))) := by
  have hc : (𝟙 (w ⊗ (y₁ ⊗ y₂)) ⊗ₘ g) ≫ (braid w (y₁ ⊗ y₂) ⊗ₘ 𝟙 R') =
      (braid w (y₁ ⊗ y₂) ⊗ₘ 𝟙 R) ≫ (𝟙 ((y₁ ⊗ y₂) ⊗ w) ⊗ₘ g) :=
    (isCast_blockInterchange_braid_fst (a := w) (b := y₁ ⊗ y₂) g).choose
  rw [DualPair.id_tensorHom_id_tensorHom_eq y₁ y₂ (𝟙 w ⊗ₘ g), DualPair.id_tensorHom_id_tensorHom_eq (y₁ ⊗ y₂) w g,
    DualPair.id_tensorHom_id_tensorHom_eq y₁ y₂ g, id_tensorHom_comp, id_tensorHom_comp, id_tensorHom_eqToHom, id_tensorHom_eqToHom,
    DualPair.id_tensorHom_id_tensorHom_eq w (y₁ ⊗ y₂) g]
  simp only [assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
  rw [reassoc_of% hc]

/-- **The under-crossing past an event on the rest**: `star_top_src`'s letter (the pair `(z₁, z₂)` under the strand `w`, rest `E`) followed by
an event `g : E ⟶ E'` on the rest, against the event first and the letter at `E'`; the 1-cell equation of `overCross_comp_rest` for the
other braid (`isCast_blockInterchange_braid_fst` at `b_{z₁ ⊗ z₂, w}`). -/
theorem underCross_comp_rest (z₁ z₂ w : B) {E E' : B} (g : E ⟶ E') :
    (assocInv z₁ z₂ (w ⊗ E) ≫ assocInv (z₁ ⊗ z₂) w E ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 E) ≫ assoc w (z₁ ⊗ z₂) E ≫
        (𝟙 w ⊗ₘ assoc z₁ z₂ E)) ≫ (𝟙 w ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ g))) =
      (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (𝟙 w ⊗ₘ g))) ≫
        (assocInv z₁ z₂ (w ⊗ E') ≫ assocInv (z₁ ⊗ z₂) w E' ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 E') ≫ assoc w (z₁ ⊗ z₂) E' ≫
          (𝟙 w ⊗ₘ assoc z₁ z₂ E')) := by
  have hc : (𝟙 ((z₁ ⊗ z₂) ⊗ w) ⊗ₘ g) ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 E') =
      (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 E) ≫ (𝟙 (w ⊗ (z₁ ⊗ z₂)) ⊗ₘ g) :=
    (isCast_blockInterchange_braid_fst (a := z₁ ⊗ z₂) (b := w) g).choose
  rw [DualPair.id_tensorHom_id_tensorHom_eq z₁ z₂ (𝟙 w ⊗ₘ g), DualPair.id_tensorHom_id_tensorHom_eq (z₁ ⊗ z₂) w g,
    DualPair.id_tensorHom_id_tensorHom_eq z₁ z₂ g, id_tensorHom_comp, id_tensorHom_comp, id_tensorHom_eqToHom, id_tensorHom_eqToHom,
    DualPair.id_tensorHom_id_tensorHom_eq w (z₁ ⊗ z₂) g]
  simp only [assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
  rw [reassoc_of% hc]

/-- `overCross_comp_rest` under a prefix `P` of strands (`nestHom_comp`). -/
theorem overCross_comp_rest_nest (P : List B) (y₁ y₂ w : B) {R R' : B} (g : R ⟶ R') :
    nestHom P ((((𝟙 w ⊗ₘ (assocInv y₁ y₂ R)) ≫ (assocInv w (y₁ ⊗ y₂) R)) ≫ ((braid w (y₁ ⊗ y₂)) ⊗ₘ 𝟙 R)) ≫
        ((assoc (y₁ ⊗ y₂) w R) ≫ (assoc y₁ y₂ (w ⊗ R)))) ≫ nestHom P (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (𝟙 w ⊗ₘ g))) =
      nestHom P (𝟙 w ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ g))) ≫
        nestHom P ((((𝟙 w ⊗ₘ (assocInv y₁ y₂ R')) ≫ (assocInv w (y₁ ⊗ y₂) R')) ≫ ((braid w (y₁ ⊗ y₂)) ⊗ₘ 𝟙 R')) ≫
          ((assoc (y₁ ⊗ y₂) w R') ≫ (assoc y₁ y₂ (w ⊗ R')))) := by
  rw [← nestHom_comp, ← nestHom_comp, overCross_comp_rest]

/-- `underCross_comp_rest` under a prefix `P` of strands (`nestHom_comp`). -/
theorem underCross_comp_rest_nest (P : List B) (z₁ z₂ w : B) {E E' : B} (g : E ⟶ E') :
    nestHom P (assocInv z₁ z₂ (w ⊗ E) ≫ assocInv (z₁ ⊗ z₂) w E ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 E) ≫ assoc w (z₁ ⊗ z₂) E ≫
        (𝟙 w ⊗ₘ assoc z₁ z₂ E)) ≫ nestHom P (𝟙 w ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ g))) =
      nestHom P (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (𝟙 w ⊗ₘ g))) ≫
        nestHom P (assocInv z₁ z₂ (w ⊗ E') ≫ assocInv (z₁ ⊗ z₂) w E' ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 E') ≫ assoc w (z₁ ⊗ z₂) E' ≫
          (𝟙 w ⊗ₘ assoc z₁ z₂ E')) := by
  rw [← nestHom_comp, ← nestHom_comp, underCross_comp_rest]

end Cattrace.MonoidalBicategory
