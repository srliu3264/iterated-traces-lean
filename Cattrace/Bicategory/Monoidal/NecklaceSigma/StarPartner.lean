import Cattrace.Bicategory.Monoidal.NecklaceSigma.StarTopSrc
import Cattrace.Bicategory.Monoidal.NecklaceSigma.StarTopSink

/-!
# The Σ-commutation library, part 11: the partner spelled at two depths (`star_partner_src`, `star_partner_sink`)
(G4 second hand, 2026-10-31; the KIND-DIFF heads `Σ(E8, C1)` of J1's S5/S2 and their sink twins `Σ(E6, Ed)`.) A source `S` (or a sink
`F`) at a fixed depth passes a PARTNER letter that the two κ-runs spell differently: as a top insertion `E₂` on one side and as the
insertion one or two strands deeper `E₁` on the other, the two spellings related by the crossing `c` by which the partner's pair jumps
under those strands — a 1-cell equation `E₂ ≫ c = E₁` (`jumpUnderStrand_src_eq_tgt`, `src_jump_top`). The two Σ-cells are then
conjugate by casts up to the crossing nested under the moved event's pair (`𝟙 (z₁ ⊗ z₂) ⊗ c`, the engine's letters `𝟙 z₁ ⊗ (𝟙 z₂ ⊗ −)`):
W3's `star_bottom` with the moved event as the static first slot, `c₁ = 𝟙`, `c₂ = c`, the §7 rows of BraidSlide (sources) or SinkSlide's
rows (sinks), and `Σ_{S,c}` a cast (the crossing a braid word: `isCast_blockInterchange_comp_snd`, `isCast_blockInterchange_braid_snd`,
`isCast_blockInterchange_eqToHom_snd`, or `kit_closure`). The sink twin has the crossing BEFORE the partner (`c ≫ E₂ = E₁`), in the
engine's `.symm` orientation and in the plain one. All under a common prefix list `P`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

open Cattrace.CastConj Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ## §1 Casts and the jump equations -/

/-- `Σ_{g, a ≫ b}` is a cast when `Σ_{g,a}` and `Σ_{g,b}` are (the cocycle `blockInterchange_comp_right_castConj`). -/
theorem isCast_blockInterchange_comp_snd {X X' Y Y' Y'' : B} (g : X ⟶ X') {a : Y ⟶ Y'} {b : Y' ⟶ Y''}
    (ha : IsCastIso (blockInterchange g a)) (hb : IsCastIso (blockInterchange g b)) :
    IsCastIso (blockInterchange g (a ≫ b)) :=
  isCast_of_castConj (blockInterchange_comp_right_castConj g a b)
    (IsCast.comp (IsCast.whiskerLeft _ hb) (IsCast.comp (IsCastIso.associator _ _ _).inv (IsCast.whiskerRight ha _)))

/-- The jump of a source pair under the LAST strand `w` (no rest below): `runitInv w ≫ (𝟙 w ⊗ S)` is the top insertion followed by
`a• ⊙ b_{z₁ ⊗ z₂, w}` (`braid_natural_id_snd S`, the unit braid a cast). The jump under a strand with a rest is
`jumpUnderStrand_src_eq_tgt` (NecklaceCasts). -/
theorem src_jump_top {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (w : B) :
    runitInv w ≫ (𝟙 w ⊗ₘ S) =
      (lunitInv w ≫ (S ⊗ₘ 𝟙 w) ≫ assoc z₁ z₂ w) ≫ (assocInv z₁ z₂ w ≫ braid (z₁ ⊗ z₂) w) := by
  simp only [Category.assoc, reassoc_of% (assoc_comp_assocInv z₁ z₂ w), braid_natural_id_snd S, braid_unit_fst,
    lunitInv_eqToHom, runitInv_eqToHom, eqToHom_trans_assoc]

/-- `𝟙 R ≈ 𝟙 𝟙 ⊗ 𝟙 R` (the row of the trivial crossing `c₁ = 𝟙` in `star_bottom`). -/
theorem heq_id_unit_tensorHom_id (R : B) : HEq (𝟙 R) (𝟙 (unitObj B) ⊗ₘ 𝟙 R) := by
  rw [id_tensorHom_id]
  exact heq_of_eq_conj (unit_tensorObj R).symm (unit_tensorObj R).symm
    (by simp only [Category.id_comp, eqToHom_trans, eqToHom_refl])

/-! ## §2 The source: the partner's two spellings differ by a crossing AFTER it -/

/-- **`star_partner_src`**: the source `S : 𝟙 ⟶ z₁ ⊗ z₂` passes a partner spelled as `E₂` (and then the crossing `c`) on one side and
as `E₁ = E₂ ≫ c` on the other, under the common prefix `P`: the cell of the `E₂` spelling followed by the crossing nested under the
source's pair (`c'`, any spelling of `𝟙 (z₁ ⊗ z₂) ⊗ c`) is conjugate to the cell of the `E₁` spelling. `star_bottom` with `g = S`,
`c₁ = 𝟙 R`, `c₂ = c`, the §7 rows `heq_srcBottom_src/_tgt`, `heq_srcBottomPast_inv`. -/
theorem star_partner_src (P : List B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) {R R₁ R₂ : B} (E₁ : R ⟶ R₁) (E₂ : R ⟶ R₂)
    (c : R₂ ⟶ R₁) (hslide : E₂ ≫ c = E₁) (hc : IsCastIso (blockInterchange S c))
    (c' : z₁ ⊗ (z₂ ⊗ R₂) ⟶ z₁ ⊗ (z₂ ⊗ R₁)) (hc' : HEq c' (𝟙 (z₁ ⊗ z₂) ⊗ₘ c)) :
    CastConj ((nestComp₂₂ P (srcBottomPast S E₂)).hom ▷ nestHom P c') (nestComp₂₂ P (srcBottomPast S E₁)).hom := by
  have star := star_bottom P S (𝟙 R) c E₂ E₁ (by rw [Category.id_comp]; exact hslide) (isCast_blockInterchange_id_snd S R) hc
    (srcBottomPast S E₂).symm (unit_tensorObj R).symm (tensorObj_assoc z₁ z₂ R₂).symm
    (heq_srcBottom_tgt S E₂).symm (heq_srcBottom_src S E₂).symm (heq_srcBottomPast_inv S E₂)
    (srcBottomPast S E₁).symm (unit_tensorObj R).symm (tensorObj_assoc z₁ z₂ R₁).symm
    (heq_srcBottom_tgt S E₁).symm (heq_srcBottom_src S E₁).symm (heq_srcBottomPast_inv S E₁)
    (𝟙 R) (heq_id_unit_tensorHom_id R) c' hc'
  rw [nestHom_id] at star
  simp only [nestComp₂₂_symm, Iso.symm_hom] at star
  have star' := CastConj.inv (W := (whiskerRightIso (nestComp₂₂ P (srcBottomPast S E₂)) (nestHom P c')).symm)
    (e := (whiskerLeftIso (𝟙 (nestObj P R)) (nestComp₂₂ P (srcBottomPast S E₁))).symm)
    (by simpa only [Iso.symm_hom, whiskerRightIso_inv, whiskerLeftIso_inv] using star)
  simp only [Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom] at star'
  exact (CastConj.id_whiskerLeft_castConj _).trans star'

/-! ## §3 The sink: the partner's two spellings differ by a crossing BEFORE it -/

/-- **`star_partner_sink_symm`**: the sink `F : y₁ ⊗ y₂ ⟶ 𝟙` passes a partner spelled as `E₁ = c ≫ E₂` on one side and as `E₂`
preceded by the crossing `c` on the other, in the engine's `.symm` orientation (the sink first): the cell of the `E₁` spelling is
conjugate to the crossing nested under the sink's pair (`c'`, any spelling of `𝟙 (y₁ ⊗ y₂) ⊗ c`) followed by the cell of the `E₂`
spelling. `star_bottom` with `g = F`, `c₁ = c`, `c₂ = 𝟙 R`, SinkSlide's rows `heq_sink_src/_tgt`, `heq_sinkBottomPast_inv`. -/
theorem star_partner_sink_symm (P : List B) {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {R R₁ R₂ : B} (E₁ : R₁ ⟶ R) (E₂ : R₂ ⟶ R)
    (c : R₁ ⟶ R₂) (hslide : c ≫ E₂ = E₁) (hc : IsCastIso (blockInterchange F c))
    (c' : y₁ ⊗ (y₂ ⊗ R₁) ⟶ y₁ ⊗ (y₂ ⊗ R₂)) (hc' : HEq c' (𝟙 (y₁ ⊗ y₂) ⊗ₘ c)) :
    CastConj (nestComp₂₂ P (sinkBottomPast F E₁).symm).hom
      (nestHom P c' ◁ (nestComp₂₂ P (sinkBottomPast F E₂).symm).hom) := by
  have star := star_bottom P F c (𝟙 R) E₁ E₂ (by rw [Category.comp_id]; exact hslide.symm) hc
    (isCast_blockInterchange_id_snd F R)
    (sinkBottomPast F E₁).symm (tensorObj_assoc y₁ y₂ R₁).symm (unit_tensorObj R).symm
    (heq_sink_src F E₁).symm (heq_sink_tgt F E₁).symm (heq_sinkBottomPast_inv F E₁)
    (sinkBottomPast F E₂).symm (tensorObj_assoc y₁ y₂ R₂).symm (unit_tensorObj R).symm
    (heq_sink_src F E₂).symm (heq_sink_tgt F E₂).symm (heq_sinkBottomPast_inv F E₂)
    c' hc' (𝟙 R) (heq_id_unit_tensorHom_id R)
  rw [nestHom_id] at star
  exact star.trans (CastConj.whiskerRight_id_castConj _).symm

/-- `star_partner_sink_symm` in the plain orientation of the cells (`sinkBottomPast F E` itself). -/
theorem star_partner_sink (P : List B) {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {R R₁ R₂ : B} (E₁ : R₁ ⟶ R) (E₂ : R₂ ⟶ R)
    (c : R₁ ⟶ R₂) (hslide : c ≫ E₂ = E₁) (hc : IsCastIso (blockInterchange F c))
    (c' : y₁ ⊗ (y₂ ⊗ R₁) ⟶ y₁ ⊗ (y₂ ⊗ R₂)) (hc' : HEq c' (𝟙 (y₁ ⊗ y₂) ⊗ₘ c)) :
    CastConj (nestComp₂₂ P (sinkBottomPast F E₁)).hom (nestHom P c' ◁ (nestComp₂₂ P (sinkBottomPast F E₂)).hom) := by
  have h := star_partner_sink_symm P F E₁ E₂ c hslide hc c' hc'
  simp only [nestComp₂₂_symm, Iso.symm_hom] at h
  have h' := CastConj.inv (W := (nestComp₂₂ P (sinkBottomPast F E₁)).symm)
    (e := (whiskerLeftIso (nestHom P c') (nestComp₂₂ P (sinkBottomPast F E₂))).symm)
    (by simpa only [Iso.symm_hom, whiskerLeftIso_inv] using h)
  simpa only [Iso.symm_inv, whiskerLeftIso_hom] using h'

end Cattrace.MonoidalBicategory
