import Cattrace.Bicategory.Monoidal.NecklaceSigma.BraidSlide
import Cattrace.Bicategory.Monoidal.NecklaceSigma.BraidFaces
import Cattrace.Bicategory.Monoidal.NecklaceSigma.HEqTransport
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlideTop
import Cattrace.Bicategory.Monoidal.NecklaceSigma.DepthCores

/-!
# The Σ-commutation library, part 13: a single strand jumps the box's strand (`NecklaceSigma.BoxJump3`)

(G1 hand E, 2026-10-31, for hand G's rcL_sideA leaf heads RcLblockSwapOpStep14 h15 and Step12 h14.) The single-strand twins of
`BoxJump.box_jumped_core`: the emitter's single-strand crossing `strandC z w R = a• ⊙ (b_{z,w} ⊗ 𝟙 R) ⊙ a`, written out LEFT-nested
`(assocInv z w R ≫ (braid z w ⊗ₘ 𝟙 R)) ≫ assoc w z R` as the emitter writes it, and the box `N` on the jumped strand `w`.

* `heq_strandC`: the crossing is `b_{z,w} ⊗ 𝟙 R` up to the associator casts.
* `box_jumped_strand`: κ(w) = the crossing then `Σ(N, 𝟙 z ⊗ E)`, κ(w′) = `Σ(N, E)` under `z` then the crossing, in the plain orientation
  (`star_core_g` with the crossing `b_{z,w}` on both sides, QS.2 `braid_natural_id_fst`; the orientation flipped by `CastConj.inv`).
* `box_jumped_strand_sink`: the same at `E = F` (a sink), `T' = 𝟙`, in the engine's unit spellings (`topBoxPastSink`, the runitor a cast).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

open Cattrace.CastConj Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-! ## §1 A single strand jumps the box's strand -/

/-- The emitter's single-strand crossing `a• ⊙ (b_{z,w} ⊗ 𝟙 T) ⊙ a` (left-nested) is the braid `b_{z,w} ⊗ 𝟙 T` up to the associator casts. -/
theorem heq_strandC (z w T : B) : HEq ((assocInv z w T ≫ (braid z w ⊗ₘ 𝟙 T)) ≫ assoc w z T) (braid z w ⊗ₘ 𝟙 T) :=
  heq_of_eq_conj (tensorObj_assoc z w T).symm (tensorObj_assoc w z T).symm
    (by simp only [assocInv_eqToHom, assoc_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, Category.comp_id])

/-- **The box on the strand a single strand jumps** (the single-strand twin of `box_jumped_core`, in the plain orientation): κ(w) is the
crossing `strandC z w T` then `Σ(N, 𝟙 z ⊗ E)` with `w` at the top; κ(w′) is `Σ(N, E)` under `z` then the crossing. `star_core_g` with
`g₁ = N` under `[z]`, `g₂ = N ⊗ 𝟙 z`, the crossing `b_{z,w}` on both sides (QS.2 `braid_natural_id_fst`), the orientation flipped by
`CastConj.inv` (`tlComp₂₂_symm_inv`). -/
theorem box_jumped_strand (z w : B) (N : w ⟶ w) {T T' : B} (E : T ⟶ T') :
    CastConj (((assocInv z w T ≫ (braid z w ⊗ₘ 𝟙 T)) ≫ assoc w z T) ◁ (blockInterchange N (𝟙 z ⊗ₘ E)).hom)
      ((tlComp₂₂ z (blockInterchange N E)).hom ▷ ((assocInv z w T' ≫ (braid z w ⊗ₘ 𝟙 T')) ≫ assoc w z T')) := by
  have rows := braidSlide_rows_of_partner N E (M := z) (R := z ⊗ T) (R' := z ⊗ T') rfl rfl (𝟙 z ⊗ₘ E) HEq.rfl
  have star := star_core_g [] [z] [] N (N ⊗ₘ 𝟙 z) E (braid z w) (braid z w)
    (by simp only [nestHom]; exact braid_natural_id_fst N) (isCast_blockInterchange_braid_fst E) (isCast_blockInterchange_braid_fst E)
    (blockInterchange N E).symm rfl rfl HEq.rfl HEq.rfl
    (heq_of_eq (by simp only [Iso.symm_hom]; exact blockInterchange_inv_eq_interchanger_hom N E))
    (blockInterchange N (𝟙 z ⊗ₘ E)).symm (tensorObj_assoc w z T).symm (tensorObj_assoc w z T').symm
    rows.2.1 rows.2.2 rows.1
    _ (heq_strandC z w T) _ (heq_strandC z w T')
  simp only [nestComp₂₂, nestHom] at star
  have star' := CastConj.inv (W := whiskerLeftIso ((assocInv z w T ≫ (braid z w ⊗ₘ 𝟙 T)) ≫ assoc w z T) (blockInterchange N (𝟙 z ⊗ₘ E)).symm)
    (e := whiskerRightIso (tlComp₂₂ z (blockInterchange N E).symm) ((assocInv z w T' ≫ (braid z w ⊗ₘ 𝟙 T')) ≫ assoc w z T'))
    (by simpa only [whiskerLeftIso_hom, whiskerRightIso_hom] using star.symm)
  simpa only [whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv, tlComp₂₂_symm_inv] using star'

/-- **The box on the strand a single strand jumps, the partner a sink** (`box_jumped_strand` at `E = F`, `T' = 𝟙`, in the engine's unit
spellings): κ(w) is the crossing then `Σ(N, (𝟙 z ⊗ F) ⊙ r)`, κ(w′) is `topBoxPastSink F N` under `z` then the bare braid `b_{z,w}`.
`star_core_g` with the rows of `heq_topBoxPastSink`, `braidSlide_rows_of_partner` (the runitor a cast), `heq_tensorHom_id_unit`. -/
theorem box_jumped_strand_sink (z w : B) (N : w ⟶ w) {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) :
    CastConj (((assocInv z w (y₁ ⊗ y₂) ≫ (braid z w ⊗ₘ 𝟙 (y₁ ⊗ y₂))) ≫ assoc w z (y₁ ⊗ y₂)) ◁ (blockInterchange N ((𝟙 z ⊗ₘ F) ≫ runit z)).hom)
      ((tlComp₂₂ z (topBoxPastSink F N)).hom ▷ braid z w) := by
  have hk : HEq ((𝟙 z ⊗ₘ F) ≫ runit z) (𝟙 z ⊗ₘ F) := by rw [runit_eqToHom]; exact comp_eqToHom_heq _ _
  have rows := braidSlide_rows_of_partner N F (M := z) (R := z ⊗ (y₁ ⊗ y₂)) (R' := z) rfl (tensorObj_unit z).symm
    ((𝟙 z ⊗ₘ F) ≫ runit z) hk
  have hσ₁ : HEq (topBoxPastSink F N).symm.hom (interchanger N F).hom :=
    Iso.heq_inv_of_heq_hom rfl (tensorObj_unit w).symm (heq_topBoxPastSink_src F N).symm (heq_topBoxPastSink_tgt F N).symm
      (e := topBoxPastSink F N) (e' := (interchanger N F).symm) (heq_topBoxPastSink F N)
  have star := star_core_g [] [z] [] N (N ⊗ₘ 𝟙 z) F (braid z w) (braid z w)
    (by simp only [nestHom]; exact braid_natural_id_fst N) (isCast_blockInterchange_braid_fst F) (isCast_blockInterchange_braid_fst F)
    (topBoxPastSink F N).symm rfl (tensorObj_unit w).symm (heq_topBoxPastSink_tgt F N).symm (heq_topBoxPastSink_src F N).symm hσ₁
    (blockInterchange N ((𝟙 z ⊗ₘ F) ≫ runit z)).symm (tensorObj_assoc w z (y₁ ⊗ y₂)).symm (tensorObj_unit (w ⊗ z)).symm
    rows.2.1 rows.2.2 rows.1
    _ (heq_strandC z w (y₁ ⊗ y₂)) (braid z w) (heq_tensorHom_id_unit (braid z w)).symm
  simp only [nestComp₂₂, nestHom] at star
  have star' := CastConj.inv (W := whiskerLeftIso ((assocInv z w (y₁ ⊗ y₂) ≫ (braid z w ⊗ₘ 𝟙 (y₁ ⊗ y₂))) ≫ assoc w z (y₁ ⊗ y₂)) (blockInterchange N ((𝟙 z ⊗ₘ F) ≫ runit z)).symm)
    (e := whiskerRightIso (tlComp₂₂ z (topBoxPastSink F N).symm) (braid z w))
    (by simpa only [whiskerLeftIso_hom, whiskerRightIso_hom] using star.symm)
  simpa only [whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv, tlComp₂₂_symm_inv] using star'

end

end Cattrace.MonoidalBicategory
