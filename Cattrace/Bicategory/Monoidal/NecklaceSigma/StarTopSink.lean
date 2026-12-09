import Cattrace.Bicategory.Monoidal.NecklaceSigma.StarTopSrc

/-!
# The Σ-commutation library, part 10: a sink crossing a strand (`star_top_sink`)
(G4 second hand, 2026-10-31; the sink twin of `star_top_src`, asked by G3's hand K5B for lcgRemA's PentLnAStep56–59 sink heads.) A sink
`F : y₁ ⊗ y₂ ⟶ 𝟙` whose pair sits under a strand `w`, moved past a partner letter `k : R ⟶ R'` on the strands above, on the two sides of
the crossing by which the pair jumps over `w`: on one side the sink sits one strand deeper (`tlComp₂₂ w (sinkBottomPast F k).symm`),
on the other the pair has crossed `w` first — the engine's letter `(𝟙 w ⊗ a•) ⊙ a• ⊙ (b_{w, y₁ ⊗ y₂} ⊗ 𝟙 R) ⊙ a ⊙ a`
(`slideUnderT`'s crossing) — and the inert strand is absorbed into the partner (`sinkBottomPast F (𝟙 w ⊗ₘ k)`). The two cells are
conjugate by casts up to that crossing: `star_core_g` with the SINK as the slot (`g₁ = F` under `[w]`, `g₂ = F ⊗ₘ 𝟙 w` at depth 0),
the crossings `b_{w, y₁ ⊗ y₂}` and `b_{w, 𝟙}` (a cast), the slide `braid_natural_id_fst F`, SinkSlide's rows (`heq_sink_src`,
`heq_sink_tgt`, `heq_sinkBottomPast_inv`) and `braidSlide_rows_of_partner`; the crossing after the sink, `b_{w, 𝟙} ⊗ 𝟙 R' ≈ 𝟙`, is dropped.
The cells keep the engine's `.symm` orientation (the sink first, then the partner). Stated under a common prefix list `P` of strands below.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

open Cattrace.CastConj Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- A right whisker by an identity 1-cell is a cast conjugate of the cell (`whiskerRight_id`, the unitors casts). -/
theorem CastConj.whiskerRight_id_castConj {a b : B} {s t : a ⟶ b} (θ : s ⟶ t) : CastConj (θ ▷ (𝟙 b : b ⟶ b)) θ := by
  rw [Bicategory.whiskerRight_id]
  exact CastConj.symm (CastConj.comp_left (IsCastIso.rightUnitor _) ((CastConj.refl _).comp_right (IsCastIso.rightUnitor _).inv))

/-- The crossing by which the strand `w` passes under a pair `y₁ ⊗ y₂` with the rest `R` above (`slideUnderT`'s letter) is the flat braid
`b_{w, y₁ ⊗ y₂} ⊗ 𝟙 R` (the associators casts). -/
theorem heq_slideCross_braid (y₁ y₂ w R : B) :
    HEq ((((𝟙 w ⊗ₘ (assocInv y₁ y₂ R)) ≫ (assocInv w (y₁ ⊗ y₂) R)) ≫ ((braid w (y₁ ⊗ y₂)) ⊗ₘ 𝟙 R)) ≫
        ((assoc (y₁ ⊗ y₂) w R) ≫ (assoc y₁ y₂ (w ⊗ R))))
      (braid w (y₁ ⊗ y₂) ⊗ₘ 𝟙 R) := by
  have h₁ : w ⊗ (y₁ ⊗ (y₂ ⊗ R)) = (w ⊗ (y₁ ⊗ y₂)) ⊗ R := by simp only [tensorObj_assoc]
  have h₂ : ((y₁ ⊗ y₂) ⊗ w) ⊗ R = y₁ ⊗ (y₂ ⊗ (w ⊗ R)) := by simp only [tensorObj_assoc]
  have e : (((𝟙 w ⊗ₘ (assocInv y₁ y₂ R)) ≫ (assocInv w (y₁ ⊗ y₂) R)) ≫ ((braid w (y₁ ⊗ y₂)) ⊗ₘ 𝟙 R)) ≫
      ((assoc (y₁ ⊗ y₂) w R) ≫ (assoc y₁ y₂ (w ⊗ R))) = eqToHom h₁ ≫ (braid w (y₁ ⊗ y₂) ⊗ₘ 𝟙 R) ≫ eqToHom h₂ := by
    simp only [assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans]
  rw [e]; exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- **`star_top_sink`**: the κ-square of a sink `F : y₁ ⊗ y₂ ⟶ 𝟙` moved past the partner `k : R ⟶ R'` on the strands above, on the two
sides of its pair's jump over the strand `w`, under the common prefix `P`: the cell with the sink one strand deeper (partner `k`) is
conjugate to the crossing with the rest `R` followed by the cell at depth 0 (the inert strand absorbed into the partner `𝟙 w ⊗ k`).
`star_core_g` with the sink as the slot (`g₁ = F` under `[w]`, `g₂ = F ⊗ₘ 𝟙 w`), the crossings `b_{w, y₁ ⊗ y₂}` and `b_{w, 𝟙}`
(`braid_natural_id_fst F`, QS.2), SinkSlide's rows and `braidSlide_rows_of_partner`; the crossing after the sink, `c₂e = 𝟙` (a cast), is
dropped. The `.symm` of the statement is the heads' orientation (κ(w) with the crossing in its prefix first). -/
theorem star_top_sink (P : List B) {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (w : B) {R R' : B} (k : R ⟶ R') :
    CastConj (nestComp₂₂ P (tlComp₂₂ w (sinkBottomPast F k).symm)).hom
      (nestHom P ((((𝟙 w ⊗ₘ (assocInv y₁ y₂ R)) ≫ (assocInv w (y₁ ⊗ y₂) R)) ≫ ((braid w (y₁ ⊗ y₂)) ⊗ₘ 𝟙 R)) ≫
          ((assoc (y₁ ⊗ y₂) w R) ≫ (assoc y₁ y₂ (w ⊗ R)))) ◁
        (nestComp₂₂ P (sinkBottomPast F (𝟙 w ⊗ₘ k)).symm).hom) := by
  have rows := braidSlide_rows_of_partner F k (M := w) (R := w ⊗ R) (R' := w ⊗ R') rfl rfl (𝟙 w ⊗ₘ k) HEq.rfl
  obtain ⟨hb, eb⟩ := IsCastHom.braid_unit_snd w
  have hX : (w ⊗ unitObj B) ⊗ R' = w ⊗ R' := by simp only [tensorObj_unit]
  have hY : (unitObj B ⊗ w) ⊗ R' = w ⊗ R' := by simp only [unit_tensorObj]
  have hc : eqToHom hX.symm ≫ (braid w (unitObj B) ⊗ₘ 𝟙 R') ≫ eqToHom hY = 𝟙 (w ⊗ R') := by
    rw [eb, eqToHom_tensorHom_id]; simp only [eqToHom_trans, eqToHom_refl]
  have star := star_core_g P [w] [] F (F ⊗ₘ 𝟙 w) k (braid w (y₁ ⊗ y₂)) (braid w (unitObj B))
    (by simp only [nestHom]; exact braid_natural_id_fst F) (isCast_blockInterchange_braid_fst k)
    (isCast_blockInterchange_braid_fst k)
    (sinkBottomPast F k).symm (by simp only [tensorObj_assoc]) (by simp only [unit_tensorObj])
    (heq_sink_src F k).symm (heq_sink_tgt F k).symm (heq_sinkBottomPast_inv F k)
    (sinkBottomPast F (𝟙 w ⊗ₘ k)).symm (by simp only [tensorObj_assoc]) (by simp only [unit_tensorObj])
    ((heq_sink_src F (𝟙 w ⊗ₘ k)).symm.trans rows.2.1) ((heq_sink_tgt F (𝟙 w ⊗ₘ k)).symm.trans rows.2.2)
    ((heq_sinkBottomPast_inv F (𝟙 w ⊗ₘ k)).trans (interchanger_tensorHom_id_id_tensorHom_heq F w k).symm)
    _ (heq_slideCross_braid y₁ y₂ w R)
    (𝟙 (w ⊗ R')) (heq_of_eq_conj hX hY hc.symm).symm
  simp only [nestComp₂₂] at star
  have hnest : CastConj ((nestComp₂₂ P (tlComp₂₂ w (sinkBottomPast F k).symm)).hom ▷ nestHom P (𝟙 (w ⊗ R')))
      (nestComp₂₂ P (tlComp₂₂ w (sinkBottomPast F k).symm)).hom := by
    rw [nestHom_id]; exact CastConj.whiskerRight_id_castConj _
  exact star.trans hnest.symm

end Cattrace.MonoidalBicategory
