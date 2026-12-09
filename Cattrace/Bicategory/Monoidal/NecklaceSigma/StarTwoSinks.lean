import Cattrace.Bicategory.Monoidal.NecklaceSigma.StarExchange
import Cattrace.Bicategory.Monoidal.NecklaceSigma.StarPartner

/-!
# The Σ-commutation library, part 18: two sinks over a common rest exchange across their pairs' crossing (`star_two_sinks`)
(G4 Σ hand, 2026-10-31; the faces `Σ(C2, E6)` and `Σ(C2, Ca)` of F1 C1r2's B8 chain lemma.) Two sinks `F : y₁ ⊗ y₂ ⟶ 𝟙` and
`G : y₃ ⊗ y₄ ⟶ 𝟙` with a common rest `T` below both pairs, swapped by the engine on the two sides of the crossing of their pairs: on
side B `G`'s pair sits above `F`'s (`sinkBottomPast G E_F`, `E_F ≈ F ⊗ 𝟙 T` the lower sink's letter carrying the rest; read `F` first →
`G` first), on side A `F`'s pair sits above `G`'s (`(sinkBottomPast F E_G).symm`, `F` first → `G` first). `star_exchange` on the
events `G` and `E_F` (the rest carried by `F`'s letter) gives the swap across the crossing `c_se ≈ b_{y₃⊗y₄, R_F}` of `G`'s pair past
the whole `F`-bundle, after which the rest sits between `F`'s pair and `G`'s; `star_partner_sink_symm` with the slide
`c_T ≫ E_G = (𝟙 T ⊗ G) ≫ runit T` (`sink_top_of_slide` for a sink letter with rest, the unitor for an empty rest) moves the rest
back below `G`'s pair. Stated under a common prefix `P`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

open Cattrace.CastConj Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The interchanger is congruent in its first slot under a heterogeneous equality of the 1-cell. -/
theorem heq_interchanger_hom_congr_fst {X X' X₀ X₀' : B} (hX : X = X₀) (hX' : X' = X₀') {f : X ⟶ X'} {f₀ : X₀ ⟶ X₀'}
    (hf : HEq f f₀) {Y Y' : B} (k : Y ⟶ Y') : HEq (interchanger f k).hom (interchanger f₀ k).hom := by
  subst hX hX'; cases eq_of_heq hf; rfl

/-- `Σ_{f, g ≫ eqToHom q} ≈ Σ_{f, g}`: a cast appended to the second event is invisible. -/
theorem heq_interchanger_hom_comp_eqToHom_snd {X X' Y Y' Y'' : B} (f : X ⟶ X') (g : Y ⟶ Y') (q : Y' = Y'') :
    HEq (interchanger f (g ≫ eqToHom q)).hom (interchanger f g).hom := by
  subst q; rw [eqToHom_refl, Category.comp_id]

/-- **`star_two_sinks`**: the sinks `F` (pair `y₁ ⊗ y₂`) and `G` (pair `y₃ ⊗ y₄`) over the common rest `T`. Side B (`G`'s pair above):
`sinkBottomPast G E_F` with `E_F : R_F ⟶ T` the letter of `F` carrying the rest (`hF`, `R_F = y₁ ⊗ (y₂ ⊗ T)`); side A (`F`'s pair
above): `(sinkBottomPast F E_G).symm` with `E_G : R_G ⟶ T` any letter of `G` carrying the rest, given by its slide `c_T` from the top
form `(𝟙 T ⊗ G) ≫ runit T` (`hslide`; `Σ_{F, c_T}` a cast). The side-B cell is conjugate to the crossing `c_se ≫ (𝟙 y₁ ⊗ (𝟙 y₂ ⊗ c_T))`
(`G`'s pair down past the whole `F`-bundle, then the rest back under `G`'s pair) followed by the side-A cell, under the prefix `P`. -/
theorem star_two_sinks (P : List B) {y₁ y₂ y₃ y₄ T : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (G : y₃ ⊗ y₄ ⟶ unitObj B)
    {R_F : B} (hRF : R_F = y₁ ⊗ (y₂ ⊗ T)) (E_F : R_F ⟶ T) (hF : HEq E_F (F ⊗ₘ 𝟙 T))
    {R_G : B} (E_G : R_G ⟶ T) (c_T : T ⊗ (y₃ ⊗ y₄) ⟶ R_G) (hslide : c_T ≫ E_G = (𝟙 T ⊗ₘ G) ≫ runit T)
    (hcT : IsCastIso (blockInterchange F c_T))
    (c_se : y₃ ⊗ (y₄ ⊗ R_F) ⟶ y₁ ⊗ (y₂ ⊗ (T ⊗ (y₃ ⊗ y₄)))) (hc : HEq c_se (braid (y₃ ⊗ y₄) R_F)) :
    CastConj (nestComp₂₂ P (sinkBottomPast G E_F)).hom
      (nestHom P (c_se ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ c_T))) ◁ (nestComp₂₂ P (sinkBottomPast F E_G).symm).hom) := by
  subst hRF
  -- the rows of side A of the exchange: the engine's cell `sinkBottomPast G E_F` against `Σ_{G, E_F}`
  have hσ₁ : HEq (sinkBottomPast G E_F).hom (interchanger G E_F).inv := by
    rw [← blockInterchange_hom_eq_interchanger_inv]; exact heq_sinkBottomPast_hom G E_F
  have hY₁ : y₃ ⊗ (y₄ ⊗ (y₁ ⊗ (y₂ ⊗ T))) = (y₃ ⊗ y₄) ⊗ (y₁ ⊗ (y₂ ⊗ T)) := by simp only [tensorObj_assoc]
  have hV₁ : T = unitObj B ⊗ T := (unit_tensorObj T).symm
  -- the rows of side B: the cell `(sinkBottomPast F ((𝟙 T ⊗ G) ≫ runit T)).symm` against `Σ_{E_F, G}`
  have hb : HEq ((𝟙 T ⊗ₘ G) ≫ runit T) (𝟙 T ⊗ₘ G) := by rw [runit_eqToHom]; exact comp_eqToHom_heq _ _
  have hsink : HEq (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T) (E_F ⊗ₘ 𝟙 (unitObj B)) :=
    ((heq_sinkLetter F T).trans hF.symm).trans (heq_tensorHom_id_unit E_F).symm
  have hsinkX : HEq (assocInv y₁ y₂ (T ⊗ (y₃ ⊗ y₄)) ≫ (F ⊗ₘ 𝟙 (T ⊗ (y₃ ⊗ y₄))) ≫ lunit (T ⊗ (y₃ ⊗ y₄)))
      (E_F ⊗ₘ 𝟙 (y₃ ⊗ y₄)) :=
    ((heq_sinkLetter F _).trans (heq_tensorHom_id_id F T (y₃ ⊗ y₄)).symm).trans
      (heq_tensorHom_congr_left (tensorObj_assoc y₁ y₂ T) (unit_tensorObj T) hF.symm (𝟙 (y₃ ⊗ y₄)))
  have hiid : HEq (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ ((𝟙 T ⊗ₘ G) ≫ runit T))) (𝟙 (y₁ ⊗ (y₂ ⊗ T)) ⊗ₘ G) := by
    have h1 : HEq (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ ((𝟙 T ⊗ₘ G) ≫ runit T))) (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (𝟙 T ⊗ₘ G))) := by
      simp only [runit_eqToHom, id_tensorHom_comp, id_tensorHom_eqToHom]
      exact comp_eqToHom_heq _ _
    exact h1.trans ((heq_id_id_tensorHom y₁ (y₂ ⊗ T) G).trans
      (heq_id_tensorHom_congr y₁ (tensorObj_assoc _ _ _) (tensorObj_assoc _ _ _) (heq_id_id_tensorHom y₂ T G))).symm
  have hY₂ : y₁ ⊗ (y₂ ⊗ (T ⊗ (y₃ ⊗ y₄))) = (y₁ ⊗ (y₂ ⊗ T)) ⊗ (y₃ ⊗ y₄) := by simp only [tensorObj_assoc]
  have hV₂ : T = T ⊗ unitObj B := (tensorObj_unit T).symm
  have hs₂ : HEq ((assocInv y₁ y₂ (T ⊗ (y₃ ⊗ y₄)) ≫ (F ⊗ₘ 𝟙 (T ⊗ (y₃ ⊗ y₄))) ≫ lunit (T ⊗ (y₃ ⊗ y₄))) ≫
        ((𝟙 T ⊗ₘ G) ≫ runit T))
      ((E_F ⊗ₘ 𝟙 (y₃ ⊗ y₄)) ≫ (𝟙 T ⊗ₘ G)) :=
    heq_comp_congr hY₂ rfl hV₂ hsinkX hb
  have ht₂ : HEq ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ ((𝟙 T ⊗ₘ G) ≫ runit T))) ≫ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))
      ((𝟙 (y₁ ⊗ (y₂ ⊗ T)) ⊗ₘ G) ≫ (E_F ⊗ₘ 𝟙 (unitObj B))) :=
    heq_comp_congr hY₂ (tensorObj_unit _).symm hV₂ hiid hsink
  have hσ₂ : HEq (sinkBottomPast F ((𝟙 T ⊗ₘ G) ≫ runit T)).symm.hom (interchanger E_F G).hom := by
    rw [Iso.symm_hom]
    refine (heq_sinkBottomPast_inv F _).trans ?_
    rw [runit_eqToHom]
    refine (heq_interchanger_hom_comp_eqToHom_snd F (𝟙 T ⊗ₘ G) _).trans ?_
    refine (interchanger_tensorHom_id_id_tensorHom_heq F T G).symm.trans ?_
    exact heq_interchanger_hom_congr_fst (tensorObj_assoc y₁ y₂ T) (unit_tensorObj T) hF.symm G
  have hc' : HEq (𝟙 T) (braid (unitObj B) T) := by
    obtain ⟨p, hp⟩ := IsCastHom.braid_unit_fst T
    rw [hp]
    exact heq_of_eq_conj (unit_tensorObj T).symm (tensorObj_unit T).symm (by simp only [Category.id_comp, eqToHom_trans])
  -- (1) the exchange of `G` and `E_F`
  have SE := star_exchange [] [] [] G E_F (sinkBottomPast G E_F) hY₁ hV₁ (heq_sink_tgt G E_F).symm (heq_sink_src G E_F).symm hσ₁
    (sinkBottomPast F ((𝟙 T ⊗ₘ G) ≫ runit T)).symm hY₂ hV₂ hs₂ ht₂ hσ₂ c_se hc (𝟙 T) hc'
  simp only [nestComp₂₂, nestHom] at SE
  have A := CastConj.of_both (CastConj.whiskerRight_id_castConj (sinkBottomPast G E_F).hom) SE
  -- (2) the rest moves back under `G`'s pair
  have SP := star_partner_sink_symm [] F ((𝟙 T ⊗ₘ G) ≫ runit T) E_G c_T hslide hcT (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ c_T))
    (heq_id_id_tensorHom y₁ y₂ c_T).symm
  simp only [nestComp₂₂, nestHom] at SP
  have core : CastConj (sinkBottomPast G E_F).hom
      ((c_se ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ c_T))) ◁ (sinkBottomPast F E_G).symm.hom) :=
    (CastConj.whiskerLeft_whiskerLeft c_se (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ c_T)) _).symm.trans ((SP.whiskerLeft c_se).trans A)
  -- (3) the prefix
  have lift := braidSlide_nest_lift P (sinkBottomPast G E_F) (𝟙 T) (c_se ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ c_T)))
    (sinkBottomPast F E_G).symm (core.trans (CastConj.whiskerRight_id_castConj _))
  rw [nestHom_id] at lift
  exact CastConj.of_both (CastConj.whiskerRight_id_castConj _) lift

end Cattrace.MonoidalBicategory
