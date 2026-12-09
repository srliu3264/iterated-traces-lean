import Cattrace.Bicategory.Monoidal.NecklaceSigma.StarFar
import Cattrace.Bicategory.Monoidal.NecklaceSigma.BraidTransport
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma.StarRenest

/-!
# The Σ-commutation library, part 17: a sink's pair passing a box's block (`star_sink_block`)
(G4 Σ hand, 2026-10-31; the PERMUTED heads 6 of J1's S5 `Lcj1w8Step25`/`Lcj1w7Step28`.) The Σ of a sink `F : y₁ ⊗ y₂ ⟶ 𝟙` with a box `N`
on a strand `v`, spelled on the two sides of the crossing of the sink's pair with the block `u ⊗ v` of the box, an inert strand `w` passing
along: on side A the pair sits ABOVE the block under `w` (the engine's `tlComp₂₂ w (sinkBottomPast F (𝟙 u ⊗ₘ N)).symm`, the sink first)
and `w` then passes under the block (`b_{w, u⊗v} ⊙ a`); on side B the pair has jumped under `u` and `v` (two `jumpUnderStrand` letters),
`w` has crossed under the block with the pair as the rest (`slideUnderT`'s crossing) and the cell is `tlComp₂₂ u (blockInterchange N
((𝟙 w ⊗ₘ F) ≫ runit w))` (the box first, the sink in the `ed` form under `w`). Flat core: `sigma_past_cross_bundles (𝟙 w ⊗ₘ F) (𝟙 u ⊗ₘ N)`
inverted — the bundle `w ⊗ (y₁ ⊗ y₂)` crosses the block `u ⊗ v`; the three engine crossings are that braid by the two hexagons
(`isCast_hexSVar₁`, `isCast_hexRVar₁`) in Gray form, the sink's `runit` by the cocycle `blockInterchange_comp_right_castConj`; the nests
by `sigma_nest_heq`/`sigma_nest_heq_inv` on one strand and the rows of SinkSlide; assembled heterogeneously (`CastConj.of_heq_same`) and
lifted by `braidSlide_nest_lift`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

open Cattrace.CastConj Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- `HEq` congruence of the braid in its first argument. -/
theorem heq_braid_congr_fst {a a' : B} (h : a = a') (b : B) : HEq (braid a b) (braid a' b) := by subst h; rfl

/-- The three engine crossings of the configuration — the pair under `u`, the pair under `v` (both under `w`), then `w` under the block with
the pair as the rest — are the braid of the bundle `w ⊗ (y₁ ⊗ y₂)` with the block `u ⊗ v`, up to the casts of the hexagons. -/
theorem heq_pairJumps_strandSlide_braid (w u v y₁ y₂ : B) :
    HEq ((𝟙 w ⊗ₘ ((((assocInv y₁ y₂ (u ⊗ v) ≫ assocInv (y₁ ⊗ y₂) u v) ≫ (braid (y₁ ⊗ y₂) u ⊗ₘ 𝟙 v)) ≫
          (assoc u (y₁ ⊗ y₂) v ≫ (𝟙 u ⊗ₘ assoc y₁ y₂ v))))) ≫
        ((𝟙 w ⊗ₘ (𝟙 u ⊗ₘ (assocInv y₁ y₂ v ≫ braid (y₁ ⊗ y₂) v))) ≫
          ((((𝟙 w ⊗ₘ assocInv u v (y₁ ⊗ y₂)) ≫ assocInv w (u ⊗ v) (y₁ ⊗ y₂)) ≫ (braid w (u ⊗ v) ⊗ₘ 𝟙 (y₁ ⊗ y₂))) ≫
            (assoc (u ⊗ v) w (y₁ ⊗ y₂) ≫ assoc u v (w ⊗ (y₁ ⊗ y₂))))))
      (braid (w ⊗ (y₁ ⊗ y₂)) (u ⊗ v)) := by
  refine (heq_of_eq_conj (by simp only [tensorObj_assoc]) (by simp only [tensorObj_assoc]) ?_).symm
  rw [(isCast_hexSVar₁ w (y₁ ⊗ y₂) (u ⊗ v)).choose, (isCast_hexRVar₁ (y₁ ⊗ y₂) u v).choose]
  simp only [assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, id_tensorHom_comp, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc]

/-- **`star_sink_block`**: the κ-square of a sink `F : y₁ ⊗ y₂ ⟶ 𝟙` moved past a box `N` on the strand `v` of the block `u ⊗ v`, on the
two sides of the crossing of the sink's pair and of the inert strand `w` with the block, under the common prefix `P`. Side A: the pair
above the block under `w`, the sink first (`tlComp₂₂ w (sinkBottomPast F (𝟙 u ⊗ₘ N)).symm`), then `w` under the block (`b_{w,u⊗v} ⊙ a`).
Side B: the pair under `u` and `v` (two jump letters under `w`), `w` under the block with the pair as the rest (`slideUnderT`'s crossing),
then the cell with the box first and the sink in the `ed` form under `w` (`tlComp₂₂ u (blockInterchange N ((𝟙 w ⊗ₘ F) ≫ runit w))`).
`sigma_past_cross_bundles (𝟙 w ⊗ₘ F) (𝟙 u ⊗ₘ N)` inverted, the two hexagons for the crossings, the cocycle for the sink's `runit`, the rows
of SinkSlide and the one-strand nests. -/
theorem star_sink_block (P : List B) (w u v : B) {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (N : v ⟶ v) :
    CastConj ((nestComp₂₂ P (tlComp₂₂ w (sinkBottomPast F (𝟙 u ⊗ₘ N)).symm)).hom ▷ nestHom P (braid w (u ⊗ v) ≫ assoc u v w))
      ((nestHom P (𝟙 w ⊗ₘ ((((assocInv y₁ y₂ (u ⊗ v) ≫ assocInv (y₁ ⊗ y₂) u v) ≫ (braid (y₁ ⊗ y₂) u ⊗ₘ 𝟙 v)) ≫
          (assoc u (y₁ ⊗ y₂) v ≫ (𝟙 u ⊗ₘ assoc y₁ y₂ v))))) ≫
        (nestHom P (𝟙 w ⊗ₘ (𝟙 u ⊗ₘ (assocInv y₁ y₂ v ≫ braid (y₁ ⊗ y₂) v))) ≫
          nestHom P ((((𝟙 w ⊗ₘ assocInv u v (y₁ ⊗ y₂)) ≫ assocInv w (u ⊗ v) (y₁ ⊗ y₂)) ≫ (braid w (u ⊗ v) ⊗ₘ 𝟙 (y₁ ⊗ y₂))) ≫
            (assoc (u ⊗ v) w (y₁ ⊗ y₂) ≫ assoc u v (w ⊗ (y₁ ⊗ y₂)))))) ◁
        (nestComp₂₂ P (tlComp₂₂ u (blockInterchange N ((𝟙 w ⊗ₘ F) ≫ runit w)))).hom) := by
  rw [← nestHom_comp P (𝟙 w ⊗ₘ (𝟙 u ⊗ₘ _)) _, ← nestHom_comp P (𝟙 w ⊗ₘ _) (_ ≫ _)]
  refine braidSlide_nest_lift P _ _ _ _ ?_
  -- objects
  have eA : w ⊗ (y₁ ⊗ (y₂ ⊗ (u ⊗ v))) = (w ⊗ (y₁ ⊗ y₂)) ⊗ (u ⊗ v) := by simp only [tensorObj_assoc]
  have eA' : w ⊗ (u ⊗ v) = (w ⊗ unitObj B) ⊗ (u ⊗ v) := by rw [tensorObj_unit]
  have eB : u ⊗ (v ⊗ (w ⊗ (y₁ ⊗ y₂))) = (u ⊗ v) ⊗ (w ⊗ (y₁ ⊗ y₂)) := (tensorObj_assoc u v _).symm
  have eB' : u ⊗ (v ⊗ w) = (u ⊗ v) ⊗ (w ⊗ unitObj B) := by rw [tensorObj_unit, tensorObj_assoc]
  -- side A: the nested cell against the flat interchanger `(interchanger (𝟙 w ⊗ F) (𝟙 u ⊗ N)).hom`
  obtain ⟨HA, HAs, HAt⟩ := sigma_nest_heq [w] F (𝟙 u ⊗ₘ N) (tensorObj_assoc y₁ y₂ (u ⊗ v)).symm (unit_tensorObj (u ⊗ v)).symm
    (heq_sink_src F (𝟙 u ⊗ₘ N)).symm (heq_sink_tgt F (𝟙 u ⊗ₘ N)).symm (heq_sinkBottomPast_inv F (𝟙 u ⊗ₘ N))
  have hθA : HEq (tlComp₂₂ w (sinkBottomPast F (𝟙 u ⊗ₘ N)).symm).hom (interchanger (𝟙 w ⊗ₘ F) (𝟙 u ⊗ₘ N)).hom :=
    (heq_of_castConj (nestComp₂₂_castConj_nestMap₂ [w] (sinkBottomPast F (𝟙 u ⊗ₘ N)).symm)).trans HA
  have hsA : HEq ((𝟙 w ⊗ₘ (assocInv y₁ y₂ (u ⊗ v) ≫ (F ⊗ₘ 𝟙 (u ⊗ v)) ≫ lunit (u ⊗ v))) ≫ (𝟙 w ⊗ₘ (𝟙 u ⊗ₘ N)))
      (((𝟙 w ⊗ₘ F) ⊗ₘ 𝟙 (u ⊗ v)) ≫ (𝟙 (w ⊗ unitObj B) ⊗ₘ (𝟙 u ⊗ₘ N))) :=
    (heq_of_eq (id_tensorHom_comp w _ _).symm).trans HAs
  have htA : HEq ((𝟙 w ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (𝟙 u ⊗ₘ N)))) ≫ (𝟙 w ⊗ₘ (assocInv y₁ y₂ (u ⊗ v) ≫ (F ⊗ₘ 𝟙 (u ⊗ v)) ≫ lunit (u ⊗ v))))
      ((𝟙 (w ⊗ (y₁ ⊗ y₂)) ⊗ₘ (𝟙 u ⊗ₘ N)) ≫ ((𝟙 w ⊗ₘ F) ⊗ₘ 𝟙 (u ⊗ v))) :=
    (heq_of_eq (id_tensorHom_comp w _ _).symm).trans HAt
  -- side B: the nested cell against the flat `blockInterchange (𝟙 u ⊗ N) ((𝟙 w ⊗ F) ≫ runit w)`
  obtain ⟨HB, HBs, HBt⟩ := sigma_nest_heq_inv [u] N ((𝟙 w ⊗ₘ F) ≫ runit w) (P := v ⊗ (w ⊗ (y₁ ⊗ y₂))) (Q := v ⊗ w) rfl rfl
    (θ := (blockInterchange N ((𝟙 w ⊗ₘ F) ≫ runit w)).hom) HEq.rfl HEq.rfl (by rw [blockInterchange_hom_eq_interchanger_inv])
  have hθB : HEq (tlComp₂₂ u (blockInterchange N ((𝟙 w ⊗ₘ F) ≫ runit w))).hom
      (blockInterchange (𝟙 u ⊗ₘ N) ((𝟙 w ⊗ₘ F) ≫ runit w)).hom := by
    rw [blockInterchange_hom_eq_interchanger_inv]
    exact (heq_of_castConj (nestComp₂₂_castConj_nestMap₂ [u] (blockInterchange N ((𝟙 w ⊗ₘ F) ≫ runit w)))).trans HB
  have hsB : HEq ((𝟙 u ⊗ₘ (𝟙 v ⊗ₘ ((𝟙 w ⊗ₘ F) ≫ runit w))) ≫ (𝟙 u ⊗ₘ (N ⊗ₘ 𝟙 w)))
      ((𝟙 (u ⊗ v) ⊗ₘ ((𝟙 w ⊗ₘ F) ≫ runit w)) ≫ ((𝟙 u ⊗ₘ N) ⊗ₘ 𝟙 w)) :=
    (heq_of_eq (id_tensorHom_comp u _ _).symm).trans HBt
  have htB : HEq ((𝟙 u ⊗ₘ (N ⊗ₘ 𝟙 (w ⊗ (y₁ ⊗ y₂)))) ≫ (𝟙 u ⊗ₘ (𝟙 v ⊗ₘ ((𝟙 w ⊗ₘ F) ≫ runit w))))
      (((𝟙 u ⊗ₘ N) ⊗ₘ 𝟙 (w ⊗ (y₁ ⊗ y₂))) ≫ (𝟙 (u ⊗ v) ⊗ₘ ((𝟙 w ⊗ₘ F) ≫ runit w))) :=
    (heq_of_eq (id_tensorHom_comp u _ _).symm).trans HBs
  -- the sink's `runit` off the partner: the cocycle, `Σ_{E, runit w}` a cast
  have coc := blockInterchange_comp_right_castConj (𝟙 u ⊗ₘ N) (𝟙 w ⊗ₘ F) (runit w)
  have hB0 : CastConj ((blockInterchange (𝟙 u ⊗ₘ N) (𝟙 w ⊗ₘ F)).hom ▷ (𝟙 (u ⊗ v) ⊗ₘ runit w))
      (blockInterchange (𝟙 u ⊗ₘ N) ((𝟙 w ⊗ₘ F) ≫ runit w)).hom :=
    (CastConj.of_cast_comp (Category.assoc _ _ _) (IsCast.comp (IsCast.whiskerLeft _ (isCast_blockInterchange_runit_snd _ w))
      (IsCastIso.associator _ _ _).inv) coc.symm).symm
  have hB0' := hB0
  obtain ⟨pB, qB, -⟩ := hB0'
  have hru : ∀ {Z : B} (k : Z ⟶ (u ⊗ v) ⊗ (w ⊗ unitObj B)), HEq (k ≫ (𝟙 (u ⊗ v) ⊗ₘ runit w)) k := fun k => by
    rw [runit_eqToHom, id_tensorHom_eqToHom]; exact comp_eqToHom_heq _ _
  have hr : HEq ((blockInterchange (𝟙 u ⊗ₘ N) (𝟙 w ⊗ₘ F)).hom ▷ (𝟙 (u ⊗ v) ⊗ₘ runit w))
      (blockInterchange (𝟙 u ⊗ₘ N) (𝟙 w ⊗ₘ F)).hom := by
    rw [runit_eqToHom, id_tensorHom_eqToHom]; exact heq_whiskerRight_eqToHom _ _
  have hθB₀ : HEq (blockInterchange (𝟙 u ⊗ₘ N) ((𝟙 w ⊗ₘ F) ≫ runit w)).hom (blockInterchange (𝟙 u ⊗ₘ N) (𝟙 w ⊗ₘ F)).hom :=
    (heq_of_castConj hB0).trans hr
  have hsB₀ := (heq_of_eq pB).trans (hru _)
  have htB₀ := (heq_of_eq qB.symm).trans (hru _)
  -- the crossings
  have hc := heq_pairJumps_strandSlide_braid w u v y₁ y₂
  have hXw : HEq (braid (w ⊗ unitObj B) (u ⊗ v)) (braid w (u ⊗ v) ≫ assoc u v w) :=
    (heq_braid_congr_fst (tensorObj_unit w) (u ⊗ v)).trans (by rw [assoc_eqToHom]; exact (comp_eqToHom_heq _ _).symm)
  -- the flat core: the bundle `w ⊗ pair` past the block, inverted to the sink-first orientation
  have bun := CastConj.sigma_past_cross_bundles (𝟙 w ⊗ₘ F) (𝟙 u ⊗ₘ N)
  have TFC := CastConj.inv (W := whiskerRightIso (blockInterchange (𝟙 w ⊗ₘ F) (𝟙 u ⊗ₘ N)) (braid (w ⊗ unitObj B) (u ⊗ v)))
    (e := whiskerLeftIso (braid (w ⊗ (y₁ ⊗ y₂)) (u ⊗ v)) (blockInterchange (𝟙 u ⊗ₘ N) (𝟙 w ⊗ₘ F)).symm)
    (by simpa only [whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom] using bun)
  simp only [whiskerRightIso_inv, whiskerLeftIso_inv, Iso.symm_inv, blockInterchange_inv_eq_interchanger_hom] at TFC
  have TFC' := TFC
  obtain ⟨pT, qT, -⟩ := TFC'
  have HT := heq_of_castConj TFC
  -- assembly
  have Hs := (heq_comp_congr eA eB eB' hc (hsB.trans hsB₀)).trans
    ((heq_of_eq pT).trans (heq_comp_congr eA.symm eA'.symm eB'.symm hsA.symm hXw))
  have Ht := (heq_comp_congr eA eB eB' hc (htB.trans htB₀)).trans
    ((heq_of_eq qT.symm).trans (heq_comp_congr eA.symm eA'.symm eB'.symm htA.symm hXw))
  refine CastConj.of_heq_same (eq_of_heq Hs) (eq_of_heq Ht).symm ?_
  exact (heq_whiskerLeft_congr eA eB eB' hc (hsB.trans hsB₀) (htB.trans htB₀) (hθB.trans hθB₀)).trans
    (HT.trans (heq_whiskerRight_congr eA.symm eA'.symm eB'.symm hsA.symm htA.symm hθA.symm hXw))

end Cattrace.MonoidalBicategory
