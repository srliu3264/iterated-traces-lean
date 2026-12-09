import Cattrace.Bicategory.Monoidal.NecklaceSigma.StarExchange
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCrossBelow
import Cattrace.Bicategory.Monoidal.NecklaceSigma.StarFar
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlideTop
import Cattrace.Bicategory.Monoidal.NecklaceSigma.StarTopSrc

/-!
# The Σ-commutation library, part 16: an inert strand moved from above a Σ to between its two letters (`star_between`)
(G3 hand T1OPEN, 2026-10-31; the MIXED hexagons of the rcL_sideA leaf's `Sq/PentLPreStep1`, moves 28/33/55: the box `P` on a strand,
the crossing `b_{d•,A}` under the nest `[A, d•]`, and in general every REORDER square whose two runs differ by the orientation
"`P` across the crossing" against "the crossing past `P`".) The same Σ of a mover `f : X ⟶ X'` with a partner `g : To ⟶ To'`, spelled
with an inert strand `Wo` on the two sides of its crossing over the MOVER'S strand only: on side A the strand is the outer nest of the
cell (`tlComp₂₂ Wo σ_A`, above the mover), on side B it is a head `𝟙 Wo ⊗ₘ g` of the partner (between the mover and the partner); the two
words differ by the crossing `b_{Wo, X} ⊗ 𝟙 To` after (side A) and before (side B) the cell. This is the twin of `star_renest`
(StarRenest.lean) with the crossing of the FIRST half of the hexagon only: the flat core is `CastConj.sigma_past_cross_above'`
(SigmaPastCrossBelow.lean; the strand passes the mover) chained through the middle spelling
`heq_interchanger_inv_tensorHom_id_id_tensorHom` (SinkSlideTop.lean; the strand attached to the mover `f ⊗ₘ 𝟙 Wo`, as the core reads it,
or to the partner `𝟙 Wo ⊗ₘ g`, as the engine spells side B), with the relabelings `heq_tgt_tensorHom_id_interchanger` /
`heq_src_tensorHom_id_interchanger` of its two 1-cells. The nests are lifted as in `star_renest`: `sigma_nest_heq_inv` for the strand's
nest `[Wo]` on side A, `nestComp₂₂_castConj_nestMap₂`, `braidSlide_nest_lift` for the common prefix `P`; the assembly is heterogeneous
(`CastConj.of_heq_same`). Two readings: `star_between_hom` with the cells in the direction of `(blockInterchange _ _).hom`
(`star_renest`'s convention, `σ ≈ (interchanger _ _).inv`), and `star_between` with the cells in the direction of
`(blockInterchange _ _).inv` (the engine's `(blockInterchange _ _).symm` bricks), derived from the former by `CastConj.inv`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

open Cattrace.CastConj Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ## §1 The cells read as `(blockInterchange _ _).hom` -/

/-- **`star_between_hom`**: the Σ of the mover `f : X ⟶ X'` with the partner `g : To ⟶ To'`, with the inert strand `Wo` ABOVE the mover
on side A (the cell `tlComp₂₂ Wo σ_A`, `σ_A ≈ (interchanger f g).inv = (blockInterchange f g).hom`) and BETWEEN the mover and the partner on
side B (`σ_B ≈ (interchanger f (𝟙 Wo ⊗ₘ g)).inv = (blockInterchange f (𝟙 Wo ⊗ₘ g)).hom`); the two words differ by the crossing
`b_{Wo, X} ⊗ 𝟙 To` of the strand over the mover's strand, AFTER the cell on side A and BEFORE it on side B, under the common prefix nest `P`.
Flat core `CastConj.sigma_past_cross_above'`, side B read through the middle spelling `heq_interchanger_inv_tensorHom_id_id_tensorHom`
(`(blockInterchange f (𝟙 Wo ⊗ₘ g)).hom ≈ (blockInterchange (f ⊗ₘ 𝟙 Wo) g).hom`). -/
theorem star_between_hom (P : List B) (Wo : B) {X X' To To' : B} (f : X ⟶ X') (g : To ⟶ To')
    {Y₁ Z₁ Z₁' V₁ : B} {a₁ : Y₁ ⟶ Z₁} {b₁ : Z₁ ⟶ V₁} {a₁' : Y₁ ⟶ Z₁'} {b₁' : Z₁' ⟶ V₁} (σ_A : a₁ ≫ b₁ ≅ a₁' ≫ b₁')
    (hY₁ : Y₁ = X ⊗ To) (hV₁ : V₁ = X' ⊗ To')
    (hs₁ : HEq (a₁ ≫ b₁) ((𝟙 X ⊗ₘ g) ≫ (f ⊗ₘ 𝟙 To'))) (ht₁ : HEq (a₁' ≫ b₁') ((f ⊗ₘ 𝟙 To) ≫ (𝟙 X' ⊗ₘ g)))
    (hσ₁ : HEq σ_A.hom (interchanger f g).inv)
    {Y₂ Z₂ Z₂' V₂ : B} {a₂ : Y₂ ⟶ Z₂} {b₂ : Z₂ ⟶ V₂} {a₂' : Y₂ ⟶ Z₂'} {b₂' : Z₂' ⟶ V₂} (σ_B : a₂ ≫ b₂ ≅ a₂' ≫ b₂')
    (hY₂ : Y₂ = X ⊗ (Wo ⊗ To)) (hV₂ : V₂ = X' ⊗ (Wo ⊗ To'))
    (hs₂ : HEq (a₂ ≫ b₂) ((𝟙 X ⊗ₘ (𝟙 Wo ⊗ₘ g)) ≫ (f ⊗ₘ 𝟙 (Wo ⊗ To'))))
    (ht₂ : HEq (a₂' ≫ b₂') ((f ⊗ₘ 𝟙 (Wo ⊗ To)) ≫ (𝟙 X' ⊗ₘ (𝟙 Wo ⊗ₘ g))))
    (hσ₂ : HEq σ_B.hom (interchanger f (𝟙 Wo ⊗ₘ g)).inv)
    (c : Wo ⊗ Y₁ ⟶ Y₂) (hc : HEq c (braid Wo X ⊗ₘ 𝟙 To))
    (c' : Wo ⊗ V₁ ⟶ V₂) (hc' : HEq c' (braid Wo X' ⊗ₘ 𝟙 To')) :
    CastConj ((nestComp₂₂ P (tlComp₂₂ Wo σ_A)).hom ▷ nestHom P c') (nestHom P c ◁ (nestComp₂₂ P σ_B).hom) := by
  refine braidSlide_nest_lift P _ _ _ _ ?_
  subst hY₁ hV₁ hY₂ hV₂
  -- the objects: the strand's position relative to the mover and the partner
  have eA : Wo ⊗ (X ⊗ To) = (Wo ⊗ X) ⊗ To := (tensorObj_assoc Wo X To).symm
  have eA' : Wo ⊗ (X' ⊗ To') = (Wo ⊗ X') ⊗ To' := (tensorObj_assoc Wo X' To').symm
  have eB : X ⊗ (Wo ⊗ To) = (X ⊗ Wo) ⊗ To := (tensorObj_assoc X Wo To).symm
  have eB' : X' ⊗ (Wo ⊗ To') = (X' ⊗ Wo) ⊗ To' := (tensorObj_assoc X' Wo To').symm
  -- side A: the cell under the strand's nest `[Wo]` against the flat `blockInterchange (𝟙 Wo ⊗ f) g`
  obtain ⟨H₁, Hs₁, Ht₁⟩ := sigma_nest_heq_inv [Wo] f g rfl rfl ht₁ hs₁ hσ₁
  have hθA : HEq (tlComp₂₂ Wo σ_A).hom (blockInterchange (𝟙 Wo ⊗ₘ f) g).hom := by
    rw [blockInterchange_hom_eq_interchanger_inv]
    exact (heq_of_castConj (nestComp₂₂_castConj_nestMap₂ [Wo] σ_A)).trans H₁
  have hsA : HEq ((𝟙 Wo ⊗ₘ a₁) ≫ (𝟙 Wo ⊗ₘ b₁)) ((𝟙 (Wo ⊗ X) ⊗ₘ g) ≫ ((𝟙 Wo ⊗ₘ f) ⊗ₘ 𝟙 To')) :=
    (heq_of_eq (id_tensorHom_comp Wo a₁ b₁).symm).trans Ht₁
  have htA : HEq ((𝟙 Wo ⊗ₘ a₁') ≫ (𝟙 Wo ⊗ₘ b₁')) (((𝟙 Wo ⊗ₘ f) ⊗ₘ 𝟙 To) ≫ (𝟙 (Wo ⊗ X') ⊗ₘ g)) :=
    (heq_of_eq (id_tensorHom_comp Wo a₁' b₁').symm).trans Hs₁
  -- side B: the cell with the strand at the head of the partner, read in the middle spelling `blockInterchange (f ⊗ 𝟙 Wo) g`
  have hθB : HEq σ_B.hom (blockInterchange (f ⊗ₘ 𝟙 Wo) g).hom := by
    rw [blockInterchange_hom_eq_interchanger_inv]
    exact hσ₂.trans (heq_interchanger_inv_tensorHom_id_id_tensorHom f Wo g).symm
  have hsB : HEq (a₂ ≫ b₂) ((𝟙 (X ⊗ Wo) ⊗ₘ g) ≫ ((f ⊗ₘ 𝟙 Wo) ⊗ₘ 𝟙 To')) :=
    hs₂.trans (heq_tgt_tensorHom_id_interchanger f Wo g)
  have htB : HEq (a₂' ≫ b₂') (((f ⊗ₘ 𝟙 Wo) ⊗ₘ 𝟙 To) ≫ (𝟙 (X' ⊗ Wo) ⊗ₘ g)) :=
    ht₂.trans (heq_src_tensorHom_id_interchanger f Wo g)
  -- the flat core: the strand passes the mover
  obtain ⟨p1, q1, -⟩ := CastConj.sigma_past_cross_above' (Wo := Wo) f g
  have HT := heq_of_castConj (CastConj.sigma_past_cross_above' (Wo := Wo) f g)
  have Hs := (heq_comp_congr eA eB eB' hc hsB).trans
    ((heq_of_eq p1).trans (heq_comp_congr eA.symm eA'.symm eB'.symm hsA.symm hc'.symm))
  have Ht := (heq_comp_congr eA eB eB' hc htB).trans
    ((heq_of_eq q1.symm).trans (heq_comp_congr eA.symm eA'.symm eB'.symm htA.symm hc'.symm))
  refine CastConj.of_heq_same (eq_of_heq Hs) (eq_of_heq Ht).symm ?_
  exact (heq_whiskerLeft_congr eA eB eB' hc hsB htB hθB).trans
    (HT.trans (heq_whiskerRight_congr eA.symm eA'.symm eB'.symm hsA.symm htA.symm hθA.symm hc'.symm))

/-! ## §2 The cells read as `(blockInterchange _ _).inv` (the engine's `.symm` bricks) -/

/-- **`star_between`**: the same Σ of the mover `f : X ⟶ X'` with the partner `g : To ⟶ To'`, with the inert strand `Wo` ABOVE the mover
on side A (the cell `tlComp₂₂ Wo σ_A`, `σ_A ≈ (blockInterchange f g).inv`) and BETWEEN the mover and the partner on side B
(`σ_B ≈ (blockInterchange f (𝟙 Wo ⊗ₘ g)).inv`); the two words differ by the crossing `b_{Wo, X} ⊗ 𝟙 To` of the inert strand over the
mover's strand, AFTER the cell on side A and BEFORE it on side B, under the common prefix nest `P`. Flat core
`CastConj.sigma_past_cross_above'` read on the inverses and the middle spelling `heq_interchanger_inv_tensorHom_id_id_tensorHom`
(`star_between_hom` on `σ_A.symm`, `σ_B.symm`, flipped by `CastConj.inv`). -/
theorem star_between (P : List B) (Wo : B) {X X' To To' : B} (f : X ⟶ X') (g : To ⟶ To')
    {Y₁ Z₁ Z₁' V₁ : B} {a₁ : Y₁ ⟶ Z₁} {b₁ : Z₁ ⟶ V₁} {a₁' : Y₁ ⟶ Z₁'} {b₁' : Z₁' ⟶ V₁} (σ_A : a₁ ≫ b₁ ≅ a₁' ≫ b₁')
    (hY₁ : Y₁ = X ⊗ To) (hV₁ : V₁ = X' ⊗ To')
    (hs₁ : HEq (a₁ ≫ b₁) ((f ⊗ₘ 𝟙 To) ≫ (𝟙 X' ⊗ₘ g))) (ht₁ : HEq (a₁' ≫ b₁') ((𝟙 X ⊗ₘ g) ≫ (f ⊗ₘ 𝟙 To')))
    (hσ₁ : HEq σ_A.hom (blockInterchange f g).inv)
    {Y₂ Z₂ Z₂' V₂ : B} {a₂ : Y₂ ⟶ Z₂} {b₂ : Z₂ ⟶ V₂} {a₂' : Y₂ ⟶ Z₂'} {b₂' : Z₂' ⟶ V₂} (σ_B : a₂ ≫ b₂ ≅ a₂' ≫ b₂')
    (hY₂ : Y₂ = X ⊗ (Wo ⊗ To)) (hV₂ : V₂ = X' ⊗ (Wo ⊗ To'))
    (hs₂ : HEq (a₂ ≫ b₂) ((f ⊗ₘ 𝟙 (Wo ⊗ To)) ≫ (𝟙 X' ⊗ₘ (𝟙 Wo ⊗ₘ g))))
    (ht₂ : HEq (a₂' ≫ b₂') ((𝟙 X ⊗ₘ (𝟙 Wo ⊗ₘ g)) ≫ (f ⊗ₘ 𝟙 (Wo ⊗ To'))))
    (hσ₂ : HEq σ_B.hom (blockInterchange f (𝟙 Wo ⊗ₘ g)).inv)
    (c : Wo ⊗ Y₁ ⟶ Y₂) (hc : HEq c (braid Wo X ⊗ₘ 𝟙 To))
    (c' : Wo ⊗ V₁ ⟶ V₂) (hc' : HEq c' (braid Wo X' ⊗ₘ 𝟙 To')) :
    CastConj ((nestComp₂₂ P (tlComp₂₂ Wo σ_A)).hom ▷ nestHom P c') (nestHom P c ◁ (nestComp₂₂ P σ_B).hom) := by
  -- the inverse cells in the convention of `star_between_hom`
  have hσ₁' : HEq σ_A.symm.hom (interchanger f g).inv := by
    rw [← blockInterchange_hom_eq_interchanger_inv]
    exact Iso.heq_inv_of_heq_hom hY₁ hV₁ hs₁ ht₁ (e := σ_A) (e' := (blockInterchange f g).symm) hσ₁
  have hσ₂' : HEq σ_B.symm.hom (interchanger f (𝟙 Wo ⊗ₘ g)).inv := by
    rw [← blockInterchange_hom_eq_interchanger_inv]
    exact Iso.heq_inv_of_heq_hom hY₂ hV₂ hs₂ ht₂ (e := σ_B) (e' := (blockInterchange f (𝟙 Wo ⊗ₘ g)).symm) hσ₂
  have star := star_between_hom P Wo f g σ_A.symm hY₁ hV₁ ht₁ hs₁ hσ₁' σ_B.symm hY₂ hV₂ ht₂ hs₂ hσ₂' c hc c' hc'
  simp only [tlComp₂₂_symm, nestComp₂₂_symm, Iso.symm_hom] at star
  have star' := CastConj.inv (W := (whiskerRightIso (nestComp₂₂ P (tlComp₂₂ Wo σ_A)) (nestHom P c')).symm)
    (e := (whiskerLeftIso (nestHom P c) (nestComp₂₂ P σ_B)).symm)
    (by simpa only [Iso.symm_hom, whiskerRightIso_inv, whiskerLeftIso_inv] using star)
  simpa only [Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom] using star'

end Cattrace.MonoidalBicategory
