import Cattrace.Bicategory.Monoidal.NecklaceSigma.StarExchange
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCrossBelow
import Cattrace.Bicategory.Monoidal.NecklaceSigma.StarFar
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlideTop

/-!
# The Σ-commutation library, part 15: the re-nesting of a Σ past an inert bundle (`star_renest`)
(G4 Σ hand, 2026-10-31; G3 hand K5B's FACE_REQUEST (iii) for lcgRemA's `Lcj1CStep16`/`PentLnAStep11` heads 6.) The same Σ of a mover `f`
(under its nest `preM`) with a partner `g`, spelled with an inert bundle `Wo = nestObj preW 𝟙` on the two sides of its crossing over the
whole block: on side A the bundle is the outer nest `preW` of the cell (above the mover's nest), on side B it is a tail `g ⊗ₘ 𝟙 Wo` of the
partner (below everything); the two words differ by the bundle's crossing `b_{Wo, nestObj preM (X ⊗ To)}` after (side A) and before (side B)
the cell. Flat core `renest_core`: `sigma_past_cross_above'` (the bundle passes the mover: `b_{Wo,Zo}`) chained through the middle
spelling (`heq_interchanger_inv_tensorHom_id_id_tensorHom`, the bundle attached to the mover or to the partner) with
`sigma_past_cross_below'` (the bundle passes the partner: `b_{Wo,To}`), the crossing being the hexagon's two halves. The nests are lifted
as in `star_exchange`: `sigma_nest_heq_inv` for the mover's nest, `heq_nest_letter` for the bundle's nest, `nestComp₂₂_castConj_nestMap₂`,
`braidSlide_nest_lift` for the common prefix `P`; the assembly is heterogeneous (`CastConj.of_heq_same`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

open Cattrace.CastConj Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ## §1 The flat core -/

/-- **The flat core of the re-nesting**: the interchanger of `𝟙 Wo ⊗ F` with `g` followed by the two halves of the hexagon
`b_{Wo, Zo' ⊗ To'}` (`b_{Wo,Zo'} ⊗ 𝟙`, `a`, `𝟙 ⊗ b_{Wo,To'}`) is conjugate to the two halves of `b_{Wo, Zo ⊗ To}` followed by the interchanger
of `F` with `g ⊗ 𝟙 Wo`: `sigma_past_cross_above'`, the middle spelling, `sigma_past_cross_below'`. -/
theorem renest_core {Zo Zo' Wo To To' : B} (F : Zo ⟶ Zo') (g : To ⟶ To') :
    CastConj ((blockInterchange (𝟙 Wo ⊗ₘ F) g).hom ▷
        ((braid Wo Zo' ⊗ₘ 𝟙 To') ≫ (assoc Zo' Wo To' ≫ (𝟙 Zo' ⊗ₘ braid Wo To'))))
      (((braid Wo Zo ⊗ₘ 𝟙 To) ≫ (assoc Zo Wo To ≫ (𝟙 Zo ⊗ₘ braid Wo To))) ◁ (blockInterchange F (g ⊗ₘ 𝟙 Wo)).hom) := by
  have h1 := CastConj.sigma_past_cross_above' (Wo := Wo) F g
  have h3 := CastConj.sigma_past_cross_below' (Wo := Wo) F g
  obtain ⟨p1, q1, -⟩ := h1
  obtain ⟨p3, q3, -⟩ := h3
  have h1 := CastConj.sigma_past_cross_above' (Wo := Wo) F g
  have h3 := CastConj.sigma_past_cross_below' (Wo := Wo) F g
  -- the middle spelling: the bundle attached to the mover or to the partner
  have hM : HEq (blockInterchange F (𝟙 Wo ⊗ₘ g)).hom (blockInterchange (F ⊗ₘ 𝟙 Wo) g).hom := by
    rw [blockInterchange_hom_eq_interchanger_inv, blockInterchange_hom_eq_interchanger_inv]
    exact (heq_interchanger_inv_tensorHom_id_id_tensorHom F Wo g).symm
  have hMs := heq_tgt_tensorHom_id_interchanger F Wo g
  have hMt := heq_src_tensorHom_id_interchanger F Wo g
  have eX : Zo ⊗ (Wo ⊗ To) = (Zo ⊗ Wo) ⊗ To := (tensorObj_assoc Zo Wo To).symm
  have eY : Zo' ⊗ (Wo ⊗ To') = (Zo' ⊗ Wo) ⊗ To' := (tensorObj_assoc Zo' Wo To').symm
  have hv : HEq (𝟙 Zo' ⊗ₘ braid Wo To') (assoc Zo' Wo To' ≫ (𝟙 Zo' ⊗ₘ braid Wo To')) := by
    rw [assoc_eqToHom]; exact (eqToHom_comp_heq _ _).symm
  -- the 2-cells
  have S1 := (heq_of_castConj (CastConj.whiskerLeft_whiskerLeft (braid Wo Zo ⊗ₘ 𝟙 To)
    (assoc Zo Wo To ≫ (𝟙 Zo ⊗ₘ braid Wo To)) (blockInterchange F (g ⊗ₘ 𝟙 Wo)).hom)).symm
  have S2 := (heq_of_castConj (CastConj.whiskerLeft_whiskerLeft (assoc Zo Wo To) (𝟙 Zo ⊗ₘ braid Wo To)
    (blockInterchange F (g ⊗ₘ 𝟙 Wo)).hom)).symm
  have S3 := heq_of_castConj h3
  have S4 : HEq (assoc Zo Wo To ◁ ((blockInterchange F (𝟙 Wo ⊗ₘ g)).hom ▷ (𝟙 Zo' ⊗ₘ braid Wo To')))
      ((blockInterchange F (𝟙 Wo ⊗ₘ g)).hom ▷ (𝟙 Zo' ⊗ₘ braid Wo To')) := by
    rw [assoc_eqToHom]; exact heq_eqToHom_whiskerLeft _ _
  have S5 := heq_whiskerRight_congr eX eY rfl hMs hMt hM hv
  have S6 := (heq_of_castConj (CastConj.whiskerLeft_whiskerRight (braid Wo Zo ⊗ₘ 𝟙 To) (blockInterchange (F ⊗ₘ 𝟙 Wo) g).hom
    (assoc Zo' Wo To' ≫ (𝟙 Zo' ⊗ₘ braid Wo To')))).symm
  have S7 := heq_whiskerRight_congr rfl rfl rfl (heq_of_eq p1) (heq_of_eq q1.symm) (heq_of_castConj h1)
    (HEq.refl (assoc Zo' Wo To' ≫ (𝟙 Zo' ⊗ₘ braid Wo To')))
  have S8 := heq_of_castConj (CastConj.whiskerRight_whiskerRight (blockInterchange (𝟙 Wo ⊗ₘ F) g).hom (braid Wo Zo' ⊗ₘ 𝟙 To')
    (assoc Zo' Wo To' ≫ (𝟙 Zo' ⊗ₘ braid Wo To')))
  -- the 1-cells
  have T3s : HEq ((assoc Zo Wo To ≫ (𝟙 Zo ⊗ₘ braid Wo To)) ≫ ((𝟙 Zo ⊗ₘ (g ⊗ₘ 𝟙 Wo)) ≫ (F ⊗ₘ 𝟙 (To' ⊗ Wo))))
      ((((𝟙 (Zo ⊗ Wo) ⊗ₘ g) ≫ ((F ⊗ₘ 𝟙 Wo) ⊗ₘ 𝟙 To'))) ≫ (assoc Zo' Wo To' ≫ (𝟙 Zo' ⊗ₘ braid Wo To'))) := by
    rw [Category.assoc, p3, assoc_eqToHom]
    exact (eqToHom_comp_heq _ _).trans (heq_comp_congr eX eY rfl hMs hv)
  have T3t : HEq ((assoc Zo Wo To ≫ (𝟙 Zo ⊗ₘ braid Wo To)) ≫ ((F ⊗ₘ 𝟙 (To ⊗ Wo)) ≫ (𝟙 Zo' ⊗ₘ (g ⊗ₘ 𝟙 Wo))))
      ((((F ⊗ₘ 𝟙 Wo) ⊗ₘ 𝟙 To) ≫ (𝟙 (Zo' ⊗ Wo) ⊗ₘ g)) ≫ (assoc Zo' Wo To' ≫ (𝟙 Zo' ⊗ₘ braid Wo To'))) := by
    rw [Category.assoc, ← q3, assoc_eqToHom]
    exact (eqToHom_comp_heq _ _).trans (heq_comp_congr eX eY rfl hMt hv)
  have Hs : HEq (((braid Wo Zo ⊗ₘ 𝟙 To) ≫ (assoc Zo Wo To ≫ (𝟙 Zo ⊗ₘ braid Wo To))) ≫
        ((𝟙 Zo ⊗ₘ (g ⊗ₘ 𝟙 Wo)) ≫ (F ⊗ₘ 𝟙 (To' ⊗ Wo))))
      (((𝟙 (Wo ⊗ Zo) ⊗ₘ g) ≫ ((𝟙 Wo ⊗ₘ F) ⊗ₘ 𝟙 To')) ≫
        ((braid Wo Zo' ⊗ₘ 𝟙 To') ≫ (assoc Zo' Wo To' ≫ (𝟙 Zo' ⊗ₘ braid Wo To')))) := by
    rw [Category.assoc]
    refine (heq_comp_congr rfl rfl rfl (HEq.refl (braid Wo Zo ⊗ₘ 𝟙 To)) T3s).trans ?_
    rw [← Category.assoc, p1, Category.assoc]
  have Ht : HEq (((braid Wo Zo ⊗ₘ 𝟙 To) ≫ (assoc Zo Wo To ≫ (𝟙 Zo ⊗ₘ braid Wo To))) ≫
        ((F ⊗ₘ 𝟙 (To ⊗ Wo)) ≫ (𝟙 Zo' ⊗ₘ (g ⊗ₘ 𝟙 Wo))))
      ((((𝟙 Wo ⊗ₘ F) ⊗ₘ 𝟙 To) ≫ (𝟙 (Wo ⊗ Zo') ⊗ₘ g)) ≫
        ((braid Wo Zo' ⊗ₘ 𝟙 To') ≫ (assoc Zo' Wo To' ≫ (𝟙 Zo' ⊗ₘ braid Wo To')))) := by
    rw [Category.assoc]
    refine (heq_comp_congr rfl rfl rfl (HEq.refl (braid Wo Zo ⊗ₘ 𝟙 To)) T3t).trans ?_
    rw [← Category.assoc, ← q1, Category.assoc]
  refine CastConj.of_heq_same (eq_of_heq Hs) (eq_of_heq Ht).symm ?_
  have hα : ∀ {Y : B} (k : Zo ⊗ (Wo ⊗ To) ⟶ Y), HEq (assoc Zo Wo To ≫ k) k := fun k => by
    rw [assoc_eqToHom]; exact eqToHom_comp_heq _ _
  have L2 := heq_whiskerLeft_congr rfl rfl rfl (HEq.refl (braid Wo Zo ⊗ₘ 𝟙 To)) (heq_of_eq (Category.assoc _ _ _))
    (heq_of_eq (Category.assoc _ _ _)) S2
  have L3 := heq_whiskerLeft_congr rfl rfl rfl (HEq.refl (braid Wo Zo ⊗ₘ 𝟙 To))
    (heq_comp_congr rfl rfl rfl (HEq.refl (assoc Zo Wo To)) (heq_of_eq p3))
    (heq_comp_congr rfl rfl rfl (HEq.refl (assoc Zo Wo To)) (heq_of_eq q3.symm))
    (heq_whiskerLeft_congr rfl rfl rfl (HEq.refl (assoc Zo Wo To)) (heq_of_eq p3) (heq_of_eq q3.symm) S3)
  have L45 := heq_whiskerLeft_congr rfl rfl rfl (HEq.refl (braid Wo Zo ⊗ₘ 𝟙 To))
    ((hα _).trans (heq_comp_congr eX eY rfl hMs hv)) ((hα _).trans (heq_comp_congr eX eY rfl hMt hv)) (S4.trans S5)
  exact S1.trans (L2.trans (L3.trans (L45.trans (S6.trans (S7.trans S8)))))

/-! ## §2 Nest rows -/

/-- A nest distributes over composition: `nestHom P (a ≫ b) = nestHom P a ≫ nestHom P b` (`id_tensorHom_comp` strand by strand). -/
theorem nestHom_comp (P : List B) {X Y Z : B} (a : X ⟶ Y) (b : Y ⟶ Z) : nestHom P (a ≫ b) = nestHom P a ≫ nestHom P b := by
  induction P with
  | nil => rfl
  | cons x xs ih => simp only [nestHom, ih, id_tensorHom_comp]

/-- `HEq` congruence of `nestMap₂`. -/
theorem heq_nestMap₂_congr (P : List B) {Y Y' Y₀ Y₀' : B} (hY : Y = Y₀) (hY' : Y' = Y₀') {s t : Y ⟶ Y'} {s₀ t₀ : Y₀ ⟶ Y₀'}
    (hs : HEq s s₀) (ht : HEq t t₀) {θ : s ⟶ t} {θ₀ : s₀ ⟶ t₀} (h : HEq θ θ₀) : HEq (nestMap₂ P θ) (nestMap₂ P θ₀) := by
  subst hY hY'; cases eq_of_heq hs; cases eq_of_heq ht; cases eq_of_heq h; rfl

/-- `HEq` congruence of `nestHom`. -/
theorem heq_nestHom_congr (P : List B) {Y Y' Y₀ Y₀' : B} (hY : Y = Y₀) (hY' : Y' = Y₀') {k : Y ⟶ Y'} {k₀ : Y₀ ⟶ Y₀'}
    (h : HEq k k₀) : HEq (nestHom P k) (nestHom P k₀) := by
  subst hY hY'; cases eq_of_heq h; rfl

/-- `HEq` congruence of the braid in its second argument. -/
theorem heq_braid_congr (a : B) {b b' : B} (h : b = b') : HEq (braid a b) (braid a b') := by subst h; rfl

/-- The hexagon as a heterogeneous equality: `b_{Wo, Zo ⊗ To} ≈ (b_{Wo,Zo} ⊗ 𝟙) ⊙ a ⊙ (𝟙 ⊗ b_{Wo,To})` (`isCast_hexRVar₁`). -/
theorem heq_braid_hexagon (Wo Zo To : B) :
    HEq (braid Wo (Zo ⊗ To)) ((braid Wo Zo ⊗ₘ 𝟙 To) ≫ (assoc Zo Wo To ≫ (𝟙 Zo ⊗ₘ braid Wo To))) := by
  have h : HEq ((braid Wo Zo ⊗ₘ 𝟙 To) ≫ (assoc Zo Wo To ≫ (𝟙 Zo ⊗ₘ braid Wo To))) (braid Wo (Zo ⊗ To)) :=
    heq_of_eq_conj (tensorObj_assoc Wo Zo To) (tensorObj_assoc Zo To Wo).symm (by
      rw [(isCast_hexRVar₁ Wo Zo To).choose, assocInv_eqToHom, assocInv_eqToHom]
      simp only [Category.assoc])
  exact h.symm

/-! ## §3 The lifted statement -/

/-- **`star_renest`** (K5B's FACE_REQUEST (iii)): the same Σ of the mover `f` (under its nest `preM`) with the partner `g`, with the inert
bundle `preW` as the OUTER nest on side A (`σ_A`, rows against `interchanger f g`) and as a tail `g ⊗ₘ 𝟙 (nestObj preW 𝟙)` of the partner
on side B (`σ_B`); `c`, `c'` the bundle's crossings over `nestObj preM (X ⊗ To)` resp. `(X' ⊗ To')`, in any spelling heterogeneously
equal to the flat braids. The A-side cell followed by `c'` is conjugate to `c` followed by the B-side cell, under the common prefix `P`:
`renest_core` on `nestHom preM f` and `g`, the nests by `sigma_nest_heq_inv`, `heq_nest_letter`, `nestComp₂₂_castConj_nestMap₂`. -/
theorem star_renest (P preW preM : List B) {X X' To To' : B} (f : X ⟶ X') (g : To ⟶ To')
    {Y₁ Z₁ Z₁' V₁ : B} {a₁ : Y₁ ⟶ Z₁} {b₁ : Z₁ ⟶ V₁} {a₁' : Y₁ ⟶ Z₁'} {b₁' : Z₁' ⟶ V₁} (σ_A : a₁ ≫ b₁ ≅ a₁' ≫ b₁')
    (hY₁ : Y₁ = X ⊗ To) (hV₁ : V₁ = X' ⊗ To')
    (hs₁ : HEq (a₁ ≫ b₁) ((𝟙 X ⊗ₘ g) ≫ (f ⊗ₘ 𝟙 To'))) (ht₁ : HEq (a₁' ≫ b₁') ((f ⊗ₘ 𝟙 To) ≫ (𝟙 X' ⊗ₘ g)))
    (hσ₁ : HEq σ_A.hom (interchanger f g).inv)
    {Y₂ Z₂ Z₂' V₂ : B} {a₂ : Y₂ ⟶ Z₂} {b₂ : Z₂ ⟶ V₂} {a₂' : Y₂ ⟶ Z₂'} {b₂' : Z₂' ⟶ V₂} (σ_B : a₂ ≫ b₂ ≅ a₂' ≫ b₂')
    (hY₂ : Y₂ = X ⊗ (To ⊗ nestObj preW (unitObj B))) (hV₂ : V₂ = X' ⊗ (To' ⊗ nestObj preW (unitObj B)))
    (hs₂ : HEq (a₂ ≫ b₂) ((𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 (nestObj preW (unitObj B)))) ≫ (f ⊗ₘ 𝟙 (To' ⊗ nestObj preW (unitObj B)))))
    (ht₂ : HEq (a₂' ≫ b₂') ((f ⊗ₘ 𝟙 (To ⊗ nestObj preW (unitObj B))) ≫ (𝟙 X' ⊗ₘ (g ⊗ₘ 𝟙 (nestObj preW (unitObj B))))))
    (hσ₂ : HEq σ_B.hom (interchanger f (g ⊗ₘ 𝟙 (nestObj preW (unitObj B)))).inv)
    (c : nestObj preW (nestObj preM Y₁) ⟶ nestObj preM Y₂)
    (hc : HEq c (braid (nestObj preW (unitObj B)) (nestObj preM (X ⊗ To))))
    (c' : nestObj preW (nestObj preM V₁) ⟶ nestObj preM V₂)
    (hc' : HEq c' (braid (nestObj preW (unitObj B)) (nestObj preM (X' ⊗ To')))) :
    CastConj ((nestComp₂₂ P (nestComp₂₂ preW (nestComp₂₂ preM σ_A))).hom ▷ nestHom P c')
      (nestHom P c ◁ (nestComp₂₂ P (nestComp₂₂ preM σ_B)).hom) := by
  refine braidSlide_nest_lift P _ _ _ _ ?_
  subst hY₁ hV₁ hY₂ hV₂
  -- the flat data
  obtain ⟨H₂, Hs₂, Ht₂⟩ := sigma_nest_heq_inv preM f (g ⊗ₘ 𝟙 (nestObj preW (unitObj B))) rfl rfl ht₂ hs₂ hσ₂
  obtain ⟨H₁, Hs₁, Ht₁⟩ := sigma_nest_heq_inv preM f g rfl rfl ht₁ hs₁ hσ₁
  have eM : nestObj preM (X ⊗ To) = nestObj preM X ⊗ To := (nestObj_tensor preM X To).symm
  have eM' : nestObj preM (X' ⊗ To') = nestObj preM X' ⊗ To' := (nestObj_tensor preM X' To').symm
  have eZ : nestObj preW (nestObj preM X) = nestObj preW (unitObj B) ⊗ nestObj preM X := (nestObj_unit_tensor preW _).symm
  have eZ' : nestObj preW (nestObj preM X') = nestObj preW (unitObj B) ⊗ nestObj preM X' := (nestObj_unit_tensor preW _).symm
  have eA : nestObj preW (nestObj preM (X ⊗ To)) = (nestObj preW (unitObj B) ⊗ nestObj preM X) ⊗ To := by
    rw [← nestObj_unit_tensor preW, eM, tensorObj_assoc]
  have eA' : nestObj preW (nestObj preM (X' ⊗ To')) = (nestObj preW (unitObj B) ⊗ nestObj preM X') ⊗ To' := by
    rw [← nestObj_unit_tensor preW, eM', tensorObj_assoc]
  have eB : nestObj preM (X ⊗ (To ⊗ nestObj preW (unitObj B))) = nestObj preM X ⊗ (To ⊗ nestObj preW (unitObj B)) :=
    (nestObj_tensor preM _ _).symm
  have eB' : nestObj preM (X' ⊗ (To' ⊗ nestObj preW (unitObj B))) = nestObj preM X' ⊗ (To' ⊗ nestObj preW (unitObj B)) :=
    (nestObj_tensor preM _ _).symm
  have eZT : ∀ T : B, nestObj preW (nestObj preM X) ⊗ T = (nestObj preW (unitObj B) ⊗ nestObj preM X) ⊗ T := fun T => by rw [eZ]
  have eZT' : ∀ T : B, nestObj preW (nestObj preM X') ⊗ T = (nestObj preW (unitObj B) ⊗ nestObj preM X') ⊗ T := fun T => by rw [eZ']
  -- side B: the nested cell against the flat `blockInterchange F (g ⊗ 𝟙 Wo)`
  have hθB : HEq (nestComp₂₂ preM σ_B).hom (blockInterchange (nestHom preM f) (g ⊗ₘ 𝟙 (nestObj preW (unitObj B)))).hom := by
    rw [blockInterchange_hom_eq_interchanger_inv]
    exact (heq_of_castConj (nestComp₂₂_castConj_nestMap₂ preM σ_B)).trans H₂
  have hsB := (heq_of_eq (nestHom_comp preM a₂ b₂).symm).trans Ht₂
  have htB := (heq_of_eq (nestHom_comp preM a₂' b₂').symm).trans Hs₂
  -- side A: the nested cell against the flat `blockInterchange (𝟙 Wo ⊗ F) g`
  obtain ⟨HW, HWs, HWt⟩ := sigma_nest_heq_inv preW (nestHom preM f) g (P := nestObj preM X ⊗ To) (Q := nestObj preM X' ⊗ To')
    rfl rfl (s := (nestHom preM f ⊗ₘ 𝟙 To) ≫ (𝟙 (nestObj preM X') ⊗ₘ g)) (t := (𝟙 (nestObj preM X) ⊗ₘ g) ≫ (nestHom preM f ⊗ₘ 𝟙 To'))
    HEq.rfl HEq.rfl (HEq.refl (interchanger (nestHom preM f) g).inv)
  have hF := heq_nest_letter preW (nestHom preM f)
  -- the letters of the interchanger of `nestHom preW F` against those of `𝟙 Wo ⊗ F`
  have hIs : HEq ((nestHom preW (nestHom preM f) ⊗ₘ 𝟙 To) ≫ (𝟙 (nestObj preW (nestObj preM X')) ⊗ₘ g))
      (((𝟙 (nestObj preW (unitObj B)) ⊗ₘ nestHom preM f) ⊗ₘ 𝟙 To) ≫ (𝟙 (nestObj preW (unitObj B) ⊗ nestObj preM X') ⊗ₘ g)) :=
    heq_comp_congr (eZT To) (eZT' To) (eZT' To') (heq_tensorHom_congr_left eZ eZ' hF (𝟙 To)) (heq_id_tensorHom_obj_congr eZ' g)
  have hIt : HEq ((𝟙 (nestObj preW (nestObj preM X)) ⊗ₘ g) ≫ (nestHom preW (nestHom preM f) ⊗ₘ 𝟙 To'))
      ((𝟙 (nestObj preW (unitObj B) ⊗ nestObj preM X) ⊗ₘ g) ≫ ((𝟙 (nestObj preW (unitObj B)) ⊗ₘ nestHom preM f) ⊗ₘ 𝟙 To')) :=
    heq_comp_congr (eZT To) (eZT To') (eZT' To') (heq_id_tensorHom_obj_congr eZ g) (heq_tensorHom_congr_left eZ eZ' hF (𝟙 To'))
  have hI : HEq (interchanger (nestHom preW (nestHom preM f)) g).inv
      (interchanger (𝟙 (nestObj preW (unitObj B)) ⊗ₘ nestHom preM f) g).inv :=
    Iso.heq_inv_of_heq_hom (eZT To) (eZT' To') hIs hIt (interchanger_hom_congr_heq eZ eZ' rfl rfl hF HEq.rfl)
  have hθA : HEq (nestComp₂₂ preW (nestComp₂₂ preM σ_A)).hom
      (blockInterchange (𝟙 (nestObj preW (unitObj B)) ⊗ₘ nestHom preM f) g).hom := by
    rw [blockInterchange_hom_eq_interchanger_inv]
    refine (heq_of_castConj (nestComp₂₂_castConj_nestMap₂ preW (nestComp₂₂ preM σ_A))).trans ?_
    refine (heq_nestMap₂_congr preW rfl rfl (heq_of_eq (nestHom_comp preM a₁ b₁).symm) (heq_of_eq (nestHom_comp preM a₁' b₁').symm)
      (heq_of_castConj (nestComp₂₂_castConj_nestMap₂ preM σ_A))).trans ?_
    exact ((heq_nestMap₂_congr preW eM eM' Ht₁ Hs₁ H₁).trans HW).trans hI
  have hsA : HEq (nestHom preW (nestHom preM a₁) ≫ nestHom preW (nestHom preM b₁))
      ((𝟙 (nestObj preW (unitObj B) ⊗ nestObj preM X) ⊗ₘ g) ≫ ((𝟙 (nestObj preW (unitObj B)) ⊗ₘ nestHom preM f) ⊗ₘ 𝟙 To')) :=
    (heq_of_eq (by rw [← nestHom_comp, ← nestHom_comp])).trans ((heq_nestHom_congr preW eM eM' Ht₁).trans (HWt.trans hIt))
  have htA : HEq (nestHom preW (nestHom preM a₁') ≫ nestHom preW (nestHom preM b₁'))
      (((𝟙 (nestObj preW (unitObj B)) ⊗ₘ nestHom preM f) ⊗ₘ 𝟙 To) ≫ (𝟙 (nestObj preW (unitObj B) ⊗ nestObj preM X') ⊗ₘ g)) :=
    (heq_of_eq (by rw [← nestHom_comp, ← nestHom_comp])).trans ((heq_nestHom_congr preW eM eM' Hs₁).trans (HWs.trans hIs))
  -- the crossings against the hexagon's two halves
  have hcA := hc.trans ((heq_braid_congr _ eM).trans (heq_braid_hexagon (nestObj preW (unitObj B)) (nestObj preM X) To))
  have hcA' := hc'.trans ((heq_braid_congr _ eM').trans (heq_braid_hexagon (nestObj preW (unitObj B)) (nestObj preM X') To'))
  -- the flat core
  have TFC := renest_core (Wo := nestObj preW (unitObj B)) (nestHom preM f) g
  obtain ⟨pc, qc, -⟩ := TFC
  have HT := heq_of_castConj (renest_core (Wo := nestObj preW (unitObj B)) (nestHom preM f) g)
  have Hs := (heq_comp_congr eA eB eB' hcA hsB).trans ((heq_of_eq pc).trans (heq_comp_congr eA.symm eA'.symm eB'.symm hsA.symm hcA'.symm))
  have Ht := (heq_comp_congr eA eB eB' hcA htB).trans ((heq_of_eq qc.symm).trans
    (heq_comp_congr eA.symm eA'.symm eB'.symm htA.symm hcA'.symm))
  refine CastConj.of_heq_same (eq_of_heq Hs) (eq_of_heq Ht).symm ?_
  exact (heq_whiskerLeft_congr eA eB eB' hcA hsB htB hθB).trans
    (HT.trans (heq_whiskerRight_congr eA.symm eA'.symm eB'.symm hsA.symm htA.symm hθA.symm hcA'.symm))

end Cattrace.MonoidalBicategory
