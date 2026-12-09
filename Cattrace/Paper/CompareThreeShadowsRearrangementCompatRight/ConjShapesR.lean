import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Bicategory.Monoidal.NecklaceSigma.HEqTransport
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlide
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSlotOpen
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpStageIII
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Core1

/-!
# `ConjShapesR`: the generic shapes of the right conjugations in `CastConj` form (G3 RESIDUE_R, 2026-10-31; SCOPE_CONJ.md §3)

The conjugation `route ≪≫ openNF = open0 ≪≫ routeOp` is proved as `CastConj route.hom routeOp.hom` (the openings of the intermediate words
are implicit: every opening is a cast) plus the cast-ness of the two end openings (`rcR_cj_to_conj`). Per step: a passive step is the same
brick in two frames — the frames differ by the content's letter against its opened events (`rcR_cj_nest₄` under the whisker tower,
`rcR_cj_splice` for the rest) — and a slot-pass step is the composite law of its brick kind (`rcR_cj_sinkBottomPast_two`, iterated).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory

section Generic

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

omit [SymmetricMonoidalBicategory B] in
/-- The same brick spliced into two rests that are equal as 1-cells. -/
theorem rcR_cj_splice {a b b' c e : B} {f₁ : a ⟶ b} {f₂ : b ⟶ c} {f₁' : a ⟶ b'} {f₂' : b' ⟶ c} (θ : f₁ ≫ f₂ ⟶ f₁' ≫ f₂')
    {R R' : c ⟶ e} (h : R = R') :
    CastConj ((α_ f₁ f₂ R).inv ≫ θ ▷ R ≫ (α_ f₁' f₂' R).hom) ((α_ f₁ f₂ R').inv ≫ θ ▷ R' ≫ (α_ f₁' f₂' R').hom) := by
  subst h; exact CastConj.refl _

/-- Four letters as one whisker against the four whiskers (`CastConj.whiskerLeft_whiskerLeft` thrice). -/
theorem rcR_cj_nest₄ {a b c e f g : B} (l₁ : a ⟶ b) (l₂ : b ⟶ c) (l₃ : c ⟶ e) (l₄ : e ⟶ f) {s t : f ⟶ g} (θ : s ⟶ t) :
    CastConj ((l₁ ≫ (l₂ ≫ (l₃ ≫ l₄))) ◁ θ) (l₁ ◁ (l₂ ◁ (l₃ ◁ (l₄ ◁ θ)))) :=
  (((CastConj.whiskerLeft_whiskerLeft l₃ l₄ θ).whiskerLeft l₂).whiskerLeft l₁).trans
    (((CastConj.whiskerLeft_whiskerLeft l₂ (l₃ ≫ l₄) θ).whiskerLeft l₁).trans
      (CastConj.whiskerLeft_whiskerLeft l₁ (l₂ ≫ (l₃ ≫ l₄)) θ))

omit [SymmetricMonoidalBicategory B] in
/-- Two casts between propositionally equal 1-cells are conjugate. -/
theorem rcR_cj_of_casts {X Y : B} {s t s' t' : X ⟶ Y} {W : s ⟶ t} {θ : s' ⟶ t'} (hW : IsCast W) (hθ : IsCast θ) (hs : s' = s) :
    CastConj W θ := by
  obtain ⟨p, rfl⟩ := hW
  obtain ⟨q, rfl⟩ := hθ
  exact ⟨hs, p.symm.trans (hs.symm.trans q), by simp only [eqToHom_trans]⟩

omit [SymmetricMonoidalBicategory B] in
/-- **From the conjugacy of the two routes to the conjugation.** `CastConj W.hom θ.hom` with the two end openings casts gives
`W ≪≫ o₁ = o₀ ≪≫ θ`. -/
theorem rcR_cj_to_conj {X Y : B} {s t s' t' : X ⟶ Y} {W : s ≅ t} {θ : s' ≅ t'} (h : CastConj W.hom θ.hom)
    {o₀ : s ≅ s'} {o₁ : t ≅ t'} (h₀ : IsCastIso o₀) (h₁ : IsCastIso o₁) : W ≪≫ o₁ = o₀ ≪≫ θ := by
  obtain ⟨p, q, e⟩ := h
  obtain ⟨p₀, e₀⟩ := h₀
  obtain ⟨q₁, e₁⟩ := h₁
  ext
  simp only [Iso.trans_hom, e, e₀, e₁, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The F-form opening of a four-event content is a cast (`tensorRightComp⁻¹` thrice and the unit cells). -/
theorem rcR_cj_isCast_openSlotFour {y₁ y₂ z₁ z₂ w₁ w₂ v₁ v₂ : B} (b : y₁ ⊗ y₂ ⟶ z₁ ⊗ z₂) (F : z₁ ⊗ z₂ ⟶ unitObj B)
    (S : unitObj B ⟶ w₁ ⊗ w₂) (b' : w₁ ⊗ w₂ ⟶ v₁ ⊗ v₂) (R : B) : IsCastIso (openSlotFour b F S b' R) := by
  unfold openSlotFour
  kit_closure

/-- **The composite law of a sink carry, in the engine's splices.** The sink `F` carried past `E₁ ≫ E₂` (one brick, rest `Rs`) is conjugate
to the two bricks: past `E₂` under the letter `E₁`, then past `E₁` with the rest `E₂ ≫ Rs` (`sinkBottomPast_comp`, the regrouping casts
erased). Stated on isos so that `CastConj.inv` gives the `.symm` steps. -/
theorem rcR_cj_sinkBottomPast_two {y₁ y₂ R₀ R₁ R₂ T : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (E₁ : R₀ ⟶ R₁) (E₂ : R₁ ⟶ R₂) (Rs : R₂ ⟶ T) :
    CastConj
      (whiskerLeftIso (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast F E₂) Rs ≪≫ α_ _ _ _) ≪≫
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast F E₁) (E₂ ≫ Rs) ≪≫ α_ _ _ _)).hom
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast F (E₁ ≫ E₂)) Rs ≪≫ α_ _ _ _).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [Cattrace.sinkBottomPast_comp, Iso.trans_hom, squarePaste_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [comp_whiskerRight, Category.assoc]
  refine CastConj.comp_left (IsCastIso.associator _ _ _).inv ?_
  refine CastConj.comp_left (((isCast_tlComp₂₁_of _ _ (isCast_tensorLeftComp _ _ _)).inv.whiskerRight _).whiskerRight _) ?_
  refine CastConj.comp_left ((IsCastIso.associator _ _ _).whiskerRight _) ?_
  refine CastConj.comp ?_ (CastConj.comp_left ((IsCastIso.associator _ _ _).inv.whiskerRight _) ?_)
  · rw [whisker_assoc]
    refine CastConj.comp_left (IsCastIso.associator _ _ _) (CastConj.comp_right ?_ (IsCastIso.associator _ _ _).inv)
    exact CastConj.whiskerLeft _ (CastConj.cast_left (IsCastIso.associator _ _ _).inv
      (CastConj.cast_right (CastConj.refl _) (IsCastIso.associator _ _ _)))
  · rw [whiskerRight_comp]
    refine CastConj.cast_left (IsCastIso.associator _ _ _).inv ?_
    refine CastConj.cast_right ?_ (IsCastIso.associator _ _ _)
    refine CastConj.cast_left (IsCastIso.associator _ _ _).inv ?_
    refine CastConj.cast_right ?_ (IsCastIso.associator _ _ _)
    exact CastConj.comp_right (CastConj.refl _)
      (IsCast.comp ((IsCastIso.associator _ _ _).whiskerRight _) (IsCastIso.associator _ _ _))

/-- The `.symm` form of `rcR_cj_sinkBottomPast_two`: the letter `E₁ ≫ E₂` passing the sink rightwards is the two letters passing in turn. -/
theorem rcR_cj_sinkBottomPast_two_inv {y₁ y₂ R₀ R₁ R₂ T : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (E₁ : R₀ ⟶ R₁) (E₂ : R₁ ⟶ R₂) (Rs : R₂ ⟶ T) :
    CastConj
      (((α_ _ _ _).inv ≫ (sinkBottomPast F E₁).inv ▷ (E₂ ≫ Rs) ≫ (α_ _ _ _).hom) ≫
        (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁)) ◁ ((α_ _ _ _).inv ≫ (sinkBottomPast F E₂).inv ▷ Rs ≫ (α_ _ _ _).hom))
      ((α_ _ _ _).inv ≫ (sinkBottomPast F (E₁ ≫ E₂)).inv ▷ Rs ≫ (α_ _ _ _).hom) := by
  have h := CastConj.inv (rcR_cj_sinkBottomPast_two F E₁ E₂ Rs)
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc] at h ⊢
  exact h

/-- The sink carry at two spellings of the same letter, `.symm` form. -/
theorem rcR_cj_sinkBottomPast_congr_inv {y₁ y₂ R R' T : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {E E' : R ⟶ R'} (h : E = E') (Rs : R' ⟶ T) :
    CastConj ((α_ _ _ _).inv ≫ (sinkBottomPast F E).inv ▷ Rs ≫ (α_ _ _ _).hom)
      ((α_ _ _ _).inv ≫ (sinkBottomPast F E').inv ▷ Rs ≫ (α_ _ _ _).hom) := by
  subst h; exact CastConj.refl _

/-- `tlComp₂₂` distributes over a right whisker up to casts (`tlWhisk_whiskerRightIso`, `tlComp₂₂_castConj_tlWhisk`). -/
theorem rcR_cj_tlComp₂₂_whiskerRight (y : B) {Y Z Z' W V : B} {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W}
    (ρ : a ≫ b ≅ a' ≫ b') (v : W ⟶ V) :
    CastConj ((tlComp₂₂ y ρ).hom ▷ (𝟙 y ⊗ₘ v)) (tlComp₂₂ y (whiskerRightIso ρ v)).hom := by
  have h₁ := tlComp₂₂_castConj_tlWhisk y (whiskerRightIso ρ v)
  rw [tlWhisk_whiskerRightIso] at h₁
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom] at h₁
  refine CastConj.trans h₁ ?_
  refine CastConj.comp_left (isCast_tensorLeftComp _ _ _).inv (CastConj.comp_right ?_ (isCast_tensorLeftComp _ _ _))
  exact (tlComp₂₂_castConj_tlWhisk y ρ).symm.whiskerRight _

/-- The box kind at two spellings of the passed letter, under the nest `x, y`. -/
theorem rcR_cj_bI_congr (x y : B) {X X' Y Y' T : B} (f : X ⟶ X') {g g' : Y ⟶ Y'} (h : g = g') (Rs : x ⊗ (y ⊗ (X' ⊗ Y')) ⟶ T) :
    CastConj ((α_ _ _ _).inv ≫ (tlComp₂₂ x (tlComp₂₂ y (blockInterchange f g))).hom ▷ Rs ≫ (α_ _ _ _).hom)
      ((α_ _ _ _).inv ≫ (tlComp₂₂ x (tlComp₂₂ y (blockInterchange f g'))).hom ▷ Rs ≫ (α_ _ _ _).hom) := by
  subst h; exact CastConj.refl _

/-- **The composite law of the box kind under the nest `x, y`, in the engine's splices.** The box `f` past `g₁ ≫ g₂` is the box past `g₂`
(under the letter `g₁`) then past `g₁` (rest `g₂ ≫ Rs`): `blockInterchange_comp_right_castConj` lifted through the two `tlComp₂₂` layers
(`tlComp₂₂_congr`, `tlComp₂₂_trans`, `tlComp₂₂_whiskerLeft`, `rcR_cj_tlComp₂₂_whiskerRight`). -/
theorem rcR_cj_bI_two (x y : B) {X X' Y Y₁ Y₂ T : B} (f : X ⟶ X') (g₁ : Y ⟶ Y₁) (g₂ : Y₁ ⟶ Y₂) (Rs : x ⊗ (y ⊗ (X' ⊗ Y₂)) ⟶ T) :
    CastConj
      ((𝟙 x ⊗ₘ (𝟙 y ⊗ₘ (𝟙 X ⊗ₘ g₁))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x (tlComp₂₂ y (blockInterchange f g₂))).hom ▷ Rs ≫ (α_ _ _ _).hom) ≫
        ((α_ _ _ _).inv ≫ (tlComp₂₂ x (tlComp₂₂ y (blockInterchange f g₁))).hom ▷ ((𝟙 x ⊗ₘ (𝟙 y ⊗ₘ (𝟙 X' ⊗ₘ g₂))) ≫ Rs) ≫ (α_ _ _ _).hom))
      ((α_ _ _ _).inv ≫ (tlComp₂₂ x (tlComp₂₂ y (blockInterchange f (g₁ ≫ g₂)))).hom ▷ Rs ≫ (α_ _ _ _).hom) := by
  have hE0 : CastConj (whiskerLeftIso (𝟙 X ⊗ₘ g₁) (blockInterchange f g₂) ≪≫ (α_ (𝟙 X ⊗ₘ g₁) (f ⊗ₘ 𝟙 Y₁) (𝟙 X' ⊗ₘ g₂)).symm ≪≫
      whiskerRightIso (blockInterchange f g₁) (𝟙 X' ⊗ₘ g₂)).hom (blockInterchange f (g₁ ≫ g₂)).hom := by
    simpa only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] using
      CastConj.blockInterchange_comp_right_castConj f g₁ g₂
  have hd := CastConj.tlComp₂₂_congr x (CastConj.tlComp₂₂_congr y hE0)
  simp only [tlComp₂₂_trans, Iso.trans_hom] at hd
  have hA0 : CastConj ((𝟙 x ⊗ₘ (𝟙 y ⊗ₘ (𝟙 X ⊗ₘ g₁))) ◁ (tlComp₂₂ x (tlComp₂₂ y (blockInterchange f g₂))).hom)
      (tlComp₂₂ x (tlComp₂₂ y (whiskerLeftIso (𝟙 X ⊗ₘ g₁) (blockInterchange f g₂)))).hom :=
    CastConj.tlComp₂₂_whiskerLeft x (CastConj.tlComp₂₂_whiskerLeft y (CastConj.refl _))
  have hC0 : CastConj ((tlComp₂₂ x (tlComp₂₂ y (blockInterchange f g₁))).hom ▷ (𝟙 x ⊗ₘ (𝟙 y ⊗ₘ (𝟙 X' ⊗ₘ g₂))))
      (tlComp₂₂ x (tlComp₂₂ y (whiskerRightIso (blockInterchange f g₁) (𝟙 X' ⊗ₘ g₂)))).hom :=
    (CastConj.tlComp₂₂_congr x (σ := whiskerRightIso (tlComp₂₂ y (blockInterchange f g₁)) (𝟙 y ⊗ₘ (𝟙 X' ⊗ₘ g₂)))
      (e := tlComp₂₂ y (whiskerRightIso (blockInterchange f g₁) (𝟙 X' ⊗ₘ g₂)))
      (rcR_cj_tlComp₂₂_whiskerRight y (blockInterchange f g₁) (𝟙 X' ⊗ₘ g₂))).trans
      (rcR_cj_tlComp₂₂_whiskerRight x (tlComp₂₂ y (blockInterchange f g₁)) (𝟙 y ⊗ₘ (𝟙 X' ⊗ₘ g₂)))
  refine CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right ?_ (IsCastIso.associator _ _ _))
  refine CastConj.trans (hd.whiskerRight Rs) ?_
  simp only [comp_whiskerRight]
  refine CastConj.comp ?_ (CastConj.comp_left (IsCast.whiskerRight
    (isCast_tlComp₂₂_of x _ (isCast_tlComp₂₂_of y _ (IsCastIso.associator _ _ _).symm)) _) ?_)
  · have h := hA0.whiskerRight Rs
    rw [whisker_assoc] at h
    exact h.trans (CastConj.comp_left (IsCastIso.associator _ _ _) (CastConj.comp_right (CastConj.whiskerLeft _
      (CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.cast_right (CastConj.refl _) (IsCastIso.associator _ _ _))))
      (IsCastIso.associator _ _ _).inv))
  · have h := hC0.whiskerRight Rs
    rw [whiskerRight_comp]
    exact h.trans (CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.cast_right (CastConj.cast_left
      (IsCastIso.associator _ _ _).inv (CastConj.cast_right (CastConj.refl _) (IsCastIso.associator _ _ _))) (IsCastIso.associator _ _ _)))

end Generic

end Cattrace
