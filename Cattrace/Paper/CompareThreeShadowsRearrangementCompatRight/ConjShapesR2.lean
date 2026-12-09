import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjShapesR
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcCarry
import Cattrace.Bicategory.Monoidal.NecklaceSlotMoveSinkSrc.TopSinkPastRows

/-!
# `ConjShapesR2`: more generic shapes for the right conjugations (G3 RESIDUE_R, 2026-10-31; for `rcR_conjG1rA`)

The splices of the 1 → 2 and 2 → 1 bricks (`rcR_cj_splice12`, `rcR_cj_splice21`), and the composite law of a SOURCE carry
(`rcR_cj_srcBottomPast_two`, the twin of `rcR_cj_sinkBottomPast_two`).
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
/-- The same 1 → 2 brick spliced into two rests that are equal as 1-cells. -/
theorem rcR_cj_splice12 {a b' c e : B} {f : a ⟶ c} {f₁' : a ⟶ b'} {f₂' : b' ⟶ c} (θ : f ⟶ f₁' ≫ f₂') {R R' : c ⟶ e} (h : R = R') :
    CastConj (θ ▷ R ≫ (α_ f₁' f₂' R).hom) (θ ▷ R' ≫ (α_ f₁' f₂' R').hom) := by
  subst h; exact CastConj.refl _

omit [SymmetricMonoidalBicategory B] in
/-- The same 2 → 1 brick spliced into two rests that are equal as 1-cells. -/
theorem rcR_cj_splice21 {a b c e : B} {f₁ : a ⟶ b} {f₂ : b ⟶ c} {g : a ⟶ c} (θ : f₁ ≫ f₂ ⟶ g) {R R' : c ⟶ e} (h : R = R') :
    CastConj ((α_ f₁ f₂ R).inv ≫ θ ▷ R) ((α_ f₁ f₂ R').inv ≫ θ ▷ R') := by
  subst h; exact CastConj.refl _

/-- **The composite law of a source carry, in the engine's splices.** The source `S` carried past `E₁ ≫ E₂` (one brick, rest `Rs`) is
conjugate to the two bricks: past `E₂` under the letter `E₁`, then past `E₁` with the rest `nestG E₂ ≫ Rs` (`srcBottomPast_comp`, the
regrouping casts erased). -/
theorem rcR_cj_srcBottomPast_two {z₁ z₂ R₀ R₁ R₂ T : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (E₁ : R₀ ⟶ R₁) (E₂ : R₁ ⟶ R₂)
    (Rs : z₁ ⊗ (z₂ ⊗ R₂) ⟶ T) :
    CastConj
      (whiskerLeftIso E₁ ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast S E₂) Rs ≪≫ α_ _ _ _) ≪≫
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast S E₁) ((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E₂)) ≫ Rs) ≪≫ α_ _ _ _)).hom
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast S (E₁ ≫ E₂)) Rs ≪≫ α_ _ _ _).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [Cattrace.srcBottomPast_comp, Iso.trans_hom, squarePaste_hom, whiskerLeftIso_hom]
  simp only [comp_whiskerRight, Category.assoc]
  refine CastConj.comp_left (IsCastIso.associator _ _ _).inv ?_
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
      (IsCast.comp ((IsCastIso.associator _ _ _).whiskerRight _) (IsCast.comp
        (((isCast_tlComp₂₁_of _ _ (isCast_tensorLeftComp _ _ _)).whiskerLeft _).whiskerRight _) (IsCastIso.associator _ _ _)))

/-- The source kind at two spellings of the passed letter, under the nest `x`. -/
theorem rcR_cj_srcBottomPast_tl_congr (x : B) {z₁ z₂ R R' T : B} (S : unitObj B ⟶ z₁ ⊗ z₂) {E E' : R ⟶ R'} (h : E = E')
    (Rs : x ⊗ (z₁ ⊗ (z₂ ⊗ R')) ⟶ T) :
    CastConj ((α_ _ _ _).inv ≫ (tlComp₂₂ x (srcBottomPast S E)).hom ▷ Rs ≫ (α_ _ _ _).hom)
      ((α_ _ _ _).inv ≫ (tlComp₂₂ x (srcBottomPast S E')).hom ▷ Rs ≫ (α_ _ _ _).hom) := by
  subst h; exact CastConj.refl _

/-- **The composite law of a source carry under the nest `x`, in the engine's splices.** The source `S` past `E₁ ≫ E₂` is the source past
`E₂` (under the letter `E₁`) then past `E₁` (rest `nestG E₂ ≫ Rs`): `srcBottomPast_comp` lifted through the `tlComp₂₂` layer. -/
theorem rcR_cj_srcBottomPast_two_tl (x : B) {z₁ z₂ R₀ R₁ R₂ T : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (E₁ : R₀ ⟶ R₁) (E₂ : R₁ ⟶ R₂)
    (Rs : x ⊗ (z₁ ⊗ (z₂ ⊗ R₂)) ⟶ T) :
    CastConj
      ((𝟙 x ⊗ₘ E₁) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x (srcBottomPast S E₂)).hom ▷ Rs ≫ (α_ _ _ _).hom) ≫
        ((α_ _ _ _).inv ≫ (tlComp₂₂ x (srcBottomPast S E₁)).hom ▷ ((𝟙 x ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E₂))) ≫ Rs) ≫ (α_ _ _ _).hom))
      ((α_ _ _ _).inv ≫ (tlComp₂₂ x (srcBottomPast S (E₁ ≫ E₂))).hom ▷ Rs ≫ (α_ _ _ _).hom) := by
  have hE0 : CastConj (whiskerLeftIso E₁ (srcBottomPast S E₂) ≪≫
      (α_ E₁ (lunitInv R₁ ≫ (S ⊗ₘ 𝟙 R₁) ≫ assoc z₁ z₂ R₁) (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E₂))).symm ≪≫
      whiskerRightIso (srcBottomPast S E₁) (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E₂))).hom (srcBottomPast S (E₁ ≫ E₂)).hom := by
    rw [Cattrace.srcBottomPast_comp]
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, squarePaste_hom, Category.assoc]
    refine CastConj.comp_left (IsCastIso.associator _ _ _) ?_
    refine CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) ?_)
    exact CastConj.comp_right (CastConj.refl _) (IsCast.comp (IsCastIso.associator _ _ _)
      (IsCast.whiskerLeft _ (isCast_tlComp₂₁_of _ _ (isCast_tensorLeftComp _ _ _))))
  have hd := CastConj.tlComp₂₂_congr x hE0
  simp only [tlComp₂₂_trans, Iso.trans_hom] at hd
  have hA0 : CastConj ((𝟙 x ⊗ₘ E₁) ◁ (tlComp₂₂ x (srcBottomPast S E₂)).hom)
      (tlComp₂₂ x (whiskerLeftIso E₁ (srcBottomPast S E₂))).hom :=
    CastConj.tlComp₂₂_whiskerLeft x (CastConj.refl _)
  have hC0 : CastConj ((tlComp₂₂ x (srcBottomPast S E₁)).hom ▷ (𝟙 x ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E₂))))
      (tlComp₂₂ x (whiskerRightIso (srcBottomPast S E₁) (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E₂)))).hom :=
    rcR_cj_tlComp₂₂_whiskerRight x _ _
  refine CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right ?_ (IsCastIso.associator _ _ _))
  refine CastConj.trans (hd.whiskerRight Rs) ?_
  simp only [comp_whiskerRight]
  refine CastConj.comp ?_ (CastConj.comp_left (IsCast.whiskerRight (isCast_tlComp₂₂_of x _ (IsCastIso.associator _ _ _).symm) _) ?_)
  · have h := hA0.whiskerRight Rs
    rw [whisker_assoc] at h
    exact h.trans (CastConj.comp_left (IsCastIso.associator _ _ _) (CastConj.comp_right (CastConj.whiskerLeft _
      (CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.cast_right (CastConj.refl _) (IsCastIso.associator _ _ _))))
      (IsCastIso.associator _ _ _).inv))
  · have h := hC0.whiskerRight Rs
    rw [whiskerRight_comp]
    exact h.trans (CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.cast_right (CastConj.cast_left
      (IsCastIso.associator _ _ _).inv (CastConj.cast_right (CastConj.refl _) (IsCastIso.associator _ _ _))) (IsCastIso.associator _ _ _)))

/-- A splice of conjugate bricks over the same rest. -/
theorem rcR_cj_splice_cj {a b₁ b₂ c e : B} {f₁ : a ⟶ b₁} {f₂ : b₁ ⟶ c} {g₁ : a ⟶ b₂} {g₂ : b₂ ⟶ c}
    {b₁' b₂' : B} {f₁' : a ⟶ b₁'} {f₂' : b₁' ⟶ c} {g₁' : a ⟶ b₂'} {g₂' : b₂' ⟶ c}
    {θ : f₁ ≫ f₂ ⟶ g₁ ≫ g₂} {θ' : f₁' ≫ f₂' ⟶ g₁' ≫ g₂'} (h : CastConj θ θ') (R : c ⟶ e) :
    CastConj ((α_ f₁ f₂ R).inv ≫ θ ▷ R ≫ (α_ g₁ g₂ R).hom) ((α_ f₁' f₂' R).inv ≫ θ' ▷ R ≫ (α_ g₁' g₂' R).hom) :=
  CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.cast_right (CastConj.comp_left (IsCastIso.associator _ _ _).inv
    (CastConj.comp_right (h.whiskerRight R) (IsCastIso.associator _ _ _))) (IsCastIso.associator _ _ _))

/-- A splice whose rest absorbs a cast `κ` of the brick: `θ ▷ κ` conjugate to `θ'`, rests `κ ≫ R'` and `R'`. -/
theorem rcR_cj_splice_recast {a b₁ b₂ c c' e : B} {f₁ : a ⟶ b₁} {f₂ : b₁ ⟶ c} {g₁ : a ⟶ b₂} {g₂ : b₂ ⟶ c}
    {b₁' b₂' : B} {f₁' : a ⟶ b₁'} {f₂' : b₁' ⟶ c'} {g₁' : a ⟶ b₂'} {g₂' : b₂' ⟶ c'}
    {θ : f₁ ≫ f₂ ⟶ g₁ ≫ g₂} {κ : c ⟶ c'} {θ' : f₁' ≫ f₂' ⟶ g₁' ≫ g₂'} (h : CastConj (θ ▷ κ) θ')
    {R : c ⟶ e} {R' : c' ⟶ e} (hR : R = κ ≫ R') :
    CastConj ((α_ f₁ f₂ R).inv ≫ θ ▷ R ≫ (α_ g₁ g₂ R).hom) ((α_ f₁' f₂' R').inv ≫ θ' ▷ R' ≫ (α_ g₁' g₂' R').hom) := by
  subst hR
  rw [whiskerRight_comp]
  refine CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.cast_right ?_ (IsCastIso.associator _ _ _))
  refine CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.cast_right ?_ (IsCastIso.associator _ _ _))
  exact CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right (h.whiskerRight R') (IsCastIso.associator _ _ _))

/-- The source kind at two spellings of the passed letter. -/
theorem rcR_cj_srcBottomPast_congr {z₁ z₂ R R' T : B} (S : unitObj B ⟶ z₁ ⊗ z₂) {E E' : R ⟶ R'} (h : E = E')
    (Rs : z₁ ⊗ (z₂ ⊗ R') ⟶ T) :
    CastConj ((α_ _ _ _).inv ≫ (srcBottomPast S E).hom ▷ Rs ≫ (α_ _ _ _).hom)
      ((α_ _ _ _).inv ≫ (srcBottomPast S E').hom ▷ Rs ≫ (α_ _ _ _).hom) := by
  subst h; exact CastConj.refl _

/-- `rcR_cj_srcBottomPast_two` in the engine's hom spelling. -/
theorem rcR_cj_srcBottomPast_two_hom {z₁ z₂ R₀ R₁ R₂ T : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (E₁ : R₀ ⟶ R₁) (E₂ : R₁ ⟶ R₂)
    (Rs : z₁ ⊗ (z₂ ⊗ R₂) ⟶ T) :
    CastConj
      (E₁ ◁ ((α_ _ _ _).inv ≫ (srcBottomPast S E₂).hom ▷ Rs ≫ (α_ _ _ _).hom) ≫
        ((α_ _ _ _).inv ≫ (srcBottomPast S E₁).hom ▷ ((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E₂)) ≫ Rs) ≫ (α_ _ _ _).hom))
      ((α_ _ _ _).inv ≫ (srcBottomPast S (E₁ ≫ E₂)).hom ▷ Rs ≫ (α_ _ _ _).hom) := by
  have h := rcR_cj_srcBottomPast_two S E₁ E₂ Rs
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at h
  exact h

/-- `sinkSrcSwapAbove F' S` is the source carry `srcBottomPast S F'` with the unit cast `𝟙 z₁ ⊗ₘ runit z₂` on its right
(`sinkSrcSwapAbove_eq`; `topSrcUnit` and `tensorLeftComp` are casts). -/
theorem rcR_cj_sinkSrcSwapAbove {W z₁ z₂ : B} (F' : W ⟶ unitObj B) (S : unitObj B ⟶ z₁ ⊗ z₂) :
    CastConj ((srcBottomPast S F').hom ▷ (𝟙 z₁ ⊗ₘ runit z₂)) (sinkSrcSwapAbove F' S).hom := by
  have hT : IsCast (topSrcUnit S).hom := by unfold topSrcUnit; kit_closure
  rw [sinkSrcSwapAbove_eq]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.comp_left (IsCast.whiskerLeft _ hT) (CastConj.comp_left (IsCastIso.associator _ _ _).inv ?_)
  exact CastConj.comp_right (CastConj.refl _) (IsCast.comp (IsCastIso.associator _ _ _) (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _)))

end Generic

end Cattrace
