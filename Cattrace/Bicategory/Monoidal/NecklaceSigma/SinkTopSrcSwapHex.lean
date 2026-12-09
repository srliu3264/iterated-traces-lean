import Cattrace.Bicategory.Monoidal.NecklaceSigma.SortProper2
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaHexagonSrcTop
import Cattrace.Bicategory.Monoidal.NecklaceSlotOpenUnits

/-!
# The Σ-commutation library: the hexagon of a top sink, a sink inserted under it, and a source after them (G1 hand CR, 2026-10-31)

In the rcR_sideA leaf (`Sq/RcRpentRnAOpStep16`, T1OPEN's handover note `NOTE_16_BS4_FOR_CR.md`) the word runs through the unit:
a sink `E : R ⟶ 𝟙` inserted on the strand under the top sink `F : y₁ ⊗ y₂ ⟶ 𝟙` (`𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ E) ≫ runit y₂)`), the bare `F`,
then the source `S : 𝟙 ⟶ z₁ ⊗ z₂` and the rest. The engine spells the swap of the two sinks with the top-empty carry
`sinkTopEmptyPast F E`, the source's pass of a bare sink with `sinkSrcSwapAbove`, its pass of a sink that is not bare with
`srcBottomPast`, and the sinks' swap carried under the source's strands as `tlComp₂₂ z₁ (tlComp₂₂Top z₂ (sinkTopEmptyPast F E))`.
`sigma_hexagon_sink_top_src F E S rest` is the braid relation of the three events in that spelling: the side chain (the sinks swap,
`S` passes the bare `E`, `S` passes the bottom-spelled `F`) equals the κ chain (`S` passes the bare `F`, `S` passes the top-empty `E`,
the sinks' swap carried). Proof: the bottom identity `swap_rest_of (srcBottomPast_swap S (sinkTopEmptyPast F E)) ((𝟙 z₁ ⊗ₘ runit z₂) ≫ rest)`
(the source at the unit carrying past the swap) with the unit-form cells conjugated to the bottom ones by casts — `sinkSrcSwapAbove X S`
against `srcBottomPast S X` by `sinkSrcSwapAbove_eq` (the unit form `topSrcUnit S`, the tensorator, the associators), the rests by the
1-cell equations `topSrcUnit_eq` and `tensorLeftComp`, the carried swap `tlComp₂₂ z₁ (tlComp₂₂Top z₂ θ)` against
`tlComp₂₂ z₁ (tlComp₂₂ z₂ θ)` by the tensorator and the associator casts — then `CastConj.square_of_castConj_W_eq`, as
`sigma_hexagon_src_top` and `sigma_hexagon_sink_top_iso`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The source's pass of a bare sink at the unit (`sinkSrcSwapAbove X S`) against its bottom carry past the sink at the unit
(`srcBottomPast S X` framed with the unitor `𝟙 z₁ ⊗ₘ runit z₂`): conjugate (`sinkSrcSwapAbove_eq`: the unit form `topSrcUnit S`,
the tensorator `tensorLeftComp`, the associators). -/
theorem CastConj.sinkSrcSwapAbove_vs_bottom {W z₁ z₂ T : B} (X : W ⟶ unitObj B) (S : unitObj B ⟶ z₁ ⊗ z₂) (rest : z₁ ⊗ z₂ ⟶ T) :
    CastConj ((α_ _ _ _).inv ≫ (srcBottomPast S X).hom ▷ ((𝟙 z₁ ⊗ₘ runit z₂) ≫ rest) ≫ (α_ _ _ _).hom)
      ((α_ _ _ _).inv ≫ (sinkSrcSwapAbove X S).hom ▷ rest ≫ (α_ _ _ _).hom) := by
  rw [sinkSrcSwapAbove_eq]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, comp_whiskerRight, Category.assoc]
  rw [whiskerRight_comp (srcBottomPast S X).hom (𝟙 z₁ ⊗ₘ runit z₂) rest]
  simp only [Category.assoc]
  refine CastConj.of_both (W := (srcBottomPast S X).hom ▷ (𝟙 z₁ ⊗ₘ runit z₂) ▷ rest) ?_ ?_
  · exact CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_left (IsCastIso.associator _ _ _).inv
      (CastConj.comp_right (CastConj.refl _) (IsCast.comp (IsCastIso.associator _ _ _) (IsCastIso.associator _ _ _))))
  · exact CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_left
      (IsCast.whiskerRight (IsCast.whiskerLeft _ (isCast_topSrcUnit S)) _) (CastConj.comp_left
      (IsCast.whiskerRight (IsCastIso.associator _ _ _).inv _) (CastConj.comp_right (CastConj.refl _)
      (IsCast.comp (IsCast.whiskerRight (IsCastIso.associator _ _ _) _) (IsCast.comp
        (IsCast.whiskerRight (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _)) _) (IsCastIso.associator _ _ _))))))

/-- The swap `θ` of two events ending the word, carried under the strands `z₁, z₂` of the source after them: the top form
`tlComp₂₂ z₁ (tlComp₂₂Top z₂ θ)` framed with the rest against the bottom form `tlComp₂₂ z₁ (tlComp₂₂ z₂ θ)` framed with the unitor
and the rest: conjugate (the tensorator and the associator casts). -/
theorem CastConj.tlComp₂₂Top_vs_bottom_rest {z₁ z₂ R R' R₁ T : B} {E₁ : R ⟶ R'} {E₂ : R' ⟶ unitObj B} {E₁' : R ⟶ R₁}
    {E₂' : R₁ ⟶ unitObj B} (θ : E₁ ≫ E₂ ≅ E₁' ≫ E₂') (rest : z₁ ⊗ z₂ ⟶ T) :
    CastConj ((α_ _ _ _).inv ≫ (tlComp₂₂ z₁ (tlComp₂₂ z₂ θ)).hom ▷ ((𝟙 z₁ ⊗ₘ runit z₂) ≫ rest) ≫ (α_ _ _ _).hom)
      ((α_ _ _ _).inv ≫ (tlComp₂₂ z₁ (tlComp₂₂Top z₂ θ)).hom ▷ rest ≫ (α_ _ _ _).hom) := by
  have e : (tlComp₂₂ z₁ (tlComp₂₂Top z₂ θ)).hom =
      (tlComp₂₂ z₁ (α_ (𝟙 z₂ ⊗ₘ E₁) (𝟙 z₂ ⊗ₘ E₂) (runit z₂)).symm).hom ≫
        (tlWhisk z₁ (tlComp₂₂ z₂ θ)).hom ▷ (𝟙 z₁ ⊗ₘ runit z₂) ≫
        (tlComp₂₂ z₁ (α_ (𝟙 z₂ ⊗ₘ E₁') (𝟙 z₂ ⊗ₘ E₂') (runit z₂))).hom := by
    simp only [tlComp₂₂Top, tlComp₂₂_trans, tlComp₂₂_whiskerRight_only, Iso.trans_hom, whiskerRightIso_hom]
  have e' : (tlComp₂₂ z₁ (tlComp₂₂ z₂ θ)).hom =
      (tensorLeftComp z₁ _ _).hom ≫ (tlWhisk z₁ (tlComp₂₂ z₂ θ)).hom ≫ (tensorLeftComp z₁ _ _).inv := by
    generalize tlComp₂₂ z₂ θ = ψ
    simp only [tlComp₂₂, Iso.trans_hom, Iso.symm_hom]
  rw [e, e']
  simp only [comp_whiskerRight, Category.assoc]
  rw [whiskerRight_comp (tlWhisk z₁ (tlComp₂₂ z₂ θ)).hom (𝟙 z₁ ⊗ₘ runit z₂) rest]
  simp only [Category.assoc]
  refine CastConj.of_both (W := (tlWhisk z₁ (tlComp₂₂ z₂ θ)).hom ▷ (𝟙 z₁ ⊗ₘ runit z₂) ▷ rest) ?_ ?_
  · exact CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_left
      (IsCast.whiskerRight (isCast_tensorLeftComp _ _ _) _) (CastConj.comp_left (IsCastIso.associator _ _ _).inv
      (CastConj.comp_right (CastConj.refl _) (IsCast.comp (IsCastIso.associator _ _ _) (IsCast.comp
        (IsCast.whiskerRight (isCast_tensorLeftComp _ _ _).inv _) (IsCastIso.associator _ _ _))))))
  · exact CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_left
      (IsCast.whiskerRight (isCast_tlComp₂₂_of z₁ _ (IsCastIso.associator _ _ _).symm) _) (CastConj.comp_right (CastConj.refl _)
      (IsCast.comp (IsCast.whiskerRight (isCast_tlComp₂₂_of z₁ _ (IsCastIso.associator _ _ _)) _) (IsCastIso.associator _ _ _))))

omit [SymmetricMonoidalBicategory B] in
/-- The engine's splicing associator with an equal rest. -/
private theorem CastConj.associator_inv_congr {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) {v v' : c ⟶ d} (hv : v = v') :
    CastConj (α_ f g v).inv (α_ f g v').inv := by
  subst hv; exact CastConj.refl _

omit [SymmetricMonoidalBicategory B] in
/-- The engine's splicing associator with an equal rest. -/
private theorem CastConj.associator_hom_congr {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) {v v' : c ⟶ d} (hv : v = v') :
    CastConj (α_ f g v).hom (α_ f g v').hom := by
  subst hv; exact CastConj.refl _

/-- **The Σ-hexagon of a sink at the top, a sink inserted under it, and a source after them** (rcR_sideA's `RcRpentRnAOpStep16`:
`E = F = d.coevDual`, `S = d.coev`): the word ends `(𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ E) ≫ runit y₂)) ≫ F ≫ S ≫ rest`. Side (the left side):
the sinks swap (`sinkTopEmptyPast F E`), `S` passes the bare `E` (`sinkSrcSwapAbove E S`), `S` passes the bottom-spelled `F`
(`srcBottomPast`); κ (the right side): `S` passes the bare `F` (`sinkSrcSwapAbove F S`), `S` passes the top-empty `E`
(`srcBottomPast`), then the sinks' swap carried under `S`'s strands (`tlComp₂₂ z₁ (tlComp₂₂Top z₂ (sinkTopEmptyPast F E))`).
Every cell `(α_).inv ≫ c.hom ▷ rest' ≫ (α_).hom` under the letters before it, as the K files spell them. -/
theorem sigma_hexagon_sink_top_src {y₁ y₂ R z₁ z₂ T : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : R ⟶ unitObj B)
    (S : unitObj B ⟶ z₁ ⊗ z₂) (rest : z₁ ⊗ z₂ ⟶ T) :
    (α_ _ _ _).inv ≫ (sinkTopEmptyPast F E).hom ▷ (S ≫ rest) ≫ (α_ _ _ _).hom ≫
        (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R) ◁
          ((α_ _ _ _).inv ≫ (sinkSrcSwapAbove E S).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (srcBottomPast S (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R)).hom ▷
          ((𝟙 z₁ ⊗ₘ ((𝟙 z₂ ⊗ₘ E) ≫ runit z₂)) ≫ rest) ≫ (α_ _ _ _).hom =
      (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ E) ≫ runit y₂)) ◁
          ((α_ _ _ _).inv ≫ (sinkSrcSwapAbove F S).hom ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (srcBottomPast S (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ E) ≫ runit y₂))).hom ▷
          ((𝟙 z₁ ⊗ₘ ((𝟙 z₂ ⊗ₘ F) ≫ runit z₂)) ≫ rest) ≫ (α_ _ _ _).hom ≫
        (lunitInv (y₁ ⊗ (y₂ ⊗ R)) ≫ (S ⊗ₘ 𝟙 (y₁ ⊗ (y₂ ⊗ R))) ≫ assoc z₁ z₂ (y₁ ⊗ (y₂ ⊗ R))) ◁
          ((α_ _ _ _).inv ≫ (tlComp₂₂ z₁ (tlComp₂₂Top z₂ (sinkTopEmptyPast F E))).hom ▷ rest ≫ (α_ _ _ _).hom) := by
  -- the bottom identity: the source at the unit carried past the sinks' swap, framed with the unitor and the rest
  have L := swap_rest_of (srcBottomPast_swap S (sinkTopEmptyPast F E)) ((𝟙 z₁ ⊗ₘ runit z₂) ≫ rest)
  -- the rests of the top-spelled cells are the bottom ones: the unit form of the source and the tensorator, as 1-cell equations
  have eS : S ≫ rest =
      (lunitInv (unitObj B) ≫ (S ⊗ₘ 𝟙 (unitObj B)) ≫ assoc z₁ z₂ (unitObj B)) ≫ (𝟙 z₁ ⊗ₘ runit z₂) ≫ rest := by
    conv_lhs => rw [topSrcUnit_eq S]
    simp only [Category.assoc]
  have eE : (𝟙 z₁ ⊗ₘ ((𝟙 z₂ ⊗ₘ E) ≫ runit z₂)) ≫ rest = (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E)) ≫ (𝟙 z₁ ⊗ₘ runit z₂) ≫ rest := by
    rw [← (isCast_tensorLeftComp z₁ (𝟙 z₂ ⊗ₘ E) (runit z₂)).choose, Category.assoc]
  have eF : (𝟙 z₁ ⊗ₘ ((𝟙 z₂ ⊗ₘ F) ≫ runit z₂)) ≫ rest = (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ F)) ≫ (𝟙 z₁ ⊗ₘ runit z₂) ≫ rest := by
    rw [← (isCast_tensorLeftComp z₁ (𝟙 z₂ ⊗ₘ F) (runit z₂)).choose, Category.assoc]
  refine CastConj.square_of_castConj_W_eq ?_ ?_ L
  · -- the side chain, factor by factor: the swap framed with the source (its unit form), the pass of the bare `E` (conjugate), the
    -- last carry framed with the top-empty `E` (the tensorator)
    exact CastConj.comp (CastConj.associator_inv_congr _ _ eS.symm) (CastConj.comp
      (CastConj.whiskerRight_congr (CastConj.refl _) eS.symm) (CastConj.comp (CastConj.associator_hom_congr _ _ eS.symm)
      (CastConj.comp (CastConj.whiskerLeft _ (CastConj.sinkSrcSwapAbove_vs_bottom E S rest)) (CastConj.comp
      (CastConj.associator_inv_congr _ _ eE.symm) (CastConj.comp (CastConj.whiskerRight_congr (CastConj.refl _) eE.symm)
      (CastConj.associator_hom_congr _ _ eE.symm))))))
  · -- the κ chain: the pass of the bare `F` (conjugate), the carry framed with the top-empty `F` (the tensorator), the carried swap
    -- in its top form (conjugate)
    exact CastConj.comp (CastConj.whiskerLeft _ (CastConj.sinkSrcSwapAbove_vs_bottom F S rest)) (CastConj.comp
      (CastConj.associator_inv_congr _ _ eF.symm) (CastConj.comp (CastConj.whiskerRight_congr (CastConj.refl _) eF.symm)
      (CastConj.comp (CastConj.associator_hom_congr _ _ eF.symm)
        (CastConj.whiskerLeft _ (CastConj.tlComp₂₂Top_vs_bottom_rest (sinkTopEmptyPast F E) rest)))))

end Cattrace
