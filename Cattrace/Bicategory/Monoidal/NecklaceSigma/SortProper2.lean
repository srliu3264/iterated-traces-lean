import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross
import Cattrace.Bicategory.Monoidal.SlotUnitForms.FuseLift
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Lift
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit
import Cattrace.Bicategory.Monoidal.SlotUnitForms.FuseCore

/-!
# The Σ-commutation library, part 6: the hexagon of three sinks ending the word (W4 worker, 2026-10-31)

When the last three events of a necklace word are sinks `F, G, H` (lcgRemA's `pentLnAStep53`: `Ca, Ed, Ex`; the J1 block hexagon
`lcp1s2NC51`: `Ex, Ca, E6`), the engine spells their swaps with the top-empty carries `sinkTopEmptyPast` and the top-carried swap
`tlComp₂₂ y₁ (tlComp₂₂Top y₂ _)`, not with the bottom carries of `sigma_hexagon_sink_rest`. `sigma_hexagon_sink_top_iso F G H` is that
braid relation in the engine's spelling: the last sink `H` passes `G` then `F`, then `G` passes `F`, against `G` passes `F`, `H` passes `F`,
then `H` passes `G` carried under `F`'s strands. Proof: `sigma_hexagon_sink_rest F (sinkTopEmptyPast G H) (𝟙 I)` with the top forms
conjugated to the bottom ones by casts (R0: unitors, `tensorLeftComp`, `topSinkUnit`, the associators) — the `CastConj` helpers
`CastConj.wrap_unit`, `CastConj.sinkTopEmptyPast_vs_bottom`, `CastConj.sinkBottomPast_wrap_vs_top`, `CastConj.tlComp₂₂Top_vs_bottom` and the cast
`isCast_topSinkUnit`, then `CastConj.square_of_castConj_W_eq`. `sigma_hexagon_sink_top_inv` is the same relation with every cell
inverted (the direction in which the J1 hexagon reads it).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The top-sink unit form `topSinkUnit F : (𝟙 y₁ ⊗ₘ runit y₂) ≫ F ≅ assocInv ≫ (F ⊗ₘ 𝟙 I) ≫ lunit I` is a cast (R0: unitors, associators). -/
theorem isCast_topSinkUnit {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) : IsCastIso (topSinkUnit F) := by
  unfold topSinkUnit
  kit_closure

/-- A 2-cell between composites is conjugate (by casts) to its wrapping by the unit 1-cell on the right: `θ ▷ 𝟙 Z` between the associators. -/
theorem CastConj.wrap_unit {X Y Y' Z : B} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z} (θ : f ≫ g ⟶ f' ≫ g') :
    CastConj θ ((α_ f g (𝟙 Z)).inv ≫ θ ▷ 𝟙 Z ≫ (α_ f' g' (𝟙 Z)).hom) := by
  rw [whiskerRight_id]
  simp only [Category.assoc]
  exact CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_left (IsCastIso.rightUnitor _)
    (CastConj.comp_right (CastConj.refl θ) (IsCast.comp (IsCastIso.rightUnitor _).inv (IsCastIso.associator _ _ _))))

/-- The bottom carry of a sink past an event `E : R ⟶ I` ending the word is conjugate to its top-empty spelling `sinkTopEmptyPast F E` (`sinkTopEmptyPast_eq`, the casts `tensorLeftComp`, `topSinkUnit`). -/
theorem CastConj.sinkTopEmptyPast_vs_bottom {y₁ y₂ R : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : R ⟶ unitObj B) :
    CastConj (sinkBottomPast F E).hom (sinkTopEmptyPast F E).hom := by
  rw [sinkTopEmptyPast_eq]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  exact CastConj.comp_left (IsCast.whiskerRight (isCast_tensorLeftComp _ _ _).inv F)
    (CastConj.comp_left (IsCastIso.associator _ _ _)
      (CastConj.comp_left (IsCast.whiskerLeft _ (isCast_topSinkUnit F)) (CastConj.refl _)))

/-- The engine's bottom carry wrapped by the unit on the right against its top-empty carry: conjugate. -/
theorem CastConj.sinkBottomPast_wrap_vs_top {y₁ y₂ R : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : R ⟶ unitObj B) :
    CastConj ((α_ _ _ (𝟙 (unitObj B))).inv ≫ (sinkBottomPast F E).hom ▷ 𝟙 (unitObj B) ≫ (α_ _ _ (𝟙 (unitObj B))).hom)
      (sinkTopEmptyPast F E).hom := by
  have h₁ := CastConj.wrap_unit (sinkBottomPast F E).hom
  exact h₁.of_both (CastConj.sinkTopEmptyPast_vs_bottom F E)

omit [SymmetricMonoidalBicategory B] in
private theorem whiskerRight_whiskerRight_assoc_eq {a b c d : B} {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) (h : c ⟶ d) :
    η ▷ g ▷ h = (α_ f g h).hom ≫ η ▷ (g ≫ h) ≫ (α_ f' g h).inv := by
  rw [whiskerRight_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- The swap `θ` of two events ending the word, carried under the strands `y₁, y₂` of the last sink `F` in the top form (`tlComp₂₂ y₁ (tlComp₂₂Top y₂ θ.symm)`, inverted, whiskered by `F`) against the bottom form (`tlComp₂₂ y₁ (tlComp₂₂ y₂ θ)` whiskered by the bottom sink and the unit): conjugate (R0: `topSinkUnit`, `tensorLeftComp`, the associators). -/
theorem CastConj.tlComp₂₂Top_vs_bottom {y₁ y₂ R R' R₁ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {E₁ : R ⟶ R'} {E₂ : R' ⟶ unitObj B}
    {E₁' : R ⟶ R₁} {E₂' : R₁ ⟶ unitObj B} (θ : E₁ ≫ E₂ ≅ E₁' ≫ E₂') :
    CastConj ((α_ _ _ _).inv ≫ (tlComp₂₂ y₁ (tlComp₂₂ y₂ θ)).hom ▷
        ((assocInv y₁ y₂ (unitObj B) ≫ (F ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B)) ≫ 𝟙 (unitObj B)) ≫ (α_ _ _ _).hom)
      ((α_ _ _ _).inv ≫ (tlComp₂₂ y₁ (tlComp₂₂Top y₂ θ.symm)).inv ▷ F ≫ (α_ _ _ _).hom) := by
  have hv : (𝟙 y₁ ⊗ₘ runit y₂) ≫ F = assocInv y₁ y₂ (unitObj B) ≫ (F ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B) :=
    (isCast_topSinkUnit F).choose
  have e : (tlComp₂₂ y₁ (tlComp₂₂Top y₂ θ.symm)).inv =
      (tlComp₂₂ y₁ (α_ (𝟙 y₂ ⊗ₘ E₁) (𝟙 y₂ ⊗ₘ E₂) (runit y₂))).inv ≫
        (tlWhisk y₁ (tlComp₂₂ y₂ θ)).hom ▷ (𝟙 y₁ ⊗ₘ runit y₂) ≫
        (tlComp₂₂ y₁ (α_ (𝟙 y₂ ⊗ₘ E₁') (𝟙 y₂ ⊗ₘ E₂') (runit y₂))).hom := by
    simp only [tlComp₂₂Top, tlComp₂₂_symm, tlComp₂₂_trans, tlComp₂₂_whiskerRight_only, Iso.trans_inv,
      whiskerRightIso_inv, tlWhisk_symm, Iso.symm_inv, Category.assoc]
  have e' : (tlComp₂₂ y₁ (tlComp₂₂ y₂ θ)).hom =
      (tensorLeftComp y₁ _ _).hom ≫ (tlWhisk y₁ (tlComp₂₂ y₂ θ)).hom ≫ (tensorLeftComp y₁ _ _).inv := by
    generalize tlComp₂₂ y₂ θ = ψ
    simp only [tlComp₂₂, Iso.trans_hom, Iso.symm_hom]
  rw [e, e']
  simp only [comp_whiskerRight, Category.assoc, whiskerRight_whiskerRight_assoc_eq (tlWhisk y₁ (tlComp₂₂ y₂ θ)).hom]
  refine CastConj.of_both (W := (tlWhisk y₁ (tlComp₂₂ y₂ θ)).hom ▷
      (assocInv y₁ y₂ (unitObj B) ≫ (F ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B))) ?_ ?_
  · exact CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_left
      (IsCast.whiskerRight (isCast_tensorLeftComp _ _ _) _) (CastConj.comp_right
        (CastConj.whiskerRight_congr (CastConj.refl _) (Category.comp_id _).symm)
        (IsCast.comp (IsCast.whiskerRight (isCast_tensorLeftComp _ _ _).inv _) (IsCastIso.associator _ _ _))))
  · exact CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_left
      (IsCast.whiskerRight (isCast_tlComp₂₂_of y₁ _ (IsCastIso.associator _ _ _)).inv F) (CastConj.comp_left
        (IsCastIso.associator _ _ _) (CastConj.comp_right
          (CastConj.whiskerRight_congr (CastConj.refl _) hv.symm)
          (IsCast.comp (IsCastIso.associator _ _ _).inv (IsCast.comp
            (IsCast.whiskerRight (isCast_tlComp₂₂_of y₁ _ (IsCastIso.associator _ _ _)) F)
            (IsCastIso.associator _ _ _))))))

/-- **The Σ-hexagon of three bottom sinks ending the word** (`Ca, Ed, Ex` of lcgRemA's `pentLnAStep53`), in the engine's
spelling: the last sink `H` passes `G` then `F`, then `G` passes `F`, against: `G` passes `F`, `H` passes `F`, then `H` passes
`G` carried under `F`'s strands (`tlComp₂₂ y₁ (tlComp₂₂Top y₂ _)`). `sigma_hexagon_sink_rest F (sinkTopEmptyPast G H) (𝟙 I)`
with the top-empty carries and the top-carried swap conjugated to the bottom ones by casts (R0). -/
theorem sigma_hexagon_sink_top_iso {y₁ y₂ y₃ y₄ y₅ y₆ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (G : y₃ ⊗ y₄ ⟶ unitObj B)
    (H : y₅ ⊗ y₆ ⟶ unitObj B) :
    (assocInv y₁ y₂ (y₃ ⊗ (y₄ ⊗ (y₅ ⊗ y₆))) ≫ (F ⊗ₘ 𝟙 (y₃ ⊗ (y₄ ⊗ (y₅ ⊗ y₆)))) ≫ lunit (y₃ ⊗ (y₄ ⊗ (y₅ ⊗ y₆)))) ◁ᵢ
          (sinkTopEmptyPast G H).symm ≪≫
        ((α_ _ _ _).symm ≪≫ (sinkBottomPast F (𝟙 y₃ ⊗ₘ ((𝟙 y₄ ⊗ₘ H) ≫ runit y₄))).symm ▷ᵢ G ≪≫ α_ _ _ _) ≪≫
        (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (𝟙 y₃ ⊗ₘ ((𝟙 y₄ ⊗ₘ H) ≫ runit y₄)))) ◁ᵢ (sinkTopEmptyPast F G).symm =
      ((α_ _ _ _).symm ≪≫
          (sinkBottomPast F (assocInv y₃ y₄ (y₅ ⊗ y₆) ≫ (G ⊗ₘ 𝟙 (y₅ ⊗ y₆)) ≫ lunit (y₅ ⊗ y₆))).symm ▷ᵢ H ≪≫ α_ _ _ _) ≪≫
        (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (assocInv y₃ y₄ (y₅ ⊗ y₆) ≫ (G ⊗ₘ 𝟙 (y₅ ⊗ y₆)) ≫ lunit (y₅ ⊗ y₆)))) ◁ᵢ
          (sinkTopEmptyPast F H).symm ≪≫
        ((α_ _ _ _).symm ≪≫ (tlComp₂₂ y₁ (tlComp₂₂Top y₂ (sinkTopEmptyPast G H).symm)) ▷ᵢ F ≪≫ α_ _ _ _) := by
  apply Iso.ext
  rw [← Iso.inv_eq_inv]
  simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv]
  have L := sigma_hexagon_sink_rest F (sinkTopEmptyPast G H) (𝟙 (unitObj B))
  exact CastConj.square_of_castConj_W_eq
    (CastConj.comp (CastConj.comp (CastConj.whiskerLeft_congr rfl (CastConj.sinkBottomPast_wrap_vs_top F G))
        ((CastConj.assoc_spelling₂' (CastConj.refl (sinkBottomPast F (𝟙 y₃ ⊗ₘ ((𝟙 y₄ ⊗ₘ H) ≫ runit y₄))).hom)
          (Category.comp_id G)).of_eq (by simp only [Category.assoc])))
      (CastConj.whiskerLeft_congr rfl ((CastConj.wrap_unit (sinkTopEmptyPast G H).hom).of_both (CastConj.refl _))))
    (CastConj.comp (CastConj.comp ((CastConj.tlComp₂₂Top_vs_bottom F (sinkTopEmptyPast G H)).of_eq (by simp only [Category.assoc]))
        (CastConj.whiskerLeft_congr rfl (CastConj.sinkBottomPast_wrap_vs_top F H)))
      ((CastConj.assoc_spelling₂'
        (CastConj.refl (sinkBottomPast F (assocInv y₃ y₄ (y₅ ⊗ y₆) ≫ (G ⊗ₘ 𝟙 (y₅ ⊗ y₆)) ≫ lunit (y₅ ⊗ y₆))).hom)
        (Category.comp_id H)).of_eq (by simp only [Category.assoc])))
    (by simpa only [Category.assoc] using L.symm)
/-- `sigma_hexagon_sink_top_iso` with every cell inverted: `G` passes `F` (top-empty), `H` passes `F` (bottom carry), `H` passes `G`
(top-empty), against `H` passes `G` carried under `F`'s strands, `H` passes `F` (top-empty), `G` passes `F` (bottom carry). -/
theorem sigma_hexagon_sink_top_inv {y₁ y₂ y₃ y₄ y₅ y₆ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (G : y₃ ⊗ y₄ ⟶ unitObj B)
    (H : y₅ ⊗ y₆ ⟶ unitObj B) :
    (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (𝟙 y₃ ⊗ₘ ((𝟙 y₄ ⊗ₘ H) ≫ runit y₄)))) ◁ (sinkTopEmptyPast F G).hom ≫
        (α_ _ _ _).inv ≫ (sinkBottomPast F (𝟙 y₃ ⊗ₘ ((𝟙 y₄ ⊗ₘ H) ≫ runit y₄))).hom ▷ G ≫ (α_ _ _ _).hom ≫
        (assocInv y₁ y₂ (y₃ ⊗ (y₄ ⊗ (y₅ ⊗ y₆))) ≫ (F ⊗ₘ 𝟙 (y₃ ⊗ (y₄ ⊗ (y₅ ⊗ y₆)))) ≫ lunit (y₃ ⊗ (y₄ ⊗ (y₅ ⊗ y₆)))) ◁
          (sinkTopEmptyPast G H).hom =
      (α_ _ _ _).inv ≫ (tlComp₂₂ y₁ (tlComp₂₂Top y₂ (sinkTopEmptyPast G H).symm)).inv ▷ F ≫ (α_ _ _ _).hom ≫
        (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (assocInv y₃ y₄ (y₅ ⊗ y₆) ≫ (G ⊗ₘ 𝟙 (y₅ ⊗ y₆)) ≫ lunit (y₅ ⊗ y₆)))) ◁ (sinkTopEmptyPast F H).hom ≫
        (α_ _ _ _).inv ≫
          (sinkBottomPast F (assocInv y₃ y₄ (y₅ ⊗ y₆) ≫ (G ⊗ₘ 𝟙 (y₅ ⊗ y₆)) ≫ lunit (y₅ ⊗ y₆))).hom ▷ H ≫ (α_ _ _ _).hom := by
  have h := congrArg Iso.inv (sigma_hexagon_sink_top_iso F G H)
  simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv, Category.assoc] at h
  exact h

end Cattrace
