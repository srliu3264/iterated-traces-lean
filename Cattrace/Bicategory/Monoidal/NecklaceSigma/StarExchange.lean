import Cattrace.Bicategory.Monoidal.NecklaceSigma.BraidFaces

/-!
# The Σ-commutation library, part 13: the role exchange across the braid of the two events' bundles (`star_exchange`)
(G4 second hand, 2026-10-31; G3 hand K5B's FACE_REQUEST (i) for lcgRemA's `Lcj1CStep16`/`PentLnAStep11` heads 3, 4, 5, 8, 9.) Two
κ-runs swap the same two events, but on side A the first event `k₁` is the mover (the Σ-atom `srcBottomPast`/`blockInterchange k₁ …`
read from "partner first" to "mover first") and on side B the second event `k₂` is the mover; between the two sides the two events'
bundles have crossed (the pair's jump word). The flat core is the kit's `CastConj.sigma_past_cross_bundles f g` (SigmaPastCross):
`Σ_{f,g} ▷ b_{X',Y'} ≈ b_{X,Y} ◁ Σ_{g,f}⁻¹`, both cells in the SAME time order ("g then f" → "f then g") — the braid does not change the
order of the events, so side A's atom enters in the orientation `(interchanger k₁ g).inv` and side B's in `(interchanger k₂ f).hom`.
Each mover carries its own nest (`preA`, `preB`: the strands between the event and its bundle's top), which on the other side are inside
the partner letter (`f = nestHom preA k₁`, `g = nestHom preB k₂`); the engine's atoms enter by their five C1 rows, the crossing letters by
`HEq` to the flat braids; the lift to the nests by `sigma_nest_heq_inv` / `sigma_nest_heq` and `braidSlide_nest_lift`, as `star_core_g`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

open Cattrace.CastConj Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- **`star_exchange`**: side A's atom `σ_A` (mover `k₁` under the nest `preA`, partner `nestHom preB k₂`, read "partner first → mover
first", `hσ₁` against `(interchanger k₁ (nestHom preB k₂)).inv`) followed by the crossing `c'` of the two bundles, against the crossing `c`
followed by side B's atom `σ_B` (mover `k₂` under `preB`, partner `nestHom preA k₁`, `hσ₂` against `(interchanger k₂ (nestHom preA k₁)).hom`),
under the common nest `P`. `sigma_past_cross_bundles (nestHom preA k₁) (nestHom preB k₂)` lifted to the nests. -/
theorem star_exchange (P preA preB : List B) {X X' Y Y' : B} (k₁ : X ⟶ X') (k₂ : Y ⟶ Y')
    {Y₁ Z₁ Z₁' V₁ : B} {a₁ : Y₁ ⟶ Z₁} {b₁ : Z₁ ⟶ V₁} {a₁' : Y₁ ⟶ Z₁'} {b₁' : Z₁' ⟶ V₁} (σ_A : a₁ ≫ b₁ ≅ a₁' ≫ b₁')
    (hY₁ : Y₁ = X ⊗ nestObj preB Y) (hV₁ : V₁ = X' ⊗ nestObj preB Y')
    (hs₁ : HEq (a₁ ≫ b₁) ((𝟙 X ⊗ₘ nestHom preB k₂) ≫ (k₁ ⊗ₘ 𝟙 (nestObj preB Y'))))
    (ht₁ : HEq (a₁' ≫ b₁') ((k₁ ⊗ₘ 𝟙 (nestObj preB Y)) ≫ (𝟙 X' ⊗ₘ nestHom preB k₂)))
    (hσ₁ : HEq σ_A.hom (interchanger k₁ (nestHom preB k₂)).inv)
    {Y₂ Z₂ Z₂' V₂ : B} {a₂ : Y₂ ⟶ Z₂} {b₂ : Z₂ ⟶ V₂} {a₂' : Y₂ ⟶ Z₂'} {b₂' : Z₂' ⟶ V₂} (σ_B : a₂ ≫ b₂ ≅ a₂' ≫ b₂')
    (hY₂ : Y₂ = Y ⊗ nestObj preA X) (hV₂ : V₂ = Y' ⊗ nestObj preA X')
    (hs₂ : HEq (a₂ ≫ b₂) ((k₂ ⊗ₘ 𝟙 (nestObj preA X)) ≫ (𝟙 Y' ⊗ₘ nestHom preA k₁)))
    (ht₂ : HEq (a₂' ≫ b₂') ((𝟙 Y ⊗ₘ nestHom preA k₁) ≫ (k₂ ⊗ₘ 𝟙 (nestObj preA X'))))
    (hσ₂ : HEq σ_B.hom (interchanger k₂ (nestHom preA k₁)).hom)
    (c : nestObj preA Y₁ ⟶ nestObj preB Y₂) (hc : HEq c (braid (nestObj preA X) (nestObj preB Y)))
    (c' : nestObj preA V₁ ⟶ nestObj preB V₂) (hc' : HEq c' (braid (nestObj preA X') (nestObj preB Y'))) :
    CastConj ((nestComp₂₂ P (nestComp₂₂ preA σ_A)).hom ▷ nestHom P c')
      (nestHom P c ◁ (nestComp₂₂ P (nestComp₂₂ preB σ_B)).hom) := by
  refine braidSlide_nest_lift P _ _ _ _ ?_
  obtain ⟨H₁, Hs₁, Ht₁⟩ := sigma_nest_heq_inv preA k₁ (nestHom preB k₂) hY₁ hV₁ ht₁ hs₁ hσ₁
  obtain ⟨H₂, Hs₂, Ht₂⟩ := sigma_nest_heq preB k₂ (nestHom preA k₁) hY₂ hV₂ hs₂ ht₂ hσ₂
  have hW₁ : nestObj preA X ⊗ nestObj preB Y = nestObj preA Y₁ :=
    (nestObj_tensor preA _ _).trans (congrArg (nestObj preA) hY₁.symm)
  have hW₂ : nestObj preB Y ⊗ nestObj preA X = nestObj preB Y₂ :=
    (nestObj_tensor preB _ _).trans (congrArg (nestObj preB) hY₂.symm)
  have hW₁E : nestObj preA X' ⊗ nestObj preB Y' = nestObj preA V₁ :=
    (nestObj_tensor preA _ _).trans (congrArg (nestObj preA) hV₁.symm)
  have hW₂E : nestObj preB Y' ⊗ nestObj preA X' = nestObj preB V₂ :=
    (nestObj_tensor preB _ _).trans (congrArg (nestObj preB) hV₂.symm)
  have TFC := CastConj.sigma_past_cross_bundles (nestHom preA k₁) (nestHom preB k₂)
  rw [blockInterchange_hom_eq_interchanger_inv, blockInterchange_inv_eq_interchanger_hom] at TFC
  have TFC' := (TFC.whiskerLeft (eqToHom hW₁.symm)).whiskerRight (eqToHom hW₂E)
  have BR := CastConj.of_heq hW₁ hW₂E (heq_comp_congr hW₁ hW₁E hW₂E Ht₁.symm hc'.symm)
    (heq_comp_congr hW₁ hW₁E hW₂E Hs₁.symm hc'.symm)
    (heq_whiskerRight_congr hW₁ hW₁E hW₂E Ht₁.symm Hs₁.symm H₁.symm hc'.symm)
  have BL := CastConj.of_heq hW₁ hW₂E (heq_comp_congr hW₁ hW₂ hW₂E hc.symm Hs₂.symm)
    (heq_comp_congr hW₁ hW₂ hW₂E hc.symm Ht₂.symm)
    (heq_whiskerLeft_congr hW₁ hW₂ hW₂E hc.symm Hs₂.symm Ht₂.symm H₂.symm)
  have P₁ := (nestComp₂₂_castConj_nestMap₂ preA σ_A).whiskerRight c'
  have P₂ := (nestComp₂₂_castConj_nestMap₂ preB σ_B).whiskerLeft c
  exact (P₁.trans BR).of_both (P₂.trans (BL.trans TFC'))

end Cattrace.MonoidalBicategory
