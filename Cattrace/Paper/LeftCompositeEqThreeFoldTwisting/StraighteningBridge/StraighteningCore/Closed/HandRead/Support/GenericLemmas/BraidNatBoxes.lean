import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.GenericLemmas.Defs
import Cattrace.Paper.ShadowTriangleRotation

/-!
# Part H: the cube lemmas (4) `hsGen_braidNatTensorBoxes` and (5) `hsGen_braidNatCompBoxes` (bodies by group 3)

Statement text as in `GENERIC_LEMMAS.lean` (frozen); the body as spliced by `gen_generic.py` (BODIES, OPTS).
-/

universe u v w

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option linter.unusedVariables false

noncomputable section

/-- **`braidNat` at a tensor of two boxes = the two `Word.transport`s in sequence** (rung `hsL_B2`, row B2 `s2`): the hand's
`(braidNat (f ⊗ U) (g ⊗ U)).symm` equals, through the dictionaries, the engine's `box_across_cross` of `f` and of `g` across `⟦(Z₁ Z₂) ▷ (W₁ W₂)⟧`
(`Word.transport f`, `Word.transport g` with the `mapId` bookkeeping of the box forms; splice kind 2→2 each). -/
theorem hsGen_braidNatTensorBoxes (Z₁ Z₂ W₁ W₂ : B) (f : Z₁ ⟶ Z₁) (g : W₁ ⟶ W₁) :
    (hsGenBoxesHand Z₁ Z₂ W₁ W₂ f g).hom ≫ (hsGenBoxesDict1 Z₁ Z₂ W₁ W₂ f g).hom =
      (hsGenBoxesDict0 Z₁ Z₂ W₁ W₂ f g).hom ≫ (hsGenBoxesStep1 Z₁ Z₂ W₁ W₂ f g ≪≫ hsGenBoxesStep2 Z₁ Z₂ W₁ W₂ f g).hom := by
  -- the splittings of the strand 1-cells, as the engine's `mapId` fixes read them
  have hcF : (ρ_ (f ⊗ₘ 𝟙 Z₂)).symm ≪≫ whiskerLeftIso (f ⊗ₘ 𝟙 Z₂) ((tensorFun B).mapId (Z₁, Z₂)).symm = ((tensorFun B).map₂Iso (Iso.prod (ρ_ f).symm (λ_ (𝟙 Z₂)).symm) ≪≫ (tensorFun B).mapComp (f ×ₘ 𝟙 Z₂) (𝟙 Z₁ ×ₘ 𝟙 Z₂)) := by
    rw [show ((tensorFun B).map₂Iso (Iso.prod (ρ_ f).symm (λ_ (𝟙 Z₂)).symm) ≪≫ (tensorFun B).mapComp (f ×ₘ 𝟙 Z₂) (𝟙 Z₁ ×ₘ 𝟙 Z₂)) = (blockUnitMerge f (𝟙 Z₂)).symm from by ext; simp [blockUnitMerge]]
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
    rw [← cancel_mono (blockUnitMerge f (𝟙 Z₂)).hom, Category.assoc, rightUnitor_inv_mapId_blockUnitMerge_id, Iso.inv_hom_id]
  have hcG : (λ_ (g ⊗ₘ 𝟙 W₂)).symm ≪≫ whiskerRightIso ((tensorFun B).mapId (W₁, W₂)).symm (g ⊗ₘ 𝟙 W₂) = ((tensorFun B).map₂Iso (Iso.prod (λ_ g).symm (ρ_ (𝟙 W₂)).symm) ≪≫ (tensorFun B).mapComp (𝟙 W₁ ×ₘ 𝟙 W₂) (g ×ₘ 𝟙 W₂)) := by
    rw [show ((tensorFun B).map₂Iso (Iso.prod (λ_ g).symm (ρ_ (𝟙 W₂)).symm) ≪≫ (tensorFun B).mapComp (𝟙 W₁ ×ₘ 𝟙 W₂) (g ×ₘ 𝟙 W₂)) = (unitBlockMerge g (𝟙 W₂)).symm from by ext; simp [unitBlockMerge]]
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
    rw [← cancel_mono (unitBlockMerge g (𝟙 W₂)).hom, Category.assoc, leftUnitor_inv_mapId_unitBlockMerge_id, Iso.inv_hom_id]
  -- the hand's joint cell is the pasting of the engine's two transports (the three letters split, `squarePaste_hcomp` twice)
  have hJ : (compNat (compNat (assocInvNat f (𝟙 Z₂) (g ⊗ₘ 𝟙 W₂)) (braidNat (f ⊗ₘ 𝟙 Z₂) (g ⊗ₘ 𝟙 W₂))) (assocNat g (𝟙 W₂) (f ⊗ₘ 𝟙 Z₂))) = whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (ρ_ f).symm ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 Z₂)).symm ((tensorFun B).map₂Iso (Iso.prod (λ_ g).symm (ρ_ (𝟙 W₂)).symm) ≪≫ (tensorFun B).mapComp (𝟙 W₁ ×ₘ 𝟙 W₂) (g ×ₘ 𝟙 W₂))) ≪≫ (tensorFun B).mapComp (𝟙 Z₂ ×ₘ (𝟙 W₁ ⊗ₘ 𝟙 W₂)) (𝟙 Z₂ ×ₘ (g ⊗ₘ 𝟙 W₂)))) ≪≫ (tensorFun B).mapComp (f ×ₘ (𝟙 Z₂ ⊗ₘ (𝟙 W₁ ⊗ₘ 𝟙 W₂))) (𝟙 Z₁ ×ₘ (𝟙 Z₂ ⊗ₘ (g ⊗ₘ 𝟙 W₂)))) (((assocInv Z₁ Z₂ (W₁ ⊗ W₂)) ≫ (braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂))) ≫ (assoc W₁ W₂ (Z₁ ⊗ Z₂))) ≪≫ squarePaste (hsGenBoxesAux1 Z₁ Z₂ W₁ W₂ f g) (hsGenBoxesAux2 Z₁ Z₂ W₁ W₂ f g) ≪≫ whiskerLeftIso (((assocInv Z₁ Z₂ (W₁ ⊗ W₂)) ≫ (braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂))) ≫ (assoc W₁ W₂ (Z₁ ⊗ Z₂))) ((tensorFun B).map₂Iso (Iso.prod (λ_ g).symm ((tensorFun B).map₂Iso (Iso.prod (ρ_ (𝟙 W₂)).symm ((tensorFun B).map₂Iso (Iso.prod (ρ_ f).symm (λ_ (𝟙 Z₂)).symm) ≪≫ (tensorFun B).mapComp (f ×ₘ 𝟙 Z₂) (𝟙 Z₁ ×ₘ 𝟙 Z₂))) ≪≫ (tensorFun B).mapComp (𝟙 W₂ ×ₘ (f ⊗ₘ 𝟙 Z₂)) (𝟙 W₂ ×ₘ (𝟙 Z₁ ⊗ₘ 𝟙 Z₂)))) ≪≫ (tensorFun B).mapComp (𝟙 W₁ ×ₘ (𝟙 W₂ ⊗ₘ (f ⊗ₘ 𝟙 Z₂))) (g ×ₘ (𝟙 W₂ ⊗ₘ (𝟙 Z₁ ⊗ₘ 𝟙 Z₂)))).symm := by
    rw [assocInvNat_split (ρ_ f).symm (λ_ (𝟙 Z₂)).symm ((tensorFun B).map₂Iso (Iso.prod (λ_ g).symm (ρ_ (𝟙 W₂)).symm) ≪≫ (tensorFun B).mapComp (𝟙 W₁ ×ₘ 𝟙 W₂) (g ×ₘ 𝟙 W₂)), braidNat_split ((tensorFun B).map₂Iso (Iso.prod (ρ_ f).symm (λ_ (𝟙 Z₂)).symm) ≪≫ (tensorFun B).mapComp (f ×ₘ 𝟙 Z₂) (𝟙 Z₁ ×ₘ 𝟙 Z₂)) ((tensorFun B).map₂Iso (Iso.prod (λ_ g).symm (ρ_ (𝟙 W₂)).symm) ≪≫ (tensorFun B).mapComp (𝟙 W₁ ×ₘ 𝟙 W₂) (g ×ₘ 𝟙 W₂)),
      assocNat_split (λ_ g).symm (ρ_ (𝟙 W₂)).symm ((tensorFun B).map₂Iso (Iso.prod (ρ_ f).symm (λ_ (𝟙 Z₂)).symm) ≪≫ (tensorFun B).mapComp (f ×ₘ 𝟙 Z₂) (𝟙 Z₁ ×ₘ 𝟙 Z₂))]
    dsimp only [compNat]
    rw [squarePaste_hcomp ((tensorFun B).map₂Iso (Iso.prod (ρ_ f).symm ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 Z₂)).symm ((tensorFun B).map₂Iso (Iso.prod (λ_ g).symm (ρ_ (𝟙 W₂)).symm) ≪≫ (tensorFun B).mapComp (𝟙 W₁ ×ₘ 𝟙 W₂) (g ×ₘ 𝟙 W₂))) ≪≫ (tensorFun B).mapComp (𝟙 Z₂ ×ₘ (𝟙 W₁ ⊗ₘ 𝟙 W₂)) (𝟙 Z₂ ×ₘ (g ⊗ₘ 𝟙 W₂)))) ≪≫ (tensorFun B).mapComp (f ×ₘ (𝟙 Z₂ ⊗ₘ (𝟙 W₁ ⊗ₘ 𝟙 W₂))) (𝟙 Z₁ ×ₘ (𝟙 Z₂ ⊗ₘ (g ⊗ₘ 𝟙 W₂)))) ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (ρ_ f).symm (λ_ (𝟙 Z₂)).symm) ≪≫ (tensorFun B).mapComp (f ×ₘ 𝟙 Z₂) (𝟙 Z₁ ×ₘ 𝟙 Z₂)) ((tensorFun B).map₂Iso (Iso.prod (λ_ g).symm (ρ_ (𝟙 W₂)).symm) ≪≫ (tensorFun B).mapComp (𝟙 W₁ ×ₘ 𝟙 W₂) (g ×ₘ 𝟙 W₂))) ≪≫ (tensorFun B).mapComp ((f ⊗ₘ 𝟙 Z₂) ×ₘ (𝟙 W₁ ⊗ₘ 𝟙 W₂)) ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ×ₘ (g ⊗ₘ 𝟙 W₂))) ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (λ_ g).symm (ρ_ (𝟙 W₂)).symm) ≪≫ (tensorFun B).mapComp (𝟙 W₁ ×ₘ 𝟙 W₂) (g ×ₘ 𝟙 W₂)) ((tensorFun B).map₂Iso (Iso.prod (ρ_ f).symm (λ_ (𝟙 Z₂)).symm) ≪≫ (tensorFun B).mapComp (f ×ₘ 𝟙 Z₂) (𝟙 Z₁ ×ₘ 𝟙 Z₂))) ≪≫ (tensorFun B).mapComp ((𝟙 W₁ ⊗ₘ 𝟙 W₂) ×ₘ (f ⊗ₘ 𝟙 Z₂)) ((g ⊗ₘ 𝟙 W₂) ×ₘ (𝟙 Z₁ ⊗ₘ 𝟙 Z₂))) (assocInvNat f (𝟙 Z₂) (𝟙 W₁ ⊗ₘ 𝟙 W₂)) (assocInvNat (𝟙 Z₁) (𝟙 Z₂) (g ⊗ₘ 𝟙 W₂)) (braidNat (f ⊗ₘ 𝟙 Z₂) (𝟙 W₁ ⊗ₘ 𝟙 W₂)) (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (g ⊗ₘ 𝟙 W₂))]
    rw [squarePaste_hcomp ((tensorFun B).map₂Iso (Iso.prod (ρ_ f).symm ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 Z₂)).symm ((tensorFun B).map₂Iso (Iso.prod (λ_ g).symm (ρ_ (𝟙 W₂)).symm) ≪≫ (tensorFun B).mapComp (𝟙 W₁ ×ₘ 𝟙 W₂) (g ×ₘ 𝟙 W₂))) ≪≫ (tensorFun B).mapComp (𝟙 Z₂ ×ₘ (𝟙 W₁ ⊗ₘ 𝟙 W₂)) (𝟙 Z₂ ×ₘ (g ⊗ₘ 𝟙 W₂)))) ≪≫ (tensorFun B).mapComp (f ×ₘ (𝟙 Z₂ ⊗ₘ (𝟙 W₁ ⊗ₘ 𝟙 W₂))) (𝟙 Z₁ ×ₘ (𝟙 Z₂ ⊗ₘ (g ⊗ₘ 𝟙 W₂)))) ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (λ_ g).symm (ρ_ (𝟙 W₂)).symm) ≪≫ (tensorFun B).mapComp (𝟙 W₁ ×ₘ 𝟙 W₂) (g ×ₘ 𝟙 W₂)) ((tensorFun B).map₂Iso (Iso.prod (ρ_ f).symm (λ_ (𝟙 Z₂)).symm) ≪≫ (tensorFun B).mapComp (f ×ₘ 𝟙 Z₂) (𝟙 Z₁ ×ₘ 𝟙 Z₂))) ≪≫ (tensorFun B).mapComp ((𝟙 W₁ ⊗ₘ 𝟙 W₂) ×ₘ (f ⊗ₘ 𝟙 Z₂)) ((g ⊗ₘ 𝟙 W₂) ×ₘ (𝟙 Z₁ ⊗ₘ 𝟙 Z₂))) ((tensorFun B).map₂Iso (Iso.prod (λ_ g).symm ((tensorFun B).map₂Iso (Iso.prod (ρ_ (𝟙 W₂)).symm ((tensorFun B).map₂Iso (Iso.prod (ρ_ f).symm (λ_ (𝟙 Z₂)).symm) ≪≫ (tensorFun B).mapComp (f ×ₘ 𝟙 Z₂) (𝟙 Z₁ ×ₘ 𝟙 Z₂))) ≪≫ (tensorFun B).mapComp (𝟙 W₂ ×ₘ (f ⊗ₘ 𝟙 Z₂)) (𝟙 W₂ ×ₘ (𝟙 Z₁ ⊗ₘ 𝟙 Z₂)))) ≪≫ (tensorFun B).mapComp (𝟙 W₁ ×ₘ (𝟙 W₂ ⊗ₘ (f ⊗ₘ 𝟙 Z₂))) (g ×ₘ (𝟙 W₂ ⊗ₘ (𝟙 Z₁ ⊗ₘ 𝟙 Z₂)))) _ _ (assocNat (𝟙 W₁) (𝟙 W₂) (f ⊗ₘ 𝟙 Z₂)) (assocNat g (𝟙 W₂) (𝟙 Z₁ ⊗ₘ 𝟙 Z₂))]
    rfl
  -- the tensorators at the two ends are the dictionaries' merges followed by the engine's `mapId` fixes
  have hE1 : (blockUnitMerge f (𝟙 Z₂ ⊗ₘ (g ⊗ₘ 𝟙 W₂))).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) (((tensorFun B).mapId (Z₂, (W₁ ⊗ W₂))).symm ≪≫ tlWhisk Z₂ (((tensorFun B).mapId (W₁, W₂)).symm)))) (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (g ⊗ₘ 𝟙 W₂))) = ((tensorFun B).map₂Iso (Iso.prod (ρ_ f).symm ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 Z₂)).symm ((tensorFun B).map₂Iso (Iso.prod (λ_ g).symm (ρ_ (𝟙 W₂)).symm) ≪≫ (tensorFun B).mapComp (𝟙 W₁ ×ₘ 𝟙 W₂) (g ×ₘ 𝟙 W₂))) ≪≫ (tensorFun B).mapComp (𝟙 Z₂ ×ₘ (𝟙 W₁ ⊗ₘ 𝟙 W₂)) (𝟙 Z₂ ×ₘ (g ⊗ₘ 𝟙 W₂)))) ≪≫ (tensorFun B).mapComp (f ×ₘ (𝟙 Z₂ ⊗ₘ (𝟙 W₁ ⊗ₘ 𝟙 W₂))) (𝟙 Z₁ ×ₘ (𝟙 Z₂ ⊗ₘ (g ⊗ₘ 𝟙 W₂)))) := by
    rw [blockUnitMerge_symm_fix, lunit_inv_mapId_split, hcG]
    rfl
  have hE2 : (unitBlockMerge g (𝟙 W₂ ⊗ₘ (f ⊗ₘ 𝟙 Z₂))).symm ≪≫ whiskerLeftIso (𝟙 W₁ ⊗ₘ (𝟙 W₂ ⊗ₘ (f ⊗ₘ 𝟙 Z₂))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl g) (((tensorFun B).mapId (W₂, (Z₁ ⊗ Z₂))).symm ≪≫ tlWhisk W₂ (((tensorFun B).mapId (Z₁, Z₂)).symm)))) = ((tensorFun B).map₂Iso (Iso.prod (λ_ g).symm ((tensorFun B).map₂Iso (Iso.prod (ρ_ (𝟙 W₂)).symm ((tensorFun B).map₂Iso (Iso.prod (ρ_ f).symm (λ_ (𝟙 Z₂)).symm) ≪≫ (tensorFun B).mapComp (f ×ₘ 𝟙 Z₂) (𝟙 Z₁ ×ₘ 𝟙 Z₂))) ≪≫ (tensorFun B).mapComp (𝟙 W₂ ×ₘ (f ⊗ₘ 𝟙 Z₂)) (𝟙 W₂ ×ₘ (𝟙 Z₁ ⊗ₘ 𝟙 Z₂)))) ≪≫ (tensorFun B).mapComp (𝟙 W₁ ×ₘ (𝟙 W₂ ⊗ₘ (f ⊗ₘ 𝟙 Z₂))) (g ×ₘ (𝟙 W₂ ⊗ₘ (𝟙 Z₁ ⊗ₘ 𝟙 Z₂)))) := by
    rw [unitBlockMerge_symm_fix, runit_inv_mapId_split, hcF]
    rfl
  -- the fixes move next to their transports
  have hK : whiskerRightIso ((blockUnitMerge f (𝟙 Z₂ ⊗ₘ (g ⊗ₘ 𝟙 W₂))).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) (((tensorFun B).mapId (Z₂, (W₁ ⊗ W₂))).symm ≪≫ tlWhisk Z₂ (((tensorFun B).mapId (W₁, W₂)).symm)))) (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (g ⊗ₘ 𝟙 W₂)))) (((assocInv Z₁ Z₂ (W₁ ⊗ W₂)) ≫ (braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂))) ≫ (assoc W₁ W₂ (Z₁ ⊗ Z₂))) ≪≫ squarePaste (hsGenBoxesAux1 Z₁ Z₂ W₁ W₂ f g) (hsGenBoxesAux2 Z₁ Z₂ W₁ W₂ f g) ≪≫
        whiskerLeftIso (((assocInv Z₁ Z₂ (W₁ ⊗ W₂)) ≫ (braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂))) ≫ (assoc W₁ W₂ (Z₁ ⊗ Z₂))) ((unitBlockMerge g (𝟙 W₂ ⊗ₘ (f ⊗ₘ 𝟙 Z₂))).symm ≪≫ whiskerLeftIso (𝟙 W₁ ⊗ₘ (𝟙 W₂ ⊗ₘ (f ⊗ₘ 𝟙 Z₂))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl g) (((tensorFun B).mapId (W₂, (Z₁ ⊗ Z₂))).symm ≪≫ tlWhisk W₂ (((tensorFun B).mapId (Z₁, Z₂)).symm))))).symm =
      whiskerRightIso (blockUnitMerge f (𝟙 Z₂ ⊗ₘ (g ⊗ₘ 𝟙 W₂))).symm (((assocInv Z₁ Z₂ (W₁ ⊗ W₂)) ≫ (braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂))) ≫ (assoc W₁ W₂ (Z₁ ⊗ Z₂))) ≪≫ squarePaste (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) (((tensorFun B).mapId (Z₂, (W₁ ⊗ W₂))).symm ≪≫ tlWhisk Z₂ (((tensorFun B).mapId (W₁, W₂)).symm)))) (((assocInv Z₁ Z₂ (W₁ ⊗ W₂)) ≫ (braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂))) ≫ (assoc W₁ W₂ (Z₁ ⊗ Z₂))) ≪≫ (hsGenBoxesAux1 Z₁ Z₂ W₁ W₂ f g)) ((hsGenBoxesAux2 Z₁ Z₂ W₁ W₂ f g) ≪≫ whiskerLeftIso (((assocInv Z₁ Z₂ (W₁ ⊗ W₂)) ≫ (braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂))) ≫ (assoc W₁ W₂ (Z₁ ⊗ Z₂))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl g) (((tensorFun B).mapId (W₂, (Z₁ ⊗ Z₂))).symm ≪≫ tlWhisk W₂ (((tensorFun B).mapId (Z₁, Z₂)).symm)))).symm) ≪≫
        whiskerLeftIso (((assocInv Z₁ Z₂ (W₁ ⊗ W₂)) ≫ (braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂))) ≫ (assoc W₁ W₂ (Z₁ ⊗ Z₂))) (unitBlockMerge g (𝟙 W₂ ⊗ₘ (f ⊗ₘ 𝟙 Z₂))) := by
    rw [squarePaste_whiskerRight_fst ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) (((tensorFun B).mapId (Z₂, (W₁ ⊗ W₂))).symm ≪≫ tlWhisk Z₂ (((tensorFun B).mapId (W₁, W₂)).symm)))) (hsGenBoxesAux1 Z₁ Z₂ W₁ W₂ f g) _,
      squarePaste_whiskerLeft_snd (hsGenBoxesAux1 Z₁ Z₂ W₁ W₂ f g) (hsGenBoxesAux2 Z₁ Z₂ W₁ W₂ f g) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl g) (((tensorFun B).mapId (W₂, (Z₁ ⊗ Z₂))).symm ≪≫ tlWhisk W₂ (((tensorFun B).mapId (Z₁, Z₂)).symm)))).symm]
    ext
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom, whiskerRightIso_inv,
      whiskerLeftIso_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [← hE1, ← hE2, hK] at hJ
  -- the hand side, conjugated by the dictionaries' merges, is the inverse of the joint cell
  rw [← Iso.inv_comp_eq]
  have hL : (hsGenBoxesDict0 Z₁ Z₂ W₁ W₂ f g).inv ≫ (hsGenBoxesHand Z₁ Z₂ W₁ W₂ f g).hom ≫ (hsGenBoxesDict1 Z₁ Z₂ W₁ W₂ f g).hom =
      𝟙 _ ⊗≫ (((assocInv Z₁ Z₂ (W₁ ⊗ W₂)) ≫ (braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂))) ≫ (assoc W₁ W₂ (Z₁ ⊗ Z₂))) ◁ (unitBlockMerge g (𝟙 W₂ ⊗ₘ (f ⊗ₘ 𝟙 Z₂))).hom ⊗≫ (compNat (compNat (assocInvNat f (𝟙 Z₂) (g ⊗ₘ 𝟙 W₂)) (braidNat (f ⊗ₘ 𝟙 Z₂) (g ⊗ₘ 𝟙 W₂))) (assocNat g (𝟙 W₂) (f ⊗ₘ 𝟙 Z₂))).inv ⊗≫ (blockUnitMerge f (𝟙 Z₂ ⊗ₘ (g ⊗ₘ 𝟙 W₂))).inv ▷ (((assocInv Z₁ Z₂ (W₁ ⊗ W₂)) ≫ (braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂))) ≫ (assoc W₁ W₂ (Z₁ ⊗ Z₂))) ⊗≫ 𝟙 _ := by
    simp only [hsGenBoxesDict0, hsGenBoxesHand, hsGenBoxesDict1, compNat, bicategoricalComp, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id]
    bicategory
  rw [hL, hJ]
  simp only [hsGenBoxesStep1, hsGenBoxesStep2, squarePaste, bicategoricalComp, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id, whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight_assoc,
    whiskerLeft_inv_hom_assoc, inv_hom_whiskerRight_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  bicategory

/-- **`braidNat` at a composite of boxes = the `Word.transport`s in sequence** (rung `hsL_D3`, row D3 [G4] `(braidNat (𝟙 A*) (P ≫ g)).inv`
against the engine's four `box_across_cross`; stated for two boxes, the four follow by iteration). -/
theorem hsGen_braidNatCompBoxes (V X : B) (p q : X ⟶ X) :
    (hsGenCompHand V X p q).hom = (hsGenCompStep1 V X p q ≪≫ hsGenCompStep2 V X p q).hom := by
  have h1 : hsGenCompAux1 V X p q = braidNat (𝟙 V) p := rfl
  have h2 : hsGenCompAux2 V X p q = braidNat (𝟙 V) q := rfl
  rw [hsGenCompHand, braidNat_two_events']
  simp only [hsGenCompStep1, hsGenCompStep2, h1, h2, squarePaste, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc, hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc, whiskerLeft_hom_inv,
    whiskerLeft_inv_hom, hom_inv_whiskerRight, inv_hom_whiskerRight, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id]
  bicategory

end

end TwoDualizableData

end Cattrace
