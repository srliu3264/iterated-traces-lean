import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPeel
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPass
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevSlotForms
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevUnitTensorPent
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevBoxLHS
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevExtractEq
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkPreCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCellsComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonCellPentRev
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevSlotLift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesPentShift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesBridges
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesLiftCubes
import Cattrace.Bicategory.Monoidal.ModificationAxioms
import Cattrace.Bicategory.Monoidal.SlotUnitForms
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

/-!
# The two-factor front at a prefix extended by `a•` (G1, step (E), B2)

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). The brick (B2) of the core identity, moved out of
`SortBotLevelsCoevPeel` so that the front calculus there lands without it. Its proof needs Stay's `λ` against the pentagon for `L•`
(`SortBotLevelsCoevUnitTensorPent.lunitInvTensor_tensor_weak`, (W2)). Source: Campbell–Ponto, proof of Proposition 6.11.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-! ### Helpers for (B2) (G3 hand DC). Private; the two routes of B2′ are reduced to a common form by letter:
`L•`-cells by (α) `lunitInv_front_assocInv_dc`, `C`-cells by (β) `regroup_pass_dc`, the double slot pass by `double_slot_pass_dc`. -/

open scoped CategoryTheory.Pseudofunctor.StrongTrans in
/-- (weak twin of SlotUnitForms/Modif `lunitInvNaturality_id`, whose section is quasistrict-bound; the same generic proof) -/
private theorem lunitInvNaturalityWeak_id_dc (X : B) :
    lunitInvNaturalityWeak (𝟙 X) =
      unitSwapIso (Iso.refl (𝟙 X)) ((tensorFun B).mapId (unitObj B, X)) (lunitInv X) := by
  have h := (lunitEquiv B).inv.naturality_id X
  simp only [Pseudofunctor.comp_mapId, Pseudofunctor.id_mapId] at h
  have e : (tensorFun B).map₂Iso ((Bicategory.Prod.sectR (unitObj B) B).mapId X) = Iso.refl _ := by
    ext
    show (tensorFun B).map₂ (eqToHom rfl) = _
    rw [eqToHom_refl, PrelaxFunctor.map₂_id]; rfl
  rw [e] at h
  erw [Iso.trans_hom, Iso.refl_hom, Category.id_comp, Iso.refl_hom, id_whiskerRight, Category.id_comp] at h
  ext
  rw [unitSwapIso_hom, Iso.refl_hom, id_whiskerRight, Category.id_comp,
    ← cancel_mono (lunitInv X ◁ ((tensorFun B).mapId (unitObj B, X)).hom)]
  simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
  exact h

section Alpha

variable (u t T : B)

/-- (α) the pure-`L•` identity: the three `L•`-cells of the left route (`lunitInvTensor u t` in the strand `T`, `lunitInvTensor (u⊗t) T`,
the naturality of `L•` at `a•`) equal the `L•`-cells of the right route (`k6Gen (L•_u) t T`, `lunitInvTensor u (t⊗T)`) followed by
`prefixRegroupNoF (Bx := I)`'s two `a•`-cells inverted. -/
private theorem lunitInv_front_assocInv_dc :
    (𝟙 _ ⊗≫ assocInv u t T ◁ ((tensorFun B).map₂ ((lunitInvTensor u t).hom ×ₘ 𝟙 (𝟙 T)) ≫
          (tensorRightComp (lunitInv (u ⊗ t)) (assocInv (unitObj B) u t) T).inv) ⊗≫
        assocInv u t T ◁ ((lunitInvTensor (u ⊗ t) T).hom ▷ (assocInv (unitObj B) u t ⊗ₘ 𝟙 T)) ⊗≫
        (lunitInvNaturalityWeak (assocInv u t T)).hom ▷ (assocInv (unitObj B) (u ⊗ t) T ≫ (assocInv (unitObj B) u t ⊗ₘ 𝟙 T)) ⊗≫ 𝟙 _ :
      assocInv u t T ≫ ((lunitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ⟶
        lunitInv (u ⊗ (t ⊗ T)) ≫ (𝟙 (unitObj B) ⊗ₘ assocInv u t T) ≫ assocInv (unitObj B) (u ⊗ t) T ≫
          (assocInv (unitObj B) u t ⊗ₘ 𝟙 T)) =
      𝟙 _ ⊗≫ (k6Gen (lunitInv u) t T).hom ⊗≫
        (lunitInvTensor u (t ⊗ T)).hom ▷ assocInv (unitObj B ⊗ u) t T ⊗≫
        lunitInv (u ⊗ (t ⊗ T)) ◁ ((assocInv (unitObj B) u (t ⊗ T) ≫ assocInv (unitObj B ⊗ u) t T) ◁
          (whiskerRightEquivCounit (assocUnit (unitObj B) u t).symm T).inv) ⊗≫
        lunitInv (u ⊗ (t ⊗ T)) ◁ ((pentShiftLeft (unitObj B) u t T).inv ▷ (assocInv (unitObj B) u t ⊗ₘ 𝟙 T)) ⊗≫ 𝟙 _ := by
  -- the right triangle of `a ⊣ a•`, solved for `a• ◁ η`
  have hTri : assocInv u t T ◁ (assocUnit u t T).hom =
      (ρ_ _).hom ≫ (λ_ _).inv ≫ (assocCounit u t T).inv ▷ assocInv u t T ≫ (α_ _ _ _).hom := by
    rw [← cancel_mono ((α_ _ _ _).inv ≫ (assocCounit u t T).hom ▷ assocInv u t T)]
    simp only [Category.assoc, assocUnit_assocCounit_right, Iso.hom_inv_id_assoc, inv_hom_whiskerRight, Category.comp_id]
  -- the naturality of `L•`'s square at the counit, and its value at the identity
  have hNat : (lunitInvNaturalityWeak (assocInv u t T ≫ assoc u t T)).hom =
      (assocCounit u t T).hom ▷ lunitInv (u ⊗ (t ⊗ T)) ≫ (lunitInvNaturalityWeak (𝟙 (u ⊗ (t ⊗ T)))).hom ≫
        lunitInv (u ⊗ (t ⊗ T)) ◁ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (unitObj B))) (assocCounit u t T))).inv := by
    rw [← cancel_mono (whiskerLeftIso (lunitInv (u ⊗ (t ⊗ T)))
      ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (unitObj B))) (assocCounit u t T)))).hom]
    simp only [whiskerLeftIso_hom, Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
    exact (lunitInvNat_natural (B := B) (assocCounit u t T).hom).symm
  calc _ = 𝟙 _ ⊗≫
        assocInv u t T ◁ (𝟙 _ ⊗≫ (tensorFun B).map₂ ((lunitInvTensor u t).hom ×ₘ 𝟙 (𝟙 T)) ⊗≫
          (tensorRightComp (lunitInv (u ⊗ t)) (assocInv (unitObj B) u t) T).inv ⊗≫
          (lunitInvTensor (u ⊗ t) T).hom ▷ (assocInv (unitObj B) u t ⊗ₘ 𝟙 T) ⊗≫ 𝟙 _ :
          (lunitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T ⟶
            lunitInv ((u ⊗ t) ⊗ T) ≫ assocInv (unitObj B) (u ⊗ t) T ≫ (assocInv (unitObj B) u t ⊗ₘ 𝟙 T)) ⊗≫
        (lunitInvNaturalityWeak (assocInv u t T)).hom ▷ (assocInv (unitObj B) (u ⊗ t) T ≫ (assocInv (unitObj B) u t ⊗ₘ 𝟙 T)) ⊗≫
        𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
        assocInv u t T ◁ (𝟙 _ ⊗≫ (assocUnit u t T).hom ▷ ((lunitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ⊗≫
          assoc u t T ◁ (assocInvNat (lunitInv u) (𝟙 t) (𝟙 T)).inv ⊗≫
          assoc u t T ◁ ((tensorIdRight (lunitInv u) t T).hom ▷ assocInv (unitObj B ⊗ u) t T) ⊗≫
          assoc u t T ◁ ((lunitInvTensor u (t ⊗ T)).hom ▷ assocInv (unitObj B ⊗ u) t T) ⊗≫
          (lunitInvNaturalityWeak (assoc u t T)).hom ▷ (assocInv (unitObj B) u (t ⊗ T) ≫ assocInv (unitObj B ⊗ u) t T) ⊗≫
          lunitInv ((u ⊗ t) ⊗ T) ◁ (lunitPentCell u t T).hom ⊗≫ 𝟙 _) ⊗≫
        (lunitInvNaturalityWeak (assocInv u t T)).hom ▷ (assocInv (unitObj B) (u ⊗ t) T ≫ (assocInv (unitObj B) u t ⊗ₘ 𝟙 T)) ⊗≫
        𝟙 _ := by
        rw [lunitInvTensor_tensor_weak]
    _ = 𝟙 _ ⊗≫ (assocInv u t T ◁ (assocUnit u t T).hom) ▷ ((lunitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ⊗≫
        (assocInv u t T ≫ assoc u t T) ◁ (k6Gen (lunitInv u) t T).hom ⊗≫
        (assocInv u t T ≫ assoc u t T) ◁ ((lunitInvTensor u (t ⊗ T)).hom ▷ assocInv (unitObj B ⊗ u) t T) ⊗≫
        assocInv u t T ◁ ((lunitInvNaturalityWeak (assoc u t T)).hom ▷ (assocInv (unitObj B) u (t ⊗ T) ≫ assocInv (unitObj B ⊗ u) t T)) ⊗≫
        assocInv u t T ◁ (lunitInv ((u ⊗ t) ⊗ T) ◁ (lunitPentCell u t T).hom) ⊗≫
        (lunitInvNaturalityWeak (assocInv u t T)).hom ▷ (assocInv (unitObj B) (u ⊗ t) T ≫ (assocInv (unitObj B) u t ⊗ₘ 𝟙 T)) ⊗≫
        𝟙 _ := by
        simp only [k6Gen, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ ((assocCounit u t T).inv ▷ (assocInv u t T ≫ ((lunitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T)) ≫
          (assocInv u t T ≫ assoc u t T) ◁
            ((k6Gen (lunitInv u) t T).hom ≫ (lunitInvTensor u (t ⊗ T)).hom ▷ assocInv (unitObj B ⊗ u) t T)) ⊗≫
        assocInv u t T ◁ ((lunitInvNaturalityWeak (assoc u t T)).hom ▷ (assocInv (unitObj B) u (t ⊗ T) ≫ assocInv (unitObj B ⊗ u) t T)) ⊗≫
        assocInv u t T ◁ (lunitInv ((u ⊗ t) ⊗ T) ◁ (lunitPentCell u t T).hom) ⊗≫
        (lunitInvNaturalityWeak (assocInv u t T)).hom ▷ (assocInv (unitObj B) (u ⊗ t) T ≫ (assocInv (unitObj B) u t ⊗ₘ 𝟙 T)) ⊗≫
        𝟙 _ := by
        rw [hTri]
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ ((k6Gen (lunitInv u) t T).hom ≫ (lunitInvTensor u (t ⊗ T)).hom ▷ assocInv (unitObj B ⊗ u) t T) ≫
          (assocCounit u t T).inv ▷
            ((lunitInv (u ⊗ (t ⊗ T)) ≫ assocInv (unitObj B) u (t ⊗ T)) ≫ assocInv (unitObj B ⊗ u) t T)) ⊗≫
        assocInv u t T ◁ ((lunitInvNaturalityWeak (assoc u t T)).hom ▷ (assocInv (unitObj B) u (t ⊗ T) ≫ assocInv (unitObj B ⊗ u) t T)) ⊗≫
        assocInv u t T ◁ (lunitInv ((u ⊗ t) ⊗ T) ◁ (lunitPentCell u t T).hom) ⊗≫
        (lunitInvNaturalityWeak (assocInv u t T)).hom ▷ (assocInv (unitObj B) (u ⊗ t) T ≫ (assocInv (unitObj B) u t ⊗ₘ 𝟙 T)) ⊗≫
        𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (k6Gen (lunitInv u) t T).hom ⊗≫ (lunitInvTensor u (t ⊗ T)).hom ▷ assocInv (unitObj B ⊗ u) t T ⊗≫
        (assocCounit u t T).inv ▷ (lunitInv (u ⊗ (t ⊗ T)) ≫ assocInv (unitObj B) u (t ⊗ T) ≫ assocInv (unitObj B ⊗ u) t T) ⊗≫
        assocInv u t T ◁ ((lunitInvNaturalityWeak (assoc u t T)).hom ▷ (assocInv (unitObj B) u (t ⊗ T) ≫ assocInv (unitObj B ⊗ u) t T)) ⊗≫
        ((assocInv u t T ≫ lunitInv ((u ⊗ t) ⊗ T)) ◁ (lunitPentCell u t T).hom ≫
          (lunitInvNaturalityWeak (assocInv u t T)).hom ▷ (assocInv (unitObj B) (u ⊗ t) T ≫ (assocInv (unitObj B) u t ⊗ₘ 𝟙 T))) ⊗≫
        𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (k6Gen (lunitInv u) t T).hom ⊗≫ (lunitInvTensor u (t ⊗ T)).hom ▷ assocInv (unitObj B ⊗ u) t T ⊗≫
        (assocCounit u t T).inv ▷ (lunitInv (u ⊗ (t ⊗ T)) ≫ assocInv (unitObj B) u (t ⊗ T) ≫ assocInv (unitObj B ⊗ u) t T) ⊗≫
        assocInv u t T ◁ ((lunitInvNaturalityWeak (assoc u t T)).hom ▷ (assocInv (unitObj B) u (t ⊗ T) ≫ assocInv (unitObj B ⊗ u) t T)) ⊗≫
        ((lunitInvNaturalityWeak (assocInv u t T)).hom ▷
            ((𝟙 (unitObj B) ⊗ₘ assoc u t T) ≫ assocInv (unitObj B) u (t ⊗ T) ≫ assocInv (unitObj B ⊗ u) t T) ≫
          (lunitInv (u ⊗ (t ⊗ T)) ≫ (𝟙 (unitObj B) ⊗ₘ assocInv u t T)) ◁ (lunitPentCell u t T).hom) ⊗≫
        𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (k6Gen (lunitInv u) t T).hom ⊗≫ (lunitInvTensor u (t ⊗ T)).hom ▷ assocInv (unitObj B ⊗ u) t T ⊗≫
        (assocCounit u t T).inv ▷ (lunitInv (u ⊗ (t ⊗ T)) ≫ assocInv (unitObj B) u (t ⊗ T) ≫ assocInv (unitObj B ⊗ u) t T) ⊗≫
        (assocInv u t T ◁ (lunitInvNaturalityWeak (assoc u t T)).hom ≫ (α_ _ _ _).inv ≫
            (lunitInvNaturalityWeak (assocInv u t T)).hom ▷ (𝟙 (unitObj B) ⊗ₘ assoc u t T)) ▷
          (assocInv (unitObj B) u (t ⊗ T) ≫ assocInv (unitObj B ⊗ u) t T) ⊗≫
        (lunitInv (u ⊗ (t ⊗ T)) ≫ (𝟙 (unitObj B) ⊗ₘ assocInv u t T)) ◁ (lunitPentCell u t T).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (k6Gen (lunitInv u) t T).hom ⊗≫ (lunitInvTensor u (t ⊗ T)).hom ▷ assocInv (unitObj B ⊗ u) t T ⊗≫
        (assocCounit u t T).inv ▷ (lunitInv (u ⊗ (t ⊗ T)) ≫ assocInv (unitObj B) u (t ⊗ T) ≫ assocInv (unitObj B ⊗ u) t T) ⊗≫
        ((α_ (assocInv u t T) (assoc u t T) (lunitInv (u ⊗ (t ⊗ T)))).inv ≫
            (lunitInvNaturalityWeak (assocInv u t T ≫ assoc u t T)).hom ≫
            lunitInv (u ⊗ (t ⊗ T)) ◁ (tensorLeftComp (unitObj B) (assocInv u t T) (assoc u t T)).inv ≫ (α_ _ _ _).inv) ▷
          (assocInv (unitObj B) u (t ⊗ T) ≫ assocInv (unitObj B ⊗ u) t T) ⊗≫
        (lunitInv (u ⊗ (t ⊗ T)) ≫ (𝟙 (unitObj B) ⊗ₘ assocInv u t T)) ◁ (lunitPentCell u t T).hom ⊗≫ 𝟙 _ := by
        rw [lunitInvNaturalityWeak_comp]
    _ = 𝟙 _ ⊗≫ (k6Gen (lunitInv u) t T).hom ⊗≫ (lunitInvTensor u (t ⊗ T)).hom ▷ assocInv (unitObj B ⊗ u) t T ⊗≫
        ((assocCounit u t T).inv ≫ (assocCounit u t T).hom) ▷
          (lunitInv (u ⊗ (t ⊗ T)) ≫ assocInv (unitObj B) u (t ⊗ T) ≫ assocInv (unitObj B ⊗ u) t T) ⊗≫
        lunitInv (u ⊗ (t ⊗ T)) ◁ ((((tensorFun B).mapId (unitObj B, u ⊗ (t ⊗ T))).inv ≫
            ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (unitObj B))) (assocCounit u t T))).inv ≫
            (tensorLeftComp (unitObj B) (assocInv u t T) (assoc u t T)).inv) ▷
          (assocInv (unitObj B) u (t ⊗ T) ≫ assocInv (unitObj B ⊗ u) t T)) ⊗≫
        (lunitInv (u ⊗ (t ⊗ T)) ≫ (𝟙 (unitObj B) ⊗ₘ assocInv u t T)) ◁ (lunitPentCell u t T).hom ⊗≫ 𝟙 _ := by
        rw [hNat, lunitInvNaturalityWeak_id_dc, unitSwapIso_hom]
        simp only [Iso.refl_hom, id_whiskerRight, Category.id_comp]
        bicategory
    _ = 𝟙 _ ⊗≫ (k6Gen (lunitInv u) t T).hom ⊗≫ (lunitInvTensor u (t ⊗ T)).hom ▷ assocInv (unitObj B ⊗ u) t T ⊗≫
        lunitInv (u ⊗ (t ⊗ T)) ◁ ((whiskerLeftEquivCounit (unitObj B) (assocCounit u t T)).inv ▷
          (assocInv (unitObj B) u (t ⊗ T) ≫ assocInv (unitObj B ⊗ u) t T)) ⊗≫
        (lunitInv (u ⊗ (t ⊗ T)) ≫ (𝟙 (unitObj B) ⊗ₘ assocInv u t T)) ◁ (lunitPentCell u t T).hom ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id, id_whiskerRight]
        simp only [whiskerLeftEquivCounit, Iso.trans_inv]
        bicategory
    _ = 𝟙 _ ⊗≫ (k6Gen (lunitInv u) t T).hom ⊗≫ (lunitInvTensor u (t ⊗ T)).hom ▷ assocInv (unitObj B ⊗ u) t T ⊗≫
        lunitInv (u ⊗ (t ⊗ T)) ◁
          (𝟙 _ ⊗≫ (whiskerLeftEquivCounit (unitObj B) (assocCounit u t T)).inv ▷
              (assocInv (unitObj B) u (t ⊗ T) ≫ assocInv (unitObj B ⊗ u) t T) ⊗≫
            (𝟙 (unitObj B) ⊗ₘ assocInv u t T) ◁ ((pentagonCell (unitObj B) u t T).inv ▷ assocInv (unitObj B ⊗ u) t T) ⊗≫
            (𝟙 (unitObj B) ⊗ₘ assocInv u t T) ◁ (assocInv (unitObj B) (u ⊗ t) T ◁
              ((assocInv (unitObj B) u t ⊗ₘ 𝟙 T) ◁ (assocUnit (unitObj B ⊗ u) t T).inv)) ⊗≫ 𝟙 _ :
            assocInv (unitObj B) u (t ⊗ T) ≫ assocInv (unitObj B ⊗ u) t T ⟶
              (𝟙 (unitObj B) ⊗ₘ assocInv u t T) ≫ assocInv (unitObj B) (u ⊗ t) T ≫ (assocInv (unitObj B) u t ⊗ₘ 𝟙 T)) ⊗≫
        𝟙 _ := by
        simp only [lunitPentCell, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
          Iso.symm_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (k6Gen (lunitInv u) t T).hom ⊗≫ (lunitInvTensor u (t ⊗ T)).hom ▷ assocInv (unitObj B ⊗ u) t T ⊗≫
        lunitInv (u ⊗ (t ⊗ T)) ◁
          (𝟙 _ ⊗≫ (assocInv (unitObj B) u (t ⊗ T) ≫ assocInv (unitObj B ⊗ u) t T) ◁
              (whiskerRightEquivCounit (assocUnit (unitObj B) u t).symm T).inv ⊗≫
            (pentShiftLeft (unitObj B) u t T).inv ▷ (assocInv (unitObj B) u t ⊗ₘ 𝟙 T) ⊗≫ 𝟙 _) ⊗≫ 𝟙 _ := by
        rw [pentagonCell_shift_eq_pentShiftLeft_inv]
    _ = _ := by bicategory

end Alpha


section LemA

variable {A A' Y A₁ A₂ W : B} (C : unitObj B ⟶ A ⊗ A')

private theorem map₂_id_fst_dc (Q : B) {X Z : B} (f : X ⟶ Z) :
    (tensorFun B).map₂ (𝟙 f ×ₘ 𝟙 (𝟙 Q)) = 𝟙 (f ⊗ₘ 𝟙 Q) := by
  rw [show (𝟙 f ×ₘ 𝟙 (𝟙 Q) : (f, 𝟙 Q) ⟶ (f, 𝟙 Q)) = 𝟙 _ from rfl, PrelaxFunctor.map₂_id]

/-- (A) the double-slot pass: `frontMerge C Y A₁` lifted into `((−) ⊗ U_{A₂}) ⊗ U_W` (the first four cells of `frontConv₂`), then
`a•_{Y⊗A₁,A₂,W}` past the three merged letters (`k6Gen`), equals `a•` past the two unmerged letters (`k12Gen` ×2), then `frontMerge C Y A₁`
lifted into `(−) ⊗ U_{A₂⊗W}` (`frontStep`): `k6Gen_natural` at `frontMerge` and `k6Gen_comp` on both composite letters. -/
private theorem double_slot_pass_dc :
    (𝟙 _ ⊗≫ assocInv (Y ⊗ A₁) A₂ W ◁
          ((tensorRightComp ((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) (((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) W).hom ≫
            (tensorFun B).map₂ ((frontStep C (K := A₁) (W := A₂)).hom ×ₘ 𝟙 (𝟙 W)) ≫
            (tensorRightComp (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 A₂) (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ≫ (assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂)) W).inv ≫
            ((lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ◁
              (tensorRightComp ((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) (assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) W).inv) ⊗≫
        (k6Gen (lunitInv (Y ⊗ A₁)) A₂ W).hom ▷
          ((((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫
        (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁
          ((k6Gen (C ⊗ₘ 𝟙 (Y ⊗ A₁)) A₂ W).hom ▷ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫
        (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁
          (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁ (k6Gen (assocInv (A ⊗ A') Y A₁) A₂ W).hom) ⊗≫ 𝟙 _ :
        assocInv (Y ⊗ A₁) A₂ W ≫ (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶
          (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 (A₂ ⊗ W)) ≫ ((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 (A₂ ⊗ W)) ≫ (assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 (A₂ ⊗ W)) ≫
            assocInv (((A ⊗ A') ⊗ Y) ⊗ A₁) A₂ W) =
      𝟙 _ ⊗≫ (k12Gen A₁ A₂ (lunitInv Y) W).hom ▷ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⊗≫
        ((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁ (k12Gen A₁ A₂ (C ⊗ₘ 𝟙 Y) W).hom ⊗≫
        (frontStep (K := A₁) (W := A₂ ⊗ W) C).hom ▷ assocInv (((A ⊗ A') ⊗ Y) ⊗ A₁) A₂ W ⊗≫ 𝟙 _ := by
  have hk1 : (k12Gen A₁ A₂ (lunitInv Y) W).hom = (k6Gen (lunitInv Y ⊗ₘ 𝟙 A₁) A₂ W).hom := rfl
  have hk2 : (k12Gen A₁ A₂ (C ⊗ₘ 𝟙 Y) W).hom = (k6Gen ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) A₂ W).hom := rfl
  have hN := k6Gen_natural W A₂ (frontMerge C Y A₁).hom
  have hcE := k6Gen_comp W A₂ (lunitInv Y ⊗ₘ 𝟙 A₁) ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁)
  have hcE' := k6Gen_comp W A₂ (lunitInv (Y ⊗ A₁)) ((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ≫ assocInv (A ⊗ A') Y A₁)
  have hcg := k6Gen_comp W A₂ (C ⊗ₘ 𝟙 (Y ⊗ A₁)) (assocInv (A ⊗ A') Y A₁)
  -- the slot-lifted `frontStep (K := A₁) (W := A₂)` split into its cells (stated, not rewritten in place: DS's lesson C1a)
  have hsplit : (tensorFun B).map₂ (((tensorRightComp (lunitInv Y ⊗ₘ 𝟙 A₁) ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) A₂).hom ≫
        (tensorFun B).map₂ ((frontMerge C Y A₁).hom ×ₘ 𝟙 (𝟙 A₂)) ≫
        (tensorRightComp (lunitInv (Y ⊗ A₁)) ((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ≫ assocInv (A ⊗ A') Y A₁) A₂).inv ≫
        (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 A₂) ◁ (tensorRightComp (C ⊗ₘ 𝟙 (Y ⊗ A₁)) (assocInv (A ⊗ A') Y A₁) A₂).inv) ×ₘ 𝟙 (𝟙 W) :
        (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ≫ (((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂)) ×ₘ 𝟙 W ⟶
          ((lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 A₂) ≫ ((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ≫ (assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂)) ×ₘ 𝟙 W) =
      (tensorFun B).map₂ ((tensorRightComp (lunitInv Y ⊗ₘ 𝟙 A₁) ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) A₂).hom ×ₘ 𝟙 (𝟙 W)) ≫
        (tensorFun B).map₂ ((tensorFun B).map₂ ((frontMerge C Y A₁).hom ×ₘ 𝟙 (𝟙 A₂)) ×ₘ 𝟙 (𝟙 W)) ≫
        (tensorFun B).map₂ ((tensorRightComp (lunitInv (Y ⊗ A₁)) ((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ≫ assocInv (A ⊗ A') Y A₁) A₂).inv ×ₘ 𝟙 (𝟙 W)) ≫
        (tensorRightComp (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 A₂) (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ≫ assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) W).inv ≫
        ((lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ◁
          (tensorFun B).map₂ ((tensorRightComp (C ⊗ₘ 𝟙 (Y ⊗ A₁)) (assocInv (A ⊗ A') Y A₁) A₂).inv ×ₘ 𝟙 (𝟙 W)) ≫
        (tensorRightComp (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 A₂) (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ≫ (assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂)) W).hom := by
    rw [map₂_comp_fst_id, map₂_comp_fst_id, map₂_comp_fst_id, tensorRight_map₂_whiskerLeft_weak]
  rw [hk1, hk2, frontStep_hom_eq, frontStep_hom_eq]
  simp only [PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, tensorRightComp₃, Iso.trans_inv, whiskerLeftIso_inv]
  rw [hsplit]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← cancel_mono ((lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁
        (α_ ((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 (A₂ ⊗ W)) (assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 (A₂ ⊗ W))
          (assocInv (((A ⊗ A') ⊗ Y) ⊗ A₁) A₂ W)).inv ≫
      (α_ (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 (A₂ ⊗ W)) (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 (A₂ ⊗ W)) ≫ (assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 (A₂ ⊗ W)))
          (assocInv (((A ⊗ A') ⊗ Y) ⊗ A₁) A₂ W)).inv ≫
      (((lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁
          (tensorRightComp (C ⊗ₘ 𝟙 (Y ⊗ A₁)) (assocInv (A ⊗ A') Y A₁) (A₂ ⊗ W)).hom ≫
        (tensorRightComp (lunitInv (Y ⊗ A₁)) ((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ≫ assocInv (A ⊗ A') Y A₁) (A₂ ⊗ W)).hom) ▷
        assocInv (((A ⊗ A') ⊗ Y) ⊗ A₁) A₂ W))]
  calc _ = 𝟙 _ ⊗≫
        assocInv (Y ⊗ A₁) A₂ W ◁ ((tensorRightComp ((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) (((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) W).hom ≫
          (tensorFun B).map₂ ((tensorRightComp (lunitInv Y ⊗ₘ 𝟙 A₁) ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) A₂).hom ×ₘ 𝟙 (𝟙 W))) ⊗≫
        assocInv (Y ⊗ A₁) A₂ W ◁ (tensorFun B).map₂ ((tensorFun B).map₂ ((frontMerge C Y A₁).hom ×ₘ 𝟙 (𝟙 A₂)) ×ₘ 𝟙 (𝟙 W)) ⊗≫
        assocInv (Y ⊗ A₁) A₂ W ◁
          ((tensorFun B).map₂ ((tensorRightComp (lunitInv (Y ⊗ A₁)) ((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ≫ assocInv (A ⊗ A') Y A₁) A₂).inv ×ₘ 𝟙 (𝟙 W)) ≫
            (tensorRightComp (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 A₂) (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ≫ assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) W).inv) ⊗≫
        ((assocInv (Y ⊗ A₁) A₂ W ≫ ((lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ◁
            ((tensorFun B).map₂ ((tensorRightComp (C ⊗ₘ 𝟙 (Y ⊗ A₁)) (assocInv (A ⊗ A') Y A₁) A₂).inv ×ₘ 𝟙 (𝟙 W)) ≫
              (tensorRightComp ((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) (assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) W).inv) ≫
          (k6Gen (lunitInv (Y ⊗ A₁)) A₂ W).hom ▷
            ((((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W))) ⊗≫
        (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁
          ((k6Gen (C ⊗ₘ 𝟙 (Y ⊗ A₁)) A₂ W).hom ▷ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫
        (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁
          (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁ (k6Gen (assocInv (A ⊗ A') Y A₁) A₂ W).hom) ⊗≫
        (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁
          ((tensorRightComp (C ⊗ₘ 𝟙 (Y ⊗ A₁)) (assocInv (A ⊗ A') Y A₁) (A₂ ⊗ W)).hom ▷ assocInv (((A ⊗ A') ⊗ Y) ⊗ A₁) A₂ W) ⊗≫
        (tensorRightComp (lunitInv (Y ⊗ A₁)) ((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ≫ assocInv (A ⊗ A') Y A₁) (A₂ ⊗ W)).hom ▷
          assocInv (((A ⊗ A') ⊗ Y) ⊗ A₁) A₂ W ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
        assocInv (Y ⊗ A₁) A₂ W ◁ ((tensorRightComp ((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) (((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) W).hom ≫
          (tensorFun B).map₂ ((tensorRightComp (lunitInv Y ⊗ₘ 𝟙 A₁) ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) A₂).hom ×ₘ 𝟙 (𝟙 W))) ⊗≫
        assocInv (Y ⊗ A₁) A₂ W ◁ (tensorFun B).map₂ ((tensorFun B).map₂ ((frontMerge C Y A₁).hom ×ₘ 𝟙 (𝟙 A₂)) ×ₘ 𝟙 (𝟙 W)) ⊗≫
        assocInv (Y ⊗ A₁) A₂ W ◁
          ((tensorFun B).map₂ ((tensorRightComp (lunitInv (Y ⊗ A₁)) ((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ≫ assocInv (A ⊗ A') Y A₁) A₂).inv ×ₘ 𝟙 (𝟙 W)) ≫
            (tensorRightComp (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 A₂) (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ≫ assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) W).inv) ⊗≫
        ((k6Gen (lunitInv (Y ⊗ A₁)) A₂ W).hom ▷ ((((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ≫ assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫
          ((lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 (A₂ ⊗ W)) ≫ assocInv (unitObj B ⊗ (Y ⊗ A₁)) A₂ W) ◁
            ((tensorFun B).map₂ ((tensorRightComp (C ⊗ₘ 𝟙 (Y ⊗ A₁)) (assocInv (A ⊗ A') Y A₁) A₂).inv ×ₘ 𝟙 (𝟙 W)) ≫
              (tensorRightComp ((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) (assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) W).inv)) ⊗≫
        (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁
          ((k6Gen (C ⊗ₘ 𝟙 (Y ⊗ A₁)) A₂ W).hom ▷ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫
        (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁
          (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁ (k6Gen (assocInv (A ⊗ A') Y A₁) A₂ W).hom) ⊗≫
        (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁
          ((tensorRightComp (C ⊗ₘ 𝟙 (Y ⊗ A₁)) (assocInv (A ⊗ A') Y A₁) (A₂ ⊗ W)).hom ▷ assocInv (((A ⊗ A') ⊗ Y) ⊗ A₁) A₂ W) ⊗≫
        (tensorRightComp (lunitInv (Y ⊗ A₁)) ((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ≫ assocInv (A ⊗ A') Y A₁) (A₂ ⊗ W)).hom ▷
          assocInv (((A ⊗ A') ⊗ Y) ⊗ A₁) A₂ W ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫
        assocInv (Y ⊗ A₁) A₂ W ◁ ((tensorRightComp ((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) (((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) W).hom ≫
          (tensorFun B).map₂ ((tensorRightComp (lunitInv Y ⊗ₘ 𝟙 A₁) ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) A₂).hom ×ₘ 𝟙 (𝟙 W))) ⊗≫
        (assocInv (Y ⊗ A₁) A₂ W ◁ (tensorFun B).map₂ ((tensorFun B).map₂ ((frontMerge C Y A₁).hom ×ₘ 𝟙 (𝟙 A₂)) ×ₘ 𝟙 (𝟙 W)) ≫
          (k6Gen (lunitInv (Y ⊗ A₁) ≫ (C ⊗ₘ 𝟙 (Y ⊗ A₁)) ≫ assocInv (A ⊗ A') Y A₁) A₂ W).hom) ⊗≫ 𝟙 _ := by
        rw [hcE', hcg]
        bicategory
    _ = 𝟙 _ ⊗≫
        assocInv (Y ⊗ A₁) A₂ W ◁ ((tensorRightComp ((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) (((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) W).hom ≫
          (tensorFun B).map₂ ((tensorRightComp (lunitInv Y ⊗ₘ 𝟙 A₁) ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) A₂).hom ×ₘ 𝟙 (𝟙 W))) ⊗≫
        ((k6Gen ((lunitInv Y ⊗ₘ 𝟙 A₁) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁)) A₂ W).hom ≫
          (tensorFun B).map₂ ((frontMerge C Y A₁).hom ×ₘ 𝟙 (𝟙 (A₂ ⊗ W))) ▷ assocInv (((A ⊗ A') ⊗ Y) ⊗ A₁) A₂ W) ⊗≫ 𝟙 _ := by
        rw [hN]
    _ = 𝟙 _ ⊗≫
        assocInv (Y ⊗ A₁) A₂ W ◁ (((tensorRightComp ((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) (((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) W).hom ≫
            (tensorFun B).map₂ ((tensorRightComp (lunitInv Y ⊗ₘ 𝟙 A₁) ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) A₂).hom ×ₘ 𝟙 (𝟙 W))) ≫
          ((tensorFun B).map₂ ((tensorRightComp (lunitInv Y ⊗ₘ 𝟙 A₁) ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) A₂).inv ×ₘ 𝟙 (𝟙 W)) ≫
            (tensorRightComp ((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) (((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) W).inv)) ⊗≫
        (k6Gen (lunitInv Y ⊗ₘ 𝟙 A₁) A₂ W).hom ▷ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⊗≫
        ((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁ (k6Gen ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) A₂ W).hom ⊗≫
        (tensorRightComp (lunitInv Y ⊗ₘ 𝟙 A₁) ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) (A₂ ⊗ W)).hom ▷ assocInv (((A ⊗ A') ⊗ Y) ⊗ A₁) A₂ W ⊗≫
        (tensorFun B).map₂ ((frontMerge C Y A₁).hom ×ₘ 𝟙 (𝟙 (A₂ ⊗ W))) ▷ assocInv (((A ⊗ A') ⊗ Y) ⊗ A₁) A₂ W ⊗≫ 𝟙 _ := by
        rw [hcE]
        bicategory
    _ = 𝟙 _ ⊗≫ (k6Gen (lunitInv Y ⊗ₘ 𝟙 A₁) A₂ W).hom ▷ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⊗≫
        ((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁ (k6Gen ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) A₂ W).hom ⊗≫
        (tensorRightComp (lunitInv Y ⊗ₘ 𝟙 A₁) ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) (A₂ ⊗ W)).hom ▷ assocInv (((A ⊗ A') ⊗ Y) ⊗ A₁) A₂ W ⊗≫
        (tensorFun B).map₂ ((frontMerge C Y A₁).hom ×ₘ 𝟙 (𝟙 (A₂ ⊗ W))) ▷ assocInv (((A ⊗ A') ⊗ Y) ⊗ A₁) A₂ W ⊗≫ 𝟙 _ := by
        rw [show ((tensorRightComp ((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) (((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) W).hom ≫
            (tensorFun B).map₂ ((tensorRightComp (lunitInv Y ⊗ₘ 𝟙 A₁) ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) A₂).hom ×ₘ 𝟙 (𝟙 W))) ≫
          ((tensorFun B).map₂ ((tensorRightComp (lunitInv Y ⊗ₘ 𝟙 A₁) ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) A₂).inv ×ₘ 𝟙 (𝟙 W)) ≫
            (tensorRightComp ((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) (((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) W).inv) = 𝟙 _ from by
          rw [Category.assoc, ← Category.assoc ((tensorFun B).map₂ _), ← map₂_comp_fst_id, Iso.hom_inv_id, map₂_id_fst_dc,
            Category.id_comp, Iso.hom_inv_id]]
        rw [whiskerLeft_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (k6Gen (lunitInv Y ⊗ₘ 𝟙 A₁) A₂ W).hom ▷ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⊗≫
        ((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁ (k6Gen ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) A₂ W).hom ⊗≫
        (tensorRightComp (lunitInv Y ⊗ₘ 𝟙 A₁) ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) (A₂ ⊗ W)).hom ▷ assocInv (((A ⊗ A') ⊗ Y) ⊗ A₁) A₂ W ⊗≫
        (tensorFun B).map₂ ((frontMerge C Y A₁).hom ×ₘ 𝟙 (𝟙 (A₂ ⊗ W))) ▷ assocInv (((A ⊗ A') ⊗ Y) ⊗ A₁) A₂ W ⊗≫
        (((tensorRightComp (lunitInv (Y ⊗ A₁)) ((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ≫ assocInv (A ⊗ A') Y A₁) (A₂ ⊗ W)).inv ≫
            (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁ (tensorRightComp (C ⊗ₘ 𝟙 (Y ⊗ A₁)) (assocInv (A ⊗ A') Y A₁) (A₂ ⊗ W)).inv) ≫
          ((lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁ (tensorRightComp (C ⊗ₘ 𝟙 (Y ⊗ A₁)) (assocInv (A ⊗ A') Y A₁) (A₂ ⊗ W)).hom ≫
            (tensorRightComp (lunitInv (Y ⊗ A₁)) ((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ≫ assocInv (A ⊗ A') Y A₁) (A₂ ⊗ W)).hom)) ▷
          assocInv (((A ⊗ A') ⊗ Y) ⊗ A₁) A₂ W ⊗≫ 𝟙 _ := by
        rw [show ((tensorRightComp (lunitInv (Y ⊗ A₁)) ((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ≫ assocInv (A ⊗ A') Y A₁) (A₂ ⊗ W)).inv ≫
            (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁ (tensorRightComp (C ⊗ₘ 𝟙 (Y ⊗ A₁)) (assocInv (A ⊗ A') Y A₁) (A₂ ⊗ W)).inv) ≫
          ((lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁ (tensorRightComp (C ⊗ₘ 𝟙 (Y ⊗ A₁)) (assocInv (A ⊗ A') Y A₁) (A₂ ⊗ W)).hom ≫
            (tensorRightComp (lunitInv (Y ⊗ A₁)) ((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ≫ assocInv (A ⊗ A') Y A₁) (A₂ ⊗ W)).hom) = 𝟙 _ from by
          simp only [Category.assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id]]
        rw [id_whiskerRight]
        bicategory
    _ = _ := by bicategory

end LemA


section Beta

variable {A A' Y A₁ A₂ W : B} (C : unitObj B ⟶ A ⊗ A')

/-- the whiskered unit of `a ⊗ U_W` is the inverse of `prefixRegroupNoF`'s middle cell (the whiskered counit of `(a, a•)`). -/
private theorem wREU_eq_wREC_symm_dc (Bx : B) :
    whiskerRightEquivUnit (assocUnit Bx (Y ⊗ A₁) A₂) W = (whiskerRightEquivCounit (assocUnit Bx (Y ⊗ A₁) A₂).symm W).symm := by
  ext
  simp only [whiskerRightEquivUnit, whiskerRightEquivCounit, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    Category.assoc]

/-- the two `a`-squares at `(C, U, U)` with the unit constraints absorbed (`assocNatFirst`, `k6Gen`) paste as the raw ones. -/
private theorem compNat_assocNatFirst_k6Gen_dc :
    compNat (assocNatFirst C (Y ⊗ A₁) A₂) (k6Gen C (Y ⊗ A₁) A₂).symm =
      compNat (assocNat C (𝟙 (Y ⊗ A₁)) (𝟙 A₂)) (assocInvNat C (𝟙 (Y ⊗ A₁)) (𝟙 A₂)) := by
  have hk : (k6Gen C (Y ⊗ A₁) A₂).symm =
      whiskerRightIso (tensorIdRight C (Y ⊗ A₁) A₂).symm (assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ≪≫ assocInvNat C (𝟙 (Y ⊗ A₁)) (𝟙 A₂) := by
    ext; simp [k6Gen]
  rw [hk, assocNatFirst, compNat_conj_middle]
  congr 1
  ext; simp

/-- (N) the whiskered unit `(a ⊗ U_W) ⊙ (a• ⊗ U_W)` inserted is natural along `C`: the modification axiom of `assocUnit` at `(C, U, U)`
lifted into the strand `W` (`whiskerRightEquivUnit_isModif`), with the kit's letters `rightStrandLift (assocNatFirst …)`,
`rightStrandLift (k6Gen …)`. -/
private theorem insert_natural_dc :
    IsModif (idNat ((((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)))
      (compNat (rightStrandLift (assocNatFirst C (Y ⊗ A₁) A₂) W) (rightStrandLift (k6Gen C (Y ⊗ A₁) A₂) W).symm)
      (whiskerRightEquivCounit (assocUnit (A ⊗ A') (Y ⊗ A₁) A₂).symm W).inv
      (whiskerRightEquivCounit (assocUnit (unitObj B) (Y ⊗ A₁) A₂).symm W).inv := by
  have h : IsModif (idNat ((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂))
      (compNat (assocNatFirst C (Y ⊗ A₁) A₂) (k6Gen C (Y ⊗ A₁) A₂).symm)
      (assocUnit (A ⊗ A') (Y ⊗ A₁) A₂).hom (assocUnit (unitObj B) (Y ⊗ A₁) A₂).hom := by
    rw [compNat_assocNatFirst_k6Gen_dc]
    exact assocUnit_isModif C (𝟙 (Y ⊗ A₁)) (𝟙 A₂)
  have hN := whiskerRightEquivUnit_isModif h W
  rw [← rightStrandLift_eq_whiskerNatRight, ← rightStrandLift_eq_whiskerNatRight, ← rightStrandLift_symm, wREU_eq_wREC_symm_dc,
    wREU_eq_wREC_symm_dc] at hN
  simpa only [Iso.symm_hom] using hN

/-- (β) `C` passes the regrouping `prefixRegroupNoF` (its `pentShiftLeft` and the `(a ⊗ U)(a• ⊗ U)` insert) : the regrouping at `I` followed
by `C` passing the three letters `U_I ⊗ a•`, `a•_{I,Z₁⊗A₂,W}`, `a•_{I,Z₁,A₂} ⊗ U_W` (`blockInterchange`, `k6Gen`, slot `k6Gen`) equals `C` passing
the two letters `a•_{I,Z₁,A₂⊗W}`, `a•_{I⊗Z₁,A₂,W}` (`k6Gen`, `k12Gen`) followed by the regrouping at `A ⊗ A'`
(`pentShiftLeft_isModif_weak` at `C`, and `insert_natural_dc`). -/
private theorem regroup_pass_dc :
    (𝟙 _ ⊗≫
        ((assocInv (unitObj B) (Y ⊗ A₁) (A₂ ⊗ W) ≫ assocInv (unitObj B ⊗ (Y ⊗ A₁)) A₂ W) ◁
            (whiskerRightEquivCounit (assocUnit (unitObj B) (Y ⊗ A₁) A₂).symm W).inv) ▷
          (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⊗≫
        ((pentShiftLeft (unitObj B) (Y ⊗ A₁) A₂ W).inv ▷ (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W)) ▷
          (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⊗≫
        ((𝟙 (unitObj B) ⊗ₘ assocInv (Y ⊗ A₁) A₂ W) ≫ assocInv (unitObj B) ((Y ⊗ A₁) ⊗ A₂) W) ◁
          (rightStrandLift (k6Gen C (Y ⊗ A₁) A₂) W).hom ⊗≫
        (𝟙 (unitObj B) ⊗ₘ assocInv (Y ⊗ A₁) A₂ W) ◁
          ((k6Gen C ((Y ⊗ A₁) ⊗ A₂) W).hom ▷ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W)) ⊗≫
        (blockInterchange C (assocInv (Y ⊗ A₁) A₂ W)).hom ▷
          (assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ :
      assocInv (unitObj B) (Y ⊗ A₁) (A₂ ⊗ W) ≫ assocInv (unitObj B ⊗ (Y ⊗ A₁)) A₂ W ≫ (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶
        (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (𝟙 (A ⊗ A') ⊗ₘ assocInv (Y ⊗ A₁) A₂ W) ≫ assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W ≫
          (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W)) =
      𝟙 _ ⊗≫ assocInv (unitObj B) (Y ⊗ A₁) (A₂ ⊗ W) ◁ (k6Gen (C ⊗ₘ 𝟙 (Y ⊗ A₁)) A₂ W).hom ⊗≫
        (k6Gen C (Y ⊗ A₁) (A₂ ⊗ W)).hom ▷ assocInv ((A ⊗ A') ⊗ (Y ⊗ A₁)) A₂ W ⊗≫
        (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ◁ ((assocInv (A ⊗ A') (Y ⊗ A₁) (A₂ ⊗ W) ≫ assocInv ((A ⊗ A') ⊗ (Y ⊗ A₁)) A₂ W) ◁
          (whiskerRightEquivCounit (assocUnit (A ⊗ A') (Y ⊗ A₁) A₂).symm W).inv) ⊗≫
        (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ◁
          ((pentShiftLeft (A ⊗ A') (Y ⊗ A₁) A₂ W).inv ▷ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
  -- the pentagon letter passes `C` (`pentShiftLeft_isModif_weak` at `C`, read with the inverse squares: `C` moving left)
  have hP0 : (whiskerLeftIso (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) (pentShiftLeft (A ⊗ A') (Y ⊗ A₁) A₂ W)).hom ≫
        (compNat (k6Gen C (Y ⊗ A₁) (A₂ ⊗ W)).symm (compNat (k6Gen (C ⊗ₘ 𝟙 (Y ⊗ A₁)) A₂ W).symm (rightStrandLift (assocNatFirst C (Y ⊗ A₁) A₂) W))).hom =
      (compNat (blockInterchange C (assocInv (Y ⊗ A₁) A₂ W)).symm (k6Gen C ((Y ⊗ A₁) ⊗ A₂) W).symm).hom ≫ (whiskerRightIso (pentShiftLeft (unitObj B) (Y ⊗ A₁) A₂ W) ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W)).hom := by
    simpa only [whiskerLeftIso_hom, whiskerRightIso_hom] using (pentShiftLeft_isModif_weak (u := C) (Y ⊗ A₁) A₂ W).eq
  have hP1 : (whiskerRightIso (pentShiftLeft (unitObj B) (Y ⊗ A₁) A₂ W) ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W)).inv ≫ (compNat (blockInterchange C (assocInv (Y ⊗ A₁) A₂ W)).symm (k6Gen C ((Y ⊗ A₁) ⊗ A₂) W).symm).inv =
      (compNat (k6Gen C (Y ⊗ A₁) (A₂ ⊗ W)).symm (compNat (k6Gen (C ⊗ₘ 𝟙 (Y ⊗ A₁)) A₂ W).symm (rightStrandLift (assocNatFirst C (Y ⊗ A₁) A₂) W))).inv ≫ (whiskerLeftIso (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) (pentShiftLeft (A ⊗ A') (Y ⊗ A₁) A₂ W)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact hP0
  have hP' : (pentShiftLeft (unitObj B) (Y ⊗ A₁) A₂ W).inv ▷ ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ ((α_ (𝟙 (unitObj B) ⊗ₘ (assocInv (Y ⊗ A₁) A₂ W)) (assocInv (unitObj B) ((Y ⊗ A₁) ⊗ A₂) W) ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W)).hom ≫ (𝟙 (unitObj B) ⊗ₘ (assocInv (Y ⊗ A₁) A₂ W)) ◁ (k6Gen C ((Y ⊗ A₁) ⊗ A₂) W).hom ≫ (α_ (𝟙 (unitObj B) ⊗ₘ (assocInv (Y ⊗ A₁) A₂ W)) (C ⊗ₘ 𝟙 (((Y ⊗ A₁) ⊗ A₂) ⊗ W)) (assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W)).inv ≫ (blockInterchange C (assocInv (Y ⊗ A₁) A₂ W)).hom ▷ (assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W) ≫ (α_ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) (𝟙 (A ⊗ A') ⊗ₘ (assocInv (Y ⊗ A₁) A₂ W)) (assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W)).hom) = ((α_ (assocInv (unitObj B) (Y ⊗ A₁) (A₂ ⊗ W)) ((assocInv ((unitObj B) ⊗ (Y ⊗ A₁)) A₂ W) ≫ ((assoc (unitObj B) (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)) ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W)).hom ≫ (assocInv (unitObj B) (Y ⊗ A₁) (A₂ ⊗ W)) ◁ ((α_ (assocInv ((unitObj B) ⊗ (Y ⊗ A₁)) A₂ W) ((assoc (unitObj B) (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W)).hom ≫ (assocInv ((unitObj B) ⊗ (Y ⊗ A₁)) A₂ W) ◁ (rightStrandLift (assocNatFirst C (Y ⊗ A₁) A₂) W).inv ≫ (α_ (assocInv ((unitObj B) ⊗ (Y ⊗ A₁)) A₂ W) (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ((assoc (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)).inv ≫ (k6Gen (C ⊗ₘ 𝟙 (Y ⊗ A₁)) A₂ W).hom ▷ ((assoc (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (α_ ((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 (A₂ ⊗ W)) (assocInv ((A ⊗ A') ⊗ (Y ⊗ A₁)) A₂ W) ((assoc (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)).hom) ≫ (α_ (assocInv (unitObj B) (Y ⊗ A₁) (A₂ ⊗ W)) ((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 (A₂ ⊗ W)) ((assocInv ((A ⊗ A') ⊗ (Y ⊗ A₁)) A₂ W) ≫ ((assoc (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W))).inv ≫ (k6Gen C (Y ⊗ A₁) (A₂ ⊗ W)).hom ▷ ((assocInv ((A ⊗ A') ⊗ (Y ⊗ A₁)) A₂ W) ≫ ((assoc (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)) ≫ (α_ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) (assocInv (A ⊗ A') (Y ⊗ A₁) (A₂ ⊗ W)) ((assocInv ((A ⊗ A') ⊗ (Y ⊗ A₁)) A₂ W) ≫ ((assoc (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W))).hom) ≫ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ◁ (pentShiftLeft (A ⊗ A') (Y ⊗ A₁) A₂ W).inv := by
    simpa only [compNat, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc] using hP1
  -- the insert passes `C` (`insert_natural_dc`, solved for the insert at `I` followed by `C` passing `a•_{I,Z₁,A₂} ⊗ U`)
  have hN := (insert_natural_dc C (A₁ := A₁) (A₂ := A₂) (W := W) (Y := Y)).eq
  simp only [compNat_hom, idNat_hom, Iso.symm_hom, Category.assoc] at hN
  have hN' : (whiskerRightEquivCounit (assocUnit (unitObj B) (Y ⊗ A₁) A₂).symm W).inv ▷ (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (α_ ((assoc (unitObj B) (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ((assocInv (unitObj B) (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)).hom ≫ ((assoc (unitObj B) (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ◁ (rightStrandLift (k6Gen C (Y ⊗ A₁) A₂) W).hom =
      (λ_ (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)).hom ≫ (ρ_ (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)).inv ≫ (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivCounit (assocUnit (A ⊗ A') (Y ⊗ A₁) A₂).symm W).inv ≫ (α_ (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ((assoc (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)).inv ≫
        (rightStrandLift (assocNatFirst C (Y ⊗ A₁) A₂) W).hom ▷ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (α_ ((assoc (unitObj B) (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)).hom := by
    rw [← cancel_mono (((assoc (unitObj B) (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ◁ (rightStrandLift (k6Gen C (Y ⊗ A₁) A₂) W).inv ≫ (α_ ((assoc (unitObj B) (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ((assocInv (unitObj B) (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)).inv)]
    simp only [Category.assoc, whiskerLeft_hom_inv_assoc]
    rw [hN]
    simp only [Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  calc _ = 𝟙 _ ⊗≫ ((assocInv (unitObj B) (Y ⊗ A₁) (A₂ ⊗ W)) ≫ (assocInv ((unitObj B) ⊗ (Y ⊗ A₁)) A₂ W)) ◁ ((whiskerRightEquivCounit (assocUnit (unitObj B) (Y ⊗ A₁) A₂).symm W).inv ▷ (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫
        ((pentShiftLeft (unitObj B) (Y ⊗ A₁) A₂ W).inv ▷ (((assocInv (unitObj B) (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ≫ ((𝟙 (unitObj B) ⊗ₘ (assocInv (Y ⊗ A₁) A₂ W)) ≫ (assocInv (unitObj B) ((Y ⊗ A₁) ⊗ A₂) W)) ◁ (rightStrandLift (k6Gen C (Y ⊗ A₁) A₂) W).hom) ⊗≫
        (𝟙 (unitObj B) ⊗ₘ (assocInv (Y ⊗ A₁) A₂ W)) ◁ ((k6Gen C ((Y ⊗ A₁) ⊗ A₂) W).hom ▷ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)) ⊗≫ (blockInterchange C (assocInv (Y ⊗ A₁) A₂ W)).hom ▷ ((assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W) ≫ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((assocInv (unitObj B) (Y ⊗ A₁) (A₂ ⊗ W)) ≫ (assocInv ((unitObj B) ⊗ (Y ⊗ A₁)) A₂ W)) ◁ ((whiskerRightEquivCounit (assocUnit (unitObj B) (Y ⊗ A₁) A₂).symm W).inv ▷ (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫
        (((assocInv (unitObj B) (Y ⊗ A₁) (A₂ ⊗ W)) ≫ (assocInv ((unitObj B) ⊗ (Y ⊗ A₁)) A₂ W) ≫ ((assoc (unitObj B) (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)) ◁ (rightStrandLift (k6Gen C (Y ⊗ A₁) A₂) W).hom ≫ (pentShiftLeft (unitObj B) (Y ⊗ A₁) A₂ W).inv ▷ (((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W))) ⊗≫
        (𝟙 (unitObj B) ⊗ₘ (assocInv (Y ⊗ A₁) A₂ W)) ◁ ((k6Gen C ((Y ⊗ A₁) ⊗ A₂) W).hom ▷ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)) ⊗≫ (blockInterchange C (assocInv (Y ⊗ A₁) A₂ W)).hom ▷ ((assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W) ≫ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((assocInv (unitObj B) (Y ⊗ A₁) (A₂ ⊗ W)) ≫ (assocInv ((unitObj B) ⊗ (Y ⊗ A₁)) A₂ W)) ◁ ((whiskerRightEquivCounit (assocUnit (unitObj B) (Y ⊗ A₁) A₂).symm W).inv ▷ (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (α_ ((assoc (unitObj B) (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ((assocInv (unitObj B) (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)).hom ≫ ((assoc (unitObj B) (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ◁ (rightStrandLift (k6Gen C (Y ⊗ A₁) A₂) W).hom) ⊗≫
        (pentShiftLeft (unitObj B) (Y ⊗ A₁) A₂ W).inv ▷ (((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)) ⊗≫ (𝟙 (unitObj B) ⊗ₘ (assocInv (Y ⊗ A₁) A₂ W)) ◁ ((k6Gen C ((Y ⊗ A₁) ⊗ A₂) W).hom ▷ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)) ⊗≫ (blockInterchange C (assocInv (Y ⊗ A₁) A₂ W)).hom ▷ ((assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W) ≫ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((assocInv (unitObj B) (Y ⊗ A₁) (A₂ ⊗ W)) ≫ (assocInv ((unitObj B) ⊗ (Y ⊗ A₁)) A₂ W)) ◁ ((λ_ (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)).hom ≫ (ρ_ (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)).inv ≫ (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivCounit (assocUnit (A ⊗ A') (Y ⊗ A₁) A₂).symm W).inv ≫ (α_ (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ((assoc (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)).inv ≫
          (rightStrandLift (assocNatFirst C (Y ⊗ A₁) A₂) W).hom ▷ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (α_ ((assoc (unitObj B) (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)).hom) ⊗≫
        (pentShiftLeft (unitObj B) (Y ⊗ A₁) A₂ W).inv ▷ (((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)) ⊗≫ (𝟙 (unitObj B) ⊗ₘ (assocInv (Y ⊗ A₁) A₂ W)) ◁ ((k6Gen C ((Y ⊗ A₁) ⊗ A₂) W).hom ▷ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)) ⊗≫ (blockInterchange C (assocInv (Y ⊗ A₁) A₂ W)).hom ▷ ((assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W) ≫ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
        rw [hN']
    _ = 𝟙 _ ⊗≫ ((assocInv (unitObj B) (Y ⊗ A₁) (A₂ ⊗ W)) ≫ (assocInv ((unitObj B) ⊗ (Y ⊗ A₁)) A₂ W)) ◁ ((((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivCounit (assocUnit (A ⊗ A') (Y ⊗ A₁) A₂).symm W).inv) ⊗≫ ((assocInv (unitObj B) (Y ⊗ A₁) (A₂ ⊗ W)) ≫ (assocInv ((unitObj B) ⊗ (Y ⊗ A₁)) A₂ W)) ◁ ((rightStrandLift (assocNatFirst C (Y ⊗ A₁) A₂) W).hom ▷ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)) ⊗≫
        ((pentShiftLeft (unitObj B) (Y ⊗ A₁) A₂ W).inv ▷ ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ ((α_ (𝟙 (unitObj B) ⊗ₘ (assocInv (Y ⊗ A₁) A₂ W)) (assocInv (unitObj B) ((Y ⊗ A₁) ⊗ A₂) W) ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W)).hom ≫ (𝟙 (unitObj B) ⊗ₘ (assocInv (Y ⊗ A₁) A₂ W)) ◁ (k6Gen C ((Y ⊗ A₁) ⊗ A₂) W).hom ≫ (α_ (𝟙 (unitObj B) ⊗ₘ (assocInv (Y ⊗ A₁) A₂ W)) (C ⊗ₘ 𝟙 (((Y ⊗ A₁) ⊗ A₂) ⊗ W)) (assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W)).inv ≫ (blockInterchange C (assocInv (Y ⊗ A₁) A₂ W)).hom ▷ (assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W) ≫ (α_ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) (𝟙 (A ⊗ A') ⊗ₘ (assocInv (Y ⊗ A₁) A₂ W)) (assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W)).hom)) ▷ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((assocInv (unitObj B) (Y ⊗ A₁) (A₂ ⊗ W)) ≫ (assocInv ((unitObj B) ⊗ (Y ⊗ A₁)) A₂ W)) ◁ ((((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivCounit (assocUnit (A ⊗ A') (Y ⊗ A₁) A₂).symm W).inv) ⊗≫ ((assocInv (unitObj B) (Y ⊗ A₁) (A₂ ⊗ W)) ≫ (assocInv ((unitObj B) ⊗ (Y ⊗ A₁)) A₂ W)) ◁ ((rightStrandLift (assocNatFirst C (Y ⊗ A₁) A₂) W).hom ▷ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)) ⊗≫
        (((α_ (assocInv (unitObj B) (Y ⊗ A₁) (A₂ ⊗ W)) ((assocInv ((unitObj B) ⊗ (Y ⊗ A₁)) A₂ W) ≫ ((assoc (unitObj B) (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)) ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W)).hom ≫ (assocInv (unitObj B) (Y ⊗ A₁) (A₂ ⊗ W)) ◁ ((α_ (assocInv ((unitObj B) ⊗ (Y ⊗ A₁)) A₂ W) ((assoc (unitObj B) (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W)).hom ≫ (assocInv ((unitObj B) ⊗ (Y ⊗ A₁)) A₂ W) ◁ (rightStrandLift (assocNatFirst C (Y ⊗ A₁) A₂) W).inv ≫ (α_ (assocInv ((unitObj B) ⊗ (Y ⊗ A₁)) A₂ W) (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ((assoc (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)).inv ≫ (k6Gen (C ⊗ₘ 𝟙 (Y ⊗ A₁)) A₂ W).hom ▷ ((assoc (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (α_ ((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 (A₂ ⊗ W)) (assocInv ((A ⊗ A') ⊗ (Y ⊗ A₁)) A₂ W) ((assoc (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)).hom) ≫ (α_ (assocInv (unitObj B) (Y ⊗ A₁) (A₂ ⊗ W)) ((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 (A₂ ⊗ W)) ((assocInv ((A ⊗ A') ⊗ (Y ⊗ A₁)) A₂ W) ≫ ((assoc (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W))).inv ≫ (k6Gen C (Y ⊗ A₁) (A₂ ⊗ W)).hom ▷ ((assocInv ((A ⊗ A') ⊗ (Y ⊗ A₁)) A₂ W) ≫ ((assoc (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)) ≫ (α_ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) (assocInv (A ⊗ A') (Y ⊗ A₁) (A₂ ⊗ W)) ((assocInv ((A ⊗ A') ⊗ (Y ⊗ A₁)) A₂ W) ≫ ((assoc (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W))).hom) ≫ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ◁ (pentShiftLeft (A ⊗ A') (Y ⊗ A₁) A₂ W).inv) ▷ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ := by
        rw [hP']
    _ = 𝟙 _ ⊗≫ ((assocInv (unitObj B) (Y ⊗ A₁) (A₂ ⊗ W)) ≫ (assocInv ((unitObj B) ⊗ (Y ⊗ A₁)) A₂ W)) ◁ ((((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivCounit (assocUnit (A ⊗ A') (Y ⊗ A₁) A₂).symm W).inv) ⊗≫ ((assocInv (unitObj B) (Y ⊗ A₁) (A₂ ⊗ W)) ≫ (assocInv ((unitObj B) ⊗ (Y ⊗ A₁)) A₂ W)) ◁ (((rightStrandLift (assocNatFirst C (Y ⊗ A₁) A₂) W).hom ≫ (rightStrandLift (assocNatFirst C (Y ⊗ A₁) A₂) W).inv) ▷ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)) ⊗≫
        (assocInv (unitObj B) (Y ⊗ A₁) (A₂ ⊗ W)) ◁ ((k6Gen (C ⊗ₘ 𝟙 (Y ⊗ A₁)) A₂ W).hom ▷ (((assoc (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W))) ⊗≫ (k6Gen C (Y ⊗ A₁) (A₂ ⊗ W)).hom ▷ ((assocInv ((A ⊗ A') ⊗ (Y ⊗ A₁)) A₂ W) ≫ ((assoc (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)) ⊗≫
        (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ◁ ((pentShiftLeft (A ⊗ A') (Y ⊗ A₁) A₂ W).inv ▷ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (((assocInv (unitObj B) (Y ⊗ A₁) (A₂ ⊗ W)) ≫ (assocInv ((unitObj B) ⊗ (Y ⊗ A₁)) A₂ W) ≫ (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ◁ (whiskerRightEquivCounit (assocUnit (A ⊗ A') (Y ⊗ A₁) A₂).symm W).inv ≫ ((assocInv (unitObj B) (Y ⊗ A₁) (A₂ ⊗ W)) ◁ (k6Gen (C ⊗ₘ 𝟙 (Y ⊗ A₁)) A₂ W).hom) ▷ (((assoc (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W))) ⊗≫
        (k6Gen C (Y ⊗ A₁) (A₂ ⊗ W)).hom ▷ ((assocInv ((A ⊗ A') ⊗ (Y ⊗ A₁)) A₂ W) ≫ ((assoc (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)) ⊗≫ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ◁ ((pentShiftLeft (A ⊗ A') (Y ⊗ A₁) A₂ W).inv ▷ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (((assocInv (unitObj B) (Y ⊗ A₁) (A₂ ⊗ W)) ◁ (k6Gen (C ⊗ₘ 𝟙 (Y ⊗ A₁)) A₂ W).hom) ▷ 𝟙 _ ≫ ((assocInv (unitObj B) (Y ⊗ A₁) (A₂ ⊗ W)) ≫ ((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 (A₂ ⊗ W)) ≫ (assocInv ((A ⊗ A') ⊗ (Y ⊗ A₁)) A₂ W)) ◁ (whiskerRightEquivCounit (assocUnit (A ⊗ A') (Y ⊗ A₁) A₂).symm W).inv) ⊗≫
        (k6Gen C (Y ⊗ A₁) (A₂ ⊗ W)).hom ▷ ((assocInv ((A ⊗ A') ⊗ (Y ⊗ A₁)) A₂ W) ≫ ((assoc (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)) ⊗≫ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ◁ ((pentShiftLeft (A ⊗ A') (Y ⊗ A₁) A₂ W).inv ▷ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (assocInv (unitObj B) (Y ⊗ A₁) (A₂ ⊗ W)) ◁ (k6Gen (C ⊗ₘ 𝟙 (Y ⊗ A₁)) A₂ W).hom ⊗≫
        ((((assocInv (unitObj B) (Y ⊗ A₁) (A₂ ⊗ W)) ≫ ((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 (A₂ ⊗ W))) ≫ (assocInv ((A ⊗ A') ⊗ (Y ⊗ A₁)) A₂ W)) ◁ (whiskerRightEquivCounit (assocUnit (A ⊗ A') (Y ⊗ A₁) A₂).symm W).inv ≫ ((k6Gen C (Y ⊗ A₁) (A₂ ⊗ W)).hom ▷ (assocInv ((A ⊗ A') ⊗ (Y ⊗ A₁)) A₂ W)) ▷ (((assoc (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W))) ⊗≫
        (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ◁ ((pentShiftLeft (A ⊗ A') (Y ⊗ A₁) A₂ W).inv ▷ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocInv (unitObj B) (Y ⊗ A₁) (A₂ ⊗ W)) ◁ (k6Gen (C ⊗ₘ 𝟙 (Y ⊗ A₁)) A₂ W).hom ⊗≫
        (((k6Gen C (Y ⊗ A₁) (A₂ ⊗ W)).hom ▷ (assocInv ((A ⊗ A') ⊗ (Y ⊗ A₁)) A₂ W)) ▷ 𝟙 _ ≫ (((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) (A₂ ⊗ W))) ≫ (assocInv ((A ⊗ A') ⊗ (Y ⊗ A₁)) A₂ W)) ◁ (whiskerRightEquivCounit (assocUnit (A ⊗ A') (Y ⊗ A₁) A₂).symm W).inv) ⊗≫
        (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ◁ ((pentShiftLeft (A ⊗ A') (Y ⊗ A₁) A₂ W).inv ▷ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by bicategory

end Beta


section Core

variable {A A' Y A₁ A₂ W : B} (C : unitObj B ⟶ A ⊗ A')

/-- `frontStep` in the two kit letters: the slot `lunitInvTensor` and the strand lift of `k6Gen`. -/
private theorem frontStep_hom_dc {K : B} :
    (frontStep (W := W) (Y := Y) (K := K) C).hom =
      (((tensorFun B).map₂ ((lunitInvTensor Y K).hom ×ₘ 𝟙 (𝟙 W)) ≫
          (tensorRightComp (lunitInv (Y ⊗ K)) (assocInv (unitObj B) Y K) W).inv) ▷ (((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K) ⊗ₘ 𝟙 W)) ≫
        (α_ _ _ _).hom ≫ (lunitInv (Y ⊗ K) ⊗ₘ 𝟙 W) ◁ (rightStrandLift (k6Gen C Y K) W).hom := by
  simp only [frontStep, rightStrandLift, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]

/-- `prefixRegroupNoF⁻¹` as a chain: `k6Gen a•⁻¹`, the insert `(a ⊗ U)(a• ⊗ U)` (the whiskered counit of `(a, a•)` inverted), `pentShiftLeft⁻¹`. -/
private theorem pRNF_inv_dc :
    (prefixRegroupNoF (Bx := A ⊗ A') (P := Y) (S := A₂) (S' := A₁) (R' := W)).inv =
      𝟙 _ ⊗≫ (assocInv (A ⊗ A') (Y ⊗ A₁) (A₂ ⊗ W)) ◁ (k6Gen (assocInv (A ⊗ A') Y A₁) A₂ W).inv ⊗≫ (assocInv (A ⊗ A') (Y ⊗ A₁) (A₂ ⊗ W)) ◁ ((assocInv ((A ⊗ A') ⊗ (Y ⊗ A₁)) A₂ W) ◁ ((whiskerRightEquivCounit (assocUnit (A ⊗ A') (Y ⊗ A₁) A₂).symm W).inv ▷ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W))) ⊗≫
        (pentShiftLeft (A ⊗ A') (Y ⊗ A₁) A₂ W).inv ▷ (((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
  simp only [prefixRegroupNoF, whiskerRightEquivCounit, bicategoricalIsoComp, Iso.trans_inv, Iso.refl_inv, whiskerRightIso_inv,
    whiskerLeftIso_inv, Category.assoc]
  bicategory

/-- (core, right route) the right side of B2″ brought to the common form after (β). -/
private theorem core_rhs_dc :
    (𝟙 _ ⊗≫ (k6Gen (lunitInv (Y ⊗ A₁)) A₂ W).hom ▷ ((((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ ((lunitInv (Y ⊗ A₁)) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁ ((k6Gen (C ⊗ₘ 𝟙 (Y ⊗ A₁)) A₂ W).hom ▷ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫
        ((lunitInv (Y ⊗ A₁)) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁ (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁ (k6Gen (assocInv (A ⊗ A') Y A₁) A₂ W).hom) ⊗≫
        (frontMerge C (Y ⊗ A₁) (A₂ ⊗ W)).hom ▷ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 (A₂ ⊗ W)) ≫ (assocInv (((A ⊗ A') ⊗ Y) ⊗ A₁) A₂ W)) ⊗≫
        ((lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W)))) ◁ (prefixRegroupNoF (Bx := A ⊗ A') (P := Y) (S := A₂) (S' := A₁) (R' := W)).inv ⊗≫ 𝟙 _ :
      (assocInv (Y ⊗ A₁) A₂ W) ≫ (((lunitInv (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶
        (lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (𝟙 (A ⊗ A') ⊗ₘ (assocInv (Y ⊗ A₁) A₂ W)) ≫ (assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W) ≫ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) =
      𝟙 _ ⊗≫ (k6Gen (lunitInv (Y ⊗ A₁)) A₂ W).hom ▷ ((((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ (lunitInvTensor (Y ⊗ A₁) (A₂ ⊗ W)).hom ▷ (((assocInv ((unitObj B) ⊗ (Y ⊗ A₁)) A₂ W) ≫ (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫
        (lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ◁ ((𝟙 _ ⊗≫ (assocInv (unitObj B) (Y ⊗ A₁) (A₂ ⊗ W)) ◁ (k6Gen (C ⊗ₘ 𝟙 (Y ⊗ A₁)) A₂ W).hom ⊗≫ (k6Gen C (Y ⊗ A₁) (A₂ ⊗ W)).hom ▷ (assocInv ((A ⊗ A') ⊗ (Y ⊗ A₁)) A₂ W) ⊗≫
          (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ◁ (((assocInv (A ⊗ A') (Y ⊗ A₁) (A₂ ⊗ W)) ≫ (assocInv ((A ⊗ A') ⊗ (Y ⊗ A₁)) A₂ W)) ◁ (whiskerRightEquivCounit (assocUnit (A ⊗ A') (Y ⊗ A₁) A₂).symm W).inv) ⊗≫ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ◁ ((pentShiftLeft (A ⊗ A') (Y ⊗ A₁) A₂ W).inv ▷ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ :
            (assocInv (unitObj B) (Y ⊗ A₁) (A₂ ⊗ W)) ≫ (assocInv ((unitObj B) ⊗ (Y ⊗ A₁)) A₂ W) ≫ (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (𝟙 (A ⊗ A') ⊗ₘ (assocInv (Y ⊗ A₁) A₂ W)) ≫ (assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W) ≫ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)) ▷ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
  rw [pRNF_inv_dc]
  calc _ = 𝟙 _ ⊗≫ (k6Gen (lunitInv (Y ⊗ A₁)) A₂ W).hom ▷ ((((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ ((lunitInv (Y ⊗ A₁)) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁ ((k6Gen (C ⊗ₘ 𝟙 (Y ⊗ A₁)) A₂ W).hom ▷ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫
        ((((lunitInv (Y ⊗ A₁)) ⊗ₘ 𝟙 (A₂ ⊗ W)) ≫ ((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 (A₂ ⊗ W))) ◁ (k6Gen (assocInv (A ⊗ A') Y A₁) A₂ W).hom ≫ (frontMerge C (Y ⊗ A₁) (A₂ ⊗ W)).hom ▷ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 (A₂ ⊗ W)) ≫ (assocInv (((A ⊗ A') ⊗ Y) ⊗ A₁) A₂ W))) ⊗≫
        ((lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) (A₂ ⊗ W))) ◁ (k6Gen (assocInv (A ⊗ A') Y A₁) A₂ W).inv ⊗≫ ((lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) (A₂ ⊗ W)) ≫ (assocInv ((A ⊗ A') ⊗ (Y ⊗ A₁)) A₂ W)) ◁ ((whiskerRightEquivCounit (assocUnit (A ⊗ A') (Y ⊗ A₁) A₂).symm W).inv ▷ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫
        ((lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W)))) ◁ ((pentShiftLeft (A ⊗ A') (Y ⊗ A₁) A₂ W).inv ▷ (((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (k6Gen (lunitInv (Y ⊗ A₁)) A₂ W).hom ▷ ((((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ ((lunitInv (Y ⊗ A₁)) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁ ((k6Gen (C ⊗ₘ 𝟙 (Y ⊗ A₁)) A₂ W).hom ▷ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫
        ((frontMerge C (Y ⊗ A₁) (A₂ ⊗ W)).hom ▷ ((assocInv ((A ⊗ A') ⊗ (Y ⊗ A₁)) A₂ W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ≫ ((lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) (A₂ ⊗ W))) ◁ (k6Gen (assocInv (A ⊗ A') Y A₁) A₂ W).hom) ⊗≫
        ((lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) (A₂ ⊗ W))) ◁ (k6Gen (assocInv (A ⊗ A') Y A₁) A₂ W).inv ⊗≫ ((lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) (A₂ ⊗ W)) ≫ (assocInv ((A ⊗ A') ⊗ (Y ⊗ A₁)) A₂ W)) ◁ ((whiskerRightEquivCounit (assocUnit (A ⊗ A') (Y ⊗ A₁) A₂).symm W).inv ▷ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫
        ((lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W)))) ◁ ((pentShiftLeft (A ⊗ A') (Y ⊗ A₁) A₂ W).inv ▷ (((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (k6Gen (lunitInv (Y ⊗ A₁)) A₂ W).hom ▷ ((((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ ((lunitInv (Y ⊗ A₁)) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁ ((k6Gen (C ⊗ₘ 𝟙 (Y ⊗ A₁)) A₂ W).hom ▷ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ (frontMerge C (Y ⊗ A₁) (A₂ ⊗ W)).hom ▷ ((assocInv ((A ⊗ A') ⊗ (Y ⊗ A₁)) A₂ W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫
        ((lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) (A₂ ⊗ W))) ◁ ((k6Gen (assocInv (A ⊗ A') Y A₁) A₂ W).hom ≫ (k6Gen (assocInv (A ⊗ A') Y A₁) A₂ W).inv) ⊗≫ ((lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) (A₂ ⊗ W)) ≫ (assocInv ((A ⊗ A') ⊗ (Y ⊗ A₁)) A₂ W)) ◁ ((whiskerRightEquivCounit (assocUnit (A ⊗ A') (Y ⊗ A₁) A₂).symm W).inv ▷ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫
        ((lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W)))) ◁ ((pentShiftLeft (A ⊗ A') (Y ⊗ A₁) A₂ W).inv ▷ (((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (k6Gen (lunitInv (Y ⊗ A₁)) A₂ W).hom ▷ ((((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ (((lunitInv (Y ⊗ A₁)) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁ ((k6Gen (C ⊗ₘ 𝟙 (Y ⊗ A₁)) A₂ W).hom ▷ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ≫ (lunitInvTensor (Y ⊗ A₁) (A₂ ⊗ W)).hom ▷ ((((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 (A₂ ⊗ W)) ≫ (assocInv ((A ⊗ A') ⊗ (Y ⊗ A₁)) A₂ W)) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W))) ⊗≫
        (lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ◁ ((k6Gen C (Y ⊗ A₁) (A₂ ⊗ W)).hom ▷ ((assocInv ((A ⊗ A') ⊗ (Y ⊗ A₁)) A₂ W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W))) ⊗≫
        ((lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) (A₂ ⊗ W)) ≫ (assocInv ((A ⊗ A') ⊗ (Y ⊗ A₁)) A₂ W)) ◁ ((whiskerRightEquivCounit (assocUnit (A ⊗ A') (Y ⊗ A₁) A₂).symm W).inv ▷ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ ((lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W)))) ◁ ((pentShiftLeft (A ⊗ A') (Y ⊗ A₁) A₂ W).inv ▷ (((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W))) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, whiskerLeft_id, frontMerge_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (k6Gen (lunitInv (Y ⊗ A₁)) A₂ W).hom ▷ ((((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ ((lunitInvTensor (Y ⊗ A₁) (A₂ ⊗ W)).hom ▷ (((assocInv ((unitObj B) ⊗ (Y ⊗ A₁)) A₂ W) ≫ (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ≫ ((lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (assocInv (unitObj B) (Y ⊗ A₁) (A₂ ⊗ W))) ◁ ((k6Gen (C ⊗ₘ 𝟙 (Y ⊗ A₁)) A₂ W).hom ▷ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W))) ⊗≫
        (lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ◁ ((k6Gen C (Y ⊗ A₁) (A₂ ⊗ W)).hom ▷ ((assocInv ((A ⊗ A') ⊗ (Y ⊗ A₁)) A₂ W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W))) ⊗≫
        ((lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) (A₂ ⊗ W)) ≫ (assocInv ((A ⊗ A') ⊗ (Y ⊗ A₁)) A₂ W)) ◁ ((whiskerRightEquivCounit (assocUnit (A ⊗ A') (Y ⊗ A₁) A₂).symm W).inv ▷ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ ((lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W)))) ◁ ((pentShiftLeft (A ⊗ A') (Y ⊗ A₁) A₂ W).inv ▷ (((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by bicategory

/-- (core, left route) the left side of B2″ brought to the common form: reorder the `C`-cells behind the `L•`-cells, then (α) and (β). -/
private theorem core_lhs_dc :
    (𝟙 _ ⊗≫ (assocInv (Y ⊗ A₁) A₂ W) ◁ ((frontStep (Y := Y ⊗ A₁) (K := A₂) (W := W) C).hom ▷ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫
        (passFront C (assocInv (Y ⊗ A₁) A₂ W)).hom ▷ (((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ :
      (assocInv (Y ⊗ A₁) A₂ W) ≫ (((lunitInv (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶
        (lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (𝟙 (A ⊗ A') ⊗ₘ (assocInv (Y ⊗ A₁) A₂ W)) ≫ (assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W) ≫ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) =
      𝟙 _ ⊗≫ (k6Gen (lunitInv (Y ⊗ A₁)) A₂ W).hom ▷ ((((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ (lunitInvTensor (Y ⊗ A₁) (A₂ ⊗ W)).hom ▷ (((assocInv ((unitObj B) ⊗ (Y ⊗ A₁)) A₂ W) ≫ (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫
        (lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ◁ ((𝟙 _ ⊗≫ (assocInv (unitObj B) (Y ⊗ A₁) (A₂ ⊗ W)) ◁ (k6Gen (C ⊗ₘ 𝟙 (Y ⊗ A₁)) A₂ W).hom ⊗≫ (k6Gen C (Y ⊗ A₁) (A₂ ⊗ W)).hom ▷ (assocInv ((A ⊗ A') ⊗ (Y ⊗ A₁)) A₂ W) ⊗≫
          (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ◁ (((assocInv (A ⊗ A') (Y ⊗ A₁) (A₂ ⊗ W)) ≫ (assocInv ((A ⊗ A') ⊗ (Y ⊗ A₁)) A₂ W)) ◁ (whiskerRightEquivCounit (assocUnit (A ⊗ A') (Y ⊗ A₁) A₂).symm W).inv) ⊗≫ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ◁ ((pentShiftLeft (A ⊗ A') (Y ⊗ A₁) A₂ W).inv ▷ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ :
            (assocInv (unitObj B) (Y ⊗ A₁) (A₂ ⊗ W)) ≫ (assocInv ((unitObj B) ⊗ (Y ⊗ A₁)) A₂ W) ≫ (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (𝟙 (A ⊗ A') ⊗ₘ (assocInv (Y ⊗ A₁) A₂ W)) ≫ (assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W) ≫ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)) ▷ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
  rw [frontStep_hom_dc, passFront_hom, frontMerge_hom, passCore_hom]
  calc _ = 𝟙 _ ⊗≫ (assocInv (Y ⊗ A₁) A₂ W) ◁ (((tensorFun B).map₂ ((lunitInvTensor (Y ⊗ A₁) A₂).hom ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp (lunitInv ((Y ⊗ A₁) ⊗ A₂)) (assocInv (unitObj B) (Y ⊗ A₁) A₂) W).inv) ▷ ((((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W))) ⊗≫
        (assocInv (Y ⊗ A₁) A₂ W) ◁ (((lunitInv ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ◁ ((rightStrandLift (k6Gen C (Y ⊗ A₁) A₂) W).hom ▷ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ≫ (lunitInvTensor ((Y ⊗ A₁) ⊗ A₂) W).hom ▷ ((((C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ A₂)) ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W))) ⊗≫
        ((assocInv (Y ⊗ A₁) A₂ W) ≫ (lunitInv (((Y ⊗ A₁) ⊗ A₂) ⊗ W))) ◁ ((k6Gen C ((Y ⊗ A₁) ⊗ A₂) W).hom ▷ (((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W))) ⊗≫ (lunitInvNaturalityWeak (assocInv (Y ⊗ A₁) A₂ W)).hom ▷ ((C ⊗ₘ 𝟙 (((Y ⊗ A₁) ⊗ A₂) ⊗ W)) ≫ (assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W) ≫ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫
        (lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ◁ ((blockInterchange C (assocInv (Y ⊗ A₁) A₂ W)).hom ▷ ((assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W) ≫ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocInv (Y ⊗ A₁) A₂ W) ◁ (((tensorFun B).map₂ ((lunitInvTensor (Y ⊗ A₁) A₂).hom ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp (lunitInv ((Y ⊗ A₁) ⊗ A₂)) (assocInv (unitObj B) (Y ⊗ A₁) A₂) W).inv) ▷ ((((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W))) ⊗≫
        (assocInv (Y ⊗ A₁) A₂ W) ◁ ((lunitInvTensor ((Y ⊗ A₁) ⊗ A₂) W).hom ▷ ((((assocInv (unitObj B) (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ≫ ((lunitInv (((Y ⊗ A₁) ⊗ A₂) ⊗ W)) ≫ (assocInv (unitObj B) ((Y ⊗ A₁) ⊗ A₂) W)) ◁ ((rightStrandLift (k6Gen C (Y ⊗ A₁) A₂) W).hom ▷ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W))) ⊗≫
        ((assocInv (Y ⊗ A₁) A₂ W) ≫ (lunitInv (((Y ⊗ A₁) ⊗ A₂) ⊗ W))) ◁ ((k6Gen C ((Y ⊗ A₁) ⊗ A₂) W).hom ▷ (((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W))) ⊗≫ (lunitInvNaturalityWeak (assocInv (Y ⊗ A₁) A₂ W)).hom ▷ ((C ⊗ₘ 𝟙 (((Y ⊗ A₁) ⊗ A₂) ⊗ W)) ≫ (assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W) ≫ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫
        (lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ◁ ((blockInterchange C (assocInv (Y ⊗ A₁) A₂ W)).hom ▷ ((assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W) ≫ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (assocInv (Y ⊗ A₁) A₂ W) ◁ (((tensorFun B).map₂ ((lunitInvTensor (Y ⊗ A₁) A₂).hom ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp (lunitInv ((Y ⊗ A₁) ⊗ A₂)) (assocInv (unitObj B) (Y ⊗ A₁) A₂) W).inv) ▷ ((((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W))) ⊗≫ (assocInv (Y ⊗ A₁) A₂ W) ◁ ((lunitInvTensor ((Y ⊗ A₁) ⊗ A₂) W).hom ▷ ((((assocInv (unitObj B) (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W))) ⊗≫
        (((assocInv (Y ⊗ A₁) A₂ W) ≫ (lunitInv (((Y ⊗ A₁) ⊗ A₂) ⊗ W))) ◁ (𝟙 _ ⊗≫ (assocInv (unitObj B) ((Y ⊗ A₁) ⊗ A₂) W) ◁ ((rightStrandLift (k6Gen C (Y ⊗ A₁) A₂) W).hom ▷ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ (k6Gen C ((Y ⊗ A₁) ⊗ A₂) W).hom ▷ (((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ :
            (assocInv (unitObj B) ((Y ⊗ A₁) ⊗ A₂) W) ≫ (((assocInv (unitObj B) (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶ ((C ⊗ₘ 𝟙 (((Y ⊗ A₁) ⊗ A₂) ⊗ W)) ≫ (assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W)) ≫ (((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W))) ≫ (lunitInvNaturalityWeak (assocInv (Y ⊗ A₁) A₂ W)).hom ▷ (((C ⊗ₘ 𝟙 (((Y ⊗ A₁) ⊗ A₂) ⊗ W)) ≫ (assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W)) ≫ (((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)))) ⊗≫
        (lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ◁ ((blockInterchange C (assocInv (Y ⊗ A₁) A₂ W)).hom ▷ ((assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W) ≫ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocInv (Y ⊗ A₁) A₂ W) ◁ (((tensorFun B).map₂ ((lunitInvTensor (Y ⊗ A₁) A₂).hom ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp (lunitInv ((Y ⊗ A₁) ⊗ A₂)) (assocInv (unitObj B) (Y ⊗ A₁) A₂) W).inv) ▷ ((((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W))) ⊗≫ (assocInv (Y ⊗ A₁) A₂ W) ◁ ((lunitInvTensor ((Y ⊗ A₁) ⊗ A₂) W).hom ▷ ((((assocInv (unitObj B) (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W))) ⊗≫
        ((lunitInvNaturalityWeak (assocInv (Y ⊗ A₁) A₂ W)).hom ▷ ((assocInv (unitObj B) ((Y ⊗ A₁) ⊗ A₂) W) ≫ (((assocInv (unitObj B) (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ≫ ((lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (𝟙 (unitObj B) ⊗ₘ (assocInv (Y ⊗ A₁) A₂ W))) ◁ (𝟙 _ ⊗≫ (assocInv (unitObj B) ((Y ⊗ A₁) ⊗ A₂) W) ◁ ((rightStrandLift (k6Gen C (Y ⊗ A₁) A₂) W).hom ▷ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ (k6Gen C ((Y ⊗ A₁) ⊗ A₂) W).hom ▷ (((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ :
            (assocInv (unitObj B) ((Y ⊗ A₁) ⊗ A₂) W) ≫ (((assocInv (unitObj B) (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶ ((C ⊗ₘ 𝟙 (((Y ⊗ A₁) ⊗ A₂) ⊗ W)) ≫ (assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W)) ≫ (((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)))) ⊗≫
        (lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ◁ ((blockInterchange C (assocInv (Y ⊗ A₁) A₂ W)).hom ▷ ((assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W) ≫ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (𝟙 _ ⊗≫ assocInv (Y ⊗ A₁) A₂ W ◁ ((tensorFun B).map₂ ((lunitInvTensor (Y ⊗ A₁) A₂).hom ×ₘ 𝟙 (𝟙 W)) ≫
          (tensorRightComp (lunitInv ((Y ⊗ A₁) ⊗ A₂)) (assocInv (unitObj B) (Y ⊗ A₁) A₂) W).inv) ⊗≫
        assocInv (Y ⊗ A₁) A₂ W ◁ ((lunitInvTensor ((Y ⊗ A₁) ⊗ A₂) W).hom ▷ (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W)) ⊗≫
        (lunitInvNaturalityWeak (assocInv (Y ⊗ A₁) A₂ W)).hom ▷ (assocInv (unitObj B) ((Y ⊗ A₁) ⊗ A₂) W ≫ (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ :
      assocInv (Y ⊗ A₁) A₂ W ≫ ((lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶
        lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W)) ≫ (𝟙 (unitObj B) ⊗ₘ assocInv (Y ⊗ A₁) A₂ W) ≫ assocInv (unitObj B) ((Y ⊗ A₁) ⊗ A₂) W ≫
          (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W)) ▷ ((((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ (lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ◁ ((𝟙 _ ⊗≫ ((𝟙 (unitObj B) ⊗ₘ (assocInv (Y ⊗ A₁) A₂ W)) ≫ (assocInv (unitObj B) ((Y ⊗ A₁) ⊗ A₂) W)) ◁ (rightStrandLift (k6Gen C (Y ⊗ A₁) A₂) W).hom ⊗≫ (𝟙 (unitObj B) ⊗ₘ (assocInv (Y ⊗ A₁) A₂ W)) ◁ ((k6Gen C ((Y ⊗ A₁) ⊗ A₂) W).hom ▷ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)) ⊗≫ (blockInterchange C (assocInv (Y ⊗ A₁) A₂ W)).hom ▷ ((assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W) ≫ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ :
            (𝟙 (unitObj B) ⊗ₘ (assocInv (Y ⊗ A₁) A₂ W)) ≫ (assocInv (unitObj B) ((Y ⊗ A₁) ⊗ A₂) W) ≫ ((assocInv (unitObj B) (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (𝟙 (A ⊗ A') ⊗ₘ (assocInv (Y ⊗ A₁) A₂ W)) ≫ (assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W) ≫ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)) ▷ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 _ ⊗≫ (k6Gen (lunitInv (Y ⊗ A₁)) A₂ W).hom ⊗≫
        (lunitInvTensor (Y ⊗ A₁) (A₂ ⊗ W)).hom ▷ assocInv (unitObj B ⊗ (Y ⊗ A₁)) A₂ W ⊗≫
        lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W)) ◁ ((assocInv (unitObj B) (Y ⊗ A₁) (A₂ ⊗ W) ≫ assocInv (unitObj B ⊗ (Y ⊗ A₁)) A₂ W) ◁
          (whiskerRightEquivCounit (assocUnit (unitObj B) (Y ⊗ A₁) A₂).symm W).inv) ⊗≫
        lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W)) ◁ ((pentShiftLeft (unitObj B) (Y ⊗ A₁) A₂ W).inv ▷ (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ :
      assocInv (Y ⊗ A₁) A₂ W ≫ ((lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶
        lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W)) ≫ (𝟙 (unitObj B) ⊗ₘ assocInv (Y ⊗ A₁) A₂ W) ≫ assocInv (unitObj B) ((Y ⊗ A₁) ⊗ A₂) W ≫
          (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W)) ▷ ((((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ (lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ◁ ((𝟙 _ ⊗≫ ((𝟙 (unitObj B) ⊗ₘ (assocInv (Y ⊗ A₁) A₂ W)) ≫ (assocInv (unitObj B) ((Y ⊗ A₁) ⊗ A₂) W)) ◁ (rightStrandLift (k6Gen C (Y ⊗ A₁) A₂) W).hom ⊗≫ (𝟙 (unitObj B) ⊗ₘ (assocInv (Y ⊗ A₁) A₂ W)) ◁ ((k6Gen C ((Y ⊗ A₁) ⊗ A₂) W).hom ▷ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)) ⊗≫ (blockInterchange C (assocInv (Y ⊗ A₁) A₂ W)).hom ▷ ((assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W) ≫ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ :
            (𝟙 (unitObj B) ⊗ₘ (assocInv (Y ⊗ A₁) A₂ W)) ≫ (assocInv (unitObj B) ((Y ⊗ A₁) ⊗ A₂) W) ≫ ((assocInv (unitObj B) (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (𝟙 (A ⊗ A') ⊗ₘ (assocInv (Y ⊗ A₁) A₂ W)) ≫ (assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W) ≫ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W)) ▷ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
        rw [lunitInv_front_assocInv_dc]
    _ = 𝟙 _ ⊗≫ (k6Gen (lunitInv (Y ⊗ A₁)) A₂ W).hom ▷ ((((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ (lunitInvTensor (Y ⊗ A₁) (A₂ ⊗ W)).hom ▷ (((assocInv ((unitObj B) ⊗ (Y ⊗ A₁)) A₂ W) ≫ (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ (lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ◁ ((𝟙 _ ⊗≫
        ((assocInv (unitObj B) (Y ⊗ A₁) (A₂ ⊗ W) ≫ assocInv (unitObj B ⊗ (Y ⊗ A₁)) A₂ W) ◁
            (whiskerRightEquivCounit (assocUnit (unitObj B) (Y ⊗ A₁) A₂).symm W).inv) ▷
          (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⊗≫
        ((pentShiftLeft (unitObj B) (Y ⊗ A₁) A₂ W).inv ▷ (assocInv (unitObj B) (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W)) ▷
          (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⊗≫
        ((𝟙 (unitObj B) ⊗ₘ assocInv (Y ⊗ A₁) A₂ W) ≫ assocInv (unitObj B) ((Y ⊗ A₁) ⊗ A₂) W) ◁
          (rightStrandLift (k6Gen C (Y ⊗ A₁) A₂) W).hom ⊗≫
        (𝟙 (unitObj B) ⊗ₘ assocInv (Y ⊗ A₁) A₂ W) ◁
          ((k6Gen C ((Y ⊗ A₁) ⊗ A₂) W).hom ▷ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W)) ⊗≫
        (blockInterchange C (assocInv (Y ⊗ A₁) A₂ W)).hom ▷
          (assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ :
      assocInv (unitObj B) (Y ⊗ A₁) (A₂ ⊗ W) ≫ assocInv (unitObj B ⊗ (Y ⊗ A₁)) A₂ W ≫ (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶
        (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (𝟙 (A ⊗ A') ⊗ₘ assocInv (Y ⊗ A₁) A₂ W) ≫ assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W ≫
          (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W)) ▷ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [regroup_pass_dc]

/-- B2″: the left route equals the right route after the double-slot pass. -/
private theorem b2_core_dc :
    (𝟙 _ ⊗≫ (assocInv (Y ⊗ A₁) A₂ W) ◁ ((frontStep (Y := Y ⊗ A₁) (K := A₂) (W := W) C).hom ▷ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫
        (passFront C (assocInv (Y ⊗ A₁) A₂ W)).hom ▷ (((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ :
      (assocInv (Y ⊗ A₁) A₂ W) ≫ (((lunitInv (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶
        (lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (𝟙 (A ⊗ A') ⊗ₘ (assocInv (Y ⊗ A₁) A₂ W)) ≫ (assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W) ≫ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) =
      (𝟙 _ ⊗≫ (k6Gen (lunitInv (Y ⊗ A₁)) A₂ W).hom ▷ ((((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ ((lunitInv (Y ⊗ A₁)) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁ ((k6Gen (C ⊗ₘ 𝟙 (Y ⊗ A₁)) A₂ W).hom ▷ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫
        ((lunitInv (Y ⊗ A₁)) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁ (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁ (k6Gen (assocInv (A ⊗ A') Y A₁) A₂ W).hom) ⊗≫
        (frontMerge C (Y ⊗ A₁) (A₂ ⊗ W)).hom ▷ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 (A₂ ⊗ W)) ≫ (assocInv (((A ⊗ A') ⊗ Y) ⊗ A₁) A₂ W)) ⊗≫
        ((lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W)))) ◁ (prefixRegroupNoF (Bx := A ⊗ A') (P := Y) (S := A₂) (S' := A₁) (R' := W)).inv ⊗≫ 𝟙 _ :
      (assocInv (Y ⊗ A₁) A₂ W) ≫ (((lunitInv (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶
        (lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (𝟙 (A ⊗ A') ⊗ₘ (assocInv (Y ⊗ A₁) A₂ W)) ≫ (assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W) ≫ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) := by
  rw [core_lhs_dc, core_rhs_dc]

end Core

section B2Helpers

variable {A A' Y A₁ A₂ W : B} (C : unitObj B ⟶ A ⊗ A') (Φ₂ : unitObj B ⟶ (Y ⊗ A₁) ⊗ (A₂ ⊗ W))

/-- (S1-L) the left side of B2, with the front identity's left side `B2′ₗ` isolated under `Φ₂` and the common tail
`passCore C Φ₂ ▷ _ ⊗≫ L• ◁ (C ⊗ U) ◁ (tensorLeftComp ▷ _)` behind it. -/
private theorem b2_lhs_hom_dc :
    (pextF₂ C (Φ₂ ≫ assocInv (Y ⊗ A₁) A₂ W)).hom =
      𝟙 _ ⊗≫
        Φ₂ ◁ (𝟙 _ ⊗≫ assocInv (Y ⊗ A₁) A₂ W ◁ (frontConv₂ C).hom ⊗≫
          (passFront C (assocInv (Y ⊗ A₁) A₂ W)).hom ▷
            ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ :
          assocInv (Y ⊗ A₁) A₂ W ≫ (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶
            lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W)) ≫ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (𝟙 (A ⊗ A') ⊗ₘ assocInv (Y ⊗ A₁) A₂ W) ≫
              assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫
              ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫
        (passCore C Φ₂).hom ▷
          ((𝟙 (A ⊗ A') ⊗ₘ assocInv (Y ⊗ A₁) A₂ W) ≫ assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W ≫
            (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫
        lunitInv (unitObj B) ◁ ((C ⊗ₘ 𝟙 (unitObj B)) ◁
          ((tensorLeftComp (A ⊗ A') Φ₂ (assocInv (Y ⊗ A₁) A₂ W)).hom ▷
            (assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫
              ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)))) ⊗≫ 𝟙 _ := by
  simp only [pextF₂, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.comp_id]
  rw [pext_hom_eq_passFront, passFront_comp]
  bicategory

/-- (S1-R) the right side of B2: `pextF₁` and `passFront` unfolded, `prefixRegroupNoF⁻¹` exchanged with `passCore C Φ₂ ▷ _` (disjoint
letters), the front identity's right side `B2′ᵣ` isolated under `Φ₂`, the same common tail behind it. -/
private theorem b2_rhs_hom_dc :
    (Iso.refl _ ≪⊗≫
        whiskerLeftIso Φ₂ (whiskerRightIso (k12Gen A₁ A₂ (lunitInv Y) W) ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ≪⊗≫
        whiskerLeftIso Φ₂ (whiskerLeftIso ((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 (A₂ ⊗ W)) (k12Gen A₁ A₂ (C ⊗ₘ 𝟙 Y) W)) ≪⊗≫
        whiskerRightIso (pextF₁ C Φ₂) (assocInv (((A ⊗ A') ⊗ Y) ⊗ A₁) A₂ W) ≪⊗≫
        whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (C ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso (𝟙 (A ⊗ A') ⊗ₘ Φ₂)
          (prefixRegroupNoF (Bx := A ⊗ A') (P := Y) (S := A₂) (S' := A₁) (R' := W)).symm)) ≪⊗≫
        whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (C ⊗ₘ 𝟙 (unitObj B))
          (whiskerRightIso (tensorLeftComp (A ⊗ A') Φ₂ (assocInv (Y ⊗ A₁) A₂ W))
            (assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫
              ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)))) ≪⊗≫
        Iso.refl _ :
        (Φ₂ ≫ assocInv (Y ⊗ A₁) A₂ W) ≫ (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≅
          lunitInv (unitObj B) ≫ (C ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (A ⊗ A') ⊗ₘ (Φ₂ ≫ assocInv (Y ⊗ A₁) A₂ W)) ≫
            assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫
            ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)).hom =
      𝟙 _ ⊗≫
        Φ₂ ◁ (𝟙 _ ⊗≫ (k12Gen A₁ A₂ (lunitInv Y) W).hom ▷ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⊗≫
          ((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁ (k12Gen A₁ A₂ (C ⊗ₘ 𝟙 Y) W).hom ⊗≫
          (frontStep (K := A₁) (W := A₂ ⊗ W) C).hom ▷ assocInv (((A ⊗ A') ⊗ Y) ⊗ A₁) A₂ W ⊗≫
          (frontMerge C (Y ⊗ A₁) (A₂ ⊗ W)).hom ▷
            ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 (A₂ ⊗ W)) ≫ assocInv (((A ⊗ A') ⊗ Y) ⊗ A₁) A₂ W) ⊗≫
          (lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W)) ≫ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W)))) ◁
            (prefixRegroupNoF (Bx := A ⊗ A') (P := Y) (S := A₂) (S' := A₁) (R' := W)).inv ⊗≫ 𝟙 _ :
          assocInv (Y ⊗ A₁) A₂ W ≫ (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶
            lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W)) ≫ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (𝟙 (A ⊗ A') ⊗ₘ assocInv (Y ⊗ A₁) A₂ W) ≫
              assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫
              ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫
        (passCore C Φ₂).hom ▷
          ((𝟙 (A ⊗ A') ⊗ₘ assocInv (Y ⊗ A₁) A₂ W) ≫ assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W ≫
            (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫
        lunitInv (unitObj B) ◁ ((C ⊗ₘ 𝟙 (unitObj B)) ◁
          ((tensorLeftComp (A ⊗ A') Φ₂ (assocInv (Y ⊗ A₁) A₂ W)).hom ▷
            (assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫
              ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)))) ⊗≫ 𝟙 _ := by
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.comp_id]
  rw [pextF₁_hom_passFront, passFront_hom]
  calc _ = 𝟙 _ ⊗≫ Φ₂ ◁ ((k12Gen A₁ A₂ (lunitInv Y) W).hom ▷ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫
        Φ₂ ◁ (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁ (k12Gen A₁ A₂ (C ⊗ₘ 𝟙 Y) W).hom) ⊗≫
        Φ₂ ◁ ((frontStep (K := A₁) (W := A₂ ⊗ W) C).hom ▷ assocInv (((A ⊗ A') ⊗ Y) ⊗ A₁) A₂ W) ⊗≫
        Φ₂ ◁ ((frontMerge C (Y ⊗ A₁) (A₂ ⊗ W)).hom ▷
          ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 (A₂ ⊗ W)) ≫ assocInv (((A ⊗ A') ⊗ Y) ⊗ A₁) A₂ W)) ⊗≫
        ((passCore C Φ₂).hom ▷
            (assocInv (A ⊗ A') (Y ⊗ A₁) (A₂ ⊗ W) ≫ (assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 (A₂ ⊗ W)) ≫
              assocInv (((A ⊗ A') ⊗ Y) ⊗ A₁) A₂ W) ≫
          (lunitInv (unitObj B) ≫ (C ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (A ⊗ A') ⊗ₘ Φ₂)) ◁
            (prefixRegroupNoF (Bx := A ⊗ A') (P := Y) (S := A₂) (S' := A₁) (R' := W)).inv) ⊗≫
        lunitInv (unitObj B) ◁ ((C ⊗ₘ 𝟙 (unitObj B)) ◁
          ((tensorLeftComp (A ⊗ A') Φ₂ (assocInv (Y ⊗ A₁) A₂ W)).hom ▷
            (assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫
              ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ Φ₂ ◁ ((k12Gen A₁ A₂ (lunitInv Y) W).hom ▷ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫
        Φ₂ ◁ (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁ (k12Gen A₁ A₂ (C ⊗ₘ 𝟙 Y) W).hom) ⊗≫
        Φ₂ ◁ ((frontStep (K := A₁) (W := A₂ ⊗ W) C).hom ▷ assocInv (((A ⊗ A') ⊗ Y) ⊗ A₁) A₂ W) ⊗≫
        Φ₂ ◁ ((frontMerge C (Y ⊗ A₁) (A₂ ⊗ W)).hom ▷
          ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 (A₂ ⊗ W)) ≫ assocInv (((A ⊗ A') ⊗ Y) ⊗ A₁) A₂ W)) ⊗≫
        ((Φ₂ ≫ lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W)) ≫ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W)))) ◁
            (prefixRegroupNoF (Bx := A ⊗ A') (P := Y) (S := A₂) (S' := A₁) (R' := W)).inv ≫
          (passCore C Φ₂).hom ▷
            ((𝟙 (A ⊗ A') ⊗ₘ assocInv (Y ⊗ A₁) A₂ W) ≫ assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W ≫
              (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W))) ⊗≫
        lunitInv (unitObj B) ◁ ((C ⊗ₘ 𝟙 (unitObj B)) ◁
          ((tensorLeftComp (A ⊗ A') Φ₂ (assocInv (Y ⊗ A₁) A₂ W)).hom ▷
            (assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫
              ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by bicategory

/-- (B2′) the front identity, `Φ₂` whiskered away. -/
private theorem b2_front_dc :
    (𝟙 _ ⊗≫ assocInv (Y ⊗ A₁) A₂ W ◁ (frontConv₂ C).hom ⊗≫
        (passFront C (assocInv (Y ⊗ A₁) A₂ W)).hom ▷
          ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ :
        assocInv (Y ⊗ A₁) A₂ W ≫ (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶
          lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W)) ≫ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (𝟙 (A ⊗ A') ⊗ₘ assocInv (Y ⊗ A₁) A₂ W) ≫
            assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫
            ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) =
      𝟙 _ ⊗≫ (k12Gen A₁ A₂ (lunitInv Y) W).hom ▷ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⊗≫
        ((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁ (k12Gen A₁ A₂ (C ⊗ₘ 𝟙 Y) W).hom ⊗≫
        (frontStep (K := A₁) (W := A₂ ⊗ W) C).hom ▷ assocInv (((A ⊗ A') ⊗ Y) ⊗ A₁) A₂ W ⊗≫
        (frontMerge C (Y ⊗ A₁) (A₂ ⊗ W)).hom ▷
          ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 (A₂ ⊗ W)) ≫ assocInv (((A ⊗ A') ⊗ Y) ⊗ A₁) A₂ W) ⊗≫
        (lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W)) ≫ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W)))) ◁
          (prefixRegroupNoF (Bx := A ⊗ A') (P := Y) (S := A₂) (S' := A₁) (R' := W)).inv ⊗≫ 𝟙 _ := by
  calc _ = 𝟙 _ ⊗≫ (assocInv (Y ⊗ A₁) A₂ W) ◁
                  ((tensorRightComp ((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) (((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) W).hom ≫
            (tensorFun B).map₂ ((frontStep C (K := A₁) (W := A₂)).hom ×ₘ 𝟙 (𝟙 W)) ≫
            (tensorRightComp (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 A₂) (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ≫ (assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂)) W).inv ≫
            ((lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ◁
              (tensorRightComp ((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) (assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) W).inv) ⊗≫
        (𝟙 _ ⊗≫ (assocInv (Y ⊗ A₁) A₂ W) ◁ ((frontStep (Y := Y ⊗ A₁) (K := A₂) (W := W) C).hom ▷ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫
        (passFront C (assocInv (Y ⊗ A₁) A₂ W)).hom ▷ (((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ :
      (assocInv (Y ⊗ A₁) A₂ W) ≫ (((lunitInv (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶
        (lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (𝟙 (A ⊗ A') ⊗ₘ (assocInv (Y ⊗ A₁) A₂ W)) ≫ (assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W) ≫ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
        simp only [frontConv₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
          PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (assocInv (Y ⊗ A₁) A₂ W) ◁
                  ((tensorRightComp ((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) (((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) W).hom ≫
            (tensorFun B).map₂ ((frontStep C (K := A₁) (W := A₂)).hom ×ₘ 𝟙 (𝟙 W)) ≫
            (tensorRightComp (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 A₂) (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ≫ (assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂)) W).inv ≫
            ((lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ◁
              (tensorRightComp ((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) (assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) W).inv) ⊗≫
        (𝟙 _ ⊗≫ (k6Gen (lunitInv (Y ⊗ A₁)) A₂ W).hom ▷ ((((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ ((lunitInv (Y ⊗ A₁)) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁ ((k6Gen (C ⊗ₘ 𝟙 (Y ⊗ A₁)) A₂ W).hom ▷ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫
        ((lunitInv (Y ⊗ A₁)) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁ (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁ (k6Gen (assocInv (A ⊗ A') Y A₁) A₂ W).hom) ⊗≫
        (frontMerge C (Y ⊗ A₁) (A₂ ⊗ W)).hom ▷ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 (A₂ ⊗ W)) ≫ (assocInv (((A ⊗ A') ⊗ Y) ⊗ A₁) A₂ W)) ⊗≫
        ((lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W)))) ◁ (prefixRegroupNoF (Bx := A ⊗ A') (P := Y) (S := A₂) (S' := A₁) (R' := W)).inv ⊗≫ 𝟙 _ :
      (assocInv (Y ⊗ A₁) A₂ W) ≫ (((lunitInv (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶
        (lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (𝟙 (A ⊗ A') ⊗ₘ (assocInv (Y ⊗ A₁) A₂ W)) ≫ (assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W) ≫ ((assocInv (A ⊗ A') (Y ⊗ A₁) A₂) ⊗ₘ 𝟙 W) ≫ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
        rw [b2_core_dc]
    _ = 𝟙 _ ⊗≫     (𝟙 _ ⊗≫ assocInv (Y ⊗ A₁) A₂ W ◁
          ((tensorRightComp ((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) (((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) W).hom ≫
            (tensorFun B).map₂ ((frontStep C (K := A₁) (W := A₂)).hom ×ₘ 𝟙 (𝟙 W)) ≫
            (tensorRightComp (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 A₂) (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ≫ (assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂)) W).inv ≫
            ((lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ◁
              (tensorRightComp ((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) (assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) W).inv) ⊗≫
        (k6Gen (lunitInv (Y ⊗ A₁)) A₂ W).hom ▷
          ((((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫
        (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁
          ((k6Gen (C ⊗ₘ 𝟙 (Y ⊗ A₁)) A₂ W).hom ▷ ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ⊗≫
        (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁
          (((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁ (k6Gen (assocInv (A ⊗ A') Y A₁) A₂ W).hom) ⊗≫ 𝟙 _ :
        assocInv (Y ⊗ A₁) A₂ W ≫ (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶
          (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 (A₂ ⊗ W)) ≫ ((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 (A₂ ⊗ W)) ≫ (assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 (A₂ ⊗ W)) ≫
            assocInv (((A ⊗ A') ⊗ Y) ⊗ A₁) A₂ W) ⊗≫
        (frontMerge C (Y ⊗ A₁) (A₂ ⊗ W)).hom ▷ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 (A₂ ⊗ W)) ≫ (assocInv (((A ⊗ A') ⊗ Y) ⊗ A₁) A₂ W)) ⊗≫ ((lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W)))) ◁ (prefixRegroupNoF (Bx := A ⊗ A') (P := Y) (S := A₂) (S' := A₁) (R' := W)).inv ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (      𝟙 _ ⊗≫ (k12Gen A₁ A₂ (lunitInv Y) W).hom ▷ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⊗≫
        ((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 (A₂ ⊗ W)) ◁ (k12Gen A₁ A₂ (C ⊗ₘ 𝟙 Y) W).hom ⊗≫
        (frontStep (K := A₁) (W := A₂ ⊗ W) C).hom ▷ assocInv (((A ⊗ A') ⊗ Y) ⊗ A₁) A₂ W ⊗≫ 𝟙 _ :
                assocInv (Y ⊗ A₁) A₂ W ≫ (((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ≫ ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W) ⟶
          (lunitInv (Y ⊗ A₁) ⊗ₘ 𝟙 (A₂ ⊗ W)) ≫ ((C ⊗ₘ 𝟙 (Y ⊗ A₁)) ⊗ₘ 𝟙 (A₂ ⊗ W)) ≫ (assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 (A₂ ⊗ W)) ≫
            assocInv (((A ⊗ A') ⊗ Y) ⊗ A₁) A₂ W) ⊗≫
        (frontMerge C (Y ⊗ A₁) (A₂ ⊗ W)).hom ▷ (((assocInv (A ⊗ A') Y A₁) ⊗ₘ 𝟙 (A₂ ⊗ W)) ≫ (assocInv (((A ⊗ A') ⊗ Y) ⊗ A₁) A₂ W)) ⊗≫ ((lunitInv ((Y ⊗ A₁) ⊗ (A₂ ⊗ W))) ≫ (C ⊗ₘ 𝟙 ((Y ⊗ A₁) ⊗ (A₂ ⊗ W)))) ◁ (prefixRegroupNoF (Bx := A ⊗ A') (P := Y) (S := A₂) (S' := A₁) (R' := W)).inv ⊗≫ 𝟙 _ := by
        rw [double_slot_pass_dc]
    _ = _ := by bicategory

end B2Helpers

section AssocInv

variable {A A' Y A₁ A₂ W : B} (C : unitObj B ⟶ A ⊗ A') (Φ₂ : unitObj B ⟶ (Y ⊗ A₁) ⊗ (A₂ ⊗ W))

/-- **(B2) The two-factor front at a prefix extended by `a•`.** The two front pieces pass `a•_{Y⊗A₁,A₂,W}` (`k12Gen` at `L•_Y`, at `C ⊗ U_Y`),
the one-factor front at the shorter prefix (`pextF₁`, strand `A₂ ⊗ W`), and `a•` is read back in the slot (`prefixRegroupNoF⁻¹`) and merged
into the prefix (`tensorLeftComp`).
PROOF PLAN (lv; both sides are isomorphisms `Φ₂ ⊙ a• ⊙ ((L•_Y ⊗ U) ⊗ U) ⊗ U ⊙ (((C ⊗ U) ⊗ U) ⊗ U) ⊗ U ≅ L•_I ⊙ (C ⊗ U) ⊙ (U_A ⊗ (Φ₂ ⊙ a•)) ⊙
a• ⊙ (a• ⊗ U) ⊙ ((a• ⊗ U) ⊗ U)`; prove `Iso.ext` on `.hom`):
(a) Left: `pextF₂` is `frontConv₂` then `pext` (`SortBotLevelsCoevPeel.pextF₂`, `frontConv₂`); `pext_hom_eq_passFront` and `passFront_comp`
(`SortBotLevelsCoevPass`) at `Φ₂ ≫ a•` give `Φ₂ ◁ passFront C a•`, `passCore C Φ₂ ▷ _`, `tensorLeftComp (A ⊗ A') Φ₂ a•`.
(b) Right: `pextF₁ C Φ₂ = Φ₂ ◁ frontStep ⊗≫ passFront C Φ₂ ▷ (a• ⊗ U)` (`pextF₁_hom_passFront`, CoevBoxLHS, or unfold `pextF₁` +
`pext_hom_eq_passFront`), `passFront_hom`: `passFront C Φ₂ = Φ₂ ◁ frontMerge C (Y ⊗ A₁) (A₂ ⊗ W) ≫ passCore C Φ₂ ▷ a•`. Move
`prefixRegroupNoF⁻¹` (acting after `U_A ⊗ Φ₂`) before `passCore C Φ₂ ▷ _` by `whisker_exchange` (disjoint letters). Both sides now end with
`passCore C Φ₂ ▷ _ ≫ L• ◁ (C ⊗ U) ◁ (tensorLeftComp … ▷ _)`; cancel them (`cancel_mono`/`Iso.cancel_iso_hom_right`).
(c) What remains is the front identity B2′ (Φ₂ whiskered away):
`a• ◁ (frontConv₂ C).hom ≫ (passFront C a•_{Y⊗A₁,A₂,W}).hom ▷ ((a•_{A,Y⊗A₁,A₂} ⊗ U_W) ≫ ((a•_{A,Y,A₁} ⊗ U_{A₂}) ⊗ U_W))
 = (k12Gen A₁ A₂ (lunitInv Y) W).hom ▷ _ ≫ ((L•_Y ⊗ U_{A₁}) ⊗ U_{A₂⊗W}) ◁ (k12Gen A₁ A₂ (C ⊗ U_Y) W).hom ≫
   (frontStep C (K := A₁) (W := A₂ ⊗ W)).hom ▷ a•_{(A⊗Y)⊗A₁,A₂,W} ≫ (frontMerge C (Y ⊗ A₁) (A₂ ⊗ W)).hom ▷ _ ≫
   L• ◁ ((C ⊗ U) ◁ (prefixRegroupNoF …).inv)`  (up to the associators of `B`).
(d) B2′ splits by letter. `L•`-cells: left `lunitInvTensor Y A₁ ⊗ U ⊗ U`, `lunitInvTensor (Y⊗A₁) A₂ ⊗ U_W`, `lunitInvTensor ((Y⊗A₁)⊗A₂) W`
(inside `frontConv₂`, `frontMerge`; `frontStep_hom_eq`, `frontMerge_hom`), `lunitInvNaturalityWeak a•` (inside `passCore_hom`); right
`k12Gen` at `L•_Y ⊗ U_{A₁}` (= `assocInvNat (L•_Y ⊗ U) U U` with `tensorIdRight`), `lunitInvTensor Y A₁ ⊗ U_{A₂⊗W}`,
`lunitInvTensor (Y⊗A₁) (A₂⊗W)`, the pentagon in `prefixRegroupNoF` (`pentShiftLeft`). (W2) `lunitInvTensor_tensor_weak (u t T := Y⊗A₁, A₂, W)`
(CoevUnitTensorPent) turns the two left `lunitInvTensor`s at the merged block into `assocUnit`, `assocInvNat (L•_{Y⊗A₁}) U U`, `tensorIdRight`,
`lunitInvTensor (Y⊗A₁) (A₂⊗W)`, `lunitInvNaturalityWeak (assoc …)` and `lunitPentCell`; `assocInvNat (L•_{Y⊗A₁}) U U` against `k12Gen (L•_Y ⊗ U)`
is the pasting of `a•`'s naturality at `L•_Y ⊗ U_{A₁} = (L•_{Y⊗A₁} ⊙ a•_{I,Y,A₁})` (`assocInvNat_comp`, SlotRemovalSteps, with `lunitInvTensor Y A₁`
and the naturality of `a•` at `a•`: `pentagonCell`/`pentShiftLeft`). `C`-cells: left `k6Gen C Y A₁ ⊗ U ⊗ U`, `k6Gen C (Y⊗A₁) A₂ ⊗ U`,
`k6Gen C ((Y⊗A₁)⊗A₂) W`, `blockInterchange C a•`; right `k12Gen (C ⊗ U_Y)`, `k6Gen C Y A₁ ⊗ U`, `k6Gen C (Y⊗A₁) (A₂⊗W)`: again
`assocInvNat_comp` at `(C, U, U)` factorisations with the pentagon. The `a•`-letters: `lunitPentCell` ↔ `pentShiftLeft` (both are `π` for `a•`;
`pentagonCell`, `pentVar₂Mirror`, `assocUnit`/`assocCounit`).
Source: Campbell–Ponto, proof of Proposition 6.11. -/
theorem pextF₂_assocInv :
    pextF₂ C (Φ₂ ≫ assocInv (Y ⊗ A₁) A₂ W) =
      Iso.refl _ ≪⊗≫
        whiskerLeftIso Φ₂ (whiskerRightIso (k12Gen A₁ A₂ (lunitInv Y) W) ((((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)) ≪⊗≫
        whiskerLeftIso Φ₂ (whiskerLeftIso ((lunitInv Y ⊗ₘ 𝟙 A₁) ⊗ₘ 𝟙 (A₂ ⊗ W)) (k12Gen A₁ A₂ (C ⊗ₘ 𝟙 Y) W)) ≪⊗≫
        whiskerRightIso (pextF₁ C Φ₂) (assocInv (((A ⊗ A') ⊗ Y) ⊗ A₁) A₂ W) ≪⊗≫
        whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (C ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso (𝟙 (A ⊗ A') ⊗ₘ Φ₂)
          (prefixRegroupNoF (Bx := A ⊗ A') (P := Y) (S := A₂) (S' := A₁) (R' := W)).symm)) ≪⊗≫
        whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (C ⊗ₘ 𝟙 (unitObj B))
          (whiskerRightIso (tensorLeftComp (A ⊗ A') Φ₂ (assocInv (Y ⊗ A₁) A₂ W))
            (assocInv (A ⊗ A') ((Y ⊗ A₁) ⊗ A₂) W ≫ (assocInv (A ⊗ A') (Y ⊗ A₁) A₂ ⊗ₘ 𝟙 W) ≫
              ((assocInv (A ⊗ A') Y A₁ ⊗ₘ 𝟙 A₂) ⊗ₘ 𝟙 W)))) ≪⊗≫
        Iso.refl _ := by
  ext
  rw [b2_lhs_hom_dc, b2_rhs_hom_dc, b2_front_dc]

end AssocInv

end Cattrace.MonoidalBicategory
