import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.SlotGenericCellsGamma2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillInterchangeR1

/-!
# Region 6f, Θ-half, Stage 3, part 20c — the far moves of the whisker slides are `braidInterchange` (weak)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; `CR_cs/P0_THETA_REGIONS.md` fit issue F2, "FM", handled inside the
regions). The far moves that the whisker-slide bricks emit (Region6fT20a/b) are `whiskerNatRight (braidNat (𝟙 X) (𝟙 W)) (braid C D)` and
`whiskerNatLeft (braid C D) (braidNat (𝟙 X) (𝟙 W))`; BRK-N (`BrickKillInterchange`), the dressings `D₀`/`D₅` (`blockBraidDressing`) and the reductions'
far moves (r4 `braidInterchange S' R S R'`, s4 `(braidInterchange R S S' R').symm`) use `braidInterchange`. The identification exists in the strict
development (`whiskerNatRight_braidNat_id_id`/`whiskerNatLeft_braidNat_id_id`, SlotUnitForms/XiYangBaxter, binder `[BraidedMonoidalBicategory B]`) and is
restated here for the weak classes with the same proof: `braidNat_id_id_hom` (BraidingNaturality, `StructWeak`) and the generic pseudofunctor foldings
`map₂_whiskerRight_mapComp_inv`/`mapComp_hom_whiskerLeft` (SlotGenericCellsGamma2) for `tensorFun B`.
* LA's `braidInterchange_eq_blockInterchange_symm` (BrickKillInterchangeR1, landed 15:0xZ): `braidInterchange X Y Z W = (blockInterchange (braid X Z) (braid Y W)).symm` — cited, not restated;
* `whiskerNatRight_braidNat_id_id_weak`, `whiskerNatLeft_braidNat_id_id_weak`: the strict lemmas under `[BraidedMonoidalBicategoryStructWeak B]`, with
  `tensorIdLeft`/`tensorIdRight` (= `tensorIsoL/R` at `mapId`) as the unit constraints;
* **`farMoveRight_eq`**: `whiskerNatRight (braidNat (𝟙 X) (𝟙 W)) (braid C D) = tensorIdLeft X W (braid C D) ▷ _ ≪≫ (braidInterchange X C W D).symm ≪≫ _ ◁ (tensorIdLeft W X (braid C D))⁻¹`;
* **`farMoveLeft_eq`**: `whiskerNatLeft (braid C D) (braidNat (𝟙 X) (𝟙 W)) = tensorIdRight (braid C D) X W ▷ _ ≪≫ braidInterchange C X D W ≪≫ _ ◁ (tensorIdRight (braid C D) W X)⁻¹`.
In the head, `farMoveRight_eq R S R' S'` gives FN#1's far move as `(braidInterchange R R' S S')⁻¹` (D₀'s cell), `farMoveLeft_eq S S' R R'` gives FN#2's as
`braidInterchange S R S' R'`; in the tail, `farMoveLeft_eq R' S' R S` (D₅'s `braidInterchange R' R S' S`) and `farMoveRight_eq R S' R' S`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- `whiskerNatRight` at the naturality of the braiding at identities is the block interchange of the braiding and the 1-cell, with the unit constraints
`tensorIdLeft` at both ends (weak twin of `whiskerNatRight_braidNat_id_id`). -/
theorem whiskerNatRight_braidNat_id_id_weak (X W : B) {D D' : B} (k : D ⟶ D') :
    (whiskerNatRight (braidNat (𝟙 X) (𝟙 W)) k).hom =
      (tensorIdLeft X W k).hom ▷ (braid X W ⊗ₘ 𝟙 D') ≫ (blockInterchange (braid X W) k).hom ≫
        (braid X W ⊗ₘ 𝟙 D) ◁ (tensorIdLeft W X k).inv := by
  simp only [whiskerNatRight, blockInterchange, unitBlockMerge, blockUnitMerge, tensorIdLeft, braidNat_id_id_hom, Iso.trans_hom,
    Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Iso.refl_hom, Iso.refl_inv, Category.assoc]
  erw [map₂_whiskerRight_mapComp_inv_assoc (tensorFun B), mapComp_hom_whiskerLeft (tensorFun B)]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  refine Prod.ext ?_ ?_
  · rfl
  · simp

/-- `whiskerNatLeft` at the naturality of the braiding at identities is the inverse block interchange of the 1-cell and the braiding, with the unit
constraints `tensorIdRight` at both ends (weak twin of `whiskerNatLeft_braidNat_id_id`). -/
theorem whiskerNatLeft_braidNat_id_id_weak {D D' : B} (f : D ⟶ D') (X W : B) :
    (whiskerNatLeft f (braidNat (𝟙 X) (𝟙 W))).hom =
      (tensorIdRight f X W).hom ▷ (𝟙 D' ⊗ₘ braid X W) ≫ (blockInterchange f (braid X W)).inv ≫
        (𝟙 D ⊗ₘ braid X W) ◁ (tensorIdRight f W X).inv := by
  simp only [whiskerNatLeft, blockInterchange, unitBlockMerge, blockUnitMerge, tensorIdRight, braidNat_id_id_hom, Iso.trans_hom,
    Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Iso.refl_hom, Iso.refl_inv, Category.assoc]
  erw [map₂_whiskerRight_mapComp_inv_assoc (tensorFun B), mapComp_hom_whiskerLeft (tensorFun B)]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  refine Prod.ext ?_ ?_
  · simp
  · rfl

/-- **FM-R.** The far move of `b_{X,W}` with `b_{C,D}` emitted by the whisker-left slide brick is `(braidInterchange X C W D)⁻¹` between the unit constraints. -/
theorem farMoveRight_eq (X W C D : B) :
    whiskerNatRight (braidNat (𝟙 X) (𝟙 W)) (braid C D) =
      whiskerRightIso (tensorIdLeft X W (braid C D)) (braid X W ⊗ₘ 𝟙 (D ⊗ C)) ≪≫ (braidInterchange X C W D).symm ≪≫
        whiskerLeftIso (braid X W ⊗ₘ 𝟙 (C ⊗ D)) (tensorIdLeft W X (braid C D)).symm := by
  ext
  rw [whiskerNatRight_braidNat_id_id_weak, braidInterchange_eq_blockInterchange_symm]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.symm_symm_eq, whiskerRightIso_hom, whiskerLeftIso_hom]

/-- **FM-L.** The far move of `b_{C,D}` with `b_{X,W}` emitted by the whisker-right slide brick is `braidInterchange C X D W` between the unit constraints. -/
theorem farMoveLeft_eq (C D X W : B) :
    whiskerNatLeft (braid C D) (braidNat (𝟙 X) (𝟙 W)) =
      whiskerRightIso (tensorIdRight (braid C D) X W) (𝟙 (D ⊗ C) ⊗ₘ braid X W) ≪≫ braidInterchange C X D W ≪≫
        whiskerLeftIso (𝟙 (C ⊗ D) ⊗ₘ braid X W) (tensorIdRight (braid C D) W X).symm := by
  ext
  rw [whiskerNatLeft_braidNat_id_id_weak, braidInterchange_eq_blockInterchange_symm]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]

end BraidedMonoidalBicategory
end Cattrace
