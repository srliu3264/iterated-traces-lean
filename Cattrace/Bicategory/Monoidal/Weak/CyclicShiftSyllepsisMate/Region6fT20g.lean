import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocSlotComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCellsNatural
import Cattrace.Bicategory.Monoidal.SlotGenericCellsGamma2
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorIdLeftComp

/-!
# Region 6f, Θ-half, Stage 3, part 20g — SL-R and SL-mid: the right-nested and the mixed whiskered counits through `a`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; `CR_cs/P0_THETA_REGIONS.md` fit issue F3, kind (III); twins of
Region6fT20f's SL-L `whiskerLeftEquivCounit_nested_eq`, shared with SU2's M-half regions). For an equivalence counit `ε : s' ≫ s ≅ 𝟙 Z`:
* **SL-R** `whiskerRightEquivCounit_nested_eq ε X Y`: the right-nested counit `(ε ⊗ U_X) ⊗ U_Y`, whiskered by `a_{Z,X,Y}` on the right, is the two
  `a`-naturalities `a_{(s,U_X,U_Y)}`, `a_{(s',U_X,U_Y)}` carrying `a` to the front, the unit constraints `tensorIdRight s' X Y`, `tensorIdRight s X Y`, and the
  block counit `ε ⊗ U_{X⊗Y}` under `a` (the chains' kills `syllepsisHexSStrandsWR`/`…WR` forms, Reduce₀'s r2/r5 and Reduce₅'s s2 whiskers `(− ⊗ R') ⊗ R`,
  `(− ⊗ R) ⊗ S`, against BRK-N's `whiskerRightEquivCounit (syllepsis P Q) (C ⊗ D)`).
* **SL-mid** `whiskerEquivCounit_mid_eq X ε Y`: the mixed counit `(U_X ⊗ ε) ⊗ U_Y`, whiskered by `a_{X,Z,Y}`, is the two middle-slot `a`-naturalities
  `a_{(U_X,s,U_Y)}`, `a_{(U_X,s',U_Y)}` and the counit `U_X ⊗ (ε ⊗ U_Y)` under `a` — no unit constraints (Reduce₀'s r2 `(S ⊗ ν_{S',R'}) ⊗ R` against
  `S ⊗ (ν_{S',R'} ⊗ R)`, Reduce₅'s s5 `S' ⊗ (R ⊗ ν_{S,R'})`-type kills; BRK-K' RIGHT's `whiskerRightEquivCounit (syllepsis Z Y) X` under a whisker).
Proofs as in SL-L: the counit expanded (`whiskerRightEquivCounit`/`whiskerLeftEquivCounit`, `tensorRightComp`/`tensorLeftComp`, the tensorator and unit of `⊗`);
`assocNat_id_id_id` (SlotRemovalSteps), the slot naturality `assocNat_natural₁` (KappaGenericCellsNatural) resp. `assocNat_natural` (SlotRemovalSteps) at the
2-cell `ε`, the slot composition law `assocNat_comp_id_id_hom` resp. `assocNat_id_comp_id_hom` (AssocSlotComp), the tensorator cancellations, and the tail
(`map₂_whiskerRight_mapComp_inv`, `mapComp_hom_whiskerLeft`, `tensorLeftComp_id_id_mapId`, `unitors_equal`, the unitors' naturality, `whisker_exchange`;
for SL-mid the tail is the counit itself). Binder `[MonoidalBicategoryWeak B]`.
-/

universe w v u
open CategoryTheory Bicategory
open scoped CategoryTheory.Prod
namespace Cattrace
namespace MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **SL-R.** The right-nested whiskered counit `(ε ⊗ U_X) ⊗ U_Y`, whiskered by `a_{Z,X,Y}` on the right: the two `a`-naturalities, the unit constraints
`tensorIdRight s' X Y`, `tensorIdRight s X Y`, the block counit `ε ⊗ U_{X⊗Y}` under `a`. -/
theorem whiskerRightEquivCounit_nested_eq {Z Y₀ : B} {s : Y₀ ⟶ Z} {s' : Z ⟶ Y₀} (ε : s' ≫ s ≅ 𝟙 Z) (X Y : B) :
    whiskerRightIso (whiskerRightEquivCounit (whiskerRightEquivCounit ε X) Y) (assoc Z X Y) ≪≫ λ_ (assoc Z X Y) =
      Iso.refl _ ≪⊗≫
        whiskerLeftIso ((s' ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) (assocNat s (𝟙 X) (𝟙 Y)) ≪⊗≫
        whiskerRightIso (assocNat s' (𝟙 X) (𝟙 Y)) (s ⊗ₘ (𝟙 X ⊗ₘ 𝟙 Y)) ≪⊗≫
        whiskerLeftIso (assoc Z X Y)
          (whiskerRightIso (tensorIdRight s' X Y) (s ⊗ₘ (𝟙 X ⊗ₘ 𝟙 Y)) ≪≫ whiskerLeftIso (s' ⊗ₘ 𝟙 (X ⊗ Y)) (tensorIdRight s X Y)) ≪⊗≫
        whiskerLeftIso (assoc Z X Y) (whiskerRightEquivCounit ε (X ⊗ Y)) ≪⊗≫
        Iso.refl _ := by
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  have hN : (whiskerRightEquivCounit (whiskerRightEquivCounit ε X) Y).hom =
      (tensorRightComp (s' ⊗ₘ 𝟙 X) (s ⊗ₘ 𝟙 X) Y).hom ≫
        (tensorFun B).map₂ (Prod.mkHom (tensorRightComp s' s X).hom (𝟙 (𝟙 Y))) ≫
        (tensorFun B).map₂ (Prod.mkHom ((tensorFun B).map₂ (Prod.mkHom ε.hom (𝟙 (𝟙 X)))) (𝟙 (𝟙 Y))) ≫
        (tensorFun B).map₂ (Prod.mkHom ((tensorFun B).mapId (Z, X)).hom (𝟙 (𝟙 Y))) ≫ ((tensorFun B).mapId (Z ⊗ X, Y)).hom := by
    simp only [whiskerRightEquivCounit, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
    simp only [← PrelaxFunctor.map₂_comp_assoc]
    congr 3
    exact Prod.ext (by simp) (by simp)
  have hι : (tensorFun B).map₂ (Prod.mkHom ((tensorFun B).mapId (Z, X)).hom (𝟙 (𝟙 Y))) ▷ assoc Z X Y ≫
      ((tensorFun B).mapId (Z ⊗ X, Y)).hom ▷ assoc Z X Y ≫ (λ_ (assoc Z X Y)).hom =
      (assocNat (𝟙 Z) (𝟙 X) (𝟙 Y)).hom ≫ assoc Z X Y ◁ ((tlWhisk Z ((tensorFun B).mapId (X, Y))).hom ≫ ((tensorFun B).mapId (Z, X ⊗ Y)).hom) ≫
        (ρ_ (assoc Z X Y)).hom := by
    rw [assocNat_id_id_id]
    simp only [unitSwapIso, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc,
      whiskerLeft_comp, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id, Category.comp_id]
    simp only [tensorIdLeft, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, comp_whiskerRight, Category.assoc]
  have cancelR : (tensorFun B).map₂ (Prod.mkHom (tensorRightComp s' s X).hom (𝟙 (𝟙 Y)) :
        (((s' ⊗ₘ 𝟙 X) ≫ (s ⊗ₘ 𝟙 X)) ×ₘ 𝟙 Y) ⟶ (((s' ≫ s) ⊗ₘ 𝟙 X) ×ₘ 𝟙 Y)) ≫
      (tensorFun B).map₂ (Prod.mkHom (tensorRightComp s' s X).inv (𝟙 (𝟙 Y)) :
        (((s' ≫ s) ⊗ₘ 𝟙 X) ×ₘ 𝟙 Y) ⟶ (((s' ⊗ₘ 𝟙 X) ≫ (s ⊗ₘ 𝟙 X)) ×ₘ 𝟙 Y)) = 𝟙 _ := by
    rw [← PrelaxFunctor.map₂_comp, ← (tensorFun B).map₂_id]
    congr 1
    exact Prod.ext (Iso.hom_inv_id _) (Category.comp_id _)
  have TE : ((tensorFun B).mapComp (Prod.mkHom s' (𝟙 X ⊗ₘ 𝟙 Y)) (Prod.mkHom s (𝟙 X ⊗ₘ 𝟙 Y))).inv ≫
        (tensorFun B).map₂ (Prod.mkHom (𝟙 (s' ≫ s)) ((tensorRightComp (𝟙 X) (𝟙 X) Y).hom ≫ (tensorFun B).map₂ (Prod.mkHom (λ_ (𝟙 X)).hom (𝟙 (𝟙 Y))))) ≫
        (tensorFun B).map₂ (Prod.mkHom ε.hom (𝟙 (𝟙 X ⊗ₘ 𝟙 Y))) ≫ (tlWhisk Z ((tensorFun B).mapId (X, Y))).hom ≫ ((tensorFun B).mapId (Z, X ⊗ Y)).hom =
      (tensorIdRight s' X Y).hom ▷ (s ⊗ₘ (𝟙 X ⊗ₘ 𝟙 Y)) ≫ (s' ⊗ₘ 𝟙 (X ⊗ Y)) ◁ (tensorIdRight s X Y).hom ≫
        (whiskerRightEquivCounit ε (X ⊗ Y)).hom := by
    simp only [whiskerRightEquivCounit, tensorRightComp, tensorIdRight, tlWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
      Iso.refl_hom, Category.assoc]
    have wl : ∀ {a b c : B × B} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) {d : (tensorFun B).obj a ⟶ (tensorFun B).obj c}
        (k : (tensorFun B).map (f ≫ h) ⟶ d),
        (tensorFun B).map f ◁ (tensorFun B).map₂ η ≫ ((tensorFun B).mapComp f h).inv ≫ k =
          ((tensorFun B).mapComp f g).inv ≫ (tensorFun B).map₂ (f ◁ η) ≫ k := by
      intro a b c f g h η d k
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      rw [Iso.comp_inv_eq, Category.assoc, ← BraidedMonoidalBicategory.mapComp_hom_whiskerLeft, Iso.inv_hom_id_assoc]
    erw [wl, BraidedMonoidalBicategory.map₂_whiskerRight_mapComp_inv_assoc (tensorFun B)]
    simp only [← PrelaxFunctor.map₂_comp_assoc]
    congr 3
    refine Prod.ext ?_ ?_
    · simp
    · simp
      rw [← PrelaxFunctor.map₂_comp_assoc]
      have e : (𝟙 (𝟙 X ≫ 𝟙 X) ×ₘ (ρ_ (𝟙 Y)).hom) ≫ ((ρ_ (𝟙 X)).hom ×ₘ 𝟙 (𝟙 Y)) = (ρ_ (𝟙 X)).hom ×ₘ (ρ_ (𝟙 Y)).hom :=
        Prod.ext (by simp) (by simp)
      rw [e, ← Category.assoc, tensorLeftComp_id_id_mapId, Category.assoc, ← rightUnitor_naturality, whisker_exchange_assoc,
        ← unitors_equal, leftUnitor_naturality]
      rfl
  calc (whiskerRightEquivCounit (whiskerRightEquivCounit ε X) Y).hom ▷ assoc Z X Y ≫ (λ_ (assoc Z X Y)).hom
      = (tensorRightComp (s' ⊗ₘ 𝟙 X) (s ⊗ₘ 𝟙 X) Y).hom ▷ assoc Z X Y ≫
          (tensorFun B).map₂ (Prod.mkHom (tensorRightComp s' s X).hom (𝟙 (𝟙 Y))) ▷ assoc Z X Y ≫
          (tensorFun B).map₂ (Prod.mkHom ((tensorFun B).map₂ (Prod.mkHom ε.hom (𝟙 (𝟙 X)))) (𝟙 (𝟙 Y))) ▷ assoc Z X Y ≫
          ((tensorFun B).map₂ (Prod.mkHom ((tensorFun B).mapId (Z, X)).hom (𝟙 (𝟙 Y))) ▷ assoc Z X Y ≫
            ((tensorFun B).mapId (Z ⊗ X, Y)).hom ▷ assoc Z X Y ≫ (λ_ (assoc Z X Y)).hom) := by
        rw [hN]; simp only [comp_whiskerRight, Category.assoc]
    _ = (tensorRightComp (s' ⊗ₘ 𝟙 X) (s ⊗ₘ 𝟙 X) Y).hom ▷ assoc Z X Y ≫
          (tensorFun B).map₂ (Prod.mkHom (tensorRightComp s' s X).hom (𝟙 (𝟙 Y))) ▷ assoc Z X Y ≫
          ((tensorFun B).map₂ (Prod.mkHom ((tensorFun B).map₂ (Prod.mkHom ε.hom (𝟙 (𝟙 X)))) (𝟙 (𝟙 Y))) ▷ assoc Z X Y ≫
            (assocNat (𝟙 Z) (𝟙 X) (𝟙 Y)).hom) ≫
          assoc Z X Y ◁ ((tlWhisk Z ((tensorFun B).mapId (X, Y))).hom ≫ ((tensorFun B).mapId (Z, X ⊗ Y)).hom) ≫ (ρ_ (assoc Z X Y)).hom := by
        rw [hι]; simp only [Category.assoc]
    _ = (tensorRightComp (s' ⊗ₘ 𝟙 X) (s ⊗ₘ 𝟙 X) Y).hom ▷ assoc Z X Y ≫
          (tensorFun B).map₂ (Prod.mkHom (tensorRightComp s' s X).hom (𝟙 (𝟙 Y))) ▷ assoc Z X Y ≫
          (assocNat (s' ≫ s) (𝟙 X) (𝟙 Y)).hom ≫ assoc Z X Y ◁ (tensorFun B).map₂ (Prod.mkHom ε.hom (𝟙 (𝟙 X ⊗ₘ 𝟙 Y))) ≫
          assoc Z X Y ◁ ((tlWhisk Z ((tensorFun B).mapId (X, Y))).hom ≫ ((tensorFun B).mapId (Z, X ⊗ Y)).hom) ≫ (ρ_ (assoc Z X Y)).hom := by
        rw [assocNat_natural₁ ε.hom (𝟙 X) (𝟙 Y)]; simp only [Category.assoc]
    _ = _ := by
        rw [assocNat_comp_id_id_hom]
        simp only [comp_whiskerRight, Category.assoc]
        slice_lhs 2 3 => rw [← comp_whiskerRight, cancelR]
        rw [id_whiskerRight, Category.id_comp]
        simp only [Category.assoc]
        rw [hom_inv_whiskerRight_assoc]
        simp only [← whiskerLeft_comp_assoc, Category.assoc]
        rw [TE]
        bicategory


/-- **SL-mid.** The mixed whiskered counit `(U_X ⊗ ε) ⊗ U_Y`, whiskered by `a_{X,Z,Y}` on the right: the two middle-slot `a`-naturalities and the counit
`U_X ⊗ (ε ⊗ U_Y)` under `a`. -/
theorem whiskerEquivCounit_mid_eq (X : B) {Z Y₀ : B} {s : Y₀ ⟶ Z} {s' : Z ⟶ Y₀} (ε : s' ≫ s ≅ 𝟙 Z) (Y : B) :
    whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit X ε) Y) (assoc X Z Y) ≪≫ λ_ (assoc X Z Y) =
      Iso.refl _ ≪⊗≫
        whiskerLeftIso ((𝟙 X ⊗ₘ s') ⊗ₘ 𝟙 Y) (assocNat (𝟙 X) s (𝟙 Y)) ≪⊗≫
        whiskerRightIso (assocNat (𝟙 X) s' (𝟙 Y)) (𝟙 X ⊗ₘ (s ⊗ₘ 𝟙 Y)) ≪⊗≫
        whiskerLeftIso (assoc X Z Y) (whiskerLeftEquivCounit X (whiskerRightEquivCounit ε Y)) ≪⊗≫
        Iso.refl _ := by
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  have hN : (whiskerRightEquivCounit (whiskerLeftEquivCounit X ε) Y).hom =
      (tensorRightComp (𝟙 X ⊗ₘ s') (𝟙 X ⊗ₘ s) Y).hom ≫
        (tensorFun B).map₂ (Prod.mkHom (tensorLeftComp X s' s).hom (𝟙 (𝟙 Y))) ≫
        (tensorFun B).map₂ (Prod.mkHom ((tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 X)) ε.hom)) (𝟙 (𝟙 Y))) ≫
        (tensorIdLeft X Z (𝟙 Y) ≪≫ (tensorFun B).mapId (X ⊗ Z, Y)).hom := by
    simp only [whiskerRightEquivCounit, whiskerLeftEquivCounit, tensorIdLeft, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
      Iso.refl_hom]
    simp only [← PrelaxFunctor.map₂_comp_assoc]
    congr 3
    exact Prod.ext (by simp) (by simp)
  have hB : (whiskerLeftEquivCounit X (whiskerRightEquivCounit ε Y)).hom =
      (tensorLeftComp X (s' ⊗ₘ 𝟙 Y) (s ⊗ₘ 𝟙 Y)).hom ≫
        (tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 X)) (tensorRightComp s' s Y).hom) ≫
        (tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 X)) ((tensorFun B).map₂ (Prod.mkHom ε.hom (𝟙 (𝟙 Y))))) ≫
        (tlWhisk X ((tensorFun B).mapId (Z, Y)) ≪≫ (tensorFun B).mapId (X, Z ⊗ Y)).hom := by
    simp only [whiskerRightEquivCounit, whiskerLeftEquivCounit, tlWhisk, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
      Iso.refl_hom]
    simp only [← PrelaxFunctor.map₂_comp_assoc]
    congr 3
    exact Prod.ext (by simp) (by simp)
  have hι : (tensorIdLeft X Z (𝟙 Y) ≪≫ (tensorFun B).mapId (X ⊗ Z, Y)).hom ▷ assoc X Z Y ≫ (λ_ (assoc X Z Y)).hom =
      (assocNat (𝟙 X) (𝟙 Z) (𝟙 Y)).hom ≫
        assoc X Z Y ◁ (tlWhisk X ((tensorFun B).mapId (Z, Y)) ≪≫ (tensorFun B).mapId (X, Z ⊗ Y)).hom ≫ (ρ_ (assoc X Z Y)).hom := by
    rw [assocNat_id_id_id]
    simp only [unitSwapIso, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc,
      whiskerLeft_comp, comp_whiskerRight, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id, Category.comp_id]
  have cancelM : (tensorFun B).map₂ (Prod.mkHom (tensorLeftComp X s' s).hom (𝟙 (𝟙 Y)) :
        (((𝟙 X ⊗ₘ s') ≫ (𝟙 X ⊗ₘ s)) ×ₘ 𝟙 Y) ⟶ ((𝟙 X ⊗ₘ (s' ≫ s)) ×ₘ 𝟙 Y)) ≫
      (tensorFun B).map₂ (Prod.mkHom (tensorLeftComp X s' s).inv (𝟙 (𝟙 Y)) :
        ((𝟙 X ⊗ₘ (s' ≫ s)) ×ₘ 𝟙 Y) ⟶ (((𝟙 X ⊗ₘ s') ≫ (𝟙 X ⊗ₘ s)) ×ₘ 𝟙 Y)) = 𝟙 _ := by
    rw [← PrelaxFunctor.map₂_comp, ← (tensorFun B).map₂_id]
    congr 1
    exact Prod.ext (Iso.hom_inv_id _) (Category.comp_id _)
  calc (whiskerRightEquivCounit (whiskerLeftEquivCounit X ε) Y).hom ▷ assoc X Z Y ≫ (λ_ (assoc X Z Y)).hom
      = (tensorRightComp (𝟙 X ⊗ₘ s') (𝟙 X ⊗ₘ s) Y).hom ▷ assoc X Z Y ≫
          (tensorFun B).map₂ (Prod.mkHom (tensorLeftComp X s' s).hom (𝟙 (𝟙 Y))) ▷ assoc X Z Y ≫
          (tensorFun B).map₂ (Prod.mkHom ((tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 X)) ε.hom)) (𝟙 (𝟙 Y))) ▷ assoc X Z Y ≫
          ((tensorIdLeft X Z (𝟙 Y) ≪≫ (tensorFun B).mapId (X ⊗ Z, Y)).hom ▷ assoc X Z Y ≫ (λ_ (assoc X Z Y)).hom) := by
        rw [hN]; simp only [comp_whiskerRight, Category.assoc]
    _ = (tensorRightComp (𝟙 X ⊗ₘ s') (𝟙 X ⊗ₘ s) Y).hom ▷ assoc X Z Y ≫
          (tensorFun B).map₂ (Prod.mkHom (tensorLeftComp X s' s).hom (𝟙 (𝟙 Y))) ▷ assoc X Z Y ≫
          ((tensorFun B).map₂ (Prod.mkHom ((tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 X)) ε.hom)) (𝟙 (𝟙 Y))) ▷ assoc X Z Y ≫
            (assocNat (𝟙 X) (𝟙 Z) (𝟙 Y)).hom) ≫
          assoc X Z Y ◁ (tlWhisk X ((tensorFun B).mapId (Z, Y)) ≪≫ (tensorFun B).mapId (X, Z ⊗ Y)).hom ≫ (ρ_ (assoc X Z Y)).hom := by
        rw [hι]; simp only [Category.assoc]
    _ = (tensorRightComp (𝟙 X ⊗ₘ s') (𝟙 X ⊗ₘ s) Y).hom ▷ assoc X Z Y ≫
          (tensorFun B).map₂ (Prod.mkHom (tensorLeftComp X s' s).hom (𝟙 (𝟙 Y))) ▷ assoc X Z Y ≫
          (assocNat (𝟙 X) (s' ≫ s) (𝟙 Y)).hom ≫
          assoc X Z Y ◁ (tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 X)) ((tensorFun B).map₂ (Prod.mkHom ε.hom (𝟙 (𝟙 Y))))) ≫
          assoc X Z Y ◁ (tlWhisk X ((tensorFun B).mapId (Z, Y)) ≪≫ (tensorFun B).mapId (X, Z ⊗ Y)).hom ≫ (ρ_ (assoc X Z Y)).hom := by
        rw [assocNat_natural (𝟙 (𝟙 X)) ε.hom (𝟙 (𝟙 Y))]; simp only [Category.assoc]
    _ = _ := by
        rw [assocNat_id_comp_id_hom]
        simp only [comp_whiskerRight, Category.assoc]
        slice_lhs 2 3 => rw [← comp_whiskerRight, cancelM]
        rw [id_whiskerRight, Category.id_comp]
        simp only [Category.assoc]
        rw [hom_inv_whiskerRight_assoc]
        simp only [← whiskerLeft_comp_assoc, Category.assoc]
        rw [← hB]
        bicategory

end MonoidalBicategory
end Cattrace
