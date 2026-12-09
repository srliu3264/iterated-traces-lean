import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocSlotComp
import Cattrace.Bicategory.Monoidal.SlotGenericCellsGamma2
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorIdLeftComp

/-!
# Region 6f, Θ-half, Stage 3, part 20f — SL-L: the nested whiskered counit `U_X ⊗ (U_Y ⊗ ε)` is the block counit `U_{X⊗Y} ⊗ ε` through `a•`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; `CR_cs/P0_THETA_REGIONS.md` fit issue F3 "SL-L", kind (III), shared with
SU2's M-half regions). The Θ-chains' kills are nested whiskers — `syllepsisHexRStrandsW R S' S R'` is a `compCounit₂` of
`whiskerLeftEquivCounit R (whiskerLeftEquivCounit S (syllepsis S' R'))` and `whiskerLeftEquivCounit R (syllepsis S' S)` — while BRK-N
(`braid_kill_through_interchange_right_eq`) kills with the block whisker `whiskerLeftEquivCounit (C ⊗ D) (syllepsis P Q)`. The two are the same counit
seen through the associator: for an equivalence counit `ε : s' ≫ s ≅ 𝟙 Z`,

  `(U_X ⊗ (U_Y ⊗ ε)) ▷ a•_{X,Y,Z} ; λ  =  (U_X ⊗ (U_Y ⊗ s')) ◁ (a•)_{(U_X,U_Y,s)} ; (a•)_{(U_X,U_Y,s')} ▷ ((U_X ⊗ U_Y) ⊗ s) ; a• ◁ (tensorIdLeft X Y s' ▷ _ ; _ ◁ tensorIdLeft X Y s) ; a• ◁ (U_{X⊗Y} ⊗ ε)`

(`whiskerLeftEquivCounit_nested_eq`, an equality of isomorphisms `((U_X ⊗ (U_Y ⊗ s')) ⊙ (U_X ⊗ (U_Y ⊗ s))) ⊙ a• ≅ a•`): the pseudonaturality of `a•` in its
third slot carries the nested counit across `a•` and turns it into the block counit. Proof: the nested counit expanded (`whiskerLeftEquivCounit`,
`tensorLeftComp`, the tensorator `mapComp` and the unit `mapId` of `⊗`); `assocInvNat_id_id_id` (the `a•`-naturality at three identities = the unit swap of
`U_X ⊗ (U_Y ⊗ U_Z)` past `a•`), `assocInvNat_natural_third X Y ε.hom` (the naturality of `(a•)_{(U_X,U_Y,−)}` at the 2-cell `ε`), `assocInvNat_id_id_comp s' s`
(its composition law in the third slot, AssocSlotComp), the cancellation of the tensorator junk, and the tail: the remaining pseudofunctor junk of `⊗` on
`(U_X ⊗ U_Y) ⊗ (s' ⊙ s)` equals the two unit constraints `tensorIdLeft` and the block counit (`map₂_whiskerRight_mapComp_inv`, `mapComp_hom_whiskerLeft`
of SlotGenericCellsGamma2 fold the whiskers into `map₂`; componentwise, `tensorLeftComp_id_id_mapId`, `unitors_equal`, the unitors' naturality and
`whisker_exchange`). Binder `[MonoidalBicategoryWeak B]`: no braiding enters. The right twin (SL-R, right-nested counits and `tensorIdRight`) and the mixed
form (SL-mid, `whiskerLeftEquivCounit X (whiskerRightEquivCounit ε Y)` against `whiskerRightEquivCounit (whiskerLeftEquivCounit X ε) Y`) follow in part 20g.
-/

universe w v u
open CategoryTheory Bicategory
open scoped CategoryTheory.Prod
namespace Cattrace
namespace MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **SL-L.** The nested whiskered counit `U_X ⊗ (U_Y ⊗ ε)`, whiskered by `a•_{X,Y,Z}` on the right, is: the two `a•`-naturalities carrying `a•` to the
front, the unit constraints `tensorIdLeft X Y s'`, `tensorIdLeft X Y s`, and the block counit `U_{X⊗Y} ⊗ ε` under `a•`. -/
theorem whiskerLeftEquivCounit_nested_eq (X Y : B) {Z Y₀ : B} {s : Y₀ ⟶ Z} {s' : Z ⟶ Y₀} (ε : s' ≫ s ≅ 𝟙 Z) :
    whiskerRightIso (whiskerLeftEquivCounit X (whiskerLeftEquivCounit Y ε)) (assocInv X Y Z) ≪≫ λ_ (assocInv X Y Z) =
      Iso.refl _ ≪⊗≫
        whiskerLeftIso (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ s')) (assocInvNat (𝟙 X) (𝟙 Y) s) ≪⊗≫
        whiskerRightIso (assocInvNat (𝟙 X) (𝟙 Y) s') ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ s) ≪⊗≫
        whiskerLeftIso (assocInv X Y Z)
          (whiskerRightIso (tensorIdLeft X Y s') ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ s) ≪≫ whiskerLeftIso (𝟙 (X ⊗ Y) ⊗ₘ s') (tensorIdLeft X Y s)) ≪⊗≫
        whiskerLeftIso (assocInv X Y Z) (whiskerLeftEquivCounit (X ⊗ Y) ε) ≪⊗≫
        Iso.refl _ := by
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  have hN : (whiskerLeftEquivCounit X (whiskerLeftEquivCounit Y ε)).hom =
      (tensorLeftComp X (𝟙 Y ⊗ₘ s') (𝟙 Y ⊗ₘ s)).hom ≫
        (tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 X)) (tensorLeftComp Y s' s).hom) ≫
        (tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 X)) ((tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 Y)) ε.hom))) ≫
        (tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 X)) ((tensorFun B).mapId (Y, Z)).hom) ≫ ((tensorFun B).mapId (X, Y ⊗ Z)).hom := by
    simp only [whiskerLeftEquivCounit, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
    simp only [← PrelaxFunctor.map₂_comp_assoc]
    congr 3
    exact Prod.ext (by simp) (by simp)
  have hι : (tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 X)) ((tensorFun B).mapId (Y, Z)).hom) ▷ assocInv X Y Z ≫
      ((tensorFun B).mapId (X, Y ⊗ Z)).hom ▷ assocInv X Y Z ≫ (λ_ (assocInv X Y Z)).hom =
      (assocInvNat (𝟙 X) (𝟙 Y) (𝟙 Z)).hom ≫ assocInv X Y Z ◁ ((tensorIdLeft X Y (𝟙 Z)).hom ≫ ((tensorFun B).mapId (X ⊗ Y, Z)).hom) ≫
        (ρ_ (assocInv X Y Z)).hom := by
    rw [assocInvNat_id_id_id]
    simp [unitSwapIso, tlWhisk]
  -- cancellation of a whiskered pair of map₂'s of a `𝟙 ×ₘ h` iso
  have cancelL : (tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 X)) (tensorLeftComp Y s' s).hom :
        (𝟙 X ×ₘ ((𝟙 Y ⊗ₘ s') ≫ (𝟙 Y ⊗ₘ s))) ⟶ (𝟙 X ×ₘ (𝟙 Y ⊗ₘ (s' ≫ s)))) ≫
      (tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 X)) (tensorLeftComp Y s' s).inv :
        (𝟙 X ×ₘ (𝟙 Y ⊗ₘ (s' ≫ s))) ⟶ (𝟙 X ×ₘ ((𝟙 Y ⊗ₘ s') ≫ (𝟙 Y ⊗ₘ s)))) = 𝟙 _ := by
    rw [← PrelaxFunctor.map₂_comp, ← (tensorFun B).map₂_id]
    congr 1
    exact Prod.ext (Category.comp_id _) (Iso.hom_inv_id _)
  -- the tail: the block counit with its unit constraints equals the pseudofunctor junk of `assocInvNat_id_id_comp` followed by `ε` and `ι'`
  have TE : ((tensorFun B).mapComp (Prod.mkHom (𝟙 X ⊗ₘ 𝟙 Y) s') (Prod.mkHom (𝟙 X ⊗ₘ 𝟙 Y) s)).inv ≫
        (tensorFun B).map₂ (Prod.mkHom ((tensorLeftComp X (𝟙 Y) (𝟙 Y)).hom ≫ (tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 X)) (λ_ (𝟙 Y)).hom)) (𝟙 (s' ≫ s))) ≫
        (tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 X ⊗ₘ 𝟙 Y)) ε.hom) ≫ (tensorIdLeft X Y (𝟙 Z)).hom ≫ ((tensorFun B).mapId (X ⊗ Y, Z)).hom =
      (tensorIdLeft X Y s').hom ▷ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ s) ≫ (𝟙 (X ⊗ Y) ⊗ₘ s') ◁ (tensorIdLeft X Y s).hom ≫
        (whiskerLeftEquivCounit (X ⊗ Y) ε).hom := by
    simp only [whiskerLeftEquivCounit, tensorLeftComp, tensorIdLeft, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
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
      rw [← PrelaxFunctor.map₂_comp_assoc]
      have e : ((ρ_ (𝟙 X)).hom ×ₘ 𝟙 (𝟙 Y ≫ 𝟙 Y)) ≫ (𝟙 (𝟙 X) ×ₘ (ρ_ (𝟙 Y)).hom) = (ρ_ (𝟙 X)).hom ×ₘ (ρ_ (𝟙 Y)).hom :=
        Prod.ext (by simp) (by simp)
      rw [e, ← Category.assoc, tensorLeftComp_id_id_mapId, Category.assoc, ← rightUnitor_naturality, whisker_exchange_assoc,
        ← unitors_equal, leftUnitor_naturality]
      rfl
    · simp

  calc (whiskerLeftEquivCounit X (whiskerLeftEquivCounit Y ε)).hom ▷ assocInv X Y Z ≫ (λ_ (assocInv X Y Z)).hom
      = (tensorLeftComp X (𝟙 Y ⊗ₘ s') (𝟙 Y ⊗ₘ s)).hom ▷ assocInv X Y Z ≫
          (tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 X)) (tensorLeftComp Y s' s).hom) ▷ assocInv X Y Z ≫
          (tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 X)) ((tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 Y)) ε.hom))) ▷ assocInv X Y Z ≫
          ((tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 X)) ((tensorFun B).mapId (Y, Z)).hom) ▷ assocInv X Y Z ≫
            ((tensorFun B).mapId (X, Y ⊗ Z)).hom ▷ assocInv X Y Z ≫ (λ_ (assocInv X Y Z)).hom) := by
        rw [hN]; simp only [comp_whiskerRight, Category.assoc]
    _ = (tensorLeftComp X (𝟙 Y ⊗ₘ s') (𝟙 Y ⊗ₘ s)).hom ▷ assocInv X Y Z ≫
          (tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 X)) (tensorLeftComp Y s' s).hom) ▷ assocInv X Y Z ≫
          ((tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 X)) ((tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 Y)) ε.hom))) ▷ assocInv X Y Z ≫
            (assocInvNat (𝟙 X) (𝟙 Y) (𝟙 Z)).hom) ≫
          assocInv X Y Z ◁ ((tensorIdLeft X Y (𝟙 Z)).hom ≫ ((tensorFun B).mapId (X ⊗ Y, Z)).hom) ≫ (ρ_ (assocInv X Y Z)).hom := by
        rw [hι]; simp only [Category.assoc]
    _ = (tensorLeftComp X (𝟙 Y ⊗ₘ s') (𝟙 Y ⊗ₘ s)).hom ▷ assocInv X Y Z ≫
          (tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 X)) (tensorLeftComp Y s' s).hom) ▷ assocInv X Y Z ≫
          (assocInvNat (𝟙 X) (𝟙 Y) (s' ≫ s)).hom ≫ assocInv X Y Z ◁ (tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 X ⊗ₘ 𝟙 Y)) ε.hom) ≫
          assocInv X Y Z ◁ ((tensorIdLeft X Y (𝟙 Z)).hom ≫ ((tensorFun B).mapId (X ⊗ Y, Z)).hom) ≫ (ρ_ (assocInv X Y Z)).hom := by
        rw [assocInvNat_natural_third X Y ε.hom]; simp only [Category.assoc]
    _ = _ := by
        rw [assocInvNat_id_id_comp]
        simp only [comp_whiskerRight, Category.assoc]
        slice_lhs 2 3 => rw [← comp_whiskerRight, cancelL]
        rw [id_whiskerRight, Category.id_comp]
        simp only [Category.assoc]
        rw [hom_inv_whiskerRight_assoc]
        simp only [← whiskerLeft_comp_assoc, Category.assoc]
        rw [TE]
        bicategory

end MonoidalBicategory
end Cattrace
