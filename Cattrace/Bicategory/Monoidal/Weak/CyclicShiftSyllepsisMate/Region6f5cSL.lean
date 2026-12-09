import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20f
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocSlotComp2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCellsNatural

/-!
# Region 6f₅c, M-half, Stage 3 (B) — SL-La: the nested whiskered counit `U_X ⊗ (U_Y ⊗ ε)` is the block counit `U_{X⊗Y} ⊗ ε` through `a`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand RB, 2026-12-02; DESIGN57.md §7.6.P0 M-(B), block B1.1; REMAINING_20261202.md,
Region6f5c1's window; BRIEF_RB_20261202.md §1 (iii)). The path `P1` kills with the block whisker `whiskerLeftEquivCounit (R' ⊗ R) (syllepsis S' S)` after
carrying the letter `R' ⊗ (R ⊗ b_{S,S'})` back across `a_{R',R,−}` (`cyclicShiftBHStep₁₀`: `assocNat⁻¹`, `tensorIdLeft`), while BRK-K′ in its slot
(`braid_kill_through_yangBaxter_second_eq_tensorLeft`) kills with the nested whisker `whiskerLeftEquivCounit V (whiskerLeftEquivCounit X ν)`. The two are
the same counit seen through the associator `a`: for an equivalence counit `ε : s' ≫ s ≅ 𝟙 Z`,

  `a_{X,Y,Z} ◁ (U_X ⊗ (U_Y ⊗ ε)) ; ρ  =  a_{(U_X,U_Y,s')}⁻¹ ▷ (U_X ⊗ (U_Y ⊗ s)) ; ((U_X ⊗ U_Y) ⊗ s') ◁ a_{(U_X,U_Y,s)}⁻¹ ;
      (tensorIdLeft X Y s' ▷ _ ; _ ◁ tensorIdLeft X Y s) ▷ a ; (U_{X⊗Y} ⊗ ε) ▷ a`

(`whiskerLeftEquivCounit_nested_assoc_eq`, an equality of isomorphisms `a ⊙ ((U_X ⊗ (U_Y ⊗ s')) ⊙ (U_X ⊗ (U_Y ⊗ s))) ≅ a`). It is the `a`-twin of CR's SL-L
(`whiskerLeftEquivCounit_nested_eq`, Region6fT20f, the same statement through `a•`), with the same proof: the nested counit expanded
(`whiskerLeftEquivCounit`, `tensorLeftComp`, the tensorator and the unit of `⊗`); `assocNat_id_id_id` (the `a`-naturality at three identities = the unit
swap past `a`), `assocNat_natural₃_weak (𝟙 X) (𝟙 Y) ε.hom` (the naturality of `a_{(U_X,U_Y,−)}` at the 2-cell `ε`), `assocNat_id_id_comp s' s` (its
composition law in the third slot, AssocSlotComp2); the identity-slot junk of the composition law cancels (`hJ`), and the tail — the remaining
pseudofunctor junk of `⊗` on `(U_X ⊗ U_Y) ⊗ (s' ⊙ s)` — is the two unit constraints `tensorIdLeft` and the block counit (`TE`, verbatim SL-L's tail).

`whiskerLeftEquivCounit_block_assoc_eq` is the same fact with the cells of the first letter on the other side, the form in which a path meets it: on
`(U_{X⊗Y} ⊗ s') ⊙ a_{X,Y,Y₀} ⊙ (U_X ⊗ (U_Y ⊗ s))` (one letter on each side of `a`), the second letter carried back across `a` and the BLOCK kill equals
the first letter carried across `a` and the NESTED kill under `a` (one exchange and two cancellations from the first statement).

Binder `[MonoidalBicategoryWeak B]`: no braiding enters. Mirror (BB): the right twins through `a•` (SL-R is through `a`).
-/

universe w v u
open CategoryTheory Bicategory
open scoped CategoryTheory.Prod
namespace Cattrace
namespace MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **SL-La.** The nested whiskered counit `U_X ⊗ (U_Y ⊗ ε)` under `a_{X,Y,Z}` is: the two inverse `a`-naturalities carrying `a` to the back, the unit
constraints `tensorIdLeft X Y s'`, `tensorIdLeft X Y s`, and the block counit `U_{X⊗Y} ⊗ ε` whiskered by `a` (the `a`-twin of SL-L). -/
theorem whiskerLeftEquivCounit_nested_assoc_eq (X Y : B) {Z Y₀ : B} {s : Y₀ ⟶ Z} {s' : Z ⟶ Y₀} (ε : s' ≫ s ≅ 𝟙 Z) :
    whiskerLeftIso (assoc X Y Z) (whiskerLeftEquivCounit X (whiskerLeftEquivCounit Y ε)) ≪≫ ρ_ (assoc X Y Z) =
      Iso.refl _ ≪⊗≫
        whiskerRightIso (assocNat (𝟙 X) (𝟙 Y) s').symm (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ s)) ≪⊗≫
        whiskerLeftIso ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ s') (assocNat (𝟙 X) (𝟙 Y) s).symm ≪⊗≫
        whiskerRightIso
          (whiskerRightIso (tensorIdLeft X Y s') ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ s) ≪≫ whiskerLeftIso (𝟙 (X ⊗ Y) ⊗ₘ s') (tensorIdLeft X Y s)) (assoc X Y Z) ≪⊗≫
        whiskerRightIso (whiskerLeftEquivCounit (X ⊗ Y) ε) (assoc X Y Z) ≪⊗≫
        Iso.refl _ := by
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  have hN : (whiskerLeftEquivCounit X (whiskerLeftEquivCounit Y ε)).hom =
      (tensorLeftComp X (𝟙 Y ⊗ₘ s') (𝟙 Y ⊗ₘ s)).hom ≫
        (tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 X)) (tensorLeftComp Y s' s).hom) ≫
        (tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 X)) ((tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 Y)) ε.hom))) ≫
        (tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 X)) ((tensorFun B).mapId (Y, Z)).hom) ≫ ((tensorFun B).mapId (X, Y ⊗ Z)).hom := by
    simp only [whiskerLeftEquivCounit, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
    simp only [← PrelaxFunctor.map₂_comp_assoc]
    congr 3
    exact Prod.ext (by simp) (by simp)
  have hι : (assocNat (𝟙 X) (𝟙 Y) (𝟙 Z)).hom ≫
      assoc X Y Z ◁ (tlWhisk X ((tensorFun B).mapId (Y, Z))).hom ≫
      assoc X Y Z ◁ ((tensorFun B).mapId (X, Y ⊗ Z)).hom ≫ (ρ_ (assoc X Y Z)).hom =
      ((tensorIdLeft X Y (𝟙 Z)).hom ≫ ((tensorFun B).mapId (X ⊗ Y, Z)).hom) ▷ assoc X Y Z ≫ (λ_ (assoc X Y Z)).hom := by
    rw [assocNat_id_id_id]
    simp only [unitSwapIso_hom, Iso.trans_hom, Iso.trans_inv, Category.assoc, whiskerLeft_comp, whiskerLeft_inv_hom_assoc,
      Iso.inv_hom_id, Category.comp_id]
  have hι' : (assocNat (𝟙 X) (𝟙 Y) (𝟙 Z)).hom ≫
      assoc X Y Z ◁ (tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 X)) ((tensorFun B).mapId (Y, Z)).hom) ≫
      assoc X Y Z ◁ ((tensorFun B).mapId (X, Y ⊗ Z)).hom ≫ (ρ_ (assoc X Y Z)).hom =
      ((tensorIdLeft X Y (𝟙 Z)).hom ≫ ((tensorFun B).mapId (X ⊗ Y, Z)).hom) ▷ assoc X Y Z ≫ (λ_ (assoc X Y Z)).hom := hι
  -- cancellation of the identity-slot junk of `assocNat_id_id_comp`
  have hmap : ∀ {a b : B × B} {f g : a ⟶ b} (i : f ≅ g), (tensorFun B).map₂ i.hom ≫ (tensorFun B).map₂ i.inv = 𝟙 _ := fun i => by
    rw [← PrelaxFunctor.map₂_comp, Iso.hom_inv_id, PrelaxFunctor.map₂_id]
  have hJ :(((tensorFun B).mapComp (Prod.mkHom (𝟙 X ⊗ₘ 𝟙 Y) s') (Prod.mkHom (𝟙 X ⊗ₘ 𝟙 Y) s)).inv ≫
        (tensorFun B).map₂ (Prod.mkHom ((tensorLeftComp X (𝟙 Y) (𝟙 Y)).hom ≫ (tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 X)) (λ_ (𝟙 Y)).hom)) (𝟙 (s' ≫ s)))) ≫
      ((tensorFun B).map₂ (Prod.mkHom ((tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 X)) (λ_ (𝟙 Y)).inv) ≫ (tensorLeftComp X (𝟙 Y) (𝟙 Y)).inv) (𝟙 (s' ≫ s))) ≫
        ((tensorFun B).mapComp (Prod.mkHom (𝟙 X ⊗ₘ 𝟙 Y) s') (Prod.mkHom (𝟙 X ⊗ₘ 𝟙 Y) s)).hom) = 𝟙 _ := by
    have e := hmap (a := (X ⊗ Y, Z)) (b := (X ⊗ Y, Z)) (Iso.prod (tensorLeftComp X (𝟙 Y) (𝟙 Y) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) (λ_ (𝟙 Y)))) (Iso.refl (s' ≫ s)))
    simp only [Iso.prod_hom, Iso.prod_inv, Iso.trans_hom, Iso.trans_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
      Iso.refl_hom, Iso.refl_inv] at e
    simp only [Category.assoc]
    rw [reassoc_of% e, Iso.inv_hom_id]
  -- the tail (as in SL-L): the block counit with its unit constraints equals the pseudofunctor junk of `assocNat_id_id_comp` followed by `ε` and `ι'`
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
  -- the inverse-free core: the two `a`-naturalities, then the nested counit under `a`, is the block counit whiskered by `a`
  have key : (α_ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ s') ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ s) (assoc X Y Z)).hom ≫
        ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ s') ◁ (assocNat (𝟙 X) (𝟙 Y) s).hom ≫ (α_ _ _ _).inv ≫
        (assocNat (𝟙 X) (𝟙 Y) s').hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ s)) ≫ (α_ _ _ _).hom ≫
        assoc X Y Z ◁ (whiskerLeftEquivCounit X (whiskerLeftEquivCounit Y ε)).hom ≫ (ρ_ (assoc X Y Z)).hom =
      ((tensorIdLeft X Y s').hom ▷ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ s) ≫ (𝟙 (X ⊗ Y) ⊗ₘ s') ◁ (tensorIdLeft X Y s).hom ≫
        (whiskerLeftEquivCounit (X ⊗ Y) ε).hom) ▷ assoc X Y Z ≫ (λ_ (assoc X Y Z)).hom := by
    symm
    calc ((tensorIdLeft X Y s').hom ▷ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ s) ≫ (𝟙 (X ⊗ Y) ⊗ₘ s') ◁ (tensorIdLeft X Y s).hom ≫
            (whiskerLeftEquivCounit (X ⊗ Y) ε).hom) ▷ assoc X Y Z ≫ (λ_ (assoc X Y Z)).hom
        = (((tensorFun B).mapComp (Prod.mkHom (𝟙 X ⊗ₘ 𝟙 Y) s') (Prod.mkHom (𝟙 X ⊗ₘ 𝟙 Y) s)).inv ≫
            (tensorFun B).map₂ (Prod.mkHom ((tensorLeftComp X (𝟙 Y) (𝟙 Y)).hom ≫ (tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 X)) (λ_ (𝟙 Y)).hom)) (𝟙 (s' ≫ s)))) ▷ assoc X Y Z ≫
          ((tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 X ⊗ₘ 𝟙 Y)) ε.hom) ▷ assoc X Y Z ≫ (assocNat (𝟙 X) (𝟙 Y) (𝟙 Z)).hom) ≫
          assoc X Y Z ◁ (tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 X)) ((tensorFun B).mapId (Y, Z)).hom) ≫
          assoc X Y Z ◁ ((tensorFun B).mapId (X, Y ⊗ Z)).hom ≫ (ρ_ (assoc X Y Z)).hom := by
          rw [← TE]
          simp only [comp_whiskerRight, Category.assoc]
          rw [hι']
          simp only [comp_whiskerRight, Category.assoc]
      _ = _ := by
          rw [assocNat_natural₃_weak (𝟙 X) (𝟙 Y) ε.hom, assocNat_id_id_comp]
          simp only [Category.assoc]
          rw [← comp_whiskerRight_assoc, hJ, id_whiskerRight, Category.id_comp, hN]
          simp only [whiskerLeft_comp, Category.assoc]
  have key' : assoc X Y Z ◁ (whiskerLeftEquivCounit X (whiskerLeftEquivCounit Y ε)).hom ≫ (ρ_ (assoc X Y Z)).hom =
      (α_ _ _ _).inv ≫ (assocNat (𝟙 X) (𝟙 Y) s').inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ s)) ≫ (α_ _ _ _).hom ≫
        ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ s') ◁ (assocNat (𝟙 X) (𝟙 Y) s).inv ≫ (α_ _ _ _).inv ≫
        ((tensorIdLeft X Y s').hom ▷ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ s) ≫ (𝟙 (X ⊗ Y) ⊗ₘ s') ◁ (tensorIdLeft X Y s).hom ≫
          (whiskerLeftEquivCounit (X ⊗ Y) ε).hom) ▷ assoc X Y Z ≫ (λ_ (assoc X Y Z)).hom := by
    rw [← key]
    simp only [Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc, inv_hom_whiskerRight_assoc, Iso.hom_inv_id_assoc]
  rw [key']
  bicategory

/-- **SL-La, the block form.** On `(U_{X⊗Y} ⊗ s') ⊙ a_{X,Y,Y₀} ⊙ (U_X ⊗ (U_Y ⊗ s))`: carrying the second letter back across `a` (`a_{(U_X,U_Y,s)}⁻¹`,
`tensorIdLeft X Y s`) and killing with the block counit `U_{X⊗Y} ⊗ ε` equals carrying the first letter across `a` (`(tensorIdLeft X Y s')⁻¹`,
`a_{(U_X,U_Y,s')}`) and killing with the nested counit `U_X ⊗ (U_Y ⊗ ε)` under `a` (`whiskerLeftEquivCounit_nested_assoc_eq` with the cells of the first
letter moved to the other side). -/
theorem whiskerLeftEquivCounit_block_assoc_eq (X Y : B) {Z Y₀ : B} {s : Y₀ ⟶ Z} {s' : Z ⟶ Y₀} (ε : s' ≫ s ≅ 𝟙 Z) :
    (Iso.refl _ ≪⊗≫
        whiskerLeftIso (𝟙 (X ⊗ Y) ⊗ₘ s') (assocNat (𝟙 X) (𝟙 Y) s).symm ≪⊗≫
        whiskerLeftIso (𝟙 (X ⊗ Y) ⊗ₘ s') (whiskerRightIso (tensorIdLeft X Y s) (assoc X Y Z)) ≪⊗≫
        whiskerRightIso (whiskerLeftEquivCounit (X ⊗ Y) ε) (assoc X Y Z) ≪⊗≫
        Iso.refl _ :
        (𝟙 (X ⊗ Y) ⊗ₘ s') ≫ assoc X Y Y₀ ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ s)) ≅ assoc X Y Z) =
      Iso.refl _ ≪⊗≫
        whiskerRightIso (tensorIdLeft X Y s').symm (assoc X Y Y₀ ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ s))) ≪⊗≫
        whiskerRightIso (assocNat (𝟙 X) (𝟙 Y) s') (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ s)) ≪⊗≫
        whiskerLeftIso (assoc X Y Z) (whiskerLeftEquivCounit X (whiskerLeftEquivCounit Y ε)) ≪⊗≫
        Iso.refl _ := by
  have hSL := congrArg Iso.hom (whiskerLeftEquivCounit_nested_assoc_eq X Y ε)
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at hSL
  have hN : assoc X Y Z ◁ (whiskerLeftEquivCounit X (whiskerLeftEquivCounit Y ε)).hom =
      (𝟙 _ ⊗≫ (assocNat (𝟙 X) (𝟙 Y) s').inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ s)) ⊗≫ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ s') ◁ (assocNat (𝟙 X) (𝟙 Y) s).inv ⊗≫
        ((tensorIdLeft X Y s').hom ▷ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ s) ≫ (𝟙 (X ⊗ Y) ⊗ₘ s') ◁ (tensorIdLeft X Y s).hom) ▷ assoc X Y Z ⊗≫
        (whiskerLeftEquivCounit (X ⊗ Y) ε).hom ▷ assoc X Y Z ⊗≫ 𝟙 _) ≫ (ρ_ (assoc X Y Z)).inv := by
    rw [← cancel_mono (ρ_ (assoc X Y Z)).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact hSL
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [hN]
  symm
  calc _ = 𝟙 _ ⊗≫ (tensorIdLeft X Y s').inv ▷ (assoc X Y Y₀ ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ s))) ⊗≫
          ((assocNat (𝟙 X) (𝟙 Y) s').hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ s)) ≫ (assocNat (𝟙 X) (𝟙 Y) s').inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ s))) ⊗≫
          ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ s') ◁ (assocNat (𝟙 X) (𝟙 Y) s).inv ⊗≫
          ((tensorIdLeft X Y s').hom ▷ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ s) ≫ (𝟙 (X ⊗ Y) ⊗ₘ s') ◁ (tensorIdLeft X Y s).hom) ▷ assoc X Y Z ⊗≫
          (whiskerLeftEquivCounit (X ⊗ Y) ε).hom ▷ assoc X Y Z ⊗≫ 𝟙 _ := by
          bicategory
    _ = 𝟙 _ ⊗≫ ((tensorIdLeft X Y s').inv ▷ (assoc X Y Y₀ ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ s))) ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ s') ◁ (assocNat (𝟙 X) (𝟙 Y) s).inv) ⊗≫
          ((tensorIdLeft X Y s').hom ▷ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ s) ≫ (𝟙 (X ⊗ Y) ⊗ₘ s') ◁ (tensorIdLeft X Y s).hom) ▷ assoc X Y Z ⊗≫
          (whiskerLeftEquivCounit (X ⊗ Y) ε).hom ▷ assoc X Y Z ⊗≫ 𝟙 _ := by
          rw [hom_inv_whiskerRight]
          bicategory
    _ = 𝟙 _ ⊗≫ ((𝟙 (X ⊗ Y) ⊗ₘ s') ◁ (assocNat (𝟙 X) (𝟙 Y) s).inv ≫ (tensorIdLeft X Y s').inv ▷ (((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ s) ≫ assoc X Y Z)) ⊗≫
          ((tensorIdLeft X Y s').hom ▷ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ s) ≫ (𝟙 (X ⊗ Y) ⊗ₘ s') ◁ (tensorIdLeft X Y s).hom) ▷ assoc X Y Z ⊗≫
          (whiskerLeftEquivCounit (X ⊗ Y) ε).hom ▷ assoc X Y Z ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (𝟙 (X ⊗ Y) ⊗ₘ s') ◁ (assocNat (𝟙 X) (𝟙 Y) s).inv ⊗≫
          (((tensorIdLeft X Y s').inv ≫ (tensorIdLeft X Y s').hom) ▷ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ s)) ▷ assoc X Y Z ⊗≫
          (𝟙 (X ⊗ Y) ⊗ₘ s') ◁ ((tensorIdLeft X Y s).hom ▷ assoc X Y Z) ⊗≫
          (whiskerLeftEquivCounit (X ⊗ Y) ε).hom ▷ assoc X Y Z ⊗≫ 𝟙 _ := by
          bicategory
    _ = _ := by
          rw [Iso.inv_hom_id]
          bicategory

end MonoidalBicategory
end Cattrace
