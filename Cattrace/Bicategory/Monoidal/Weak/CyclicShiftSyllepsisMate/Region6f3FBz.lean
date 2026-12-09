import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3c
import Cattrace.Bicategory.Monoidal.TensorInterchangeUnit
import Cattrace.Bicategory.Monoidal.TensorInterchangeLeft
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate

/-!
# Region 6f₃FBz: slide_Z's letter preparation in units form (brick FB, sub-brick FB-Z)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand SU2, 2026-11-18; DESIGN57.md §7.5.D''' brick FB). `cyclicShiftSlideZPrep`
(CS's Region6f3c; STUB here with the exact text until it lands) opens the letter `S ⊗ b_{Z,R'}` to `(S ⊗ a_{R,S',R'}) ⊙ (S ⊗ hexSTgt R S' R') ⊙ (S ⊗ a_{R',R,S'})`
by `S ⊗ μ_Z⁻¹`, two tensorators and `S ⊗ hexS R S' R'`. Read as tensorator bookkeeping (Jump's `map₂_id_prod_*` kit) it is: the whiskered unit
`whiskerLeftEquivUnit S (assocUnit R S' R')` inserted before the letter, the whiskered counit `whiskerLeftEquivCounit S (assocCounit R' R S')` inverted
after it, `tensorLeftIso₃₃ S (hexS R S' R')` on the three middle letters, and the fusion `tensorLeftComp₃ S` of the result into `S ⊗ hexSTgt R S' R'`.
In this form the three pieces meet their partners in `cyclicShiftFPart` (`pentVar₃`'s unit, B1's tail cell, `(tensorLeftIso₃₃ S (hexS R S' R'))⁻¹`).

* `cyclicShiftSlideZOpenLetter` — the letter-level opening `ζ_Z : b_{Z,R'} ≅ a ≫ hexSTgt ≫ a` (`μ_Z⁻¹` then `a ◁ hexS ▷ a`);
* `slideZPrep_eq_tlWhisk_unfuse` (Z1): `cyclicShiftSlideZPrep = tlWhisk S ζ_Z ≪≫ (tensorLeftComp₃ S a hexSTgt a).symm`;
* `slideZPrep_eq_units` (Z2, FB-Z): the units form.
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
/-! ### Jump's `U_W ⊗ −` distribution lemmas under the weak binder
`SlotUnitForms.Jump`'s `map₂_id_prod_*` are stated for the quasistrict `MonoidalBicategory`; their proofs use only the pseudofunctor `⊗`
(`tensorLeftComp_natural_*`, `tensorLeftMerge_*`, all under `MonoidalBicategoryStruct`/`Weak`). The same statements and proofs under
`MonoidalBicategoryWeak`, suffixed `_weak`. -/

section WeakKit

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] (W : B)

theorem map₂_id_prod_comp_weak {Y Y' : B} {f g h : Y ⟶ Y'} (c₁ : f ⟶ g) (c₂ : g ⟶ h) :
    (tensorFun B).map₂ ((𝟙 (𝟙 W) ×ₘ (c₁ ≫ c₂) : (𝟙 W ×ₘ f) ⟶ (𝟙 W ×ₘ h))) =
      (tensorFun B).map₂ ((𝟙 (𝟙 W) ×ₘ c₁ : (𝟙 W ×ₘ f) ⟶ (𝟙 W ×ₘ g))) ≫
        (tensorFun B).map₂ ((𝟙 (𝟙 W) ×ₘ c₂ : (𝟙 W ×ₘ g) ⟶ (𝟙 W ×ₘ h))) := by
  rw [← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) rfl

theorem map₂_id_prod_whiskerLeft_weak {X' Y' Z : B} (x : X' ⟶ Y') {y y' : Y' ⟶ Z} (η : y ⟶ y') :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (x ◁ η)) =
      (tensorLeftComp W x y).inv ≫ (𝟙 W ⊗ₘ x) ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ η) ≫ (tensorLeftComp W x y').hom := by
  rw [DualPair.tensorLeftComp_natural_right, Iso.inv_hom_id_assoc]

theorem map₂_id_prod_whiskerRight_weak {X' Y' Z : B} {x x' : X' ⟶ Y'} (η : x ⟶ x') (y : Y' ⟶ Z) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (η ▷ y)) =
      (tensorLeftComp W x y).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ η) ▷ (𝟙 W ⊗ₘ y) ≫ (tensorLeftComp W x' y).hom := by
  rw [DualPair.tensorLeftComp_natural_left, Iso.inv_hom_id_assoc]

theorem map₂_id_prod_counit_inv_weak {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (ε : s' ≫ s ≅ 𝟙 Z) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ ε.inv) =
      ((tensorFun B).mapId (W, Z)).hom ≫ (whiskerLeftEquivCounit W ε).inv ≫ (tensorLeftComp W s' s).hom := by
  simp [whiskerLeftEquivCounit]

theorem map₂_id_prod_unit_hom_weak {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (η : 𝟙 Y ≅ s ≫ s') :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ η.hom) =
      ((tensorFun B).mapId (W, Y)).hom ≫ (whiskerLeftEquivUnit W η).hom ≫ (tensorLeftComp W s s').hom := by
  simp [whiskerLeftEquivUnit]

theorem map₂_id_prod_rightUnitor_inv_weak {Y Z : B} (f : Y ⟶ Z) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (ρ_ f).inv) =
      (ρ_ (𝟙 W ⊗ₘ f)).inv ≫ (𝟙 W ⊗ₘ f) ◁ ((tensorFun B).mapId (W, Z)).inv ≫ (tensorLeftComp W f (𝟙 Z)).hom := by
  have h := tensorLeftMerge_id_right (B := B) f W
  rw [tensorLeftMerge_eq_tensorLeftComp_hom] at h
  have h' : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (ρ_ f).hom) =
      (tensorLeftComp W f (𝟙 Z)).inv ≫ ((𝟙 W ⊗ₘ f) ◁ ((tensorFun B).mapId (W, Z)).hom ≫ (ρ_ (𝟙 W ⊗ₘ f)).hom) := by
    rw [← h, Iso.inv_hom_id_assoc]
  let Mρ : (tensorFun B).map (𝟙 W ×ₘ (f ≫ 𝟙 Z)) ≅ (tensorFun B).map (𝟙 W ×ₘ f) :=
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (ρ_ f) : (𝟙 W ×ₘ (f ≫ 𝟙 Z)) ≅ (𝟙 W ×ₘ f))
  have hi : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (ρ_ f).inv) = Mρ.inv := rfl
  have hh : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (ρ_ f).hom) = Mρ.hom := rfl
  rw [hi]
  apply Iso.inv_ext
  rw [← hh, h']
  simp only [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, Iso.inv_hom_id]

theorem map₂_id_prod_leftUnitor_inv_weak {Y Z : B} (f : Y ⟶ Z) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (λ_ f).inv) =
      (λ_ (𝟙 W ⊗ₘ f)).inv ≫ ((tensorFun B).mapId (W, Y)).inv ▷ (𝟙 W ⊗ₘ f) ≫ (tensorLeftComp W (𝟙 Y) f).hom := by
  have h := tensorLeftMerge_id_left (B := B) f W
  rw [tensorLeftMerge_eq_tensorLeftComp_hom] at h
  have h' : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (λ_ f).hom) =
      (tensorLeftComp W (𝟙 Y) f).inv ≫ (((tensorFun B).mapId (W, Y)).hom ▷ (𝟙 W ⊗ₘ f) ≫ (λ_ (𝟙 W ⊗ₘ f)).hom) := by
    rw [← h, Iso.inv_hom_id_assoc]
  let Ml : (tensorFun B).map (𝟙 W ×ₘ (𝟙 Y ≫ f)) ≅ (tensorFun B).map (𝟙 W ×ₘ f) :=
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (λ_ f) : (𝟙 W ×ₘ (𝟙 Y ≫ f)) ≅ (𝟙 W ×ₘ f))
  have hi : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (λ_ f).inv) = Ml.inv := rfl
  have hh : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (λ_ f).hom) = Ml.hom := rfl
  rw [hi]
  apply Iso.inv_ext
  rw [← hh, h']
  simp only [Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id]

theorem map₂_id_prod_associator_inv_weak {A₀ A₁ A₂ A₃ : B} (f : A₀ ⟶ A₁) (g : A₁ ⟶ A₂) (h : A₂ ⟶ A₃) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (α_ f g h).inv) =
      (tensorLeftComp W f (g ≫ h)).inv ≫ (𝟙 W ⊗ₘ f) ◁ (tensorLeftComp W g h).inv ≫
        (α_ (𝟙 W ⊗ₘ f) (𝟙 W ⊗ₘ g) (𝟙 W ⊗ₘ h)).inv ≫ (tensorLeftComp W f g).hom ▷ (𝟙 W ⊗ₘ h) ≫
        (tensorLeftComp W (f ≫ g) h).hom := by
  have H := tensorLeftMerge_assoc (B := B) f g h W
  simp only [tensorLeftMerge_eq_tensorLeftComp_hom] at H
  rw [← cancel_epi ((α_ (𝟙 W ⊗ₘ f) (𝟙 W ⊗ₘ g) (𝟙 W ⊗ₘ h)).hom ≫ (𝟙 W ⊗ₘ f) ◁ (tensorLeftComp W g h).hom ≫
    (tensorLeftComp W f (g ≫ h)).hom)]
  simp only [Category.assoc]
  rw [← H]
  simp only [whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc]

theorem map₂_id_prod_associator_hom_weak {A₀ A₁ A₂ A₃ : B} (f : A₀ ⟶ A₁) (g : A₁ ⟶ A₂) (h : A₂ ⟶ A₃) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (α_ f g h).hom) =
      (tensorLeftComp W (f ≫ g) h).inv ≫ (tensorLeftComp W f g).inv ▷ (𝟙 W ⊗ₘ h) ≫
        (α_ (𝟙 W ⊗ₘ f) (𝟙 W ⊗ₘ g) (𝟙 W ⊗ₘ h)).hom ≫ (𝟙 W ⊗ₘ f) ◁ (tensorLeftComp W g h).hom ≫
        (tensorLeftComp W f (g ≫ h)).hom := by
  let Mi : (tensorFun B).map (𝟙 W ×ₘ ((f ≫ g) ≫ h)) ≅ (tensorFun B).map (𝟙 W ×ₘ (f ≫ g ≫ h)) :=
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (α_ f g h) : (𝟙 W ×ₘ ((f ≫ g) ≫ h)) ≅ (𝟙 W ×ₘ (f ≫ g ≫ h)))
  have hi : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (α_ f g h).inv) = Mi.inv := rfl
  have hh : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (α_ f g h).hom) = Mi.hom := rfl
  rw [hh, ← cancel_mono Mi.inv, Iso.hom_inv_id, ← hi, map₂_id_prod_associator_inv_weak]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, inv_hom_whiskerRight_assoc,
    Iso.inv_hom_id]

end WeakKit


variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `(tensorLeftIso₃₃ X e)⁻¹` (the closing of the three whiskered letters) followed by the fusion of the closed letters and `X ⊗ e` is the
fusion of the open letters: `tensorLeftIso₃₃ = tensorLeftComp₃ ≪≫ tlWhisk ≪≫ tensorLeftComp₃⁻¹`. -/
theorem tensorLeftIso₃₃_inv_comp₃_tlWhisk {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] (X : B)
    {Y Z W V Z' W' : B} {s₁ : Y ⟶ Z} {s₂ : Z ⟶ W} {s₃ : W ⟶ V} {t₁ : Y ⟶ Z'} {t₂ : Z' ⟶ W'} {t₃ : W' ⟶ V}
    (e : s₁ ≫ s₂ ≫ s₃ ≅ t₁ ≫ t₂ ≫ t₃) :
    (tensorLeftIso₃₃ X e).inv ≫ (tensorLeftComp₃ X s₁ s₂ s₃).hom ≫ (tlWhisk X e).hom = (tensorLeftComp₃ X t₁ t₂ t₃).hom := by
  simp only [tensorLeftIso₃₃, tlWhisk, Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- The letter-level opening `ζ_Z : b_{Z,R'} ≅ a_{R,S',R'} ⊙ hexSTgt R S' R' ⊙ a_{R',R,S'}`: `μ_Z⁻¹`, then `hexS R S' R'` on the middle. -/
def cyclicShiftSlideZOpenLetter (R R' S' : B) :
    braid (R ⊗ S') R' ≅ assoc R S' R' ≫ hexSTgt R S' R' ≫ assoc R' R S' :=
  (cyclicShiftSlideZLetter R R' S').symm ≪≫ whiskerLeftIso (assoc R S' R') (whiskerRightIso (hexS R S' R') (assoc R' R S'))

/-- (Z1) `cyclicShiftSlideZPrep` is `S ⊗ ζ_Z` followed by the unfusion into three letters (naturality of the tensorators in the 2-cell). -/
theorem slideZPrep_eq_tlWhisk_unfuse (R R' S S' : B) :
    cyclicShiftSlideZPrep R R' S S' =
      tlWhisk S (cyclicShiftSlideZOpenLetter R R' S') ≪≫
        (tensorLeftComp₃ S (assoc R S' R') (hexSTgt R S' R') (assoc R' R S')).symm := by
  ext
  simp only [cyclicShiftSlideZPrep, cyclicShiftSlideZOpenLetter, tlWhisk, tensorLeftComp₃, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    ]
  rw [map₂_id_prod_comp_weak, map₂_id_prod_whiskerLeft_weak, map₂_id_prod_whiskerRight_weak]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_comp, 
    whiskerLeft_hom_inv, Category.comp_id]

/-- **(FB-Z)** `cyclicShiftSlideZPrep` in units form: `whiskerLeftEquivUnit S (assocUnit R S' R')` before the letter,
`(whiskerLeftEquivCounit S (assocCounit R' R S'))⁻¹` after it, `tensorLeftIso₃₃ S (hexS R S' R')` on the three middle letters, then the fusion
`tensorLeftComp₃ S` into `S ⊗ hexSTgt R S' R'`. -/
theorem slideZPrep_eq_units (R R' S S' : B) :
    cyclicShiftSlideZPrep R R' S S' =
      Iso.refl _ ≪⊗≫
        whiskerRightIso (whiskerLeftEquivUnit S (assocUnit R S' R')) (𝟙 S ⊗ₘ braid (R ⊗ S') R') ≪⊗≫
        whiskerLeftIso ((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ braid (R ⊗ S') R'))
          (whiskerLeftEquivCounit S (assocCounit R' R S')).symm ≪⊗≫
        whiskerLeftIso (𝟙 S ⊗ₘ assoc R S' R')
          (whiskerRightIso (tensorLeftComp₃ S (assocInv R S' R') (braid (R ⊗ S') R') (assocInv R' R S') ≪≫ tlWhisk S (hexS R S' R'))
            (𝟙 S ⊗ₘ assoc R' R S')) ≪⊗≫
        Iso.refl _ := by
  have h₀ :
      (ρ_ (𝟙 S ⊗ₘ braid (R ⊗ S') R')).inv ≫
        (𝟙 S ⊗ₘ braid (R ⊗ S') R') ◁ ((tensorFun B).mapId (S, R' ⊗ R ⊗ S')).inv ≫
        (𝟙 S ⊗ₘ braid (R ⊗ S') R') ◁ (tensorFun B).map₂ (𝟙 (𝟙 S) ×ₘ (assocCounit R' R S').inv) ≫
        (tensorLeftComp S (braid (R ⊗ S') R') (assocInv R' R S' ≫ assoc R' R S')).hom ≫
        (λ_ (𝟙 S ⊗ₘ (braid (R ⊗ S') R' ≫ assocInv R' R S' ≫ assoc R' R S'))).inv ≫
        ((tensorFun B).mapId (S, (R ⊗ S') ⊗ R')).inv ▷ (𝟙 S ⊗ₘ (braid (R ⊗ S') R' ≫ assocInv R' R S' ≫ assoc R' R S')) ≫
        (tensorFun B).map₂ (𝟙 (𝟙 S) ×ₘ (assocUnit R S' R').hom) ▷ (𝟙 S ⊗ₘ (braid (R ⊗ S') R' ≫ assocInv R' R S' ≫ assoc R' R S')) ≫
        (tensorLeftComp S (assoc R S' R') (assocInv R S' R')).inv ▷ (𝟙 S ⊗ₘ (braid (R ⊗ S') R' ≫ assocInv R' R S' ≫ assoc R' R S')) ≫
        (α_ (𝟙 S ⊗ₘ assoc R S' R') (𝟙 S ⊗ₘ assocInv R S' R') (𝟙 S ⊗ₘ (braid (R ⊗ S') R' ≫ assocInv R' R S' ≫ assoc R' R S'))).hom ≫
        (𝟙 S ⊗ₘ assoc R S' R') ◁ (𝟙 S ⊗ₘ assocInv R S' R') ◁ (tensorLeftComp S (braid (R ⊗ S') R') (assocInv R' R S' ≫ assoc R' R S')).inv =
      (λ_ (𝟙 S ⊗ₘ braid (R ⊗ S') R')).inv ≫
        ((tensorFun B).mapId (S, (R ⊗ S') ⊗ R')).inv ▷ (𝟙 S ⊗ₘ braid (R ⊗ S') R') ≫
        (tensorFun B).map₂ (𝟙 (𝟙 S) ×ₘ (assocUnit R S' R').hom) ▷ (𝟙 S ⊗ₘ braid (R ⊗ S') R') ≫
        (tensorLeftComp S (assoc R S' R') (assocInv R S' R')).inv ▷ (𝟙 S ⊗ₘ braid (R ⊗ S') R') ≫
        (α_ (𝟙 S ⊗ₘ assoc R S' R') (𝟙 S ⊗ₘ assocInv R S' R') (𝟙 S ⊗ₘ braid (R ⊗ S') R')).hom ≫
        (𝟙 S ⊗ₘ assoc R S' R') ◁ (𝟙 S ⊗ₘ assocInv R S' R') ◁
          ((ρ_ (𝟙 S ⊗ₘ braid (R ⊗ S') R')).inv ≫
            (𝟙 S ⊗ₘ braid (R ⊗ S') R') ◁ ((tensorFun B).mapId (S, R' ⊗ R ⊗ S')).inv ≫
            (𝟙 S ⊗ₘ braid (R ⊗ S') R') ◁ (tensorFun B).map₂ (𝟙 (𝟙 S) ×ₘ (assocCounit R' R S').inv)) := by
    calc _ = 𝟙 (𝟙 S ⊗ₘ braid (R ⊗ S') R') ⊗≫
          (𝟙 (S ⊗ ((R ⊗ S') ⊗ R')) ◁
              ((ρ_ (𝟙 S ⊗ₘ braid (R ⊗ S') R')).inv ≫
                (𝟙 S ⊗ₘ braid (R ⊗ S') R') ◁ ((tensorFun B).mapId (S, R' ⊗ R ⊗ S')).inv ≫
                (𝟙 S ⊗ₘ braid (R ⊗ S') R') ◁ (tensorFun B).map₂ (𝟙 (𝟙 S) ×ₘ (assocCounit R' R S').inv) ≫
                (tensorLeftComp S (braid (R ⊗ S') R') (assocInv R' R S' ≫ assoc R' R S')).hom) ≫
            (((tensorFun B).mapId (S, (R ⊗ S') ⊗ R')).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 S) ×ₘ (assocUnit R S' R').hom) ≫
              (tensorLeftComp S (assoc R S' R') (assocInv R S' R')).inv) ▷
                (𝟙 S ⊗ₘ (braid (R ⊗ S') R' ≫ assocInv R' R S' ≫ assoc R' R S'))) ⊗≫
          ((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ assocInv R S' R')) ◁
            (tensorLeftComp S (braid (R ⊗ S') R') (assocInv R' R S' ≫ assoc R' R S')).inv ⊗≫
          𝟙 _ := by
          bicategory
      _ = 𝟙 (𝟙 S ⊗ₘ braid (R ⊗ S') R') ⊗≫
          ((((tensorFun B).mapId (S, (R ⊗ S') ⊗ R')).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 S) ×ₘ (assocUnit R S' R').hom) ≫
              (tensorLeftComp S (assoc R S' R') (assocInv R S' R')).inv) ▷ (𝟙 S ⊗ₘ braid (R ⊗ S') R') ≫
            ((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ assocInv R S' R')) ◁
              ((ρ_ (𝟙 S ⊗ₘ braid (R ⊗ S') R')).inv ≫
                (𝟙 S ⊗ₘ braid (R ⊗ S') R') ◁ ((tensorFun B).mapId (S, R' ⊗ R ⊗ S')).inv ≫
                (𝟙 S ⊗ₘ braid (R ⊗ S') R') ◁ (tensorFun B).map₂ (𝟙 (𝟙 S) ×ₘ (assocCounit R' R S').inv) ≫
                (tensorLeftComp S (braid (R ⊗ S') R') (assocInv R' R S' ≫ assoc R' R S')).hom)) ⊗≫
          ((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ assocInv R S' R')) ◁
            (tensorLeftComp S (braid (R ⊗ S') R') (assocInv R' R S' ≫ assoc R' R S')).inv ⊗≫
          𝟙 _ := by
          rw [whisker_exchange]
      _ = 𝟙 (𝟙 S ⊗ₘ braid (R ⊗ S') R') ⊗≫
          (((tensorFun B).mapId (S, (R ⊗ S') ⊗ R')).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 S) ×ₘ (assocUnit R S' R').hom) ≫
              (tensorLeftComp S (assoc R S' R') (assocInv R S' R')).inv) ▷ (𝟙 S ⊗ₘ braid (R ⊗ S') R') ⊗≫
          ((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ assocInv R S' R')) ◁
              ((ρ_ (𝟙 S ⊗ₘ braid (R ⊗ S') R')).inv ≫
                (𝟙 S ⊗ₘ braid (R ⊗ S') R') ◁ ((tensorFun B).mapId (S, R' ⊗ R ⊗ S')).inv ≫
                (𝟙 S ⊗ₘ braid (R ⊗ S') R') ◁ (tensorFun B).map₂ (𝟙 (𝟙 S) ×ₘ (assocCounit R' R S').inv) ≫
                (tensorLeftComp S (braid (R ⊗ S') R') (assocInv R' R S' ≫ assoc R' R S')).hom ≫
                (tensorLeftComp S (braid (R ⊗ S') R') (assocInv R' R S' ≫ assoc R' R S')).inv) ⊗≫
          𝟙 _ := by
          bicategory
      _ = _ := by
          rw [Iso.hom_inv_id, Category.comp_id]
          bicategory
  have h₁ : ∀ {Z : S ⊗ ((R ⊗ S') ⊗ R') ⟶ S ⊗ (R' ⊗ (R ⊗ S'))} (h : _ ⟶ Z),
      (ρ_ (𝟙 S ⊗ₘ braid (R ⊗ S') R')).inv ≫
        (𝟙 S ⊗ₘ braid (R ⊗ S') R') ◁ ((tensorFun B).mapId (S, R' ⊗ R ⊗ S')).inv ≫
        (𝟙 S ⊗ₘ braid (R ⊗ S') R') ◁ (tensorFun B).map₂ (𝟙 (𝟙 S) ×ₘ (assocCounit R' R S').inv) ≫
        (tensorLeftComp S (braid (R ⊗ S') R') (assocInv R' R S' ≫ assoc R' R S')).hom ≫
        (λ_ (𝟙 S ⊗ₘ (braid (R ⊗ S') R' ≫ assocInv R' R S' ≫ assoc R' R S'))).inv ≫
        ((tensorFun B).mapId (S, (R ⊗ S') ⊗ R')).inv ▷ (𝟙 S ⊗ₘ (braid (R ⊗ S') R' ≫ assocInv R' R S' ≫ assoc R' R S')) ≫
        (tensorFun B).map₂ (𝟙 (𝟙 S) ×ₘ (assocUnit R S' R').hom) ▷ (𝟙 S ⊗ₘ (braid (R ⊗ S') R' ≫ assocInv R' R S' ≫ assoc R' R S')) ≫
        (tensorLeftComp S (assoc R S' R') (assocInv R S' R')).inv ▷ (𝟙 S ⊗ₘ (braid (R ⊗ S') R' ≫ assocInv R' R S' ≫ assoc R' R S')) ≫
        (α_ (𝟙 S ⊗ₘ assoc R S' R') (𝟙 S ⊗ₘ assocInv R S' R') (𝟙 S ⊗ₘ (braid (R ⊗ S') R' ≫ assocInv R' R S' ≫ assoc R' R S'))).hom ≫
        (𝟙 S ⊗ₘ assoc R S' R') ◁ (𝟙 S ⊗ₘ assocInv R S' R') ◁ (tensorLeftComp S (braid (R ⊗ S') R') (assocInv R' R S' ≫ assoc R' R S')).inv ≫ h =
      (λ_ (𝟙 S ⊗ₘ braid (R ⊗ S') R')).inv ≫
        ((tensorFun B).mapId (S, (R ⊗ S') ⊗ R')).inv ▷ (𝟙 S ⊗ₘ braid (R ⊗ S') R') ≫
        (tensorFun B).map₂ (𝟙 (𝟙 S) ×ₘ (assocUnit R S' R').hom) ▷ (𝟙 S ⊗ₘ braid (R ⊗ S') R') ≫
        (tensorLeftComp S (assoc R S' R') (assocInv R S' R')).inv ▷ (𝟙 S ⊗ₘ braid (R ⊗ S') R') ≫
        (α_ (𝟙 S ⊗ₘ assoc R S' R') (𝟙 S ⊗ₘ assocInv R S' R') (𝟙 S ⊗ₘ braid (R ⊗ S') R')).hom ≫
        (𝟙 S ⊗ₘ assoc R S' R') ◁ (𝟙 S ⊗ₘ assocInv R S' R') ◁
          ((ρ_ (𝟙 S ⊗ₘ braid (R ⊗ S') R')).inv ≫
            (𝟙 S ⊗ₘ braid (R ⊗ S') R') ◁ ((tensorFun B).mapId (S, R' ⊗ R ⊗ S')).inv ≫
            (𝟙 S ⊗ₘ braid (R ⊗ S') R') ◁ (tensorFun B).map₂ (𝟙 (𝟙 S) ×ₘ (assocCounit R' R S').inv)) ≫ h := by
    intro Z h
    have := congrArg (· ≫ h) h₀
    simpa only [Category.assoc] using this
  unfold cyclicShiftSlideZPrep
  ext
  simp only [cyclicShiftSlideZLetter, tlWhisk, tensorLeftComp₃, bicategoricalIsoComp,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso,
    BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Category.assoc, Category.id_comp, Category.comp_id,
    id_whiskerRight]
  repeat (first | rw [map₂_id_prod_comp_weak] | rw [map₂_id_prod_whiskerLeft_weak] | rw [map₂_id_prod_whiskerRight_weak] | rw [map₂_id_prod_associator_hom_weak] | rw [map₂_id_prod_associator_inv_weak] | rw [map₂_id_prod_leftUnitor_inv_weak] | rw [map₂_id_prod_rightUnitor_inv_weak])
  simp only [whiskerLeftEquivUnit, whiskerLeftEquivCounit, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, 
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_comp, comp_whiskerRight,
    whiskerLeft_hom_inv_assoc]
  rw [h₁]
  simp only []
  bicategory

end BraidedMonoidalBicategory
end Cattrace
