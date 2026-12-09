import Cattrace.Bicategory.Monoidal.SlotUnitForms.SlotBoxLowerNest
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpBundle
import Cattrace.Bicategory.Monoidal.SlotUnitForms.PentNatSletter
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitMates2

/-! # The `a•` letter law of `sinkTop_core` (G2 part `SinkTopCoreStA`; proof by G1)

`st_A y₁ y₂ r Y T`: the associahedron on `(y₁, y₂, r, Y, T)` in the `a•`-form — the law of the associator letters of G3's
`sinkTop_core` (`UpperOpenUnnest`), the mirror of G4's `sh_A`; `[MonoidalBicategory B]` only. Both sides go from
`(Φ•_Y ⊗ U_T) ⊙ ((a•_{y₁,y₂,r} ⊗ U_Y) ⊗ U_T)` to `Ψ ⊙ a•_{y₁,y₂,r⊗(Y⊗T)} ⊙ a•_{yy,r,Y⊗T} ⊙ a•_{yy⊗r,Y,T}`: on the left the moves of
`sinkTop_core`'s left side on the `a•` letters (`pentRev y₁ y₂ r Y ⊗ U_T`, the two units of `sinkTopUnnest`, `pentRev y₁ y₂ (r⊗Y) T`,
the interface cell `st_pent yy r Y T`, `tensorIdLeft` and `assocInvNat U U a` backwards), on the right the unit of `a_{yy⊗r,Y,T}`,
the `a•`-letter's share of `slotBoxLower'`, the nest coherence `nestAssocInv y₁ y₂ r Y T` and `pentRev y₁ y₂ r (Y⊗T)`.

The statement and docstring of `st_A` are byte-identical to the request frozen with G3 (sinkTop/ST_A_request.lean, md5
f304e7eaa2f28520950b1a8ef1e72a63); the proof is G1's (worker C, ST_A_G1.lean, md5 685a3ccdea821ef23fd1f991b3700d39): both sides
are de-mated through the injective map `Φ(m) := (wREU (stA_ηF y₁ y₂ r Y) T).hom ≫ F₁ ◁ (tRC⁻¹ ≫ m.hom)` (`cancel_epi`,
`whiskerLeft_injective_of_counit`) into the two sides `stA_axL`, `stA_axR` of the associahedron axiom `stA_ax`; the three
pentagonators de-mate into the `pentRev`s (`fullMate_whiskerLeft_unit_demate`), the fourth into `st_pent` (`pentMate₃_demate`),
`assocInvNat⁻¹` by `assocInvNat_inv_eq`, the letter `a•_{y₁,y₂,r}` across `a_M` by `assocNat_first_unit_demate` (UnitMates2).
The `stA_` helpers are private; the three `map₂_prod_id` twins of G1's file are JumpBundle's `BraidedMonoidalBicategory.map₂_prod_id_*`.
Consumer: `SinkTopCoreGlue` (`st_sinkTop_lawA`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

noncomputable section

section StAHelpers

/-- `map₂ (η ×ₘ 𝟙)` for a unit `η`, through `whiskerRightEquivUnit`. -/
private theorem stA_map₂_prod_id_unit {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (η : 𝟙 Y ≅ s ≫ s') (T : B) :
    (tensorFun B).map₂ (η.hom ×ₘ 𝟙 (𝟙 T)) =
      ((tensorFun B).mapId (Y, T)).hom ≫ (whiskerRightEquivUnit η T).hom ≫ (tensorRightComp s s' T).hom := by
  simp [whiskerRightEquivUnit]

/-- `− ⊗ U_T` on the unit of a two-letter composite: the composite of the whiskered units, with the tensorators of the
return and of the path (the unit twin of `whiskerRightEquivCounit_nuComp`). -/
private theorem stA_wREU_compUnit₂ {a b c : B} {s₁ : a ⟶ b} {t₁ : b ⟶ a} {s₂ : b ⟶ c} {t₂ : c ⟶ b}
    (η₁ : 𝟙 a ≅ s₁ ≫ t₁) (η₂ : 𝟙 b ≅ s₂ ≫ t₂) (T : B) :
    (whiskerRightEquivUnit (compUnit₂ η₁ η₂) T).hom =
      (compUnit₂ (whiskerRightEquivUnit η₁ T) (whiskerRightEquivUnit η₂ T)).hom ≫
        ((s₁ ⊗ₘ 𝟙 T) ≫ (s₂ ⊗ₘ 𝟙 T)) ◁ (tensorRightComp t₂ t₁ T).hom ≫
        (tensorRightComp s₁ s₂ T).hom ▷ ((t₂ ≫ t₁) ⊗ₘ 𝟙 T) := by
  have hL : (whiskerRightEquivUnit (compUnit₂ η₁ η₂) T).hom =
      ((tensorFun B).mapId (a, T)).inv ≫ (tensorFun B).map₂ ((compUnit₂ η₁ η₂).hom ×ₘ 𝟙 (𝟙 T)) ≫
        (tensorRightComp (s₁ ≫ s₂) (t₂ ≫ t₁) T).inv := by
    simp [whiskerRightEquivUnit]
  rw [hL]
  simp only [compUnit₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    whiskerLeft_comp]
  repeat rw [BraidedMonoidalBicategory.map₂_prod_id_comp]
  repeat (first | rw [BraidedMonoidalBicategory.map₂_prod_id_whiskerLeft] | rw [BraidedMonoidalBicategory.map₂_prod_id_whiskerRight])
  rw [map₂_prod_id_leftUnitor_inv']
  repeat (first
    | rw [BraidedMonoidalBicategory.map₂_prod_id_associator_hom]
    | rw [BraidedMonoidalBicategory.map₂_prod_id_associator_inv])
  rw [stA_map₂_prod_id_unit, stA_map₂_prod_id_unit]
  simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_hom_inv_assoc,
    whiskerLeft_hom_inv_whiskerRight_assoc, whiskerLeft_inv_hom_whiskerRight_assoc,
    Iso.hom_inv_id, Category.comp_id]
  bicategory

section PentRevDemate

variable (X Y Z W : B)

/-- The unit of the source word `pentSrc` of the pentagonator, as a composite of adjoint equivalences (the twin of the
counit `pentRev` is built with). -/
private noncomputable def stA_ηF : 𝟙 (((X ⊗ Y) ⊗ Z) ⊗ W) ≅
    ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ≫
      (((𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) :=
  compUnit₂ (whiskerRightEquivUnit (assocUnit X Y Z) W)
    (compUnit₂ (assocUnit X (Y ⊗ Z) W) (whiskerLeftEquivUnit X (assocUnit Y Z W)))

/-- The counit `pentRev` is built with. -/
private noncomputable def stA_εF :
    (((𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) ≫
      ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ≅ 𝟙 _ :=
  compCounit₂ (whiskerRightEquivCounit (assocCounit X Y Z) W)
    (compCounit₂ (assocCounit X (Y ⊗ Z) W) (whiskerLeftEquivCounit X (assocCounit Y Z W)))

private theorem stA_tri :
    (stA_ηF X Y Z W).hom ▷ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ≫ (α_ _ _ _).hom ≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ◁ (stA_εF X Y Z W).hom =
      (λ_ _).hom ≫ (ρ_ _).inv := by
  unfold stA_ηF stA_εF
  refine compUnit₂_left_triangle _ _ _ _ ?_ ?_
  · exact whiskerRightEquiv_left_triangle (assocUnit X Y Z) (assocCounit X Y Z)
      ((assocEquiv B).app (X, Y, Z)).adj.left_triangle_explicit W
  · refine compUnit₂_left_triangle _ _ _ _ ?_ ?_
    · exact ((assocEquiv B).app (X, Y ⊗ Z, W)).adj.left_triangle_explicit
    · exact whiskerLeftEquiv_left_triangle X (assocUnit Y Z W) (assocCounit Y Z W)
        ((assocEquiv B).app (Y, Z, W)).adj.left_triangle_explicit

/-- **`pentRev` de-mated through the unit of its source word**: `η_F ≫ F ◁ π• = η_G ≫ π⁻¹ ▷ G'`. -/
private theorem stA_pentRev_demate :
    (stA_ηF X Y Z W).hom ≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ◁
          ((α_ _ _ _).hom ≫ (pentRev X Y Z W).hom) =
      (compUnit₂ (assocUnit (X ⊗ Y) Z W) (assocUnit X Y (Z ⊗ W))).hom ≫
        (pentagonator X Y Z W).inv ▷ (assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W) := by
  have h := fullMate_whiskerLeft_unit_demate (stA_ηF X Y Z W) (stA_εF X Y Z W) (stA_tri X Y Z W)
    (compUnit₂ (assocUnit (X ⊗ Y) Z W) (assocUnit X Y (Z ⊗ W))) (pentagonator X Y Z W)
  rw [← h]
  simp only [pentRev, stA_εF, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]

end PentRevDemate


section AssocIso

variable (X Y Z W V : B)

/-- The left side of the associahedron axiom, as an iso. -/
private noncomputable def stA_axL :
    ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ≫
        assoc X (Y ⊗ (Z ⊗ W)) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)) ≅
      assoc ((X ⊗ Y) ⊗ Z) W V ≫ assoc (X ⊗ Y) Z (W ⊗ V) ≫ assoc X Y (Z ⊗ (W ⊗ V)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) (whiskerLeftIso (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V)
      (whiskerRightIso (assocNat (𝟙 X) (assoc Y Z W) (𝟙 V))
        ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))))) ≪⊗≫
    whiskerLeftIso ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) (whiskerLeftIso (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V)
      (whiskerLeftIso (assoc X ((Y ⊗ Z) ⊗ W) V) (tensorLeftIso₃₂ X (pentagonator Y Z W V)))) ≪⊗≫
    whiskerLeftIso ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V)
      (whiskerRightIso (pentagonator X (Y ⊗ Z) W V) (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ≪⊗≫
    whiskerRightIso (assocNat (assoc X Y Z) (𝟙 W) (𝟙 V) ≪≫
        whiskerLeftIso (assoc ((X ⊗ Y) ⊗ Z) W V) (tensorIdRight (assoc X Y Z) W V))
      (assoc X (Y ⊗ Z) (W ⊗ V) ≫ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ≪⊗≫
    whiskerLeftIso (assoc ((X ⊗ Y) ⊗ Z) W V) (pentagonator X Y Z (W ⊗ V))

/-- The right side of the associahedron axiom, as an iso. -/
private noncomputable def stA_axR :
    ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ≫
        assoc X (Y ⊗ (Z ⊗ W)) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)) ≅
      assoc ((X ⊗ Y) ⊗ Z) W V ≫ assoc (X ⊗ Y) Z (W ⊗ V) ≫ assoc X Y (Z ⊗ (W ⊗ V)) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorRightIso₃₂ (pentagonator X Y Z W) V)
      (assoc X (Y ⊗ (Z ⊗ W)) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ≪⊗≫
    whiskerLeftIso (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V)
      (whiskerRightIso (pentagonator X Y (Z ⊗ W) V) (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ≪⊗≫
    whiskerLeftIso (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) (whiskerLeftIso (assoc (X ⊗ Y) (Z ⊗ W) V)
      ((assocNat (𝟙 X) (𝟙 Y) (assoc Z W V)).symm ≪≫
        whiskerRightIso (tensorIdLeft X Y (assoc Z W V)) (assoc X Y (Z ⊗ (W ⊗ V))))) ≪⊗≫
    whiskerRightIso (pentagonator (X ⊗ Y) Z W V) (assoc X Y (Z ⊗ (W ⊗ V))) ≪⊗≫
    Iso.refl _

/-- The associahedron axiom at the level of isos. -/
private theorem stA_ax : stA_axL X Y Z W V = stA_axR X Y Z W V := by
  have ax := associahedron X Y Z W V
  ext
  simp only [stA_axL, stA_axR, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight, Category.id_comp, Category.comp_id]
  simp only [bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight, Category.id_comp, Category.comp_id] at ax
  calc _ = _ := ax
    _ = _ := by bicategory

end AssocIso


section Demates

/-- **`a•`-naturality de-mated through the unit of `a`**: `η ▷ _ ≫ a ◁ (a•_{(f,g,h)})⁻¹ = _ ◁ η' ≫ a_{(f,g,h)} ▷ a•'`. -/
private theorem stA_aIN_demate {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (assocUnit X Y Z).hom ▷ ((f ⊗ₘ g) ⊗ₘ h) ⊗≫ assoc X Y Z ◁ (assocInvNat f g h).inv =
      𝟙 _ ⊗≫ ((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').hom ⊗≫
        (assocNat f g h).hom ▷ assocInv X' Y' Z' ⊗≫ 𝟙 _ := by
  have tri := left_triangle_comp_of_explicit (assocUnit X Y Z) (assocCounit X Y Z)
    ((assocEquiv B).app (X, Y, Z)).adj.left_triangle_explicit
  rw [assocInvNat_inv_eq]
  calc _ = 𝟙 _ ⊗≫ ((assocUnit X Y Z).hom ▷ ((f ⊗ₘ g) ⊗ₘ h) ≫
            (assoc X Y Z ≫ assocInv X Y Z) ◁ ((ρ_ _).inv ≫ ((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').hom ≫
              (α_ _ _ _).inv ≫ (assocNat f g h).hom ▷ assocInv X' Y' Z')) ⊗≫
          assoc X Y Z ◁ ((assocCounit X Y Z).hom ▷ ((f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z')) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ ((ρ_ _).inv ≫ ((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').hom ≫
              (α_ _ _ _).inv ≫ (assocNat f g h).hom ▷ assocInv X' Y' Z') ≫
            (assocUnit X Y Z).hom ▷ ((assoc X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h))) ≫ assocInv X' Y' Z')) ⊗≫
          assoc X Y Z ◁ ((assocCounit X Y Z).hom ▷ ((f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z')) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').hom ⊗≫ (assocNat f g h).hom ▷ assocInv X' Y' Z' ⊗≫
          ((assocUnit X Y Z).hom ▷ assoc X Y Z ⊗≫ assoc X Y Z ◁ (assocCounit X Y Z).hom) ▷
            ((f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z') ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by rw [tri]; bicategory


/-- **`pentRev ⊗ U_T` de-mated through the whiskered unit of its source word** (`stA_pentRev_demate` under `− ⊗ U_T`). -/
private theorem stA_pentRev_trWhisk_demate (X Y Z W T : B) :
    (whiskerRightEquivUnit (stA_ηF X Y Z W) T).hom ≫
        (((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ⊗ₘ 𝟙 T) ◁
          ((trWhisk (α_ (𝟙 X ⊗ₘ assocInv Y Z W) (assocInv X (Y ⊗ Z) W) (assocInv X Y Z ⊗ₘ 𝟙 W)) T).hom ≫
            (trWhisk (pentRev X Y Z W) T).hom) =
      (whiskerRightEquivUnit (compUnit₂ (assocUnit (X ⊗ Y) Z W) (assocUnit X Y (Z ⊗ W))) T).hom ≫
        (trWhisk (pentagonator X Y Z W).symm T).hom ▷ ((assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W) ⊗ₘ 𝟙 T) := by
  have h : (tensorFun B).map₂ ((((stA_ηF X Y Z W).hom ≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ◁
          ((α_ (𝟙 X ⊗ₘ assocInv Y Z W) (assocInv X (Y ⊗ Z) W) (assocInv X Y Z ⊗ₘ 𝟙 W)).hom ≫
            (pentRev X Y Z W).hom)) ×ₘ 𝟙 (𝟙 T) :
        (𝟙 (((X ⊗ Y) ⊗ Z) ⊗ W) ×ₘ 𝟙 T) ⟶
          ((((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ≫
            (assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W)) ×ₘ 𝟙 T))) =
      (tensorFun B).map₂ ((((compUnit₂ (assocUnit (X ⊗ Y) Z W) (assocUnit X Y (Z ⊗ W))).hom ≫
        (pentagonator X Y Z W).inv ▷ (assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W)) ×ₘ 𝟙 (𝟙 T) :
        (𝟙 (((X ⊗ Y) ⊗ Z) ⊗ W) ×ₘ 𝟙 T) ⟶
          ((((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ≫
            (assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W)) ×ₘ 𝟙 T))) := by
    rw [stA_pentRev_demate]
  repeat rw [BraidedMonoidalBicategory.map₂_prod_id_comp] at h
  rw [BraidedMonoidalBicategory.map₂_prod_id_whiskerLeft, BraidedMonoidalBicategory.map₂_prod_id_comp, BraidedMonoidalBicategory.map₂_prod_id_whiskerRight] at h
  simp only [Category.assoc, whiskerLeft_comp] at h
  simp only [whiskerRightEquivUnit, trWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, Category.assoc, whiskerLeft_comp]
  rw [← cancel_mono (tensorRightComp _ _ T).hom]
  simp only [Category.assoc]
  rw [h]

variable (X Y Z W : B)

end Demates

section Zigzag

variable {C : Type u} [Bicategory.{w, v} C]

/-- **The zigzag of a mate**: for adjoint equivalences `s ⊣ s'` (unit `u`, counit `c`, both triangles) and `t ⊣ t'` (unit `η`,
counit `ε`, left triangle), and any 2-cell `M : 𝟙 ⟶ s ⊙ t ⊙ g`: inserting `s ⊙ s'` (`u`), `t ⊙ t'` (`η`), `s' ⊙ s` (`c⁻¹`),
applying `M` in the gap, and cancelling `s' ⊙ s` (`c`), `t' ⊙ t` (`ε`), `s ⊙ s'` (`u⁻¹`) is `M` (four interchanges and the
three triangle identities). -/
private theorem stA_zigzag {P₀ P₁ P₂ : C} {s : P₀ ⟶ P₁} {s' : P₁ ⟶ P₀} (u : 𝟙 P₀ ≅ s ≫ s') (c : s' ≫ s ≅ 𝟙 P₁)
    (triL : u.hom ▷ s ≫ (α_ s s' s).hom ≫ s ◁ c.hom = (λ_ s).hom ≫ (ρ_ s).inv)
    (triR : s' ◁ u.hom ≫ (α_ s' s s').inv ≫ c.hom ▷ s' = (ρ_ s').hom ≫ (λ_ s').inv)
    {t : P₁ ⟶ P₂} {t' : P₂ ⟶ P₁} (η : 𝟙 P₁ ≅ t ≫ t') (ε : t' ≫ t ≅ 𝟙 P₂)
    (triT : η.hom ▷ t ≫ (α_ t t' t).hom ≫ t ◁ ε.hom = (λ_ t).hom ≫ (ρ_ t).inv)
    {g : P₂ ⟶ P₀} (M : 𝟙 P₀ ⟶ s ≫ t ≫ g) :
    𝟙 (𝟙 P₀) ⊗≫ u.hom ⊗≫ s ◁ (η.hom ▷ s') ⊗≫ (s ≫ t ≫ t') ◁ (c.inv ▷ s') ⊗≫
      (s ≫ t ≫ t' ≫ s') ◁ (M ▷ (s ≫ s')) ⊗≫ (s ≫ t ≫ t') ◁ (c.hom ▷ (t ≫ g ≫ s ≫ s')) ⊗≫
      (s ≫ t) ◁ (ε.hom ▷ (g ≫ s ≫ s')) ⊗≫ (s ≫ t ≫ g) ◁ u.inv ⊗≫ 𝟙 (s ≫ t ≫ g) = M := by
  have triL' := left_triangle_comp_of_explicit u c triL
  have triR' := right_triangle_comp_of_explicit u c triR
  have triT' := left_triangle_comp_of_explicit η ε triT
  have e1 : (c.inv ▷ s' ⊗≫ s' ◁ u.inv) ≫ (s' ◁ u.hom ⊗≫ c.hom ▷ s') = 𝟙 _ := by
    simp only [bicategoricalComp, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
      Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerRightIso_hom,
      Bicategory.id_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_inv_hom_assoc,
      Iso.hom_inv_id_assoc, inv_hom_whiskerRight]
  have triR'' : c.inv ▷ s' ⊗≫ s' ◁ u.inv = (λ_ s').hom ≫ (ρ_ s').inv := by
    calc _ = (c.inv ▷ s' ⊗≫ s' ◁ u.inv) ≫ ((s' ◁ u.hom ⊗≫ c.hom ▷ s') ≫ ((λ_ s').hom ≫ (ρ_ s').inv)) := by
          rw [triR']; simp
      _ = _ := by rw [← Category.assoc, e1, Category.id_comp]
  calc _ = 𝟙 (𝟙 P₀) ⊗≫ u.hom ⊗≫ s ◁ (η.hom ▷ s') ⊗≫ (s ≫ t ≫ t') ◁ (c.inv ▷ s') ⊗≫
        (s ≫ t ≫ t' ≫ s') ◁ (M ▷ (s ≫ s')) ⊗≫ (s ≫ t ≫ t') ◁ (c.hom ▷ (t ≫ g ≫ s ≫ s')) ⊗≫
        (s ≫ t) ◁ (ε.hom ▷ (g ≫ s ≫ s') ≫ 𝟙 P₂ ◁ (g ◁ u.inv)) ⊗≫ 𝟙 (s ≫ t ≫ g) := by
        bicategory
    _ = 𝟙 (𝟙 P₀) ⊗≫ u.hom ⊗≫ s ◁ (η.hom ▷ s') ⊗≫ (s ≫ t ≫ t') ◁ (c.inv ▷ s') ⊗≫
        (s ≫ t ≫ t' ≫ s') ◁ (M ▷ (s ≫ s')) ⊗≫ (s ≫ t ≫ t') ◁ (c.hom ▷ (t ≫ g ≫ s ≫ s')) ⊗≫
        (s ≫ t) ◁ ((t' ≫ t) ◁ (g ◁ u.inv) ≫ ε.hom ▷ (g ≫ 𝟙 P₀)) ⊗≫ 𝟙 (s ≫ t ≫ g) := by
        rw [← whisker_exchange]
    _ = 𝟙 (𝟙 P₀) ⊗≫ u.hom ⊗≫ s ◁ (η.hom ▷ s') ⊗≫ (s ≫ t ≫ t') ◁ (c.inv ▷ s') ⊗≫
        (s ≫ t ≫ t' ≫ s') ◁ (M ▷ (s ≫ s')) ⊗≫
        (s ≫ t ≫ t') ◁ (c.hom ▷ ((t ≫ g) ≫ s ≫ s') ≫ 𝟙 P₁ ◁ ((t ≫ g) ◁ u.inv)) ⊗≫
        (s ≫ t) ◁ (ε.hom ▷ (g ≫ 𝟙 P₀)) ⊗≫ 𝟙 (s ≫ t ≫ g) := by
        bicategory
    _ = 𝟙 (𝟙 P₀) ⊗≫ u.hom ⊗≫ s ◁ (η.hom ▷ s') ⊗≫ (s ≫ t ≫ t') ◁ (c.inv ▷ s') ⊗≫
        (s ≫ t ≫ t' ≫ s') ◁ (M ▷ (s ≫ s')) ⊗≫
        (s ≫ t ≫ t') ◁ ((s' ≫ s) ◁ ((t ≫ g) ◁ u.inv) ≫ c.hom ▷ ((t ≫ g) ≫ 𝟙 P₀)) ⊗≫
        (s ≫ t) ◁ (ε.hom ▷ (g ≫ 𝟙 P₀)) ⊗≫ 𝟙 (s ≫ t ≫ g) := by
        rw [← whisker_exchange]
    _ = 𝟙 (𝟙 P₀) ⊗≫ u.hom ⊗≫ s ◁ (η.hom ▷ s') ⊗≫ (s ≫ t ≫ t') ◁ (c.inv ▷ s') ⊗≫
        (s ≫ t ≫ t' ≫ s') ◁ (M ▷ (s ≫ s') ≫ (s ≫ t ≫ g) ◁ u.inv) ⊗≫
        (s ≫ t ≫ t') ◁ (c.hom ▷ ((t ≫ g) ≫ 𝟙 P₀)) ⊗≫
        (s ≫ t) ◁ (ε.hom ▷ (g ≫ 𝟙 P₀)) ⊗≫ 𝟙 (s ≫ t ≫ g) := by
        bicategory
    _ = 𝟙 (𝟙 P₀) ⊗≫ u.hom ⊗≫ s ◁ (η.hom ▷ s') ⊗≫ (s ≫ t ≫ t') ◁ (c.inv ▷ s') ⊗≫
        (s ≫ t ≫ t' ≫ s') ◁ (𝟙 P₀ ◁ u.inv ≫ M ▷ 𝟙 P₀) ⊗≫
        (s ≫ t ≫ t') ◁ (c.hom ▷ ((t ≫ g) ≫ 𝟙 P₀)) ⊗≫
        (s ≫ t) ◁ (ε.hom ▷ (g ≫ 𝟙 P₀)) ⊗≫ 𝟙 (s ≫ t ≫ g) := by
        rw [← whisker_exchange]
    _ = 𝟙 (𝟙 P₀) ⊗≫ u.hom ⊗≫ s ◁ (η.hom ▷ s') ⊗≫ (s ≫ t ≫ t') ◁ (c.inv ▷ s' ⊗≫ s' ◁ u.inv) ⊗≫
        (s ≫ t ≫ t' ≫ s') ◁ M ⊗≫ (s ≫ t ≫ t') ◁ (c.hom ▷ (t ≫ g)) ⊗≫
        (s ≫ t) ◁ (ε.hom ▷ g) ⊗≫ 𝟙 (s ≫ t ≫ g) := by
        bicategory
    _ = 𝟙 (𝟙 P₀) ⊗≫ u.hom ⊗≫ s ◁ (η.hom ▷ (s' ≫ 𝟙 P₀) ≫ (t ≫ t') ◁ (s' ◁ M)) ⊗≫
        (s ≫ t ≫ t') ◁ (c.hom ▷ (t ≫ g)) ⊗≫ (s ≫ t) ◁ (ε.hom ▷ g) ⊗≫ 𝟙 (s ≫ t ≫ g) := by
        rw [triR'']; bicategory
    _ = 𝟙 (𝟙 P₀) ⊗≫ u.hom ⊗≫ s ◁ (𝟙 P₁ ◁ (s' ◁ M) ≫ η.hom ▷ (s' ≫ s ≫ t ≫ g)) ⊗≫
        (s ≫ t ≫ t') ◁ (c.hom ▷ (t ≫ g)) ⊗≫ (s ≫ t) ◁ (ε.hom ▷ g) ⊗≫ 𝟙 (s ≫ t ≫ g) := by
        rw [← whisker_exchange]
    _ = 𝟙 (𝟙 P₀) ⊗≫ u.hom ⊗≫ (s ≫ s') ◁ M ⊗≫
        s ◁ (η.hom ▷ ((s' ≫ s) ≫ t ≫ g) ≫ (t ≫ t') ◁ (c.hom ▷ (t ≫ g))) ⊗≫
        (s ≫ t) ◁ (ε.hom ▷ g) ⊗≫ 𝟙 (s ≫ t ≫ g) := by
        bicategory
    _ = 𝟙 (𝟙 P₀) ⊗≫ u.hom ⊗≫ (s ≫ s') ◁ M ⊗≫
        s ◁ (𝟙 P₁ ◁ (c.hom ▷ (t ≫ g)) ≫ η.hom ▷ (𝟙 P₁ ≫ t ≫ g)) ⊗≫
        (s ≫ t) ◁ (ε.hom ▷ g) ⊗≫ 𝟙 (s ≫ t ≫ g) := by
        rw [← whisker_exchange]
    _ = 𝟙 (𝟙 P₀) ⊗≫ u.hom ⊗≫ (s ≫ s') ◁ M ⊗≫ s ◁ (c.hom ▷ (t ≫ g)) ⊗≫
        s ◁ ((η.hom ▷ t ⊗≫ t ◁ ε.hom) ▷ g) ⊗≫ 𝟙 (s ≫ t ≫ g) := by
        bicategory
    _ = 𝟙 (𝟙 P₀) ⊗≫ (u.hom ▷ 𝟙 P₀ ≫ (s ≫ s') ◁ M) ⊗≫ s ◁ (c.hom ▷ (t ≫ g)) ⊗≫ 𝟙 (s ≫ t ≫ g) := by
        rw [triT']; bicategory
    _ = 𝟙 (𝟙 P₀) ⊗≫ (𝟙 P₀ ◁ M ≫ u.hom ▷ (s ≫ t ≫ g)) ⊗≫ s ◁ (c.hom ▷ (t ≫ g)) ⊗≫ 𝟙 (s ≫ t ≫ g) := by
        rw [← whisker_exchange]
    _ = 𝟙 (𝟙 P₀) ⊗≫ M ⊗≫ (u.hom ▷ s ⊗≫ s ◁ c.hom) ▷ (t ≫ g) ⊗≫ 𝟙 (s ≫ t ≫ g) := by
        bicategory
    _ = M := by rw [triL']; bicategory


/-- **Unit then counit around a whiskered middle**: for an adjoint equivalence `s ⊣ s'` (unit `u`, counit `c`, left
triangle) and `N : D ⟶ s ⊙ R`, inserting `s ⊙ s'` before `D`, applying `N` under it and cancelling `s' ⊙ s` with `c` is `N`
(one interchange and the triangle). -/
private theorem stA_unit_counit_cancel {P₀ P₁ Q : C} {s : P₀ ⟶ P₁} {s' : P₁ ⟶ P₀} (u : 𝟙 P₀ ≅ s ≫ s') (c : s' ≫ s ≅ 𝟙 P₁)
    (triL : u.hom ▷ s ≫ (α_ s s' s).hom ≫ s ◁ c.hom = (λ_ s).hom ≫ (ρ_ s).inv)
    {D : P₀ ⟶ Q} {R : P₁ ⟶ Q} (N : D ⟶ s ≫ R) :
    u.hom ▷ D ≫ (α_ s s' D).hom ≫ s ◁ (s' ◁ N) ≫ s ◁ (α_ s' s R).inv ≫ s ◁ (c.hom ▷ R) ≫ s ◁ (λ_ R).hom =
      (λ_ D).hom ≫ N := by
  have triL' := left_triangle_comp_of_explicit u c triL
  calc _ = 𝟙 _ ⊗≫ (u.hom ▷ D ≫ (s ≫ s') ◁ N) ⊗≫ s ◁ (c.hom ▷ R) ⊗≫ 𝟙 (s ≫ R) := by bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 P₀ ◁ N ≫ u.hom ▷ (s ≫ R)) ⊗≫ s ◁ (c.hom ▷ R) ⊗≫ 𝟙 (s ≫ R) := by rw [← whisker_exchange]
    _ = (λ_ D).hom ≫ (N ⊗≫ (u.hom ▷ s ⊗≫ s ◁ c.hom) ▷ R ⊗≫ 𝟙 (s ≫ R)) := by bicategory
    _ = _ := by rw [triL']; bicategory

end Zigzag

section Demates2

variable (X Y Z W : B)

/-- **`st_pent` de-mated through the unit of its two mated letters**: `η_{Pw} ≫ Pw ◁ st_pent = η_G ≫ π⁻¹ ▷ G'`. -/
private theorem stA_st_pent_demate :
    (compUnit₂ (whiskerRightEquivUnit (assocUnit X Y Z) W) (assocUnit X (Y ⊗ Z) W)).hom ≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁ (st_pent X Y Z W).hom =
      𝟙 _ ⊗≫ (compUnit₂ (assocUnit (X ⊗ Y) Z W) (assocUnit X Y (Z ⊗ W))).hom ⊗≫
        (pentagonator X Y Z W).inv ▷ (assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W) ⊗≫ 𝟙 _ := by
  have triL := whiskerRightEquiv_left_triangle (assocUnit X Y Z) (assocCounit X Y Z)
    ((assocEquiv B).app (X, Y, Z)).adj.left_triangle_explicit W
  have triR : (assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivUnit (assocUnit X Y Z) W).hom ≫ (α_ _ _ _).inv ≫
      (whiskerRightEquivCounit (assocCounit X Y Z) W).hom ▷ (assocInv X Y Z ⊗ₘ 𝟙 W) =
      (ρ_ _).hom ≫ (λ_ _).inv :=
    (adjOfTriangle _ _ triL).right_triangle_explicit
  have key := stA_zigzag (whiskerRightEquivUnit (assocUnit X Y Z) W) (whiskerRightEquivCounit (assocCounit X Y Z) W)
    triL triR (assocUnit X (Y ⊗ Z) W) (assocCounit X (Y ⊗ Z) W)
    ((assocEquiv B).app (X, Y ⊗ Z, W)).adj.left_triangle_explicit
    (M := 𝟙 (𝟙 (((X ⊗ Y) ⊗ Z) ⊗ W)) ⊗≫ (compUnit₂ (assocUnit (X ⊗ Y) Z W) (assocUnit X Y (Z ⊗ W))).hom ⊗≫
      (pentagonator X Y Z W).inv ▷ (assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W) ⊗≫
      𝟙 ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W))))
  calc _ = (𝟙 (𝟙 (((X ⊗ Y) ⊗ Z) ⊗ W)) ⊗≫ (compUnit₂ (assocUnit (X ⊗ Y) Z W) (assocUnit X Y (Z ⊗ W))).hom ⊗≫
      (pentagonator X Y Z W).inv ▷ (assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W) ⊗≫
      𝟙 ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫
        ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W)))) ≫ (α_ _ _ _).inv := by
        rw [← key]
        simp only [st_pent, pentMate₃, pentMate₁, compUnit₂, assocUnitWhisk, whiskerRightEquivUnit,
          whiskerRightEquivCounit, trWhisk, bicategoricalIsoComp, bicategoricalComp,
          BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
          BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
          Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom,
          whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom,
          PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight,
          Category.id_comp, Category.comp_id]
        bicategory
    _ = _ := by
        simp only [bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
          BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
          Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
          whiskerLeft_comp, Category.id_comp, Category.comp_id]

end Demates2


section Master

variable (y₁ y₂ r Y T : B)

set_option hygiene false in
local notation "stA_X₀" => ((srcNestInv y₁ y₂ r Y ⊗ₘ 𝟙 T) ≫ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T))
set_option hygiene false in
local notation "stA_F₁" => (((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ≫ (assoc y₁ (y₂ ⊗ r) Y ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r Y))) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "stA_Ψ" => (assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T)))
set_option hygiene false in
local notation "stA_Q'" => (assocInv y₁ y₂ (r ⊗ (Y ⊗ T)) ≫ assocInv (y₁ ⊗ y₂) r (Y ⊗ T) ≫ assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)
set_option hygiene false in
local notation "stA_ηQ" => (compUnit₂ (assocUnit ((y₁ ⊗ y₂) ⊗ r) Y T)
  (compUnit₂ (assocUnit (y₁ ⊗ y₂) r (Y ⊗ T)) (assocUnit y₁ y₂ (r ⊗ (Y ⊗ T)))))
set_option hygiene false in
local notation "stA_split" => ((tensorRightComp (assoc y₁ y₂ r ⊗ₘ 𝟙 Y) (assoc y₁ (y₂ ⊗ r) Y ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r Y)) T).symm ≪≫
  whiskerLeftIso ((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)
    (tensorRightComp (assoc y₁ (y₂ ⊗ r) Y) (𝟙 y₁ ⊗ₘ assoc y₂ r Y) T).symm)


set_option hygiene false in
local notation "stA_G₁" => ((assoc (y₁ ⊗ y₂) r Y ≫ assoc y₁ y₂ (r ⊗ Y)) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "stA_G₁'" => ((assocInv y₁ y₂ (r ⊗ Y) ≫ assocInv (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "stA_ηG₁" => (compUnit₂ (assocUnit (y₁ ⊗ y₂) r Y) (assocUnit y₁ y₂ (r ⊗ Y)))

/-- The tail of `st_A`'s left side after the first pentagon: from `(a•_{y₁,y₂,r⊗Y} ⊙ a•_{yy,r,Y}) ⊗ U_T` to `Ψ ⊙ Q'`. -/
private noncomputable def stA_Ltail : stA_G₁' ≅ stA_Ψ ≫ stA_Q' :=
  (tensorRightComp (assocInv y₁ y₂ (r ⊗ Y)) (assocInv (y₁ ⊗ y₂) r Y) T).symm ≪⊗≫
    whiskerRightIso ((λ_ (assocInv y₁ y₂ (r ⊗ Y) ⊗ₘ 𝟙 T)).symm ≪≫
        whiskerRightIso (assocUnit y₁ (y₂ ⊗ (r ⊗ Y)) T) (assocInv y₁ y₂ (r ⊗ Y) ⊗ₘ 𝟙 T) ≪⊗≫
        whiskerLeftIso (assoc y₁ (y₂ ⊗ (r ⊗ Y)) T)
          (whiskerRightIso (whiskerLeftEquivUnit y₁ (assocUnit y₂ (r ⊗ Y) T))
            (assocInv y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (assocInv y₁ y₂ (r ⊗ Y) ⊗ₘ 𝟙 T))) ≪⊗≫
        whiskerLeftIso (assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T)) (pentRev y₁ y₂ (r ⊗ Y) T))
      (assocInv (y₁ ⊗ y₂) r Y ⊗ₘ 𝟙 T) ≪⊗≫
    whiskerLeftIso ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T)) ≫ assocInv y₁ y₂ ((r ⊗ Y) ⊗ T))
      (st_pent (y₁ ⊗ y₂) r Y T) ≪⊗≫
    whiskerLeftIso (assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T))
      (whiskerRightIso
        (whiskerLeftIso (assocInv y₁ y₂ ((r ⊗ Y) ⊗ T)) (tensorIdLeft y₁ y₂ (assoc r Y T)).symm ≪≫
          (assocInvNat (𝟙 y₁) (𝟙 y₂) (assoc r Y T)).symm)
        (assocInv (y₁ ⊗ y₂) r (Y ⊗ T) ≫ assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ≪⊗≫
    Iso.refl _

/-- The left side of `st_A` is the first pentagon followed by the tail. -/
private theorem stA_L_split :
    (Iso.refl ((srcNestInv y₁ y₂ r Y ⊗ₘ 𝟙 T) ≫ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≪⊗≫
      (tensorRightComp (srcNestInv y₁ y₂ r Y) (assocInv y₁ y₂ r ⊗ₘ 𝟙 Y) T ≪≫
        trWhisk (α_ (𝟙 y₁ ⊗ₘ assocInv y₂ r Y) (assocInv y₁ (y₂ ⊗ r) Y) (assocInv y₁ y₂ r ⊗ₘ 𝟙 Y)) T ≪≫
        trWhisk (pentRev y₁ y₂ r Y) T ≪≫
        (tensorRightComp (assocInv y₁ y₂ (r ⊗ Y)) (assocInv (y₁ ⊗ y₂) r Y) T).symm) ≪⊗≫
      whiskerRightIso ((λ_ (assocInv y₁ y₂ (r ⊗ Y) ⊗ₘ 𝟙 T)).symm ≪≫
          whiskerRightIso (assocUnit y₁ (y₂ ⊗ (r ⊗ Y)) T) (assocInv y₁ y₂ (r ⊗ Y) ⊗ₘ 𝟙 T) ≪⊗≫
          whiskerLeftIso (assoc y₁ (y₂ ⊗ (r ⊗ Y)) T)
            (whiskerRightIso (whiskerLeftEquivUnit y₁ (assocUnit y₂ (r ⊗ Y) T))
              (assocInv y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (assocInv y₁ y₂ (r ⊗ Y) ⊗ₘ 𝟙 T))) ≪⊗≫
          whiskerLeftIso (assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T)) (pentRev y₁ y₂ (r ⊗ Y) T))
        (assocInv (y₁ ⊗ y₂) r Y ⊗ₘ 𝟙 T) ≪⊗≫
      whiskerLeftIso ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T)) ≫ assocInv y₁ y₂ ((r ⊗ Y) ⊗ T))
        (st_pent (y₁ ⊗ y₂) r Y T) ≪⊗≫
      whiskerLeftIso (assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T))
        (whiskerRightIso
          (whiskerLeftIso (assocInv y₁ y₂ ((r ⊗ Y) ⊗ T)) (tensorIdLeft y₁ y₂ (assoc r Y T)).symm ≪≫
            (assocInvNat (𝟙 y₁) (𝟙 y₂) (assoc r Y T)).symm)
          (assocInv (y₁ ⊗ y₂) r (Y ⊗ T) ≫ assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ≪⊗≫
      Iso.refl ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T))) ≫
        assocInv y₁ y₂ (r ⊗ (Y ⊗ T)) ≫ assocInv (y₁ ⊗ y₂) r (Y ⊗ T) ≫ assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)).hom =
      (tensorRightComp (srcNestInv y₁ y₂ r Y) (assocInv y₁ y₂ r ⊗ₘ 𝟙 Y) T).hom ≫
        ((trWhisk (α_ (𝟙 y₁ ⊗ₘ assocInv y₂ r Y) (assocInv y₁ (y₂ ⊗ r) Y) (assocInv y₁ y₂ r ⊗ₘ 𝟙 Y)) T).hom ≫
          (trWhisk (pentRev y₁ y₂ r Y) T).hom) ≫ (stA_Ltail y₁ y₂ r Y T).hom := by
  simp only [stA_Ltail, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    whiskerLeft_comp, comp_whiskerRight, Category.id_comp, Category.comp_id]
  bicategory

/-- Stage 1: the first pentagon de-mated, its `π⁻¹ ⊗ U_T` moved to the end. -/
private theorem stA_L1 :
    (whiskerRightEquivUnit (stA_ηF y₁ y₂ r Y) T).hom ≫
      stA_F₁ ◁ ((tensorRightComp (srcNestInv y₁ y₂ r Y) (assocInv y₁ y₂ r ⊗ₘ 𝟙 Y) T).inv ≫ (Iso.refl ((srcNestInv y₁ y₂ r Y ⊗ₘ 𝟙 T) ≫ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≪⊗≫
      (tensorRightComp (srcNestInv y₁ y₂ r Y) (assocInv y₁ y₂ r ⊗ₘ 𝟙 Y) T ≪≫
        trWhisk (α_ (𝟙 y₁ ⊗ₘ assocInv y₂ r Y) (assocInv y₁ (y₂ ⊗ r) Y) (assocInv y₁ y₂ r ⊗ₘ 𝟙 Y)) T ≪≫
        trWhisk (pentRev y₁ y₂ r Y) T ≪≫
        (tensorRightComp (assocInv y₁ y₂ (r ⊗ Y)) (assocInv (y₁ ⊗ y₂) r Y) T).symm) ≪⊗≫
      whiskerRightIso ((λ_ (assocInv y₁ y₂ (r ⊗ Y) ⊗ₘ 𝟙 T)).symm ≪≫
          whiskerRightIso (assocUnit y₁ (y₂ ⊗ (r ⊗ Y)) T) (assocInv y₁ y₂ (r ⊗ Y) ⊗ₘ 𝟙 T) ≪⊗≫
          whiskerLeftIso (assoc y₁ (y₂ ⊗ (r ⊗ Y)) T)
            (whiskerRightIso (whiskerLeftEquivUnit y₁ (assocUnit y₂ (r ⊗ Y) T))
              (assocInv y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (assocInv y₁ y₂ (r ⊗ Y) ⊗ₘ 𝟙 T))) ≪⊗≫
          whiskerLeftIso (assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T)) (pentRev y₁ y₂ (r ⊗ Y) T))
        (assocInv (y₁ ⊗ y₂) r Y ⊗ₘ 𝟙 T) ≪⊗≫
      whiskerLeftIso ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T)) ≫ assocInv y₁ y₂ ((r ⊗ Y) ⊗ T))
        (st_pent (y₁ ⊗ y₂) r Y T) ≪⊗≫
      whiskerLeftIso (assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T))
        (whiskerRightIso
          (whiskerLeftIso (assocInv y₁ y₂ ((r ⊗ Y) ⊗ T)) (tensorIdLeft y₁ y₂ (assoc r Y T)).symm ≪≫
            (assocInvNat (𝟙 y₁) (𝟙 y₂) (assoc r Y T)).symm)
          (assocInv (y₁ ⊗ y₂) r (Y ⊗ T) ≫ assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ≪⊗≫
      Iso.refl ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T))) ≫
        assocInv y₁ y₂ (r ⊗ (Y ⊗ T)) ≫ assocInv (y₁ ⊗ y₂) r (Y ⊗ T) ≫ assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)).hom) =
    (whiskerRightEquivUnit stA_ηG₁ T).hom ≫ stA_G₁ ◁ (stA_Ltail y₁ y₂ r Y T).hom ≫
      (trWhisk (pentagonator y₁ y₂ r Y).symm T).hom ▷ (stA_Ψ ≫ stA_Q') := by
  rw [stA_L_split, Iso.inv_hom_id_assoc, whiskerLeft_comp, ← Category.assoc,
    stA_pentRev_trWhisk_demate y₁ y₂ r Y T, Category.assoc, whisker_exchange]


/-- The tail of `st_A`'s left side after the first pentagon and the tensorator. -/
private noncomputable def stA_Ltail₂ : (assocInv y₁ y₂ (r ⊗ Y) ⊗ₘ 𝟙 T) ≫ (assocInv (y₁ ⊗ y₂) r Y ⊗ₘ 𝟙 T) ≅ stA_Ψ ≫ stA_Q' :=
  whiskerRightIso ((λ_ (assocInv y₁ y₂ (r ⊗ Y) ⊗ₘ 𝟙 T)).symm ≪≫
        whiskerRightIso (assocUnit y₁ (y₂ ⊗ (r ⊗ Y)) T) (assocInv y₁ y₂ (r ⊗ Y) ⊗ₘ 𝟙 T) ≪⊗≫
        whiskerLeftIso (assoc y₁ (y₂ ⊗ (r ⊗ Y)) T)
          (whiskerRightIso (whiskerLeftEquivUnit y₁ (assocUnit y₂ (r ⊗ Y) T))
            (assocInv y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (assocInv y₁ y₂ (r ⊗ Y) ⊗ₘ 𝟙 T))) ≪⊗≫
        whiskerLeftIso (assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T)) (pentRev y₁ y₂ (r ⊗ Y) T))
      (assocInv (y₁ ⊗ y₂) r Y ⊗ₘ 𝟙 T) ≪⊗≫
    whiskerLeftIso ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T)) ≫ assocInv y₁ y₂ ((r ⊗ Y) ⊗ T))
      (st_pent (y₁ ⊗ y₂) r Y T) ≪⊗≫
    whiskerLeftIso (assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T))
      (whiskerRightIso
        (whiskerLeftIso (assocInv y₁ y₂ ((r ⊗ Y) ⊗ T)) (tensorIdLeft y₁ y₂ (assoc r Y T)).symm ≪≫
          (assocInvNat (𝟙 y₁) (𝟙 y₂) (assoc r Y T)).symm)
        (assocInv (y₁ ⊗ y₂) r (Y ⊗ T) ≫ assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ≪⊗≫
    Iso.refl _

private theorem stA_Ltail_eq :
    (stA_Ltail y₁ y₂ r Y T).hom =
      (tensorRightComp (assocInv y₁ y₂ (r ⊗ Y)) (assocInv (y₁ ⊗ y₂) r Y) T).inv ≫ (stA_Ltail₂ y₁ y₂ r Y T).hom := by
  simp only [stA_Ltail, stA_Ltail₂, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    whiskerLeft_comp, comp_whiskerRight, Category.comp_id]
  bicategory

/-- Stage 2: the whiskered unit split into the two whiskered units, the tensorator moved to the end. -/
private theorem stA_L2 :
    (whiskerRightEquivUnit stA_ηG₁ T).hom ≫ stA_G₁ ◁ (stA_Ltail y₁ y₂ r Y T).hom ≫
      (trWhisk (pentagonator y₁ y₂ r Y).symm T).hom ▷ (stA_Ψ ≫ stA_Q') =
    (compUnit₂ (whiskerRightEquivUnit (assocUnit (y₁ ⊗ y₂) r Y) T)
        (whiskerRightEquivUnit (assocUnit y₁ y₂ (r ⊗ Y)) T)).hom ≫
      ((assoc (y₁ ⊗ y₂) r Y ⊗ₘ 𝟙 T) ≫ (assoc y₁ y₂ (r ⊗ Y) ⊗ₘ 𝟙 T)) ◁ (stA_Ltail₂ y₁ y₂ r Y T).hom ≫
      (tensorRightComp (assoc (y₁ ⊗ y₂) r Y) (assoc y₁ y₂ (r ⊗ Y)) T).hom ▷ (stA_Ψ ≫ stA_Q') ≫
      (trWhisk (pentagonator y₁ y₂ r Y).symm T).hom ▷ (stA_Ψ ≫ stA_Q') := by
  rw [stA_wREU_compUnit₂, stA_Ltail_eq]
  simp only [Category.assoc, whiskerLeft_comp]
  rw [whisker_exchange_assoc, whiskerLeft_hom_inv_assoc, whisker_exchange_assoc]

/-- **The mate of an associahedron side**: the unit of the target word, the side backwards, the tensorators of the source. -/
private noncomputable def stA_common
    (Θ : ((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc y₁ (y₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ ((𝟙 y₁ ⊗ₘ assoc y₂ r Y) ⊗ₘ 𝟙 T) ≫
        assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T)) ≅
      assoc ((y₁ ⊗ y₂) ⊗ r) Y T ≫ assoc (y₁ ⊗ y₂) r (Y ⊗ T) ≫ assoc y₁ y₂ (r ⊗ (Y ⊗ T))) :
    𝟙 ((((y₁ ⊗ y₂) ⊗ r) ⊗ Y) ⊗ T) ⟶ stA_F₁ ≫ (stA_Ψ ≫ stA_Q') :=
  𝟙 _ ⊗≫ (stA_ηQ).hom ⊗≫ Θ.inv ▷ stA_Q' ⊗≫ (stA_split).inv ▷ (stA_Ψ ≫ stA_Q') ⊗≫ 𝟙 _


/-- The first block of the tail of `st_A`'s left side: `a•_{y₁,y₂,r⊗Y} ⊗ U_T` opened along `Ψ₁`, `Ψ₂` and the second
inverse pentagon. -/
private noncomputable def stA_K : ((assocInv y₁ y₂ (r ⊗ Y)) ⊗ₘ 𝟙 T) ≅ ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T)) ≫ ((assocInv y₁ y₂ ((r ⊗ Y) ⊗ T)) ≫ (assocInv (y₁ ⊗ y₂) (r ⊗ Y) T)) :=
  (λ_ ((assocInv y₁ y₂ (r ⊗ Y)) ⊗ₘ 𝟙 T)).symm ≪≫ whiskerRightIso (assocUnit y₁ (y₂ ⊗ (r ⊗ Y)) T) ((assocInv y₁ y₂ (r ⊗ Y)) ⊗ₘ 𝟙 T) ≪⊗≫
    whiskerLeftIso (assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) (whiskerRightIso (whiskerLeftEquivUnit y₁ (assocUnit y₂ (r ⊗ Y) T)) ((assocInv y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ ((assocInv y₁ y₂ (r ⊗ Y)) ⊗ₘ 𝟙 T))) ≪⊗≫
    whiskerLeftIso ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T)) (pentRev y₁ y₂ (r ⊗ Y) T)

/-- The rest of the tail: `st_pent` and the `a•`-naturality at `(U, U, a)`. -/
private noncomputable def stA_Ltail₃ : ((assocInv y₁ y₂ ((r ⊗ Y) ⊗ T)) ≫ (assocInv (y₁ ⊗ y₂) (r ⊗ Y) T)) ≫ ((assocInv (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T) ≅ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T)) ≫ ((assocInv y₁ y₂ (r ⊗ (Y ⊗ T))) ≫ (assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) :=
  α_ _ _ _ ≪≫ whiskerLeftIso (assocInv y₁ y₂ ((r ⊗ Y) ⊗ T)) (st_pent (y₁ ⊗ y₂) r Y T) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (whiskerLeftIso (assocInv y₁ y₂ ((r ⊗ Y) ⊗ T)) (tensorIdLeft y₁ y₂ (assoc r Y T)).symm ≪≫ (assocInvNat (𝟙 y₁) (𝟙 y₂) (assoc r Y T)).symm) ((assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ≪≫ α_ _ _ _

private theorem stA_Ltail₂_eq :
    (stA_Ltail₂ y₁ y₂ r Y T).hom =
      (stA_K y₁ y₂ r Y T).hom ▷ ((assocInv (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T) ⊗≫ ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T)) ◁ (stA_Ltail₃ y₁ y₂ r Y T).hom ⊗≫ 𝟙 (((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T))) ≫ ((assocInv y₁ y₂ (r ⊗ (Y ⊗ T))) ≫ (assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) := by
  simp only [stA_Ltail₂, stA_K, stA_Ltail₃, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight, Category.comp_id]
  bicategory

/-- The first block de-mated through the whiskered unit of `a_{y₁,y₂,r⊗Y}` (`stA_pentRev_demate` at `(y₁, y₂, r ⊗ Y, T)`). -/
private theorem stA_K_demate :
    (whiskerRightEquivUnit (assocUnit y₁ y₂ (r ⊗ Y)) T).hom ≫ ((assoc y₁ y₂ (r ⊗ Y)) ⊗ₘ 𝟙 T) ◁ (stA_K y₁ y₂ r Y T).hom ≫ (α_ ((assoc y₁ y₂ (r ⊗ Y)) ⊗ₘ 𝟙 T) ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T)) ((assocInv y₁ y₂ ((r ⊗ Y) ⊗ T)) ≫ (assocInv (y₁ ⊗ y₂) (r ⊗ Y) T))).inv =
      (compUnit₂ (assocUnit (y₁ ⊗ y₂) (r ⊗ Y) T) (assocUnit y₁ y₂ ((r ⊗ Y) ⊗ T))).hom ≫ (pentagonator y₁ y₂ (r ⊗ Y) T).inv ▷ ((assocInv y₁ y₂ ((r ⊗ Y) ⊗ T)) ≫ (assocInv (y₁ ⊗ y₂) (r ⊗ Y) T)) := by
  rw [← stA_pentRev_demate y₁ y₂ (r ⊗ Y) T]
  simp only [stA_K, stA_ηF, compUnit₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- The unit of `a_{y₁,y₂,(r⊗Y)⊗T}` carried through `st_pent` and `tensorIdLeft⁻¹` and de-mated against the
`a•`-naturality (`stA_aIN_demate` at `(U, U, a_{r,Y,T})`). -/
private theorem stA_tail3_demate :
    (assocUnit y₁ y₂ ((r ⊗ Y) ⊗ T)).hom ▷ ((assocInv (y₁ ⊗ y₂) (r ⊗ Y) T) ≫ ((assocInv (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T)) ⊗≫ ((assoc y₁ y₂ ((r ⊗ Y) ⊗ T)) ≫ (assocInv y₁ y₂ ((r ⊗ Y) ⊗ T))) ◁ (st_pent (y₁ ⊗ y₂) r Y T).hom ⊗≫
      (assoc y₁ y₂ ((r ⊗ Y) ⊗ T)) ◁ (((assocInv y₁ y₂ ((r ⊗ Y) ⊗ T)) ◁ (tensorIdLeft y₁ y₂ (assoc r Y T)).inv ≫ (assocInvNat (𝟙 y₁) (𝟙 y₂) (assoc r Y T)).inv) ▷ ((assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ⊗≫ 𝟙 ((assoc y₁ y₂ ((r ⊗ Y) ⊗ T)) ≫ (((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T)) ≫ (assocInv y₁ y₂ (r ⊗ (Y ⊗ T)))) ≫ ((assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)))) =
    𝟙 (𝟙 ((y₁ ⊗ y₂) ⊗ ((r ⊗ Y) ⊗ T)) ≫ ((assocInv (y₁ ⊗ y₂) (r ⊗ Y) T) ≫ ((assocInv (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T))) ⊗≫ (st_pent (y₁ ⊗ y₂) r Y T).hom ⊗≫ (tensorIdLeft y₁ y₂ (assoc r Y T)).inv ▷ ((assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ⊗≫
      ((𝟙 y₁ ⊗ₘ 𝟙 y₂) ⊗ₘ assoc r Y T) ◁ ((assocUnit y₁ y₂ (r ⊗ (Y ⊗ T))).hom ▷ ((assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ⊗≫ (assocNat (𝟙 y₁) (𝟙 y₂) (assoc r Y T)).hom ▷ ((assocInv y₁ y₂ (r ⊗ (Y ⊗ T))) ≫ (assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ⊗≫ 𝟙 ((assoc y₁ y₂ ((r ⊗ Y) ⊗ T)) ≫ (((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T)) ≫ (assocInv y₁ y₂ (r ⊗ (Y ⊗ T)))) ≫ ((assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)))) := by
  calc _ = 𝟙 _ ⊗≫ ((assocUnit y₁ y₂ ((r ⊗ Y) ⊗ T)).hom ▷ ((assocInv (y₁ ⊗ y₂) (r ⊗ Y) T) ≫ ((assocInv (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T)) ≫ ((assoc y₁ y₂ ((r ⊗ Y) ⊗ T)) ≫ (assocInv y₁ y₂ ((r ⊗ Y) ⊗ T))) ◁ (st_pent (y₁ ⊗ y₂) r Y T).hom) ⊗≫
          (assoc y₁ y₂ ((r ⊗ Y) ⊗ T)) ◁ ((assocInv y₁ y₂ ((r ⊗ Y) ⊗ T)) ◁ ((tensorIdLeft y₁ y₂ (assoc r Y T)).inv ▷ ((assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)))) ⊗≫ (assoc y₁ y₂ ((r ⊗ Y) ⊗ T)) ◁ ((assocInvNat (𝟙 y₁) (𝟙 y₂) (assoc r Y T)).inv ▷ ((assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ (st_pent (y₁ ⊗ y₂) r Y T).hom ≫ (assocUnit y₁ y₂ ((r ⊗ Y) ⊗ T)).hom ▷ ((𝟙 (y₁ ⊗ y₂) ⊗ₘ assoc r Y T) ≫ (assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ⊗≫
          (assoc y₁ y₂ ((r ⊗ Y) ⊗ T)) ◁ ((assocInv y₁ y₂ ((r ⊗ Y) ⊗ T)) ◁ ((tensorIdLeft y₁ y₂ (assoc r Y T)).inv ▷ ((assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)))) ⊗≫ (assoc y₁ y₂ ((r ⊗ Y) ⊗ T)) ◁ ((assocInvNat (𝟙 y₁) (𝟙 y₂) (assoc r Y T)).inv ▷ ((assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (st_pent (y₁ ⊗ y₂) r Y T).hom ⊗≫ ((assocUnit y₁ y₂ ((r ⊗ Y) ⊗ T)).hom ▷ ((𝟙 (y₁ ⊗ y₂) ⊗ₘ assoc r Y T) ≫ ((assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ≫ ((assoc y₁ y₂ ((r ⊗ Y) ⊗ T)) ≫ (assocInv y₁ y₂ ((r ⊗ Y) ⊗ T))) ◁ ((tensorIdLeft y₁ y₂ (assoc r Y T)).inv ▷ ((assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)))) ⊗≫
          (assoc y₁ y₂ ((r ⊗ Y) ⊗ T)) ◁ ((assocInvNat (𝟙 y₁) (𝟙 y₂) (assoc r Y T)).inv ▷ ((assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (st_pent (y₁ ⊗ y₂) r Y T).hom ⊗≫ (𝟙 _ ◁ ((tensorIdLeft y₁ y₂ (assoc r Y T)).inv ▷ ((assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ≫ (assocUnit y₁ y₂ ((r ⊗ Y) ⊗ T)).hom ▷ (((𝟙 y₁ ⊗ₘ 𝟙 y₂) ⊗ₘ assoc r Y T) ≫ ((assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)))) ⊗≫
          (assoc y₁ y₂ ((r ⊗ Y) ⊗ T)) ◁ ((assocInvNat (𝟙 y₁) (𝟙 y₂) (assoc r Y T)).inv ▷ ((assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (st_pent (y₁ ⊗ y₂) r Y T).hom ⊗≫ (tensorIdLeft y₁ y₂ (assoc r Y T)).inv ▷ ((assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ⊗≫
          ((assocUnit y₁ y₂ ((r ⊗ Y) ⊗ T)).hom ▷ ((𝟙 y₁ ⊗ₘ 𝟙 y₂) ⊗ₘ assoc r Y T) ⊗≫ (assoc y₁ y₂ ((r ⊗ Y) ⊗ T)) ◁ (assocInvNat (𝟙 y₁) (𝟙 y₂) (assoc r Y T)).inv) ▷ ((assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [stA_aIN_demate]
        bicategory

/-- **Stage 3**: the whiskered composite unit and the tail, de-mated down to the three-letter unit `η_Q`, the inverse
pentagons `π₃⁻¹`, `π₂⁻¹` and the `a`-naturality at `(U, U, a)`. -/
private theorem stA_L3 :
    (compUnit₂ (whiskerRightEquivUnit (assocUnit (y₁ ⊗ y₂) r Y) T) (whiskerRightEquivUnit (assocUnit y₁ y₂ (r ⊗ Y)) T)).hom ≫ (((assoc (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T) ≫ ((assoc y₁ y₂ (r ⊗ Y)) ⊗ₘ 𝟙 T)) ◁ (stA_Ltail₂ y₁ y₂ r Y T).hom =
    𝟙 _ ⊗≫ (stA_ηQ).hom ⊗≫ (pentagonator (y₁ ⊗ y₂) r Y T).inv ▷ ((assoc y₁ y₂ (r ⊗ (Y ⊗ T))) ≫ ((assocInv y₁ y₂ (r ⊗ (Y ⊗ T))) ≫ (assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ⊗≫
      (((assoc (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T) ≫ (assoc (y₁ ⊗ y₂) (r ⊗ Y) T)) ◁ (((tensorIdLeft y₁ y₂ (assoc r Y T)).inv ▷ (assoc y₁ y₂ (r ⊗ (Y ⊗ T))) ≫ (assocNat (𝟙 y₁) (𝟙 y₂) (assoc r Y T)).hom) ▷ ((assocInv y₁ y₂ (r ⊗ (Y ⊗ T))) ≫ (assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ⊗≫
      ((assoc (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T) ◁ ((pentagonator y₁ y₂ (r ⊗ Y) T).inv ▷ ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T)) ≫ ((assocInv y₁ y₂ (r ⊗ (Y ⊗ T))) ≫ (assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)))) ⊗≫ 𝟙 ((((assoc (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T) ≫ ((assoc y₁ y₂ (r ⊗ Y)) ⊗ₘ 𝟙 T)) ≫ (((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T))) ≫ ((assocInv y₁ y₂ (r ⊗ (Y ⊗ T))) ≫ (assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)))) := by
  calc _ = 𝟙 _ ⊗≫ (whiskerRightEquivUnit (assocUnit (y₁ ⊗ y₂) r Y) T).hom ⊗≫
          ((assoc (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T) ◁ (((whiskerRightEquivUnit (assocUnit y₁ y₂ (r ⊗ Y)) T).hom ≫ ((assoc y₁ y₂ (r ⊗ Y)) ⊗ₘ 𝟙 T) ◁ (stA_K y₁ y₂ r Y T).hom ≫ (α_ _ _ _).inv) ▷ ((assocInv (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T)) ⊗≫
          (((assoc (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T) ≫ ((assoc y₁ y₂ (r ⊗ Y)) ⊗ₘ 𝟙 T) ≫ ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T))) ◁ (stA_Ltail₃ y₁ y₂ r Y T).hom ⊗≫ 𝟙 _ := by
        rw [stA_Ltail₂_eq]
        simp only [compUnit₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight, Category.id_comp, Category.comp_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (whiskerRightEquivUnit (assocUnit (y₁ ⊗ y₂) r Y) T).hom ⊗≫
          ((assoc (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T) ◁ (((compUnit₂ (assocUnit (y₁ ⊗ y₂) (r ⊗ Y) T) (assocUnit y₁ y₂ ((r ⊗ Y) ⊗ T))).hom ≫ (pentagonator y₁ y₂ (r ⊗ Y) T).inv ▷ ((assocInv y₁ y₂ ((r ⊗ Y) ⊗ T)) ≫ (assocInv (y₁ ⊗ y₂) (r ⊗ Y) T))) ▷ ((assocInv (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T)) ⊗≫
          (((assoc (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T) ≫ ((assoc y₁ y₂ (r ⊗ Y)) ⊗ₘ 𝟙 T) ≫ ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T))) ◁ (stA_Ltail₃ y₁ y₂ r Y T).hom ⊗≫ 𝟙 _ := by
        rw [stA_K_demate]
    _ = 𝟙 _ ⊗≫ (whiskerRightEquivUnit (assocUnit (y₁ ⊗ y₂) r Y) T).hom ⊗≫ ((assoc (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T) ◁ ((compUnit₂ (assocUnit (y₁ ⊗ y₂) (r ⊗ Y) T) (assocUnit y₁ y₂ ((r ⊗ Y) ⊗ T))).hom ▷ ((assocInv (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T)) ⊗≫
          ((assoc (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T) ◁ ((pentagonator y₁ y₂ (r ⊗ Y) T).inv ▷ (((assocInv y₁ y₂ ((r ⊗ Y) ⊗ T)) ≫ (assocInv (y₁ ⊗ y₂) (r ⊗ Y) T)) ≫ ((assocInv (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T)) ≫ (((assoc y₁ y₂ (r ⊗ Y)) ⊗ₘ 𝟙 T) ≫ (assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T)) ◁ (stA_Ltail₃ y₁ y₂ r Y T).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (whiskerRightEquivUnit (assocUnit (y₁ ⊗ y₂) r Y) T).hom ⊗≫ ((assoc (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T) ◁ ((compUnit₂ (assocUnit (y₁ ⊗ y₂) (r ⊗ Y) T) (assocUnit y₁ y₂ ((r ⊗ Y) ⊗ T))).hom ▷ ((assocInv (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T)) ⊗≫
          ((assoc (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T) ◁ (((assoc (y₁ ⊗ y₂) (r ⊗ Y) T) ≫ (assoc y₁ y₂ ((r ⊗ Y) ⊗ T))) ◁ (stA_Ltail₃ y₁ y₂ r Y T).hom ≫ (pentagonator y₁ y₂ (r ⊗ Y) T).inv ▷ ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T)) ≫ ((assocInv y₁ y₂ (r ⊗ (Y ⊗ T))) ≫ (assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (whiskerRightEquivUnit (assocUnit (y₁ ⊗ y₂) r Y) T).hom ⊗≫ ((assoc (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T) ◁ ((assocUnit (y₁ ⊗ y₂) (r ⊗ Y) T).hom ▷ ((assocInv (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T)) ⊗≫
          (((assoc (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T) ≫ (assoc (y₁ ⊗ y₂) (r ⊗ Y) T)) ◁ ((assocUnit y₁ y₂ ((r ⊗ Y) ⊗ T)).hom ▷ ((assocInv (y₁ ⊗ y₂) (r ⊗ Y) T) ≫ ((assocInv (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T)) ⊗≫ ((assoc y₁ y₂ ((r ⊗ Y) ⊗ T)) ≫ (assocInv y₁ y₂ ((r ⊗ Y) ⊗ T))) ◁ (st_pent (y₁ ⊗ y₂) r Y T).hom ⊗≫
      (assoc y₁ y₂ ((r ⊗ Y) ⊗ T)) ◁ (((assocInv y₁ y₂ ((r ⊗ Y) ⊗ T)) ◁ (tensorIdLeft y₁ y₂ (assoc r Y T)).inv ≫ (assocInvNat (𝟙 y₁) (𝟙 y₂) (assoc r Y T)).inv) ▷ ((assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ⊗≫ 𝟙 ((assoc y₁ y₂ ((r ⊗ Y) ⊗ T)) ≫ (((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T)) ≫ (assocInv y₁ y₂ (r ⊗ (Y ⊗ T)))) ≫ ((assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))))) ⊗≫
          ((assoc (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T) ◁ ((pentagonator y₁ y₂ (r ⊗ Y) T).inv ▷ ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T)) ≫ ((assocInv y₁ y₂ (r ⊗ (Y ⊗ T))) ≫ (assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)))) ⊗≫ 𝟙 _ := by
        simp only [stA_Ltail₃, compUnit₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight, Category.id_comp, Category.comp_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (whiskerRightEquivUnit (assocUnit (y₁ ⊗ y₂) r Y) T).hom ⊗≫ ((assoc (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T) ◁ ((assocUnit (y₁ ⊗ y₂) (r ⊗ Y) T).hom ▷ ((assocInv (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T)) ⊗≫
          (((assoc (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T) ≫ (assoc (y₁ ⊗ y₂) (r ⊗ Y) T)) ◁ (𝟙 (𝟙 ((y₁ ⊗ y₂) ⊗ ((r ⊗ Y) ⊗ T)) ≫ ((assocInv (y₁ ⊗ y₂) (r ⊗ Y) T) ≫ ((assocInv (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T))) ⊗≫ (st_pent (y₁ ⊗ y₂) r Y T).hom ⊗≫ (tensorIdLeft y₁ y₂ (assoc r Y T)).inv ▷ ((assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ⊗≫
      ((𝟙 y₁ ⊗ₘ 𝟙 y₂) ⊗ₘ assoc r Y T) ◁ ((assocUnit y₁ y₂ (r ⊗ (Y ⊗ T))).hom ▷ ((assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ⊗≫ (assocNat (𝟙 y₁) (𝟙 y₂) (assoc r Y T)).hom ▷ ((assocInv y₁ y₂ (r ⊗ (Y ⊗ T))) ≫ (assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ⊗≫ 𝟙 ((assoc y₁ y₂ ((r ⊗ Y) ⊗ T)) ≫ (((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T)) ≫ (assocInv y₁ y₂ (r ⊗ (Y ⊗ T)))) ≫ ((assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))))) ⊗≫
          ((assoc (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T) ◁ ((pentagonator y₁ y₂ (r ⊗ Y) T).inv ▷ ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T)) ≫ ((assocInv y₁ y₂ (r ⊗ (Y ⊗ T))) ≫ (assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)))) ⊗≫ 𝟙 _ := by
        rw [stA_tail3_demate]
    _ = 𝟙 _ ⊗≫ ((compUnit₂ (whiskerRightEquivUnit (assocUnit (y₁ ⊗ y₂) r Y) T) (assocUnit (y₁ ⊗ y₂) (r ⊗ Y) T)).hom ≫ (((assoc (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T) ≫ (assoc (y₁ ⊗ y₂) (r ⊗ Y) T)) ◁ (st_pent (y₁ ⊗ y₂) r Y T).hom) ⊗≫
          (((assoc (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T) ≫ (assoc (y₁ ⊗ y₂) (r ⊗ Y) T)) ◁ ((tensorIdLeft y₁ y₂ (assoc r Y T)).inv ▷ ((assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ⊗≫
          (((assoc (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T) ≫ (assoc (y₁ ⊗ y₂) (r ⊗ Y) T) ≫ ((𝟙 y₁ ⊗ₘ 𝟙 y₂) ⊗ₘ assoc r Y T)) ◁ ((assocUnit y₁ y₂ (r ⊗ (Y ⊗ T))).hom ▷ ((assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ⊗≫
          (((assoc (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T) ≫ (assoc (y₁ ⊗ y₂) (r ⊗ Y) T)) ◁ ((assocNat (𝟙 y₁) (𝟙 y₂) (assoc r Y T)).hom ▷ ((assocInv y₁ y₂ (r ⊗ (Y ⊗ T))) ≫ (assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ⊗≫ ((assoc (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T) ◁ ((pentagonator y₁ y₂ (r ⊗ Y) T).inv ▷ ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T)) ≫ ((assocInv y₁ y₂ (r ⊗ (Y ⊗ T))) ≫ (assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)))) ⊗≫ 𝟙 _ := by
        simp only [compUnit₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, Category.id_comp, Category.comp_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 _ ⊗≫ (compUnit₂ (assocUnit ((y₁ ⊗ y₂) ⊗ r) Y T) (assocUnit (y₁ ⊗ y₂) r (Y ⊗ T))).hom ⊗≫ (pentagonator (y₁ ⊗ y₂) r Y T).inv ▷ ((assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ⊗≫ 𝟙 _) ⊗≫
          (((assoc (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T) ≫ (assoc (y₁ ⊗ y₂) (r ⊗ Y) T)) ◁ ((tensorIdLeft y₁ y₂ (assoc r Y T)).inv ▷ ((assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ⊗≫
          (((assoc (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T) ≫ (assoc (y₁ ⊗ y₂) (r ⊗ Y) T) ≫ ((𝟙 y₁ ⊗ₘ 𝟙 y₂) ⊗ₘ assoc r Y T)) ◁ ((assocUnit y₁ y₂ (r ⊗ (Y ⊗ T))).hom ▷ ((assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ⊗≫
          (((assoc (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T) ≫ (assoc (y₁ ⊗ y₂) (r ⊗ Y) T)) ◁ ((assocNat (𝟙 y₁) (𝟙 y₂) (assoc r Y T)).hom ▷ ((assocInv y₁ y₂ (r ⊗ (Y ⊗ T))) ≫ (assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ⊗≫ ((assoc (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T) ◁ ((pentagonator y₁ y₂ (r ⊗ Y) T).inv ▷ ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T)) ≫ ((assocInv y₁ y₂ (r ⊗ (Y ⊗ T))) ≫ (assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)))) ⊗≫ 𝟙 _ := by
        rw [stA_st_pent_demate]
    _ = 𝟙 _ ⊗≫ (compUnit₂ (assocUnit ((y₁ ⊗ y₂) ⊗ r) Y T) (assocUnit (y₁ ⊗ y₂) r (Y ⊗ T))).hom ⊗≫
          (((pentagonator (y₁ ⊗ y₂) r Y T).inv ≫ ((assoc (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T) ◁ ((assoc (y₁ ⊗ y₂) (r ⊗ Y) T) ◁ (tensorIdLeft y₁ y₂ (assoc r Y T)).inv)) ▷ (𝟙 ((y₁ ⊗ y₂) ⊗ (r ⊗ (Y ⊗ T))) ≫ ((assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ≫
            (((assoc (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T) ≫ (assoc (y₁ ⊗ y₂) (r ⊗ Y) T) ≫ ((𝟙 y₁ ⊗ₘ 𝟙 y₂) ⊗ₘ assoc r Y T)) ◁ ((assocUnit y₁ y₂ (r ⊗ (Y ⊗ T))).hom ▷ ((assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)))) ⊗≫
          (((assoc (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T) ≫ (assoc (y₁ ⊗ y₂) (r ⊗ Y) T)) ◁ ((assocNat (𝟙 y₁) (𝟙 y₂) (assoc r Y T)).hom ▷ ((assocInv y₁ y₂ (r ⊗ (Y ⊗ T))) ≫ (assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ⊗≫ ((assoc (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T) ◁ ((pentagonator y₁ y₂ (r ⊗ Y) T).inv ▷ ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T)) ≫ ((assocInv y₁ y₂ (r ⊗ (Y ⊗ T))) ≫ (assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (compUnit₂ (assocUnit ((y₁ ⊗ y₂) ⊗ r) Y T) (assocUnit (y₁ ⊗ y₂) r (Y ⊗ T))).hom ⊗≫
          (((assoc ((y₁ ⊗ y₂) ⊗ r) Y T) ≫ (assoc (y₁ ⊗ y₂) r (Y ⊗ T))) ◁ ((assocUnit y₁ y₂ (r ⊗ (Y ⊗ T))).hom ▷ ((assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ≫
            ((pentagonator (y₁ ⊗ y₂) r Y T).inv ≫ ((assoc (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T) ◁ ((assoc (y₁ ⊗ y₂) (r ⊗ Y) T) ◁ (tensorIdLeft y₁ y₂ (assoc r Y T)).inv)) ▷ (((assoc y₁ y₂ (r ⊗ (Y ⊗ T))) ≫ (assocInv y₁ y₂ (r ⊗ (Y ⊗ T)))) ≫ ((assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)))) ⊗≫
          (((assoc (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T) ≫ (assoc (y₁ ⊗ y₂) (r ⊗ Y) T)) ◁ ((assocNat (𝟙 y₁) (𝟙 y₂) (assoc r Y T)).hom ▷ ((assocInv y₁ y₂ (r ⊗ (Y ⊗ T))) ≫ (assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ⊗≫ ((assoc (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T) ◁ ((pentagonator y₁ y₂ (r ⊗ Y) T).inv ▷ ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T)) ≫ ((assocInv y₁ y₂ (r ⊗ (Y ⊗ T))) ≫ (assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by
        simp only [compUnit₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight, Category.id_comp, Category.comp_id]
        bicategory

private theorem stA_split_inv : (stA_split).inv = (tensorRightComp₃ (assoc y₁ y₂ r ⊗ₘ 𝟙 Y) (assoc y₁ (y₂ ⊗ r) Y) (𝟙 y₁ ⊗ₘ assoc y₂ r Y) T).hom := by
  simp [tensorRightComp₃]

/-- `stA_common` with the tensorator folded into the side. -/
private theorem stA_common_eq (Θ : ((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc y₁ (y₂ ⊗ r) Y ⊗ₘ 𝟙 T) ≫ ((𝟙 y₁ ⊗ₘ assoc y₂ r Y) ⊗ₘ 𝟙 T) ≫ assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T)) ≅ (assoc ((y₁ ⊗ y₂) ⊗ r) Y T) ≫ (assoc (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assoc y₁ y₂ (r ⊗ (Y ⊗ T)))) :
    stA_common y₁ y₂ r Y T Θ =
      𝟙 _ ⊗≫ (stA_ηQ).hom ⊗≫ (Θ.inv ⊗≫ (tensorRightComp₃ (assoc y₁ y₂ r ⊗ₘ 𝟙 Y) (assoc y₁ (y₂ ⊗ r) Y) (𝟙 y₁ ⊗ₘ assoc y₂ r Y) T).hom ▷ ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T)))) ▷ ((assocInv y₁ y₂ (r ⊗ (Y ⊗ T))) ≫ (assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ⊗≫
        𝟙 (stA_F₁ ≫ (((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T))) ≫ ((assocInv y₁ y₂ (r ⊗ (Y ⊗ T))) ≫ (assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)))) := by
  rw [stA_common, stA_split_inv]
  bicategory

/-- The right side of the associahedron, inverted and followed by the tensorator of the source word. -/
private theorem stA_axR_inv :
    (stA_axR y₁ y₂ r Y T).inv ⊗≫ (tensorRightComp₃ (assoc y₁ y₂ r ⊗ₘ 𝟙 Y) (assoc y₁ (y₂ ⊗ r) Y) (𝟙 y₁ ⊗ₘ assoc y₂ r Y) T).hom ▷ ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T))) =
      𝟙 _ ⊗≫ (pentagonator (y₁ ⊗ y₂) r Y T).inv ▷ (assoc y₁ y₂ (r ⊗ (Y ⊗ T))) ⊗≫ ((assoc (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T) ◁ ((assoc (y₁ ⊗ y₂) (r ⊗ Y) T) ◁ ((tensorIdLeft y₁ y₂ (assoc r Y T)).inv ▷ (assoc y₁ y₂ (r ⊗ (Y ⊗ T))) ≫ (assocNat (𝟙 y₁) (𝟙 y₂) (assoc r Y T)).hom)) ⊗≫
        ((assoc (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T) ◁ ((pentagonator y₁ y₂ (r ⊗ Y) T).inv ▷ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T))) ⊗≫
        ((tensorRightComp (assoc (y₁ ⊗ y₂) r Y) (assoc y₁ y₂ (r ⊗ Y)) T).hom ≫ (tensorFun B).map₂ ((pentagonator y₁ y₂ r Y).inv ×ₘ 𝟙 (𝟙 T))) ▷ ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T))) ⊗≫ 𝟙 (stA_F₁ ≫ ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T)))) := by
  calc _ = 𝟙 _ ⊗≫ (pentagonator (y₁ ⊗ y₂) r Y T).inv ▷ (assoc y₁ y₂ (r ⊗ (Y ⊗ T))) ⊗≫ ((assoc (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T) ◁ ((assoc (y₁ ⊗ y₂) (r ⊗ Y) T) ◁ ((tensorIdLeft y₁ y₂ (assoc r Y T)).inv ▷ (assoc y₁ y₂ (r ⊗ (Y ⊗ T))) ≫ (assocNat (𝟙 y₁) (𝟙 y₂) (assoc r Y T)).hom)) ⊗≫
        ((assoc (y₁ ⊗ y₂) r Y) ⊗ₘ 𝟙 T) ◁ ((pentagonator y₁ y₂ (r ⊗ Y) T).inv ▷ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T))) ⊗≫
        ((tensorRightComp (assoc (y₁ ⊗ y₂) r Y) (assoc y₁ y₂ (r ⊗ Y)) T).hom ≫ (tensorFun B).map₂ ((pentagonator y₁ y₂ r Y).inv ×ₘ 𝟙 (𝟙 T)) ≫ (tensorRightComp₃ (assoc y₁ y₂ r ⊗ₘ 𝟙 Y) (assoc y₁ (y₂ ⊗ r) Y) (𝟙 y₁ ⊗ₘ assoc y₂ r Y) T).inv ≫ (tensorRightComp₃ (assoc y₁ y₂ r ⊗ₘ 𝟙 Y) (assoc y₁ (y₂ ⊗ r) Y) (𝟙 y₁ ⊗ₘ assoc y₂ r Y) T).hom) ▷ ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T))) ⊗≫
        𝟙 (stA_F₁ ≫ ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T)))) := by
        simp only [stA_axR, tensorRightIso₃₂, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight, Category.id_comp, Category.comp_id]
        bicategory
    _ = _ := by rw [Iso.inv_hom_id, Category.comp_id]

private theorem stA_L_demate :
    (whiskerRightEquivUnit (stA_ηF y₁ y₂ r Y) T).hom ≫
      stA_F₁ ◁ ((tensorRightComp (srcNestInv y₁ y₂ r Y) (assocInv y₁ y₂ r ⊗ₘ 𝟙 Y) T).inv ≫
        (Iso.refl ((srcNestInv y₁ y₂ r Y ⊗ₘ 𝟙 T) ≫ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≪⊗≫
      (tensorRightComp (srcNestInv y₁ y₂ r Y) (assocInv y₁ y₂ r ⊗ₘ 𝟙 Y) T ≪≫
        trWhisk (α_ (𝟙 y₁ ⊗ₘ assocInv y₂ r Y) (assocInv y₁ (y₂ ⊗ r) Y) (assocInv y₁ y₂ r ⊗ₘ 𝟙 Y)) T ≪≫
        trWhisk (pentRev y₁ y₂ r Y) T ≪≫
        (tensorRightComp (assocInv y₁ y₂ (r ⊗ Y)) (assocInv (y₁ ⊗ y₂) r Y) T).symm) ≪⊗≫
      whiskerRightIso ((λ_ (assocInv y₁ y₂ (r ⊗ Y) ⊗ₘ 𝟙 T)).symm ≪≫
          whiskerRightIso (assocUnit y₁ (y₂ ⊗ (r ⊗ Y)) T) (assocInv y₁ y₂ (r ⊗ Y) ⊗ₘ 𝟙 T) ≪⊗≫
          whiskerLeftIso (assoc y₁ (y₂ ⊗ (r ⊗ Y)) T)
            (whiskerRightIso (whiskerLeftEquivUnit y₁ (assocUnit y₂ (r ⊗ Y) T))
              (assocInv y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (assocInv y₁ y₂ (r ⊗ Y) ⊗ₘ 𝟙 T))) ≪⊗≫
          whiskerLeftIso (assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T)) (pentRev y₁ y₂ (r ⊗ Y) T))
        (assocInv (y₁ ⊗ y₂) r Y ⊗ₘ 𝟙 T) ≪⊗≫
      whiskerLeftIso ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T)) ≫ assocInv y₁ y₂ ((r ⊗ Y) ⊗ T))
        (st_pent (y₁ ⊗ y₂) r Y T) ≪⊗≫
      whiskerLeftIso (assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T))
        (whiskerRightIso
          (whiskerLeftIso (assocInv y₁ y₂ ((r ⊗ Y) ⊗ T)) (tensorIdLeft y₁ y₂ (assoc r Y T)).symm ≪≫
            (assocInvNat (𝟙 y₁) (𝟙 y₂) (assoc r Y T)).symm)
          (assocInv (y₁ ⊗ y₂) r (Y ⊗ T) ≫ assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ≪⊗≫
      Iso.refl ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T))) ≫
        assocInv y₁ y₂ (r ⊗ (Y ⊗ T)) ≫ assocInv (y₁ ⊗ y₂) r (Y ⊗ T) ≫ assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)).hom) =
    stA_common y₁ y₂ r Y T (stA_axR y₁ y₂ r Y T) := by
  rw [stA_L1, stA_L2, ← Category.assoc, stA_L3, stA_common_eq, stA_axR_inv]
  simp only [trWhisk, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.symm_hom, Iso.refl_hom]
  bicategory


/-- `srcNestCounit⁻¹` is the composite unit `compUnit₂` of the two associator units (`srcNestCounit_eq`). -/
private theorem stA_srcNestCounit_inv (z₁ z₂ r Y : B) :
    (srcNestCounit z₁ z₂ r Y).inv =
      (compUnit₂ (assocUnit z₁ (z₂ ⊗ r) Y) (whiskerLeftEquivUnit z₁ (assocUnit z₂ r Y))).hom := by
  rw [srcNestCounit_eq]; rfl

/-- The left triangle of the whiskered re-nesting equivalence `Φ_Y ⊗ U_T ⊣ Φ_Y• ⊗ U_T`. -/
private theorem stA_triN :
    (whiskerRightEquivUnit (compUnit₂ (assocUnit y₁ (y₂ ⊗ r) Y) (whiskerLeftEquivUnit y₁ (assocUnit y₂ r Y))) T).hom ▷ ((assoc y₁ (y₂ ⊗ r) Y ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r Y)) ⊗ₘ 𝟙 T) ≫ (α_ ((assoc y₁ (y₂ ⊗ r) Y ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r Y)) ⊗ₘ 𝟙 T) (((𝟙 y₁ ⊗ₘ assocInv y₂ r Y) ≫ assocInv y₁ (y₂ ⊗ r) Y) ⊗ₘ 𝟙 T) ((assoc y₁ (y₂ ⊗ r) Y ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r Y)) ⊗ₘ 𝟙 T)).hom ≫ ((assoc y₁ (y₂ ⊗ r) Y ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r Y)) ⊗ₘ 𝟙 T) ◁ (whiskerRightEquivCounit (compCounit₂ (assocCounit y₁ (y₂ ⊗ r) Y) (whiskerLeftEquivCounit y₁ (assocCounit y₂ r Y))) T).hom =
      (λ_ ((assoc y₁ (y₂ ⊗ r) Y ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r Y)) ⊗ₘ 𝟙 T)).hom ≫ (ρ_ ((assoc y₁ (y₂ ⊗ r) Y ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r Y)) ⊗ₘ 𝟙 T)).inv :=
  whiskerRightEquiv_left_triangle _ _
    (compUnit₂_left_triangle _ _ _ _ ((assocEquiv B).app (y₁, y₂ ⊗ r, Y)).adj.left_triangle_explicit
      (whiskerLeftEquiv_left_triangle y₁ (assocUnit y₂ r Y) (assocCounit y₂ r Y)
        ((assocEquiv B).app (y₂, r, Y)).adj.left_triangle_explicit)) T

/-- `nestAssocInv` in the `⊗≫` form: the unit of `Φ_{Y⊗T}`, `nestAssoc⁻¹`, the whiskered counit of `Φ_Y`. -/
private theorem stA_nu_hom :
    (nestAssocInv y₁ y₂ r Y T).hom =
      𝟙 ((srcNestInv y₁ y₂ r Y ⊗ₘ 𝟙 T) ≫ (assoc (y₁ ⊗ (y₂ ⊗ r)) Y T)) ⊗≫ ((srcNestInv y₁ y₂ r Y ⊗ₘ 𝟙 T) ≫ (assoc (y₁ ⊗ (y₂ ⊗ r)) Y T)) ◁ (srcNestCounit y₁ y₂ r (Y ⊗ T)).inv ⊗≫ (srcNestInv y₁ y₂ r Y ⊗ₘ 𝟙 T) ◁ ((nestAssoc y₁ y₂ r Y T).inv ▷ (srcNestInv y₁ y₂ r (Y ⊗ T))) ⊗≫
      (whiskerRightEquivCounit (compCounit₂ (assocCounit y₁ (y₂ ⊗ r) Y) (whiskerLeftEquivCounit y₁ (assocCounit y₂ r Y))) T).hom ▷ (((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T))) ≫ (srcNestInv y₁ y₂ r (Y ⊗ T))) ⊗≫ 𝟙 (((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T))) ≫ (srcNestInv y₁ y₂ r (Y ⊗ T))) := by
  simp only [nestAssocInv, srcNestUnit, whiskerRightEquivCounit, Iso.symm_symm_eq, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight, Category.id_comp, Category.comp_id]

/-- **Stage R1**: the whiskered unit split into the two whiskered units, the tensorator moved to the end. -/
private theorem stA_R1 :
    (whiskerRightEquivUnit (stA_ηF y₁ y₂ r Y) T).hom ≫ stA_F₁ ◁ (tensorRightComp (srcNestInv y₁ y₂ r Y) (assocInv y₁ y₂ r ⊗ₘ 𝟙 Y) T).inv =
      (compUnit₂ (whiskerRightEquivUnit (whiskerRightEquivUnit (assocUnit y₁ y₂ r) Y) T) (whiskerRightEquivUnit (compUnit₂ (assocUnit y₁ (y₂ ⊗ r) Y) (whiskerLeftEquivUnit y₁ (assocUnit y₂ r Y))) T)).hom ≫ (tensorRightComp (assoc y₁ y₂ r ⊗ₘ 𝟙 Y) (assoc y₁ (y₂ ⊗ r) Y ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r Y)) T).hom ▷ ((srcNestInv y₁ y₂ r Y ⊗ₘ 𝟙 T) ≫ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) := by
  rw [stA_ηF, stA_wREU_compUnit₂]
  simp only [Category.assoc]
  rw [← whisker_exchange, whiskerLeft_hom_inv_assoc]

/-- **Stage R3**: the right side de-mated down to the three-letter unit `η_Q`, the inverse of the left associahedron
side and the tensorator. -/
private theorem stA_R3 :
    (compUnit₂ (whiskerRightEquivUnit (whiskerRightEquivUnit (assocUnit y₁ y₂ r) Y) T) (whiskerRightEquivUnit (compUnit₂ (assocUnit y₁ (y₂ ⊗ r) Y) (whiskerLeftEquivUnit y₁ (assocUnit y₂ r Y))) T)).hom ≫ (((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc y₁ (y₂ ⊗ r) Y ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r Y)) ⊗ₘ 𝟙 T)) ◁ ((Iso.refl ((srcNestInv y₁ y₂ r Y ⊗ₘ 𝟙 T) ≫ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≪⊗≫
      whiskerLeftIso (srcNestInv y₁ y₂ r Y ⊗ₘ 𝟙 T)
        (whiskerRightIso (assocUnit (y₁ ⊗ (y₂ ⊗ r)) Y T) ((assocInv y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≪⊗≫
      whiskerLeftIso ((srcNestInv y₁ y₂ r Y ⊗ₘ 𝟙 T) ≫ assoc (y₁ ⊗ (y₂ ⊗ r)) Y T)
        ((assocInvNat (assocInv y₁ y₂ r) (𝟙 Y) (𝟙 T)).symm ≪≫
          whiskerRightIso (tensorIdRight (assocInv y₁ y₂ r) Y T) (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ≪⊗≫
      whiskerRightIso (nestAssocInv y₁ y₂ r Y T)
        ((assocInv y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T)) ≫ assocInv ((y₁ ⊗ y₂) ⊗ r) Y T) ≪⊗≫
      whiskerLeftIso (assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T)))
        (whiskerRightIso (pentRev y₁ y₂ r (Y ⊗ T)) (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ≪⊗≫
      Iso.refl ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T))) ≫
        assocInv y₁ y₂ (r ⊗ (Y ⊗ T)) ≫ assocInv (y₁ ⊗ y₂) r (Y ⊗ T) ≫ assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))).hom =
    𝟙 _ ⊗≫ (stA_ηQ).hom ⊗≫ (stA_axL y₁ y₂ r Y T).inv ▷ ((assocInv y₁ y₂ (r ⊗ (Y ⊗ T))) ≫ (assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ⊗≫
      (((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (tensorRightComp (assoc y₁ (y₂ ⊗ r) Y) (𝟙 y₁ ⊗ₘ assoc y₂ r Y) T).hom) ▷ (((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T))) ≫ ((assocInv y₁ y₂ (r ⊗ (Y ⊗ T))) ≫ (assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ⊗≫ 𝟙 ((((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc y₁ (y₂ ⊗ r) Y ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r Y)) ⊗ₘ 𝟙 T)) ≫ (((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T))) ≫ ((assocInv y₁ y₂ (r ⊗ (Y ⊗ T))) ≫ (assocInv (y₁ ⊗ y₂) r (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)))) := by
  calc _ = 𝟙 _ ⊗≫ (whiskerRightEquivUnit (whiskerRightEquivUnit (assocUnit y₁ y₂ r) Y) T).hom ⊗≫ ((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ ((whiskerRightEquivUnit (compUnit₂ (assocUnit y₁ (y₂ ⊗ r) Y) (whiskerLeftEquivUnit y₁ (assocUnit y₂ r Y))) T).hom ▷ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ⊗≫
          (((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc y₁ (y₂ ⊗ r) Y ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r Y)) ⊗ₘ 𝟙 T)) ◁ ((srcNestInv y₁ y₂ r Y ⊗ₘ 𝟙 T) ◁ ((assocUnit (y₁ ⊗ (y₂ ⊗ r)) Y T).hom ▷ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ⊗≫ (assoc (y₁ ⊗ (y₂ ⊗ r)) Y T) ◁ (assocInvNat (assocInv y₁ y₂ r) (𝟙 Y) (𝟙 T)).inv)) ⊗≫
          (((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc y₁ (y₂ ⊗ r) Y ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r Y)) ⊗ₘ 𝟙 T)) ◁ (((srcNestInv y₁ y₂ r Y ⊗ₘ 𝟙 T) ≫ (assoc (y₁ ⊗ (y₂ ⊗ r)) Y T)) ◁ ((tensorIdRight (assocInv y₁ y₂ r) Y T).hom ▷ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ⊗≫
          (((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc y₁ (y₂ ⊗ r) Y ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r Y)) ⊗ₘ 𝟙 T)) ◁ ((nestAssocInv y₁ y₂ r Y T).hom ▷ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ⊗≫
          (((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc y₁ (y₂ ⊗ r) Y ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r Y)) ⊗ₘ 𝟙 T)) ◁ (((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T))) ◁ ((pentRev y₁ y₂ r (Y ⊗ T)).hom ▷ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ⊗≫ 𝟙 _ := by
        simp only [compUnit₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, Category.id_comp, Category.comp_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (whiskerRightEquivUnit (whiskerRightEquivUnit (assocUnit y₁ y₂ r) Y) T).hom ⊗≫ ((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ ((whiskerRightEquivUnit (compUnit₂ (assocUnit y₁ (y₂ ⊗ r) Y) (whiskerLeftEquivUnit y₁ (assocUnit y₂ r Y))) T).hom ▷ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ⊗≫
          (((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc y₁ (y₂ ⊗ r) Y ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r Y)) ⊗ₘ 𝟙 T)) ◁ ((srcNestInv y₁ y₂ r Y ⊗ₘ 𝟙 T) ◁ (𝟙 (𝟙 (((y₁ ⊗ (y₂ ⊗ r)) ⊗ Y) ⊗ T) ≫ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ⊗≫ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (assocUnit ((y₁ ⊗ y₂) ⊗ r) Y T).hom ⊗≫ (assocNat (assocInv y₁ y₂ r) (𝟙 Y) (𝟙 T)).hom ▷ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T) ⊗≫ 𝟙 ((assoc (y₁ ⊗ (y₂ ⊗ r)) Y T) ≫ ((assocInv y₁ y₂ r ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))))) ⊗≫
          (((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc y₁ (y₂ ⊗ r) Y ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r Y)) ⊗ₘ 𝟙 T)) ◁ (((srcNestInv y₁ y₂ r Y ⊗ₘ 𝟙 T) ≫ (assoc (y₁ ⊗ (y₂ ⊗ r)) Y T)) ◁ ((tensorIdRight (assocInv y₁ y₂ r) Y T).hom ▷ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ⊗≫
          (((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc y₁ (y₂ ⊗ r) Y ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r Y)) ⊗ₘ 𝟙 T)) ◁ ((nestAssocInv y₁ y₂ r Y T).hom ▷ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ⊗≫
          (((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc y₁ (y₂ ⊗ r) Y ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r Y)) ⊗ₘ 𝟙 T)) ◁ (((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T))) ◁ ((pentRev y₁ y₂ r (Y ⊗ T)).hom ▷ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ⊗≫ 𝟙 _ := by
        rw [stA_aIN_demate]
    _ = 𝟙 _ ⊗≫ (whiskerRightEquivUnit (whiskerRightEquivUnit (assocUnit y₁ y₂ r) Y) T).hom ⊗≫ ((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ ((whiskerRightEquivUnit (compUnit₂ (assocUnit y₁ (y₂ ⊗ r) Y) (whiskerLeftEquivUnit y₁ (assocUnit y₂ r Y))) T).hom ▷ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ⊗≫
          (((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc y₁ (y₂ ⊗ r) Y ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r Y)) ⊗ₘ 𝟙 T)) ◁ ((srcNestInv y₁ y₂ r Y ⊗ₘ 𝟙 T) ◁ (𝟙 (𝟙 (((y₁ ⊗ (y₂ ⊗ r)) ⊗ Y) ⊗ T) ≫ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ⊗≫ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (assocUnit ((y₁ ⊗ y₂) ⊗ r) Y T).hom ⊗≫ (assocNat (assocInv y₁ y₂ r) (𝟙 Y) (𝟙 T)).hom ▷ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T) ⊗≫ 𝟙 ((assoc (y₁ ⊗ (y₂ ⊗ r)) Y T) ≫ ((assocInv y₁ y₂ r ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))))) ⊗≫
          (((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc y₁ (y₂ ⊗ r) Y ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r Y)) ⊗ₘ 𝟙 T)) ◁ (((srcNestInv y₁ y₂ r Y ⊗ₘ 𝟙 T) ≫ (assoc (y₁ ⊗ (y₂ ⊗ r)) Y T)) ◁ ((tensorIdRight (assocInv y₁ y₂ r) Y T).hom ▷ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ⊗≫
          (((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc y₁ (y₂ ⊗ r) Y ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r Y)) ⊗ₘ 𝟙 T)) ◁ ((𝟙 ((srcNestInv y₁ y₂ r Y ⊗ₘ 𝟙 T) ≫ (assoc (y₁ ⊗ (y₂ ⊗ r)) Y T)) ⊗≫ ((srcNestInv y₁ y₂ r Y ⊗ₘ 𝟙 T) ≫ (assoc (y₁ ⊗ (y₂ ⊗ r)) Y T)) ◁ (srcNestCounit y₁ y₂ r (Y ⊗ T)).inv ⊗≫ (srcNestInv y₁ y₂ r Y ⊗ₘ 𝟙 T) ◁ ((nestAssoc y₁ y₂ r Y T).inv ▷ (srcNestInv y₁ y₂ r (Y ⊗ T))) ⊗≫
      (whiskerRightEquivCounit (compCounit₂ (assocCounit y₁ (y₂ ⊗ r) Y) (whiskerLeftEquivCounit y₁ (assocCounit y₂ r Y))) T).hom ▷ (((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T))) ≫ (srcNestInv y₁ y₂ r (Y ⊗ T))) ⊗≫ 𝟙 (((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T))) ≫ (srcNestInv y₁ y₂ r (Y ⊗ T)))) ▷ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ⊗≫
          (((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc y₁ (y₂ ⊗ r) Y ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r Y)) ⊗ₘ 𝟙 T)) ◁ (((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T))) ◁ ((pentRev y₁ y₂ r (Y ⊗ T)).hom ▷ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ⊗≫ 𝟙 _ := by
        rw [stA_nu_hom]
    _ = 𝟙 _ ⊗≫ (whiskerRightEquivUnit (whiskerRightEquivUnit (assocUnit y₁ y₂ r) Y) T).hom ⊗≫ ((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ ((whiskerRightEquivUnit (compUnit₂ (assocUnit y₁ (y₂ ⊗ r) Y) (whiskerLeftEquivUnit y₁ (assocUnit y₂ r Y))) T).hom ▷ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (α_ ((assoc y₁ (y₂ ⊗ r) Y ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r Y)) ⊗ₘ 𝟙 T) (((𝟙 y₁ ⊗ₘ assocInv y₂ r Y) ≫ assocInv y₁ (y₂ ⊗ r) Y) ⊗ₘ 𝟙 T) ((assocInv y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)).hom ≫ ((assoc y₁ (y₂ ⊗ r) Y ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r Y)) ⊗ₘ 𝟙 T) ◁ ((((𝟙 y₁ ⊗ₘ assocInv y₂ r Y) ≫ assocInv y₁ (y₂ ⊗ r) Y) ⊗ₘ 𝟙 T) ◁ (𝟙 ((assocInv y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ⊗≫ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (assocUnit ((y₁ ⊗ y₂) ⊗ r) Y T).hom ⊗≫ (assocNat (assocInv y₁ y₂ r) (𝟙 Y) (𝟙 T)).hom ▷ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T) ⊗≫ (assoc (y₁ ⊗ (y₂ ⊗ r)) Y T) ◁ ((tensorIdRight (assocInv y₁ y₂ r) Y T).hom ▷ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ⊗≫
          (assoc (y₁ ⊗ (y₂ ⊗ r)) Y T) ◁ ((srcNestCounit y₁ y₂ r (Y ⊗ T)).inv ▷ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ⊗≫ (nestAssoc y₁ y₂ r Y T).inv ▷ ((srcNestInv y₁ y₂ r (Y ⊗ T)) ≫ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ⊗≫ 𝟙 (((assoc y₁ (y₂ ⊗ r) Y ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r Y)) ⊗ₘ 𝟙 T) ≫ (((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T))) ≫ ((srcNestInv y₁ y₂ r (Y ⊗ T)) ≫ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))))))) ≫ ((assoc y₁ (y₂ ⊗ r) Y ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r Y)) ⊗ₘ 𝟙 T) ◁ (α_ (((𝟙 y₁ ⊗ₘ assocInv y₂ r Y) ≫ assocInv y₁ (y₂ ⊗ r) Y) ⊗ₘ 𝟙 T) ((assoc y₁ (y₂ ⊗ r) Y ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r Y)) ⊗ₘ 𝟙 T) (((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T))) ≫ ((srcNestInv y₁ y₂ r (Y ⊗ T)) ≫ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))))).inv ≫
          ((assoc y₁ (y₂ ⊗ r) Y ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r Y)) ⊗ₘ 𝟙 T) ◁ ((whiskerRightEquivCounit (compCounit₂ (assocCounit y₁ (y₂ ⊗ r) Y) (whiskerLeftEquivCounit y₁ (assocCounit y₂ r Y))) T).hom ▷ (((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T))) ≫ ((srcNestInv y₁ y₂ r (Y ⊗ T)) ≫ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))))) ≫ ((assoc y₁ (y₂ ⊗ r) Y ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r Y)) ⊗ₘ 𝟙 T) ◁ (λ_ (((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T))) ≫ ((srcNestInv y₁ y₂ r (Y ⊗ T)) ≫ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))))).hom) ⊗≫ (((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc y₁ (y₂ ⊗ r) Y ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r Y)) ⊗ₘ 𝟙 T) ≫ ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T)))) ◁ ((pentRev y₁ y₂ r (Y ⊗ T)).hom ▷ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ⊗≫ 𝟙 _ := by
        simp only [bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight, Category.id_comp, Category.comp_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (whiskerRightEquivUnit (whiskerRightEquivUnit (assocUnit y₁ y₂ r) Y) T).hom ⊗≫ ((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ ((λ_ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)).hom ≫ (𝟙 ((assocInv y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ⊗≫ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (assocUnit ((y₁ ⊗ y₂) ⊗ r) Y T).hom ⊗≫ (assocNat (assocInv y₁ y₂ r) (𝟙 Y) (𝟙 T)).hom ▷ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T) ⊗≫ (assoc (y₁ ⊗ (y₂ ⊗ r)) Y T) ◁ ((tensorIdRight (assocInv y₁ y₂ r) Y T).hom ▷ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ⊗≫
          (assoc (y₁ ⊗ (y₂ ⊗ r)) Y T) ◁ ((srcNestCounit y₁ y₂ r (Y ⊗ T)).inv ▷ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ⊗≫ (nestAssoc y₁ y₂ r Y T).inv ▷ ((srcNestInv y₁ y₂ r (Y ⊗ T)) ≫ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ⊗≫ 𝟙 (((assoc y₁ (y₂ ⊗ r) Y ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r Y)) ⊗ₘ 𝟙 T) ≫ (((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T))) ≫ ((srcNestInv y₁ y₂ r (Y ⊗ T)) ≫ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))))))) ⊗≫ (((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc y₁ (y₂ ⊗ r) Y ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r Y)) ⊗ₘ 𝟙 T) ≫ ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T)))) ◁ ((pentRev y₁ y₂ r (Y ⊗ T)).hom ▷ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ⊗≫ 𝟙 _ := by
        rw [stA_unit_counit_cancel _ _ (stA_triN y₁ y₂ r Y T)]
    _ = 𝟙 _ ⊗≫ ((whiskerRightEquivUnit (whiskerRightEquivUnit (assocUnit y₁ y₂ r) Y) T).hom ▷ 𝟙 ((((y₁ ⊗ y₂) ⊗ r) ⊗ Y) ⊗ T) ≫ (((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ◁ (assocUnit ((y₁ ⊗ y₂) ⊗ r) Y T).hom) ⊗≫ ((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ ((assocNat (assocInv y₁ y₂ r) (𝟙 Y) (𝟙 T)).hom ▷ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ⊗≫
          ((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ ((assoc (y₁ ⊗ (y₂ ⊗ r)) Y T) ◁ ((tensorIdRight (assocInv y₁ y₂ r) Y T).hom ▷ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ⊗≫ ((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ ((assoc (y₁ ⊗ (y₂ ⊗ r)) Y T) ◁ ((srcNestCounit y₁ y₂ r (Y ⊗ T)).inv ▷ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)))) ⊗≫
          ((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ ((nestAssoc y₁ y₂ r Y T).inv ▷ ((srcNestInv y₁ y₂ r (Y ⊗ T)) ≫ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)))) ⊗≫ (((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc y₁ (y₂ ⊗ r) Y ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r Y)) ⊗ₘ 𝟙 T) ≫ ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T)))) ◁ ((pentRev y₁ y₂ r (Y ⊗ T)).hom ▷ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ⊗≫ 𝟙 _ := by
        simp only [bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, Category.id_comp, Category.comp_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 ((((y₁ ⊗ y₂) ⊗ r) ⊗ Y) ⊗ T) ◁ (assocUnit ((y₁ ⊗ y₂) ⊗ r) Y T).hom ≫ (whiskerRightEquivUnit (whiskerRightEquivUnit (assocUnit y₁ y₂ r) Y) T).hom ▷ ((assoc ((y₁ ⊗ y₂) ⊗ r) Y T) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ⊗≫ ((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ ((assocNat (assocInv y₁ y₂ r) (𝟙 Y) (𝟙 T)).hom ▷ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ⊗≫
          ((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ ((assoc (y₁ ⊗ (y₂ ⊗ r)) Y T) ◁ ((tensorIdRight (assocInv y₁ y₂ r) Y T).hom ▷ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ⊗≫ ((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ ((assoc (y₁ ⊗ (y₂ ⊗ r)) Y T) ◁ ((srcNestCounit y₁ y₂ r (Y ⊗ T)).inv ▷ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)))) ⊗≫
          ((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ ((nestAssoc y₁ y₂ r Y T).inv ▷ ((srcNestInv y₁ y₂ r (Y ⊗ T)) ≫ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)))) ⊗≫ (((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc y₁ (y₂ ⊗ r) Y ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r Y)) ⊗ₘ 𝟙 T) ≫ ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T)))) ◁ ((pentRev y₁ y₂ r (Y ⊗ T)).hom ▷ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (assocUnit ((y₁ ⊗ y₂) ⊗ r) Y T).hom ⊗≫
          ((λ_ (assoc ((y₁ ⊗ y₂) ⊗ r) Y T)).inv ≫ (whiskerRightEquivUnit (whiskerRightEquivUnit (assocUnit y₁ y₂ r) Y) T).hom ▷ (assoc ((y₁ ⊗ y₂) ⊗ r) Y T) ≫ (α_ ((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ((assocInv y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) (assoc ((y₁ ⊗ y₂) ⊗ r) Y T)).hom ≫ ((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (assocNat (assocInv y₁ y₂ r) (𝟙 Y) (𝟙 T)).hom ≫
            ((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ ((assoc (y₁ ⊗ (y₂ ⊗ r)) Y T) ◁ (tensorIdRight (assocInv y₁ y₂ r) Y T).hom)) ▷ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T) ⊗≫
          ((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ ((assoc (y₁ ⊗ (y₂ ⊗ r)) Y T) ◁ ((srcNestCounit y₁ y₂ r (Y ⊗ T)).inv ▷ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)))) ⊗≫
          ((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ ((nestAssoc y₁ y₂ r Y T).inv ▷ ((srcNestInv y₁ y₂ r (Y ⊗ T)) ≫ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)))) ⊗≫ (((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc y₁ (y₂ ⊗ r) Y ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r Y)) ⊗ₘ 𝟙 T) ≫ ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T)))) ◁ ((pentRev y₁ y₂ r (Y ⊗ T)).hom ▷ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocUnit ((y₁ ⊗ y₂) ⊗ r) Y T).hom ⊗≫
          ((ρ_ (assoc ((y₁ ⊗ y₂) ⊗ r) Y T)).inv ≫ (assoc ((y₁ ⊗ y₂) ⊗ r) Y T) ◁ (whiskerRightEquivUnit (assocUnit y₁ y₂ r) (Y ⊗ T)).hom ≫ (assoc ((y₁ ⊗ y₂) ⊗ r) Y T) ◁ ((tensorIdRight (assoc y₁ y₂ r) Y T).inv ▷ (assocInv y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T))) ≫ (α_ (assoc ((y₁ ⊗ y₂) ⊗ r) Y T) (assoc y₁ y₂ r ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 T)) (assocInv y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T))).inv ≫
            (assocNat (assoc y₁ y₂ r) (𝟙 Y) (𝟙 T)).inv ▷ (assocInv y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T)) ≫ (α_ ((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) (assoc (y₁ ⊗ (y₂ ⊗ r)) Y T) (assocInv y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T))).hom) ▷ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T) ⊗≫
          ((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ ((assoc (y₁ ⊗ (y₂ ⊗ r)) Y T) ◁ ((srcNestCounit y₁ y₂ r (Y ⊗ T)).inv ▷ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)))) ⊗≫
          ((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ ((nestAssoc y₁ y₂ r Y T).inv ▷ ((srcNestInv y₁ y₂ r (Y ⊗ T)) ≫ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)))) ⊗≫ (((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc y₁ (y₂ ⊗ r) Y ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r Y)) ⊗ₘ 𝟙 T) ≫ ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T)))) ◁ ((pentRev y₁ y₂ r (Y ⊗ T)).hom ▷ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ⊗≫ 𝟙 _ := by
        rw [assocNat_first_unit_demate]
    _ = 𝟙 _ ⊗≫ (assocUnit ((y₁ ⊗ y₂) ⊗ r) Y T).hom ⊗≫ (assoc ((y₁ ⊗ y₂) ⊗ r) Y T) ◁ ((whiskerRightEquivUnit (assocUnit y₁ y₂ r) (Y ⊗ T)).hom ▷ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ⊗≫
          (((assoc ((y₁ ⊗ y₂) ⊗ r) Y T) ◁ (tensorIdRight (assoc y₁ y₂ r) Y T).inv ≫ (assocNat (assoc y₁ y₂ r) (𝟙 Y) (𝟙 T)).inv) ▷ (𝟙 ((y₁ ⊗ (y₂ ⊗ r)) ⊗ (Y ⊗ T)) ≫ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ≫
            (((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc (y₁ ⊗ (y₂ ⊗ r)) Y T)) ◁ ((srcNestCounit y₁ y₂ r (Y ⊗ T)).inv ▷ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)))) ⊗≫
          ((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ ((nestAssoc y₁ y₂ r Y T).inv ▷ ((srcNestInv y₁ y₂ r (Y ⊗ T)) ≫ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)))) ⊗≫ (((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc y₁ (y₂ ⊗ r) Y ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r Y)) ⊗ₘ 𝟙 T) ≫ ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T)))) ◁ ((pentRev y₁ y₂ r (Y ⊗ T)).hom ▷ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocUnit ((y₁ ⊗ y₂) ⊗ r) Y T).hom ⊗≫ (assoc ((y₁ ⊗ y₂) ⊗ r) Y T) ◁ ((whiskerRightEquivUnit (assocUnit y₁ y₂ r) (Y ⊗ T)).hom ▷ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ⊗≫
          (((assoc ((y₁ ⊗ y₂) ⊗ r) Y T) ≫ (assoc y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T))) ◁ ((srcNestCounit y₁ y₂ r (Y ⊗ T)).inv ▷ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ≫
            ((assoc ((y₁ ⊗ y₂) ⊗ r) Y T) ◁ (tensorIdRight (assoc y₁ y₂ r) Y T).inv ≫ (assocNat (assoc y₁ y₂ r) (𝟙 Y) (𝟙 T)).inv) ▷ (((srcNest y₁ y₂ r (Y ⊗ T)) ≫ (srcNestInv y₁ y₂ r (Y ⊗ T))) ≫ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)))) ⊗≫
          ((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ ((nestAssoc y₁ y₂ r Y T).inv ▷ ((srcNestInv y₁ y₂ r (Y ⊗ T)) ≫ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)))) ⊗≫ (((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc y₁ (y₂ ⊗ r) Y ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r Y)) ⊗ₘ 𝟙 T) ≫ ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T)))) ◁ ((pentRev y₁ y₂ r (Y ⊗ T)).hom ▷ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (assocUnit ((y₁ ⊗ y₂) ⊗ r) Y T).hom ⊗≫ (assoc ((y₁ ⊗ y₂) ⊗ r) Y T) ◁ ((whiskerRightEquivUnit (assocUnit y₁ y₂ r) (Y ⊗ T)).hom ▷ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ⊗≫ ((assoc ((y₁ ⊗ y₂) ⊗ r) Y T) ≫ (assoc y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T))) ◁ ((srcNestCounit y₁ y₂ r (Y ⊗ T)).inv ▷ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ⊗≫
          ((((assoc ((y₁ ⊗ y₂) ⊗ r) Y T) ◁ (tensorIdRight (assoc y₁ y₂ r) Y T).inv ≫ (assocNat (assoc y₁ y₂ r) (𝟙 Y) (𝟙 T)).inv) ▷ (srcNest y₁ y₂ r (Y ⊗ T)) ≫ (α_ ((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) (assoc (y₁ ⊗ (y₂ ⊗ r)) Y T) (srcNest y₁ y₂ r (Y ⊗ T))).hom ≫ ((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (nestAssoc y₁ y₂ r Y T).inv ≫
            (α_ ((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) (srcNest y₁ y₂ r Y ⊗ₘ 𝟙 T) ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T)))).inv) ▷ (((𝟙 y₁ ⊗ₘ assocInv y₂ r (Y ⊗ T)) ≫ (assocInv y₁ (y₂ ⊗ r) (Y ⊗ T) ≫ (assocInv y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T)))) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ≫ ((((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (srcNest y₁ y₂ r Y ⊗ₘ 𝟙 T)) ≫ ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T)))) ◁ ((pentRev y₁ y₂ r (Y ⊗ T)).hom ▷ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocUnit ((y₁ ⊗ y₂) ⊗ r) Y T).hom ⊗≫ (assoc ((y₁ ⊗ y₂) ⊗ r) Y T) ◁ ((whiskerRightEquivUnit (assocUnit y₁ y₂ r) (Y ⊗ T)).hom ▷ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ⊗≫ ((assoc ((y₁ ⊗ y₂) ⊗ r) Y T) ≫ (assoc y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T))) ◁ ((srcNestCounit y₁ y₂ r (Y ⊗ T)).inv ▷ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T)) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ⊗≫
          ((((assoc ((y₁ ⊗ y₂) ⊗ r) Y T) ≫ (assoc y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T))) ≫ (srcNest y₁ y₂ r (Y ⊗ T))) ◁ ((pentRev y₁ y₂ r (Y ⊗ T)).hom ▷ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ≫ (((assoc ((y₁ ⊗ y₂) ⊗ r) Y T) ◁ (tensorIdRight (assoc y₁ y₂ r) Y T).inv ≫ (assocNat (assoc y₁ y₂ r) (𝟙 Y) (𝟙 T)).inv) ▷ (srcNest y₁ y₂ r (Y ⊗ T)) ≫ (α_ ((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) (assoc (y₁ ⊗ (y₂ ⊗ r)) Y T) (srcNest y₁ y₂ r (Y ⊗ T))).hom ≫ ((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (nestAssoc y₁ y₂ r Y T).inv ≫
            (α_ ((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) (srcNest y₁ y₂ r Y ⊗ₘ 𝟙 T) ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T)))).inv) ▷ (((assocInv y₁ y₂ (r ⊗ (Y ⊗ T))) ≫ (assocInv (y₁ ⊗ y₂) r (Y ⊗ T))) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (assocUnit ((y₁ ⊗ y₂) ⊗ r) Y T).hom ⊗≫
          (assoc ((y₁ ⊗ y₂) ⊗ r) Y T) ◁ (((stA_ηF y₁ y₂ r (Y ⊗ T)).hom ≫ ((assoc y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T)) ≫ (assoc y₁ (y₂ ⊗ r) (Y ⊗ T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r (Y ⊗ T)))) ◁ ((α_ _ _ _).hom ≫ (pentRev y₁ y₂ r (Y ⊗ T)).hom)) ▷ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ⊗≫
          (((assoc ((y₁ ⊗ y₂) ⊗ r) Y T) ◁ (tensorIdRight (assoc y₁ y₂ r) Y T).inv ≫ (assocNat (assoc y₁ y₂ r) (𝟙 Y) (𝟙 T)).inv) ▷ (srcNest y₁ y₂ r (Y ⊗ T)) ≫ (α_ ((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) (assoc (y₁ ⊗ (y₂ ⊗ r)) Y T) (srcNest y₁ y₂ r (Y ⊗ T))).hom ≫ ((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (nestAssoc y₁ y₂ r Y T).inv ≫
            (α_ ((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) (srcNest y₁ y₂ r Y ⊗ₘ 𝟙 T) ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T)))).inv) ▷ (((assocInv y₁ y₂ (r ⊗ (Y ⊗ T))) ≫ (assocInv (y₁ ⊗ y₂) r (Y ⊗ T))) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ⊗≫ 𝟙 _ := by
        simp only [stA_ηF, stA_srcNestCounit_inv, compUnit₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight, Category.id_comp, Category.comp_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (assocUnit ((y₁ ⊗ y₂) ⊗ r) Y T).hom ⊗≫
          (assoc ((y₁ ⊗ y₂) ⊗ r) Y T) ◁ (((compUnit₂ (assocUnit (y₁ ⊗ y₂) r (Y ⊗ T)) (assocUnit y₁ y₂ (r ⊗ (Y ⊗ T)))).hom ≫ (pentagonator y₁ y₂ r (Y ⊗ T)).inv ▷ ((assocInv y₁ y₂ (r ⊗ (Y ⊗ T))) ≫ (assocInv (y₁ ⊗ y₂) r (Y ⊗ T)))) ▷ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ⊗≫
          (((assoc ((y₁ ⊗ y₂) ⊗ r) Y T) ◁ (tensorIdRight (assoc y₁ y₂ r) Y T).inv ≫ (assocNat (assoc y₁ y₂ r) (𝟙 Y) (𝟙 T)).inv) ▷ (srcNest y₁ y₂ r (Y ⊗ T)) ≫ (α_ ((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) (assoc (y₁ ⊗ (y₂ ⊗ r)) Y T) (srcNest y₁ y₂ r (Y ⊗ T))).hom ≫ ((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ◁ (nestAssoc y₁ y₂ r Y T).inv ≫
            (α_ ((assoc y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) (srcNest y₁ y₂ r Y ⊗ₘ 𝟙 T) ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T)))).inv) ▷ (((assocInv y₁ y₂ (r ⊗ (Y ⊗ T))) ≫ (assocInv (y₁ ⊗ y₂) r (Y ⊗ T))) ≫ (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ⊗≫ 𝟙 _ := by
        rw [stA_pentRev_demate]
    _ = _ := by
        simp only [stA_axL, tensorLeftIso₃₂, nestAssoc, tlWhisk, PrelaxFunctor.map₂Iso_inv,
          Iso.prod_inv, compUnit₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight, Category.id_comp, Category.comp_id]
        bicategory

private theorem stA_R_demate :
    (whiskerRightEquivUnit (stA_ηF y₁ y₂ r Y) T).hom ≫
      stA_F₁ ◁ ((tensorRightComp (srcNestInv y₁ y₂ r Y) (assocInv y₁ y₂ r ⊗ₘ 𝟙 Y) T).inv ≫
        (Iso.refl ((srcNestInv y₁ y₂ r Y ⊗ₘ 𝟙 T) ≫ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≪⊗≫
      whiskerLeftIso (srcNestInv y₁ y₂ r Y ⊗ₘ 𝟙 T)
        (whiskerRightIso (assocUnit (y₁ ⊗ (y₂ ⊗ r)) Y T) ((assocInv y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≪⊗≫
      whiskerLeftIso ((srcNestInv y₁ y₂ r Y ⊗ₘ 𝟙 T) ≫ assoc (y₁ ⊗ (y₂ ⊗ r)) Y T)
        ((assocInvNat (assocInv y₁ y₂ r) (𝟙 Y) (𝟙 T)).symm ≪≫
          whiskerRightIso (tensorIdRight (assocInv y₁ y₂ r) Y T) (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ≪⊗≫
      whiskerRightIso (nestAssocInv y₁ y₂ r Y T)
        ((assocInv y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T)) ≫ assocInv ((y₁ ⊗ y₂) ⊗ r) Y T) ≪⊗≫
      whiskerLeftIso (assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T)))
        (whiskerRightIso (pentRev y₁ y₂ r (Y ⊗ T)) (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ≪⊗≫
      Iso.refl ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T))) ≫
        assocInv y₁ y₂ (r ⊗ (Y ⊗ T)) ≫ assocInv (y₁ ⊗ y₂) r (Y ⊗ T) ≫ assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)).hom) =
    stA_common y₁ y₂ r Y T (stA_axL y₁ y₂ r Y T) := by
  rw [whiskerLeft_comp, ← Category.assoc, stA_R1, Category.assoc, ← whisker_exchange, ← Category.assoc, stA_R3,
    stA_common_eq]
  simp only [tensorRightComp₃, Iso.trans_hom, whiskerLeftIso_hom, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight, Category.id_comp, Category.comp_id]
  bicategory

end Master

end StAHelpers

/-- **(st_A) The `a•` letters of `sinkTop_core`: the associahedron on `(y₁, y₂, r, Y, T)` in the `a•`-form.** -/
theorem st_A (y₁ y₂ r Y T : B) :
    Iso.refl ((srcNestInv y₁ y₂ r Y ⊗ₘ 𝟙 T) ≫ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≪⊗≫
      (tensorRightComp (srcNestInv y₁ y₂ r Y) (assocInv y₁ y₂ r ⊗ₘ 𝟙 Y) T ≪≫
        trWhisk (α_ (𝟙 y₁ ⊗ₘ assocInv y₂ r Y) (assocInv y₁ (y₂ ⊗ r) Y) (assocInv y₁ y₂ r ⊗ₘ 𝟙 Y)) T ≪≫
        trWhisk (pentRev y₁ y₂ r Y) T ≪≫
        (tensorRightComp (assocInv y₁ y₂ (r ⊗ Y)) (assocInv (y₁ ⊗ y₂) r Y) T).symm) ≪⊗≫
      whiskerRightIso ((λ_ (assocInv y₁ y₂ (r ⊗ Y) ⊗ₘ 𝟙 T)).symm ≪≫
          whiskerRightIso (assocUnit y₁ (y₂ ⊗ (r ⊗ Y)) T) (assocInv y₁ y₂ (r ⊗ Y) ⊗ₘ 𝟙 T) ≪⊗≫
          whiskerLeftIso (assoc y₁ (y₂ ⊗ (r ⊗ Y)) T)
            (whiskerRightIso (whiskerLeftEquivUnit y₁ (assocUnit y₂ (r ⊗ Y) T))
              (assocInv y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (assocInv y₁ y₂ (r ⊗ Y) ⊗ₘ 𝟙 T))) ≪⊗≫
          whiskerLeftIso (assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T)) (pentRev y₁ y₂ (r ⊗ Y) T))
        (assocInv (y₁ ⊗ y₂) r Y ⊗ₘ 𝟙 T) ≪⊗≫
      whiskerLeftIso ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T)) ≫ assocInv y₁ y₂ ((r ⊗ Y) ⊗ T))
        (st_pent (y₁ ⊗ y₂) r Y T) ≪⊗≫
      whiskerLeftIso (assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T))
        (whiskerRightIso
          (whiskerLeftIso (assocInv y₁ y₂ ((r ⊗ Y) ⊗ T)) (tensorIdLeft y₁ y₂ (assoc r Y T)).symm ≪≫
            (assocInvNat (𝟙 y₁) (𝟙 y₂) (assoc r Y T)).symm)
          (assocInv (y₁ ⊗ y₂) r (Y ⊗ T) ≫ assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ≪⊗≫
      Iso.refl ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T))) ≫
        assocInv y₁ y₂ (r ⊗ (Y ⊗ T)) ≫ assocInv (y₁ ⊗ y₂) r (Y ⊗ T) ≫ assocInv ((y₁ ⊗ y₂) ⊗ r) Y T) =
    Iso.refl ((srcNestInv y₁ y₂ r Y ⊗ₘ 𝟙 T) ≫ ((assocInv y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≪⊗≫
      whiskerLeftIso (srcNestInv y₁ y₂ r Y ⊗ₘ 𝟙 T)
        (whiskerRightIso (assocUnit (y₁ ⊗ (y₂ ⊗ r)) Y T) ((assocInv y₁ y₂ r ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≪⊗≫
      whiskerLeftIso ((srcNestInv y₁ y₂ r Y ⊗ₘ 𝟙 T) ≫ assoc (y₁ ⊗ (y₂ ⊗ r)) Y T)
        ((assocInvNat (assocInv y₁ y₂ r) (𝟙 Y) (𝟙 T)).symm ≪≫
          whiskerRightIso (tensorIdRight (assocInv y₁ y₂ r) Y T) (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ≪⊗≫
      whiskerRightIso (nestAssocInv y₁ y₂ r Y T)
        ((assocInv y₁ y₂ r ⊗ₘ 𝟙 (Y ⊗ T)) ≫ assocInv ((y₁ ⊗ y₂) ⊗ r) Y T) ≪⊗≫
      whiskerLeftIso (assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T)))
        (whiskerRightIso (pentRev y₁ y₂ r (Y ⊗ T)) (assocInv ((y₁ ⊗ y₂) ⊗ r) Y T)) ≪⊗≫
      Iso.refl ((assoc y₁ (y₂ ⊗ (r ⊗ Y)) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ (r ⊗ Y) T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc r Y T))) ≫
        assocInv y₁ y₂ (r ⊗ (Y ⊗ T)) ≫ assocInv (y₁ ⊗ y₂) r (Y ⊗ T) ≫ assocInv ((y₁ ⊗ y₂) ⊗ r) Y T) := by
  have hL := stA_L_demate y₁ y₂ r Y T
  have hR := stA_R_demate y₁ y₂ r Y T
  rw [stA_ax] at hR
  have h₁ := hL.trans hR.symm
  rw [cancel_epi] at h₁
  have h₂ := whiskerLeft_injective_of_counit (whiskerRightEquivCounit (stA_εF y₁ y₂ r Y) T) h₁
  rw [cancel_epi] at h₂
  exact Iso.ext h₂

end

end MonoidalBicategory

end Cattrace
