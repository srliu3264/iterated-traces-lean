import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenMirrorShift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenMirrorShiftTensorLeft
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairMirrorNatural2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCellsNatural
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevCells
import Cattrace.Bicategory.EquivalenceCancelSection
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Syllepsis
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitLayer
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitNatComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocInvNatSymmVmateWeak
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps

/-!
# The evaluator shift along `a_{X,Y,Z}` (Shift 3): `evalGenMirror (a ⊙ u) g` in letters

For the evaluation link (`EVAL_LINK_PLAN.md` §5e, the third evaluator-shift brick). `evalGen_comp_evaluator_shift_mirror` (EvalGenShift)
reduces `evalGenMirror (a ≫ u) g` to `shiftCellMirror a g ▷ u`; here `shiftCellMirror (assocInv X Y Z) g` is read in rightB's letters (`shiftCell_assoc_mirror`):
`k6Gen X Y (R_Z)⁻¹`, `k6Gen X Y (U_Z ⊗ g)⁻¹`, the pentagonator backwards, and the window of `(Y, Z)` closed inside `U_X ⊗ (−)`
(`evalWindowMirror Y Z g⁻¹` through `tensorRightComp₃`/`tensorRightComp`): `evalGen_assoc_evaluator_mirror` (rightB's statement, byte-identical).

Content. (1) The 2-unitor axiom `unit_XYZI X Y Z` read backwards (`rightTwoUnitor_runitNat_assoc_inv_mirror`): `ρ_{X⊗Y,Z}⁻¹ ▷ a ⊙ R_a⁻¹` is
`k6Gen X Y (R_Z)⁻¹`, `π_{X,Y,Z,I}⁻¹`, `U_X ⊗ ρ_{Y,Z}⁻¹`, `ρ_{X,Y⊗Z}⁻¹`. (2) The pentagonator is natural in its last strand along `g`
(`pentagonator_isModif_unit_unit_rest_weak_mirror`, the weak twin of `SlotUnitForms.Modif.pentagonator_isModif_unit_unit_rest`, stated with
`k6Gen` for its `slotKappa`): the letters `blockInterchange a g`, `k6Gen X (Y⊗Z) g`, `U_X ⊗ k6Gen Y Z g` against `k6Gen (X⊗Y) Z g`,
`k6Gen X Y (U_Z ⊗ g)` — from `pentRev_isModif` at `(U_X, U_Y, U_Z, g)` with the unit constraints pushed through (`assocNat_natural₁/₂`,
`assocInvNat_id_id_id_conj`, the postNat calculus; `pentagonator_natural₄_k16_mirror`, `_inv` in hom form). (3) The window of `(Y, Z)` under
`U_X ⊗ (−)` in letters (`tensorLeftComp₃_evalWindow_inv_mirror`: the pseudofunctor laws of `X ⊗ −`, `tensorRight`, read on `⊗` of pairs).
Binders: the weakest class that has the cells. G2 hand et, 2026-11-14.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Struct

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The source 1-cell of `pentRev` at `(X, Y, Z, W)`: `(U_X ⊗ a•) ⊙ a• ⊙ (a• ⊗ U_W)` (the mirror of `pentSrc W Z Y X`). -/
abbrev pentRevSrc (X Y Z W : B) : X ⊗ (Y ⊗ (Z ⊗ W)) ⟶ ((X ⊗ Y) ⊗ Z) ⊗ W :=
  (𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)

/-- The target 1-cell of `pentRev` at `(X, Y, Z, W)`: `a• ⊙ a•` (the mirror of `pentTgt W Z Y X`). -/
abbrev pentRevTgt (X Y Z W : B) : X ⊗ (Y ⊗ (Z ⊗ W)) ⟶ ((X ⊗ Y) ⊗ Z) ⊗ W :=
  assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W

/-- `whiskerNatRight f` of a square whose entering 1-cell is rewritten by `φ`: the rewriting passes through `⊗` as `U_f ⊗ φ`
(the weak-binder twin of `SlotUnitForms.Modif.whiskerNatLeft_whiskerRightIso`, same proof). -/
theorem whiskerNatLeft_whiskerRightIso_weak_mirror {A A' : B} (f : A ⟶ A') {X X' Y Y' : B} {x₀ x : X ⟶ X'} (φ : x₀ ≅ x)
    {s' : X' ⟶ Y'} {s : X ⟶ Y} {y : Y ⟶ Y'} (n : x ≫ s' ≅ s ≫ y) :
    whiskerNatRight (whiskerRightIso φ s' ≪≫ n) f =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod φ (Iso.refl f))) (s' ⊗ₘ 𝟙 A') ≪≫ whiskerNatRight n f := by
  rw [whiskerNatRight_eq_postNat, whiskerNatRight_eq_postNat, postNat_whiskerRight]
  congr 1
  ext
  all_goals
    simp only [Iso.trans_hom, Iso.prod_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.refl_hom,
      CategoryTheory.prod_comp_fst, CategoryTheory.prod_comp_snd]
    simp

end Struct

section Weak

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

variable (z₁ z₂ r : B) {T T' : B} (t : T ⟶ T')

/-- The square of `a_{z₁⊗z₂,r}` at `t` on the rest, the entering 1-cell written on `U_{(z₁⊗z₂)⊗r}` instead of `(U ⊗ U) ⊗ U`:
the unit constraint `ι_{z₁,z₂}` moves to the output (`k6Gen (z₁⊗z₂) r t⁻¹` for `slotKappa`; the weak twin of
`SlotUnitForms.Modif.slotKappa_assocNat_conj`, by `assocNat_natural₁`). -/
theorem k16Gen_symm_assocNat_conj_mirror :
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl t) (unitLeftNest r z₂ z₁).symm)) (assocInv T' r (z₂ ⊗ z₁)) ≪≫
        assocInvNat t (𝟙 r) (𝟙 z₂ ⊗ₘ 𝟙 z₁) =
      (k6Gen t r (z₂ ⊗ z₁)).symm ≪≫ whiskerLeftIso (assocInv T r (z₂ ⊗ z₁)) (tensorIdRight (t ⊗ₘ 𝟙 r) z₂ z₁).symm := by
  rw [k16GenMirror_symm_eq]
  ext
  have h := assocInvNat_natural₃_weak t (𝟙 r) (h := 𝟙 (z₂ ⊗ z₁)) (h' := 𝟙 z₂ ⊗ₘ 𝟙 z₁) ((tensorFun B).mapId (z₂, z₁)).inv
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.trans_inv, tensorIdRight, unitLeftNest,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    Category.assoc]
  rw [show (𝟙 t ×ₘ (((tensorFun B).mapId (r, z₂ ⊗ z₁)).inv ≫
        (tensorFun B).map₂ (𝟙 (𝟙 r) ×ₘ ((tensorFun B).mapId (z₂, z₁)).inv))) =
      (𝟙 t ×ₘ ((tensorFun B).mapId (r, z₂ ⊗ z₁)).inv) ≫
        (𝟙 t ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 r) ×ₘ ((tensorFun B).mapId (z₂, z₁)).inv)) from
      Prod.ext (Category.comp_id _).symm rfl,
    PrelaxFunctor.map₂_comp, comp_whiskerRight, Category.assoc, h]

/-- The square of `a_{z₁,z₂⊗r}` at `t` on the rest, the entering 1-cell written on `U_{z₁⊗(z₂⊗r)}` instead of `U ⊗ (U ⊗ U)`:
the unit constraint moves to the output (the weak twin of `SlotUnitForms.Modif.slotKappa_nest_conj`, by `assocNat_natural₂`). -/
theorem k16Gen_symm_nest_conj_mirror :
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl t) (unitRightNest r z₂ z₁).symm)) (assocInv T' (r ⊗ z₂) z₁) ≪≫
        assocInvNat t (𝟙 r ⊗ₘ 𝟙 z₂) (𝟙 z₁) =
      (k6Gen t (r ⊗ z₂) z₁).symm ≪≫ whiskerLeftIso (assocInv T (r ⊗ z₂) z₁) ((tensorFun B).map₂Iso (Iso.prod (tensorIdRight t r z₂).symm (Iso.refl (𝟙 z₁)))) := by
  rw [k16GenMirror_symm_eq]
  ext
  have h := assocInvNat_natural₂ t (g := 𝟙 (r ⊗ z₂)) (g' := 𝟙 r ⊗ₘ 𝟙 z₂) ((tensorFun B).mapId (r, z₂)).inv (𝟙 z₁)
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.trans_inv, unitRightNest,
    tensorIdRight, tensorIdLeft, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom,
    Iso.refl_inv, Category.assoc]
  rw [show (𝟙 t ×ₘ (((tensorFun B).mapId (r ⊗ z₂, z₁)).inv ≫
        (tensorFun B).map₂ (((tensorFun B).mapId (r, z₂)).inv ×ₘ 𝟙 (𝟙 z₁)))) =
      (𝟙 t ×ₘ ((tensorFun B).mapId (r ⊗ z₂, z₁)).inv) ≫
        (𝟙 t ×ₘ (tensorFun B).map₂ (((tensorFun B).mapId (r, z₂)).inv ×ₘ 𝟙 (𝟙 z₁))) from
      Prod.ext (Category.comp_id _).symm rfl,
    PrelaxFunctor.map₂_comp, comp_whiskerRight, Category.assoc, h]

/-- The square `a_{(U,U,U)} ⊗ t` of `a ⊗ U` at `t` on the rest, its 1-cells written on `U_{(z₁⊗z₂)⊗r}` and `U_{z₁⊗(z₂⊗r)}`
through the nested unit constraints: `blockInterchange a t` (the weak twin of `SlotUnitForms.Modif.whiskerNatRight_assocNat_id_conj`,
by `assocInvNat_id_id_id_conj` and `blockInterchange_eq_interchanger_symm_weak_mirror`). -/
theorem whiskerNatRight_assocNat_id_conj_weak_mirror :
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl t) (unitLeftNest r z₂ z₁).symm)) (𝟙 T' ⊗ₘ assocInv r z₂ z₁) ≪≫
        whiskerNatLeft t (assocInvNat (𝟙 r) (𝟙 z₂) (𝟙 z₁)) =
      (blockInterchange t (assocInv r z₂ z₁)).symm ≪≫
        whiskerLeftIso (𝟙 T ⊗ₘ assocInv r z₂ z₁) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl t) (unitRightNest r z₂ z₁).symm)) := by
  rw [whiskerNatLeft_eq_postNat, blockInterchange_eq_interchanger_symm_weak_mirror, interchanger_symm_eq_postNat_mirror, Iso.symm_symm_eq, postNat_whiskerRight,
    postNat_whiskerLeft, assocInvNat_id_id_id_conj]
  congr 1
  ext
  all_goals
    simp only [Iso.trans_hom, Iso.prod_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.refl_hom]
    simp

/-- The two squares of the re-nesting `a ⊙ (U ⊗ a)` at `t` on the rest, the entering 1-cell written on `U_{z₁⊗(z₂⊗r)}`:
`k6Gen z₁ (z₂⊗r) t⁻¹` then `U ⊗ k6Gen z₂ r t⁻¹` (the weak twin of `SlotUnitForms.Modif.nestNat_conj`). -/
theorem nestNat_conj_weak_mirror :
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl t) (unitRightNest r z₂ z₁).symm))
        (assocInv T' (r ⊗ z₂) z₁ ≫ (assocInv T' r z₂ ⊗ₘ 𝟙 z₁)) ≪≫
        compNat (assocInvNat t (𝟙 r ⊗ₘ 𝟙 z₂) (𝟙 z₁)) (whiskerNatRight (assocInvNat t (𝟙 r) (𝟙 z₂)) (𝟙 z₁)) =
      compNat (k6Gen t (r ⊗ z₂) z₁).symm (whiskerNatRight (k6Gen t r z₂).symm (𝟙 z₁)) := by
  rw [compNat_whiskerRight, k16Gen_symm_nest_conj_mirror, compNat_conj_middle, k16GenMirror_symm_eq z₂ r t,
    whiskerNatLeft_whiskerRightIso_weak_mirror]

/-- The source square of the pentagonator at `(U_{z₁}, U_{z₂}, U_r, t)`, its 1-cell written on `U_{(z₁⊗z₂)⊗r}`: the pasting of
`blockInterchange a t` with the two squares of the re-nesting (the weak twin of `SlotUnitForms.Modif.pentSrcNat_unit_unit_rest`). -/
theorem pentSrcNat_unit_unit_rest_weak_mirror :
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl t) (unitLeftNest r z₂ z₁).symm)) (pentRevSrc T' r z₂ z₁) ≪≫
        pentRevSrcNat t (𝟙 r) (𝟙 z₂) (𝟙 z₁) =
      compNat (blockInterchange t (assocInv r z₂ z₁)).symm
        (compNat (k6Gen t (r ⊗ z₂) z₁).symm (whiskerNatRight (k6Gen t r z₂).symm (𝟙 z₁))) := by
  unfold pentRevSrcNat
  rw [compNat_whiskerRight, whiskerNatRight_assocNat_id_conj_weak_mirror, compNat_conj_middle, nestNat_conj_weak_mirror]

/-- The target square of the pentagonator at `(U_{z₁}, U_{z₂}, U_r, t)`, its 1-cell written on `U_{(z₁⊗z₂)⊗r}`: the pasting of
`k6Gen (z₁⊗z₂) r t⁻¹` with `k6Gen z₁ z₂ (U_r ⊗ t)⁻¹` (the weak twin of `SlotUnitForms.Modif.pentTgtNat_unit_unit_rest`). -/
theorem pentTgtNat_unit_unit_rest_weak_mirror :
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl t) (unitLeftNest r z₂ z₁).symm)) (pentRevTgt T' r z₂ z₁) ≪≫
        pentRevTgtNat t (𝟙 r) (𝟙 z₂) (𝟙 z₁) =
      compNat (k6Gen t r (z₂ ⊗ z₁)).symm (k6Gen (t ⊗ₘ 𝟙 r) z₂ z₁).symm := by
  unfold pentRevTgtNat
  rw [compNat_whiskerRight, k16Gen_symm_assocNat_conj_mirror, compNat_conj_middle, k16GenMirror_symm_eq z₁ z₂ (t ⊗ₘ 𝟙 r)]

/-- **The pentagonator is natural in its last strand** at the identity letters `U_{z₁}`, `U_{z₂}`, `U_r`, the 1-cell written on
`U_{(z₁⊗z₂)⊗r}`, in `k6Gen` letters (the weak twin of `SlotUnitForms.Modif.pentagonator_isModif_unit_unit_rest`). -/
theorem pentagonator_isModif_unit_unit_rest_weak_mirror :
    IsModif (compNat (blockInterchange t (assocInv r z₂ z₁)).symm
        (compNat (k6Gen t (r ⊗ z₂) z₁).symm (whiskerNatRight (k6Gen t r z₂).symm (𝟙 z₁))))
      (compNat (k6Gen t r (z₂ ⊗ z₁)).symm (k6Gen (t ⊗ₘ 𝟙 r) z₂ z₁).symm)
      (pentRev T' r z₂ z₁).hom (pentRev T r z₂ z₁).hom := by
  have h := (pentRev_isModif_weak t (𝟙 r) (𝟙 z₂) (𝟙 z₁)).preWhisker
    ((tensorFun B).map₂Iso (Iso.prod (Iso.refl t) (unitLeftNest r z₂ z₁).symm))
  rwa [pentSrcNat_unit_unit_rest_weak_mirror, pentTgtNat_unit_unit_rest_weak_mirror] at h

variable (X Y Z : B) {A : B} (g : A ⟶ unitObj B)

/-- **The pentagonator is natural in its last strand along `g`**, in hom form (`pentagonator_isModif_unit_unit_rest_weak_mirror` unfolded):
`(U_{(X⊗Y)⊗Z} ⊗ g) ◁ π_I ; k6Gen (X⊗Y) Z g⁻¹ ; k6Gen X Y (U_Z ⊗ g)⁻¹ = blockInterchange a g ; k6Gen X (Y⊗Z) g⁻¹ ; U_X ⊗ k6Gen Y Z g⁻¹ ; π_A`. -/
theorem pentagonator_natural₄_k16_mirror :
    (g ⊗ₘ 𝟙 (Z ⊗ (Y ⊗ X))) ◁ (pentRev (unitObj B) Z Y X).hom ≫
        ((α_ _ _ _).inv ≫ (k6Gen g Z (Y ⊗ X)).inv ▷ assocInv (unitObj B ⊗ Z) Y X ≫ (α_ _ _ _).hom ≫
          assocInv A Z (Y ⊗ X) ◁ (k6Gen (g ⊗ₘ 𝟙 Z) Y X).inv ≫ (α_ _ _ _).inv) =
      ((α_ _ _ _).inv ≫ (blockInterchange g (assocInv Z Y X)).inv ▷ (assocInv (unitObj B) (Z ⊗ Y) X ≫ (assocInv (unitObj B) Z Y ⊗ₘ 𝟙 X)) ≫
          (α_ _ _ _).hom ≫
          (𝟙 A ⊗ₘ assocInv Z Y X) ◁ ((α_ _ _ _).inv ≫ (k6Gen g (Z ⊗ Y) X).inv ▷ (assocInv (unitObj B) Z Y ⊗ₘ 𝟙 X) ≫ (α_ _ _ _).hom ≫
            assocInv A (Z ⊗ Y) X ◁ (whiskerNatRight (k6Gen g Z Y).symm (𝟙 X)).hom ≫ (α_ _ _ _).inv) ≫
          (α_ _ _ _).inv) ≫
        (pentRev A Z Y X).hom ▷ (((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) := by
  have h := pentagonator_isModif_unit_unit_rest_weak_mirror X Y Z g
  unfold IsModif at h
  simpa only [compNat_hom, Iso.symm_hom] using h

/-- `pentagonator_natural₄_k16_mirror` read backwards (the form the shift uses): `k6Gen (X⊗Y) Z g ; (U ⊗ g) ◁ π_I⁻¹ ; blockInterchange a g ;
k6Gen X (Y⊗Z) g⁻¹` is `k6Gen X Y (U_Z ⊗ g)⁻¹ ; π_A⁻¹ ; U_X ⊗ k6Gen Y Z g`. -/
theorem pentagonator_natural₄_k16_inv_mirror :
    (k6Gen g Z (Y ⊗ X)).hom ▷ assocInv (unitObj B ⊗ Z) Y X ≫ (α_ _ _ _).hom ≫
        (g ⊗ₘ 𝟙 (Z ⊗ (Y ⊗ X))) ◁ (pentRev (unitObj B) Z Y X).inv ≫ (α_ _ _ _).inv ≫
        (blockInterchange g (assocInv Z Y X)).inv ▷ (assocInv (unitObj B) (Z ⊗ Y) X ≫ (assocInv (unitObj B) Z Y ⊗ₘ 𝟙 X)) ≫
        (α_ _ _ _).hom ≫
        (𝟙 A ⊗ₘ assocInv Z Y X) ◁ ((α_ _ _ _).inv ≫ (k6Gen g (Z ⊗ Y) X).inv ▷ (assocInv (unitObj B) Z Y ⊗ₘ 𝟙 X) ≫ (α_ _ _ _).hom) =
      (α_ _ _ _).hom ≫ assocInv A Z (Y ⊗ X) ◁ (k6Gen (g ⊗ₘ 𝟙 Z) Y X).inv ≫ (α_ _ _ _).inv ≫
        (pentRev A Z Y X).inv ▷ (((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (α_ _ _ _).hom ≫
        (𝟙 A ⊗ₘ assocInv Z Y X) ◁ ((α_ _ _ _).hom ≫ assocInv A (Z ⊗ Y) X ◁ (whiskerNatRight (k6Gen g Z Y).symm (𝟙 X)).inv) := by
  have hP := pentagonator_natural₄_k16_mirror X Y Z g
  rw [← cancel_epi ((g ⊗ₘ 𝟙 (Z ⊗ (Y ⊗ X))) ◁ (pentRev (unitObj B) Z Y X).hom ≫ (α_ _ _ _).inv ≫
    (k6Gen g Z (Y ⊗ X)).inv ▷ assocInv (unitObj B ⊗ Z) Y X)]
  simp only [Category.assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc]
  rw [reassoc_of% hP]
  simp only [hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv, Category.comp_id]

/-! ### Private helpers for `rightTwoUnitor_runitNat_assoc_inv_mirror` (G3 hand DC, 2026-11-15): the axiom `unit_IYZW` transported along
every `a`-edge by the vertical-mate calculus (`IsModif.vmate`, `vmate_compNat`, `IsModif.fullMate_vmate_counit`, `IsModif.varTgtFirst`). -/

/-- (L) `L_{a•}` is the vertical mate of `L_a` along `U_I ⊗ a ⊣ U_I ⊗ a•` and `a ⊣ a•` (the L-twin of SinkUnitCarry's
`runitNat_assocInv_eq`). -/
private theorem lunitNat_assocInv_eq_vmate_dc (P Q R : B) :
    lunitNat (assocInv P Q R) =
      vmate (whiskerLeftEquivCounit (unitObj B) (assocCounit P Q R)) (assocUnit P Q R) (lunitNat (assoc P Q R)) := by
  have hn := DualPair.lunitNat_natural (assocCounit P Q R).hom
  rw [lunitNat_comp_hom, lunitNat_id] at hn
  simp only [unitSwapIso_hom, Iso.refl_inv, whiskerLeft_id, Category.comp_id, Category.assoc] at hn
  have hT : assocInv P Q R ◁ (assocUnit P Q R).hom ⊗≫ (assocCounit P Q R).hom ▷ assocInv P Q R =
      (ρ_ (assocInv P Q R)).hom ≫ (λ_ (assocInv P Q R)).inv :=
    ((assocEquiv B).app (P, Q, R)).right_triangle_hom
  apply eq_vmate_of_whiskerRight _ _ (assocCounit P Q R) hT
  simp only [whiskerLeftEquivCounit, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    comp_whiskerRight, Category.assoc]
  rw [hn]
  simp

/-- (K) the vertical mate of the `a`-form square of `assocNat (L_P) U U` with the unit constraint is `k6Gen (L_P) Q R`. -/
private theorem vmate_assocNat_lunit_eq_k6Gen_dc (P Q R : B) :
    vmate (assocCounit (unitObj B ⊗ P) Q R) (assocUnit P Q R)
      (whiskerLeftIso (assoc (unitObj B ⊗ P) Q R) (tensorIdRight (lunit P) Q R).symm ≪≫
        (assocNat (lunit P) (𝟙 Q) (𝟙 R)).symm) =
      k6Gen (lunit P) Q R := by
  rw [vmate_whiskerLeftIso_trans, ← assocInvNat_symm_eq_vmate_weak, Iso.symm_symm_eq]
  rfl

/-- (A) Stay's left-unitor axiom `unit_IYZW P Q R` as a modification identity along `a_{I⊗P,Q,R}`, `a_{P,Q,R}`. -/
private theorem unit_IYZW_isModif_dc (P Q R : B) :
    IsModif (compNat ((pentagonator (unitObj B) P Q R).symm ≪≫ (α_ _ _ _).symm) (lunitNat (assoc P Q R)))
      (whiskerLeftIso (assoc (unitObj B ⊗ P) Q R) (tensorIdRight (lunit P) Q R).symm ≪≫
        (assocNat (lunit P) (𝟙 Q) (𝟙 R)).symm)
      (leftTwoUnitor P (Q ⊗ R)).inv
      ((α_ _ _ _).hom ≫ (assoc (unitObj B) P Q ⊗ₘ 𝟙 R) ◁ (leftTwoUnitor (P ⊗ Q) R).inv ≫
        (tensorRightIso₁₂ (leftTwoUnitor P Q) R).inv) := by
  have h := unit_IYZW P Q R
  simp only [bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    Category.id_comp, Category.comp_id, Bicategory.id_whiskerRight] at h
  unfold IsModif
  simp only [compNat_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc, comp_whiskerRight]
  rw [← cancel_epi ((pentagonator (unitObj B) P Q R).hom ▷ lunit (P ⊗ Q ⊗ R) ≫
    (α_ (assoc (unitObj B ⊗ P) Q R) (assoc (unitObj B) P (Q ⊗ R)) (lunit (P ⊗ Q ⊗ R))).hom)]
  simp only [Category.assoc]
  rw [reassoc_of% h]
  simp only [Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id,
    Category.comp_id]
  bicategory

/-- (V') the a-form axiom mated vertically along `a_{I⊗P,Q,R} ⊣ a•` and `a_{P,Q,R} ⊣ a•`: the squares are now the half-mated
pentagon `eN` pasted with `L_{a•}`, against `k6Gen (L_P) Q R`; the two unitor components are exchanged. -/
private theorem unit_IYZW_assocInv_isModif_dc (P Q R : B) :
    IsModif
      (compNat (vmate (assocCounit (unitObj B ⊗ P) Q R) (whiskerLeftEquivUnit (unitObj B) (assocUnit P Q R))
          ((pentagonator (unitObj B) P Q R).symm ≪≫ (α_ _ _ _).symm))
        (lunitNat (assocInv P Q R)))
      (k6Gen (lunit P) Q R)
      (tensorRightIso₁₂ (leftTwoUnitor P Q) R ≪≫ whiskerLeftIso (assoc (unitObj B) P Q ⊗ₘ 𝟙 R) (leftTwoUnitor (P ⊗ Q) R) ≪≫
        (α_ _ _ _).symm).inv
      (leftTwoUnitor P (Q ⊗ R)).inv := by
  have hT : (whiskerLeftEquivUnit (unitObj B) (assocUnit P Q R)).hom ▷ (𝟙 (unitObj B) ⊗ₘ assoc P Q R) ⊗≫
      (𝟙 (unitObj B) ⊗ₘ assoc P Q R) ◁ (whiskerLeftEquivCounit (unitObj B) (assocCounit P Q R)).hom =
      (λ_ _).hom ≫ (ρ_ _).inv :=
    left_triangle_comp_of_explicit _ _ (whiskerLeftEquiv_left_triangle (unitObj B) _ _
      (Pseudofunctor.AdjEquiv.app (assocEquiv B) (P, Q, R)).adj.left_triangle_explicit)
  have h := IsModif.vmate (assocCounit (unitObj B ⊗ P) Q R) (assocUnit P Q R) (unit_IYZW_isModif_dc P Q R)
  rw [vmate_compNat _ _ (whiskerLeftEquivUnit (unitObj B) (assocUnit P Q R))
    (whiskerLeftEquivCounit (unitObj B) (assocCounit P Q R)) hT, ← lunitNat_assocInv_eq_vmate_dc,
    vmate_assocNat_lunit_eq_k6Gen_dc] at h
  simpa only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, Category.assoc] using h

/-- (G, generic) the inverse of a full reversal is the full reversal of the inverse along the exchanged data
(`fullMate_whiskerRight_demate` for both, whiskering by `G` cancelled along the unit of `G`). -/
private theorem fullMate_symm_dc {C : Type*} [Bicategory C] {X Y : C} {F G : X ⟶ Y} {F' G' : Y ⟶ X}
    (εF : F' ≫ F ≅ 𝟙 Y) (ηF : 𝟙 X ≅ F ≫ F') (εG : G' ≫ G ≅ 𝟙 Y) (ηG : 𝟙 X ≅ G ≫ G')
    (triF : ηF.hom ▷ F ≫ (α_ F F' F).hom ≫ F ◁ εF.hom = (λ_ F).hom ≫ (ρ_ F).inv)
    (triG : ηG.hom ▷ G ≫ (α_ G G' G).hom ≫ G ◁ εG.hom = (λ_ G).hom ≫ (ρ_ G).inv) (Γ : F ≅ G) :
    (fullMate εF ηG Γ).symm = fullMate εG ηF Γ.symm := by
  have h₁ := fullMate_whiskerRight_demate εF ηG εG triG Γ
  have h₂ := fullMate_whiskerRight_demate εG ηF εF triF Γ.symm
  simp only [Iso.symm_hom] at h₂
  rw [← whisker_exchange_assoc] at h₁
  have e₁ : (fullMate εF ηG Γ).hom ▷ G = F' ◁ Γ.inv ≫ εF.hom ≫ εG.inv := by
    rw [← h₁]; simp
  have e₂ : (fullMate εG ηF Γ.symm).hom ▷ G = εG.hom ≫ εF.inv ≫ F' ◁ Γ.hom := by
    rw [← h₂]; simp
  have key : ((fullMate εF ηG Γ).hom ≫ (fullMate εG ηF Γ.symm).hom) ▷ G = (𝟙 F') ▷ G := by
    rw [comp_whiskerRight, e₁, e₂, id_whiskerRight]; simp
  have key' := congrArg (rightCancel ηG) key
  rw [rightCancel_whiskerRight, rightCancel_whiskerRight] at key'
  ext
  simp only [Iso.symm_hom]
  rw [← cancel_epi (fullMate εF ηG Γ).hom, Iso.hom_inv_id, key']

/-- (R) `− ⊗ U_R` carries the mate `λ• = varTgtFirst ε λ` (read backwards) to the mate of the images along the whiskered
counit (`map₂Iso_varTgtFirst_symm` at `tensorRight R`). -/
private theorem tensorRightIso₁₂_leftTwoUnitorAssocInv_symm_dc (P Q R : B) :
    tensorRightIso₁₂ (leftTwoUnitorAssocInv P Q).symm R =
      (varTgtFirst (whiskerRightEquivCounit (assocCounit (unitObj B) P Q) R)
        (tensorRightIso₁₂ (leftTwoUnitor P Q) R)).symm := by
  have h := map₂Iso_varTgtFirst_symm (tensorRight R) (assocCounit (unitObj B) P Q) (leftTwoUnitor P Q)
  simp only [tensorRight_mapComp_eq, tensorRight_mapId] at h
  exact h

/-- `pentRev` as the full reversal of the pentagonator (its source regrouped by `α`) along the `(s₁s₂)s₃`-grouped composite
counit `compCounit₂ (compCounit₂ (a_{X,Y,Z} ⊗ U_W) a_{X,Y⊗Z,W}) (U_X ⊗ a_{Y,Z,W})` and the target's `compUnit₂` (coherence: the
two groupings of the three-fold composite counit differ by associators of `B`). The same statement as G2/et's
`pentRev_eq_fullMate_compCounit₂_left`; if that lemma is in the module, delete this twin and cite it. -/
private theorem pentRev_eq_fullMate_compCounit₂_left_dc (X Y Z W : B) :
    pentRev X Y Z W =
      fullMate (compCounit₂ (compCounit₂ (whiskerRightEquivCounit (assocCounit X Y Z) W) (assocCounit X (Y ⊗ Z) W))
          (whiskerLeftEquivCounit X (assocCounit Y Z W)))
        (compUnit₂ (assocUnit (X ⊗ Y) Z W) (assocUnit X Y (Z ⊗ W)))
        (α_ (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W) (𝟙 X ⊗ₘ assoc Y Z W) ≪≫ pentagonator X Y Z W) := by
  ext
  simp only [pentRev, fullMate, compCounit₂, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- (T'') the axiom transported along every `a`-edge: `pentRev` pasted with `k6Gen (L_P) Q R` against `L_{a•}`, with the
components `λ•_{P,Q⊗R}` and the nest-mated `θ₁` (`IsModif.varTgtFirst` from `IsModif.fullMate_vmate_counit` at the pentagon
read backwards, and (V')). -/
private theorem unit_IYZW_pentRev_isModif_dc (P Q R : B) :
    IsModif (compNat (pentRev (unitObj B) P Q R) (k6Gen (lunit P) Q R)) (lunitNat (assocInv P Q R))
      (varTgtFirst (compCounit₂ (whiskerRightEquivCounit (assocCounit (unitObj B) P Q) R) (assocCounit (unitObj B) (P ⊗ Q) R))
        (tensorRightIso₁₂ (leftTwoUnitor P Q) R ≪≫ whiskerLeftIso (assoc (unitObj B) P Q ⊗ₘ 𝟙 R) (leftTwoUnitor (P ⊗ Q) R) ≪≫
          (α_ _ _ _).symm)).hom
      (leftTwoUnitorAssocInv P (Q ⊗ R)).hom := by
  have triIPQ := (Pseudofunctor.AdjEquiv.app (assocEquiv B) (unitObj B, P, Q)).adj.left_triangle_explicit
  have triIPQR := (Pseudofunctor.AdjEquiv.app (assocEquiv B) (unitObj B, P ⊗ Q, R)).adj.left_triangle_explicit
  have triPQR := (Pseudofunctor.AdjEquiv.app (assocEquiv B) (P, Q, R)).adj.left_triangle_explicit
  have triIPQR' := (Pseudofunctor.AdjEquiv.app (assocEquiv B) (unitObj B ⊗ P, Q, R)).adj.left_triangle_explicit
  have triIP_QR := (Pseudofunctor.AdjEquiv.app (assocEquiv B) (unitObj B, P, Q ⊗ R)).adj.left_triangle_explicit
  have tri_nest := compUnit₂_left_triangle _ _ _ _ (whiskerRightEquiv_left_triangle _ _ triIPQ R) triIPQR
  have hε := IsModif.fullMate_vmate_counit (assocCounit (unitObj B ⊗ P) Q R) (assocCounit (unitObj B) P (Q ⊗ R))
    (compUnit₂ (whiskerRightEquivUnit (assocUnit (unitObj B) P Q) R) (assocUnit (unitObj B) (P ⊗ Q) R))
    (whiskerLeftEquivUnit (unitObj B) (assocUnit P Q R))
    (compCounit₂ (whiskerRightEquivCounit (assocCounit (unitObj B) P Q) R) (assocCounit (unitObj B) (P ⊗ Q) R))
    (left_triangle_comp_of_explicit _ _ tri_nest) ((pentagonator (unitObj B) P Q R).symm ≪≫ (α_ _ _ _).symm)
  have hθ : IsModif (k6Gen (lunit P) Q R)
      (compNat (vmate (assocCounit (unitObj B ⊗ P) Q R) (whiskerLeftEquivUnit (unitObj B) (assocUnit P Q R))
          ((pentagonator (unitObj B) P Q R).symm ≪≫ (α_ _ _ _).symm))
        (lunitNat (assocInv P Q R)))
      (tensorRightIso₁₂ (leftTwoUnitor P Q) R ≪≫ whiskerLeftIso (assoc (unitObj B) P Q ⊗ₘ 𝟙 R) (leftTwoUnitor (P ⊗ Q) R) ≪≫
        (α_ _ _ _).symm).hom
      (leftTwoUnitor P (Q ⊗ R)).hom :=
    IsModif.symm
      (θ := (tensorRightIso₁₂ (leftTwoUnitor P Q) R ≪≫ whiskerLeftIso (assoc (unitObj B) P Q ⊗ₘ 𝟙 R) (leftTwoUnitor (P ⊗ Q) R) ≪≫
        (α_ _ _ _).symm).symm)
      (θ' := (leftTwoUnitor P (Q ⊗ R)).symm) (unit_IYZW_assocInv_isModif_dc P Q R)
  have h := IsModif.varTgtFirst hε hθ
  have hP : (fullMate (compCounit₂ (assocCounit (unitObj B ⊗ P) Q R) (assocCounit (unitObj B) P (Q ⊗ R)))
      (compUnit₂ (compUnit₂ (whiskerRightEquivUnit (assocUnit (unitObj B) P Q) R) (assocUnit (unitObj B) (P ⊗ Q) R))
        (whiskerLeftEquivUnit (unitObj B) (assocUnit P Q R)))
      ((pentagonator (unitObj B) P Q R).symm ≪≫ (α_ _ _ _).symm)).symm = pentRev (unitObj B) P Q R := by
    rw [fullMate_symm_dc (compCounit₂ (assocCounit (unitObj B ⊗ P) Q R) (assocCounit (unitObj B) P (Q ⊗ R)))
      (compUnit₂ (assocUnit (unitObj B ⊗ P) Q R) (assocUnit (unitObj B) P (Q ⊗ R)))
      (compCounit₂ (compCounit₂ (whiskerRightEquivCounit (assocCounit (unitObj B) P Q) R) (assocCounit (unitObj B) (P ⊗ Q) R))
        (whiskerLeftEquivCounit (unitObj B) (assocCounit P Q R)))
      (compUnit₂ (compUnit₂ (whiskerRightEquivUnit (assocUnit (unitObj B) P Q) R) (assocUnit (unitObj B) (P ⊗ Q) R))
        (whiskerLeftEquivUnit (unitObj B) (assocUnit P Q R)))
      (compUnit₂_left_triangle _ _ _ _ triIPQR' triIP_QR)
      (compUnit₂_left_triangle _ _ _ _ tri_nest (whiskerLeftEquiv_left_triangle (unitObj B) _ _ triPQR)),
      Iso.trans_symm, Iso.symm_symm_eq, Iso.symm_symm_eq, pentRev_eq_fullMate_compCounit₂_left_dc]
  rw [hP] at h
  exact h

/-- (R') the nest-mated component `varTgtFirst ε_nest θ₁` in the frozen statement's letters: `λ•_{Z,Y}⁻¹ ⊗ U_X` under
`a•_{I,Z⊗Y,X}`, then `λ•_{Z⊗Y,X}` (one interchange of `λ_{Z⊗Y,X}` with the whiskered counit of `a_{I,Z,Y} ⊗ U_X`). -/
private theorem nest_component_eq_dc (X Y Z : B) :
    (varTgtFirst (compCounit₂ (whiskerRightEquivCounit (assocCounit (unitObj B) Z Y) X) (assocCounit (unitObj B) (Z ⊗ Y) X))
      (tensorRightIso₁₂ (leftTwoUnitor Z Y) X ≪≫ whiskerLeftIso (assoc (unitObj B) Z Y ⊗ₘ 𝟙 X) (leftTwoUnitor (Z ⊗ Y) X) ≪≫
        (α_ _ _ _).symm)).hom =
      (α_ _ _ _).hom ≫ assocInv (unitObj B) (Z ⊗ Y) X ◁ (tensorRightIso₁₂ (leftTwoUnitorAssocInv Z Y).symm X).inv ≫
        (leftTwoUnitorAssocInv (Z ⊗ Y) X).hom := by
  rw [tensorRightIso₁₂_leftTwoUnitorAssocInv_symm_dc]
  simp only [varTgtFirst, compCounit₂, leftTwoUnitorAssocInv, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  calc _ = 𝟙 _ ⊗≫ assocInv (unitObj B) (Z ⊗ Y) X ◁ ((assocInv (unitObj B) Z Y ⊗ₘ 𝟙 X) ◁ (tensorRightIso₁₂ (leftTwoUnitor Z Y) X).hom) ⊗≫
        assocInv (unitObj B) (Z ⊗ Y) X ◁
          (((assocInv (unitObj B) Z Y ⊗ₘ 𝟙 X) ≫ (assoc (unitObj B) Z Y ⊗ₘ 𝟙 X)) ◁ (leftTwoUnitor (Z ⊗ Y) X).hom ≫
            (whiskerRightEquivCounit (assocCounit (unitObj B) Z Y) X).hom ▷ (assoc (unitObj B) (Z ⊗ Y) X ≫ lunit ((Z ⊗ Y) ⊗ X))) ⊗≫
        (assocCounit (unitObj B) (Z ⊗ Y) X).hom ▷ lunit ((Z ⊗ Y) ⊗ X) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ assocInv (unitObj B) (Z ⊗ Y) X ◁ ((assocInv (unitObj B) Z Y ⊗ₘ 𝟙 X) ◁ (tensorRightIso₁₂ (leftTwoUnitor Z Y) X).hom) ⊗≫
        assocInv (unitObj B) (Z ⊗ Y) X ◁
          ((whiskerRightEquivCounit (assocCounit (unitObj B) Z Y) X).hom ▷ (lunit (Z ⊗ Y) ⊗ₘ 𝟙 X) ≫
            𝟙 _ ◁ (leftTwoUnitor (Z ⊗ Y) X).hom) ⊗≫
        (assocCounit (unitObj B) (Z ⊗ Y) X).hom ▷ lunit ((Z ⊗ Y) ⊗ X) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by bicategory

/-- **The left-unitor axiom `unit_IYZW` in `a•` form, read backwards** (the mirror of `rightTwoUnitor_runitNat_assoc_inv`, which is
`unit_XYZI` read backwards): `λ•_{Z,Y⊗X} ▷ a•_{Z,Y,X} ⊙ L_{a•}⁻¹` is `k6Gen (L_Z) Y X⁻¹` in the slot `a•_{I,Z,Y⊗X} ◁ (−)`, `π•_{I,Z,Y,X}⁻¹`,
`λ•_{Z,Y}⁻¹ ⊗ U_X` (`tensorRightIso₁₂`) under `(U_I ⊗ a•) ⊙ a•_{I,Z⊗Y,X}`, and `λ•_{Z⊗Y,X}` under `U_I ⊗ a•` (`λ• = leftTwoUnitorAssocInv`,
`π• = pentRev`). NOT a transcription: the class states the left-unitor axiom `unit_IYZW Z Y X` in `a` form (`leftTwoUnitor`, `pentagonator`,
`assoc`, `lunitNat (assoc Z Y X)`, `tensorRightIso₁₂ (leftTwoUnitor Z Y) X`), so this is that axiom TRANSPORTED along `a ⊣ a•`
(`assocAdj`/`assocInvAdj`, `assocUnit`/`assocCounit`) at every `a`-edge: `leftTwoUnitorAssocInv X Y = varTgtFirst (assocCounit I X Y)
(leftTwoUnitor X Y)` (rfl), `pentRev = α⁻¹ ≪≫ fullMate (compCounit₂ …) (compUnit₂ …) (pentagonator)` (Weak/Basic), `k6Gen g A W =
(assocInvNat g (𝟙 A) (𝟙 W)).symm ≪≫ whiskerRightIso (tensorIdRight g A W) _` with `assocInvNat` the vertical mate of `assocNat`
(`assocInvNat_symm_eq_vmate`, ShadowThreeBlockSwapsComposeUpper/TransportTopJunction), and `lunitNat (assocInv Z Y X)` the vertical mate of
`lunitNat (assoc Z Y X)` (the `L`-analogue of SinkUnitCarry's `runitNat_assocInv_eq`). PROOF PLAN (the pattern of G3's
`SlotUnitForms.SinkUnitCarry.unit_XYZI_assocInv_isModif` — `IsModif.vmate`, `vmate_compNat`, `IsModif.fullMate_vmate_counit`,
`IsModif.varTgtFirst` — for the LEFT unitor and in the WEAK binder `[MonoidalBicategoryWeak B]`): (1) read `unit_IYZW Z Y X` as a modification
identity between the two `a`-form pastings (as `unit_XYZI_isModif` does for U4); (2) mate it vertically along `a_{Z,Y,X}` (`IsModif.vmate` with
the counit `whiskerLeftEquivCounit I (assocCounit Z Y X)` and the unit `assocUnit Z Y X`), identifying the mated squares: `lunitNat a` ↦
`lunitNat a•`, `assocNat (L_Z) (U_Y) (U_X)` ↦ `assocInvNat (L_Z) (U_Y) (U_X)` i.e. `k6Gen (L_Z) Y X⁻¹` (`vmate_compNat`); (3) mate it
horizontally along `a_{I,Z,Y⊗X}`, `a_{I,Z⊗Y,X}` and `a_{I,Z,Y} ⊗ U_X` (`IsModif.varTgtFirst`, `IsModif.fullMate_vmate_counit` at `pentRev`'s
`fullMate`), turning `leftTwoUnitor` into `leftTwoUnitorAssocInv` (`varTgtFirst`) and `pentagonator` into `pentRev`; (4) `tensorRightIso₁₂
(leftTwoUnitorAssocInv Z Y) X` from `tensorRightIso₁₂ (leftTwoUnitor Z Y) X` by the tensorator's naturality (`tensorRightComp`,
`whiskerRightEquivCounit (assocCounit I Z Y) X`); (5) read the resulting Iso identity on homs (`Iso.ext`, `calc`, `bicategory` for the glue)
in the `⊗≫` form stated. Weak twins available: `pentRev_isModif_weak` (SortBotLevelsBoxesPentShift), `leftTwoUnitorAssocInv_isModif_strand_weak`
(EvalGenMirrorComp), `leftTwoUnitorAssocInv_isModif_weak` (SortBotLevelsBoxesLiftCubesMirror), `lunitNat_natural`
(KappaMirrorGenericCellsNatural), `assocInvNat_natural₁/₂/₃_weak`. Used by `tensorLeftComp₃_evalWindow_inv_mirror` and `shiftCell_assoc_mirror`
below (the shift of the window past `a•`). PROVED by G3 hand DC (text protocol for G2, 2026-11-15 03:30Z, 45 min; `lean/.sandbox/G3/e_mirror_DC/DELIVERY.md`): the ten private
`_dc` lemmas above carry the plan (`unit_IYZW_isModif_dc` (A), `unit_IYZW_assocInv_isModif_dc` (B)+(C), `lunitNat_assocInv_eq_vmate_dc` (L),
`vmate_assocNat_lunit_eq_k6Gen_dc` (K), `unit_IYZW_pentRev_isModif_dc` (M)+(T'), `pentRev_eq_fullMate_compCounit₂_left_dc` (P, pentRev with its
composite counit regrouped `(s₁s₂)s₃`, generic `fullMate_symm_dc`), `tensorRightIso₁₂_leftTwoUnitorAssocInv_symm_dc` (R), `nest_component_eq_dc`,
`lunitNat_id` (SlotRemovalSteps § Bricks, weak-bound since G1's in-place set of 2026-11-15; formerly a private copy `lunitNat_id_dc` here, removed at the in-place layering of 2026-11-15), and the public weak twin `assocInvNat_symm_eq_vmate_weak` (AssocInvNatSymmVmateWeak) of the Symmetric-section one); the theorem reads the
modification identity on homs. Node: the toolkit node's part `EvalGenMirrorShiftAssoc`. -/
theorem rightTwoUnitor_runitNat_assoc_inv_mirror :
    (leftTwoUnitorAssocInv Z (Y ⊗ X)).hom ▷ assocInv Z Y X ≫ (lunitNat (assocInv Z Y X)).inv =
      𝟙 _ ⊗≫ assocInv (unitObj B) Z (Y ⊗ X) ◁ (k6Gen (lunit Z) Y X).inv ⊗≫
        (pentRev (unitObj B) Z Y X).inv ▷ ((lunit Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ⊗≫
        (𝟙 (unitObj B) ⊗ₘ assocInv Z Y X) ◁ assocInv (unitObj B) (Z ⊗ Y) X ◁ (tensorRightIso₁₂ (leftTwoUnitorAssocInv Z Y).symm X).inv ⊗≫
        (𝟙 (unitObj B) ⊗ₘ assocInv Z Y X) ◁ (leftTwoUnitorAssocInv (Z ⊗ Y) X).hom ⊗≫ 𝟙 _ := by
  have h := (unit_IYZW_pentRev_isModif_dc Z Y X).eq
  rw [nest_component_eq_dc] at h
  have h' : (leftTwoUnitorAssocInv Z (Y ⊗ X)).hom ▷ assocInv Z Y X =
      (compNat (pentRev (unitObj B) Z Y X) (k6Gen (lunit Z) Y X)).inv ≫
        (𝟙 (unitObj B) ⊗ₘ assocInv Z Y X) ◁ ((α_ _ _ _).hom ≫
          assocInv (unitObj B) (Z ⊗ Y) X ◁ (tensorRightIso₁₂ (leftTwoUnitorAssocInv Z Y).symm X).inv ≫
          (leftTwoUnitorAssocInv (Z ⊗ Y) X).hom) ≫ (lunitNat (assocInv Z Y X)).hom := by
    rw [Iso.eq_inv_comp]; exact h.symm
  rw [h', Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [compNat, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc,
    whiskerLeft_comp]
  bicategory

/-- The window of `(Y, Z)` closed under `U_X ⊗ (−)` (rightB's `tensorRightComp₃`/`tensorRightComp` sandwich of `evalWindowMirror Y Z g⁻¹`) in
letters: `U_X ⊗ k6Gen Y Z g` (`whiskerNatRight`) then `U_X ⊗ ρ_{Y,Z}⁻¹` (`tensorRightIso₁₂`). -/
theorem tensorLeftComp₃_evalWindow_inv_mirror :
    (tensorRightComp₃ (assocInv A Z Y) ((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) (lunit Z ⊗ₘ 𝟙 Y) X).hom ≫
        (tensorFun B).map₂ ((evalWindowMirror Y Z g).inv ×ₘ 𝟙 (𝟙 X)) ≫
        (tensorRightComp (g ⊗ₘ 𝟙 (Z ⊗ Y)) (lunit (Z ⊗ Y)) X).inv =
      (α_ _ _ _).inv ≫ (whiskerNatRight (k6Gen g Z Y).symm (𝟙 X)).inv ▷ ((lunit Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (α_ _ _ _).hom ≫
        ((g ⊗ₘ 𝟙 (Z ⊗ Y)) ⊗ₘ 𝟙 X) ◁ (tensorRightIso₁₂ (leftTwoUnitorAssocInv Z Y).symm X).inv := by
  -- the pseudofunctor laws of `X ⊗ −` (`tensorRight X`), read on `⊗` applied to the pairs `(U_{U_X}, −)`
  have hC : ∀ {P Q R' : B} (f : P ⟶ Q) (k : Q ⟶ R'),
      ((tensorRight X).mapComp f k).hom = (tensorRightComp f k X).inv := fun f k => by
    rw [tensorRight_mapComp_eq]; rfl
  have hC' : ∀ {P Q R' : B} (f : P ⟶ Q) (k : Q ⟶ R'),
      ((tensorRight X).mapComp f k).inv = (tensorRightComp f k X).hom := fun f k => tensorRight_mapComp_inv_eq X f k
  have hsplit : ∀ {P Q : B} {f k l : P ⟶ Q} (p : f ⟶ k) (q : k ⟶ l),
      (tensorFun B).map₂ ((p ≫ q) ×ₘ 𝟙 (𝟙 X) : (f ×ₘ 𝟙 X) ⟶ (l ×ₘ 𝟙 X)) =
        (tensorFun B).map₂ (p ×ₘ 𝟙 (𝟙 X) : (f ×ₘ 𝟙 X) ⟶ (k ×ₘ 𝟙 X)) ≫
          (tensorFun B).map₂ (q ×ₘ 𝟙 (𝟙 X) : (k ×ₘ 𝟙 X) ⟶ (l ×ₘ 𝟙 X)) := by
    intro P Q f k l p q
    rw [← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.ext rfl (by simp)
  have hwr : ∀ {P Q R' : B} {f k : P ⟶ Q} (η : f ⟶ k) (h : Q ⟶ R'),
      (tensorFun B).map₂ ((η ▷ h) ×ₘ 𝟙 (𝟙 X)) =
        (tensorRightComp f h X).inv ≫ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 X)) ▷ (h ⊗ₘ 𝟙 X) ≫ (tensorRightComp k h X).hom := by
    intro P Q R' f k η h
    have := (tensorRight X).map₂_whisker_right η h
    simp only [hC, hC'] at this
    exact this
  have hwl : ∀ {P Q R' : B} (f : P ⟶ Q) {k l : Q ⟶ R'} (θ : k ⟶ l),
      (tensorFun B).map₂ ((f ◁ θ) ×ₘ 𝟙 (𝟙 X)) =
        (tensorRightComp f k X).inv ≫ (f ⊗ₘ 𝟙 X) ◁ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 X)) ≫ (tensorRightComp f l X).hom := by
    intro P Q R' f k l θ
    have := (tensorRight X).map₂_whisker_left f θ
    simp only [hC, hC'] at this
    exact this
  have hαh : ∀ {P Q R' S' : B} (f : P ⟶ Q) (k : Q ⟶ R') (l : R' ⟶ S'),
      (tensorFun B).map₂ ((α_ f k l).hom ×ₘ 𝟙 (𝟙 X)) =
        (tensorRightComp (f ≫ k) l X).inv ≫ (tensorRightComp f k X).inv ▷ (l ⊗ₘ 𝟙 X) ≫ (α_ _ _ _).hom ≫
          (f ⊗ₘ 𝟙 X) ◁ (tensorRightComp k l X).hom ≫ (tensorRightComp f (k ≫ l) X).hom := by
    intro P Q R' S' f k l
    have := (tensorRight X).map₂_associator f k l
    simp only [hC, hC'] at this
    exact this
  have hαi : ∀ {P Q R' S' : B} (f : P ⟶ Q) (k : Q ⟶ R') (l : R' ⟶ S'),
      (tensorFun B).map₂ ((α_ f k l).inv ×ₘ 𝟙 (𝟙 X)) =
        (tensorRightComp f (k ≫ l) X).inv ≫ (f ⊗ₘ 𝟙 X) ◁ (tensorRightComp k l X).inv ≫ (α_ _ _ _).inv ≫
          (tensorRightComp f k X).hom ▷ (l ⊗ₘ 𝟙 X) ≫ (tensorRightComp (f ≫ k) l X).hom := by
    intro P Q R' S' f k l
    have e := Iso.inv_ext (f := (tensorFun B).map₂Iso (Iso.prod (α_ f k l) (Iso.refl (𝟙 X))))
      (g := (tensorRightComp f (k ≫ l) X).inv ≫ (f ⊗ₘ 𝟙 X) ◁ (tensorRightComp k l X).inv ≫ (α_ _ _ _).inv ≫
        (tensorRightComp f k X).hom ▷ (l ⊗ₘ 𝟙 X) ≫ (tensorRightComp (f ≫ k) l X).hom) (by
          rw [PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, hαh]
          simp only [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, inv_hom_whiskerRight_assoc,
            Iso.inv_hom_id])
    simpa only [PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv] using e
  rw [evalWindow_inv_mirror, hsplit, hsplit, hsplit, hαi, hwr, hαh, hwl, whiskerNatRight_id_inv_weak]
  simp only [tensorRightComp₃, tensorRightIso₁₂, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, Category.assoc, Iso.hom_inv_id_assoc,
    whiskerLeft_hom_inv_assoc,
    Iso.hom_inv_id,
    Category.comp_id]
  bicategory

/-- **Shift 3, the content.** `shiftCellMirror (assocInv X Y Z) g` in rightB's letters. -/
theorem shiftCell_assoc_mirror :
    shiftCellMirror (assocInv Z Y X) g =
      𝟙 ((assocInv A Z (Y ⊗ X) ≫ ((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 (Y ⊗ X)) ≫ (lunit Z ⊗ₘ 𝟙 (Y ⊗ X))) ≫ assocInv Z Y X) ⊗≫
        (assocInv A Z (Y ⊗ X) ≫ ((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 (Y ⊗ X))) ◁ (k6Gen (lunit Z) Y X).inv ⊗≫
        assocInv A Z (Y ⊗ X) ◁ ((k6Gen (g ⊗ₘ 𝟙 Z) Y X).inv ▷ ((lunit Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ⊗≫
        (pentRev A Z Y X).inv ▷ ((((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ ((lunit Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ⊗≫
        ((𝟙 A ⊗ₘ assocInv Z Y X) ≫ assocInv A (Z ⊗ Y) X) ◁
          ((tensorRightComp₃ (assocInv A Z Y) ((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) (lunit Z ⊗ₘ 𝟙 Y) X).hom ≫
            (tensorFun B).map₂ ((evalWindowMirror Y Z g).inv ×ₘ 𝟙 (𝟙 X)) ≫
            (tensorRightComp (g ⊗ₘ 𝟙 (Z ⊗ Y)) (lunit (Z ⊗ Y)) X).inv) ⊗≫
        𝟙 ((𝟙 A ⊗ₘ assocInv Z Y X) ≫ (assocInv A (Z ⊗ Y) X ≫ ((g ⊗ₘ 𝟙 (Z ⊗ Y)) ⊗ₘ 𝟙 X) ≫ (lunit (Z ⊗ Y) ⊗ₘ 𝟙 X))) := by
  have hA := rightTwoUnitor_runitNat_assoc_inv_mirror X Y Z
  have hP := pentagonator_natural₄_k16_inv_mirror X Y Z g
  have he : (evalWindowMirror X (Z ⊗ Y) g).hom =
      (g ⊗ₘ 𝟙 ((Z ⊗ Y) ⊗ X)) ◁ (leftTwoUnitorAssocInv (Z ⊗ Y) X).inv ≫ (α_ _ _ _).inv ≫
        (k6Gen g (Z ⊗ Y) X).inv ▷ (lunit (Z ⊗ Y) ⊗ₘ 𝟙 X) ≫ (α_ _ _ _).hom := by
    simp [evalWindowMirror]
  rw [tensorLeftComp₃_evalWindow_inv_mirror, shiftCellMirror, evalWindow_inv_mirror, he]
  calc _ = 𝟙 _ ⊗≫ (k6Gen g Z (Y ⊗ X)).hom ▷ ((lunit Z ⊗ₘ 𝟙 (Y ⊗ X)) ≫ assocInv Z Y X) ⊗≫
          (g ⊗ₘ 𝟙 (Z ⊗ (Y ⊗ X))) ◁ ((leftTwoUnitorAssocInv Z (Y ⊗ X)).hom ▷ assocInv Z Y X ≫ (lunitNat (assocInv Z Y X)).inv) ⊗≫
          (blockInterchange g (assocInv Z Y X)).inv ▷ lunit ((Z ⊗ Y) ⊗ X) ⊗≫
          (𝟙 A ⊗ₘ assocInv Z Y X) ◁ (g ⊗ₘ 𝟙 ((Z ⊗ Y) ⊗ X)) ◁ (leftTwoUnitorAssocInv (Z ⊗ Y) X).inv ⊗≫
          (𝟙 A ⊗ₘ assocInv Z Y X) ◁ ((k6Gen g (Z ⊗ Y) X).inv ▷ (lunit (Z ⊗ Y) ⊗ₘ 𝟙 X)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((k6Gen g Z (Y ⊗ X)).hom ▷ ((lunit Z ⊗ₘ 𝟙 (Y ⊗ X)) ≫ assocInv Z Y X) ≫
            ((g ⊗ₘ 𝟙 (Z ⊗ (Y ⊗ X))) ≫ assocInv (unitObj B) Z (Y ⊗ X)) ◁ (k6Gen (lunit Z) Y X).inv) ⊗≫
          (g ⊗ₘ 𝟙 (Z ⊗ (Y ⊗ X))) ◁ (pentRev (unitObj B) Z Y X).inv ▷ ((lunit Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ⊗≫
          (g ⊗ₘ 𝟙 (Z ⊗ (Y ⊗ X))) ◁ (𝟙 (unitObj B) ⊗ₘ assocInv Z Y X) ◁ assocInv (unitObj B) (Z ⊗ Y) X ◁
            (tensorRightIso₁₂ (leftTwoUnitorAssocInv Z Y).symm X).inv ⊗≫
          (((g ⊗ₘ 𝟙 (Z ⊗ (Y ⊗ X))) ≫ (𝟙 (unitObj B) ⊗ₘ assocInv Z Y X)) ◁ (leftTwoUnitorAssocInv (Z ⊗ Y) X).hom ≫
            (blockInterchange g (assocInv Z Y X)).inv ▷ lunit ((Z ⊗ Y) ⊗ X)) ⊗≫
          (𝟙 A ⊗ₘ assocInv Z Y X) ◁ (g ⊗ₘ 𝟙 ((Z ⊗ Y) ⊗ X)) ◁ (leftTwoUnitorAssocInv (Z ⊗ Y) X).inv ⊗≫
          (𝟙 A ⊗ₘ assocInv Z Y X) ◁ ((k6Gen g (Z ⊗ Y) X).inv ▷ (lunit (Z ⊗ Y) ⊗ₘ 𝟙 X)) ⊗≫ 𝟙 _ := by
        rw [hA]
        bicategory
    _ = 𝟙 _ ⊗≫ ((assocInv A Z (Y ⊗ X) ≫ ((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 (Y ⊗ X))) ◁ (k6Gen (lunit Z) Y X).inv ≫
            (k6Gen g Z (Y ⊗ X)).hom ▷ (assocInv (unitObj B ⊗ Z) Y X ≫ ((lunit Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X))) ⊗≫
          (g ⊗ₘ 𝟙 (Z ⊗ (Y ⊗ X))) ◁ (pentRev (unitObj B) Z Y X).inv ▷ ((lunit Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ⊗≫
          (g ⊗ₘ 𝟙 (Z ⊗ (Y ⊗ X))) ◁ (𝟙 (unitObj B) ⊗ₘ assocInv Z Y X) ◁ assocInv (unitObj B) (Z ⊗ Y) X ◁
            (tensorRightIso₁₂ (leftTwoUnitorAssocInv Z Y).symm X).inv ⊗≫
          ((blockInterchange g (assocInv Z Y X)).inv ▷ (assocInv (unitObj B) (Z ⊗ Y) X ≫ (lunit (Z ⊗ Y) ⊗ₘ 𝟙 X)) ≫
            ((𝟙 A ⊗ₘ assocInv Z Y X) ≫ (g ⊗ₘ 𝟙 ((Z ⊗ Y) ⊗ X))) ◁ (leftTwoUnitorAssocInv (Z ⊗ Y) X).hom) ⊗≫
          (𝟙 A ⊗ₘ assocInv Z Y X) ◁ (g ⊗ₘ 𝟙 ((Z ⊗ Y) ⊗ X)) ◁ (leftTwoUnitorAssocInv (Z ⊗ Y) X).inv ⊗≫
          (𝟙 A ⊗ₘ assocInv Z Y X) ◁ ((k6Gen g (Z ⊗ Y) X).inv ▷ (lunit (Z ⊗ Y) ⊗ₘ 𝟙 X)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (k6Gen g Z (Y ⊗ X)).hom (k6Gen (lunit Z) Y X).inv,
          whisker_exchange (blockInterchange g (assocInv Z Y X)).inv (leftTwoUnitorAssocInv (Z ⊗ Y) X).hom]
    _ = 𝟙 _ ⊗≫ (assocInv A Z (Y ⊗ X) ≫ ((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 (Y ⊗ X))) ◁ (k6Gen (lunit Z) Y X).inv ⊗≫
          (k6Gen g Z (Y ⊗ X)).hom ▷ (assocInv (unitObj B ⊗ Z) Y X ≫ ((lunit Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ⊗≫
          (g ⊗ₘ 𝟙 (Z ⊗ (Y ⊗ X))) ◁ (pentRev (unitObj B) Z Y X).inv ▷ ((lunit Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ⊗≫
          (((g ⊗ₘ 𝟙 (Z ⊗ (Y ⊗ X))) ≫ (𝟙 (unitObj B) ⊗ₘ assocInv Z Y X)) ◁
              (assocInv (unitObj B) (Z ⊗ Y) X ◁ (tensorRightIso₁₂ (leftTwoUnitorAssocInv Z Y).symm X).inv) ≫
            (blockInterchange g (assocInv Z Y X)).inv ▷ (assocInv (unitObj B) (Z ⊗ Y) X ≫ (lunit (Z ⊗ Y) ⊗ₘ 𝟙 X))) ⊗≫
          ((𝟙 A ⊗ₘ assocInv Z Y X) ≫ (g ⊗ₘ 𝟙 ((Z ⊗ Y) ⊗ X))) ◁
            ((leftTwoUnitorAssocInv (Z ⊗ Y) X).hom ≫ (leftTwoUnitorAssocInv (Z ⊗ Y) X).inv) ⊗≫
          (𝟙 A ⊗ₘ assocInv Z Y X) ◁ ((k6Gen g (Z ⊗ Y) X).inv ▷ (lunit (Z ⊗ Y) ⊗ₘ 𝟙 X)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocInv A Z (Y ⊗ X) ≫ ((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 (Y ⊗ X))) ◁ (k6Gen (lunit Z) Y X).inv ⊗≫
          (k6Gen g Z (Y ⊗ X)).hom ▷ (assocInv (unitObj B ⊗ Z) Y X ≫ ((lunit Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ⊗≫
          (g ⊗ₘ 𝟙 (Z ⊗ (Y ⊗ X))) ◁ (pentRev (unitObj B) Z Y X).inv ▷ ((lunit Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ⊗≫
          (blockInterchange g (assocInv Z Y X)).inv ▷
            (assocInv (unitObj B) (Z ⊗ Y) X ≫ (assocInv (unitObj B) Z Y ⊗ₘ 𝟙 X) ≫ ((lunit Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ⊗≫
          (𝟙 A ⊗ₘ assocInv Z Y X) ◁ (((g ⊗ₘ 𝟙 ((Z ⊗ Y) ⊗ X)) ≫ assocInv (unitObj B) (Z ⊗ Y) X) ◁
              (tensorRightIso₁₂ (leftTwoUnitorAssocInv Z Y).symm X).inv ≫
            (k6Gen g (Z ⊗ Y) X).inv ▷ (lunit (Z ⊗ Y) ⊗ₘ 𝟙 X)) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, whiskerLeft_id,
          whisker_exchange (blockInterchange g (assocInv Z Y X)).inv
            (assocInv (unitObj B) (Z ⊗ Y) X ◁ (tensorRightIso₁₂ (leftTwoUnitorAssocInv Z Y).symm X).inv)]
        bicategory
    _ = 𝟙 _ ⊗≫ (assocInv A Z (Y ⊗ X) ≫ ((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 (Y ⊗ X))) ◁ (k6Gen (lunit Z) Y X).inv ⊗≫
          ((k6Gen g Z (Y ⊗ X)).hom ▷ assocInv (unitObj B ⊗ Z) Y X ≫ (α_ _ _ _).hom ≫
            (g ⊗ₘ 𝟙 (Z ⊗ (Y ⊗ X))) ◁ (pentRev (unitObj B) Z Y X).inv ≫ (α_ _ _ _).inv ≫
            (blockInterchange g (assocInv Z Y X)).inv ▷ (assocInv (unitObj B) (Z ⊗ Y) X ≫ (assocInv (unitObj B) Z Y ⊗ₘ 𝟙 X)) ≫
            (α_ _ _ _).hom ≫
            (𝟙 A ⊗ₘ assocInv Z Y X) ◁ ((α_ _ _ _).inv ≫ (k6Gen g (Z ⊗ Y) X).inv ▷ (assocInv (unitObj B) Z Y ⊗ₘ 𝟙 X) ≫
              (α_ _ _ _).hom)) ▷ ((lunit Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ⊗≫
          ((𝟙 A ⊗ₘ assocInv Z Y X) ≫ assocInv A (Z ⊗ Y) X ≫ ((g ⊗ₘ 𝟙 (Z ⊗ Y)) ⊗ₘ 𝟙 X)) ◁
            (tensorRightIso₁₂ (leftTwoUnitorAssocInv Z Y).symm X).inv ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (k6Gen g (Z ⊗ Y) X).inv (tensorRightIso₁₂ (leftTwoUnitorAssocInv Z Y).symm X).inv]
        bicategory
    _ = _ := by
        rw [hP]
        bicategory

/-- **Shift 3** — the evaluator `a_{X,Y,Z} ⊙ u`, `u : X ⊗ (Y ⊗ Z) ⟶ T` (the pair `(X ⊗ Y, Z)` becomes `(X, Y ⊗ Z)`); the inverse direction
of Shift 1. `a_{X,Y,Z}` passes the two slot letters of `(X ⊗ Y, Z)` by `k6Gen X Y (R_Z)⁻¹`, `k6Gen X Y (U_Z ⊗ g)⁻¹`;
`a_{X⊗Y,Z,A} ⊙ a_{X,Y,Z⊗A} = (a ⊗ U_A) ⊙ a_{X,Y⊗Z,A} ⊙ (U_X ⊗ a_{Y,Z,A})` is the pentagonator backwards; inside `U_X ⊗ (−)` the window of
`(Y, Z)` closes to the slot block of `Y ⊗ Z` (`evalWindowMirror Y Z g` backwards, through `tensorRightComp₃`/`tensorRightComp`).
Proof: as Shift 1 (or from Shift 1 at `u' = a ⊙ u` and `evalGen_natural_evaluator_mirror` along `assocUnit`: `a• ⊙ a ⊙ u ≅ u`). -/
theorem evalGen_assoc_evaluator_mirror {X Y Z T A : B} (u : (Z ⊗ Y) ⊗ X ⟶ T) (g : A ⟶ unitObj B) :
    evalGenMirror (assocInv Z Y X ≫ u) g =
      𝟙 _ ⊗≫
      (assocInv A Z (Y ⊗ X) ≫ ((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 (Y ⊗ X))) ◁ ((k6Gen (lunit Z) Y X).inv ▷ u) ⊗≫
      assocInv A Z (Y ⊗ X) ◁ ((k6Gen (g ⊗ₘ 𝟙 Z) Y X).inv ▷ (((lunit Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ u)) ⊗≫
      (pentRev A Z Y X).inv ▷ ((((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ ((lunit Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ u) ⊗≫
      ((𝟙 A ⊗ₘ assocInv Z Y X) ≫ assocInv A (Z ⊗ Y) X) ◁
        (((tensorRightComp₃ (assocInv A Z Y) ((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) (lunit Z ⊗ₘ 𝟙 Y) X).hom ≫
          (tensorFun B).map₂ ((evalWindowMirror Y Z g).inv ×ₘ 𝟙 (𝟙 X)) ≫
          (tensorRightComp (g ⊗ₘ 𝟙 (Z ⊗ Y)) (lunit (Z ⊗ Y)) X).inv) ▷ u) ⊗≫
      (𝟙 A ⊗ₘ assocInv Z Y X) ◁ evalGenMirror u g ⊗≫
      (tensorIdCompLeft g (assocInv Z Y X) u).hom ▷ lunit T ⊗≫ 𝟙 _ := by
  rw [evalGen_comp_evaluator_shift_mirror, shiftCell_assoc_mirror]
  bicategory

end Weak

end Cattrace.MonoidalBicategory
