import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenShift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenShiftTensorRight
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairNatural2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCellsNatural
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif

/-!
# The evaluator shift along `a_{X,Y,Z}` (Shift 3): `evalGen (a ⊙ u) g` in letters

For the evaluation link (`EVAL_LINK_PLAN.md` §5e, the third evaluator-shift brick). `evalGen_comp_evaluator_shift` (EvalGenShift)
reduces `evalGen (a ≫ u) g` to `shiftCell a g ▷ u`; here `shiftCell (assoc X Y Z) g` is read in rightB's letters (`shiftCell_assoc`):
`k16Gen X Y (R_Z)⁻¹`, `k16Gen X Y (U_Z ⊗ g)⁻¹`, the pentagonator backwards, and the window of `(Y, Z)` closed inside `U_X ⊗ (−)`
(`evalWindow Y Z g⁻¹` through `tensorLeftComp₃`/`tensorLeftComp`): `evalGen_assoc_evaluator` (rightB's statement, byte-identical).

Content. (1) The 2-unitor axiom `unit_XYZI X Y Z` read backwards (`rightTwoUnitor_runitNat_assoc_inv`): `ρ_{X⊗Y,Z}⁻¹ ▷ a ⊙ R_a⁻¹` is
`k16Gen X Y (R_Z)⁻¹`, `π_{X,Y,Z,I}⁻¹`, `U_X ⊗ ρ_{Y,Z}⁻¹`, `ρ_{X,Y⊗Z}⁻¹`. (2) The pentagonator is natural in its last strand along `g`
(`pentagonator_isModif_unit_unit_rest_weak`, the weak twin of `SlotUnitForms.Modif.pentagonator_isModif_unit_unit_rest`, stated with
`k16Gen` for its `slotKappa`): the letters `blockInterchange a g`, `k16Gen X (Y⊗Z) g`, `U_X ⊗ k16Gen Y Z g` against `k16Gen (X⊗Y) Z g`,
`k16Gen X Y (U_Z ⊗ g)` — from `pentagonator_isModif` at `(U_X, U_Y, U_Z, g)` with the unit constraints pushed through (`assocNat_natural₁/₂`,
`assocNat_id_id_id_conj`, the postNat calculus; `pentagonator_natural₄_k16`, `_inv` in hom form). (3) The window of `(Y, Z)` under
`U_X ⊗ (−)` in letters (`tensorLeftComp₃_evalWindow_inv`: the pseudofunctor laws of `X ⊗ −`, `tensorLeft`, read on `⊗` of pairs).
Binders: the weakest class that has the cells. G2 hand et, 2026-11-14.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Struct

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- `whiskerNatLeft f` of a square whose entering 1-cell is rewritten by `φ`: the rewriting passes through `⊗` as `U_f ⊗ φ`
(the weak-binder twin of `SlotUnitForms.Modif.whiskerNatLeft_whiskerRightIso`, same proof). -/
theorem whiskerNatLeft_whiskerRightIso_weak {A A' : B} (f : A ⟶ A') {X X' Y Y' : B} {x₀ x : X ⟶ X'} (φ : x₀ ≅ x)
    {s' : X' ⟶ Y'} {s : X ⟶ Y} {y : Y ⟶ Y'} (n : x ≫ s' ≅ s ≫ y) :
    whiskerNatLeft f (whiskerRightIso φ s' ≪≫ n) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) φ)) (𝟙 A' ⊗ₘ s') ≪≫ whiskerNatLeft f n := by
  rw [whiskerNatLeft_eq_postNat, whiskerNatLeft_eq_postNat, postNat_whiskerRight]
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
the unit constraint `ι_{z₁,z₂}` moves to the output (`k16Gen (z₁⊗z₂) r t⁻¹` for `slotKappa`; the weak twin of
`SlotUnitForms.Modif.slotKappa_assocNat_conj`, by `assocNat_natural₁`). -/
theorem k16Gen_symm_assocNat_conj :
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (unitRightNest z₁ z₂ r).symm (Iso.refl t))) (assoc (z₁ ⊗ z₂) r T') ≪≫
        assocNat (𝟙 z₁ ⊗ₘ 𝟙 z₂) (𝟙 r) t =
      (k16Gen (z₁ ⊗ z₂) r t).symm ≪≫ whiskerLeftIso (assoc (z₁ ⊗ z₂) r T) (tensorIdLeft z₁ z₂ (𝟙 r ⊗ₘ t)).symm := by
  rw [k16Gen_symm_eq]
  ext
  have h := assocNat_natural₁ (f := 𝟙 (z₁ ⊗ z₂)) (f' := 𝟙 z₁ ⊗ₘ 𝟙 z₂) ((tensorFun B).mapId (z₁, z₂)).inv (𝟙 r) t
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.trans_inv, tensorIdLeft, unitRightNest,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    Category.assoc]
  rw [show ((((tensorFun B).mapId (z₁ ⊗ z₂, r)).inv ≫
        (tensorFun B).map₂ (((tensorFun B).mapId (z₁, z₂)).inv ×ₘ 𝟙 (𝟙 r))) ×ₘ 𝟙 t) =
      (((tensorFun B).mapId (z₁ ⊗ z₂, r)).inv ×ₘ 𝟙 t) ≫
        ((tensorFun B).map₂ (((tensorFun B).mapId (z₁, z₂)).inv ×ₘ 𝟙 (𝟙 r)) ×ₘ 𝟙 t) from
      Prod.ext rfl (Category.comp_id _).symm,
    PrelaxFunctor.map₂_comp, comp_whiskerRight, Category.assoc, h]

/-- The square of `a_{z₁,z₂⊗r}` at `t` on the rest, the entering 1-cell written on `U_{z₁⊗(z₂⊗r)}` instead of `U ⊗ (U ⊗ U)`:
the unit constraint moves to the output (the weak twin of `SlotUnitForms.Modif.slotKappa_nest_conj`, by `assocNat_natural₂`). -/
theorem k16Gen_symm_nest_conj :
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (unitLeftNest z₁ z₂ r).symm (Iso.refl t))) (assoc z₁ (z₂ ⊗ r) T') ≪≫
        assocNat (𝟙 z₁) (𝟙 z₂ ⊗ₘ 𝟙 r) t =
      (k16Gen z₁ (z₂ ⊗ r) t).symm ≪≫ whiskerLeftIso (assoc z₁ (z₂ ⊗ r) T) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 z₁)) (tensorIdLeft z₂ r t).symm)) := by
  rw [k16Gen_symm_eq]
  ext
  have h := assocNat_natural₂ (𝟙 z₁) (g := 𝟙 (z₂ ⊗ r)) (g' := 𝟙 z₂ ⊗ₘ 𝟙 r) ((tensorFun B).mapId (z₂, r)).inv t
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.trans_inv, unitLeftNest,
    tensorIdLeft, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom,
    Iso.refl_inv, Category.assoc]
  rw [show ((((tensorFun B).mapId (z₁, z₂ ⊗ r)).inv ≫
        (tensorFun B).map₂ (𝟙 (𝟙 z₁) ×ₘ ((tensorFun B).mapId (z₂, r)).inv)) ×ₘ 𝟙 t) =
      (((tensorFun B).mapId (z₁, z₂ ⊗ r)).inv ×ₘ 𝟙 t) ≫
        ((tensorFun B).map₂ (𝟙 (𝟙 z₁) ×ₘ ((tensorFun B).mapId (z₂, r)).inv) ×ₘ 𝟙 t) from
      Prod.ext rfl (Category.comp_id _).symm,
    PrelaxFunctor.map₂_comp, comp_whiskerRight, Category.assoc, h]

/-- The square `a_{(U,U,U)} ⊗ t` of `a ⊗ U` at `t` on the rest, its 1-cells written on `U_{(z₁⊗z₂)⊗r}` and `U_{z₁⊗(z₂⊗r)}`
through the nested unit constraints: `blockInterchange a t` (the weak twin of `SlotUnitForms.Modif.whiskerNatRight_assocNat_id_conj`,
by `assocNat_id_id_id_conj` and `blockInterchange_eq_interchanger_symm_weak`). -/
theorem whiskerNatRight_assocNat_id_conj_weak :
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (unitRightNest z₁ z₂ r).symm (Iso.refl t))) (assoc z₁ z₂ r ⊗ₘ 𝟙 T') ≪≫
        whiskerNatRight (assocNat (𝟙 z₁) (𝟙 z₂) (𝟙 r)) t =
      blockInterchange (assoc z₁ z₂ r) t ≪≫
        whiskerLeftIso (assoc z₁ z₂ r ⊗ₘ 𝟙 T) ((tensorFun B).map₂Iso (Iso.prod (unitLeftNest z₁ z₂ r).symm (Iso.refl t))) := by
  rw [whiskerNatRight_eq_postNat, blockInterchange_eq_interchanger_symm_weak, interchanger_symm_eq_postNat, postNat_whiskerRight,
    postNat_whiskerLeft, assocNat_id_id_id_conj]
  congr 1
  ext
  all_goals
    simp only [Iso.trans_hom, Iso.prod_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.refl_hom,
      CategoryTheory.prod_comp_fst, CategoryTheory.prod_comp_snd]
    simp

/-- The two squares of the re-nesting `a ⊙ (U ⊗ a)` at `t` on the rest, the entering 1-cell written on `U_{z₁⊗(z₂⊗r)}`:
`k16Gen z₁ (z₂⊗r) t⁻¹` then `U ⊗ k16Gen z₂ r t⁻¹` (the weak twin of `SlotUnitForms.Modif.nestNat_conj`). -/
theorem nestNat_conj_weak :
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (unitLeftNest z₁ z₂ r).symm (Iso.refl t)))
        (assoc z₁ (z₂ ⊗ r) T' ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r T')) ≪≫
        compNat (assocNat (𝟙 z₁) (𝟙 z₂ ⊗ₘ 𝟙 r) t) (whiskerNatLeft (𝟙 z₁) (assocNat (𝟙 z₂) (𝟙 r) t)) =
      compNat (k16Gen z₁ (z₂ ⊗ r) t).symm (whiskerNatLeft (𝟙 z₁) (k16Gen z₂ r t).symm) := by
  rw [compNat_whiskerRight, k16Gen_symm_nest_conj, compNat_conj_middle, k16Gen_symm_eq z₂ r t,
    whiskerNatLeft_whiskerRightIso_weak]

/-- The source square of the pentagonator at `(U_{z₁}, U_{z₂}, U_r, t)`, its 1-cell written on `U_{(z₁⊗z₂)⊗r}`: the pasting of
`blockInterchange a t` with the two squares of the re-nesting (the weak twin of `SlotUnitForms.Modif.pentSrcNat_unit_unit_rest`). -/
theorem pentSrcNat_unit_unit_rest_weak :
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (unitRightNest z₁ z₂ r).symm (Iso.refl t))) (pentSrc z₁ z₂ r T') ≪≫
        pentSrcNat (𝟙 z₁) (𝟙 z₂) (𝟙 r) t =
      compNat (blockInterchange (assoc z₁ z₂ r) t)
        (compNat (k16Gen z₁ (z₂ ⊗ r) t).symm (whiskerNatLeft (𝟙 z₁) (k16Gen z₂ r t).symm)) := by
  unfold pentSrcNat
  rw [compNat_whiskerRight, whiskerNatRight_assocNat_id_conj_weak, compNat_conj_middle, nestNat_conj_weak]

/-- The target square of the pentagonator at `(U_{z₁}, U_{z₂}, U_r, t)`, its 1-cell written on `U_{(z₁⊗z₂)⊗r}`: the pasting of
`k16Gen (z₁⊗z₂) r t⁻¹` with `k16Gen z₁ z₂ (U_r ⊗ t)⁻¹` (the weak twin of `SlotUnitForms.Modif.pentTgtNat_unit_unit_rest`). -/
theorem pentTgtNat_unit_unit_rest_weak :
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (unitRightNest z₁ z₂ r).symm (Iso.refl t))) (pentTgt z₁ z₂ r T') ≪≫
        pentTgtNat (𝟙 z₁) (𝟙 z₂) (𝟙 r) t =
      compNat (k16Gen (z₁ ⊗ z₂) r t).symm (k16Gen z₁ z₂ (𝟙 r ⊗ₘ t)).symm := by
  unfold pentTgtNat
  rw [compNat_whiskerRight, k16Gen_symm_assocNat_conj, compNat_conj_middle, k16Gen_symm_eq z₁ z₂ (𝟙 r ⊗ₘ t)]

/-- **The pentagonator is natural in its last strand** at the identity letters `U_{z₁}`, `U_{z₂}`, `U_r`, the 1-cell written on
`U_{(z₁⊗z₂)⊗r}`, in `k16Gen` letters (the weak twin of `SlotUnitForms.Modif.pentagonator_isModif_unit_unit_rest`). -/
theorem pentagonator_isModif_unit_unit_rest_weak :
    IsModif (compNat (blockInterchange (assoc z₁ z₂ r) t)
        (compNat (k16Gen z₁ (z₂ ⊗ r) t).symm (whiskerNatLeft (𝟙 z₁) (k16Gen z₂ r t).symm)))
      (compNat (k16Gen (z₁ ⊗ z₂) r t).symm (k16Gen z₁ z₂ (𝟙 r ⊗ₘ t)).symm)
      (pentagonator z₁ z₂ r T').hom (pentagonator z₁ z₂ r T).hom := by
  have h := (pentagonator_isModif (𝟙 z₁) (𝟙 z₂) (𝟙 r) t).preWhisker
    ((tensorFun B).map₂Iso (Iso.prod (unitRightNest z₁ z₂ r).symm (Iso.refl t)))
  rwa [pentSrcNat_unit_unit_rest_weak, pentTgtNat_unit_unit_rest_weak] at h


variable (X Y Z : B) {A : B} (g : A ⟶ unitObj B)

/-- **The pentagonator is natural in its last strand along `g`**, in hom form (`pentagonator_isModif_unit_unit_rest_weak` unfolded):
`(U_{(X⊗Y)⊗Z} ⊗ g) ◁ π_I ; k16Gen (X⊗Y) Z g⁻¹ ; k16Gen X Y (U_Z ⊗ g)⁻¹ = blockInterchange a g ; k16Gen X (Y⊗Z) g⁻¹ ; U_X ⊗ k16Gen Y Z g⁻¹ ; π_A`. -/
theorem pentagonator_natural₄_k16 :
    (𝟙 ((X ⊗ Y) ⊗ Z) ⊗ₘ g) ◁ (pentagonator X Y Z (unitObj B)).hom ≫
        ((α_ _ _ _).inv ≫ (k16Gen (X ⊗ Y) Z g).inv ▷ assoc X Y (Z ⊗ unitObj B) ≫ (α_ _ _ _).hom ≫
          assoc (X ⊗ Y) Z A ◁ (k16Gen X Y (𝟙 Z ⊗ₘ g)).inv ≫ (α_ _ _ _).inv) =
      ((α_ _ _ _).inv ≫ (blockInterchange (assoc X Y Z) g).hom ▷ (assoc X (Y ⊗ Z) (unitObj B) ≫ (𝟙 X ⊗ₘ assoc Y Z (unitObj B))) ≫
          (α_ _ _ _).hom ≫
          (assoc X Y Z ⊗ₘ 𝟙 A) ◁ ((α_ _ _ _).inv ≫ (k16Gen X (Y ⊗ Z) g).inv ▷ (𝟙 X ⊗ₘ assoc Y Z (unitObj B)) ≫ (α_ _ _ _).hom ≫
            assoc X (Y ⊗ Z) A ◁ (whiskerNatLeft (𝟙 X) (k16Gen Y Z g).symm).hom ≫ (α_ _ _ _).inv) ≫
          (α_ _ _ _).inv) ≫
        (pentagonator X Y Z A).hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))) := by
  have h := pentagonator_isModif_unit_unit_rest_weak X Y Z g
  unfold IsModif at h
  simpa only [compNat_hom, Iso.symm_hom] using h

/-- `pentagonator_natural₄_k16` read backwards (the form the shift uses): `k16Gen (X⊗Y) Z g ; (U ⊗ g) ◁ π_I⁻¹ ; blockInterchange a g ;
k16Gen X (Y⊗Z) g⁻¹` is `k16Gen X Y (U_Z ⊗ g)⁻¹ ; π_A⁻¹ ; U_X ⊗ k16Gen Y Z g`. -/
theorem pentagonator_natural₄_k16_inv :
    (k16Gen (X ⊗ Y) Z g).hom ▷ assoc X Y (Z ⊗ unitObj B) ≫ (α_ _ _ _).hom ≫
        (𝟙 ((X ⊗ Y) ⊗ Z) ⊗ₘ g) ◁ (pentagonator X Y Z (unitObj B)).inv ≫ (α_ _ _ _).inv ≫
        (blockInterchange (assoc X Y Z) g).hom ▷ (assoc X (Y ⊗ Z) (unitObj B) ≫ (𝟙 X ⊗ₘ assoc Y Z (unitObj B))) ≫
        (α_ _ _ _).hom ≫
        (assoc X Y Z ⊗ₘ 𝟙 A) ◁ ((α_ _ _ _).inv ≫ (k16Gen X (Y ⊗ Z) g).inv ▷ (𝟙 X ⊗ₘ assoc Y Z (unitObj B)) ≫ (α_ _ _ _).hom) =
      (α_ _ _ _).hom ≫ assoc (X ⊗ Y) Z A ◁ (k16Gen X Y (𝟙 Z ⊗ₘ g)).inv ≫ (α_ _ _ _).inv ≫
        (pentagonator X Y Z A).inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))) ≫ (α_ _ _ _).hom ≫
        (assoc X Y Z ⊗ₘ 𝟙 A) ◁ ((α_ _ _ _).hom ≫ assoc X (Y ⊗ Z) A ◁ (whiskerNatLeft (𝟙 X) (k16Gen Y Z g).symm).inv) := by
  have hP := pentagonator_natural₄_k16 X Y Z g
  rw [← cancel_epi ((𝟙 ((X ⊗ Y) ⊗ Z) ⊗ₘ g) ◁ (pentagonator X Y Z (unitObj B)).hom ≫ (α_ _ _ _).inv ≫
    (k16Gen (X ⊗ Y) Z g).inv ▷ assoc X Y (Z ⊗ unitObj B))]
  simp only [Category.assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc]
  rw [reassoc_of% hP]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, whiskerLeft_hom_inv, Category.comp_id]

/-- The 2-unitor axiom `unit_XYZI` read backwards: `ρ_{X⊗Y,Z}⁻¹ ▷ a ⊙ R_a⁻¹` is `k16Gen X Y (R_Z)⁻¹`, `π_{X,Y,Z,I}⁻¹`, `U_X ⊗ ρ_{Y,Z}⁻¹`
(`tensorLeftIso₁₂`), `ρ_{X,Y⊗Z}⁻¹`. -/
theorem rightTwoUnitor_runitNat_assoc_inv :
    (rightTwoUnitor (X ⊗ Y) Z).inv ▷ assoc X Y Z ≫ (runitNat (assoc X Y Z)).inv =
      𝟙 _ ⊗≫ assoc (X ⊗ Y) Z (unitObj B) ◁ (k16Gen X Y (runit Z)).inv ⊗≫
        (pentagonator X Y Z (unitObj B)).inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ runit Z)) ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 (unitObj B)) ◁ assoc X (Y ⊗ Z) (unitObj B) ◁ (tensorLeftIso₁₂ X (rightTwoUnitor Y Z)).inv ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 (unitObj B)) ◁ (rightTwoUnitor X (Y ⊗ Z)).inv ⊗≫ 𝟙 _ := by
  have h := unit_XYZI X Y Z
  have hk : (tensorIdLeft X Y (runit Z)).inv ▷ assoc X Y Z ≫ (assocNat (𝟙 X) (𝟙 Y) (runit Z)).hom =
      (k16Gen X Y (runit Z)).inv := by
    rw [← Iso.symm_hom (k16Gen X Y (runit Z)), k16Gen_symm_eq]; simp
  rw [hk] at h
  -- the two sides of the axiom as isomorphisms
  have hL : (whiskerLeftIso (assoc X Y Z ⊗ₘ 𝟙 (unitObj B)) (rightTwoUnitor X (Y ⊗ Z)) ≪≫
        whiskerLeftIso (assoc X Y Z ⊗ₘ 𝟙 (unitObj B))
          (whiskerLeftIso (assoc X (Y ⊗ Z) (unitObj B)) (tensorLeftIso₁₂ X (rightTwoUnitor Y Z))) ≪≫
        whiskerLeftIso (assoc X Y Z ⊗ₘ 𝟙 (unitObj B)) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (pentagonator X Y Z (unitObj B)) (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ runit Z)) ≪≫ α_ _ _ _).hom =
      (assoc X Y Z ⊗ₘ 𝟙 (unitObj B)) ◁ (rightTwoUnitor X (Y ⊗ Z)).hom ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 (unitObj B)) ◁ assoc X (Y ⊗ Z) (unitObj B) ◁
          (tensorLeftIso₁₂ X (rightTwoUnitor Y Z)).hom ⊗≫
        (pentagonator X Y Z (unitObj B)).hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ runit Z)) ⊗≫
        𝟙 (assoc (X ⊗ Y) Z (unitObj B) ≫ assoc X Y (Z ⊗ unitObj B) ≫
            (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ runit Z))) := by
    simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    bicategory
  have hM : (runitNat (assoc X Y Z) ≪≫ whiskerRightIso (rightTwoUnitor (X ⊗ Y) Z) (assoc X Y Z) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (assoc (X ⊗ Y) Z (unitObj B)) (k16Gen X Y (runit Z)).symm).hom =
      (runitNat (assoc X Y Z)).hom ⊗≫
        (rightTwoUnitor (X ⊗ Y) Z).hom ▷ assoc X Y Z ⊗≫
        assoc (X ⊗ Y) Z (unitObj B) ◁ (k16Gen X Y (runit Z)).inv := by
    simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    bicategory
  have hIso := Iso.ext (hL.trans (h.trans hM.symm))
  calc (rightTwoUnitor (X ⊗ Y) Z).inv ▷ assoc X Y Z ≫ (runitNat (assoc X Y Z)).inv
      = ((α_ _ _ _).hom ≫ assoc (X ⊗ Y) Z (unitObj B) ◁ (k16Gen X Y (runit Z)).inv) ≫
          (runitNat (assoc X Y Z) ≪≫ whiskerRightIso (rightTwoUnitor (X ⊗ Y) Z) (assoc X Y Z) ≪≫ α_ _ _ _ ≪≫
            whiskerLeftIso (assoc (X ⊗ Y) Z (unitObj B)) (k16Gen X Y (runit Z)).symm).inv := by
        simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv, Category.assoc,
          whiskerLeft_inv_hom_assoc, Iso.hom_inv_id_assoc]
    _ = ((α_ _ _ _).hom ≫ assoc (X ⊗ Y) Z (unitObj B) ◁ (k16Gen X Y (runit Z)).inv) ≫
          (whiskerLeftIso (assoc X Y Z ⊗ₘ 𝟙 (unitObj B)) (rightTwoUnitor X (Y ⊗ Z)) ≪≫
            whiskerLeftIso (assoc X Y Z ⊗ₘ 𝟙 (unitObj B))
              (whiskerLeftIso (assoc X (Y ⊗ Z) (unitObj B)) (tensorLeftIso₁₂ X (rightTwoUnitor Y Z))) ≪≫
            whiskerLeftIso (assoc X Y Z ⊗ₘ 𝟙 (unitObj B)) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
            whiskerRightIso (pentagonator X Y Z (unitObj B)) (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ runit Z)) ≪≫ α_ _ _ _).inv := by
        rw [hIso]
    _ = _ := by
        simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv, Category.assoc]
        bicategory

/-- The window of `(Y, Z)` closed under `U_X ⊗ (−)` (rightB's `tensorLeftComp₃`/`tensorLeftComp` sandwich of `evalWindow Y Z g⁻¹`) in
letters: `U_X ⊗ k16Gen Y Z g` (`whiskerNatLeft`) then `U_X ⊗ ρ_{Y,Z}⁻¹` (`tensorLeftIso₁₂`). -/
theorem tensorLeftComp₃_evalWindow_inv :
    (tensorLeftComp₃ X (assoc Y Z A) (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g)) (𝟙 Y ⊗ₘ runit Z)).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (evalWindow Y Z g).inv) ≫
        (tensorLeftComp X (𝟙 (Y ⊗ Z) ⊗ₘ g) (runit (Y ⊗ Z))).inv =
      (α_ _ _ _).inv ≫ (whiskerNatLeft (𝟙 X) (k16Gen Y Z g).symm).inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ runit Z)) ≫ (α_ _ _ _).hom ≫
        (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ g)) ◁ (tensorLeftIso₁₂ X (rightTwoUnitor Y Z)).inv := by
  -- the pseudofunctor laws of `X ⊗ −` (`tensorLeft X`), read on `⊗` applied to the pairs `(U_{U_X}, −)`
  have hC : ∀ {P Q R' : B} (f : P ⟶ Q) (k : Q ⟶ R'),
      ((tensorLeft X).mapComp f k).hom = (tensorLeftComp X f k).inv := fun f k => by
    rw [tensorLeft_mapComp_eq]; rfl
  have hC' : ∀ {P Q R' : B} (f : P ⟶ Q) (k : Q ⟶ R'),
      ((tensorLeft X).mapComp f k).inv = (tensorLeftComp X f k).hom := fun f k => tensorLeft_mapComp_inv_eq X f k
  have hsplit : ∀ {P Q : B} {f k l : P ⟶ Q} (p : f ⟶ k) (q : k ⟶ l),
      (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (p ≫ q) : (𝟙 X ×ₘ f) ⟶ (𝟙 X ×ₘ l)) =
        (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ p : (𝟙 X ×ₘ f) ⟶ (𝟙 X ×ₘ k)) ≫
          (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ q : (𝟙 X ×ₘ k) ⟶ (𝟙 X ×ₘ l)) := by
    intro P Q f k l p q
    rw [← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.ext (by simp) rfl
  have hwr : ∀ {P Q R' : B} {f k : P ⟶ Q} (η : f ⟶ k) (h : Q ⟶ R'),
      (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (η ▷ h)) =
        (tensorLeftComp X f h).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ η) ▷ (𝟙 X ⊗ₘ h) ≫ (tensorLeftComp X k h).hom := by
    intro P Q R' f k η h
    have := (tensorLeft X).map₂_whisker_right η h
    simp only [hC, hC'] at this
    exact this
  have hwl : ∀ {P Q R' : B} (f : P ⟶ Q) {k l : Q ⟶ R'} (θ : k ⟶ l),
      (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (f ◁ θ)) =
        (tensorLeftComp X f k).inv ≫ (𝟙 X ⊗ₘ f) ◁ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ θ) ≫ (tensorLeftComp X f l).hom := by
    intro P Q R' f k l θ
    have := (tensorLeft X).map₂_whisker_left f θ
    simp only [hC, hC'] at this
    exact this
  have hαh : ∀ {P Q R' S' : B} (f : P ⟶ Q) (k : Q ⟶ R') (l : R' ⟶ S'),
      (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (α_ f k l).hom) =
        (tensorLeftComp X (f ≫ k) l).inv ≫ (tensorLeftComp X f k).inv ▷ (𝟙 X ⊗ₘ l) ≫ (α_ _ _ _).hom ≫
          (𝟙 X ⊗ₘ f) ◁ (tensorLeftComp X k l).hom ≫ (tensorLeftComp X f (k ≫ l)).hom := by
    intro P Q R' S' f k l
    have := (tensorLeft X).map₂_associator f k l
    simp only [hC, hC'] at this
    exact this
  have hαi : ∀ {P Q R' S' : B} (f : P ⟶ Q) (k : Q ⟶ R') (l : R' ⟶ S'),
      (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (α_ f k l).inv) =
        (tensorLeftComp X f (k ≫ l)).inv ≫ (𝟙 X ⊗ₘ f) ◁ (tensorLeftComp X k l).inv ≫ (α_ _ _ _).inv ≫
          (tensorLeftComp X f k).hom ▷ (𝟙 X ⊗ₘ l) ≫ (tensorLeftComp X (f ≫ k) l).hom := by
    intro P Q R' S' f k l
    have e := Iso.inv_ext (f := (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) (α_ f k l)))
      (g := (tensorLeftComp X f (k ≫ l)).inv ≫ (𝟙 X ⊗ₘ f) ◁ (tensorLeftComp X k l).inv ≫ (α_ _ _ _).inv ≫
        (tensorLeftComp X f k).hom ▷ (𝟙 X ⊗ₘ l) ≫ (tensorLeftComp X (f ≫ k) l).hom) (by
          rw [PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, hαh]
          simp only [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, inv_hom_whiskerRight_assoc,
            Iso.inv_hom_id])
    simpa only [PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv] using e
  rw [evalWindow_inv, hsplit, hsplit, hsplit, hαi, hwr, hαh, hwl, whiskerNatLeft_id_inv]
  simp only [rightTwoUnitorSrc, rightTwoUnitorTgt, tensorLeftComp₃, tensorLeftIso₁₂, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc, hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc,
    Iso.hom_inv_id, Iso.inv_hom_id, whiskerLeft_hom_inv, whiskerLeft_inv_hom, hom_inv_whiskerRight, inv_hom_whiskerRight,
    Category.comp_id, Category.id_comp]
  bicategory

/-- **Shift 3, the content.** `shiftCell (assoc X Y Z) g` in rightB's letters. -/
theorem shiftCell_assoc :
    shiftCell (assoc X Y Z) g =
      𝟙 ((assoc (X ⊗ Y) Z A ≫ (𝟙 (X ⊗ Y) ⊗ₘ (𝟙 Z ⊗ₘ g)) ≫ (𝟙 (X ⊗ Y) ⊗ₘ runit Z)) ≫ assoc X Y Z) ⊗≫
        (assoc (X ⊗ Y) Z A ≫ (𝟙 (X ⊗ Y) ⊗ₘ (𝟙 Z ⊗ₘ g))) ◁ (k16Gen X Y (runit Z)).inv ⊗≫
        assoc (X ⊗ Y) Z A ◁ ((k16Gen X Y (𝟙 Z ⊗ₘ g)).inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ runit Z))) ⊗≫
        (pentagonator X Y Z A).inv ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ runit Z))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 A) ≫ assoc X (Y ⊗ Z) A) ◁
          ((tensorLeftComp₃ X (assoc Y Z A) (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g)) (𝟙 Y ⊗ₘ runit Z)).hom ≫
            (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (evalWindow Y Z g).inv) ≫
            (tensorLeftComp X (𝟙 (Y ⊗ Z) ⊗ₘ g) (runit (Y ⊗ Z))).inv) ⊗≫
        𝟙 ((assoc X Y Z ⊗ₘ 𝟙 A) ≫ (assoc X (Y ⊗ Z) A ≫ (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ g)) ≫ (𝟙 X ⊗ₘ runit (Y ⊗ Z)))) := by
  have hA := rightTwoUnitor_runitNat_assoc_inv X Y Z
  have hP := pentagonator_natural₄_k16_inv X Y Z g
  have he : (evalWindow X (Y ⊗ Z) g).hom =
      (𝟙 (X ⊗ (Y ⊗ Z)) ⊗ₘ g) ◁ (rightTwoUnitor X (Y ⊗ Z)).hom ≫ (α_ _ _ _).inv ≫
        (k16Gen X (Y ⊗ Z) g).inv ▷ (𝟙 X ⊗ₘ runit (Y ⊗ Z)) ≫ (α_ _ _ _).hom := by
    simp [evalWindow]
  rw [tensorLeftComp₃_evalWindow_inv, shiftCell, evalWindow_inv, he]
  calc _ = 𝟙 _ ⊗≫ (k16Gen (X ⊗ Y) Z g).hom ▷ ((𝟙 (X ⊗ Y) ⊗ₘ runit Z) ≫ assoc X Y Z) ⊗≫
          (𝟙 ((X ⊗ Y) ⊗ Z) ⊗ₘ g) ◁ ((rightTwoUnitor (X ⊗ Y) Z).inv ▷ assoc X Y Z ≫ (runitNat (assoc X Y Z)).inv) ⊗≫
          (blockInterchange (assoc X Y Z) g).hom ▷ runit (X ⊗ (Y ⊗ Z)) ⊗≫
          (assoc X Y Z ⊗ₘ 𝟙 A) ◁ (𝟙 (X ⊗ (Y ⊗ Z)) ⊗ₘ g) ◁ (rightTwoUnitor X (Y ⊗ Z)).hom ⊗≫
          (assoc X Y Z ⊗ₘ 𝟙 A) ◁ ((k16Gen X (Y ⊗ Z) g).inv ▷ (𝟙 X ⊗ₘ runit (Y ⊗ Z))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((k16Gen (X ⊗ Y) Z g).hom ▷ ((𝟙 (X ⊗ Y) ⊗ₘ runit Z) ≫ assoc X Y Z) ≫
            ((𝟙 ((X ⊗ Y) ⊗ Z) ⊗ₘ g) ≫ assoc (X ⊗ Y) Z (unitObj B)) ◁ (k16Gen X Y (runit Z)).inv) ⊗≫
          (𝟙 ((X ⊗ Y) ⊗ Z) ⊗ₘ g) ◁ (pentagonator X Y Z (unitObj B)).inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ runit Z)) ⊗≫
          (𝟙 ((X ⊗ Y) ⊗ Z) ⊗ₘ g) ◁ (assoc X Y Z ⊗ₘ 𝟙 (unitObj B)) ◁ assoc X (Y ⊗ Z) (unitObj B) ◁
            (tensorLeftIso₁₂ X (rightTwoUnitor Y Z)).inv ⊗≫
          (((𝟙 ((X ⊗ Y) ⊗ Z) ⊗ₘ g) ≫ (assoc X Y Z ⊗ₘ 𝟙 (unitObj B))) ◁ (rightTwoUnitor X (Y ⊗ Z)).inv ≫
            (blockInterchange (assoc X Y Z) g).hom ▷ runit (X ⊗ (Y ⊗ Z))) ⊗≫
          (assoc X Y Z ⊗ₘ 𝟙 A) ◁ (𝟙 (X ⊗ (Y ⊗ Z)) ⊗ₘ g) ◁ (rightTwoUnitor X (Y ⊗ Z)).hom ⊗≫
          (assoc X Y Z ⊗ₘ 𝟙 A) ◁ ((k16Gen X (Y ⊗ Z) g).inv ▷ (𝟙 X ⊗ₘ runit (Y ⊗ Z))) ⊗≫ 𝟙 _ := by
        rw [hA]
        bicategory
    _ = 𝟙 _ ⊗≫ ((assoc (X ⊗ Y) Z A ≫ (𝟙 (X ⊗ Y) ⊗ₘ (𝟙 Z ⊗ₘ g))) ◁ (k16Gen X Y (runit Z)).inv ≫
            (k16Gen (X ⊗ Y) Z g).hom ▷ (assoc X Y (Z ⊗ unitObj B) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ runit Z)))) ⊗≫
          (𝟙 ((X ⊗ Y) ⊗ Z) ⊗ₘ g) ◁ (pentagonator X Y Z (unitObj B)).inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ runit Z)) ⊗≫
          (𝟙 ((X ⊗ Y) ⊗ Z) ⊗ₘ g) ◁ (assoc X Y Z ⊗ₘ 𝟙 (unitObj B)) ◁ assoc X (Y ⊗ Z) (unitObj B) ◁
            (tensorLeftIso₁₂ X (rightTwoUnitor Y Z)).inv ⊗≫
          ((blockInterchange (assoc X Y Z) g).hom ▷ (assoc X (Y ⊗ Z) (unitObj B) ≫ (𝟙 X ⊗ₘ runit (Y ⊗ Z))) ≫
            ((assoc X Y Z ⊗ₘ 𝟙 A) ≫ (𝟙 (X ⊗ (Y ⊗ Z)) ⊗ₘ g)) ◁ (rightTwoUnitor X (Y ⊗ Z)).inv) ⊗≫
          (assoc X Y Z ⊗ₘ 𝟙 A) ◁ (𝟙 (X ⊗ (Y ⊗ Z)) ⊗ₘ g) ◁ (rightTwoUnitor X (Y ⊗ Z)).hom ⊗≫
          (assoc X Y Z ⊗ₘ 𝟙 A) ◁ ((k16Gen X (Y ⊗ Z) g).inv ▷ (𝟙 X ⊗ₘ runit (Y ⊗ Z))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (k16Gen (X ⊗ Y) Z g).hom (k16Gen X Y (runit Z)).inv,
          whisker_exchange (blockInterchange (assoc X Y Z) g).hom (rightTwoUnitor X (Y ⊗ Z)).inv]
    _ = 𝟙 _ ⊗≫ (assoc (X ⊗ Y) Z A ≫ (𝟙 (X ⊗ Y) ⊗ₘ (𝟙 Z ⊗ₘ g))) ◁ (k16Gen X Y (runit Z)).inv ⊗≫
          (k16Gen (X ⊗ Y) Z g).hom ▷ (assoc X Y (Z ⊗ unitObj B) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ runit Z))) ⊗≫
          (𝟙 ((X ⊗ Y) ⊗ Z) ⊗ₘ g) ◁ (pentagonator X Y Z (unitObj B)).inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ runit Z)) ⊗≫
          (((𝟙 ((X ⊗ Y) ⊗ Z) ⊗ₘ g) ≫ (assoc X Y Z ⊗ₘ 𝟙 (unitObj B))) ◁
              (assoc X (Y ⊗ Z) (unitObj B) ◁ (tensorLeftIso₁₂ X (rightTwoUnitor Y Z)).inv) ≫
            (blockInterchange (assoc X Y Z) g).hom ▷ (assoc X (Y ⊗ Z) (unitObj B) ≫ (𝟙 X ⊗ₘ runit (Y ⊗ Z)))) ⊗≫
          ((assoc X Y Z ⊗ₘ 𝟙 A) ≫ (𝟙 (X ⊗ (Y ⊗ Z)) ⊗ₘ g)) ◁
            ((rightTwoUnitor X (Y ⊗ Z)).inv ≫ (rightTwoUnitor X (Y ⊗ Z)).hom) ⊗≫
          (assoc X Y Z ⊗ₘ 𝟙 A) ◁ ((k16Gen X (Y ⊗ Z) g).inv ▷ (𝟙 X ⊗ₘ runit (Y ⊗ Z))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assoc (X ⊗ Y) Z A ≫ (𝟙 (X ⊗ Y) ⊗ₘ (𝟙 Z ⊗ₘ g))) ◁ (k16Gen X Y (runit Z)).inv ⊗≫
          (k16Gen (X ⊗ Y) Z g).hom ▷ (assoc X Y (Z ⊗ unitObj B) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ runit Z))) ⊗≫
          (𝟙 ((X ⊗ Y) ⊗ Z) ⊗ₘ g) ◁ (pentagonator X Y Z (unitObj B)).inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ runit Z)) ⊗≫
          (blockInterchange (assoc X Y Z) g).hom ▷
            (assoc X (Y ⊗ Z) (unitObj B) ≫ (𝟙 X ⊗ₘ assoc Y Z (unitObj B)) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ runit Z))) ⊗≫
          (assoc X Y Z ⊗ₘ 𝟙 A) ◁ (((𝟙 (X ⊗ (Y ⊗ Z)) ⊗ₘ g) ≫ assoc X (Y ⊗ Z) (unitObj B)) ◁
              (tensorLeftIso₁₂ X (rightTwoUnitor Y Z)).inv ≫
            (k16Gen X (Y ⊗ Z) g).inv ▷ (𝟙 X ⊗ₘ runit (Y ⊗ Z))) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id, whiskerLeft_id,
          whisker_exchange (blockInterchange (assoc X Y Z) g).hom
            (assoc X (Y ⊗ Z) (unitObj B) ◁ (tensorLeftIso₁₂ X (rightTwoUnitor Y Z)).inv)]
        bicategory
    _ = 𝟙 _ ⊗≫ (assoc (X ⊗ Y) Z A ≫ (𝟙 (X ⊗ Y) ⊗ₘ (𝟙 Z ⊗ₘ g))) ◁ (k16Gen X Y (runit Z)).inv ⊗≫
          ((k16Gen (X ⊗ Y) Z g).hom ▷ assoc X Y (Z ⊗ unitObj B) ≫ (α_ _ _ _).hom ≫
            (𝟙 ((X ⊗ Y) ⊗ Z) ⊗ₘ g) ◁ (pentagonator X Y Z (unitObj B)).inv ≫ (α_ _ _ _).inv ≫
            (blockInterchange (assoc X Y Z) g).hom ▷ (assoc X (Y ⊗ Z) (unitObj B) ≫ (𝟙 X ⊗ₘ assoc Y Z (unitObj B))) ≫
            (α_ _ _ _).hom ≫
            (assoc X Y Z ⊗ₘ 𝟙 A) ◁ ((α_ _ _ _).inv ≫ (k16Gen X (Y ⊗ Z) g).inv ▷ (𝟙 X ⊗ₘ assoc Y Z (unitObj B)) ≫
              (α_ _ _ _).hom)) ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ runit Z)) ⊗≫
          ((assoc X Y Z ⊗ₘ 𝟙 A) ≫ assoc X (Y ⊗ Z) A ≫ (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ g))) ◁
            (tensorLeftIso₁₂ X (rightTwoUnitor Y Z)).inv ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (k16Gen X (Y ⊗ Z) g).inv (tensorLeftIso₁₂ X (rightTwoUnitor Y Z)).inv]
        bicategory
    _ = _ := by
        rw [hP]
        bicategory

/-- **Shift 3** — the evaluator `a_{X,Y,Z} ⊙ u`, `u : X ⊗ (Y ⊗ Z) ⟶ T` (the pair `(X ⊗ Y, Z)` becomes `(X, Y ⊗ Z)`); the inverse direction
of Shift 1. `a_{X,Y,Z}` passes the two slot letters of `(X ⊗ Y, Z)` by `k16Gen X Y (R_Z)⁻¹`, `k16Gen X Y (U_Z ⊗ g)⁻¹`;
`a_{X⊗Y,Z,A} ⊙ a_{X,Y,Z⊗A} = (a ⊗ U_A) ⊙ a_{X,Y⊗Z,A} ⊙ (U_X ⊗ a_{Y,Z,A})` is the pentagonator backwards; inside `U_X ⊗ (−)` the window of
`(Y, Z)` closes to the slot block of `Y ⊗ Z` (`evalWindow Y Z g` backwards, through `tensorLeftComp₃`/`tensorLeftComp`).
Proof: as Shift 1 (or from Shift 1 at `u' = a ⊙ u` and `evalGen_natural_evaluator` along `assocCounit`: `a• ⊙ a ⊙ u ≅ u`). -/
theorem evalGen_assoc_evaluator {X Y Z T A : B} (u : X ⊗ (Y ⊗ Z) ⟶ T) (g : A ⟶ unitObj B) :
    evalGen (assoc X Y Z ≫ u) g =
      𝟙 _ ⊗≫
      (assoc (X ⊗ Y) Z A ≫ (𝟙 (X ⊗ Y) ⊗ₘ (𝟙 Z ⊗ₘ g))) ◁ ((k16Gen X Y (runit Z)).inv ▷ u) ⊗≫
      assoc (X ⊗ Y) Z A ◁ ((k16Gen X Y (𝟙 Z ⊗ₘ g)).inv ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ runit Z)) ≫ u)) ⊗≫
      (pentagonator X Y Z A).inv ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ runit Z)) ≫ u) ⊗≫
      ((assoc X Y Z ⊗ₘ 𝟙 A) ≫ assoc X (Y ⊗ Z) A) ◁
        (((tensorLeftComp₃ X (assoc Y Z A) (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g)) (𝟙 Y ⊗ₘ runit Z)).hom ≫
          (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (evalWindow Y Z g).inv) ≫
          (tensorLeftComp X (𝟙 (Y ⊗ Z) ⊗ₘ g) (runit (Y ⊗ Z))).inv) ▷ u) ⊗≫
      (assoc X Y Z ⊗ₘ 𝟙 A) ◁ evalGen u g ⊗≫
      (tensorIdCompRight g (assoc X Y Z) u).hom ▷ runit T ⊗≫ 𝟙 _ := by
  rw [evalGen_comp_evaluator_shift, shiftCell_assoc]
  bicategory

end Weak

end Cattrace.MonoidalBicategory
