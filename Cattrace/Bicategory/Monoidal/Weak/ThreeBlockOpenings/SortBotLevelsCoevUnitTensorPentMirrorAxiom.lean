import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevGenMirror
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitMates
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevUnitTensorPent
import Cattrace.Bicategory.VerticalMate
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitLayer
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocInvNatSymmVmateWeak

/-!
# Stay's unit equation U4 in `a•` form (for the mirror of (W2))

The weak class `MonoidalBicategoryWeak` states both unit equations (U1) `unit_IYZW` and (U4) `unit_XYZI` in `a` form (`assoc`,
`pentagonator`, `leftTwoUnitor`/`rightTwoUnitor`, `lunitNat (assoc)`/`runitNat (assoc)`, `assocNat`). The mirror dictionary of
`CANONICAL_FORMS.md` §5 sends `a ↦ a•`, so the token mirror of the LEFT unit equation (U1), which the lower proof
`lunitInvTensor_tensor_weak` rewrites with, is the RIGHT unit equation (U4) in `a•` form: `pentRev`, `rightTwoUnitorAssocInv`,
`runitNat (assocInv)`, `assocInvNat`, `tensorLeftIso₁₂ (rightTwoUnitorAssocInv …).symm`. The class has no such field; this module
transports `unit_XYZI` along every `a`-edge by the vertical-mate calculus (`IsModif.vmate`, `vmate_compNat`,
`IsModif.fullMate_vmate_counit`, the (V2) variation `varTgtFirst`), the right-unitor twin of G3/DC's private chain in
`EvalGenMirrorShiftAssoc` (`rightTwoUnitor_runitNat_assoc_inv_mirror`, the LEFT equation in `a•` form) and of
`SlotUnitForms/SinkUnitCarry.lean`'s quasistrict chain (`unit_XYZI_isModif` → `unit_XYZI_assocInv_isModif` →
`slotKappaInv_runit_isModif` → `slotKappaInv_runit_eq`; text patterns only, redone over `MonoidalBicategoryWeak` with
`slotKappa`/`slotKappaInv` written out). Cited from the library: `runitNat_id` (SlotRemovalSteps), `runitNat_comp_hom`
(UnitNatComp), `runitNat_natural` (TensoratorCellsNatural), `assocCounit_isModif` (ModificationAxioms), the generic
`map₂Iso_varTgtFirst_symm` (UnitLayer) and the `VerticalMate`/`Syllepsis` mate kit; private twins only of statements the library
has in the quasistrict binder or private (`IsModif.varTgtFirst` of Modif.lean, DC's `assocInvNat_symm_eq_vmate_dc`).

Main statement: `unit_XYZI_assocInv_form`, in exactly the `⊗≫` shape the mirror proof `lunitInvTensorMirror_tensor_weak`
(`SortBotLevelsCoevUnitTensorPentMirror`) rewrites with. Also the generic lemmas the mirror's pentagon letter needs:
`fullMate_whiskerLeft_demate` (the full reversal de-mated on the left, companion of Syllepsis' `fullMate_whiskerRight_demate`),
`compCounit₂_symm_symm_eq`, `whiskerLeftEquivCounit_symm_eq`, `whiskerRightEquivCounit_symm_eq`, `whiskerRightEquivUnit_symm_eq`
(the mirror's units and counits of `a• ⊣ a` are the inverted ones of `a ⊣ a•`).

Split out of the mirror module for the 60 s single-file limit (G1 hand EE, 2026-11-15; node `lem_three_block_openings_sort_bot_levels`,
part (W2°)). Imports: the three of the mirror module and the generic `VerticalMate` kit.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-- (V2) `varTgtFirst` preserves the modification axiom (private twin of `SlotUnitForms/Modif.lean`'s `IsModif.varTgtFirst`,
generic over a bicategory). -/
private theorem isModif_varTgtFirst_ee {C : Type*} [Bicategory C] {X X₁ Y Y₁ W W₁ : C} {xf : X ⟶ X₁} {yf : Y ⟶ Y₁}
    {wf : W ⟶ W₁} {e : X ⟶ Y} {e₁ : X₁ ⟶ Y₁} {e' : Y ⟶ X} {e₁' : Y₁ ⟶ X₁}
    {ε : e' ≫ e ≅ 𝟙 Y} {ε₁ : e₁' ≫ e₁ ≅ 𝟙 Y₁} {eN : xf ≫ e₁ ≅ e ≫ yf}
    {e'N : yf ≫ e₁' ≅ e' ≫ xf} (hε : IsModif (compNat e'N eN) (idNat yf) ε₁.hom ε.hom)
    {F : X ⟶ W} {F₁ : X₁ ⟶ W₁} {G' : Y ⟶ W} {G'₁ : Y₁ ⟶ W₁} {θ : F ≅ e ≫ G'} {θ₁ : F₁ ≅ e₁ ≫ G'₁}
    {nF : xf ≫ F₁ ≅ F ≫ wf} {nG : yf ≫ G'₁ ≅ G' ≫ wf} (hθ : IsModif nF (compNat eN nG) θ₁.hom θ.hom) :
    IsModif (compNat e'N nF) nG (varTgtFirst ε₁ θ₁).hom (varTgtFirst ε θ).hom := by
  unfold varTgtFirst
  exact (hθ.whiskerLeft e'N).comp ((IsModif.associator_inv e'N eN nG).comp
    ((hε.whiskerRight nG).comp (IsModif.leftUnitor nG)))

/-- `ρ_{X,Y⊗Z}` followed by `U_X ⊗ ρ_{Y,Z}`: the composite 2-unitor at `X ⊗ (Y ⊗ Z)` (UnitCarry's `rhoComp`, weak twin). -/
private def rhoComp_ee (X Y Z : B) :
    runit (X ⊗ (Y ⊗ Z)) ≅ (assoc X (Y ⊗ Z) (unitObj B) ≫ (𝟙 X ⊗ₘ assoc Y Z (unitObj B))) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ runit Z)) :=
  rightTwoUnitor X (Y ⊗ Z) ≪≫
    whiskerLeftIso (assoc X (Y ⊗ Z) (unitObj B)) (tensorLeftIso₁₂ X (rightTwoUnitor Y Z)) ≪≫ (α_ _ _ _).symm

/-- (A) Stay's U4 `unit_XYZI` as a modification identity along `a_{X,Y,Z}` (UnitCarry's `unit_XYZI_isModif`, weak twin, with
`slotKappa X Y (runit Z)` written out as `tensorIdLeft⁻¹ ▷ a ≪≫ assocNat`). -/
private theorem unit_XYZI_isModif_ee (X Y Z : B) :
    IsModif (runitNat (assoc X Y Z))
      (compNat (pentagonator X Y Z (unitObj B))
        (whiskerRightIso (tensorIdLeft X Y (runit Z)).symm (assoc X Y Z) ≪≫ assocNat (𝟙 X) (𝟙 Y) (runit Z)).symm)
      (rhoComp_ee X Y Z).hom (rightTwoUnitor (X ⊗ Y) Z).hom := by
  have h := MonoidalBicategoryWeak.unit_XYZI X Y Z
  simp only [bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    Category.id_comp, Category.comp_id, Bicategory.id_whiskerRight] at h
  simp only [Bicategory.whiskerLeft_comp] at h
  unfold IsModif rhoComp_ee
  simp only [compNat_hom, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_inv, Category.assoc, Bicategory.whiskerLeft_comp]
  rw [reassoc_of% h]
  simp only [← Bicategory.whiskerLeft_comp_assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight, Bicategory.whiskerLeft_id,
    Category.id_comp, Iso.hom_inv_id, Category.comp_id]

/-- (L) `R_{a•}` is the vertical mate of `R_a` along `a ⊗ U_I ⊣ a• ⊗ U_I` and `a ⊣ a•` (SinkUnitCarry's `runitNat_assocInv_eq`,
weak twin: `runitNat_natural` at the counit of `a`, `runitNat_comp_hom`, `runitNat_id_ee`, the right triangle of `a`). -/
private theorem runitNat_assocInv_eq_vmate_ee (X Y Z : B) :
    runitNat (assocInv X Y Z) =
      vmate (whiskerRightEquivCounit (assocCounit X Y Z) (unitObj B)) (assocUnit X Y Z) (runitNat (assoc X Y Z)) := by
  have hn := runitNat_natural (assocCounit X Y Z).hom
  rw [runitNat_comp_hom, runitNat_id] at hn
  simp only [unitSwapIso_hom, Iso.refl_inv, whiskerLeft_id, Category.comp_id, Category.assoc] at hn
  have hT : assocInv X Y Z ◁ (assocUnit X Y Z).hom ⊗≫ (assocCounit X Y Z).hom ▷ assocInv X Y Z =
      (ρ_ (assocInv X Y Z)).hom ≫ (λ_ (assocInv X Y Z)).inv :=
    ((assocEquiv B).app (X, Y, Z)).right_triangle_hom
  apply eq_vmate_of_whiskerRight _ _ (assocCounit X Y Z) hT
  simp only [whiskerRightEquivCounit, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    comp_whiskerRight, Category.assoc]
  rw [hn]
  simp

/-- (K) `κ⁻` at `R_Z` (`assocInvNat (U,U,R_Z) ≪≫ a• ◁ tensorIdLeft`) read backwards is the vertical mate of `κ` read backwards
(SinkUnitCarry's `slotKappaInv_symm_eq_vmate`, by DC's route: `assocInvNat_symm_eq_vmate_weak` (AssocInvNatSymmVmateWeak; formerly a private copy `assocInvNat_symm_eq_vmate_ee` here, removed at the in-place layering of 2026-11-15), `vmate_trans_whiskerRightIso`). -/
private theorem kappaInv_symm_eq_vmate_ee (X Y Z : B) :
    (assocInvNat (𝟙 X) (𝟙 Y) (runit Z) ≪≫ whiskerLeftIso (assocInv X Y (Z ⊗ unitObj B)) (tensorIdLeft X Y (runit Z))).symm =
      vmate (assocCounit X Y (Z ⊗ unitObj B)) (assocUnit X Y Z)
        (whiskerRightIso (tensorIdLeft X Y (runit Z)).symm (assoc X Y Z) ≪≫ assocNat (𝟙 X) (𝟙 Y) (runit Z)).symm := by
  have e : (whiskerRightIso (tensorIdLeft X Y (runit Z)).symm (assoc X Y Z) ≪≫ assocNat (𝟙 X) (𝟙 Y) (runit Z)).symm =
      (assocNat (𝟙 X) (𝟙 Y) (runit Z)).symm ≪≫ whiskerRightIso (tensorIdLeft X Y (runit Z)) (assoc X Y Z) := by
    ext; simp
  rw [e, vmate_trans_whiskerRightIso, ← assocInvNat_symm_eq_vmate_weak]
  ext; simp

/-- (C) U4 along `a•_{X,Y,Z}` (SinkUnitCarry's `unit_XYZI_assocInv_isModif`, weak twin): `IsModif.vmate` of (A) along
`a ⊗ U_I ⊣ a• ⊗ U_I` and `a ⊣ a•`, the mated squares identified by (L), `vmate_compNat` and (K). -/
private theorem unit_XYZI_assocInv_isModif_ee (X Y Z : B) :
    IsModif (runitNat (assocInv X Y Z))
      (compNat (vmate (whiskerRightEquivCounit (assocCounit X Y Z) (unitObj B)) (assocUnit X Y (Z ⊗ unitObj B))
          (pentagonator X Y Z (unitObj B)))
        (assocInvNat (𝟙 X) (𝟙 Y) (runit Z) ≪≫ whiskerLeftIso (assocInv X Y (Z ⊗ unitObj B)) (tensorIdLeft X Y (runit Z))).symm)
      (rightTwoUnitor (X ⊗ Y) Z).hom (rhoComp_ee X Y Z).hom := by
  have hT : (assocUnit X Y (Z ⊗ unitObj B)).hom ▷ assoc X Y (Z ⊗ unitObj B) ⊗≫
      assoc X Y (Z ⊗ unitObj B) ◁ (assocCounit X Y (Z ⊗ unitObj B)).hom =
      (λ_ (assoc X Y (Z ⊗ unitObj B))).hom ≫ (ρ_ (assoc X Y (Z ⊗ unitObj B))).inv :=
    ((assocEquiv B).app (X, Y, Z ⊗ unitObj B)).left_triangle_hom
  have h := IsModif.vmate (whiskerRightEquivCounit (assocCounit X Y Z) (unitObj B)) (assocUnit X Y Z)
    (unit_XYZI_isModif_ee X Y Z)
  rw [vmate_compNat _ _ (assocUnit X Y (Z ⊗ unitObj B)) (assocCounit X Y (Z ⊗ unitObj B)) hT,
    ← kappaInv_symm_eq_vmate_ee, ← runitNat_assocInv_eq_vmate_ee] at h
  exact h

/-- The full reversal of the pentagonator at `(X, Y, Z, I)` along the composite counit of `(a ⊗ U_I) ⊙ a ⊙ (U_X ⊗ a)` and the
composite unit of `a ⊙ a`: `pentRev X Y Z I` without its leading `α⁻¹` (`pentRev_hom_eq_ee`). -/
private def fMate_ee (X Y Z : B) :
    ((𝟙 X ⊗ₘ assocInv Y Z (unitObj B)) ≫ assocInv X (Y ⊗ Z) (unitObj B)) ≫ (assocInv X Y Z ⊗ₘ 𝟙 (unitObj B)) ≅
      assocInv X Y (Z ⊗ unitObj B) ≫ assocInv (X ⊗ Y) Z (unitObj B) :=
  fullMate (compCounit₂ (whiskerRightEquivCounit (assocCounit X Y Z) (unitObj B))
        (compCounit₂ (assocCounit X (Y ⊗ Z) (unitObj B)) (whiskerLeftEquivCounit X (assocCounit Y Z (unitObj B)))))
      (compUnit₂ (assocUnit (X ⊗ Y) Z (unitObj B)) (assocUnit X Y (Z ⊗ unitObj B)))
      (pentagonator X Y Z (unitObj B))

/-- `pentRev X Y Z I` on `hom` is `α⁻¹` then `fMate_ee X Y Z` (by definition). -/
private theorem pentRev_hom_eq_ee (X Y Z : B) :
    (pentRev X Y Z (unitObj B)).hom = (α_ _ _ _).inv ≫ (fMate_ee X Y Z).hom := rfl

/-- (T') U4 along every `a`-edge (SinkUnitCarry's `slotKappaInv_runit_isModif`, weak twin): along `a•_{X,Y,Z}`, `ρ• =
rightTwoUnitorAssocInv (X⊗Y) Z` and `rhoComp_ee` mated along the nest `(U_X ⊗ a•_{Y,Z,I}) ⊙ a•_{X,Y⊗Z,I}` are a modification from
the pasting of the full reversal of the pentagonator (`pentRev` without its leading `α⁻¹`) read backwards with `R_{a•}` to `κ⁻`
read backwards (`isModif_varTgtFirst_ee` with the counit compatibility `IsModif.fullMate_vmate_counit`). -/
private theorem kappaInv_runit_isModif_ee (X Y Z : B) :
    IsModif
      (compNat (fMate_ee X Y Z).symm (runitNat (assocInv X Y Z)))
      (assocInvNat (𝟙 X) (𝟙 Y) (runit Z) ≪≫ whiskerLeftIso (assocInv X Y (Z ⊗ unitObj B)) (tensorIdLeft X Y (runit Z))).symm
      (rightTwoUnitorAssocInv (X ⊗ Y) Z).hom
      (varTgtFirst (compCounit₂ (assocCounit X (Y ⊗ Z) (unitObj B)) (whiskerLeftEquivCounit X (assocCounit Y Z (unitObj B))))
        (rhoComp_ee X Y Z)).hom := by
  have hT : (assocUnit (X ⊗ Y) Z (unitObj B)).hom ▷ assoc (X ⊗ Y) Z (unitObj B) ⊗≫
      assoc (X ⊗ Y) Z (unitObj B) ◁ (assocCounit (X ⊗ Y) Z (unitObj B)).hom =
      (λ_ (assoc (X ⊗ Y) Z (unitObj B))).hom ≫ (ρ_ (assoc (X ⊗ Y) Z (unitObj B))).inv :=
    ((assocEquiv B).app (X ⊗ Y, Z, unitObj B)).left_triangle_hom
  exact isModif_varTgtFirst_ee
    (IsModif.fullMate_vmate_counit (whiskerRightEquivCounit (assocCounit X Y Z) (unitObj B))
      (compCounit₂ (assocCounit X (Y ⊗ Z) (unitObj B)) (whiskerLeftEquivCounit X (assocCounit Y Z (unitObj B))))
      (assocUnit (X ⊗ Y) Z (unitObj B)) (assocUnit X Y (Z ⊗ unitObj B)) (assocCounit (X ⊗ Y) Z (unitObj B)) hT
      (pentagonator X Y Z (unitObj B)))
    (unit_XYZI_assocInv_isModif_ee X Y Z)

/-- (R) `U_X ⊗ −` carries `ρ• = varTgtFirst ε ρ` (read backwards) to the mate of the images along the whiskered counit
(UnitLayer's generic `map₂Iso_varTgtFirst_symm` at `tensorLeft X`; the mirror of DC's `tensorRightIso₁₂_leftTwoUnitorAssocInv_symm_dc`). -/
private theorem tensorLeftIso₁₂_rightTwoUnitorAssocInv_symm_ee (X Y Z : B) :
    tensorLeftIso₁₂ X (rightTwoUnitorAssocInv Y Z).symm =
      (varTgtFirst (whiskerLeftEquivCounit X (assocCounit Y Z (unitObj B))) (tensorLeftIso₁₂ X (rightTwoUnitor Y Z))).symm := by
  have h := map₂Iso_varTgtFirst_symm (tensorLeft X) (assocCounit Y Z (unitObj B)) (rightTwoUnitor Y Z)
  simp only [tensorLeft_mapComp_eq, tensorLeft_mapId] at h
  exact h

/-- (R') the nest-mated component in the mirror's letters: `ρ•_{X,Y⊗Z}` under `U_X ⊗ a•`, then `U_X ⊗ ρ•_{Y,Z}⁻¹`
(`tensorLeftIso₁₂`): one interchange of `U_X ⊗ ρ_{Y,Z}` with the counit of `a_{X,Y⊗Z,I}`. Its right side is the normal form `N₀`
of the de-mated sides of `lunitInvTensorMirror_tensor_weak`. -/
private theorem nest_component_eq_ee (X Y Z : B) :
    (varTgtFirst (compCounit₂ (assocCounit X (Y ⊗ Z) (unitObj B)) (whiskerLeftEquivCounit X (assocCounit Y Z (unitObj B))))
      (rhoComp_ee X Y Z)).hom =
      (α_ _ _ _).hom ≫ (𝟙 X ⊗ₘ assocInv Y Z (unitObj B)) ◁ (rightTwoUnitorAssocInv X (Y ⊗ Z)).hom ≫
        (tensorLeftIso₁₂ X (rightTwoUnitorAssocInv Y Z).symm).inv := by
  rw [tensorLeftIso₁₂_rightTwoUnitorAssocInv_symm_ee]
  simp only [varTgtFirst, compCounit₂, rightTwoUnitorAssocInv, rhoComp_ee, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  calc _ = 𝟙 _ ⊗≫ (𝟙 X ⊗ₘ assocInv Y Z (unitObj B)) ◁ (assocInv X (Y ⊗ Z) (unitObj B) ◁ (rightTwoUnitor X (Y ⊗ Z)).hom) ⊗≫
        (𝟙 X ⊗ₘ assocInv Y Z (unitObj B)) ◁
          ((assocInv X (Y ⊗ Z) (unitObj B) ≫ assoc X (Y ⊗ Z) (unitObj B)) ◁ (tensorLeftIso₁₂ X (rightTwoUnitor Y Z)).hom ≫
            (assocCounit X (Y ⊗ Z) (unitObj B)).hom ▷ ((𝟙 X ⊗ₘ assoc Y Z (unitObj B)) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ runit Z)))) ⊗≫
        (whiskerLeftEquivCounit X (assocCounit Y Z (unitObj B))).hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ runit Z)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 X ⊗ₘ assocInv Y Z (unitObj B)) ◁ (assocInv X (Y ⊗ Z) (unitObj B) ◁ (rightTwoUnitor X (Y ⊗ Z)).hom) ⊗≫
        (𝟙 X ⊗ₘ assocInv Y Z (unitObj B)) ◁
          ((assocCounit X (Y ⊗ Z) (unitObj B)).hom ▷ (𝟙 X ⊗ₘ runit (Y ⊗ Z)) ≫
            𝟙 _ ◁ (tensorLeftIso₁₂ X (rightTwoUnitor Y Z)).hom) ⊗≫
        (whiskerLeftEquivCounit X (assocCounit Y Z (unitObj B))).hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ runit Z)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by bicategory

/-- **(ax•) Stay's U4 in `a•` form** (the token mirror of `unit_IYZW`): `π•_{X,Y,Z,I} ▷ R ⊙ a• ◁ ρ•_{X⊗Y,Z}` is `R_{a•}` under the nest,
`ρ•_{X,Y⊗Z}` under `U_X ⊗ a•`, `U_X ⊗ ρ•_{Y,Z}⁻¹` and `a•`'s naturality at `(U_X, U_Y, R_Z)` with `tensorIdLeft`. Read from (T') on homs,
with the nest component in letters (R'). This is the axiom `rhs_demate` rewrites with (the lower rewrites with `unit_IYZW` itself; the
class states `unit_XYZI` in `a` form, so the mirror transports it). -/
theorem unit_XYZI_assocInv_form (X Y Z : B) :
    (pentRev X Y Z (unitObj B)).hom ▷ runit ((X ⊗ Y) ⊗ Z) ⊗≫
        assocInv X Y (Z ⊗ unitObj B) ◁ (rightTwoUnitorAssocInv (X ⊗ Y) Z).hom =
      𝟙 (((𝟙 X ⊗ₘ assocInv Y Z (unitObj B)) ≫ assocInv X (Y ⊗ Z) (unitObj B) ≫ (assocInv X Y Z ⊗ₘ 𝟙 (unitObj B))) ≫
          runit ((X ⊗ Y) ⊗ Z)) ⊗≫
        (𝟙 X ⊗ₘ assocInv Y Z (unitObj B)) ◁ assocInv X (Y ⊗ Z) (unitObj B) ◁ (runitNat (assocInv X Y Z)).hom ⊗≫
        (𝟙 X ⊗ₘ assocInv Y Z (unitObj B)) ◁ ((rightTwoUnitorAssocInv X (Y ⊗ Z)).hom ▷ assocInv X Y Z) ⊗≫
        (tensorLeftIso₁₂ X (rightTwoUnitorAssocInv Y Z).symm).inv ▷ assocInv X Y Z ⊗≫
        ((assocInvNat (𝟙 X) (𝟙 Y) (runit Z)).hom ≫ assocInv X Y (Z ⊗ unitObj B) ◁ (tensorIdLeft X Y (runit Z)).hom) := by
  have h := (kappaInv_runit_isModif_ee X Y Z).eq
  rw [nest_component_eq_ee] at h
  simp only [compNat_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, Category.assoc] at h
  rw [pentRev_hom_eq_ee]
  calc _ = ((α_ _ _ _).inv ≫ (fMate_ee X Y Z).hom) ▷ runit ((X ⊗ Y) ⊗ Z) ≫ (α_ _ _ _).hom ≫
        ((assocInv X Y (Z ⊗ unitObj B) ◁ (rightTwoUnitorAssocInv (X ⊗ Y) Z).hom ≫
            assocInv X Y (Z ⊗ unitObj B) ◁ (tensorIdLeft X Y (runit Z)).inv ≫ (assocInvNat (𝟙 X) (𝟙 Y) (runit Z)).inv) ≫
          ((assocInvNat (𝟙 X) (𝟙 Y) (runit Z)).hom ≫ assocInv X Y (Z ⊗ unitObj B) ◁ (tensorIdLeft X Y (runit Z)).hom)) := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc, whiskerLeft_inv_hom, Category.comp_id]
        bicategory
    _ = _ := by
        rw [h]
        simp only [comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
          hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc]
        bicategory

/-! ### The pentagon letter `lunitPentCellMirror` against `pentRev` -/

end Cattrace.MonoidalBicategory
