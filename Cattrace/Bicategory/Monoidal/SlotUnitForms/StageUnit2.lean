import Cattrace.Bicategory.Monoidal.SlotUnitForms.StageUnit

/-!
# The unit letters at a tensor, square form, part 2: U3 (G3 a1c63; statement a36fb 05:40Z)

The proof of **`stageI_unit`** (U3): the letters `U_u ⊗ μ•_{t,T}` (`tlComp₁₂ u (middleTwoUnitorRev' t T)`) and `μ•_{u⊗t,T}` are a
modification between the square `slotKappa u t L•_T` of `U_t ⊗ L•_T` under the bundle and the pasting
`compNat (sqRunitInv u t T) (pentSq u t I T)` of the square of `R•_t ⊗ U_T` with the pentagonator square. It is the mate of
Stay's `unit_XYIW u t T` (the prism of `μ_{t,T}`, `π_{u,t,I,T}`, `μ_{u⊗t,T}`, `ρ_{u,t}`) through `assocEquiv`, `runitEquiv`,
`lunitEquiv`. The statement is byte-identical to the statement file `JumpUnitLetters_stmt.lean`; the defs it uses
(`sqRunitInv`, `runitInvTensorAssoc`, `pentSq`) are those of `SlotUnitForms.StageUnit`.

## The general de-matings (new here, reusable)

* **The square of `a` at a mated letter, two more slots.** Middle slot, unit form, for any adjoint equivalence `(E, E', η)`:
  `whiskerRightEquivUnit_whiskerLeft_eq`, `whiskerLeftEquivUnit_whiskerRight_eq`, **`assocNat_middle_unit_demate`**
  (`(U_u ⊗ E) ⊗ U_T` whiskered on `a_{(U_u,E',U_T)}` with the unit `(U_u ⊗ η) ⊗ U_T` in front is the unit `U_u ⊗ (η ⊗ U_T)` behind `a`
  and `a_{(U_u,E,U_T)}⁻¹`). Last slot, counit form, for any `ε : e' ≫ e ≅ 𝟙`: `whiskerLeftEquivCounit_whiskerLeft_inv_eq`,
  `whiskerLeftEquivCounit_tensorIdLeft_inv_eq` (with the unit constraints `tensorIdLeft`), **`slotKappa_last_counit_demate`**
  (`(slotKappa u t e')⁻¹` with the counit `U_u ⊗ (U_t ⊗ ε)` after `a` is the counit `U_{u⊗t} ⊗ ε` before `a` and `slotKappa u t e`).
  Both from `assocNat_split` and `assocNat_id_id_id`, as UnitMates2's first-slot/middle-slot versions.
* **Full reversals through a unit.** `fullMate_whiskerLeft_unit_demate` (`ηF ≫ F ◁ Γ^• = ηG ≫ Γ⁻¹ ▷ G'`, the unit twin of
  Syllepsis' `fullMate_whiskerRight_demate`); `runitInvOfTensor_unit_demate`, **`runitInvTensorAssoc_demate`**
  (`R_{u⊗t} ◁ (U_u ⊗ R•_t ≅ R•_{u⊗t} ⊙ a)` closed by the unit of `R_{u⊗t}` is `ρ_{u,t}` and the inverse unit of `U_u ⊗ R_t`; the `a`
  zigzag cancels); `Pseudofunctor.map₂_unit_demate` (a pseudofunctor carries a unit-closed de-mating), and the carried forms
  `trComp₁₂_runitInvTensorAssoc_demate` (by `− ⊗ T`), `tlComp₁₂_middleTwoUnitorRev'_demate` and `…_inv` (`middleTwoUnitorRev'_demate`
  by `u ⊗ −`), `middleTwoUnitorRev'_demate_inv'` (the inverted `(M)`, general in `u Z`).

## The proof of U3

`Φ(ξ) := fP ◁ (ρ⁻¹ ≫ a ◁ εS⁻¹ ≫ α⁻¹ ≫ ξ ▷ g ≫ α) ≫ α⁻¹ ≫ (α⁻¹ ≫ ηF⁻¹ ▷ _ ≫ λ) ▷ _` with `fP = R_{u⊗t} ⊗ U_T` (unit `ηF`) and
`g = U_u ⊗ (U_t ⊗ L_T)` (counit `εS`), as for U2. `Φ` of the right side (`stageI_rhs_demate`) is
`N₀ := μ_{u⊗t,T} ▷ a ≫ α ≫ a_{u⊗t,I,T} ◁ slotKappa u t L_T` by `slotKappa_last_counit_demate` and
`middleTwoUnitorRev'_demate_inv'`. `Φ` of the left side (`stageI_lhs_demate`, 19 steps, `maxHeartbeats 800000`) is `N₀` too:
`trComp₁₂_runitInvTensorAssoc_demate` turns `ηF` into `ρ_{u,t} ⊗ U_T` and the unit of `(U_u ⊗ R_t) ⊗ U_T`;
`sqRunitInv_square_demate` (the middle-slot unit de-mating at `R_t`, inverted) turns that into `a_{(U_u,R_t,U_T)}` and the unit of
`U_u ⊗ (R_t ⊗ U_T)`; `tlComp₁₂_middleTwoUnitorRev'_demate_inv` turns `U_u ⊗ μ•'_{t,T}` into `U_u ⊗ μ_{t,T}`; what is left is Stay's
`unit_XYIW` read forwards; the inverse pairs cancel. `Φ` is injective as in U2.

Axioms: `#print axioms stageI_unit` gives `propext`, `Classical.choice`, `Quot.sound`; no `sorry`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

noncomputable section

section MiddleUnit

variable (u : B) {X X' : B} {E : X ⟶ X'} {E' : X' ⟶ X} (η : 𝟙 X ≅ E ≫ E') (T : B)

/-- (B1, middle unit) The doubly whiskered unit `(U_u ⊗ η) ⊗ U_T`, against the left tensorator junk of `assocNat_split`. -/
theorem whiskerRightEquivUnit_whiskerLeft_eq :
    (whiskerRightEquivUnit (whiskerLeftEquivUnit u η) T).hom =
      (tensorIdLeft u X (𝟙 T) ≪≫ (tensorFun B).mapId (u ⊗ X, T)).inv ≫
        ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 u)).symm η) ≪≫
            (tensorFun B).mapComp (𝟙 u ×ₘ E) (𝟙 u ×ₘ E')) (λ_ (𝟙 T)).symm) ≪≫
          (tensorFun B).mapComp ((𝟙 u ⊗ₘ E) ×ₘ 𝟙 T) ((𝟙 u ⊗ₘ E') ×ₘ 𝟙 T)).hom := by
  simp only [whiskerRightEquivUnit, whiskerLeftEquivUnit, tensorRightComp, tensorLeftComp, tensorIdLeft, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom,
    Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simp) (by simp)

/-- (B2, middle unit) The doubly whiskered unit `U_u ⊗ (η ⊗ U_T)`, against the right tensorator junk of `assocNat_split`. -/
theorem whiskerLeftEquivUnit_whiskerRight_eq :
    (whiskerLeftEquivUnit u (whiskerRightEquivUnit η T)).hom =
      (tlWhisk u ((tensorFun B).mapId (X, T)) ≪≫ (tensorFun B).mapId (u, X ⊗ T)).inv ≫
        ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 u)).symm ((tensorFun B).map₂Iso (Iso.prod η (λ_ (𝟙 T)).symm) ≪≫
            (tensorFun B).mapComp (E ×ₘ 𝟙 T) (E' ×ₘ 𝟙 T))) ≪≫
          (tensorFun B).mapComp (𝟙 u ×ₘ (E ⊗ₘ 𝟙 T)) (𝟙 u ×ₘ (E' ⊗ₘ 𝟙 T))).hom := by
  simp only [whiskerRightEquivUnit, whiskerLeftEquivUnit, tensorRightComp, tensorLeftComp, tlWhisk, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom,
    Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simp) (by simp)

set_option hygiene false in
local notation "A₀" => (assoc u X T)
set_option hygiene false in
local notation "A₁" => (assoc u X' T)
set_option hygiene false in
local notation "pB" => ((𝟙 u ⊗ₘ E) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "sB" => ((𝟙 u ⊗ₘ E') ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "pT" => (𝟙 u ⊗ₘ (E ⊗ₘ 𝟙 T))
set_option hygiene false in
local notation "sT" => (𝟙 u ⊗ₘ (E' ⊗ₘ 𝟙 T))
set_option hygiene false in
local notation "ηB" => (whiskerRightEquivUnit (whiskerLeftEquivUnit u η) T)
set_option hygiene false in
local notation "ηT" => (whiskerLeftEquivUnit u (whiskerRightEquivUnit η T))
set_option hygiene false in
local notation "ι" => (tensorIdLeft u X (𝟙 T) ≪≫ (tensorFun B).mapId (u ⊗ X, T))
set_option hygiene false in
local notation "κ" => (tlWhisk u ((tensorFun B).mapId (X, T)) ≪≫ (tensorFun B).mapId (u, X ⊗ T))
set_option hygiene false in
local notation "J₁" => ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 u)).symm η) ≪≫
  (tensorFun B).mapComp (𝟙 u ×ₘ E) (𝟙 u ×ₘ E')) (λ_ (𝟙 T)).symm) ≪≫
  (tensorFun B).mapComp ((𝟙 u ⊗ₘ E) ×ₘ 𝟙 T) ((𝟙 u ⊗ₘ E') ×ₘ 𝟙 T))
set_option hygiene false in
local notation "J₂" => ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 u)).symm ((tensorFun B).map₂Iso (Iso.prod η (λ_ (𝟙 T)).symm) ≪≫
  (tensorFun B).mapComp (E ×ₘ 𝟙 T) (E' ×ₘ 𝟙 T))) ≪≫
  (tensorFun B).mapComp (𝟙 u ×ₘ (E ⊗ₘ 𝟙 T)) (𝟙 u ×ₘ (E' ⊗ₘ 𝟙 T)))
set_option hygiene false in
local notation "J₁a" => ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 u)).symm η) ≪≫
  (tensorFun B).mapComp (𝟙 u ×ₘ E) (𝟙 u ×ₘ E')) (λ_ (𝟙 T)).symm))
set_option hygiene false in
local notation "J₁b" => ((tensorFun B).mapComp ((𝟙 u ⊗ₘ E) ×ₘ 𝟙 T) ((𝟙 u ⊗ₘ E') ×ₘ 𝟙 T))
set_option hygiene false in
local notation "J₂a" => ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 u)).symm ((tensorFun B).map₂Iso (Iso.prod η (λ_ (𝟙 T)).symm) ≪≫
  (tensorFun B).mapComp (E ×ₘ 𝟙 T) (E' ×ₘ 𝟙 T))))
set_option hygiene false in
local notation "J₂b" => ((tensorFun B).mapComp (𝟙 u ×ₘ (E ⊗ₘ 𝟙 T)) (𝟙 u ×ₘ (E' ⊗ₘ 𝟙 T)))
set_option hygiene false in
local notation "mI₁" => ((tensorFun B).mapId (u ⊗ X, T))
set_option hygiene false in
local notation "mI₂" => ((tensorFun B).mapId (u, X ⊗ T))
set_option hygiene false in
local notation "tIL" => (tensorIdLeft u X (𝟙 T))
set_option hygiene false in
local notation "tlW" => (tlWhisk u ((tensorFun B).mapId (X, T)))

/-- **(G2) The naturality square of `a` at the adjoint inverse `E'` in the middle slot is the mate of the square at `E`,
unit form**: with the unit `(U_u ⊗ η) ⊗ U_T` in front, `(U_u ⊗ E) ⊗ U_T` whiskered on `a_{(U_u,E',U_T)}` equals the unit
`U_u ⊗ (η ⊗ U_T)` behind `a` and `a_{(U_u,E,U_T)}⁻¹` (`assocNat_split` at `η`, `assocNat_id_id_id`). -/
theorem assocNat_middle_unit_demate :
    (λ_ A₀).inv ≫ (ηB).hom ▷ A₀ ≫ (α_ pB sB A₀).hom ≫ pB ◁ (assocNat (𝟙 u) E' (𝟙 T)).hom =
      (ρ_ A₀).inv ≫ A₀ ◁ (ηT).hom ≫ (α_ A₀ pT sT).inv ≫ (assocNat (𝟙 u) E (𝟙 T)).inv ▷ sT ≫ (α_ pB A₁ sT).hom := by
  have S := BraidedMonoidalBicategory.assocNat_split (λ_ (𝟙 u)).symm η (λ_ (𝟙 T)).symm
  rw [assocNat_id_id_id] at S
  have S₂ : whiskerRightIso (J₁) A₀ ≪≫ squarePaste (assocNat (𝟙 u) E (𝟙 T)) (assocNat (𝟙 u) E' (𝟙 T)) =
      unitSwapIso (ι) (κ) A₀ ≪≫ whiskerLeftIso A₀ (J₂) := by
    generalize (J₂) = J at S ⊢
    rw [S]
    ext
    simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id,
      whiskerLeft_id, Category.comp_id]
  have S3 := congrArg Iso.hom S₂
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom, unitSwapIso_hom, squarePaste_hom,
    Category.assoc] at S3
  have S4 : ((J₁a).hom ≫ (J₁b).hom) ▷ A₀ ≫ (α_ pB sB A₀).hom ≫ pB ◁ (assocNat (𝟙 u) E' (𝟙 T)).hom ≫
      (α_ pB A₁ sT).inv ≫ (assocNat (𝟙 u) E (𝟙 T)).hom ▷ sT ≫ (α_ A₀ pT sT).hom =
      ((tIL).hom ≫ (mI₁).hom) ▷ A₀ ≫ (λ_ A₀).hom ≫ (ρ_ A₀).inv ≫ A₀ ◁ ((mI₂).inv ≫ (tlW).inv) ≫
        A₀ ◁ ((J₂a).hom ≫ (J₂b).hom) := S3
  have B1 := whiskerRightEquivUnit_whiskerLeft_eq u η T
  have B2 := whiskerLeftEquivUnit_whiskerRight_eq u η T
  simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc] at B1 B2
  have hι : ((mI₁).inv ≫ (tIL).inv) ≫ ((tIL).hom ≫ (mI₁).hom) = 𝟙 _ := by simp
  rw [B1, ← cancel_mono ((α_ pB A₁ sT).inv ≫ (assocNat (𝟙 u) E (𝟙 T)).hom ▷ sT ≫ (α_ A₀ pT sT).hom)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id, Category.comp_id]
  calc _ = 𝟙 _ ⊗≫ ((mI₁).inv ≫ (tIL).inv) ▷ A₀ ⊗≫
          (((J₁a).hom ≫ (J₁b).hom) ▷ A₀ ≫ (α_ pB sB A₀).hom ≫ pB ◁ (assocNat (𝟙 u) E' (𝟙 T)).hom ≫
            (α_ pB A₁ sT).inv ≫ (assocNat (𝟙 u) E (𝟙 T)).hom ▷ sT ≫ (α_ A₀ pT sT).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (((mI₁).inv ≫ (tIL).inv) ≫ ((tIL).hom ≫ (mI₁).hom)) ▷ A₀ ⊗≫
          A₀ ◁ ((mI₂).inv ≫ (tlW).inv ≫ (J₂a).hom ≫ (J₂b).hom) ⊗≫ 𝟙 _ := by
        rw [S4]; bicategory
    _ = _ := by rw [hι, ← B2]; bicategory

end MiddleUnit

section LastCounit

variable (u t : B) {X Y : B} {e : X ⟶ Y} {e' : Y ⟶ X} (ε : e' ≫ e ≅ 𝟙 Y)

set_option hygiene false in
local notation "tB" => ((𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ e')
set_option hygiene false in
local notation "eB" => ((𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ e)
set_option hygiene false in
local notation "t₀" => (𝟙 (u ⊗ t) ⊗ₘ e')
set_option hygiene false in
local notation "e₀" => (𝟙 (u ⊗ t) ⊗ₘ e)
set_option hygiene false in
local notation "sT" => (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ e'))
set_option hygiene false in
local notation "gT" => (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ e))
set_option hygiene false in
local notation "A" => (assoc u t Y)
set_option hygiene false in
local notation "A'" => (assoc u t X)
set_option hygiene false in
local notation "εS" => (whiskerLeftEquivCounit u (whiskerLeftEquivCounit t ε))
set_option hygiene false in
local notation "εB" => (whiskerLeftEquivCounit (u ⊗ t) ε)
set_option hygiene false in
local notation "ι" => (tensorIdLeft u t (𝟙 Y) ≪≫ (tensorFun B).mapId (u ⊗ t, Y))
set_option hygiene false in
local notation "κ" => (tlWhisk u ((tensorFun B).mapId (t, Y)) ≪≫ (tensorFun B).mapId (u, t ⊗ Y))
set_option hygiene false in
local notation "J₁" => ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 u)).symm (λ_ (𝟙 t)).symm) ≪≫
  (tensorFun B).mapComp (𝟙 u ×ₘ 𝟙 t) (𝟙 u ×ₘ 𝟙 t)) ε.symm) ≪≫
  (tensorFun B).mapComp ((𝟙 u ⊗ₘ 𝟙 t) ×ₘ e') ((𝟙 u ⊗ₘ 𝟙 t) ×ₘ e))
set_option hygiene false in
local notation "J₂" => ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 u)).symm ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 t)).symm ε.symm) ≪≫
  (tensorFun B).mapComp (𝟙 t ×ₘ e') (𝟙 t ×ₘ e))) ≪≫
  (tensorFun B).mapComp (𝟙 u ×ₘ (𝟙 t ⊗ₘ e')) (𝟙 u ×ₘ (𝟙 t ⊗ₘ e)))
set_option hygiene false in
local notation "J₁a" => ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 u)).symm (λ_ (𝟙 t)).symm) ≪≫
  (tensorFun B).mapComp (𝟙 u ×ₘ 𝟙 t) (𝟙 u ×ₘ 𝟙 t)) ε.symm))
set_option hygiene false in
local notation "J₁b" => ((tensorFun B).mapComp ((𝟙 u ⊗ₘ 𝟙 t) ×ₘ e') ((𝟙 u ⊗ₘ 𝟙 t) ×ₘ e))
set_option hygiene false in
local notation "J₂a" => ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 u)).symm ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 t)).symm ε.symm) ≪≫
  (tensorFun B).mapComp (𝟙 t ×ₘ e') (𝟙 t ×ₘ e))))
set_option hygiene false in
local notation "J₂b" => ((tensorFun B).mapComp (𝟙 u ×ₘ (𝟙 t ⊗ₘ e')) (𝟙 u ×ₘ (𝟙 t ⊗ₘ e)))
set_option hygiene false in
local notation "mI₁" => ((tensorFun B).mapId (u ⊗ t, Y))
set_option hygiene false in
local notation "mI₂" => ((tensorFun B).mapId (u, t ⊗ Y))
set_option hygiene false in
local notation "tIL" => (tensorIdLeft u t (𝟙 Y))
set_option hygiene false in
local notation "tlW" => (tlWhisk u ((tensorFun B).mapId (t, Y)))
set_option hygiene false in
local notation "tILe" => (tensorIdLeft u t e)
set_option hygiene false in
local notation "tILe'" => (tensorIdLeft u t e')

/-- (B2, last counit) The doubly whiskered counit `U_u ⊗ (U_t ⊗ ε)`, against the right tensorator junk of `assocNat_split`. -/
theorem whiskerLeftEquivCounit_whiskerLeft_inv_eq :
    (εS).inv = (κ).inv ≫ (J₂).hom := by
  simp only [whiskerLeftEquivCounit, tensorLeftComp, tlWhisk, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_inv, Category.assoc]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simp) (by simp)

/-- (B1, last counit) The whiskered counit `U_{u⊗t} ⊗ ε`, against the left tensorator junk of `assocNat_split` and the unit
constraints `tensorIdLeft`. -/
theorem whiskerLeftEquivCounit_tensorIdLeft_inv_eq :
    (εB).inv = (ι).inv ≫ (J₁).hom ≫ (tILe').hom ▷ eB ≫ t₀ ◁ (tILe).hom := by
  simp only [whiskerLeftEquivCounit, tensorLeftComp, tensorIdLeft, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    Category.assoc]
  have n1 : ((tensorFun B).mapComp ((𝟙 u ⊗ₘ 𝟙 t) ×ₘ e') ((𝟙 u ⊗ₘ 𝟙 t) ×ₘ e)).hom ≫
      (tensorFun B).map₂ (((tensorFun B).mapId (u, t)).hom ×ₘ 𝟙 e') ▷ eB =
      (tensorFun B).map₂ ((((tensorFun B).mapId (u, t)).hom ×ₘ 𝟙 e') ▷ ((𝟙 u ⊗ₘ 𝟙 t) ×ₘ e)) ≫
      ((tensorFun B).mapComp (𝟙 (u ⊗ t) ×ₘ e') ((𝟙 u ⊗ₘ 𝟙 t) ×ₘ e)).hom := by
    rw [(tensorFun B).map₂_whisker_right]; simp
  have n2 : ((tensorFun B).mapComp (𝟙 (u ⊗ t) ×ₘ e') ((𝟙 u ⊗ₘ 𝟙 t) ×ₘ e)).hom ≫
      t₀ ◁ (tensorFun B).map₂ (((tensorFun B).mapId (u, t)).hom ×ₘ 𝟙 e) =
      (tensorFun B).map₂ ((𝟙 (u ⊗ t) ×ₘ e') ◁ (((tensorFun B).mapId (u, t)).hom ×ₘ 𝟙 e)) ≫
      ((tensorFun B).mapComp (𝟙 (u ⊗ t) ×ₘ e') (𝟙 (u ⊗ t) ×ₘ e)).hom := by
    rw [(tensorFun B).map₂_whisker_left]; simp
  rw [reassoc_of% n1, n2]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  refine Prod.ext ?_ ?_
  · simp
    have ax : ((tensorFun B).mapComp (𝟙 u ×ₘ 𝟙 t) (𝟙 u ×ₘ 𝟙 t)).hom ≫
        ((tensorFun B).mapId (u, t)).hom ▷ (tensorFun B).map (𝟙 u ×ₘ 𝟙 t) ≫ (λ_ ((tensorFun B).map (𝟙 u ×ₘ 𝟙 t))).hom =
        (tensorFun B).map₂ (λ_ (𝟙 u ×ₘ 𝟙 t)).hom := ((tensorFun B).map₂_left_unitor (𝟙 u ×ₘ 𝟙 t)).symm
    have e2 : ((ρ_ (𝟙 u)).inv ×ₘ (ρ_ (𝟙 t)).inv) ≫ (λ_ (𝟙 u ×ₘ 𝟙 t)).hom = 𝟙 _ := Prod.ext (by simp) (by simp)
    rw [reassoc_of% ax, ← PrelaxFunctor.map₂_comp_assoc, e2, PrelaxFunctor.map₂_id, Category.id_comp,
      Iso.inv_hom_id_assoc]
  · simp

/-- **(G1) The square `slotKappa` of `a` at the adjoint inverse `e'` in the last slot is the mate of the square at `e`, counit
form**: `(slotKappa u t e')⁻¹` with the counit `U_u ⊗ (U_t ⊗ ε)` inserted after `a` equals the counit `U_{u⊗t} ⊗ ε` inserted
before `a` followed by `slotKappa u t e` (`assocNat_split` at `ε⁻¹`, `assocNat_id_id_id`, the unit constraints
`tensorIdLeft` of `slotKappa` against those of the whiskered counit). -/
theorem slotKappa_last_counit_demate :
    (ρ_ A).inv ≫ A ◁ (εS).inv ≫ (α_ A sT gT).inv ≫ (slotKappa u t e').inv ▷ gT ≫ (α_ t₀ A' gT).hom =
      (λ_ A).inv ≫ (εB).inv ▷ A ≫ (α_ t₀ e₀ A).hom ≫ t₀ ◁ (slotKappa u t e).hom := by
  have S := BraidedMonoidalBicategory.assocNat_split (λ_ (𝟙 u)).symm (λ_ (𝟙 t)).symm ε.symm
  rw [assocNat_id_id_id] at S
  have S₂ : whiskerRightIso (J₁) A ≪≫ squarePaste (assocNat (𝟙 u) (𝟙 t) e') (assocNat (𝟙 u) (𝟙 t) e) =
      unitSwapIso (ι) (κ) A ≪≫ whiskerLeftIso A (J₂) := by
    generalize (J₂) = J at S ⊢
    rw [S]
    ext
    simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id,
      whiskerLeft_id, Category.comp_id]
  have S3 := congrArg Iso.hom S₂
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom, unitSwapIso_hom, squarePaste_hom,
    Category.assoc] at S3
  have S4 : ((J₁a).hom ≫ (J₁b).hom) ▷ A ≫ (α_ tB eB A).hom ≫ tB ◁ (assocNat (𝟙 u) (𝟙 t) e).hom ≫
      (α_ tB A' gT).inv ≫ (assocNat (𝟙 u) (𝟙 t) e').hom ▷ gT ≫ (α_ A sT gT).hom =
      ((tIL).hom ≫ (mI₁).hom) ▷ A ≫ (λ_ A).hom ≫ (ρ_ A).inv ≫ A ◁ ((mI₂).inv ≫ (tlW).inv) ≫
        A ◁ ((J₂a).hom ≫ (J₂b).hom) := S3
  have B1 := whiskerLeftEquivCounit_tensorIdLeft_inv_eq u t ε
  have B2 := whiskerLeftEquivCounit_whiskerLeft_inv_eq u t ε
  simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc] at B1 B2
  have hι : ((mI₁).inv ≫ (tIL).inv) ≫ ((tIL).hom ≫ (mI₁).hom) = 𝟙 _ := by simp
  have key : (εB).inv ▷ A ≫ (α_ t₀ e₀ A).hom ≫ t₀ ◁ (slotKappa u t e).hom ≫ (α_ t₀ A' gT).inv ≫
      (slotKappa u t e').hom ▷ gT ≫ (α_ A sT gT).hom = (λ_ A).hom ≫ (ρ_ A).inv ≫ A ◁ (εS).inv := by
    simp only [slotKappa, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom]
    calc _ = 𝟙 _ ⊗≫ ((mI₁).inv ≫ (tIL).inv) ▷ A ⊗≫ ((J₁a).hom ≫ (J₁b).hom) ▷ A ⊗≫
            (tILe').hom ▷ (eB ≫ A) ⊗≫ t₀ ◁ ((tILe).hom ▷ A ≫ (tILe).inv ▷ A) ⊗≫
            t₀ ◁ (assocNat (𝟙 u) (𝟙 t) e).hom ⊗≫ ((tILe').inv ▷ A') ▷ gT ⊗≫
            (assocNat (𝟙 u) (𝟙 t) e').hom ▷ gT ⊗≫ 𝟙 _ := by
          rw [B1]; bicategory
      _ = 𝟙 _ ⊗≫ ((mI₁).inv ≫ (tIL).inv) ▷ A ⊗≫ ((J₁a).hom ≫ (J₁b).hom) ▷ A ⊗≫
            ((tILe').hom ▷ (eB ≫ A) ≫ t₀ ◁ (assocNat (𝟙 u) (𝟙 t) e).hom) ⊗≫ ((tILe').inv ▷ A') ▷ gT ⊗≫
            (assocNat (𝟙 u) (𝟙 t) e').hom ▷ gT ⊗≫ 𝟙 _ := by
          rw [hom_inv_whiskerRight, whiskerLeft_id]; bicategory
      _ = 𝟙 _ ⊗≫ ((mI₁).inv ≫ (tIL).inv) ▷ A ⊗≫ ((J₁a).hom ≫ (J₁b).hom) ▷ A ⊗≫
            (tB ◁ (assocNat (𝟙 u) (𝟙 t) e).hom ≫ (tILe').hom ▷ (A' ≫ gT)) ⊗≫ ((tILe').inv ▷ A') ▷ gT ⊗≫
            (assocNat (𝟙 u) (𝟙 t) e').hom ▷ gT ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫ ((mI₁).inv ≫ (tIL).inv) ▷ A ⊗≫ ((J₁a).hom ≫ (J₁b).hom) ▷ A ⊗≫
            tB ◁ (assocNat (𝟙 u) (𝟙 t) e).hom ⊗≫ ((tILe').hom ▷ (A' ≫ gT) ≫ (tILe').inv ▷ (A' ≫ gT)) ⊗≫
            (assocNat (𝟙 u) (𝟙 t) e').hom ▷ gT ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ ((mI₁).inv ≫ (tIL).inv) ▷ A ⊗≫
            (((J₁a).hom ≫ (J₁b).hom) ▷ A ≫ (α_ tB eB A).hom ≫ tB ◁ (assocNat (𝟙 u) (𝟙 t) e).hom ≫
              (α_ tB A' gT).inv ≫ (assocNat (𝟙 u) (𝟙 t) e').hom ▷ gT ≫ (α_ A sT gT).hom) ⊗≫ 𝟙 _ := by
          rw [hom_inv_whiskerRight]; bicategory
      _ = 𝟙 _ ⊗≫ (((mI₁).inv ≫ (tIL).inv) ≫ ((tIL).hom ≫ (mI₁).hom)) ▷ A ⊗≫
            A ◁ ((mI₂).inv ≫ (tlW).inv ≫ (J₂a).hom ≫ (J₂b).hom) ⊗≫ 𝟙 _ := by
          rw [S4]; bicategory
      _ = _ := by rw [hι, ← B2]; bicategory
  calc _ = (λ_ A).inv ≫ ((λ_ A).hom ≫ (ρ_ A).inv ≫ A ◁ (εS).inv) ≫ (α_ A sT gT).inv ≫
          (slotKappa u t e').inv ▷ gT ≫ (α_ t₀ A' gT).hom := by simp
    _ = _ := by
        rw [← key]
        simp only [Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id, Category.comp_id]

end LastCounit

section FullMateUnit

variable {C : Type u} [Bicategory.{w, v} C] {X Y : C}

/-- **A full reversal de-mated through the unit of `F`**: for `Γ : F ≅ G` with `F ⊣ F'` (unit `ηF`, counit `εF`, left triangle)
and `ηG` a unit of `G`, `ηF ≫ F ◁ Γ^• = ηG ≫ Γ⁻¹ ▷ G'` (the unit twin of `fullMate_whiskerRight_demate`). -/
theorem fullMate_whiskerLeft_unit_demate {F G : X ⟶ Y} {F' G' : Y ⟶ X} (ηF : 𝟙 X ≅ F ≫ F') (εF : F' ≫ F ≅ 𝟙 Y)
    (tri : ηF.hom ▷ F ≫ (α_ F F' F).hom ≫ F ◁ εF.hom = (λ_ F).hom ≫ (ρ_ F).inv) (ηG : 𝟙 X ≅ G ≫ G') (Γ : F ≅ G) :
    ηF.hom ≫ F ◁ (fullMate εF ηG Γ).hom = ηG.hom ≫ Γ.inv ▷ G' := by
  simp only [fullMate, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 (𝟙 X) ⊗≫ (ηF.hom ▷ 𝟙 X ≫ (F ≫ F') ◁ ηG.hom) ⊗≫ (F ≫ F') ◁ (Γ.inv ▷ G') ⊗≫ F ◁ (εF.hom ▷ G') ⊗≫
          𝟙 (F ≫ G') := by
        bicategory
    _ = 𝟙 (𝟙 X) ⊗≫ (𝟙 X ◁ ηG.hom ≫ ηF.hom ▷ (G ≫ G')) ⊗≫ (F ≫ F') ◁ (Γ.inv ▷ G') ⊗≫ F ◁ (εF.hom ▷ G') ⊗≫
          𝟙 (F ≫ G') := by
        rw [← whisker_exchange]
    _ = 𝟙 (𝟙 X) ⊗≫ 𝟙 X ◁ ηG.hom ⊗≫ (ηF.hom ▷ (G ≫ G') ≫ (F ≫ F') ◁ (Γ.inv ▷ G')) ⊗≫ F ◁ (εF.hom ▷ G') ⊗≫
          𝟙 (F ≫ G') := by
        bicategory
    _ = 𝟙 (𝟙 X) ⊗≫ 𝟙 X ◁ ηG.hom ⊗≫ (𝟙 X ◁ (Γ.inv ▷ G') ≫ ηF.hom ▷ (F ≫ G')) ⊗≫ F ◁ (εF.hom ▷ G') ⊗≫
          𝟙 (F ≫ G') := by
        rw [← whisker_exchange]
    _ = 𝟙 (𝟙 X) ⊗≫ 𝟙 X ◁ ηG.hom ⊗≫ 𝟙 X ◁ (Γ.inv ▷ G') ⊗≫
          (ηF.hom ▷ F ≫ (α_ F F' F).hom ≫ F ◁ εF.hom) ▷ G' ⊗≫ 𝟙 (F ≫ G') := by
        bicategory
    _ = _ := by rw [tri]; bicategory

end FullMateUnit

section RunitInvTensorAssoc

variable (u t : B)

set_option hygiene false in
local notation "Ru" => (runit (u ⊗ t))
set_option hygiene false in
local notation "Rui" => (runitInv (u ⊗ t))
set_option hygiene false in
local notation "aI" => (assoc u t (unitObj B))
set_option hygiene false in
local notation "aIi" => (assocInv u t (unitObj B))
set_option hygiene false in
local notation "rT" => (𝟙 u ⊗ₘ runit t)
set_option hygiene false in
local notation "rTi" => (𝟙 u ⊗ₘ runitInv t)
set_option hygiene false in
local notation "ηR" => (runitUnit (u ⊗ t))
set_option hygiene false in
local notation "ηr" => (whiskerLeftEquivUnit u (runitUnit t))
set_option hygiene false in
local notation "ηG" => (compUnit₂ (assocUnit u t (unitObj B)) (whiskerLeftEquivUnit u (runitUnit t)))
set_option hygiene false in
local notation "ρ₀" => (rightTwoUnitor u t)
set_option hygiene false in
local notation "fmI" => (runitInvOfTensor u t)

/-- `runitInvOfTensor` (a full reversal) de-mated through the unit of `R_{u⊗t}`, inverted. -/
theorem runitInvOfTensor_unit_demate :
    Ru ◁ (fmI).inv ≫ (ηR).inv = (ρ₀).hom ▷ (rTi ≫ aIi) ≫ (ηG).inv := by
  have h := fullMate_whiskerLeft_unit_demate (runitUnit (u ⊗ t)) (runitCounit (u ⊗ t)) (runit_left_triangle (u ⊗ t))
    (ηG) (ρ₀)
  rw [← cancel_epi ((ηR).hom ≫ Ru ◁ (fullMate (runitCounit (u ⊗ t)) (ηG) (ρ₀)).hom)]
  conv_rhs => rw [h]
  simp only [runitInvOfTensor, Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id, inv_hom_whiskerRight_assoc]

/-- **(G3₀) `runitInvTensorAssoc` de-mated through the unit of `R_{u⊗t}`**: `R_{u⊗t} ◁ (U_u ⊗ R•_t ≅ R•_{u⊗t} ⊙ a)` closed by the
unit of `R_{u⊗t}` is `ρ_{u,t}` followed by the inverse unit of `U_u ⊗ R_t` (the `a` zigzag cancels). -/
theorem runitInvTensorAssoc_demate :
    Ru ◁ (runitInvTensorAssoc u t).hom ≫ (α_ Ru Rui aI).inv ≫ (ηR).inv ▷ aI ≫ (λ_ aI).hom =
      (ρ₀).hom ▷ rTi ≫ (α_ aI rT rTi).hom ≫ aI ◁ (ηr).inv ≫ (ρ_ aI).hom := by
  have tri : (assocUnit u t (unitObj B)).hom ▷ aI ≫ (α_ aI aIi aI).hom ≫ aI ◁ (assocCounit u t (unitObj B)).hom =
      (λ_ aI).hom ≫ (ρ_ aI).inv := ((assocEquiv B).app (u, t, unitObj B)).adj.left_triangle_explicit
  have hz : aI ◁ (assocCounit u t (unitObj B)).inv ≫ (α_ aI aIi aI).inv ≫ (assocUnit u t (unitObj B)).inv ▷ aI =
      (ρ_ aI).hom ≫ (λ_ aI).inv := by
    rw [← cancel_epi ((assocUnit u t (unitObj B)).hom ▷ aI ≫ (α_ aI aIi aI).hom ≫ aI ◁ (assocCounit u t (unitObj B)).hom)]
    conv_rhs => rw [tri]
    simp only [Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight, Iso.inv_hom_id_assoc,
      Iso.hom_inv_id]
  have h := runitInvOfTensor_unit_demate u t
  have hηG : (ηG).inv = (α_ aI rT (rTi ≫ aIi)).hom ≫ aI ◁ ((α_ rT rTi aIi).inv ≫ (ηr).inv ▷ aIi ≫ (λ_ aIi).hom) ≫
      (assocUnit u t (unitObj B)).inv := by
    simp only [compUnit₂, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
  simp only [runitInvTensorAssoc, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 (Ru ≫ rTi) ⊗≫ Ru ◁ (rTi ◁ (assocCounit u t (unitObj B)).inv) ⊗≫
          (Ru ◁ (fmI).inv ≫ (ηR).inv) ▷ aI ⊗≫ 𝟙 aI := by
        bicategory
    _ = 𝟙 (Ru ≫ rTi) ⊗≫ Ru ◁ (rTi ◁ (assocCounit u t (unitObj B)).inv) ⊗≫
          ((ρ₀).hom ▷ (rTi ≫ aIi) ≫ (ηG).inv) ▷ aI ⊗≫ 𝟙 aI := by
        rw [h]
    _ = 𝟙 (Ru ≫ rTi) ⊗≫ (Ru ◁ (rTi ◁ (assocCounit u t (unitObj B)).inv) ≫ (ρ₀).hom ▷ (rTi ≫ (aIi ≫ aI))) ⊗≫
          aI ◁ ((ηr).inv ▷ (aIi ≫ aI)) ⊗≫ (assocUnit u t (unitObj B)).inv ▷ aI ⊗≫ 𝟙 aI := by
        rw [hηG]; bicategory
    _ = 𝟙 (Ru ≫ rTi) ⊗≫ ((ρ₀).hom ▷ (rTi ≫ 𝟙 (u ⊗ (t ⊗ unitObj B))) ≫ (aI ≫ rT) ◁ (rTi ◁ (assocCounit u t (unitObj B)).inv)) ⊗≫
          aI ◁ ((ηr).inv ▷ (aIi ≫ aI)) ⊗≫ (assocUnit u t (unitObj B)).inv ▷ aI ⊗≫ 𝟙 aI := by
        rw [whisker_exchange]
    _ = 𝟙 (Ru ≫ rTi) ⊗≫ (ρ₀).hom ▷ rTi ⊗≫
          aI ◁ ((rT ≫ rTi) ◁ (assocCounit u t (unitObj B)).inv ≫ (ηr).inv ▷ (aIi ≫ aI)) ⊗≫
          (assocUnit u t (unitObj B)).inv ▷ aI ⊗≫ 𝟙 aI := by
        bicategory
    _ = 𝟙 (Ru ≫ rTi) ⊗≫ (ρ₀).hom ▷ rTi ⊗≫
          aI ◁ ((ηr).inv ▷ 𝟙 (u ⊗ (t ⊗ unitObj B)) ≫ 𝟙 (u ⊗ (t ⊗ unitObj B)) ◁ (assocCounit u t (unitObj B)).inv) ⊗≫
          (assocUnit u t (unitObj B)).inv ▷ aI ⊗≫ 𝟙 aI := by
        rw [whisker_exchange]
    _ = 𝟙 (Ru ≫ rTi) ⊗≫ (ρ₀).hom ▷ rTi ⊗≫ aI ◁ (ηr).inv ⊗≫
          (aI ◁ (assocCounit u t (unitObj B)).inv ≫ (α_ aI aIi aI).inv ≫ (assocUnit u t (unitObj B)).inv ▷ aI) ⊗≫ 𝟙 aI := by
        bicategory
    _ = _ := by rw [hz]; bicategory

end RunitInvTensorAssoc

/-- **A pseudofunctor carries a unit-closed de-mating.** For `θ : q' ⟶ p' ≫ r`, `Γ : p ⟶ r ≫ q`, a unit `η : 𝟙 ≅ p ≫ p'` and a
unit `ζ : 𝟙 ≅ q ≫ q'` with `p ◁ θ ≫ α⁻¹ ≫ η⁻¹ ▷ r ≫ λ = Γ ▷ q' ≫ α ≫ r ◁ ζ⁻¹ ≫ ρ`, the images under `F` satisfy the same with the
carried letters and units. -/
theorem Pseudofunctor.map₂_unit_demate {C : Type u} [Bicategory.{w, v} C] {D : Type u} [Bicategory.{w, v} D] (F : C ⥤ᵖ D)
    {X Y Z : C} {p : X ⟶ Y} {p' : Y ⟶ X} {q : Z ⟶ Y} {q' : Y ⟶ Z} {r : X ⟶ Z}
    (θ : q' ⟶ p' ≫ r) (Γ : p ⟶ r ≫ q) (η : 𝟙 X ≅ p ≫ p') (ζ : 𝟙 Z ≅ q ≫ q')
    (h : p ◁ θ ≫ (α_ p p' r).inv ≫ η.inv ▷ r ≫ (λ_ r).hom = Γ ▷ q' ≫ (α_ r q q').hom ≫ r ◁ ζ.inv ≫ (ρ_ r).hom) :
    F.map p ◁ (F.map₂ θ ≫ (F.mapComp p' r).hom) ≫ (α_ (F.map p) (F.map p') (F.map r)).inv ≫
        (((F.mapComp p p').inv ≫ F.map₂ η.inv) ≫ (F.mapId X).hom) ▷ F.map r ≫ (λ_ (F.map r)).hom =
      (F.map₂ Γ ≫ (F.mapComp r q).hom) ▷ F.map q' ≫ (α_ (F.map r) (F.map q) (F.map q')).hom ≫
        F.map r ◁ (((F.mapComp q q').inv ≫ F.map₂ ζ.inv) ≫ (F.mapId Z).hom) ≫ (ρ_ (F.map r)).hom := by
  have D := congrArg F.map₂ h
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_associator_inv, Pseudofunctor.map₂_associator, Pseudofunctor.map₂_left_unitor,
    Pseudofunctor.map₂_right_unitor, Category.assoc, Iso.inv_hom_id_assoc] at D
  rw [cancel_epi] at D
  simpa only [comp_whiskerRight, whiskerLeft_comp, Category.assoc] using D

section Transports

variable (u t T : B)

/-- **`runitInvTensorAssoc` de-mated, carried by `− ⊗ T`**: `(R_{u⊗t} ⊗ U_T)` whiskered on `trComp₁₂ (runitInvTensorAssoc u t) T`
and closed by the carried unit of `R_{u⊗t}` is `ρ_{u,t} ⊗ U_T` followed by the inverse carried unit of `U_u ⊗ R_t`. -/
theorem trComp₁₂_runitInvTensorAssoc_demate :
    (runit (u ⊗ t) ⊗ₘ 𝟙 T) ◁ (trComp₁₂ (runitInvTensorAssoc u t) T).hom ≫
        (α_ (runit (u ⊗ t) ⊗ₘ 𝟙 T) (runitInv (u ⊗ t) ⊗ₘ 𝟙 T) (assoc u t (unitObj B) ⊗ₘ 𝟙 T)).inv ≫
        (whiskerRightEquivUnit (runitUnit (u ⊗ t)) T).inv ▷ (assoc u t (unitObj B) ⊗ₘ 𝟙 T) ≫
        (λ_ (assoc u t (unitObj B) ⊗ₘ 𝟙 T)).hom =
      (tensorRightIso₁₂ (rightTwoUnitor u t) T).hom ▷ ((𝟙 u ⊗ₘ runitInv t) ⊗ₘ 𝟙 T) ≫
        (α_ (assoc u t (unitObj B) ⊗ₘ 𝟙 T) ((𝟙 u ⊗ₘ runit t) ⊗ₘ 𝟙 T) ((𝟙 u ⊗ₘ runitInv t) ⊗ₘ 𝟙 T)).hom ≫
        (assoc u t (unitObj B) ⊗ₘ 𝟙 T) ◁ (whiskerRightEquivUnit (whiskerLeftEquivUnit u (runitUnit t)) T).inv ≫
        (ρ_ (assoc u t (unitObj B) ⊗ₘ 𝟙 T)).hom := by
  have T1 := Pseudofunctor.map₂_unit_demate (tensorRight T) (runitInvTensorAssoc u t).hom (rightTwoUnitor u t).hom
    (runitUnit (u ⊗ t)) (whiskerLeftEquivUnit u (runitUnit t)) (runitInvTensorAssoc_demate u t)
  simp only [tensorRight_map, tensorRight_map₂, tensorRight_mapId, tensorRight_mapComp_eq, Iso.symm_hom, Iso.symm_inv] at T1
  exact T1

/-- **(M) at `(t, T)` carried by `u ⊗ −`**: the de-mating of `tlComp₁₂ u μ•'_{t,T}` in the `Φ` shape. -/
theorem tlComp₁₂_middleTwoUnitorRev'_demate :
    (λ_ ((𝟙 u ⊗ₘ assoc t (unitObj B) T) ≫ (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ lunit T)))).inv ≫
        (whiskerLeftEquivUnit u (whiskerRightEquivUnit (runitUnit t) T)).hom ▷
          ((𝟙 u ⊗ₘ assoc t (unitObj B) T) ≫ (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ lunit T))) ≫
        (α_ _ _ _).hom ≫
        (𝟙 u ⊗ₘ (runit t ⊗ₘ 𝟙 T)) ◁ ((α_ _ _ _).inv ≫
          (tlComp₁₂ u (middleTwoUnitorRev' t T)).inv ▷ (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ lunit T)) ≫
          (whiskerLeftEquivCounit u (whiskerLeftEquivCounit t (lunitCounit T))).hom) ≫
        (ρ_ _).hom =
      (tensorLeftIso₁₂ u (middleTwoUnitor t T)).inv := by
  have T1 := Pseudofunctor.map₂_demate (tensorLeft u) (whiskerRightEquivUnit (runitUnit t) T)
    (whiskerLeftEquivCounit t (lunitCounit T)) (middleTwoUnitorRev' t T).inv (middleTwoUnitor t T).inv
    (middleTwoUnitorRev'_demate t T)
  simp only [tensorLeft_map, tensorLeft_map₂, tensorLeft_mapId, tensorLeft_mapComp_eq, Iso.symm_hom, Iso.symm_inv] at T1
  exact T1

set_option hygiene false in
local notation "pS" => (𝟙 u ⊗ₘ (runit t ⊗ₘ 𝟙 T))
set_option hygiene false in
local notation "sS" => (𝟙 u ⊗ₘ (runitInv t ⊗ₘ 𝟙 T))
set_option hygiene false in
local notation "aM" => (𝟙 u ⊗ₘ assoc t (unitObj B) T)
set_option hygiene false in
local notation "gS" => (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ lunit T))
set_option hygiene false in
local notation "εS" => (whiskerLeftEquivCounit u (whiskerLeftEquivCounit t (lunitCounit T)))
set_option hygiene false in
local notation "ηM" => (whiskerLeftEquivUnit u (whiskerRightEquivUnit (runitUnit t) T))
set_option hygiene false in
local notation "θS" => (tlComp₁₂ u (middleTwoUnitorRev' t T)).hom

/-- `tlComp₁₂_middleTwoUnitorRev'_demate`, inverted. -/
theorem tlComp₁₂_middleTwoUnitorRev'_demate_inv :
    (ρ_ pS).inv ≫ pS ◁ ((εS).inv ≫ θS ▷ gS ≫ (α_ sS aM gS).hom) ≫ (α_ pS sS (aM ≫ gS)).inv ≫
      (ηM).inv ▷ (aM ≫ gS) ≫ (λ_ (aM ≫ gS)).hom = (tensorLeftIso₁₂ u (middleTwoUnitor t T)).hom := by
  have M := tlComp₁₂_middleTwoUnitorRev'_demate u t T
  rw [← cancel_mono (tensorLeftIso₁₂ u (middleTwoUnitor t T)).inv, Iso.hom_inv_id, ← M]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc, ← whiskerLeft_comp_assoc,
    hom_inv_whiskerRight_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]

end Transports

section MuDemateInvGen

variable (u Z : B)

/-- `middleTwoUnitorRev'_demate`, inverted: `R_u ⊗ U_Z` whiskered on `μ•'_{u,Z}` with the counit of `U_u ⊗ L_Z` in front and the
unit of `R_u ⊗ U_Z` behind is `μ_{u,Z}`. -/
theorem middleTwoUnitorRev'_demate_inv' :
    (ρ_ (runit u ⊗ₘ 𝟙 Z)).inv ≫
        (runit u ⊗ₘ 𝟙 Z) ◁ ((whiskerLeftEquivCounit u (lunitCounit Z)).inv ≫
          (middleTwoUnitorRev' u Z).hom ▷ (𝟙 u ⊗ₘ lunit Z) ≫
          (α_ (runitInv u ⊗ₘ 𝟙 Z) (assoc u (unitObj B) Z) (𝟙 u ⊗ₘ lunit Z)).hom) ≫
        (α_ (runit u ⊗ₘ 𝟙 Z) (runitInv u ⊗ₘ 𝟙 Z) (assoc u (unitObj B) Z ≫ (𝟙 u ⊗ₘ lunit Z))).inv ≫
        (whiskerRightEquivUnit (runitUnit u) Z).inv ▷ (assoc u (unitObj B) Z ≫ (𝟙 u ⊗ₘ lunit Z)) ≫
        (λ_ (assoc u (unitObj B) Z ≫ (𝟙 u ⊗ₘ lunit Z))).hom =
      (middleTwoUnitor u Z).hom := by
  have M := middleTwoUnitorRev'_demate u Z
  rw [← cancel_mono (middleTwoUnitor u Z).inv, Iso.hom_inv_id, ← M]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc, ← whiskerLeft_comp_assoc,
    hom_inv_whiskerRight_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]

end MuDemateInvGen

section U3Assembly

variable (u t T : B)

set_option hygiene false in
local notation "A" => (assoc u t T)
set_option hygiene false in
local notation "A''" => (assoc u t (unitObj B ⊗ T))
set_option hygiene false in
local notation "sL" => (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ lunitInv T))
set_option hygiene false in
local notation "gL" => (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ lunit T))
set_option hygiene false in
local notation "t₀" => (𝟙 (u ⊗ t) ⊗ₘ lunitInv T)
set_option hygiene false in
local notation "e₀" => (𝟙 (u ⊗ t) ⊗ₘ lunit T)
set_option hygiene false in
local notation "fM" => (runitInv (u ⊗ t) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "fP" => (runit (u ⊗ t) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "aB" => (assoc (u ⊗ t) (unitObj B) T)
set_option hygiene false in
local notation "εS" => (whiskerLeftEquivCounit u (whiskerLeftEquivCounit t (lunitCounit T)))
set_option hygiene false in
local notation "εB" => (whiskerLeftEquivCounit (u ⊗ t) (lunitCounit T))
set_option hygiene false in
local notation "ηF" => (whiskerRightEquivUnit (runitUnit (u ⊗ t)) T)
set_option hygiene false in
local notation "θ'" => (middleTwoUnitorRev' (u ⊗ t) T).hom
set_option hygiene false in
local notation "μB" => (middleTwoUnitor (u ⊗ t) T)
set_option hygiene false in
local notation "κi" => (slotKappa u t (lunitInv T))
set_option hygiene false in
local notation "κe" => (slotKappa u t (lunit T))
set_option hygiene false in
local notation "T₀" => ((α_ fP fM aB).inv ≫ (ηF).inv ▷ aB ≫ (λ_ aB).hom)
set_option hygiene false in
local notation "N₀" => ((μB).hom ▷ A ≫ (α_ aB e₀ A).hom ≫ aB ◁ (κe).hom)
set_option hygiene false in
local notation "sS" => (𝟙 u ⊗ₘ (runitInv t ⊗ₘ 𝟙 T))
set_option hygiene false in
local notation "pS" => (𝟙 u ⊗ₘ (runit t ⊗ₘ 𝟙 T))
set_option hygiene false in
local notation "aM" => (𝟙 u ⊗ₘ assoc t (unitObj B) T)
set_option hygiene false in
local notation "aT'" => (assoc u t (unitObj B) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "a''" => (assoc u (t ⊗ unitObj B) T)
set_option hygiene false in
local notation "sB" => ((𝟙 u ⊗ₘ runitInv t) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "pB" => ((𝟙 u ⊗ₘ runit t) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "ηM" => (whiskerLeftEquivUnit u (whiskerRightEquivUnit (runitUnit t) T))
set_option hygiene false in
local notation "ηB" => (whiskerRightEquivUnit (whiskerLeftEquivUnit u (runitUnit t)) T)
set_option hygiene false in
local notation "aNi" => (assocNat (𝟙 u) (runitInv t) (𝟙 T))
set_option hygiene false in
local notation "aN" => (assocNat (𝟙 u) (runit t) (𝟙 T))
set_option hygiene false in
local notation "trR" => (trComp₁₂ (runitInvTensorAssoc u t) T)
set_option hygiene false in
local notation "ρT" => (tensorRightIso₁₂ (rightTwoUnitor u t) T)
set_option hygiene false in
local notation "π₀" => (pentagonator u t (unitObj B) T)
set_option hygiene false in
local notation "tLI" => (tensorLeftIso₁₂ u (middleTwoUnitor t T))
set_option hygiene false in
local notation "θS" => (tlComp₁₂ u (middleTwoUnitorRev' t T)).hom

/-- **The right side of U3 de-mated (hR).** -/
theorem stageI_rhs_demate :
    fP ◁ ((ρ_ A).inv ≫ A ◁ (εS).inv ≫ (α_ A sL gL).inv ≫ ((κi).inv ≫ θ' ▷ A'') ▷ gL ≫ (α_ (fM ≫ aB) A'' gL).hom) ≫
        (α_ fP (fM ≫ aB) (A'' ≫ gL)).inv ≫ T₀ ▷ (A'' ≫ gL) = N₀ := by
  have R1 := slotKappa_last_counit_demate u t (lunitCounit T)
  have M' := middleTwoUnitorRev'_demate_inv' (u ⊗ t) T
  calc _ = fP ◁ (((ρ_ A).inv ≫ A ◁ (εS).inv ≫ (α_ A sL gL).inv ≫ (κi).inv ▷ gL ≫ (α_ t₀ A'' gL).hom) ≫
            (α_ t₀ A'' gL).inv ≫ (θ' ▷ A'') ▷ gL ≫ (α_ (fM ≫ aB) A'' gL).hom) ≫
          (α_ fP (fM ≫ aB) (A'' ≫ gL)).inv ≫ T₀ ▷ (A'' ≫ gL) := by
        simp only [comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]
    _ = fP ◁ (((λ_ A).inv ≫ (εB).inv ▷ A ≫ (α_ t₀ e₀ A).hom ≫ t₀ ◁ (κe).hom) ≫
            (α_ t₀ A'' gL).inv ≫ (θ' ▷ A'') ▷ gL ≫ (α_ (fM ≫ aB) A'' gL).hom) ≫
          (α_ fP (fM ≫ aB) (A'' ≫ gL)).inv ≫ T₀ ▷ (A'' ≫ gL) := by
        rw [R1]
    _ = fP ◁ ((λ_ A).inv ≫ (εB).inv ▷ A ≫ (α_ t₀ e₀ A).hom ≫ (t₀ ◁ (κe).hom ≫ θ' ▷ (A'' ≫ gL))) ≫
          (α_ fP (fM ≫ aB) (A'' ≫ gL)).inv ≫ T₀ ▷ (A'' ≫ gL) := by
        bicategory
    _ = fP ◁ ((λ_ A).inv ≫ (εB).inv ▷ A ≫ (α_ t₀ e₀ A).hom ≫ (θ' ▷ (e₀ ≫ A) ≫ (fM ≫ aB) ◁ (κe).hom)) ≫
          (α_ fP (fM ≫ aB) (A'' ≫ gL)).inv ≫ T₀ ▷ (A'' ≫ gL) := by
        rw [whisker_exchange]
    _ = fP ◁ ((λ_ A).inv ≫ (εB).inv ▷ A ≫ (α_ t₀ e₀ A).hom ≫ θ' ▷ (e₀ ≫ A)) ≫ (α_ fP (fM ≫ aB) (e₀ ≫ A)).inv ≫
          ((fP ≫ (fM ≫ aB)) ◁ (κe).hom ≫ T₀ ▷ (A'' ≫ gL)) := by
        bicategory
    _ = fP ◁ ((λ_ A).inv ≫ (εB).inv ▷ A ≫ (α_ t₀ e₀ A).hom ≫ θ' ▷ (e₀ ≫ A)) ≫ (α_ fP (fM ≫ aB) (e₀ ≫ A)).inv ≫
          (T₀ ▷ (e₀ ≫ A) ≫ aB ◁ (κe).hom) := by
        rw [whisker_exchange]
    _ = ((ρ_ fP).inv ≫ fP ◁ ((εB).inv ≫ θ' ▷ e₀ ≫ (α_ fM aB e₀).hom) ≫ (α_ fP fM (aB ≫ e₀)).inv ≫
          (ηF).inv ▷ (aB ≫ e₀) ≫ (λ_ (aB ≫ e₀)).hom) ▷ A ≫ (α_ aB e₀ A).hom ≫ aB ◁ (κe).hom := by
        bicategory
    _ = _ := by rw [M']

/-- `assocNat_middle_unit_demate` at `R_t`, inverted. -/
theorem sqRunitInv_square_demate :
    pB ◁ (aNi).inv ≫ (α_ pB sB a'').inv ≫ (ηB).inv ▷ a'' ≫ (λ_ a'').hom =
      (α_ pB A sS).inv ≫ (aN).hom ▷ sS ≫ (α_ a'' pS sS).hom ≫ a'' ◁ (ηM).inv ≫ (ρ_ a'').hom := by
  have G2 := assocNat_middle_unit_demate u (runitUnit t) T
  rw [← cancel_epi ((λ_ a'').inv ≫ (ηB).hom ▷ a'' ≫ (α_ pB sB a'').hom ≫ pB ◁ (aNi).hom)]
  conv_rhs => rw [G2]
  simp only [Category.assoc, ← whiskerLeft_comp_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, whiskerLeft_id,
    Category.id_comp, inv_hom_whiskerRight_assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]

set_option maxHeartbeats 800000 in
/-- **The left side of U3 de-mated (hL).** -/
theorem stageI_lhs_demate :
    fP ◁ ((ρ_ A).inv ≫ A ◁ (εS).inv ≫ (α_ A sL gL).inv ≫
        (A ◁ (tlComp₁₂ u (middleTwoUnitorRev' t T)).hom ≫
          (compNat (sqRunitInv u t T) (pentSq u t (unitObj B) T)).hom) ▷ gL ≫ (α_ (fM ≫ aB) A'' gL).hom) ≫
      (α_ fP (fM ≫ aB) (A'' ≫ gL)).inv ≫ T₀ ▷ (A'' ≫ gL) = N₀ := by
  have Dtr := trComp₁₂_runitInvTensorAssoc_demate u t T
  have G2i := sqRunitInv_square_demate u t T
  have Mθ := tlComp₁₂_middleTwoUnitorRev'_demate_inv u t T
  have ax := unit_XYIW u t T
  calc _ = 𝟙 (fP ≫ A) ⊗≫ fP ◁ (A ◁ ((εS).inv ≫ θS ▷ gL)) ⊗≫ fP ◁ ((aNi).inv ▷ (aM ≫ gL)) ⊗≫
          fP ◁ ((trR).hom ▷ (a'' ≫ (aM ≫ gL))) ⊗≫ fP ◁ (fM ◁ ((π₀).hom ▷ gL)) ⊗≫ T₀ ▷ (A'' ≫ gL) ⊗≫
          𝟙 (aB ≫ (A'' ≫ gL)) := by
        simp only [compNat_hom, sqRunitInv, pentSq, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 (fP ≫ A) ⊗≫ fP ◁ (A ◁ ((εS).inv ≫ θS ▷ gL)) ⊗≫ fP ◁ ((aNi).inv ▷ (aM ≫ gL)) ⊗≫
          fP ◁ ((trR).hom ▷ (a'' ≫ (aM ≫ gL))) ⊗≫
          ((fP ≫ fM) ◁ ((π₀).hom ▷ gL) ≫ (ηF).inv ▷ ((aB ≫ A'') ≫ gL)) ⊗≫ 𝟙 (aB ≫ (A'' ≫ gL)) := by
        bicategory
    _ = 𝟙 (fP ≫ A) ⊗≫ fP ◁ (A ◁ ((εS).inv ≫ θS ▷ gL)) ⊗≫ fP ◁ ((aNi).inv ▷ (aM ≫ gL)) ⊗≫
          fP ◁ ((trR).hom ▷ (a'' ≫ (aM ≫ gL))) ⊗≫
          ((ηF).inv ▷ ((aT' ≫ (a'' ≫ aM)) ≫ gL) ≫ 𝟙 (((u ⊗ t) ⊗ unitObj B) ⊗ T) ◁ ((π₀).hom ▷ gL)) ⊗≫
          𝟙 (aB ≫ (A'' ≫ gL)) := by
        rw [whisker_exchange]
    _ = 𝟙 (fP ≫ A) ⊗≫ fP ◁ (A ◁ ((εS).inv ≫ θS ▷ gL)) ⊗≫ fP ◁ ((aNi).inv ▷ (aM ≫ gL)) ⊗≫
          ((fP ◁ (trR).hom ≫ (α_ fP fM aT').inv ≫ (ηF).inv ▷ aT' ≫ (λ_ aT').hom) ▷ (a'' ≫ (aM ≫ gL))) ⊗≫
          (π₀).hom ▷ gL ⊗≫ 𝟙 (aB ≫ (A'' ≫ gL)) := by
        bicategory
    _ = 𝟙 (fP ≫ A) ⊗≫ fP ◁ (A ◁ ((εS).inv ≫ θS ▷ gL)) ⊗≫ fP ◁ ((aNi).inv ▷ (aM ≫ gL)) ⊗≫
          (((ρT).hom ▷ sB ≫ (α_ aT' pB sB).hom ≫ aT' ◁ (ηB).inv ≫ (ρ_ aT').hom) ▷ (a'' ≫ (aM ≫ gL))) ⊗≫
          (π₀).hom ▷ gL ⊗≫ 𝟙 (aB ≫ (A'' ≫ gL)) := by
        rw [Dtr]
    _ = 𝟙 (fP ≫ A) ⊗≫ fP ◁ (A ◁ ((εS).inv ≫ θS ▷ gL)) ⊗≫
          (fP ◁ ((aNi).inv ▷ (aM ≫ gL)) ≫ (ρT).hom ▷ ((sB ≫ a'') ≫ (aM ≫ gL))) ⊗≫
          aT' ◁ ((ηB).inv ▷ (a'' ≫ (aM ≫ gL))) ⊗≫ (π₀).hom ▷ gL ⊗≫ 𝟙 (aB ≫ (A'' ≫ gL)) := by
        bicategory
    _ = 𝟙 (fP ≫ A) ⊗≫ fP ◁ (A ◁ ((εS).inv ≫ θS ▷ gL)) ⊗≫
          ((ρT).hom ▷ ((A ≫ sS) ≫ (aM ≫ gL)) ≫ (aT' ≫ pB) ◁ ((aNi).inv ▷ (aM ≫ gL))) ⊗≫
          aT' ◁ ((ηB).inv ▷ (a'' ≫ (aM ≫ gL))) ⊗≫ (π₀).hom ▷ gL ⊗≫ 𝟙 (aB ≫ (A'' ≫ gL)) := by
        rw [whisker_exchange]
    _ = 𝟙 (fP ≫ A) ⊗≫ fP ◁ (A ◁ ((εS).inv ≫ θS ▷ gL)) ⊗≫ (ρT).hom ▷ ((A ≫ sS) ≫ (aM ≫ gL)) ⊗≫
          aT' ◁ ((pB ◁ (aNi).inv ≫ (α_ pB sB a'').inv ≫ (ηB).inv ▷ a'' ≫ (λ_ a'').hom) ▷ (aM ≫ gL)) ⊗≫
          (π₀).hom ▷ gL ⊗≫ 𝟙 (aB ≫ (A'' ≫ gL)) := by
        bicategory
    _ = 𝟙 (fP ≫ A) ⊗≫ fP ◁ (A ◁ ((εS).inv ≫ θS ▷ gL)) ⊗≫ (ρT).hom ▷ ((A ≫ sS) ≫ (aM ≫ gL)) ⊗≫
          aT' ◁ (((α_ pB A sS).inv ≫ (aN).hom ▷ sS ≫ (α_ a'' pS sS).hom ≫ a'' ◁ (ηM).inv ≫ (ρ_ a'').hom) ▷
            (aM ≫ gL)) ⊗≫
          (π₀).hom ▷ gL ⊗≫ 𝟙 (aB ≫ (A'' ≫ gL)) := by
        rw [G2i]
    _ = 𝟙 (fP ≫ A) ⊗≫ (fP ◁ (A ◁ ((εS).inv ≫ θS ▷ gL)) ≫ (ρT).hom ▷ (A ≫ ((sS ≫ aM) ≫ gL))) ⊗≫
          aT' ◁ ((aN).hom ▷ ((sS ≫ aM) ≫ gL)) ⊗≫ aT' ◁ (a'' ◁ ((ηM).inv ▷ (aM ≫ gL))) ⊗≫
          (π₀).hom ▷ gL ⊗≫ 𝟙 (aB ≫ (A'' ≫ gL)) := by
        bicategory
    _ = 𝟙 (fP ≫ A) ⊗≫ ((ρT).hom ▷ (A ≫ 𝟙 (u ⊗ (t ⊗ T))) ≫ (aT' ≫ pB) ◁ (A ◁ ((εS).inv ≫ θS ▷ gL))) ⊗≫
          aT' ◁ ((aN).hom ▷ ((sS ≫ aM) ≫ gL)) ⊗≫ aT' ◁ (a'' ◁ ((ηM).inv ▷ (aM ≫ gL))) ⊗≫
          (π₀).hom ▷ gL ⊗≫ 𝟙 (aB ≫ (A'' ≫ gL)) := by
        rw [whisker_exchange]
    _ = 𝟙 (fP ≫ A) ⊗≫ (ρT).hom ▷ A ⊗≫
          aT' ◁ ((pB ≫ A) ◁ ((εS).inv ≫ θS ▷ gL) ≫ (aN).hom ▷ ((sS ≫ aM) ≫ gL)) ⊗≫
          aT' ◁ (a'' ◁ ((ηM).inv ▷ (aM ≫ gL))) ⊗≫ (π₀).hom ▷ gL ⊗≫ 𝟙 (aB ≫ (A'' ≫ gL)) := by
        bicategory
    _ = 𝟙 (fP ≫ A) ⊗≫ (ρT).hom ▷ A ⊗≫
          aT' ◁ ((aN).hom ▷ 𝟙 (u ⊗ (t ⊗ T)) ≫ (a'' ≫ pS) ◁ ((εS).inv ≫ θS ▷ gL)) ⊗≫
          aT' ◁ (a'' ◁ ((ηM).inv ▷ (aM ≫ gL))) ⊗≫ (π₀).hom ▷ gL ⊗≫ 𝟙 (aB ≫ (A'' ≫ gL)) := by
        rw [whisker_exchange]
    _ = 𝟙 (fP ≫ A) ⊗≫ (ρT).hom ▷ A ⊗≫ aT' ◁ ((aN).hom ▷ 𝟙 (u ⊗ (t ⊗ T))) ⊗≫
          aT' ◁ (a'' ◁ ((ρ_ pS).inv ≫ pS ◁ ((εS).inv ≫ θS ▷ gL ≫ (α_ sS aM gL).hom) ≫ (α_ pS sS (aM ≫ gL)).inv ≫
            (ηM).inv ▷ (aM ≫ gL) ≫ (λ_ (aM ≫ gL)).hom)) ⊗≫
          (π₀).hom ▷ gL ⊗≫ 𝟙 (aB ≫ (A'' ≫ gL)) := by
        bicategory
    _ = 𝟙 (fP ≫ A) ⊗≫ (ρT).hom ▷ A ⊗≫ aT' ◁ ((aN).hom ▷ 𝟙 (u ⊗ (t ⊗ T))) ⊗≫ aT' ◁ (a'' ◁ (tLI).hom) ⊗≫
          (π₀).hom ▷ gL ⊗≫ 𝟙 (aB ≫ (A'' ≫ gL)) := by
        rw [Mθ]
    _ = 𝟙 (fP ≫ A) ⊗≫ (ρT).hom ▷ A ⊗≫ aT' ◁ (aN).hom ⊗≫
          ((assoc u t (unitObj B) ⊗ₘ 𝟙 T) ◁ assoc u (t ⊗ unitObj B) T ◁
              (tensorLeftIso₁₂ u (middleTwoUnitor t T)).hom ⊗≫
            (pentagonator u t (unitObj B) T).hom ▷ (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ lunit T)) ⊗≫
            𝟙 (assoc (u ⊗ t) (unitObj B) T ≫ assoc u t (unitObj B ⊗ T) ≫
                (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ lunit T)))) := by
        bicategory
    _ = 𝟙 (fP ≫ A) ⊗≫ (ρT).hom ▷ A ⊗≫ aT' ◁ (aN).hom ⊗≫
          ((assoc u t (unitObj B) ⊗ₘ 𝟙 T) ◁ (assocNat (𝟙 u) (runit t) (𝟙 T)).inv ⊗≫
            (tensorRightIso₁₂ (rightTwoUnitor u t) T).inv ▷ assoc u t T ⊗≫
            (middleTwoUnitor (u ⊗ t) T).hom ▷ assoc u t T ⊗≫
            assoc (u ⊗ t) (unitObj B) T ◁ ((tensorIdLeft u t (lunit T)).inv ▷ assoc u t T ≫
              (assocNat (𝟙 u) (𝟙 t) (lunit T)).hom)) := by
        rw [ax]
    _ = 𝟙 (fP ≫ A) ⊗≫ ((ρT).hom ▷ A ≫ (α_ aT' pB A).hom ≫ (aT' ◁ (aN).hom ≫ aT' ◁ (aN).inv) ≫ (α_ aT' pB A).inv ≫
            (ρT).inv ▷ A) ⊗≫ (μB).hom ▷ A ⊗≫
          aB ◁ ((tensorIdLeft u t (lunit T)).inv ▷ A ≫ (assocNat (𝟙 u) (𝟙 t) (lunit T)).hom) ⊗≫
          𝟙 (aB ≫ (A'' ≫ gL)) := by
        bicategory
    _ = _ := by
        rw [whiskerLeft_hom_inv, Category.id_comp, Iso.hom_inv_id_assoc, hom_inv_whiskerRight]
        simp only [slotKappa, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom]
        bicategory

/-- **(U3, square form) `middleTwoUnitorRev'` at a bundle, the left strand idle.** The letter `U_u ⊗ μ•_{t,T}`
(`tlComp₁₂ u (middleTwoUnitorRev' t T)`, below) and the bundle letter `μ•_{u⊗t,T}` (above) are a modification between
the square of `U_t ⊗ L•_T` under the bundle (`slotKappa u t L•_T`, read `a ⊙ (U_u ⊗ (U_t ⊗ L•_T)) ≅ (U_{u⊗t} ⊗ L•_T) ⊙ a`)
and the pasting of the square of `R•_t ⊗ U_T` (`sqRunitInv`) with the pentagonator square (`pentSq u t I T`):
`a_{u,t,T} ◁ (U_u ⊗ μ•_{t,T} ⊙ tLC⁻¹) ⊙ compNat (sqRunitInv u t T) (pentSq u t I T) =
 (slotKappa u t L•_T)⁻¹ ⊙ (μ•_{u⊗t,T} ▷ a_{u,t,I⊗T})` (`IsModif`, `Cattrace.Bicategory.ComponentModification`).
The mate of Stay's `unit_XYIW u t T` (the prism of `μ_{t,T}`, `π_{u,t,I,T}`, `μ_{u⊗t,T}`, `ρ_{u,t}`) through
`assocEquiv`, `runitEquiv`, `lunitEquiv`. -/
theorem stageI_unit (u t T : B) :
    IsModif (slotKappa u t (lunitInv T)).symm (compNat (sqRunitInv u t T) (pentSq u t (unitObj B) T))
      (tlComp₁₂ u (middleTwoUnitorRev' t T)).hom (middleTwoUnitorRev' (u ⊗ t) T).hom := by
  unfold IsModif
  have h₁ := (stageI_lhs_demate u t T).trans (stageI_rhs_demate u t T).symm
  rw [cancel_mono] at h₁
  have h₂ := congrArg (leftCancel (whiskerRightEquivCounit (runitCounit (u ⊗ t)) T)) h₁
  rw [leftCancel_whiskerLeft, leftCancel_whiskerLeft, cancel_epi, cancel_epi, cancel_epi, cancel_mono] at h₂
  have h₃ := congrArg (rightCancel (whiskerLeftEquivUnit u (whiskerLeftEquivUnit t (lunitUnit T)))) h₂
  rw [rightCancel_whiskerRight, rightCancel_whiskerRight] at h₃
  exact h₃

end U3Assembly

end

end MonoidalBicategory
end Cattrace
