import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitMates
import Cattrace.Bicategory.Monoidal.SlotUnitForms.HandStage
import Cattrace.Bicategory.AdjunctionTransport
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# The unit letters de-mated, part 2: `middleTwoUnitorRev'`, the squares of `a` at a mated letter, `U_u ⊗ λ•` (G3 a1c63)

The general de-mating lemmas behind the square-form unit statements `stageII_unit` (U2) and `stageI_unit` (U3) of the bundle
jump (statements by a36fb; the proofs in `SlotUnitForms.StageUnit`). Everything here is stated over `[MonoidalBicategory B]`
and uses no `Paper` module. The companion of `SlotUnitForms.UnitMates` (U1's toolkit).

* **`middleTwoUnitorRev'` through Mathlib's mate calculus.** `μ•'_{u,Z} : U_u ⊗ L•_Z ≅ (R•_u ⊗ U_Z) ⊙ a_{u,I,Z}` is a four-fold
  variation of Stay's `μ_{u,Z}`. With the adjunctions `adjRunitRight u Z : R_u ⊗ U_Z ⊣ R•_u ⊗ U_Z` and
  `adjLunitLeft u Z : U_u ⊗ L_Z ⊣ U_u ⊗ L•_Z` (`adjOfTriangle`, so unit and counit are the whiskered ones by `rfl`),
  `middleTwoUnitorRev'_hom_conj` identifies `μ•'` with `conjugateEquiv` of `middleTwoUnitorMirror⁻¹` (the twin of the Paper's
  `middleTwoUnitorRev'_hom_eq`), `middleTwoUnitorRev'_inv_conj` inverts it (`conjugateEquiv_comm`), `middleTwoUnitorRev'_inv_eq`
  reads `(μ•')⁻¹` through the unit of `U_u ⊗ L_Z` and the counit of `R_u ⊗ U_Z` (the `a`-zigzag cancels), and
  **`middleTwoUnitorRev'_demate`** gives the de-mating in the shape of `Pseudofunctor.map₂_demate` (through `mateEquiv`):
  `λ⁻¹ ≫ ηR ▷ _ ≫ α ≫ (R_u ⊗ U_Z) ◁ (α⁻¹ ≫ (μ•')⁻¹ ▷ (U_u ⊗ L_Z) ≫ εL) ≫ ρ = μ⁻¹`. `middleTwoUnitorRev'_trComp_demate` carries it by
  `− ⊗ T` (`trComp₁₂ μ•' T` against `tensorRightIso₁₂ μ T`), `trComp₁₂_middleTwoUnitorRev'_demate_inv` is its inverse form.
* **The naturality square of `a` at a mated letter.** Middle slot, counit form, for any `ε : e' ≫ e ≅ 𝟙`:
  `whiskerRightEquivCounit_whiskerLeft_inv_eq` (B1'), `whiskerLeftEquivCounit_whiskerRight_inv_eq` (B2'),
  **`assocNat_middle_counit_demate`** (`a_{(U_u,e',U_T)}⁻¹` with the counit `U_u ⊗ (ε ⊗ U_T)` after `a` is the counit
  `(U_u ⊗ ε) ⊗ U_T` before `a` followed by `a_{(U_u,e,U_T)}`; from `assocNat_split`, `assocNat_id_id_id`). First slot, unit form,
  for any adjoint equivalence `(E, E', η)`: `whiskerRightEquivUnit_twice_eq_of_unit`, `whiskerRightEquivUnit_tensorIdRight_eq_of_unit`,
  **`assocNat_first_unit_demate`** (UnitMates' `assocNat_lunitInv_demate` at any unit).
* **`U_u ⊗ λ•_{t,T}`.** `lunitInvTensor_demate'` (D1 with one interchange), the pseudofunctor transports
  `Pseudofunctor.map₂_compCounit₂_hom` (a pseudofunctor carries `compCounit₂` to the `compCounit₂` of the carried counits) and
  `Pseudofunctor.map₂_counit_demate`, the `u ⊗ −` conversions `whiskerLeftEquivCounit_hom_eq`, `whiskerLeftEquivCounit_eq_map`,
  `tlComp₁₂_hom_eq`, `tensorLeftIso₁₂_hom_eq`, `whiskerLeftEquivCounit_symm_unit`, and **`tlComp₁₂_lunitInvTensor_demate`** (L1').
* **The right side of U2 de-mated**, `stageII_rhs_demate`: `Φ` of `a_{(U_u,L•_t,U_T)}⁻¹ ≫ (μ•'_{u,t} ⊗ U_T) ▷ a` is
  `(μ_{u,t} ⊗ U_T) ▷ a ≫ α ≫ _ ◁ a_{(U_u,L_t,U_T)}` (R1 and the carried (M)); `Φ` is the injective reduction of the proofs file.

Lessons kept from `UnitMates`: statements with `⊗≫` are not `rw`-usable across instantiations (the coherence instances differ);
rewrite with `rfl` lemmas typed on component 1-cells (`middleTwoUnitorRev'_hom_comp`) rather than `simp` through `.symm.symm`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

noncomputable section

/-- `R_u ⊗ U_Z ⊣ R•_u ⊗ U_Z`, with the whiskered unit and counit of `R_u`. -/
abbrev adjRunitRight (u Z : B) : (runit u ⊗ₘ 𝟙 Z) ⊣ (runitInv u ⊗ₘ 𝟙 Z) :=
  adjOfTriangle (whiskerRightEquivUnit (runitUnit u) Z) (whiskerRightEquivCounit (runitCounit u) Z)
    (whiskerRightEquiv_left_triangle (runitUnit u) (runitCounit u) (runit_left_triangle u) Z)

/-- `U_u ⊗ L_Z ⊣ U_u ⊗ L•_Z`, with the whiskered unit and counit of `L_Z`. -/
abbrev adjLunitLeft (u Z : B) : (𝟙 u ⊗ₘ lunit Z) ⊣ (𝟙 u ⊗ₘ lunitInv Z) :=
  adjOfTriangle (whiskerLeftEquivUnit u (lunitUnit Z)) (whiskerLeftEquivCounit u (lunitCounit Z))
    (whiskerLeftEquiv_left_triangle u (lunitUnit Z) (lunitCounit Z) (lunit_left_triangle Z))

theorem adjRunitRight_unit (u Z : B) : (adjRunitRight u Z).unit = (whiskerRightEquivUnit (runitUnit u) Z).hom := rfl
theorem adjRunitRight_counit (u Z : B) : (adjRunitRight u Z).counit = (whiskerRightEquivCounit (runitCounit u) Z).hom := rfl
theorem adjLunitLeft_unit (u Z : B) : (adjLunitLeft u Z).unit = (whiskerLeftEquivUnit u (lunitUnit Z)).hom := rfl
theorem adjLunitLeft_counit (u Z : B) : (adjLunitLeft u Z).counit = (whiskerLeftEquivCounit u (lunitCounit Z)).hom := rfl

section MuMate

variable (u Z : B)

set_option hygiene false in
local notation "pR" => (runit u ⊗ₘ 𝟙 Z)
set_option hygiene false in
local notation "pRi" => (runitInv u ⊗ₘ 𝟙 Z)
set_option hygiene false in
local notation "qL" => (𝟙 u ⊗ₘ lunit Z)
set_option hygiene false in
local notation "qLi" => (𝟙 u ⊗ₘ lunitInv Z)
set_option hygiene false in
local notation "aZ" => (assoc u (unitObj B) Z)
set_option hygiene false in
local notation "aZi" => (assocInv u (unitObj B) Z)
set_option hygiene false in
local notation "ηR" => (whiskerRightEquivUnit (runitUnit u) Z)
set_option hygiene false in
local notation "εP" => (whiskerRightEquivCounit (runitCounit u) Z)
set_option hygiene false in
local notation "ηL" => (whiskerLeftEquivUnit u (lunitUnit Z))
set_option hygiene false in
local notation "εL" => (whiskerLeftEquivCounit u (lunitCounit Z))
set_option hygiene false in
local notation "μZ" => (middleTwoUnitor u Z)
set_option hygiene false in
local notation "μRev" => (middleTwoUnitorRev' u Z)
set_option hygiene false in
local notation "adjAR" => ((assocInvAdj u (unitObj B) Z).comp (adjRunitRight u Z))

/-- `middleTwoUnitorRev'` on `hom`, its cells typed on the component 1-cells (`rfl`; the twin of
`Cattrace.TwoDualizableData.middleTwoUnitorRev'_hom'` in `Paper/DualTriangleEvents/Unit.lean`, which unfolds the whiskered
unit and counit). -/
theorem middleTwoUnitorRev'_hom_comp :
    (μRev).hom =
      (ρ_ qLi).inv ≫ qLi ◁ (assocCounit u (unitObj B) Z).inv ≫ (α_ qLi aZi aZ).inv ≫
        (qLi ◁ ((ρ_ aZi).inv ≫ aZi ◁ (ηR).hom ≫ (α_ aZi pR pRi).inv ≫ (middleTwoUnitorMirror u Z).inv ▷ pRi) ≫
          (α_ qLi qL pRi).inv ≫ (εL).hom ▷ pRi ≫ (λ_ pRi).hom) ▷ aZ := rfl

/-- `middleTwoUnitorRev'` is the conjugate of `middleTwoUnitorMirror⁻¹` under `U_u ⊗ L_Z ⊣ U_u ⊗ L•_Z` and
`a• ⊙ (R_u ⊗ U_Z) ⊣ (R•_u ⊗ U_Z) ⊙ a`. -/
theorem middleTwoUnitorRev'_hom_conj :
    (μRev).hom = conjugateEquiv (adjLunitLeft u Z) (adjAR) (middleTwoUnitorMirror u Z).inv := by
  rw [conjugateEquiv_apply', middleTwoUnitorRev'_hom_comp]
  simp only [Bicategory.Adjunction.comp_unit, Bicategory.Adjunction.compUnit, adjLunitLeft_counit, adjRunitRight_unit,
    assocInvAdj_unit]
  bicategory

theorem middleTwoUnitorRev'_inv_conj :
    (μRev).inv = conjugateEquiv (adjAR) (adjLunitLeft u Z) (middleTwoUnitorMirror u Z).hom := by
  have h := conjugateEquiv_comm (adjLunitLeft u Z) (adjAR) (Iso.hom_inv_id (middleTwoUnitorMirror u Z))
  rw [← middleTwoUnitorRev'_hom_conj] at h
  exact ((Iso.hom_comp_eq_id _).mp h).symm

/-- **`middleTwoUnitorRev'` de-mated through the unit of `U_u ⊗ L_Z` and the counit of `R_u ⊗ U_Z`.** -/
theorem middleTwoUnitorRev'_inv_eq :
    (μRev).inv =
      𝟙 (pRi ≫ aZ) ⊗≫ pRi ◁ (aZ ◁ (ηL).hom) ⊗≫ pRi ◁ ((μZ).inv ▷ qLi) ⊗≫ (εP).hom ▷ qLi ⊗≫ 𝟙 qLi := by
  have tri : (assocUnit u (unitObj B) Z).hom ▷ aZ ≫ (α_ aZ aZi aZ).hom ≫ aZ ◁ (assocCounit u (unitObj B) Z).hom =
      (λ_ aZ).hom ≫ (ρ_ aZ).inv := ((assocEquiv B).app (u, unitObj B, Z)).adj.left_triangle_explicit
  have hz : aZ ◁ (assocCounit u (unitObj B) Z).inv ≫ (α_ aZ aZi aZ).inv ≫ (assocUnit u (unitObj B) Z).inv ▷ aZ =
      (ρ_ aZ).hom ≫ (λ_ aZ).inv := by
    rw [← cancel_epi ((assocUnit u (unitObj B) Z).hom ▷ aZ ≫ (α_ aZ aZi aZ).hom ≫ aZ ◁ (assocCounit u (unitObj B) Z).hom)]
    conv_rhs => rw [tri]
    simp only [Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight, Iso.inv_hom_id_assoc,
      Iso.hom_inv_id]
  rw [middleTwoUnitorRev'_inv_conj, conjugateEquiv_apply']
  simp only [Bicategory.Adjunction.comp_counit, Bicategory.Adjunction.compCounit, adjLunitLeft_unit, adjRunitRight_counit,
    assocInvAdj_counit, middleTwoUnitorMirror, varTgtFirst, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.assoc]
  calc _ = 𝟙 (pRi ≫ aZ) ⊗≫ pRi ◁ (aZ ◁ (ηL).hom) ⊗≫
          pRi ◁ (aZ ◁ ((assocCounit u (unitObj B) Z).inv ▷ (qL ≫ qLi))) ⊗≫
          pRi ◁ ((aZ ≫ aZi) ◁ ((μZ).inv ▷ qLi) ≫ (assocUnit u (unitObj B) Z).inv ▷ (pR ≫ qLi)) ⊗≫
          (εP).hom ▷ qLi ⊗≫ 𝟙 qLi := by
        bicategory
    _ = 𝟙 (pRi ≫ aZ) ⊗≫ pRi ◁ (aZ ◁ (ηL).hom) ⊗≫
          pRi ◁ (aZ ◁ ((assocCounit u (unitObj B) Z).inv ▷ (qL ≫ qLi))) ⊗≫
          pRi ◁ ((assocUnit u (unitObj B) Z).inv ▷ ((aZ ≫ qL) ≫ qLi) ≫ 𝟙 _ ◁ ((μZ).inv ▷ qLi)) ⊗≫
          (εP).hom ▷ qLi ⊗≫ 𝟙 qLi := by
        rw [whisker_exchange]
    _ = 𝟙 (pRi ≫ aZ) ⊗≫ pRi ◁ (aZ ◁ (ηL).hom) ⊗≫
          pRi ◁ ((aZ ◁ (assocCounit u (unitObj B) Z).inv ≫ (α_ aZ aZi aZ).inv ≫ (assocUnit u (unitObj B) Z).inv ▷ aZ) ▷
            (qL ≫ qLi)) ⊗≫
          pRi ◁ ((μZ).inv ▷ qLi) ⊗≫ (εP).hom ▷ qLi ⊗≫ 𝟙 qLi := by
        bicategory
    _ = _ := by rw [hz]; bicategory

/-- **(M) `middleTwoUnitorRev'` de-mated in the `Φ` shape**: `(μ•'_{u,Z})⁻¹ : (R•_u ⊗ U_Z) ⊙ a ⟶ U_u ⊗ L•_Z`, whiskered by
`U_u ⊗ L_Z` and closed by the counit of `U_u ⊗ L_Z`, conjugated by `R_u ⊗ U_Z` with its unit, is `μ_{u,Z}⁻¹`. -/
theorem middleTwoUnitorRev'_demate :
    (λ_ (aZ ≫ qL)).inv ≫ (ηR).hom ▷ (aZ ≫ qL) ≫ (α_ _ _ _).hom ≫
      pR ◁ ((α_ _ _ _).inv ≫ (μRev).inv ▷ qL ≫ (εL).hom) ≫ (ρ_ _).hom = (μZ).inv := by
  have h₁ : (μRev).inv ≫ (λ_ qLi).inv =
      mateEquiv (adjRunitRight u Z) (adjLunitLeft u Z) ((μZ).inv ≫ (ρ_ pR).inv) := by
    rw [mateEquiv_apply', middleTwoUnitorRev'_inv_eq, adjLunitLeft_unit, adjRunitRight_counit]
    bicategory
  have h₂ := congrArg (mateEquiv (adjRunitRight u Z) (adjLunitLeft u Z)).symm h₁
  rw [Equiv.symm_apply_apply, mateEquiv_symm_apply', adjRunitRight_unit, adjLunitLeft_counit] at h₂
  have h₃ := congrArg (fun x => x ≫ (ρ_ pR).hom) h₂
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h₃
  refine Eq.trans ?_ h₃
  bicategory

end MuMate

/-- **(M) carried by `− ⊗ T`.** -/
theorem middleTwoUnitorRev'_trComp_demate (u t T : B) :
    (λ_ ((assoc u (unitObj B) t ⊗ₘ 𝟙 T) ≫ ((𝟙 u ⊗ₘ lunit t) ⊗ₘ 𝟙 T))).inv ≫
        (whiskerRightEquivUnit (whiskerRightEquivUnit (runitUnit u) t) T).hom ▷
          ((assoc u (unitObj B) t ⊗ₘ 𝟙 T) ≫ ((𝟙 u ⊗ₘ lunit t) ⊗ₘ 𝟙 T)) ≫
        (α_ _ _ _).hom ≫
        ((runit u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ◁ ((α_ _ _ _).inv ≫
          (trComp₁₂ (middleTwoUnitorRev' u t) T).inv ▷ ((𝟙 u ⊗ₘ lunit t) ⊗ₘ 𝟙 T) ≫
          (whiskerRightEquivCounit (whiskerLeftEquivCounit u (lunitCounit t)) T).hom) ≫
        (ρ_ _).hom =
      (tensorRightIso₁₂ (middleTwoUnitor u t) T).inv := by
  have T1 := Pseudofunctor.map₂_demate (tensorRight T) (whiskerRightEquivUnit (runitUnit u) t)
    (whiskerLeftEquivCounit u (lunitCounit t)) (middleTwoUnitorRev' u t).inv (middleTwoUnitor u t).inv
    (middleTwoUnitorRev'_demate u t)
  simp only [tensorRight_map, tensorRight_map₂, tensorRight_mapId, tensorRight_mapComp_eq, Iso.symm_hom,
    Iso.symm_inv] at T1
  exact T1


section MiddleCounit

variable (u : B) {X Y : B} {e : X ⟶ Y} {e' : Y ⟶ X} (ε : e' ≫ e ≅ 𝟙 Y) (T : B)

/-- (B1') The doubly whiskered counit `(U_u ⊗ ε) ⊗ U_T`, against the left tensorator junk of `assocNat_split`. -/
theorem whiskerRightEquivCounit_whiskerLeft_inv_eq :
    (whiskerRightEquivCounit (whiskerLeftEquivCounit u ε) T).inv =
      (tensorIdLeft u Y (𝟙 T) ≪≫ (tensorFun B).mapId (u ⊗ Y, T)).inv ≫
        ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 u)).symm ε.symm) ≪≫
            (tensorFun B).mapComp (𝟙 u ×ₘ e') (𝟙 u ×ₘ e)) (λ_ (𝟙 T)).symm) ≪≫
          (tensorFun B).mapComp ((𝟙 u ⊗ₘ e') ×ₘ 𝟙 T) ((𝟙 u ⊗ₘ e) ×ₘ 𝟙 T)).hom := by
  simp only [whiskerRightEquivCounit, whiskerLeftEquivCounit, tensorRightComp, tensorLeftComp, tensorIdLeft, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom,
    Iso.prod_inv, Iso.refl_inv, Category.assoc]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simp) (by simp)

/-- (B2') The doubly whiskered counit `U_u ⊗ (ε ⊗ U_T)`, against the right tensorator junk of `assocNat_split`. -/
theorem whiskerLeftEquivCounit_whiskerRight_inv_eq :
    (whiskerLeftEquivCounit u (whiskerRightEquivCounit ε T)).inv =
      (tlWhisk u ((tensorFun B).mapId (Y, T)) ≪≫ (tensorFun B).mapId (u, Y ⊗ T)).inv ≫
        ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 u)).symm ((tensorFun B).map₂Iso (Iso.prod ε.symm (λ_ (𝟙 T)).symm) ≪≫
            (tensorFun B).mapComp (e' ×ₘ 𝟙 T) (e ×ₘ 𝟙 T))) ≪≫
          (tensorFun B).mapComp (𝟙 u ×ₘ (e' ⊗ₘ 𝟙 T)) (𝟙 u ×ₘ (e ⊗ₘ 𝟙 T))).hom := by
  simp only [whiskerRightEquivCounit, whiskerLeftEquivCounit, tensorRightComp, tensorLeftComp, tlWhisk, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom,
    Iso.prod_inv, Iso.refl_inv, Category.assoc]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simp) (by simp)

set_option hygiene false in
local notation "A₀" => (assoc u Y T)
set_option hygiene false in
local notation "A₁" => (assoc u X T)
set_option hygiene false in
local notation "sM" => (𝟙 u ⊗ₘ (e' ⊗ₘ 𝟙 T))
set_option hygiene false in
local notation "gM" => (𝟙 u ⊗ₘ (e ⊗ₘ 𝟙 T))
set_option hygiene false in
local notation "tM" => ((𝟙 u ⊗ₘ e') ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "eM" => ((𝟙 u ⊗ₘ e) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "εS" => (whiskerLeftEquivCounit u (whiskerRightEquivCounit ε T))
set_option hygiene false in
local notation "εB" => (whiskerRightEquivCounit (whiskerLeftEquivCounit u ε) T)
set_option hygiene false in
local notation "ι" => (tensorIdLeft u Y (𝟙 T) ≪≫ (tensorFun B).mapId (u ⊗ Y, T))
set_option hygiene false in
local notation "κ" => (tlWhisk u ((tensorFun B).mapId (Y, T)) ≪≫ (tensorFun B).mapId (u, Y ⊗ T))
set_option hygiene false in
local notation "J₁" => ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 u)).symm ε.symm) ≪≫
  (tensorFun B).mapComp (𝟙 u ×ₘ e') (𝟙 u ×ₘ e)) (λ_ (𝟙 T)).symm) ≪≫
  (tensorFun B).mapComp ((𝟙 u ⊗ₘ e') ×ₘ 𝟙 T) ((𝟙 u ⊗ₘ e) ×ₘ 𝟙 T))
set_option hygiene false in
local notation "J₂" => ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 u)).symm ((tensorFun B).map₂Iso (Iso.prod ε.symm (λ_ (𝟙 T)).symm) ≪≫
  (tensorFun B).mapComp (e' ×ₘ 𝟙 T) (e ×ₘ 𝟙 T))) ≪≫
  (tensorFun B).mapComp (𝟙 u ×ₘ (e' ⊗ₘ 𝟙 T)) (𝟙 u ×ₘ (e ⊗ₘ 𝟙 T)))
set_option hygiene false in
local notation "J₁a" => ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 u)).symm ε.symm) ≪≫
  (tensorFun B).mapComp (𝟙 u ×ₘ e') (𝟙 u ×ₘ e)) (λ_ (𝟙 T)).symm))
set_option hygiene false in
local notation "J₁b" => ((tensorFun B).mapComp ((𝟙 u ⊗ₘ e') ×ₘ 𝟙 T) ((𝟙 u ⊗ₘ e) ×ₘ 𝟙 T))
set_option hygiene false in
local notation "J₂a" => ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 u)).symm ((tensorFun B).map₂Iso (Iso.prod ε.symm (λ_ (𝟙 T)).symm) ≪≫
  (tensorFun B).mapComp (e' ×ₘ 𝟙 T) (e ×ₘ 𝟙 T))))
set_option hygiene false in
local notation "J₂b" => ((tensorFun B).mapComp (𝟙 u ×ₘ (e' ⊗ₘ 𝟙 T)) (𝟙 u ×ₘ (e ⊗ₘ 𝟙 T)))
set_option hygiene false in
local notation "mI₁" => ((tensorFun B).mapId (u ⊗ Y, T))
set_option hygiene false in
local notation "mI₂" => ((tensorFun B).mapId (u, Y ⊗ T))
set_option hygiene false in
local notation "tIL" => (tensorIdLeft u Y (𝟙 T))
set_option hygiene false in
local notation "tlW" => (tlWhisk u ((tensorFun B).mapId (Y, T)))

/-- **(R1) The naturality square of `a` at a mated letter in the middle slot is the mate of the square at the letter.** For
`ε : e' ≫ e ≅ 𝟙`, the inverse square `a_{(U_u,e',U_T)}⁻¹` with the counit `U_u ⊗ (ε ⊗ U_T)` inserted after `a` equals the counit
`(U_u ⊗ ε) ⊗ U_T` inserted before `a` followed by the square `a_{(U_u,e,U_T)}` (`assocNat_split` at `ε⁻¹`, `assocNat_id_id_id`). -/
theorem assocNat_middle_counit_demate :
    (ρ_ A₀).inv ≫ A₀ ◁ (εS).inv ≫ (α_ A₀ sM gM).inv ≫ (assocNat (𝟙 u) e' (𝟙 T)).inv ▷ gM ≫ (α_ tM A₁ gM).hom =
      (λ_ A₀).inv ≫ (εB).inv ▷ A₀ ≫ (α_ tM eM A₀).hom ≫ tM ◁ (assocNat (𝟙 u) e (𝟙 T)).hom := by
  have S := BraidedMonoidalBicategory.assocNat_split (λ_ (𝟙 u)).symm ε.symm (λ_ (𝟙 T)).symm
  rw [assocNat_id_id_id] at S
  have S₂ : whiskerRightIso (J₁) A₀ ≪≫ squarePaste (assocNat (𝟙 u) e' (𝟙 T)) (assocNat (𝟙 u) e (𝟙 T)) =
      unitSwapIso (ι) (κ) A₀ ≪≫ whiskerLeftIso A₀ (J₂) := by
    generalize (J₂) = J at S ⊢
    rw [S]
    ext
    simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id,
      whiskerLeft_id, Category.comp_id]
  have S3 := congrArg Iso.hom S₂
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom, unitSwapIso_hom, squarePaste_hom,
    Category.assoc] at S3
  have B1 := whiskerRightEquivCounit_whiskerLeft_inv_eq u ε T
  have B2 := whiskerLeftEquivCounit_whiskerRight_inv_eq u ε T
  simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc] at B1 B2
  have S4 : ((J₁a).hom ≫ (J₁b).hom) ▷ A₀ ≫ (α_ tM eM A₀).hom ≫ tM ◁ (assocNat (𝟙 u) e (𝟙 T)).hom ≫
      (α_ tM A₁ gM).inv ≫ (assocNat (𝟙 u) e' (𝟙 T)).hom ▷ gM ≫ (α_ A₀ sM gM).hom =
      ((tIL).hom ≫ (mI₁).hom) ▷ A₀ ≫ (λ_ A₀).hom ≫ (ρ_ A₀).inv ≫ A₀ ◁ ((mI₂).inv ≫ (tlW).inv) ≫
        A₀ ◁ ((J₂a).hom ≫ (J₂b).hom) := S3
  have hι : ((mI₁).inv ≫ (tIL).inv) ≫ ((tIL).hom ≫ (mI₁).hom) = 𝟙 _ := by simp
  have key : (εB).inv ▷ A₀ ≫ (α_ tM eM A₀).hom ≫ tM ◁ (assocNat (𝟙 u) e (𝟙 T)).hom ≫ (α_ tM A₁ gM).inv ≫
      (assocNat (𝟙 u) e' (𝟙 T)).hom ▷ gM ≫ (α_ A₀ sM gM).hom = (λ_ A₀).hom ≫ (ρ_ A₀).inv ≫ A₀ ◁ (εS).inv := by
    calc _ = 𝟙 _ ⊗≫ ((mI₁).inv ≫ (tIL).inv) ▷ A₀ ⊗≫
            (((J₁a).hom ≫ (J₁b).hom) ▷ A₀ ≫ (α_ tM eM A₀).hom ≫ tM ◁ (assocNat (𝟙 u) e (𝟙 T)).hom ≫
              (α_ tM A₁ gM).inv ≫ (assocNat (𝟙 u) e' (𝟙 T)).hom ▷ gM ≫ (α_ A₀ sM gM).hom) ⊗≫ 𝟙 _ := by
          rw [B1]; bicategory
      _ = 𝟙 _ ⊗≫ (((mI₁).inv ≫ (tIL).inv) ≫ ((tIL).hom ≫ (mI₁).hom)) ▷ A₀ ⊗≫
            A₀ ◁ ((mI₂).inv ≫ (tlW).inv ≫ (J₂a).hom ≫ (J₂b).hom) ⊗≫ 𝟙 _ := by
          rw [S4]; bicategory
      _ = _ := by rw [hι, ← B2]; bicategory
  calc _ = (λ_ A₀).inv ≫ ((λ_ A₀).hom ≫ (ρ_ A₀).inv ≫ A₀ ◁ (εS).inv) ≫ (α_ A₀ sM gM).inv ≫
          (assocNat (𝟙 u) e' (𝟙 T)).inv ▷ gM ≫ (α_ tM A₁ gM).hom := by simp
    _ = _ := by
        rw [← key]
        simp only [Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id, Category.comp_id]

end MiddleCounit

section FirstUnit

variable {X X' : B} {E : X ⟶ X'} {E' : X' ⟶ X} (η : 𝟙 X ≅ E ≫ E') (t T : B)

/-- (B1, general) The doubly whiskered unit of an adjoint equivalence `E`, against the tensorator junk of
`assocNat_split` (`whiskerRightEquivUnit_twice_eq` at any unit). -/
theorem whiskerRightEquivUnit_twice_eq_of_unit :
    (whiskerRightEquivUnit (whiskerRightEquivUnit η t) T).hom =
      (tensorIdLeft X t (𝟙 T) ≪≫ (tensorFun B).mapId (X ⊗ t, T)).inv ≫
        ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod η (λ_ (𝟙 t)).symm) ≪≫
            (tensorFun B).mapComp (E ×ₘ 𝟙 t) (E' ×ₘ 𝟙 t)) (λ_ (𝟙 T)).symm) ≪≫
          (tensorFun B).mapComp ((E ⊗ₘ 𝟙 t) ×ₘ 𝟙 T) ((E' ⊗ₘ 𝟙 t) ×ₘ 𝟙 T)).hom := by
  simp only [whiskerRightEquivUnit, tensorRightComp, tensorIdLeft, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Iso.refl_hom, Iso.refl_inv, Category.assoc]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  have e1 : (η.hom ×ₘ 𝟙 (𝟙 t)) ≫ (𝟙 (E ≫ E') ×ₘ (λ_ (𝟙 t)).inv) = η.hom ×ₘ (λ_ (𝟙 t)).inv :=
    Prod.ext (Category.comp_id _) (by simp)
  rw [e1]
  congr 3
  exact Prod.ext (by simp) (by simp)

/-- (B2, general) The whiskered unit of `E` by `t ⊗ T`, against the right tensorator junk of `assocNat_split` and the unit
constraints `tensorIdRight` (`whiskerRightEquivUnit_tensorIdRight_eq` at any unit). -/
theorem whiskerRightEquivUnit_tensorIdRight_eq_of_unit :
    (tlWhisk X ((tensorFun B).mapId (t, T)) ≪≫ (tensorFun B).mapId (X, t ⊗ T)).inv ≫
      ((tensorFun B).map₂Iso (Iso.prod η
          ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 t)).symm (λ_ (𝟙 T)).symm) ≪≫
            (tensorFun B).mapComp (𝟙 t ×ₘ 𝟙 T) (𝟙 t ×ₘ 𝟙 T))) ≪≫
        (tensorFun B).mapComp (E ×ₘ (𝟙 t ⊗ₘ 𝟙 T)) (E' ×ₘ (𝟙 t ⊗ₘ 𝟙 T))).hom =
    (whiskerRightEquivUnit η (t ⊗ T)).hom ≫
      (tensorIdRight E t T).inv ▷ (E' ⊗ₘ 𝟙 (t ⊗ T)) ≫
      (E ⊗ₘ (𝟙 t ⊗ₘ 𝟙 T)) ◁ (tensorIdRight E' t T).inv := by
  simp only [whiskerRightEquivUnit, tensorRightComp, tensorIdRight, tlWhisk, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Iso.refl_hom, Iso.refl_inv, Category.assoc]
  have n1 : ((tensorFun B).mapComp (E ×ₘ 𝟙 (t ⊗ T)) (E' ×ₘ 𝟙 (t ⊗ T))).hom ≫
      (tensorFun B).map₂ (𝟙 E ×ₘ ((tensorFun B).mapId (t, T)).inv) ▷ (E' ⊗ₘ 𝟙 (t ⊗ T)) =
      (tensorFun B).map₂ ((𝟙 E ×ₘ ((tensorFun B).mapId (t, T)).inv) ▷ (E' ×ₘ 𝟙 (t ⊗ T))) ≫
      ((tensorFun B).mapComp (E ×ₘ (𝟙 t ⊗ₘ 𝟙 T)) (E' ×ₘ 𝟙 (t ⊗ T))).hom := by
    rw [(tensorFun B).map₂_whisker_right]; simp
  have n2 : ((tensorFun B).mapComp (E ×ₘ (𝟙 t ⊗ₘ 𝟙 T)) (E' ×ₘ 𝟙 (t ⊗ T))).hom ≫
      (E ⊗ₘ (𝟙 t ⊗ₘ 𝟙 T)) ◁ (tensorFun B).map₂ (𝟙 E' ×ₘ ((tensorFun B).mapId (t, T)).inv) =
      (tensorFun B).map₂ ((E ×ₘ (𝟙 t ⊗ₘ 𝟙 T)) ◁ (𝟙 E' ×ₘ ((tensorFun B).mapId (t, T)).inv)) ≫
      ((tensorFun B).mapComp (E ×ₘ (𝟙 t ⊗ₘ 𝟙 T)) (E' ×ₘ (𝟙 t ⊗ₘ 𝟙 T))).hom := by
    rw [(tensorFun B).map₂_whisker_left]; simp
  rw [reassoc_of% n1, n2]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  refine Prod.ext ?_ ?_
  · simp
  · simp
    have ax := (tensorFun B).map₂_right_unitor (𝟙 t ×ₘ 𝟙 T)
    have key : (tensorFun B).map₂ (ρ_ (𝟙 t ×ₘ 𝟙 T)).inv ≫ ((tensorFun B).mapComp (𝟙 t ×ₘ 𝟙 T) (𝟙 (t, T))).hom =
        (ρ_ ((tensorFun B).map (𝟙 t ×ₘ 𝟙 T))).inv ≫ (tensorFun B).map (𝟙 t ×ₘ 𝟙 T) ◁ ((tensorFun B).mapId (t, T)).inv := by
      rw [← cancel_epi ((tensorFun B).map₂ (ρ_ (𝟙 t ×ₘ 𝟙 T)).hom), ← PrelaxFunctor.map₂_comp_assoc, Iso.hom_inv_id,
        PrelaxFunctor.map₂_id, Category.id_comp, ax]
      simp
    exact key

set_option hygiene false in
local notation "ι" => (tensorIdLeft X t (𝟙 T) ≪≫ (tensorFun B).mapId (X ⊗ t, T))
set_option hygiene false in
local notation "κ" => (tlWhisk X ((tensorFun B).mapId (t, T)) ≪≫ (tensorFun B).mapId (X, t ⊗ T))
set_option hygiene false in
local notation "J₁" => ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod η (λ_ (𝟙 t)).symm) ≪≫
  (tensorFun B).mapComp (E ×ₘ 𝟙 t) (E' ×ₘ 𝟙 t)) (λ_ (𝟙 T)).symm) ≪≫
  (tensorFun B).mapComp ((E ⊗ₘ 𝟙 t) ×ₘ 𝟙 T) ((E' ⊗ₘ 𝟙 t) ×ₘ 𝟙 T))
set_option hygiene false in
local notation "J₂" => ((tensorFun B).map₂Iso (Iso.prod η
  ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 t)).symm (λ_ (𝟙 T)).symm) ≪≫ (tensorFun B).mapComp (𝟙 t ×ₘ 𝟙 T) (𝟙 t ×ₘ 𝟙 T))) ≪≫
  (tensorFun B).mapComp (E ×ₘ (𝟙 t ⊗ₘ 𝟙 T)) (E' ×ₘ (𝟙 t ⊗ₘ 𝟙 T)))
set_option hygiene false in
local notation "J₁a" => ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod η (λ_ (𝟙 t)).symm) ≪≫
  (tensorFun B).mapComp (E ×ₘ 𝟙 t) (E' ×ₘ 𝟙 t)) (λ_ (𝟙 T)).symm))
set_option hygiene false in
local notation "J₁b" => ((tensorFun B).mapComp ((E ⊗ₘ 𝟙 t) ×ₘ 𝟙 T) ((E' ⊗ₘ 𝟙 t) ×ₘ 𝟙 T))
set_option hygiene false in
local notation "J₂a" => ((tensorFun B).map₂Iso (Iso.prod η
  ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 t)).symm (λ_ (𝟙 T)).symm) ≪≫ (tensorFun B).mapComp (𝟙 t ×ₘ 𝟙 T) (𝟙 t ×ₘ 𝟙 T))))
set_option hygiene false in
local notation "J₂b" => ((tensorFun B).mapComp (E ×ₘ (𝟙 t ⊗ₘ 𝟙 T)) (E' ×ₘ (𝟙 t ⊗ₘ 𝟙 T)))
set_option hygiene false in
local notation "mI₁" => ((tensorFun B).mapId (X ⊗ t, T))
set_option hygiene false in
local notation "mI₂" => ((tensorFun B).mapId (X, t ⊗ T))
set_option hygiene false in
local notation "tIL" => (tensorIdLeft X t (𝟙 T))
set_option hygiene false in
local notation "tlW" => (tlWhisk X ((tensorFun B).mapId (t, T)))
set_option hygiene false in
local notation "fM" => ((E' ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "a₄" => (assoc X t T)
set_option hygiene false in
local notation "fP" => ((E ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "sI" => (E' ⊗ₘ 𝟙 (t ⊗ T))
set_option hygiene false in
local notation "sII" => (E' ⊗ₘ (𝟙 t ⊗ₘ 𝟙 T))
set_option hygiene false in
local notation "pII" => (E ⊗ₘ (𝟙 t ⊗ₘ 𝟙 T))

/-- **(D7', general) The naturality square of `a` at the adjoint inverse `E'` in the first slot is the mate of the square at
`E`**: with the doubly whiskered unit of `E` in front, `(E ⊗ U_t) ⊗ U_T` whiskered on `a_{(E',U_t,U_T)}` followed by the unit
constraint `tensorIdRight` equals the unit of `E ⊗ U_{t⊗T}`, the inverse unit constraint, and `a_{(E,U_t,U_T)}⁻¹`
(`assocNat_lunitInv_demate` at any unit). -/
theorem assocNat_first_unit_demate :
    (λ_ a₄).inv ≫ (whiskerRightEquivUnit (whiskerRightEquivUnit η t) T).hom ▷ a₄ ≫
        (α_ _ _ _).hom ≫ fP ◁ (assocNat E' (𝟙 t) (𝟙 T)).hom ≫
        fP ◁ (assoc X' t T ◁ (tensorIdRight E' t T).hom) =
      (ρ_ a₄).inv ≫ a₄ ◁ (whiskerRightEquivUnit η (t ⊗ T)).hom ≫
        a₄ ◁ ((tensorIdRight E t T).inv ▷ sI) ≫
        (α_ _ _ _).inv ≫ (assocNat E (𝟙 t) (𝟙 T)).inv ▷ sI ≫ (α_ _ _ _).hom := by
  have S := BraidedMonoidalBicategory.assocNat_split η (λ_ (𝟙 t)).symm (λ_ (𝟙 T)).symm
  rw [assocNat_id_id_id] at S
  have S₂ : whiskerRightIso (J₁) a₄ ≪≫ squarePaste (assocNat E (𝟙 t) (𝟙 T)) (assocNat E' (𝟙 t) (𝟙 T)) =
      unitSwapIso (ι) (κ) a₄ ≪≫ whiskerLeftIso a₄ (J₂) := by
    generalize (J₂) = J at S ⊢
    rw [S]
    ext
    simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id,
      whiskerLeft_id, Category.comp_id]
  have S3 := congrArg Iso.hom S₂
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom, unitSwapIso_hom, squarePaste_hom,
    Category.assoc] at S3
  have S4 : ((J₁a).hom ≫ (J₁b).hom) ▷ a₄ ≫ (α_ fP fM a₄).hom ≫ fP ◁ (assocNat E' (𝟙 t) (𝟙 T)).hom ≫
      (α_ fP (assoc X' t T) sII).inv ≫ (assocNat E (𝟙 t) (𝟙 T)).hom ▷ sII ≫ (α_ a₄ pII sII).hom =
      ((tIL).hom ≫ (mI₁).hom) ▷ a₄ ≫ (λ_ a₄).hom ≫ (ρ_ a₄).inv ≫ a₄ ◁ ((mI₂).inv ≫ (tlW).inv) ≫
        a₄ ◁ ((J₂a).hom ≫ (J₂b).hom) := S3
  have B1 := whiskerRightEquivUnit_twice_eq_of_unit η t T
  have B2 := whiskerRightEquivUnit_tensorIdRight_eq_of_unit η t T
  simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc] at B1 B2
  have hι : ((mI₁).inv ≫ (tIL).inv) ≫ ((tIL).hom ≫ (mI₁).hom) = 𝟙 _ := by simp
  rw [B1, ← cancel_mono ((α_ _ _ _).inv ≫ (assocNat E (𝟙 t) (𝟙 T)).hom ▷ sI ≫ (α_ _ _ _).hom)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id, Category.comp_id]
  calc _ = 𝟙 _ ⊗≫ ((mI₁).inv ≫ (tIL).inv) ▷ a₄ ⊗≫ ((J₁a).hom ≫ (J₁b).hom) ▷ a₄ ⊗≫
          fP ◁ (assocNat E' (𝟙 t) (𝟙 T)).hom ⊗≫
          ((fP ≫ assoc X' t T) ◁ (tensorIdRight E' t T).hom ≫ (assocNat E (𝟙 t) (𝟙 T)).hom ▷ sI) ⊗≫
          𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((mI₁).inv ≫ (tIL).inv) ▷ a₄ ⊗≫ ((J₁a).hom ≫ (J₁b).hom) ▷ a₄ ⊗≫
          fP ◁ (assocNat E' (𝟙 t) (𝟙 T)).hom ⊗≫
          ((assocNat E (𝟙 t) (𝟙 T)).hom ▷ sII ≫ (a₄ ≫ pII) ◁ (tensorIdRight E' t T).hom) ⊗≫
          𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((mI₁).inv ≫ (tIL).inv) ▷ a₄ ⊗≫
          (((J₁a).hom ≫ (J₁b).hom) ▷ a₄ ≫ (α_ fP fM a₄).hom ≫ fP ◁ (assocNat E' (𝟙 t) (𝟙 T)).hom ≫
            (α_ fP (assoc X' t T) sII).inv ≫ (assocNat E (𝟙 t) (𝟙 T)).hom ▷ sII ≫ (α_ a₄ pII sII).hom) ⊗≫
          a₄ ◁ (pII ◁ (tensorIdRight E' t T).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (((mI₁).inv ≫ (tIL).inv) ≫ ((tIL).hom ≫ (mI₁).hom)) ▷ a₄ ⊗≫
          a₄ ◁ (((mI₂).inv ≫ (tlW).inv ≫ (J₂a).hom ≫ (J₂b).hom) ≫ pII ◁ (tensorIdRight E' t T).hom) ⊗≫
          𝟙 _ := by
        rw [S4]; bicategory
    _ = 𝟙 _ ⊗≫ a₄ ◁ (((whiskerRightEquivUnit η (t ⊗ T)).hom ≫
          (tensorIdRight E t T).inv ▷ sI ≫ pII ◁ (tensorIdRight E' t T).inv) ≫
          pII ◁ (tensorIdRight E' t T).hom) ⊗≫ 𝟙 _ := by
        rw [hι, B2]; bicategory
    _ = _ := by
        simp only [Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]
        bicategory

end FirstUnit


/-- `whiskerLeftEquivCounit` at an inverted unit is the inverted whiskered unit. -/
theorem whiskerLeftEquivCounit_symm_unit (X : B) {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (η : 𝟙 Y ≅ s ≫ s') :
    whiskerLeftEquivCounit X η.symm = (whiskerLeftEquivUnit X η).symm := by
  ext; simp [whiskerLeftEquivCounit, whiskerLeftEquivUnit]


/-- **D1'**: `λ•_{X,Y}` whiskered by `L_X ⊗ U_Y`, then `λ_{X,Y}` on that factor, closed by the composite counit of `a ⊙ L`, is
the whiskered counit of `L_X` (`lunitInvTensor_demate` and one interchange). -/
theorem lunitInvTensor_demate' (X Y : B) :
    (lunitInvTensor X Y).hom ▷ (lunit X ⊗ₘ 𝟙 Y) ≫
        (lunitInv (X ⊗ Y) ≫ assocInv (unitObj B) X Y) ◁ (leftTwoUnitor X Y).hom ≫
        (compCounit₂ (assocCounit (unitObj B) X Y) (lunitCounit (X ⊗ Y))).hom =
      (whiskerRightEquivCounit (lunitCounit X) Y).hom := by
  rw [← whisker_exchange_assoc, lunitInvTensor_demate]
  simp only [← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]

/-- The counit of the whiskered adjoint equivalence `𝟙 W ⊗ₘ s` is the pseudofunctor `W ⊗ −` applied to `ε`, conjugated by its
composition and unit constraints (the counit twin of `whiskerLeftEquivUnit_hom_eq`). -/
theorem whiskerLeftEquivCounit_hom_eq (W : B) {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (ε : s' ≫ s ≅ 𝟙 Z) :
    (whiskerLeftEquivCounit W ε).hom =
      ((tensorLeft W).mapComp s' s).inv ≫ (tensorLeft W).map₂ ε.hom ≫ ((tensorLeft W).mapId Z).hom := by
  rw [tensorLeft_mapId, tensorLeft_mapComp_eq]
  rfl

theorem whiskerLeftEquivCounit_eq_map (W : B) {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (ε : s' ≫ s ≅ 𝟙 Z) :
    whiskerLeftEquivCounit W ε =
      ((tensorLeft W).mapComp s' s).symm ≪≫ (tensorLeft W).map₂Iso ε ≪≫ (tensorLeft W).mapId Z :=
  Iso.ext (whiskerLeftEquivCounit_hom_eq W ε)

/-- `tlComp₁₂` through the pseudofunctor `X ⊗ −`. -/
theorem tlComp₁₂_hom_eq (X : B) {Y Z' W : B} {a : Y ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W} (h : a ≅ a' ≫ b') :
    (tlComp₁₂ X h).hom = (tensorLeft X).map₂ h.hom ≫ ((tensorLeft X).mapComp a' b').hom := by
  rw [tensorLeft_mapComp_eq]
  rfl

/-- `tensorLeftIso₁₂` through the pseudofunctor `X ⊗ −`. -/
theorem tensorLeftIso₁₂_hom_eq (X : B) {Y W U : B} {s : Y ⟶ W} {t₁ : Y ⟶ U} {t₂ : U ⟶ W} (e : s ≅ t₁ ≫ t₂) :
    (tensorLeftIso₁₂ X e).hom = (tensorLeft X).map₂ e.hom ≫ ((tensorLeft X).mapComp t₁ t₂).hom := by
  rw [tensorLeft_mapComp_eq]
  rfl

/-- A pseudofunctor carries the composite counit `compCounit₂ ε₁ ε₂` to the composite counit of the carried counits, through
its composition and unit constraints. -/
theorem Pseudofunctor.map₂_compCounit₂_hom {C : Type u} [Bicategory.{w, v} C] {D : Type u} [Bicategory.{w, v} D] (F : C ⥤ᵖ D)
    {a b c : C} {s₁ : a ⟶ b} {t₁ : b ⟶ a} {s₂ : b ⟶ c} {t₂ : c ⟶ b} (ε₁ : t₁ ≫ s₁ ≅ 𝟙 b) (ε₂ : t₂ ≫ s₂ ≅ 𝟙 c) :
    (F.mapComp (t₂ ≫ t₁) (s₁ ≫ s₂)).inv ≫ F.map₂ (compCounit₂ ε₁ ε₂).hom ≫ (F.mapId c).hom =
      (F.mapComp t₂ t₁).hom ▷ F.map (s₁ ≫ s₂) ≫ (F.map t₂ ≫ F.map t₁) ◁ (F.mapComp s₁ s₂).hom ≫
        (compCounit₂ ((F.mapComp t₁ s₁).symm ≪≫ F.map₂Iso ε₁ ≪≫ F.mapId b)
          ((F.mapComp t₂ s₂).symm ≪≫ F.map₂Iso ε₂ ≪≫ F.mapId c)).hom := by
  simp only [compCounit₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_associator, Pseudofunctor.map₂_associator_inv, Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_left_unitor, Category.assoc, Iso.inv_hom_id_assoc]
  simp

/-- **A pseudofunctor carries a counit-closed de-mating.** For `θ : q' ⟶ p₁ ≫ p₂`, `φ : q ⟶ r₁ ≫ r₂` and counits
`ε₁ : p₂ ≫ r₁ ≅ 𝟙`, `ε₂ : p₁ ≫ r₂ ≅ 𝟙`, `ε₀ : q' ≫ q ≅ 𝟙` with `θ ▷ q ≫ (p₁ ≫ p₂) ◁ φ ≫ compCounit₂ ε₁ ε₂ = ε₀`, the images
under `F` satisfy the same with the carried letters (`F θ ≫ F_{p₁,p₂}`, `F φ ≫ F_{r₁,r₂}`) and the carried counits. -/
theorem Pseudofunctor.map₂_counit_demate {C : Type u} [Bicategory.{w, v} C] {D : Type u} [Bicategory.{w, v} D] (F : C ⥤ᵖ D)
    {X Y W : C} {q' : X ⟶ Y} {q : Y ⟶ X} {p₁ : X ⟶ W} {p₂ : W ⟶ Y} {r₁ : Y ⟶ W} {r₂ : W ⟶ X}
    (θ : q' ⟶ p₁ ≫ p₂) (φ : q ⟶ r₁ ≫ r₂) (ε₁ : p₂ ≫ r₁ ≅ 𝟙 W) (ε₂ : p₁ ≫ r₂ ≅ 𝟙 X) (ε₀ : q' ≫ q ≅ 𝟙 X)
    (h : θ ▷ q ≫ (p₁ ≫ p₂) ◁ φ ≫ (compCounit₂ ε₁ ε₂).hom = ε₀.hom) :
    (F.map₂ θ ≫ (F.mapComp p₁ p₂).hom) ▷ F.map q ≫ (F.map p₁ ≫ F.map p₂) ◁ (F.map₂ φ ≫ (F.mapComp r₁ r₂).hom) ≫
        (compCounit₂ ((F.mapComp p₂ r₁).symm ≪≫ F.map₂Iso ε₁ ≪≫ F.mapId W)
          ((F.mapComp p₁ r₂).symm ≪≫ F.map₂Iso ε₂ ≪≫ F.mapId X)).hom =
      (F.mapComp q' q).inv ≫ F.map₂ ε₀.hom ≫ (F.mapId X).hom := by
  have D := congrArg F.map₂ h
  rw [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_whisker_left] at D
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at D
  have CC := Pseudofunctor.map₂_compCounit₂_hom F ε₁ ε₂
  have D' : F.map₂ θ ▷ F.map q ≫ F.map (p₁ ≫ p₂) ◁ F.map₂ φ ≫ (F.mapComp (p₁ ≫ p₂) (r₁ ≫ r₂)).inv ≫
      F.map₂ (compCounit₂ ε₁ ε₂).hom = (F.mapComp q' q).inv ≫ F.map₂ ε₀.hom := by
    rw [← D]; simp
  calc _ = F.map₂ θ ▷ F.map q ≫ F.map (p₁ ≫ p₂) ◁ F.map₂ φ ≫
          ((F.mapComp p₁ p₂).hom ▷ F.map (r₁ ≫ r₂) ≫ (F.map p₁ ≫ F.map p₂) ◁ (F.mapComp r₁ r₂).hom ≫
            (compCounit₂ ((F.mapComp p₂ r₁).symm ≪≫ F.map₂Iso ε₁ ≪≫ F.mapId W)
              ((F.mapComp p₁ r₂).symm ≪≫ F.map₂Iso ε₂ ≪≫ F.mapId X)).hom) := by
        simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
        rw [whisker_exchange_assoc]
    _ = F.map₂ θ ▷ F.map q ≫ F.map (p₁ ≫ p₂) ◁ F.map₂ φ ≫ (F.mapComp (p₁ ≫ p₂) (r₁ ≫ r₂)).inv ≫
          F.map₂ (compCounit₂ ε₁ ε₂).hom ≫ (F.mapId X).hom := by
        rw [← CC]
    _ = _ := by
        have D'' := congrArg (fun z => z ≫ (F.mapId X).hom) D'
        simpa only [Category.assoc] using D''

/-- **(L1') `U_u ⊗ λ•_{t,T}` de-mated.** The letter `tlComp₁₂ u λ•_{t,T}`, whiskered by `U_u ⊗ (L_t ⊗ U_T)`, then `U_u ⊗ λ_{t,T}` on that
factor, closed by the composite counit of `(U_u ⊗ a_{I,t,T}) ⊙ (U_u ⊗ L_{t⊗T})`, is the counit `U_u ⊗ ((L•_t ⊗ U_T) ⊙ (L_t ⊗ U_T))`
(`lunitInvTensor_demate'` carried by `u ⊗ −`). -/
theorem tlComp₁₂_lunitInvTensor_demate (u t T : B) :
    (tlComp₁₂ u (lunitInvTensor t T)).hom ▷ (𝟙 u ⊗ₘ (lunit t ⊗ₘ 𝟙 T)) ≫
      ((𝟙 u ⊗ₘ lunitInv (t ⊗ T)) ≫ (𝟙 u ⊗ₘ assocInv (unitObj B) t T)) ◁ (tensorLeftIso₁₂ u (leftTwoUnitor t T)).hom ≫
      (compCounit₂ (whiskerLeftEquivCounit u (assocCounit (unitObj B) t T))
        (whiskerLeftEquivCounit u (lunitCounit (t ⊗ T)))).hom =
    (whiskerLeftEquivCounit u (whiskerRightEquivCounit (lunitCounit t) T)).hom := by
  have h := Pseudofunctor.map₂_counit_demate (tensorLeft u) (lunitInvTensor t T).hom (leftTwoUnitor t T).hom
    (assocCounit (unitObj B) t T) (lunitCounit (t ⊗ T)) (whiskerRightEquivCounit (lunitCounit t) T)
    (lunitInvTensor_demate' t T)
  rw [tlComp₁₂_hom_eq, tensorLeftIso₁₂_hom_eq, whiskerLeftEquivCounit_hom_eq, whiskerLeftEquivCounit_eq_map,
    whiskerLeftEquivCounit_eq_map]
  exact h

section U2Assembly

variable (u t T : B)

set_option hygiene false in
local notation "A" => (assoc u t T)
set_option hygiene false in
local notation "A'" => (assoc u (unitObj B ⊗ t) T)
set_option hygiene false in
local notation "sL" => (𝟙 u ⊗ₘ (lunitInv t ⊗ₘ 𝟙 T))
set_option hygiene false in
local notation "gL" => (𝟙 u ⊗ₘ (lunit t ⊗ₘ 𝟙 T))
set_option hygiene false in
local notation "tL" => ((𝟙 u ⊗ₘ lunitInv t) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "eL" => ((𝟙 u ⊗ₘ lunit t) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "fM" => ((runitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "fP" => ((runit u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "aT" => (assoc u (unitObj B) t ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "εS" => (whiskerLeftEquivCounit u (whiskerRightEquivCounit (lunitCounit t) T))
set_option hygiene false in
local notation "εB" => (whiskerRightEquivCounit (whiskerLeftEquivCounit u (lunitCounit t)) T)
set_option hygiene false in
local notation "ηF" => (whiskerRightEquivUnit (whiskerRightEquivUnit (runitUnit u) t) T)
set_option hygiene false in
local notation "aNi" => (assocNat (𝟙 u) (lunitInv t) (𝟙 T))
set_option hygiene false in
local notation "aN" => (assocNat (𝟙 u) (lunit t) (𝟙 T))
set_option hygiene false in
local notation "θ'" => (trComp₁₂ (middleTwoUnitorRev' u t) T).hom
set_option hygiene false in
local notation "μT" => (tensorRightIso₁₂ (middleTwoUnitor u t) T)
set_option hygiene false in
local notation "T₀" => ((α_ fP fM aT).inv ≫ (ηF).inv ▷ aT ≫ (λ_ aT).hom)
set_option hygiene false in
local notation "N₀" => ((μT).hom ▷ A ≫ (α_ aT eL A).hom ≫ aT ◁ (aN).hom)

/-- `middleTwoUnitorRev'_trComp_demate`, inverted: `(R_u ⊗ U_t) ⊗ U_T` whiskered on `μ•'_{u,t} ⊗ U_T` with the counit of
`(U_u ⊗ L_t) ⊗ U_T` in front and the unit of `(R_u ⊗ U_t) ⊗ U_T` behind is `μ_{u,t} ⊗ U_T`. -/
theorem trComp₁₂_middleTwoUnitorRev'_demate_inv :
    (ρ_ fP).inv ≫ fP ◁ ((εB).inv ≫ θ' ▷ eL ≫ (α_ fM aT eL).hom) ≫ (α_ fP fM (aT ≫ eL)).inv ≫
      (ηF).inv ▷ (aT ≫ eL) ≫ (λ_ (aT ≫ eL)).hom = (μT).hom := by
  have M := middleTwoUnitorRev'_trComp_demate u t T
  rw [← cancel_mono (μT).inv, Iso.hom_inv_id, ← M]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc, ← whiskerLeft_comp_assoc,
    hom_inv_whiskerRight_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]

/-- **The right side of U2 de-mated (hR).** -/
theorem stageII_rhs_demate :
    fP ◁ ((ρ_ A).inv ≫ A ◁ (εS).inv ≫ (α_ A sL gL).inv ≫ ((aNi).inv ≫ θ' ▷ A') ▷ gL ≫ (α_ (fM ≫ aT) A' gL).hom) ≫
        (α_ fP (fM ≫ aT) (A' ≫ gL)).inv ≫ T₀ ▷ (A' ≫ gL) = N₀ := by
  have R1 := assocNat_middle_counit_demate u (lunitCounit t) T
  have M' := trComp₁₂_middleTwoUnitorRev'_demate_inv u t T
  calc _ = fP ◁ (((ρ_ A).inv ≫ A ◁ (εS).inv ≫ (α_ A sL gL).inv ≫ (aNi).inv ▷ gL ≫ (α_ tL A' gL).hom) ≫
            (α_ tL A' gL).inv ≫ (θ' ▷ A') ▷ gL ≫ (α_ (fM ≫ aT) A' gL).hom) ≫
          (α_ fP (fM ≫ aT) (A' ≫ gL)).inv ≫ T₀ ▷ (A' ≫ gL) := by
        simp only [comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]
    _ = fP ◁ (((λ_ A).inv ≫ (εB).inv ▷ A ≫ (α_ tL eL A).hom ≫ tL ◁ (aN).hom) ≫
            (α_ tL A' gL).inv ≫ (θ' ▷ A') ▷ gL ≫ (α_ (fM ≫ aT) A' gL).hom) ≫
          (α_ fP (fM ≫ aT) (A' ≫ gL)).inv ≫ T₀ ▷ (A' ≫ gL) := by
        rw [R1]
    _ = fP ◁ ((λ_ A).inv ≫ (εB).inv ▷ A ≫ (α_ tL eL A).hom ≫ (tL ◁ (aN).hom ≫ θ' ▷ (A' ≫ gL))) ≫
          (α_ fP (fM ≫ aT) (A' ≫ gL)).inv ≫ T₀ ▷ (A' ≫ gL) := by
        bicategory
    _ = fP ◁ ((λ_ A).inv ≫ (εB).inv ▷ A ≫ (α_ tL eL A).hom ≫ (θ' ▷ (eL ≫ A) ≫ (fM ≫ aT) ◁ (aN).hom)) ≫
          (α_ fP (fM ≫ aT) (A' ≫ gL)).inv ≫ T₀ ▷ (A' ≫ gL) := by
        rw [whisker_exchange]
    _ = fP ◁ ((λ_ A).inv ≫ (εB).inv ▷ A ≫ (α_ tL eL A).hom ≫ θ' ▷ (eL ≫ A)) ≫ (α_ fP (fM ≫ aT) (eL ≫ A)).inv ≫
          ((fP ≫ (fM ≫ aT)) ◁ (aN).hom ≫ T₀ ▷ (A' ≫ gL)) := by
        bicategory
    _ = fP ◁ ((λ_ A).inv ≫ (εB).inv ▷ A ≫ (α_ tL eL A).hom ≫ θ' ▷ (eL ≫ A)) ≫ (α_ fP (fM ≫ aT) (eL ≫ A)).inv ≫
          (T₀ ▷ (eL ≫ A) ≫ aT ◁ (aN).hom) := by
        rw [whisker_exchange]
    _ = ((ρ_ fP).inv ≫ fP ◁ ((εB).inv ≫ θ' ▷ eL ≫ (α_ fM aT eL).hom) ≫ (α_ fP fM (aT ≫ eL)).inv ≫
          (ηF).inv ▷ (aT ≫ eL) ≫ (λ_ (aT ≫ eL)).hom) ▷ A ≫ (α_ aT eL A).hom ≫ aT ◁ (aN).hom := by
        bicategory
    _ = _ := by rw [M']


end U2Assembly

end

end MonoidalBicategory
end Cattrace
