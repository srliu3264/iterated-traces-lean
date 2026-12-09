import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22UnitLettersTgtS
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.UnitorsAgreeStep2Lean
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22LoopAHatULU
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22LoopAHatLUU
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocInvNatSymmVmateWeak
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift
import Cattrace.Bicategory.VerticalMate
import Cattrace.Bicategory.StrongTransWhisker
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.FullMateVarCommute

/-!
# The loop `â•_{(U,L_I,U)}` vanishes — region B3c, evaluation of the stock loops, part 2 (the `a•`-mirror of part 1)

DAG node `lem_braiding_unit_agree_weak_shuffle22_at_unit` (BL's node; G3 hand DC). WORK IN PROGRESS.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory.Shuffle22

open MonoidalBicategory Cattrace.Bicategory Cattrace.MonoidalBicategory Cattrace.BraidedMonoidalBicategory.LetterStock
open scoped Cattrace.Bicategory.AutId

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

local notation "I" => unitObj B
local notation "LU" => (lunit I ⊗ₘ 𝟙 I)
local notation "UL" => (𝟙 I ⊗ₘ lunit I)
local notation "RU" => (runit I ⊗ₘ 𝟙 I)
local notation "LUU" => ((lunit I ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I)
local notation "RUU" => ((runit I ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I)
local notation "ULU'" => (𝟙 I ⊗ₘ (lunit I ⊗ₘ 𝟙 I))
local notation "URU'" => (𝟙 I ⊗ₘ (runit I ⊗ₘ 𝟙 I))
local notation "UUL" => (𝟙 I ⊗ₘ (𝟙 I ⊗ₘ lunit I))
local notation "āU" => (Lā B ⊗ₘ 𝟙 I)
local notation "Uā" => (𝟙 I ⊗ₘ Lā B)

/-- `μ• : a• ⊙ (R_I ⊗ U) ≅ U ⊗ L_I`, the mate of `μ_{I,I} : R_I ⊗ U ≅ a ⊙ (U ⊗ L_I)` along `a ⊣ a•` (counit `ε^a_{I,I,I}`). -/
def muDot : Lā B ≫ RU ≅ UL := varTgtFirst (assocCounit I I I) (middleTwoUnitor I I)

/-- `refAInvLU = leftTwoUnitorAssocInv I I` is the mate of `λ_{I,I}` along `a ⊣ a•` (same cells, by definition). -/
theorem refAInvLU_eq_varTgtFirst :
    (refAInvLU : Lā B ≫ LU ≅ lunit (I ⊗ I)) = varTgtFirst (assocCounit I I I) (leftTwoUnitor I I) := rfl

/-- **The `a•`-conversion of BU's route**: `refAInvLU ≪≫ refUL⁻¹ = a• ◁ θ₂ ≪≫ μ•` (the mate of `θ₂ ≪≫ μ = λ ≪≫ a ◁ θ₁⁻¹`, which is
the definition of `θ₂ = unitorsAgreeStep₂`). -/
theorem refAInvLU_trans_refUL_symm :
    (refAInvLU ≪≫ refUL.symm : Lā B ≫ LU ≅ UL) = whiskerLeftIso (Lā B) unitorsAgreeStep₂ ≪≫ muDot := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, refAInvLU_eq_varTgtFirst, refUL, muDot,
    varTgtFirst, unitorsAgreeStep₂, whiskerLeft_comp, Category.assoc, whiskerLeft_inv_hom_assoc]
  rw [← leftUnitor_naturality, ← reassoc_of% (whisker_exchange (assocCounit I I I).hom unitorsAgreeStep₁.inv),
    comp_whiskerLeft]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The conversion in the slot `U ⊗ (−)` of `routeA'`: `U ⊗ (refAInvLU ≪≫ refUL⁻¹) = U ⊗ (a• ◁ θ₂)` then `U ⊗ μ•`. -/
theorem tensorLeftIso₁₁_refAInvLU_refUL_hom :
    (tensorLeftIso₁₁ I (refAInvLU ≪≫ refUL.symm : Lā B ≫ LU ≅ UL)).hom =
      (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ (Lā B ◁ unitorsAgreeStep₂.hom)) ≫ (tensorLeftIso₁₁ I muDot).hom := by
  simp only [tensorLeftIso₁₁, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [refAInvLU_trans_refUL_symm, ← PrelaxFunctor.map₂_comp]
  congr 1
  refine Prod.ext ?_ ?_ <;> simp

/-- The conversion `U ⊗ (υ ⊗ U) : U⊗(L_I⊗U) ⟶ U⊗(R_I⊗U)` of the middle letter (`υ = unitorsAgree : L_I ⟶ R_I`); the `a•`-side twin of
`Shuffle22LoopAHatULU.upsUU`. -/
def upsUU' : ULU' ⟶ URU' := (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ (tensorFun B).map₂ (unitorsAgree ×ₘ 𝟙 (𝟙 I)))

/-- **T2(I) in the slot**: `U ⊗ θ₂ = U ⊗ (υ ⊗ U)` (`unitorsAgreeStep₂_hom_eq_tensorRightHom`). -/
theorem map₂_unitorsAgreeStep₂_hom : (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ unitorsAgreeStep₂.hom) = upsUU' := by
  rw [unitorsAgreeStep₂_hom_eq_tensorRightHom]
  rfl

/-- **BU's tensorator step on the `a•`-side**: `⊗(U, a• ⊙ (L_I⊗U)) ≫ (U ⊗ (a• ◁ θ₂)) = (U⊗a•) ◁ (U ⊗ θ₂) ≫ ⊗(U, a• ⊙ (R_I⊗U))`
(`tensorLeft_map₂_whiskerLeft_weak`). -/
theorem tensorLeftComp_whiskerLeft_step₂ :
    (tensorLeftComp I (Lā B) LU).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ (Lā B ◁ unitorsAgreeStep₂.hom)) =
      Uā ◁ (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ unitorsAgreeStep₂.hom) ≫ (tensorLeftComp I (Lā B) RU).hom := by
  rw [tensorLeft_map₂_whiskerLeft_weak, Iso.hom_inv_id_assoc]

/-- The conversion in the slot `(−) ⊗ U` of `routeB'` (inside `τS`): `(refUL ≪≫ refAInvLU⁻¹) ⊗ U` then `⊗(a•, L_I⊗U)⁻¹` is
`μ•⁻¹ ⊗ U`, `⊗(a•, R_I⊗U)⁻¹`, then `(a•⊗U) ◁ (θ₂⁻¹ ⊗ U)` (`tensorRight_map₂_whiskerLeft_weak`). -/
theorem tensorRightIso₁₁_refUL_refAInvLU_hom :
    (tensorRightIso₁₁ (refUL ≪≫ refAInvLU.symm : UL ≅ Lā B ≫ LU) I).hom ≫ (tensorRightComp (Lā B) LU I).inv =
      (tensorFun B).map₂ (muDot.inv ×ₘ 𝟙 (𝟙 I)) ≫ (tensorRightComp (Lā B) RU I).inv ≫
        āU ◁ (tensorFun B).map₂ (unitorsAgreeStep₂.inv ×ₘ 𝟙 (𝟙 I)) := by
  have h : (refUL ≪≫ refAInvLU.symm : UL ≅ Lā B ≫ LU).hom = muDot.inv ≫ Lā B ◁ unitorsAgreeStep₂.inv := by
    have h0 := congrArg (fun e : (Lā B ≫ LU ≅ UL) => e.inv) refAInvLU_trans_refUL_symm
    simpa using h0
  simp only [tensorRightIso₁₁, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [h]
  have hsplit : ((muDot.inv ≫ Lā B ◁ unitorsAgreeStep₂.inv) ×ₘ 𝟙 (𝟙 I) : UL ×ₘ 𝟙 I ⟶ (Lā B ≫ LU) ×ₘ 𝟙 I) =
      (muDot.inv ×ₘ 𝟙 (𝟙 I)) ≫ ((Lā B ◁ unitorsAgreeStep₂.inv) ×ₘ 𝟙 (𝟙 I)) := by
    rw [prod_comp]
    simp
  rw [hsplit, PrelaxFunctor.map₂_comp, tensorRight_map₂_whiskerLeft_weak]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **`routeA'` with its conversion `U ⊗ (υ ⊗ U)` pulled to the front**: BU's route is the conversion of the middle letter, then
`⊗(U, a• ⊙ (R_I⊗U))`, `U ⊗ μ•`, then `σ₂L`. -/
theorem routeA'_hom :
    (routeA' : Uā ≫ (ULU' ≫ Lā B) ≅ (Lā₃ B ≫ Lā₁ B) ≫ LUU).hom =
      Uā ◁ (upsUU' ▷ Lā B) ≫ ((α_ Uā URU' (Lā B)).inv ≫
        ((tensorLeftComp I (Lā B) RU).hom ≫ (tensorLeftIso₁₁ I muDot).hom) ▷ Lā B ≫ σ₂L.hom) := by
  simp only [routeA', Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  rw [tensorLeftIso₁₁_refAInvLU_refUL_hom, reassoc_of% tensorLeftComp_whiskerLeft_step₂, map₂_unitorsAgreeStep₂_hom]
  bicategory

/-- **`routeB'` with its conversion `(θ₂⁻¹ ⊗ U)` pushed to the end**: the `π•`-route is `assocInvNat (U,L_I,U)`, `μ•⁻¹ ⊗ U`,
`⊗(a•, R_I⊗U)⁻¹`, `pentRev` (at the word with `(R_I⊗U)⊗U`), then the conversion of the last letter. -/
theorem routeB'_hom :
    (routeB' : Uā ≫ (ULU' ≫ Lā B) ≅ (Lā₃ B ≫ Lā₁ B) ≫ LUU).hom =
      Uā ◁ ((assocInvNat (𝟙 I) (lunit I) (𝟙 I)).hom ≫
          Lā₂ B ◁ ((tensorFun B).map₂ (muDot.inv ×ₘ 𝟙 (𝟙 I)) ≫ (tensorRightComp (Lā B) RU I).inv)) ≫
        Uā ◁ (α_ (Lā₂ B) āU RUU).inv ≫ (α_ Uā (Lā₂ B ≫ āU) RUU).inv ≫ (pentRev I I I I).hom ▷ RUU ≫
        (Lā₃ B ≫ Lā₁ B) ◁ (tensorFun B).map₂ (unitorsAgreeStep₂.inv ×ₘ 𝟙 (𝟙 I)) := by
  simp only [routeB', τS, σπ', Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [tensorRightIso₁₁_refUL_refAInvLU_hom]
  calc _ = Uā ◁ ((assocInvNat (𝟙 I) (lunit I) (𝟙 I)).hom ≫
            Lā₂ B ◁ ((tensorFun B).map₂ (muDot.inv ×ₘ 𝟙 (𝟙 I)) ≫ (tensorRightComp (Lā B) RU I).inv)) ≫
          Uā ◁ (α_ (Lā₂ B) āU RUU).inv ≫ (α_ Uā (Lā₂ B ≫ āU) RUU).inv ≫
          ((Uā ≫ Lā₂ B ≫ āU) ◁ (tensorFun B).map₂ (unitorsAgreeStep₂.inv ×ₘ 𝟙 (𝟙 I)) ≫ (pentRev I I I I).hom ▷ LUU) := by
        bicategory
    _ = _ := by
        rw [whisker_exchange]

/-- `refLU = θ₂ ≪≫ μ_{I,I} ≪≫ refAUL` (BL's `refLU_trans_refAUL_symm_hom`). Differs from BL's `refLU_hom_eq` (landed in
Shuffle22LoopAHatLUU), which spells `refLU` through `leftTwoUnitor`, `θ₁⁻¹`, `U ⊗ υ` and `ρ⁻¹`; this one goes through `θ₂` and `μ`. -/
theorem refLU_hom_eq_step₂_middle :
    (refLU : LU ≅ runit (I ⊗ I)).hom = unitorsAgreeStep₂.hom ≫ (middleTwoUnitor I I).hom ≫ refAUL.hom := by
  have h := refLU_trans_refAUL_symm_hom (B := B)
  simp only [Iso.trans_hom, Iso.symm_hom] at h
  rw [Iso.comp_inv_eq] at h
  rw [h, Category.assoc]

/-! ### (U3) at `(I,I,I)` as a modification along `a⊗U` and `a`, and its vertical mate -/

local notation "URU" => ((𝟙 I ⊗ₘ runit I) ⊗ₘ 𝟙 I)
local notation "aU" => (La B ⊗ₘ 𝟙 I)
local notation "Ua" => (𝟙 I ⊗ₘ La B)
local notation "U₂L" => (𝟙 (I ⊗ I) ⊗ₘ lunit I)

/-- `κ_L : (U_{I⊗I} ⊗ L_I) ⊙ a ≅ a₃ ⊙ (U⊗(U⊗L_I))` — the unit constraint `tensorIdLeft` then the naturality of `a` at `(U,U,L_I)`
(the tail of BU's `σ₁Lrest`). -/
def kappaL : (U₂L ≫ La B) ≅ La₃ B ≫ UUL :=
  whiskerRightIso (tensorIdLeft I I (lunit I)).symm (La B) ≪≫ assocNat (𝟙 I) (𝟙 I) (lunit I)

/-- **(U3) at `(I,I,I)` as a modification** along `a⊗U` (left) and `a` (right): between the structural square
`(a⊗U) ⊙ (((U⊗R_I)⊗U) ⊙ a) ≅ ((a⊗U) ⊙ ((U⊗R_I)⊗U)) ⊙ a` and the square `compNat π κ_L⁻¹`, with components
`θ = assocNat (U,R_I,U) ; a₂ ◁ (U ⊗ μ_{I,I})` and `θ' = (ρ_{I,I} ⊗ U)⁻¹ ; μ_{I⊗I,I}` (BL's `unit_XYIW_III_routes`). -/
theorem unit_XYIW_III_isModif :
    IsModif (α_ aU URU (La B)).symm (compNat (pentagonator I I I I) kappaL.symm)
      ((assocNat (𝟙 I) (runit I) (𝟙 I)).hom ≫ La₂ B ◁ (tensorLeftIso₁₂ I (middleTwoUnitor I I)).hom ≫
        (α_ (La₂ B) Ua UUL).inv)
      ((tensorRightIso₁₂ (rightTwoUnitor I I) I).inv ≫ (middleTwoUnitor (I ⊗ I) I).hom) := by
  unfold IsModif
  have h := unit_XYIW_III_routes (B := B)
  simp only [σ₁Lrest, σπ, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at h
  rw [compNat_hom]
  simp only [Iso.symm_hom, Iso.symm_inv, kappaL, Iso.trans_inv, whiskerRightIso_inv]
  rw [← cancel_mono ((α_ (La₁ B) U₂L (La B)).hom ≫ La₁ B ◁ ((tensorIdLeft I I (lunit I)).inv ▷ La B ≫
    (assocNat (𝟙 I) (𝟙 I) (lunit I)).hom) ≫ (α_ (La₁ B) (La₃ B) UUL).inv)]
  simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc (La₁ B) ((tensorIdLeft I I (lunit I)).hom ▷ La B), hom_inv_whiskerRight, whiskerLeft_id,
    Category.id_comp, whiskerLeft_inv_hom_assoc]
  simp only [whiskerLeft_comp, Category.assoc] at h
  simp only [Iso.hom_inv_id, Category.comp_id]
  exact h.symm

/-- **The vertical mate of (U3) at `(I,I,I)` along `a⊗U ⊣ a•⊗U` and `a ⊣ a•`** (`IsModif.vmate`). -/
theorem unit_XYIW_III_isModif_vmate :
    IsModif (vmate (whiskerRightEquivCounit (assocCounit I I I) I) (assocUnit I I I) (α_ aU URU (La B)).symm)
      (vmate (whiskerRightEquivCounit (assocCounit I I I) I) (assocUnit I I I)
        (compNat (pentagonator I I I I) kappaL.symm))
      ((tensorRightIso₁₂ (rightTwoUnitor I I) I).inv ≫ (middleTwoUnitor (I ⊗ I) I).hom)
      ((assocNat (𝟙 I) (runit I) (𝟙 I)).hom ≫ La₂ B ◁ (tensorLeftIso₁₂ I (middleTwoUnitor I I)).hom ≫
        (α_ (La₂ B) Ua UUL).inv) :=
  IsModif.vmate _ _ unit_XYIW_III_isModif

/-- The left triangle of `a₃ = a_{I,I,I⊗I}` in the `⊗≫` form `vmate_compNat` wants. -/
theorem triangle_a₃ :
    (assocUnit I I (I ⊗ I)).hom ▷ La₃ B ⊗≫ La₃ B ◁ (assocCounit I I (I ⊗ I)).hom =
      (λ_ (La₃ B)).hom ≫ (ρ_ (La₃ B)).inv :=
  left_triangle_comp_of_explicit _ _ (assocUnit_assocCounit_left I I (I ⊗ I))

/-- `κ_L⁻¹`'s vertical mate along `a₃` and `a` is `(assocInvNat (U,U,L_I) ≪≫ a•₃ ◁ tensorIdLeft)⁻¹` (the `a•`-letter of BU's `σ₂L`). -/
theorem kappaL_symm_eq_vmate :
    (assocInvNat (𝟙 I) (𝟙 I) (lunit I) ≪≫ whiskerLeftIso (Lā₃ B) (tensorIdLeft I I (lunit I))).symm =
      vmate (assocCounit I I (I ⊗ I)) (assocUnit I I I) kappaL.symm := by
  have e : kappaL.symm =
      (assocNat (𝟙 I) (𝟙 I) (lunit I)).symm ≪≫ whiskerRightIso (tensorIdLeft I I (lunit I)) (La B) := by
    ext
    simp [kappaL]
  rw [e, vmate_trans_whiskerRightIso, ← assocInvNat_symm_eq_vmate_weak, Iso.trans_symm]
  rfl

/-- `pentRev` is the full reversal of `π` (by definition), behind an associator. -/
theorem pentRev_III_eq :
    pentRev I I I I =
      (α_ Uā (Lā₂ B) āU).symm ≪≫
        fullMate (compCounit₂ (whiskerRightEquivCounit (assocCounit I I I) I)
            (compCounit₂ (assocCounit I (I ⊗ I) I) (whiskerLeftEquivCounit I (assocCounit I I I))))
          (compUnit₂ (assocUnit (I ⊗ I) I I) (assocUnit I I (I ⊗ I))) (pentagonator I I I I) := rfl

/-- The left triangle of `a₁ = a_{I⊗I,I,I}` in the `⊗≫` form. -/
theorem triangle_a₁ :
    (assocUnit (I ⊗ I) I I).hom ▷ La₁ B ⊗≫ La₁ B ◁ (assocCounit (I ⊗ I) I I).hom =
      (λ_ (La₁ B)).hom ≫ (ρ_ (La₁ B)).inv :=
  left_triangle_comp_of_explicit _ _ (assocUnit_assocCounit_left (I ⊗ I) I I)

/-- **The full reversal against the partial mate**: `pentRev⁻¹` pasted with the mate of `π` along `a⊗U` and `a₃` is a
modification to the identity square, with the counits of `a₁` and of `a₂ ⊙ (U⊗a)` as components (`IsModif.fullMate_vmate_counit`). -/
theorem pentRev_vmate_isModif :
    IsModif
      (compNat (fullMate (compCounit₂ (whiskerRightEquivCounit (assocCounit I I I) I)
            (compCounit₂ (assocCounit I (I ⊗ I) I) (whiskerLeftEquivCounit I (assocCounit I I I))))
          (compUnit₂ (assocUnit (I ⊗ I) I I) (assocUnit I I (I ⊗ I))) (pentagonator I I I I)).symm
        (vmate (whiskerRightEquivCounit (assocCounit I I I) I) (assocUnit I I (I ⊗ I)) (pentagonator I I I I)))
      (idNat (Lā₃ B)) (assocCounit (I ⊗ I) I I).hom
      (compCounit₂ (assocCounit I (I ⊗ I) I) (whiskerLeftEquivCounit I (assocCounit I I I))).hom :=
  IsModif.fullMate_vmate_counit _ _ _ _ _ triangle_a₁ _


/-- (V2) `varTgtFirst` preserves the modification axiom (generic over a bicategory; the twin of `SlotUnitForms/Modif.lean`'s
`IsModif.varTgtFirst`, whose module is quasistrict-bound). -/
theorem isModif_varTgtFirst_dc {C : Type*} [Bicategory C] {X X₁ Y Y₁ W W₁ : C} {xf : X ⟶ X₁} {yf : Y ⟶ Y₁}
    {wf : W ⟶ W₁} {e : X ⟶ Y} {e₁ : X₁ ⟶ Y₁} {e' : Y ⟶ X} {e₁' : Y₁ ⟶ X₁}
    {ε : e' ≫ e ≅ 𝟙 Y} {ε₁ : e₁' ≫ e₁ ≅ 𝟙 Y₁} {eN : xf ≫ e₁ ≅ e ≫ yf}
    {e'N : yf ≫ e₁' ≅ e' ≫ xf} (hε : IsModif (compNat e'N eN) (idNat yf) ε₁.hom ε.hom)
    {F : X ⟶ W} {F₁ : X₁ ⟶ W₁} {G' : Y ⟶ W} {G'₁ : Y₁ ⟶ W₁} {θ : F ≅ e ≫ G'} {θ₁ : F₁ ≅ e₁ ≫ G'₁}
    {nF : xf ≫ F₁ ≅ F ≫ wf} {nG : yf ≫ G'₁ ≅ G' ≫ wf} (hθ : IsModif nF (compNat eN nG) θ₁.hom θ.hom) :
    IsModif (compNat e'N nF) nG (varTgtFirst ε₁ θ₁).hom (varTgtFirst ε θ).hom := by
  unfold varTgtFirst
  exact (hθ.whiskerLeft e'N).comp ((IsModif.associator_inv e'N eN nG).comp
    ((hε.whiskerRight nG).comp (IsModif.leftUnitor nG)))

/-- The vertical mate of (U3), with `vmate (compNat π κ_L⁻¹)` split into the mates of the two squares (`vmate_compNat`). -/
theorem unit_XYIW_III_isModif_vmate' :
    IsModif (vmate (whiskerRightEquivCounit (assocCounit I I I) I) (assocUnit I I I) (α_ aU URU (La B)).symm)
      (compNat (vmate (whiskerRightEquivCounit (assocCounit I I I) I) (assocUnit I I (I ⊗ I)) (pentagonator I I I I))
        (vmate (assocCounit I I (I ⊗ I)) (assocUnit I I I) kappaL.symm))
      ((tensorRightIso₁₂ (rightTwoUnitor I I) I).symm ≪≫ middleTwoUnitor (I ⊗ I) I).hom
      (assocNat (𝟙 I) (runit I) (𝟙 I) ≪≫ whiskerLeftIso (La₂ B) (tensorLeftIso₁₂ I (middleTwoUnitor I I)) ≪≫
        (α_ (La₂ B) Ua UUL).symm).hom := by
  have h := unit_XYIW_III_isModif_vmate (B := B)
  rw [vmate_compNat _ _ _ _ triangle_a₃] at h
  exact h

/-- **(U3•) at `(I,I,I)` as a modification**: the `a•`-side squares — `pentRev⁻¹` (read backwards) pasted with the mate of the
structural square along `a⊗U`, against `(assocInvNat (U,U,L_I) ≪≫ a•₃ ◁ tensorIdLeft)⁻¹` — with the components `θ'•`, `θ•`:
the mates of (U3)'s components along `a₁` and along `a₂ ⊙ (U⊗a)`. -/
theorem core_isModif :
    IsModif
      (compNat (fullMate (compCounit₂ (whiskerRightEquivCounit (assocCounit I I I) I)
            (compCounit₂ (assocCounit I (I ⊗ I) I) (whiskerLeftEquivCounit I (assocCounit I I I))))
          (compUnit₂ (assocUnit (I ⊗ I) I I) (assocUnit I I (I ⊗ I))) (pentagonator I I I I)).symm
        (vmate (whiskerRightEquivCounit (assocCounit I I I) I) (assocUnit I I I) (α_ aU URU (La B)).symm))
      (assocInvNat (𝟙 I) (𝟙 I) (lunit I) ≪≫ whiskerLeftIso (Lā₃ B) (tensorIdLeft I I (lunit I))).symm
      (varTgtFirst (assocCounit (I ⊗ I) I I)
        ((tensorRightIso₁₂ (rightTwoUnitor I I) I).symm ≪≫ middleTwoUnitor (I ⊗ I) I)).hom
      (varTgtFirst (compCounit₂ (assocCounit I (I ⊗ I) I) (whiskerLeftEquivCounit I (assocCounit I I I)))
        (assocNat (𝟙 I) (runit I) (𝟙 I) ≪≫ whiskerLeftIso (La₂ B) (tensorLeftIso₁₂ I (middleTwoUnitor I I)) ≪≫
          (α_ (La₂ B) Ua UUL).symm)).hom := by
  rw [kappaL_symm_eq_vmate]
  exact isModif_varTgtFirst_dc pentRev_vmate_isModif unit_XYIW_III_isModif_vmate'

/-- `θ'• := varTgtFirst ε^a_{I⊗I,I,I} ((ρ_{I,I} ⊗ U)⁻¹ ≪≫ μ_{I⊗I,I})`: the mate along `a₁` of (U3)'s component `θ'`. -/
def thetaDot' : Lā₁ B ≫ (aU ≫ URU) ≅ U₂L :=
  varTgtFirst (assocCounit (I ⊗ I) I I) ((tensorRightIso₁₂ (rightTwoUnitor I I) I).symm ≪≫ middleTwoUnitor (I ⊗ I) I)

/-- `θ• := varTgtFirst ε_{a₂ ⊙ (U⊗a)} (assocNat (U,R_I,U) ≪≫ a₂ ◁ (U ⊗ μ_{I,I}) ≪≫ α⁻¹)`: the mate along `a₂ ⊙ (U⊗a)` of (U3)'s
component `θ`. -/
def thetaDot : (Uā ≫ Lā₂ B) ≫ (URU ≫ La B) ≅ UUL :=
  varTgtFirst (compCounit₂ (assocCounit I (I ⊗ I) I) (whiskerLeftEquivCounit I (assocCounit I I I)))
    (assocNat (𝟙 I) (runit I) (𝟙 I) ≪≫ whiskerLeftIso (La₂ B) (tensorLeftIso₁₂ I (middleTwoUnitor I I)) ≪≫
      (α_ (La₂ B) Ua UUL).symm)

/-- `pentRev'`: the full reversal of `π` (so that `pentRev = α⁻¹ ≪≫ pentRev'`). -/
def pentRev' : (Uā ≫ Lā₂ B) ≫ āU ≅ Lā₃ B ≫ Lā₁ B :=
  fullMate (compCounit₂ (whiskerRightEquivCounit (assocCounit I I I) I)
      (compCounit₂ (assocCounit I (I ⊗ I) I) (whiskerLeftEquivCounit I (assocCounit I I I))))
    (compUnit₂ (assocUnit (I ⊗ I) I I) (assocUnit I I (I ⊗ I))) (pentagonator I I I I)

/-- The structural square `(a⊗U) ⊙ (((U⊗R_I)⊗U) ⊙ a) ≅ ((a⊗U) ⊙ ((U⊗R_I)⊗U)) ⊙ a` mated along `a⊗U` and `a`. -/
def vmateAssoc : āU ≫ (aU ≫ URU) ≅ (URU ≫ La B) ≫ Lā B :=
  vmate (whiskerRightEquivCounit (assocCounit I I I) I) (assocUnit I I I) (α_ aU URU (La B)).symm

/-- `core_isModif` read as an equation of isos, inverted: BU's `σ₂L`-core equals the `π•`-side. -/
theorem core_inv_eq :
    (assocInvNat (𝟙 I) (𝟙 I) (lunit I) ≪≫ whiskerLeftIso (Lā₃ B) (tensorIdLeft I I (lunit I))).hom ≫
        Lā₃ B ◁ thetaDot'.inv =
      thetaDot.inv ▷ Lā B ≫ (compNat pentRev'.symm vmateAssoc).inv := by
  have h := core_isModif (B := B)
  unfold IsModif at h
  have hIso : whiskerLeftIso (Lā₃ B) thetaDot' ≪≫
      (assocInvNat (𝟙 I) (𝟙 I) (lunit I) ≪≫ whiskerLeftIso (Lā₃ B) (tensorIdLeft I I (lunit I))).symm =
        compNat pentRev'.symm vmateAssoc ≪≫ whiskerRightIso thetaDot (Lā B) := Iso.ext h
  have h2 := congrArg (fun e : (Lā₃ B ≫ (Lā₁ B ≫ (aU ≫ URU)) ≅ UUL ≫ Lā B) => e.inv) hIso
  simpa using h2

/-- BU's `σ₂L` through `θ'•`: `assocInvNat (U,U,L_I)`, `a•₃ ◁ tensorIdLeft`, `a•₃ ◁ θ'•⁻¹`, then the tail conversion
`(ρ_{I,I} ⊗ U)⁻¹ ; (refLU ⊗ U)⁻¹ : (a⊗U) ⊙ ((U⊗R_I)⊗U) ⟶ (L_I⊗U)⊗U` on the last letter. -/
theorem σ₂L_hom_eq :
    σ₂L.hom =
      (assocInvNat (𝟙 I) (𝟙 I) (lunit I) ≪≫ whiskerLeftIso (Lā₃ B) (tensorIdLeft I I (lunit I))).hom ≫
        Lā₃ B ◁ thetaDot'.inv ≫
        Lā₃ B ◁ Lā₁ B ◁ ((tensorRightIso₁₂ (rightTwoUnitor I I) I).inv ≫ (tensorRightIso₁₁ refLU I).inv) ≫
        (α_ (Lā₃ B) (Lā₁ B) LUU).inv := by
  have hc : ∀ {Z : I ⊗ (I ⊗ (I ⊗ I)) ⟶ (I ⊗ I) ⊗ I} (k : Lā₃ B ≫ Lā₁ B ≫ (runit (I ⊗ I) ⊗ₘ 𝟙 I) ⟶ Z),
      Lā₃ B ◁ Lā₁ B ◁ (tensorRightIso₁₂ (rightTwoUnitor I I) I).hom ≫
        Lā₃ B ◁ Lā₁ B ◁ (tensorRightIso₁₂ (rightTwoUnitor I I) I).inv ≫ k = k := by
    intro Z k
    rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, whiskerLeft_id, Category.id_comp]
  simp only [σ₂L, unitTensorLunitMate, thetaDot', varTgtFirst, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeft_comp, Category.assoc]
  rw [hc]

omit [BraidedMonoidalBicategoryWeak B] in
/-- The inverse of a pasted square, written out. -/
theorem compNat_inv_dc {P Q R S T U : B} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T} {y₁ : T ⟶ R}
    {t₂ : T ⟶ U} {y : U ⟶ S} (n₁ : x ≫ s₁ ≅ t₁ ≫ y₁) (n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y) :
    (compNat n₁ n₂).inv =
      (α_ t₁ t₂ y).hom ≫ t₁ ◁ n₂.inv ≫ (α_ t₁ y₁ s₂).inv ≫ n₁.inv ▷ s₂ ≫ (α_ x s₁ s₂).hom := by
  simp [compNat]

/-! ### Towards (E2): the slot lift of a mate, and the cancellation of two mates along one counit -/

/-- A pseudofunctor carries `varTgtFirst ε θ` to the mate of the images, up to the composition constraint (the twin of
`SlotUnitForms/UnitLayer.map₂Iso_varTgtFirst`, whose module is quasistrict-bound; same generic proof). -/
theorem map₂_varTgtFirst_hom_dc {C : Type*} {D : Type*} [Bicategory C] [Bicategory D] (F : C ⥤ᵖ D) {P Q W : C}
    {e : P ⟶ Q} {e' : Q ⟶ P} (ε : e' ≫ e ≅ 𝟙 Q) {F₀ : P ⟶ W} {G' : Q ⟶ W} (θ : F₀ ≅ e ≫ G') :
    F.map₂ (varTgtFirst ε θ).hom =
      (F.mapComp e' F₀).hom ≫
        (varTgtFirst ((F.mapComp e' e).symm ≪≫ F.map₂Iso ε ≪≫ F.mapId Q) (F.map₂Iso θ ≪≫ F.mapComp e G')).hom := by
  simp only [varTgtFirst, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left,
    Cattrace.Pseudofunctor.map₂_associator_inv, Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_left_unitor,
    Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp, comp_whiskerRight]

/-- `(tensorLeft X).map₂Iso e = tensorLeftIso₁₁ X e` (both are `⊗` applied to `(𝟙, e)`). -/
theorem tensorLeft_map₂Iso_eq_dc (X : B) {Y Z : B} {s t : Y ⟶ Z} (e : s ≅ t) :
    (tensorLeft X).map₂Iso e = tensorLeftIso₁₁ X e := Iso.ext rfl

/-- **The slot lift of `μ•`**: `⊗(U, a• ⊙ (R_I⊗U)) ≫ (U ⊗ μ•)` is the mate of `U ⊗ μ_{I,I}` (as `tensorLeftIso₁₂`) along the whiskered
counit `whiskerLeftEquivCounit I ε^a` (`map₂Iso_varTgtFirst_dc` at `tensorLeft I`). -/
theorem muDot_slot_hom :
    (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ muDot.hom) =
      (tensorLeftComp I (Lā B) RU).inv ≫
        (varTgtFirst (whiskerLeftEquivCounit I (assocCounit I I I)) (tensorLeftIso₁₂ I (middleTwoUnitor I I))).hom := by
  have h := map₂_varTgtFirst_hom_dc (tensorLeft I) (assocCounit I I I) (middleTwoUnitor I I)
  simp only [tensorLeft_map₂, tensorLeft_mapComp_eq, tensorLeft_mapId, tensorLeft_map₂Iso_eq_dc, Iso.symm_hom] at h
  unfold muDot
  erw [h]
  rfl

/-- Two mates along one counit cancel to the whiskered comparison of their sources. -/
theorem varTgtFirst_hom_varTgtFirst_inv {C : Type*} [Bicategory C] {X Y W : C} {e : X ⟶ Y} {e' : Y ⟶ X}
    (ε : e' ≫ e ≅ 𝟙 Y) {F₁ F₂ : X ⟶ W} {G' : Y ⟶ W} (θ₁ : F₁ ≅ e ≫ G') (θ₂ : F₂ ≅ e ≫ G') :
    (varTgtFirst ε θ₁).hom ≫ (varTgtFirst ε θ₂).inv = e' ◁ (θ₁.hom ≫ θ₂.inv) := by
  simp only [varTgtFirst, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc,
    Iso.inv_hom_id_assoc, whiskerLeft_comp]

/-- `θ•` split along its two counits (`varTgtFirst_compCounit₂`): first along `a₂`, then along `U⊗a`. -/
theorem thetaDot_eq :
    thetaDot = α_ Uā (Lā₂ B) (URU ≫ La B) ≪≫ varTgtFirst (whiskerLeftEquivCounit I (assocCounit I I I)) (varTgtFirst (assocCounit I (I ⊗ I) I) ((assocNat (𝟙 I) (runit I) (𝟙 I) ≪≫ whiskerLeftIso (La₂ B) (tensorLeftIso₁₂ I (middleTwoUnitor I I)) ≪≫ (α_ (La₂ B) Ua UUL).symm) ≪≫ α_ (La₂ B) Ua UUL)) := by
  unfold thetaDot
  rw [varTgtFirst_compCounit₂]

/-- The inner identity of (E2), with `U⊗a•` stripped: BU's head cells after the conversion, against the `π•`-route's head. -/
local notation "ULU" => ((𝟙 I ⊗ₘ lunit I) ⊗ₘ 𝟙 I)
/-- `U ⊗ υ : U⊗L_I ⟶ U⊗R_I`. -/
def Uυ : UL ⟶ (𝟙 I ⊗ₘ runit I) := (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ unitorsAgree)

/-- `(U ⊗ υ) ⊗ U : (U⊗L_I)⊗U ⟶ (U⊗R_I)⊗U`. -/
def ULvU : ULU ⟶ URU := (tensorFun B).map₂ (Uυ ×ₘ 𝟙 (𝟙 I))

/-- `(varTgtFirst ε θ)⁻¹` spelled out. -/
theorem varTgtFirst_inv_dc {C : Type*} [Bicategory C] {X Y W : C} {e : X ⟶ Y} {e' : Y ⟶ X}
    (ε : e' ≫ e ≅ 𝟙 Y) {F : X ⟶ W} {G : Y ⟶ W} (θ : F ≅ e ≫ G) :
    (varTgtFirst ε θ).inv = (λ_ G).inv ≫ ε.inv ▷ G ≫ (α_ e' e G).hom ≫ e' ◁ θ.inv := by
  simp only [varTgtFirst, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]

/-- Naturality of `(varTgtFirst ε −)⁻¹`: a 2-cell `φ` on the target side passes through as `e' ◁ ψ` on the source side
when `ψ ≫ θ₂ = θ₁ ≫ e ◁ φ`. -/
theorem varTgtFirst_inv_natural_dc {C : Type*} [Bicategory C] {X Y W : C} {e : X ⟶ Y} {e' : Y ⟶ X}
    (ε : e' ≫ e ≅ 𝟙 Y) {F₁ F₂ : X ⟶ W} {G₁ G₂ : Y ⟶ W} (θ₁ : F₁ ≅ e ≫ G₁) (θ₂ : F₂ ≅ e ≫ G₂)
    (φ : G₁ ⟶ G₂) (ψ : F₁ ⟶ F₂) (h : ψ ≫ θ₂.hom = θ₁.hom ≫ e ◁ φ) :
    φ ≫ (varTgtFirst ε θ₂).inv = (varTgtFirst ε θ₁).inv ≫ e' ◁ ψ := by
  have h' : e ◁ φ ≫ θ₂.inv = θ₁.inv ≫ ψ := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [varTgtFirst_inv_dc, varTgtFirst_inv_dc]
  simp only [Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, reassoc_of% (whisker_exchange ε.inv φ),
    reassoc_of% (associator_naturality_right e' e φ), ← whiskerLeft_comp, ← whiskerLeft_comp, h']

/-- A 2-cell `Z ▷ y ▷ y'` passes through the unit tail `α ≫ _ ◁ η⁻¹ ≫ ρ` of a vertical mate. -/
theorem unitTail_natural_dc {C : Type*} [Bicategory C] {P S R : C} {y : S ⟶ R} {y' : R ⟶ S} (η : 𝟙 S ≅ y ≫ y')
    {W W' : P ⟶ S} (Z : W ⟶ W') :
    (Z ▷ y) ▷ y' ≫ (α_ W' y y').hom ≫ W' ◁ η.inv ≫ (ρ_ W').hom =
      (α_ W y y').hom ≫ W ◁ η.inv ≫ (ρ_ W).hom ≫ Z := by
  rw [associator_naturality_left_assoc, ← reassoc_of% (whisker_exchange Z η.inv), rightUnitor_naturality]

theorem tensorRight_map₂Iso_eq_dc {Y Z : B} {s t : Y ⟶ Z} (e : s ≅ t) :
    (tensorRight I).map₂Iso e = tensorRightIso₁₁ e I := Iso.ext rfl

/-- `(μ•)⁻¹ ⊗ U`, followed by the tensorator, is the inverse of the `a⊗U`-mate of `μ_{I,I} ⊗ U`. -/
theorem muDot_inv_slot :
    (tensorFun B).map₂ (muDot.inv ×ₘ 𝟙 (𝟙 I)) ≫ (tensorRightComp (Lā B) RU I).inv =
      (varTgtFirst (whiskerRightEquivCounit (assocCounit I I I) I) (tensorRightIso₁₂ (middleTwoUnitor I I) I)).inv := by
  have hh : (tensorFun B).map₂ (muDot.hom ×ₘ 𝟙 (𝟙 I)) = (tensorRightComp (Lā B) RU I).inv ≫
      (varTgtFirst (whiskerRightEquivCounit (assocCounit I I I) I) (tensorRightIso₁₂ (middleTwoUnitor I I) I)).hom := by
    have h := map₂_varTgtFirst_hom_dc (tensorRight I) (assocCounit I I I) (middleTwoUnitor I I)
    simp only [tensorRight_map₂, tensorRight_mapComp_eq, tensorRight_mapId, tensorRight_map₂Iso_eq_dc, Iso.symm_hom] at h
    unfold muDot
    erw [h]
    rfl
  have h' : tensorRightIso₁₁ muDot I = (tensorRightComp (Lā B) RU I).symm ≪≫
      varTgtFirst (whiskerRightEquivCounit (assocCounit I I I) I) (tensorRightIso₁₂ (middleTwoUnitor I I) I) := Iso.ext hh
  rw [show (tensorFun B).map₂ (muDot.inv ×ₘ 𝟙 (𝟙 I)) = (tensorRightIso₁₁ muDot I).inv from rfl, h', Iso.trans_inv,
    Iso.symm_inv, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The `(−)⊗U`-lift of `θ₂⁻¹ ≫ refLU ≫ ρ_{I,I} = μ_{I,I} ≫ a ◁ (U ⊗ υ)` (`refLU = θ₂ ≪≫ μ ≪≫ refAUL`, `refAUL = a ◁ (U⊗υ) ≪≫ ρ⁻¹`). -/
theorem slot_square_dc :
    (tensorFun B).map₂ (unitorsAgreeStep₂.inv ×ₘ 𝟙 (𝟙 I)) ≫ (tensorRightIso₁₁ refLU I ≪≫ tensorRightIso₁₂ (rightTwoUnitor I I) I).hom =
      (tensorRightIso₁₂ (middleTwoUnitor I I) I).hom ≫ aU ◁ ULvU := by
  have hw := tensorRight_map₂_whiskerLeft_weak (La B) Uυ I
  have hw' : (tensorRightComp (La B) UL I).inv ≫ aU ◁ ULvU =
      (tensorFun B).map₂ ((La B ◁ Uυ) ×ₘ 𝟙 (𝟙 I)) ≫ (tensorRightComp (La B) (𝟙 I ⊗ₘ runit I) I).inv := by
    rw [hw]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rfl
  have hbase : unitorsAgreeStep₂.inv ≫ refLU.hom ≫ (rightTwoUnitor I I).hom = (middleTwoUnitor I I).hom ≫ La B ◁ Uυ := by
    rw [refLU_hom_eq_step₂_middle]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    unfold refAUL assocTensorLunit
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  simp only [tensorRightIso₁₂, tensorRightIso₁₁, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, Category.assoc]
  rw [hw']
  -- merge the `⊗`-lifted 2-cells into one `map₂` of a composite of pairs, and compare the pairs componentwise
  simp only [← PrelaxFunctor.map₂_comp, ← Category.assoc]
  congr 2
  simp only [Category.assoc]
  refine Prod.ext ?_ ?_
  · exact hbase
  · show 𝟙 (𝟙 I) ≫ 𝟙 (𝟙 I) ≫ 𝟙 (𝟙 I) = 𝟙 (𝟙 I) ≫ 𝟙 (𝟙 I)
    simp

/-- **The pure `(−)⊗U` slot identity (H7)**: `U⊗υ ⊗ U` into the `a⊗U`-mate of `refLU⊗U ≪≫ ρ⊗U` equals the `a⊗U`-mate of
`μ⊗U` into `θ₂⁻¹⊗U`. -/
theorem slot_tail_dc :
    ULvU ≫ (λ_ URU).inv ≫ (whiskerRightEquivCounit (assocCounit I I I) I).inv ▷ URU ≫ (α_ āU aU URU).hom ≫
        āU ◁ ((tensorRightIso₁₂ (rightTwoUnitor I I) I).inv ≫ (tensorRightIso₁₁ refLU I).inv) =
      (tensorFun B).map₂ (muDot.inv ×ₘ 𝟙 (𝟙 I)) ≫ (tensorRightComp (Lā B) RU I).inv ≫
        āU ◁ (tensorFun B).map₂ (unitorsAgreeStep₂.inv ×ₘ 𝟙 (𝟙 I)) := by
  have hL : (λ_ URU).inv ≫ (whiskerRightEquivCounit (assocCounit I I I) I).inv ▷ URU ≫ (α_ āU aU URU).hom ≫
      āU ◁ ((tensorRightIso₁₂ (rightTwoUnitor I I) I).inv ≫ (tensorRightIso₁₁ refLU I).inv) =
      (varTgtFirst (whiskerRightEquivCounit (assocCounit I I I) I)
        (tensorRightIso₁₁ refLU I ≪≫ tensorRightIso₁₂ (rightTwoUnitor I I) I)).inv := by
    rw [varTgtFirst_inv_dc, Iso.trans_inv]
  have hR := reassoc_of% (muDot_inv_slot (B := B))
  rw [hL, hR]
  exact varTgtFirst_inv_natural_dc _ _ _ _ _ slot_square_dc

theorem tail_inner_eq :
    upsUU' ▷ Lā B ≫ ((tensorLeftIso₁₂ I (middleTwoUnitor I I)).hom ≫ (varTgtFirst (assocCounit I (I ⊗ I) I) ((assocNat (𝟙 I) (runit I) (𝟙 I) ≪≫ whiskerLeftIso (La₂ B) (tensorLeftIso₁₂ I (middleTwoUnitor I I)) ≪≫ (α_ (La₂ B) Ua UUL).symm) ≪≫ α_ (La₂ B) Ua UUL)).inv) ▷ Lā B ≫
        (α_ (Lā₂ B) (URU ≫ La B) (Lā B)).hom ≫ Lā₂ B ◁ vmateAssoc.inv ≫ (α_ (Lā₂ B) āU (aU ≫ URU)).inv ≫
        (Lā₂ B ≫ āU) ◁ ((tensorRightIso₁₂ (rightTwoUnitor I I) I).inv ≫ (tensorRightIso₁₁ refLU I).inv) =
      (assocInvNat (𝟙 I) (lunit I) (𝟙 I)).hom ≫
        Lā₂ B ◁ ((tensorFun B).map₂ (muDot.inv ×ₘ 𝟙 (𝟙 I)) ≫ (tensorRightComp (Lā B) RU I).inv) ≫
        (α_ (Lā₂ B) āU RUU).inv ≫ (Lā₂ B ≫ āU) ◁ (tensorFun B).map₂ (unitorsAgreeStep₂.inv ×ₘ 𝟙 (𝟙 I)) := by
  have h1 : (tensorLeftIso₁₂ I (middleTwoUnitor I I)).hom ≫ (varTgtFirst (assocCounit I (I ⊗ I) I) ((assocNat (𝟙 I) (runit I) (𝟙 I) ≪≫ whiskerLeftIso (La₂ B) (tensorLeftIso₁₂ I (middleTwoUnitor I I)) ≪≫ (α_ (La₂ B) Ua UUL).symm) ≪≫ α_ (La₂ B) Ua UUL)).inv =
      (varTgtFirst (assocCounit I (I ⊗ I) I) (assocNat (𝟙 I) (runit I) (𝟙 I))).inv := by
    have e := varTgtFirst_inv_natural_dc (assocCounit I (I ⊗ I) I) (assocNat (𝟙 I) (runit I) (𝟙 I))
      ((assocNat (𝟙 I) (runit I) (𝟙 I) ≪≫ whiskerLeftIso (La₂ B) (tensorLeftIso₁₂ I (middleTwoUnitor I I)) ≪≫ (α_ (La₂ B) Ua UUL).symm) ≪≫ α_ (La₂ B) Ua UUL)
      (tensorLeftIso₁₂ I (middleTwoUnitor I I)).hom (𝟙 _) (by simp)
    rw [whiskerLeft_id, Category.comp_id] at e
    exact e
  -- naturality of `a`'s pseudonaturality cell in the middle 1-cell, at `(𝟙 I, υ, 𝟙 I)`: the pseudonaturality of `assocEquiv`
  -- itself (KappaMirrorGenericCellsNatural's `assocNat_natural₂'` is not imported: its closure contains BlockInterchangeComp)
  have hnat : ULvU ▷ La B ≫ (assocNat (𝟙 I) (runit I) (𝟙 I)).hom = (assocNat (𝟙 I) (lunit I) (𝟙 I)).hom ≫ La₂ B ◁ upsUU' :=
    (assocEquiv B).hom.naturality_naturality (a := (I, I ⊗ I, I)) (b := (I, I, I))
      (f := 𝟙 I ×ₘ (lunit I ×ₘ 𝟙 I)) (g := 𝟙 I ×ₘ (runit I ×ₘ 𝟙 I)) (𝟙 (𝟙 I) ×ₘ (unitorsAgree ×ₘ 𝟙 (𝟙 I)))
  have h2 := varTgtFirst_inv_natural_dc (assocCounit I (I ⊗ I) I) (assocNat (𝟙 I) (lunit I) (𝟙 I))
    (assocNat (𝟙 I) (runit I) (𝟙 I)) upsUU' (ULvU ▷ La B) hnat
  have h2' := congrArg (fun z => z ▷ Lā B) h2
  simp only [comp_whiskerRight] at h2'
  rw [h1, reassoc_of% h2',
    show (assocInvNat (𝟙 I) (lunit I) (𝟙 I)).hom = (assocInvNat (𝟙 I) (lunit I) (𝟙 I)).symm.inv from rfl,
    assocInvNat_symm_eq_vmate_weak, vmate_inv, varTgtFirst_inv_dc]
  unfold vmateAssoc
  rw [vmate_inv]
  simp only [Iso.symm_hom, comp_whiskerRight, Category.assoc]
  congr 1
  congr 1
  congr 1
  congr 1
  calc _ = (α_ (Lā₂ B) (ULU ≫ La B) (Lā B)).hom ≫
        Lā₂ B ◁ (((ULvU ≫ (λ_ URU).inv ≫ (whiskerRightEquivCounit (assocCounit I I I) I).inv ▷ URU ≫ (α_ āU aU URU).hom) ▷ La B) ▷ Lā B ≫
          (α_ (āU ≫ (aU ≫ URU)) (La B) (Lā B)).hom ≫ (āU ≫ (aU ≫ URU)) ◁ (assocUnit I I I).inv ≫ (ρ_ (āU ≫ (aU ≫ URU))).hom ≫
          āU ◁ ((tensorRightIso₁₂ (rightTwoUnitor I I) I).inv ≫ (tensorRightIso₁₁ refLU I).inv)) ≫
        (α_ (Lā₂ B) āU LUU).inv := by
        bicategory
    _ = (α_ (Lā₂ B) (ULU ≫ La B) (Lā B)).hom ≫
        Lā₂ B ◁ ((α_ ULU (La B) (Lā B)).hom ≫ ULU ◁ (assocUnit I I I).inv ≫ (ρ_ ULU).hom ≫
          ULvU ≫ (λ_ URU).inv ≫ (whiskerRightEquivCounit (assocCounit I I I) I).inv ▷ URU ≫ (α_ āU aU URU).hom ≫
          āU ◁ ((tensorRightIso₁₂ (rightTwoUnitor I I) I).inv ≫ (tensorRightIso₁₁ refLU I).inv)) ≫
        (α_ (Lā₂ B) āU LUU).inv := by
        rw [reassoc_of% (unitTail_natural_dc (assocUnit I I I)
          (ULvU ≫ (λ_ URU).inv ≫ (whiskerRightEquivCounit (assocCounit I I I) I).inv ▷ URU ≫ (α_ āU aU URU).hom))]
    _ = _ := by
        rw [slot_tail_dc]
        bicategory

/-- **The remaining identity (E2)** as a proposition: after (U3•) and `pentRev` are used, BU's head (`U⊗(υ⊗U)`, the tensorator,
`U⊗μ•`) followed by `θ•⁻¹ ▷ a•`, the mate of the structural square along `a⊗U`/`a`, and the tail conversion `(ρ_{I,I}⊗U)⁻¹ ; (refLU⊗U)⁻¹`,
against the `π•`-route's head (`assocInvNat (U,L_I,U)`, `μ•⁻¹⊗U`, the inverse tensorator) followed by `θ₂⁻¹⊗U`, both read to the word
`(U⊗a•) ⊙ a•₂ ⊙ (a•⊗U) ⊙ ((L_I⊗U)⊗U)`. -/
abbrev TailEq : Prop :=

    Uā ◁ (upsUU' ▷ Lā B) ≫ (α_ Uā URU' (Lā B)).inv ≫
        ((tensorLeftComp I (Lā B) RU).hom ≫ (tensorLeftIso₁₁ I muDot).hom) ▷ Lā B ≫
        thetaDot.inv ▷ Lā B ≫ (α_ (Uā ≫ Lā₂ B) (URU ≫ La B) (Lā B)).hom ≫ (Uā ≫ Lā₂ B) ◁ vmateAssoc.inv ≫
        (α_ (Uā ≫ Lā₂ B) āU (aU ≫ URU)).inv ≫
        ((Uā ≫ Lā₂ B) ≫ āU) ◁ ((tensorRightIso₁₂ (rightTwoUnitor I I) I).inv ≫ (tensorRightIso₁₁ refLU I).inv) =
      Uā ◁ ((assocInvNat (𝟙 I) (lunit I) (𝟙 I)).hom ≫
          Lā₂ B ◁ ((tensorFun B).map₂ (muDot.inv ×ₘ 𝟙 (𝟙 I)) ≫ (tensorRightComp (Lā B) RU I).inv)) ≫
        Uā ◁ (α_ (Lā₂ B) āU RUU).inv ≫ (α_ Uā (Lā₂ B ≫ āU) RUU).inv ≫ (α_ Uā (Lā₂ B) āU).inv ▷ RUU ≫
        ((Uā ≫ Lā₂ B) ≫ āU) ◁ (tensorFun B).map₂ (unitorsAgreeStep₂.inv ×ₘ 𝟙 (𝟙 I))

/-- **(E2) holds** -- the `a•`-twin of BL's conversion bookkeeping (`tensorRightComp_refAUL_eq`, `hNat`). PROOF (`tail_inner_eq` carries steps (2)-(4)): (1) `⊗(U, a•⊙(R_I⊗U)) ≫ (U ⊗ μ•)`
is `varTgtFirst (whiskerLeftEquivCounit I ε^a) (tensorLeftIso₁₂ I μ_{I,I})` (the slot lift commutes with the mate: `tensorLeft_map₂_whiskerLeft_weak`,
`tensorLeft_map₂_whiskerRight_weak`, the definition of `whiskerLeftEquivCounit`); (2) `θ•⁻¹ = (varTgtFirst (compCounit₂ ε^a_{I,I⊗I,I} (whiskerLeftEquivCounit I ε^a)) θ)⁻¹`
splits along the two counits (`varTgtFirst_compCounit₂`), and its `U⊗a`-part cancels (1) (`varTgtFirst ε θ₁ ≪≫ (varTgtFirst ε θ₂)⁻¹ = e' ◁ (θ₁ ≪≫ θ₂⁻¹)`),
leaving `(U⊗a•) ◁ (a•₂-mate of (assocNat (U,R_I,U) ≪≫ α⁻¹)⁻¹)`; (3) the mate of the structural square (`vmate_inv`) contributes `(a•⊗U ⊙ a⊗U)`'s
counit inverted and `a ⊙ a•`'s unit inverted; the former cancels against `μ•⁻¹ ⊗ U` read through `tensorRight_map₂_whiskerLeft_weak`
(`μ• = varTgtFirst ε^a μ`), the latter against the unit inside `assocInvNat (U,L_I,U) = (vmate ε^a_{I,I⊗I,I} η^a (assocNat (U,L_I,U))⁻¹)⁻¹`
(`assocInvNat_symm_eq_vmate_weak`, `vmate_inv`); (4) what remains is `assocNat (U,R_I,U)` against `assocNat (U,L_I,U)` with `U⊗(υ⊗U)` in front and
`(ρ⊗U)⁻¹ ; (refLU⊗U)⁻¹ = (ρ⊗U)⁻¹ ; (ρ ⊗ U) ; ((a ◁ (U⊗υ⁻¹)) ⊗ U) ; (μ⁻¹ ⊗ U) ; (θ₂⁻¹ ⊗ U)` behind (`refLU_hom_eq_step₂_middle`, `refAUL = assocTensorLunit`): the ρ's
cancel, `assocNat_natural (𝟙) υ (𝟙)` moves `U⊗(υ⊗U)` through, the `μ`'s cancel, `θ₂⁻¹⊗U` is the `π•`-route's tail. No T1(I)/T3(I). -/
theorem tail_eq : TailEq (B := B) := by
  unfold TailEq
  have hp : (varTgtFirst (whiskerLeftEquivCounit I (assocCounit I I I)) (tensorLeftIso₁₂ I (middleTwoUnitor I I))).hom ▷ Lā B ≫
      (varTgtFirst (whiskerLeftEquivCounit I (assocCounit I I I)) (varTgtFirst (assocCounit I (I ⊗ I) I) ((assocNat (𝟙 I) (runit I) (𝟙 I) ≪≫ whiskerLeftIso (La₂ B) (tensorLeftIso₁₂ I (middleTwoUnitor I I)) ≪≫ (α_ (La₂ B) Ua UUL).symm) ≪≫ α_ (La₂ B) Ua UUL))).inv ▷ Lā B =
      (Uā ◁ ((tensorLeftIso₁₂ I (middleTwoUnitor I I)).hom ≫ (varTgtFirst (assocCounit I (I ⊗ I) I) ((assocNat (𝟙 I) (runit I) (𝟙 I) ≪≫ whiskerLeftIso (La₂ B) (tensorLeftIso₁₂ I (middleTwoUnitor I I)) ≪≫ (α_ (La₂ B) Ua UUL).symm) ≪≫ α_ (La₂ B) Ua UUL)).inv)) ▷ Lā B := by
    rw [← comp_whiskerRight, varTgtFirst_hom_varTgtFirst_inv]
  rw [show (tensorLeftIso₁₁ I muDot).hom = (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ muDot.hom) from rfl, muDot_slot_hom,
    Iso.hom_inv_id_assoc, thetaDot_eq, Iso.trans_inv, comp_whiskerRight]
  simp only [Category.assoc]
  rw [reassoc_of% hp]
  calc _ = Uā ◁ (upsUU' ▷ Lā B ≫ ((tensorLeftIso₁₂ I (middleTwoUnitor I I)).hom ≫ (varTgtFirst (assocCounit I (I ⊗ I) I) ((assocNat (𝟙 I) (runit I) (𝟙 I) ≪≫ whiskerLeftIso (La₂ B) (tensorLeftIso₁₂ I (middleTwoUnitor I I)) ≪≫ (α_ (La₂ B) Ua UUL).symm) ≪≫ α_ (La₂ B) Ua UUL)).inv) ▷ Lā B ≫
        (α_ (Lā₂ B) (URU ≫ La B) (Lā B)).hom ≫ Lā₂ B ◁ vmateAssoc.inv ≫ (α_ (Lā₂ B) āU (aU ≫ URU)).inv ≫
        (Lā₂ B ≫ āU) ◁ ((tensorRightIso₁₂ (rightTwoUnitor I I) I).inv ≫ (tensorRightIso₁₁ refLU I).inv)) ≫
        (α_ Uā (Lā₂ B ≫ āU) LUU).inv ≫ (α_ Uā (Lā₂ B) āU).inv ▷ LUU := by
        bicategory
    _ = Uā ◁ ((assocInvNat (𝟙 I) (lunit I) (𝟙 I)).hom ≫
          Lā₂ B ◁ ((tensorFun B).map₂ (muDot.inv ×ₘ 𝟙 (𝟙 I)) ≫ (tensorRightComp (Lā B) RU I).inv) ≫
          (α_ (Lā₂ B) āU RUU).inv ≫ (Lā₂ B ≫ āU) ◁ (tensorFun B).map₂ (unitorsAgreeStep₂.inv ×ₘ 𝟙 (𝟙 I))) ≫
        (α_ Uā (Lā₂ B ≫ āU) LUU).inv ≫ (α_ Uā (Lā₂ B) āU).inv ▷ LUU := by
        rw [tail_inner_eq]
    _ = _ := by bicategory

/-- **The core identity "(U3•) at `(I,I,I)`" in route form** (the `a•`-mirror of `unit_XYIW_III_routes`). -/
theorem core_routes_of (h : TailEq (B := B)) :
    Uā ◁ (upsUU' ▷ Lā B) ≫ ((α_ Uā URU' (Lā B)).inv ≫
        ((tensorLeftComp I (Lā B) RU).hom ≫ (tensorLeftIso₁₁ I muDot).hom) ▷ Lā B ≫ σ₂L.hom) =
      Uā ◁ ((assocInvNat (𝟙 I) (lunit I) (𝟙 I)).hom ≫
          Lā₂ B ◁ ((tensorFun B).map₂ (muDot.inv ×ₘ 𝟙 (𝟙 I)) ≫ (tensorRightComp (Lā B) RU I).inv)) ≫
        Uā ◁ (α_ (Lā₂ B) āU RUU).inv ≫ (α_ Uā (Lā₂ B ≫ āU) RUU).inv ≫ (pentRev I I I I).hom ▷ RUU ≫
        (Lā₃ B ≫ Lā₁ B) ◁ (tensorFun B).map₂ (unitorsAgreeStep₂.inv ×ₘ 𝟙 (𝟙 I)) := by
  have hp : (pentRev I I I I).hom = (α_ Uā (Lā₂ B) āU).inv ≫ pentRev'.hom := rfl
  rw [σ₂L_hom_eq, reassoc_of% core_inv_eq, compNat_inv_dc, hp]
  simp only [Iso.symm_inv, Category.assoc]
  calc _ = Uā ◁ (upsUU' ▷ Lā B) ≫ (α_ Uā URU' (Lā B)).inv ≫
        ((tensorLeftComp I (Lā B) RU).hom ≫ (tensorLeftIso₁₁ I muDot).hom) ▷ Lā B ≫
        thetaDot.inv ▷ Lā B ≫ (α_ (Uā ≫ Lā₂ B) (URU ≫ La B) (Lā B)).hom ≫ (Uā ≫ Lā₂ B) ◁ vmateAssoc.inv ≫
        (α_ (Uā ≫ Lā₂ B) āU (aU ≫ URU)).inv ≫
        (pentRev'.hom ▷ (aU ≫ URU) ≫
          (Lā₃ B ≫ Lā₁ B) ◁ ((tensorRightIso₁₂ (rightTwoUnitor I I) I).inv ≫ (tensorRightIso₁₁ refLU I).inv)) := by
        bicategory
    _ = Uā ◁ (upsUU' ▷ Lā B) ≫ (α_ Uā URU' (Lā B)).inv ≫
        ((tensorLeftComp I (Lā B) RU).hom ≫ (tensorLeftIso₁₁ I muDot).hom) ▷ Lā B ≫
        thetaDot.inv ▷ Lā B ≫ (α_ (Uā ≫ Lā₂ B) (URU ≫ La B) (Lā B)).hom ≫ (Uā ≫ Lā₂ B) ◁ vmateAssoc.inv ≫
        (α_ (Uā ≫ Lā₂ B) āU (aU ≫ URU)).inv ≫
        ((Uā ≫ Lā₂ B) ≫ āU) ◁ ((tensorRightIso₁₂ (rightTwoUnitor I I) I).inv ≫ (tensorRightIso₁₁ refLU I).inv) ≫
        pentRev'.hom ▷ LUU := by
        rw [← whisker_exchange]
    _ = Uā ◁ ((assocInvNat (𝟙 I) (lunit I) (𝟙 I)).hom ≫
          Lā₂ B ◁ ((tensorFun B).map₂ (muDot.inv ×ₘ 𝟙 (𝟙 I)) ≫ (tensorRightComp (Lā B) RU I).inv)) ≫
        Uā ◁ (α_ (Lā₂ B) āU RUU).inv ≫ (α_ Uā (Lā₂ B ≫ āU) RUU).inv ≫ (α_ Uā (Lā₂ B) āU).inv ▷ RUU ≫
        ((Uā ≫ Lā₂ B) ≫ āU) ◁ (tensorFun B).map₂ (unitorsAgreeStep₂.inv ×ₘ 𝟙 (𝟙 I)) ≫
        pentRev'.hom ▷ LUU := by
        rw [reassoc_of% h]
    _ = _ := by
        rw [whisker_exchange]
        bicategory

/-- **`routeA' = routeB'`**, conditionally on (E2). -/
theorem routeA'_eq_routeB'_of (h : TailEq (B := B)) :
    (routeA' : Uā ≫ (ULU' ≫ Lā B) ≅ (Lā₃ B ≫ Lā₁ B) ≫ LUU) = routeB' := by
  ext
  rw [routeA'_hom, routeB'_hom, core_routes_of h]

/-- **`â•_{(U,L_I,U)} = 0`, conditionally on (E2)** (fully proved): `routeA' = routeB'`, then `relClass_refl`. -/
theorem aHatInvULU_eq_zero_of (h : TailEq (B := B)) :
    (aHatInvULU : 𝟙 (I ⊗ (I ⊗ (I ⊗ I))) ≅ 𝟙 (I ⊗ (I ⊗ (I ⊗ I)))) = 0 := by
  unfold aHatInvULU
  rw [routeA'_eq_routeB'_of h, relClass_refl]
  rfl

/-- **`â•_{(U,L_I,U)} = 0`.** -/
theorem aHatInvULU_eq_zero : (aHatInvULU : 𝟙 (I ⊗ (I ⊗ (I ⊗ I))) ≅ 𝟙 (I ⊗ (I ⊗ (I ⊗ I)))) = 0 :=
  aHatInvULU_eq_zero_of tail_eq

end Cattrace.BraidedMonoidalBicategory.Shuffle22
