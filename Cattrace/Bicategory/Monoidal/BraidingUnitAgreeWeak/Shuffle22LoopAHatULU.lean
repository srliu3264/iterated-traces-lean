import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22UnitLettersTgtR
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.UnitorsAgreeStep2Lean
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps

/-!
# The loop `â_{(U,L_I,U)}` vanishes — region B3c, evaluation of the stock loops, part 1

DAG node `lem_braiding_unit_agree_weak_shuffle22_at_unit` (the lead's split of 2026-11-18 00:50Z; evaluation of 03:13Z). The loop
`aHatULU` (`Shuffle22UnitLettersTgtR`) is the class of the identity between BU's route `routeA` (tensorator, `refAUL ⊗ U`, `μ_{I⊗I,I}`,
`tensorIdLeft⁻¹`, `assocNat (U,U,L_I)`) and the π-route `routeB` (`assocNat (U,L_I,U)`, `U ⊗ (refLU ≪≫ refAUL⁻¹)`, the tensorator, `π`) at the
word `(a⊗U) ⊙ ((U⊗L_I)⊗U) ⊙ a`. **It is zero**, because `routeA = routeB`: this is the unit axiom **(U3) `unit_XYIW` at `(I,I,I)`**
(`Weak/Basic`), whose two sides are exactly the two routes read from the word `(a⊗U) ⊙ ((U⊗R_I)⊗U) ⊙ a` with `R_I` in the middle letter,
carried to `L_I` by the conversion `(U ⊗ υ) ⊗ U`:

* `refLU ≪≫ refAUL⁻¹ = θ₂ ≪≫ μ_{I,I}` by the definitions (`refAL = Ω_I⁻¹`, `refAUL = assocTensorLunit`; `refLU_trans_refAUL_symm_hom`), and
  **T2(I)** `θ₂ = υ ⊗ U` (`UnitorsAgreeStep2Lean.unitorsAgreeStep₂_hom_eq_tensorRightHom`, parent-clean) turns the middle cell of `τ_T`
  into `(U ⊗ (υ ⊗ U)) ≫ (U ⊗ μ_{I,I})`, the second factor being (U3)'s `tensorLeftIso₁₂ I (middleTwoUnitor I I)`;
* the 2-naturality of `assocNat` (`assocNat_natural`, `SlotRemovalSteps`) moves the conversion past `assocNat (U,L_I,U)` to the front,
  where it becomes `(U⊗υ)⊗U` on the middle letter;
* on BU's side the tensorator reads `refAUL ⊗ U = ((a ◁ (U⊗υ)) ⊗ U) ≫ (ρ_{I,I}⁻¹ ⊗ U)` (`tensorRight_map₂_whiskerLeft_weak`), i.e.
  `(a⊗U) ◁ ((U⊗υ)⊗U)` followed by (U3)'s `(tensorRightIso₁₂ (rightTwoUnitor I I) I)⁻¹` (`tensorRightComp_refAUL_eq`);
* what remains is (U3) itself (`unit_XYIW_III_routes`), whose right side is `σ₁Lrest` and whose left side is `σπ` after the tensorator.

No T1(I)/T3(I) enters: only (U3), T2(I), the 2-naturality of `a` and the pseudofunctor axioms of `⊗`.

**`aHatULU_eq_zero : aHatULU = 0`** (`routeA_eq_routeB`, then `relClass_refl`).

Conventions as in `Shuffle22AtUnit`; namespace `Cattrace.BraidedMonoidalBicategory.Shuffle22`. Parent-clean (imports
Shuffle22UnitLettersTgtR, UnitorsAgreeStep2Lean, SlotRemovalSteps; NL's closure walker).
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
local notation "UR" => (𝟙 I ⊗ₘ runit I)
local notation "ULU" => ((𝟙 I ⊗ₘ lunit I) ⊗ₘ 𝟙 I)
local notation "URU" => ((𝟙 I ⊗ₘ runit I) ⊗ₘ 𝟙 I)
local notation "UUL" => (𝟙 I ⊗ₘ (𝟙 I ⊗ₘ lunit I))
local notation "RU" => (runit (I ⊗ I) ⊗ₘ 𝟙 I)
local notation "aU" => (La B ⊗ₘ 𝟙 I)
local notation "Ua" => (𝟙 I ⊗ₘ La B)

/-- The conversion `(U ⊗ υ) ⊗ U : (U⊗L_I)⊗U ⟶ (U⊗R_I)⊗U` of the middle letter (`υ = unitorsAgree : L_I ⟶ R_I`). -/
def upsUU : ULU ⟶ URU := (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ unitorsAgree) ×ₘ 𝟙 (𝟙 I))

/-- `refLU ≪≫ refAUL⁻¹ = θ₂ ≪≫ μ_{I,I}` as 2-cells: `refLU = λ_{I,I} ; Ω_I⁻¹`, `Ω_I = ρ_{I,I} ; a ◁ (U⊗υ⁻¹) ; a ◁ θ₁`,
`refAUL = a ◁ (U⊗υ) ; ρ_{I,I}⁻¹`, `θ₂ = λ_{I,I} ; a ◁ θ₁⁻¹ ; μ_{I,I}⁻¹`. -/
theorem refLU_trans_refAUL_symm_hom :
    (refLU ≪≫ refAUL.symm : LU ≅ La B ≫ UL).hom = (unitorsAgreeStep₂ (B := B)).hom ≫ (middleTwoUnitor I I).hom := by
  have hpair : (𝟙 (𝟙 I) ×ₘ unitorsAgreeIso.hom) ≫ (𝟙 (𝟙 I) ×ₘ unitorsAgreeIso.inv) = 𝟙 (𝟙 I ×ₘ lunit I) := by
    rw [prod_comp]
    simp
  simp only [refLU, refAL, omegaI, refAUL, assocTensorLunit, unitorsAgreeStep₂, tensorLeftIso₁₁, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← whiskerLeft_comp, ← PrelaxFunctor.map₂_comp, hpair, PrelaxFunctor.map₂_id, whiskerLeft_id, Category.comp_id]

/-- **T2(I) in `τ_T`**: the middle cell `U ⊗ (refLU ≪≫ refAUL⁻¹)` of the π-route is `U ⊗ (υ ⊗ U)` followed by (U3)'s `U ⊗ μ_{I,I}`. -/
theorem tensorLeftIso₁₁_refLU_refAUL_hom :
    (tensorLeftIso₁₁ I (refLU ≪≫ refAUL.symm : LU ≅ La B ≫ UL)).hom =
      (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ (tensorFun B).map₂ (unitorsAgree ×ₘ 𝟙 (𝟙 I))) ≫
        (tensorLeftIso₁₁ I (middleTwoUnitor I I)).hom := by
  simp only [tensorLeftIso₁₁, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [refLU_trans_refAUL_symm_hom, unitorsAgreeStep₂_hom_eq_tensorRightHom, ← PrelaxFunctor.map₂_comp]
  congr 1
  refine Prod.ext ?_ ?_ <;> simp [tensorRightHom₁₁]

/-- **BU's tensorator step read through (U3)**: `⊗(a ⊙ (U⊗L_I), U) ≫ (refAUL ⊗ U) = (a⊗U) ◁ ((U⊗υ)⊗U) ≫ (ρ_{I,I} ⊗ U)⁻¹`
(the pseudofunctor axiom `map₂_whisker_left` of `⊗`, `tensorRight_map₂_whiskerLeft_weak`). -/
theorem tensorRightComp_refAUL_eq :
    (tensorRightComp (La B) UL I).hom ≫ (tensorFun B).map₂ (refAUL.hom ×ₘ 𝟙 (𝟙 I)) =
      aU ◁ upsUU ≫ (tensorRightIso₁₂ (rightTwoUnitor I I) I).inv := by
  have hsplit : (refAUL.hom ×ₘ 𝟙 (𝟙 I) : (La B ≫ UL) ×ₘ 𝟙 I ⟶ runit (I ⊗ I) ×ₘ 𝟙 I) =
      ((La B ◁ (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ unitorsAgree)) ×ₘ 𝟙 (𝟙 I)) ≫ ((rightTwoUnitor I I).inv ×ₘ 𝟙 (𝟙 I)) := by
    rw [prod_comp]
    simp [refAUL, assocTensorLunit, tensorLeftIso₁₁]
  rw [hsplit, PrelaxFunctor.map₂_comp, tensorRight_map₂_whiskerLeft_weak]
  simp only [tensorRightIso₁₂, upsUU, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
    Category.assoc, Iso.hom_inv_id_assoc]

/-- **(U3) at `(I,I,I)`**, read from the word `(a⊗U) ⊙ ((U⊗R_I)⊗U) ⊙ a`: BU's tail `σ₁Lrest` after `(ρ_{I,I} ⊗ U)⁻¹ ▷ a` is the
π-route after `assocNat (U,R_I,U)` and `U ⊗ μ_{I,I}` (`unit_XYIW I I I`, both sides composed with `(α_ a₁ a₃ (U⊗(U⊗L_I)))⁻¹`). -/
theorem unit_XYIW_III_routes :
    (α_ aU URU (La B)).inv ≫ (tensorRightIso₁₂ (rightTwoUnitor I I) I).inv ▷ La B ≫ σ₁Lrest.hom =
      aU ◁ (assocNat (𝟙 I) (runit I) (𝟙 I)).hom ≫ aU ◁ La₂ B ◁ (tensorLeftIso₁₂ I (middleTwoUnitor I I)).hom ≫ σπ.hom := by
  have h := congrArg (fun t => aU ◁ (assocNat (𝟙 I) (runit I) (𝟙 I)).hom ≫ t ≫ (α_ (La₁ B) (La₃ B) UUL).inv)
    (unit_XYIW (unitObj B) (unitObj B) (unitObj B))
  refine Eq.trans ?_ (Eq.trans h.symm ?_)
  · simp only [σ₁Lrest, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalComp, Category.assoc,
      whiskerLeft_hom_inv_assoc]
    bicategory
  · simp only [σπ, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory

/-- **`routeA = routeB`**: BU's route and the π-route at `(a⊗U) ⊙ ((U⊗L_I)⊗U) ⊙ a` agree, by (U3) at `(I,I,I)`, T2(I) and the
2-naturality of `a` at `(U, υ, U)`. -/
theorem routeA_eq_routeB : (routeA : aU ≫ (ULU ≫ La B) ≅ (La₁ B ≫ La₃ B) ≫ UUL) = routeB := by
  ext
  have hNat := assocNat_natural (B := B) (𝟙 (𝟙 I)) unitorsAgree (𝟙 (𝟙 I))
  calc routeA.hom
      = (α_ aU ULU (La B)).inv ≫
          ((tensorRightComp (La B) UL I).hom ≫ (tensorFun B).map₂ (refAUL.hom ×ₘ 𝟙 (𝟙 I))) ▷ La B ≫ σ₁Lrest.hom := by
        simp only [routeA, tensorRightIso₁₁, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom,
          Iso.prod_hom, Iso.refl_hom]
    _ = aU ◁ (upsUU ▷ La B) ≫
          ((α_ aU URU (La B)).inv ≫ (tensorRightIso₁₂ (rightTwoUnitor I I) I).inv ▷ La B ≫ σ₁Lrest.hom) := by
        rw [tensorRightComp_refAUL_eq]
        bicategory
    _ = aU ◁ (upsUU ▷ La B ≫ (assocNat (𝟙 I) (runit I) (𝟙 I)).hom) ≫
          aU ◁ La₂ B ◁ (tensorLeftIso₁₂ I (middleTwoUnitor I I)).hom ≫ σπ.hom := by
        rw [unit_XYIW_III_routes, whiskerLeft_comp, Category.assoc]
    _ = aU ◁ ((assocNat (𝟙 I) (lunit I) (𝟙 I)).hom ≫
            La₂ B ◁ (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ (tensorFun B).map₂ (unitorsAgree ×ₘ 𝟙 (𝟙 I)))) ≫
          aU ◁ La₂ B ◁ (tensorLeftIso₁₂ I (middleTwoUnitor I I)).hom ≫ σπ.hom := by
        rw [upsUU, hNat]
    _ = routeB.hom := by
        simp only [routeB, τT, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
        rw [tensorLeftIso₁₁_refLU_refAUL_hom]
        simp only [tensorLeftIso₁₂, tensorLeftIso₁₁, Iso.trans_hom, Iso.symm_hom, whiskerLeft_comp, Category.assoc]

/-- **`â_{(U,L_I,U)} = 0`.** -/
theorem aHatULU_eq_zero : (aHatULU : 𝟙 (((I ⊗ I) ⊗ I) ⊗ I) ≅ 𝟙 (((I ⊗ I) ⊗ I) ⊗ I)) = 0 := by
  unfold aHatULU
  rw [routeA_eq_routeB, relClass_refl]
  rfl

end Cattrace.BraidedMonoidalBicategory.Shuffle22
