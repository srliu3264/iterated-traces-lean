import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22LoopAHatULU
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitNatComp

/-!
# The loop `â_{(L_I,U,U)}` at BU's `σ₁L` vanishes — region B3c, evaluation of the stock loops, part 2

DAG node `lem_braiding_unit_agree_weak_shuffle22_at_unit`. `aHatLUU σ₁L` (`Shuffle22UnitLettersSrc`) is the class of
`assocNat (L_I,U,U) : ((L_I⊗U)⊗U) ⊙ a ≅ a₁ ⊙ (L_I⊗(U⊗U))` between BU's `σ₁L` and the reference `refLUUa = a₁ ◁ (tensorIdRight ; λ_{I,I⊗I} ; a₃ ◁ κ₅⁻¹)`.
**It is zero**: `σ₁L = assocNat (L_I,U,U) ≪≫ refLUUa` (`σ₁L_eq_assocNat_refLUUa`), then `relClass_self_src`. The equation is the unit axiom
**(U1) `unit_IYZW` at `(I,I,I)`** against **(U3)** (in the landed form `unit_XYIW_III_routes`), with the `L_I ↔ R_I` conversion of the middle
letter by T2(I) (`tensorLeftIso₁₁_refLU_refAUL_hom`) and the 2-naturality of `a` (`assocNat_natural`): both sides become
`(λ_{I,I}⊗U) ▷ a ; (a⊗U) ◁ [ … ] ; σπ` with the pentagonator in `σπ`, and the brackets agree by one equation in the vocabulary of the left unit alone
(`E_eq`): `θ₁⁻¹⊗U`, `assocNat (U,L_I,U)`, `U⊗λ_{I,I}`, the tensorator, against `λ_{I⊗I,I}`, `L_a` and `lunitRightCancel (I⊗I)` (BU's `κ₅ = (U⊗θ₁) ; lunitRightCancel`).
`E_eq` is proved by whiskering with `L_{I⊗I}` (an equivalence; `rightCancel_whiskerRight`), where it becomes the **modification axiom of `λ`**
`leftTwoUnitor_naturality (lunit I) (𝟙 I)` after the pseudonaturality of `L` at the composite `a ⊙ L_{I⊗I}` (`lunitNat_comp_hom`), its 2-naturality at
`λ_{I,I}` (`lunitNat_natural`) and the right-cancel specifications `θ₁ ▷ L_I = L_{L_I}`, `lunitRightCancel (I⊗I) ▷ L_{I⊗I} = L_{L_{I⊗I}}`.

No T1(I)/T3(I) enters: (U1), (U3), T2(I), the λ-modification axiom, the pseudonaturality of `L` and `a`, the pseudofunctor axioms of `⊗`.

Conventions as in `Shuffle22AtUnit`; namespace `Cattrace.BraidedMonoidalBicategory.Shuffle22` (generic lemmas in `Cattrace.MonoidalBicategory`).
Parent-clean (imports Shuffle22LoopAHatULU, DualPairHomEquiv, UnitNatComp; NL's closure walker).
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- `⊗.map₂ ((f ≫ g) ×ₘ 𝟙) = ⊗.map₂ (f ×ₘ 𝟙) ≫ ⊗.map₂ (g ×ₘ 𝟙)`. -/
theorem map₂_prodFst_comp {X Y : B} {x y z : X ⟶ Y} (f : x ⟶ y) (g : y ⟶ z) (W : B) :
    (tensorFun B).map₂ ((f ≫ g) ×ₘ 𝟙 (𝟙 W) : (x ×ₘ 𝟙 W) ⟶ (z ×ₘ 𝟙 W)) =
      (tensorFun B).map₂ (f ×ₘ 𝟙 (𝟙 W) : (x ×ₘ 𝟙 W) ⟶ (y ×ₘ 𝟙 W)) ≫
        (tensorFun B).map₂ (g ×ₘ 𝟙 (𝟙 W) : (y ×ₘ 𝟙 W) ⟶ (z ×ₘ 𝟙 W)) := by
  rw [← PrelaxFunctor.map₂_comp]
  congr 1
  refine Prod.ext ?_ ?_ <;> simp

/-- `⊗.map₂ (𝟙 ×ₘ (f ≫ g)) = ⊗.map₂ (𝟙 ×ₘ f) ≫ ⊗.map₂ (𝟙 ×ₘ g)`. -/
theorem map₂_prodSnd_comp (W : B) {X Y : B} {x y z : X ⟶ Y} (f : x ⟶ y) (g : y ⟶ z) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (f ≫ g) : (𝟙 W ×ₘ x) ⟶ (𝟙 W ×ₘ z)) =
      (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ f : (𝟙 W ×ₘ x) ⟶ (𝟙 W ×ₘ y)) ≫
        (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ g : (𝟙 W ×ₘ y) ⟶ (𝟙 W ×ₘ z)) := by
  rw [← PrelaxFunctor.map₂_comp]
  congr 1
  refine Prod.ext ?_ ?_ <;> simp

/-- `⊗.map₂ (e.inv ×ₘ 𝟙) ≫ ⊗.map₂ (e.hom ×ₘ 𝟙) = 𝟙`. -/
@[reassoc]
theorem map₂_prodFst_inv_hom {X Y : B} {x y : X ⟶ Y} (e : x ≅ y) (W : B) :
    (tensorFun B).map₂ (e.inv ×ₘ 𝟙 (𝟙 W) : (y ×ₘ 𝟙 W) ⟶ (x ×ₘ 𝟙 W)) ≫
      (tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 W) : (x ×ₘ 𝟙 W) ⟶ (y ×ₘ 𝟙 W)) = 𝟙 (y ⊗ₘ 𝟙 W) := by
  rw [← map₂_prodFst_comp, Iso.inv_hom_id]
  exact (tensorFun B).map₂_id _

end Cattrace.MonoidalBicategory

namespace Cattrace.BraidedMonoidalBicategory.Shuffle22

open MonoidalBicategory Cattrace.Bicategory Cattrace.MonoidalBicategory Cattrace.BraidedMonoidalBicategory.LetterStock
open scoped Cattrace.Bicategory.AutId

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

local notation "I" => unitObj B
local notation "LU" => (lunit I ⊗ₘ 𝟙 I)
local notation "UL" => (𝟙 I ⊗ₘ lunit I)
local notation "LUU" => ((lunit I ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I)
local notation "ULU" => ((𝟙 I ⊗ₘ lunit I) ⊗ₘ 𝟙 I)
local notation "UUL" => (𝟙 I ⊗ₘ (𝟙 I ⊗ₘ lunit I))
local notation "L2U" => (lunit (I ⊗ I) ⊗ₘ 𝟙 I)
local notation "UL2" => (𝟙 I ⊗ₘ lunit (I ⊗ I))
local notation "aU" => (La B ⊗ₘ 𝟙 I)
local notation "Ua" => (𝟙 I ⊗ₘ La B)

/-- `refLU ≪≫ refAUL⁻¹ = λ_{I,I} ; a ◁ θ₁⁻¹` as 2-cells (from `refLU_trans_refAUL_symm_hom` and the definition of `θ₂`). -/
theorem refLU_trans_refAUL_symm_hom' :
    (refLU ≪≫ refAUL.symm : LU ≅ La B ≫ UL).hom = (leftTwoUnitor I I).hom ≫ La B ◁ unitorsAgreeStep₁.inv := by
  rw [refLU_trans_refAUL_symm_hom]
  simp [unitorsAgreeStep₂]

/-- `refLU = λ_{I,I} ; a ◁ (θ₁⁻¹ ; U⊗υ) ; ρ_{I,I}⁻¹` (the definitions of `refLU`, `refAL = Ω_I⁻¹`). -/
theorem refLU_hom_eq :
    (refLU : LU ≅ runit (I ⊗ I)).hom =
      (leftTwoUnitor I I).hom ≫ La B ◁ (unitorsAgreeStep₁.inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ unitorsAgreeIso.hom)) ≫
        (rightTwoUnitor I I).inv := by
  simp [refLU, refAL, omegaI, tensorLeftIso₁₁]

/-- **The head of `σ₁L` read through (U3)**: `(refLU ⊗ U) ; (ρ_{I,I} ⊗ U)` is `(λ_{I,I} ⊗ U)` through the tensorator, then
`(a⊗U) ◁ ((θ₁⁻¹ ; U⊗υ) ⊗ U)` (the pseudofunctor axiom `tensorRight_map₂_whiskerLeft_weak`). -/
theorem head_eq :
    (tensorRightIso₁₁ refLU I).hom ≫ (tensorRightIso₁₂ (rightTwoUnitor I I) I).hom =
      (tensorRightIso₁₂ (leftTwoUnitor I I) I).hom ≫
        aU ◁ (tensorFun B).map₂ ((unitorsAgreeStep₁.inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ unitorsAgreeIso.hom)) ×ₘ 𝟙 (𝟙 I)) := by
  simp only [tensorRightIso₁₁, tensorRightIso₁₂, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [refLU_hom_eq, map₂_prodFst_comp, map₂_prodFst_comp, Category.assoc, Category.assoc, map₂_prodFst_inv_hom_assoc,
    tensorRight_map₂_whiskerLeft_weak]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **The middle of `σ₁L` read through (U3) and T2(I)**: the conversion `(U⊗υ)⊗U` moves past `assocNat (U,R_I,U)` (2-naturality) and, with
`U ⊗ μ_{I,I}`, becomes `U ⊗ (λ_{I,I} ; a ◁ θ₁⁻¹)` (T2(I)); the inner `a ◁ θ₁⁻¹` passes the tensorator. -/
theorem mid_eq :
    (tensorFun B).map₂ ((unitorsAgreeStep₁.inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ unitorsAgreeIso.hom)) ×ₘ 𝟙 (𝟙 I)) ▷ La B ≫
        (assocNat (𝟙 I) (runit I) (𝟙 I)).hom ≫ La₂ B ◁ (tensorLeftIso₁₂ I (middleTwoUnitor I I)).hom =
      (tensorFun B).map₂ (unitorsAgreeStep₁.inv ×ₘ 𝟙 (𝟙 I)) ▷ La B ≫ (assocNat (𝟙 I) (lunit I) (𝟙 I)).hom ≫
        La₂ B ◁ (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ (leftTwoUnitor I I).hom) ≫
        La₂ B ◁ (tensorLeftComp I (La B) (lunit (I ⊗ I))).inv ≫
        La₂ B ◁ Ua ◁ (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ unitorsAgreeStep₁.inv) := by
  have hNat := assocNat_natural (B := B) (𝟙 (𝟙 I)) unitorsAgreeIso.hom (𝟙 (𝟙 I))
  have hT2 : (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ (tensorFun B).map₂ (unitorsAgreeIso.hom ×ₘ 𝟙 (𝟙 I))) ≫
      (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ (middleTwoUnitor I I).hom) =
      (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ (leftTwoUnitor I I).hom) ≫
        (tensorLeftComp I (La B) (lunit (I ⊗ I))).inv ≫ Ua ◁ (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ unitorsAgreeStep₁.inv) ≫
        (tensorLeftComp I (La B) UL).hom := by
    have h := tensorLeftIso₁₁_refLU_refAUL_hom (B := B)
    simp only [tensorLeftIso₁₁, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom] at h
    rw [show (unitorsAgree : lunit I ⟶ runit I) = unitorsAgreeIso.hom from rfl] at h
    rw [← h, refLU_trans_refAUL_symm_hom', map₂_prodSnd_comp, tensorLeft_map₂_whiskerLeft_weak]
  rw [map₂_prodFst_comp, comp_whiskerRight, Category.assoc, reassoc_of% hNat]
  simp only [tensorLeftIso₁₂, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, ← whiskerLeft_comp]
  rw [reassoc_of% hT2]
  simp only [whiskerLeft_comp, Iso.hom_inv_id, Category.comp_id]

/-- The source-naturality of `λ` at `(L_I, U)` is `(θ₁ ⊗ U) ▷ (L_I ⊗ U)`: `whiskerNatRight_unit_eq`, the specification `θ₁ ▷ L_I = L_{L_I}`
of the right cancellation, the pseudofunctor axiom of `⊗`. -/
theorem leftTwoUnitorSrcNat_LI_U_hom :
    (leftTwoUnitorSrcNat (lunit I) (𝟙 I)).hom = (tensorFun B).map₂ (unitorsAgreeStep₁.hom ×ₘ 𝟙 (𝟙 I)) ▷ LU := by
  have hθ : (lunitNat (lunit I)).hom = unitorsAgreeStep₁.hom ▷ lunit I :=
    (((lunitEquiv B).app I).whiskerRight_rightCancel (lunitNat (lunit I)).hom).symm
  simp only [leftTwoUnitorSrcNat]
  rw [whiskerNatRight_unit_eq]
  simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [hθ, tensorRight_map₂_whiskerRight_weak]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- The target-naturality of `λ` at `(L_I, U)`: `assocNat (U,L_I,U) ▷ L_{I⊗I}`, then `a₂ ◁ L_{L_I⊗U}` (`compNat`). -/
theorem leftTwoUnitorTgtNat_LI_U_hom :
    (leftTwoUnitorTgtNat (lunit I) (𝟙 I)).hom =
      (α_ _ _ _).inv ≫ (assocNat (𝟙 I) (lunit I) (𝟙 I)).hom ▷ lunit (I ⊗ I) ≫ (α_ _ _ _).hom ≫
        La₂ B ◁ (lunitNat LU).hom ≫ (α_ _ _ _).inv := by
  simp [leftTwoUnitorTgtNat, compNat]

/-- **The λ-only equation (E'')**: `(θ₁⁻¹⊗U) ▷ a ; assocNat (U,L_I,U) ; a₂ ◁ (U⊗λ_{I,I}) ; a₂ ◁ χ⁻¹ = λ_{I⊗I,I} ▷ a ; a₂ ◁ L_a⁻¹ ; a₂ ◁ (U⊗a) ◁ lunitRightCancel⁻¹`,
both `(L_{I⊗I}⊗U) ⊙ a ⟶ a₂ ⊙ (U⊗a) ⊙ (U⊗L_{I⊗I})`. Whiskered with `L_{I⊗I}` (`rightCancel_whiskerRight`) it is the modification axiom of `λ` at
`(L_I, U)` after `lunitNat_comp_hom` (at `a ⊙ L_{I⊗I}`), `lunitNat_natural` (at `λ_{I,I}`) and the specification of `lunitRightCancel (I⊗I)`. -/
theorem E_eq :
    (tensorFun B).map₂ (unitorsAgreeStep₁.inv ×ₘ 𝟙 (𝟙 I)) ▷ La B ≫ (assocNat (𝟙 I) (lunit I) (𝟙 I)).hom ≫
        La₂ B ◁ (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ (leftTwoUnitor I I).hom) ≫
        La₂ B ◁ (tensorLeftComp I (La B) (lunit (I ⊗ I))).inv =
      (leftTwoUnitor (I ⊗ I) I).hom ▷ La B ≫ (α_ _ _ _).hom ≫ La₂ B ◁ (lunitNat (La B)).inv ≫
        La₂ B ◁ Ua ◁ (lunitRightCancel (I ⊗ I)).inv := by
  -- `− ▷ L_{I⊗I}` is injective on 2-cells (right cancellation along the equivalence `L_{I⊗I}`)
  have hinj : ∀ {P : B} {g h : P ⟶ I ⊗ (I ⊗ I)} (X Y : g ⟶ h), X ▷ lunit (I ⊗ I) = Y ▷ lunit (I ⊗ I) → X = Y := by
    intro P g h X Y hXY
    have := congrArg (Bicategory.rightCancel (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (I ⊗ I))) hXY
    exact (Bicategory.rightCancel_whiskerRight (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (I ⊗ I)) X).symm.trans
      (this.trans (Bicategory.rightCancel_whiskerRight (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (I ⊗ I)) Y))
  apply hinj
  have hM := leftTwoUnitor_naturality (B := B) (lunit I) (𝟙 I)
  rw [leftTwoUnitorSrcNat_LI_U_hom, leftTwoUnitorTgtNat_LI_U_hom] at hM
  have hcomp := lunitNat_comp_hom (B := B) (La B) (lunit (I ⊗ I))
  have hnat := Cattrace.MonoidalBicategory.DualPair.lunitNat_natural (B := B) (leftTwoUnitor I I).hom
  have hlRC : (lunitRightCancel (I ⊗ I)).hom ▷ lunit (I ⊗ I) = (lunitNat (lunit (I ⊗ I))).hom :=
    ((lunitEquiv B).app (I ⊗ I)).whiskerRight_rightCancel _
  have hθ : (tensorFun B).map₂ (unitorsAgreeStep₁.inv ×ₘ 𝟙 (𝟙 I)) ≫ (tensorFun B).map₂ (unitorsAgreeStep₁.hom ×ₘ 𝟙 (𝟙 I)) =
      𝟙 L2U := map₂_prodFst_inv_hom unitorsAgreeStep₁ I
  -- the bridge `Ψ` to the target word of the modification axiom, `a₂ ⊙ L_{(I⊗I)⊗I} ⊙ (L_I⊗U)`
  refine (Iso.cancel_iso_hom_right _ _
    (α_ (La₂ B) (Ua ≫ UL2) (lunit (I ⊗ I)) ≪≫ whiskerLeftIso (La₂ B)
      (α_ Ua UL2 (lunit (I ⊗ I)) ≪≫ whiskerLeftIso Ua (lunitNat (lunit (I ⊗ I))) ≪≫ (α_ Ua (lunit (I ⊗ (I ⊗ I))) (lunit (I ⊗ I))).symm ≪≫
        whiskerRightIso (lunitNat (La B)) (lunit (I ⊗ I)) ≪≫ α_ (lunit ((I ⊗ I) ⊗ I)) (La B) (lunit (I ⊗ I)) ≪≫
        whiskerLeftIso (lunit ((I ⊗ I) ⊗ I)) (leftTwoUnitor I I).symm))).mp ?_
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  calc _ = ((tensorFun B).map₂ (unitorsAgreeStep₁.inv ×ₘ 𝟙 (𝟙 I)) ▷ La B ≫ (assocNat (𝟙 I) (lunit I) (𝟙 I)).hom) ▷ lunit (I ⊗ I) ≫
          (α_ _ _ _).hom ≫ La₂ B ◁ ((tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ (leftTwoUnitor I I).hom) ▷ lunit (I ⊗ I) ≫
            ((tensorLeftComp I (La B) (lunit (I ⊗ I))).inv ▷ lunit (I ⊗ I) ≫ (α_ _ _ _).hom ≫
              Ua ◁ (lunitNat (lunit (I ⊗ I))).hom ≫ (α_ _ _ _).inv ≫ (lunitNat (La B)).hom ▷ lunit (I ⊗ I) ≫ (α_ _ _ _).hom) ≫
            lunit ((I ⊗ I) ⊗ I) ◁ (leftTwoUnitor I I).inv) := by
        bicategory
    _ = ((tensorFun B).map₂ (unitorsAgreeStep₁.inv ×ₘ 𝟙 (𝟙 I)) ▷ La B ≫ (assocNat (𝟙 I) (lunit I) (𝟙 I)).hom) ▷ lunit (I ⊗ I) ≫
          (α_ _ _ _).hom ≫ La₂ B ◁ ((tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ (leftTwoUnitor I I).hom) ▷ lunit (I ⊗ I) ≫
            (lunitNat (La B ≫ lunit (I ⊗ I))).hom ≫ lunit ((I ⊗ I) ⊗ I) ◁ (leftTwoUnitor I I).inv) := by
        rw [hcomp]
    _ = ((tensorFun B).map₂ (unitorsAgreeStep₁.inv ×ₘ 𝟙 (𝟙 I)) ▷ La B ≫ (assocNat (𝟙 I) (lunit I) (𝟙 I)).hom) ▷ lunit (I ⊗ I) ≫
          (α_ _ _ _).hom ≫ La₂ B ◁ (lunitNat LU).hom := by
        rw [reassoc_of% hnat, whiskerLeft_hom_inv, Category.comp_id]
    _ = ((tensorFun B).map₂ (unitorsAgreeStep₁.inv ×ₘ 𝟙 (𝟙 I)) ▷ La B) ▷ lunit (I ⊗ I) ≫ (α_ _ _ _).hom ≫
          ULU ◁ (leftTwoUnitor I I).inv ≫
          (ULU ◁ (leftTwoUnitor I I).hom ≫ (α_ _ _ _).inv ≫ (assocNat (𝟙 I) (lunit I) (𝟙 I)).hom ▷ lunit (I ⊗ I) ≫ (α_ _ _ _).hom ≫
            La₂ B ◁ (lunitNat LU).hom ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).hom := by
        simp only [Category.assoc, whiskerLeft_inv_hom_assoc]
        bicategory
    _ = ((tensorFun B).map₂ (unitorsAgreeStep₁.inv ×ₘ 𝟙 (𝟙 I)) ▷ La B) ▷ lunit (I ⊗ I) ≫ (α_ _ _ _).hom ≫
          ULU ◁ (leftTwoUnitor I I).inv ≫ (tensorFun B).map₂ (unitorsAgreeStep₁.hom ×ₘ 𝟙 (𝟙 I)) ▷ LU ≫
          (leftTwoUnitor (I ⊗ I) I).hom ▷ LU ≫ (α_ _ _ _).hom := by
        rw [hM, Category.assoc]
    _ = ((tensorFun B).map₂ (unitorsAgreeStep₁.inv ×ₘ 𝟙 (𝟙 I)) ▷ La B) ▷ lunit (I ⊗ I) ≫ (α_ _ _ _).hom ≫
          (tensorFun B).map₂ (unitorsAgreeStep₁.hom ×ₘ 𝟙 (𝟙 I)) ▷ (La B ≫ lunit (I ⊗ I)) ≫ L2U ◁ (leftTwoUnitor I I).inv ≫
          (leftTwoUnitor (I ⊗ I) I).hom ▷ LU ≫ (α_ _ _ _).hom := by
        rw [whisker_exchange_assoc]
    _ = (α_ _ _ _).hom ≫ ((tensorFun B).map₂ (unitorsAgreeStep₁.inv ×ₘ 𝟙 (𝟙 I)) ≫ (tensorFun B).map₂ (unitorsAgreeStep₁.hom ×ₘ 𝟙 (𝟙 I))) ▷
          (La B ≫ lunit (I ⊗ I)) ≫ L2U ◁ (leftTwoUnitor I I).inv ≫ (leftTwoUnitor (I ⊗ I) I).hom ▷ LU ≫ (α_ _ _ _).hom := by
        bicategory
    _ = (α_ _ _ _).hom ≫ L2U ◁ (leftTwoUnitor I I).inv ≫ (leftTwoUnitor (I ⊗ I) I).hom ▷ LU ≫ (α_ _ _ _).hom := by
        rw [hθ, id_whiskerRight, Category.id_comp]
    _ = (α_ _ _ _).hom ≫ (leftTwoUnitor (I ⊗ I) I).hom ▷ (La B ≫ lunit (I ⊗ I)) ≫ (La₂ B ≫ lunit ((I ⊗ I) ⊗ I)) ◁ (leftTwoUnitor I I).inv ≫
          (α_ _ _ _).hom := by
        rw [whisker_exchange_assoc]
    _ = ((leftTwoUnitor (I ⊗ I) I).hom ▷ La B ≫ (α_ _ _ _).hom) ▷ lunit (I ⊗ I) ≫ (α_ _ _ _).hom ≫
          La₂ B ◁ (((lunitNat (La B)).inv ▷ lunit (I ⊗ I) ≫ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫ (lunitNat (La B)).hom ▷ lunit (I ⊗ I)) ≫
            (α_ _ _ _).hom ≫ lunit ((I ⊗ I) ⊗ I) ◁ (leftTwoUnitor I I).inv) := by
        simp only [Iso.hom_inv_id_assoc, inv_hom_whiskerRight, Category.id_comp]
        bicategory
    _ = ((leftTwoUnitor (I ⊗ I) I).hom ▷ La B ≫ (α_ _ _ _).hom ≫ La₂ B ◁ (lunitNat (La B)).inv) ▷ lunit (I ⊗ I) ≫ (α_ _ _ _).hom ≫
          La₂ B ◁ ((α_ _ _ _).hom ≫ Ua ◁ ((lunitRightCancel (I ⊗ I)).inv ▷ lunit (I ⊗ I) ≫ (lunitNat (lunit (I ⊗ I))).hom) ≫
            (α_ _ _ _).inv ≫ (lunitNat (La B)).hom ▷ lunit (I ⊗ I) ≫ (α_ _ _ _).hom ≫
            lunit ((I ⊗ I) ⊗ I) ◁ (leftTwoUnitor I I).inv) := by
        rw [← hlRC, inv_hom_whiskerRight, whiskerLeft_id, Category.id_comp]
        bicategory
    _ = _ := by bicategory

/-- The (U1)-prefix `(λ_{I,I}⊗U) ▷ a ; (a⊗U) ◁ (λ_{I⊗I,I} ▷ a ; a₂ ◁ L_a⁻¹) : ((L_I⊗U)⊗U) ⊙ a ≅ pentSrc ⊙ L_{I⊗(I⊗I)}` (the inverse of the
first three cells of (U1)'s right side). -/
def ρU1 : LUU ≫ La B ≅ (aU ≫ (La₂ B ≫ Ua)) ≫ lunit (I ⊗ (I ⊗ I)) :=
  whiskerRightIso (tensorRightIso₁₂ (leftTwoUnitor I I) I) (La B) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso aU (whiskerRightIso (leftTwoUnitor (I ⊗ I) I) (La B) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (La₂ B) (lunitNat (La B)).symm ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm

/-- **(U1) at `(I,I,I)` in route form**: `π ▷ L_{I⊗(I⊗I)} ; a₁ ◁ λ_{I,I⊗I}⁻¹ = ρU1⁻¹ ; assocNat (L_I,U,U) ; a₁ ◁ tensorIdRight` (`unit_IYZW I I I`). -/
theorem unit_IYZW_III_routes :
    (pentagonator I I I I).hom ▷ lunit (I ⊗ (I ⊗ I)) ≫ (α_ _ _ _).hom ≫ La₁ B ◁ (leftTwoUnitor I (I ⊗ I)).inv =
      ρU1.inv ≫ (assocNat (lunit I) (𝟙 I) (𝟙 I)).hom ≫ La₁ B ◁ (tensorIdRight (lunit I) I I).hom := by
  have h := unit_IYZW (unitObj B) (unitObj B) (unitObj B)
  simp only [ρU1, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
  refine Eq.trans ?_ (Eq.trans h ?_) <;> bicategory

/-- (U1) solved for `ρU1 ; π ▷ L_{I⊗(I⊗I)}`. -/
theorem ρU1_hom_pentagonator :
    ρU1.hom ≫ (pentagonator I I I I).hom ▷ lunit (I ⊗ (I ⊗ I)) =
      (assocNat (lunit I) (𝟙 I) (𝟙 I)).hom ≫ La₁ B ◁ (tensorIdRight (lunit I) I I).hom ≫
        La₁ B ◁ (leftTwoUnitor I (I ⊗ I)).hom ≫ (α_ _ _ _).inv := by
  have h := congrArg (fun t => ρU1.hom ≫ t ≫ La₁ B ◁ (leftTwoUnitor I (I ⊗ I)).hom ≫ (α_ (La₁ B) (La₃ B) (lunit (I ⊗ (I ⊗ I)))).inv)
    unit_IYZW_III_routes
  simp only [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_inv_hom_assoc, Iso.hom_inv_id, Category.comp_id] at h
  exact h

/-- **`σ₁L = assocNat (L_I,U,U) ≪≫ refLUUa`**: BU's `σ₁L` IS the naturality of `a` at `(L_I,U,U)` followed by the reference `refLUUa`
((U1) and (U3) at `(I,I,I)`, T2(I), `E_eq`). -/
theorem σ₁L_eq_assocNat_refLUUa :
    (σ₁L : LUU ≫ La B ≅ (La₁ B ≫ La₃ B) ≫ UUL) = assocNat (lunit I) (𝟙 I) (𝟙 I) ≪≫ refLUUa := by
  ext
  have hex : (aU ≫ (La₂ B ≫ Ua)) ◁ ((lunitRightCancel (I ⊗ I)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ unitorsAgreeStep₁.inv)) ≫
        (pentagonator I I I I).hom ▷ UUL =
      (pentagonator I I I I).hom ▷ lunit (I ⊗ (I ⊗ I)) ≫
        (La₁ B ≫ La₃ B) ◁ ((lunitRightCancel (I ⊗ I)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ unitorsAgreeStep₁.inv)) :=
    whisker_exchange _ _
  calc σ₁L.hom
      = (tensorRightIso₁₁ refLU I).hom ▷ La B ≫ σ₁Lrest.hom := by
        rw [σ₁L_eq]
        simp only [Iso.trans_hom, whiskerRightIso_hom]
    _ = ((tensorRightIso₁₁ refLU I).hom ≫ (tensorRightIso₁₂ (rightTwoUnitor I I) I).hom) ▷ La B ≫ (α_ _ _ _).hom ≫
          aU ◁ (assocNat (𝟙 I) (runit I) (𝟙 I)).hom ≫ aU ◁ La₂ B ◁ (tensorLeftIso₁₂ I (middleTwoUnitor I I)).hom ≫ σπ.hom := by
        rw [← unit_XYIW_III_routes]
        simp only [comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc]
    _ = ((tensorRightIso₁₂ (leftTwoUnitor I I) I).hom ≫
          aU ◁ (tensorFun B).map₂ ((unitorsAgreeStep₁.inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ unitorsAgreeIso.hom)) ×ₘ 𝟙 (𝟙 I))) ▷ La B ≫
          (α_ _ _ _).hom ≫ aU ◁ (assocNat (𝟙 I) (runit I) (𝟙 I)).hom ≫ aU ◁ La₂ B ◁ (tensorLeftIso₁₂ I (middleTwoUnitor I I)).hom ≫
          σπ.hom := by
        rw [head_eq]
    _ = (tensorRightIso₁₂ (leftTwoUnitor I I) I).hom ▷ La B ≫ (α_ _ _ _).hom ≫
          aU ◁ ((tensorFun B).map₂ ((unitorsAgreeStep₁.inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ unitorsAgreeIso.hom)) ×ₘ 𝟙 (𝟙 I)) ▷ La B ≫
            (assocNat (𝟙 I) (runit I) (𝟙 I)).hom ≫ La₂ B ◁ (tensorLeftIso₁₂ I (middleTwoUnitor I I)).hom) ≫ σπ.hom := by
        bicategory
    _ = (tensorRightIso₁₂ (leftTwoUnitor I I) I).hom ▷ La B ≫ (α_ _ _ _).hom ≫
          aU ◁ ((tensorFun B).map₂ (unitorsAgreeStep₁.inv ×ₘ 𝟙 (𝟙 I)) ▷ La B ≫ (assocNat (𝟙 I) (lunit I) (𝟙 I)).hom ≫
            La₂ B ◁ (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ (leftTwoUnitor I I).hom) ≫
            La₂ B ◁ (tensorLeftComp I (La B) (lunit (I ⊗ I))).inv ≫
            La₂ B ◁ Ua ◁ (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ unitorsAgreeStep₁.inv)) ≫ σπ.hom := by
        rw [mid_eq]
    _ = (tensorRightIso₁₂ (leftTwoUnitor I I) I).hom ▷ La B ≫ (α_ _ _ _).hom ≫
          aU ◁ ((leftTwoUnitor (I ⊗ I) I).hom ▷ La B ≫ (α_ _ _ _).hom ≫ La₂ B ◁ (lunitNat (La B)).inv ≫
            La₂ B ◁ Ua ◁ (lunitRightCancel (I ⊗ I)).inv ≫
            La₂ B ◁ Ua ◁ (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ unitorsAgreeStep₁.inv)) ≫ σπ.hom := by
        rw [reassoc_of% E_eq]
    _ = ρU1.hom ≫ ((aU ≫ (La₂ B ≫ Ua)) ◁ ((lunitRightCancel (I ⊗ I)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ unitorsAgreeStep₁.inv)) ≫
          (pentagonator I I I I).hom ▷ UUL) := by
        simp only [ρU1, σπ, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = ρU1.hom ≫ ((pentagonator I I I I).hom ▷ lunit (I ⊗ (I ⊗ I)) ≫
          (La₁ B ≫ La₃ B) ◁ ((lunitRightCancel (I ⊗ I)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ unitorsAgreeStep₁.inv))) := by
        rw [hex]
    _ = ((assocNat (lunit I) (𝟙 I) (𝟙 I)).hom ≫ La₁ B ◁ (tensorIdRight (lunit I) I I).hom ≫
          La₁ B ◁ (leftTwoUnitor I (I ⊗ I)).hom ≫ (α_ _ _ _).inv) ≫
          (La₁ B ≫ La₃ B) ◁ ((lunitRightCancel (I ⊗ I)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ unitorsAgreeStep₁.inv)) := by
        rw [← ρU1_hom_pentagonator]
        simp only [Category.assoc]
    _ = (assocNat (lunit I) (𝟙 I) (𝟙 I) ≪≫ refLUUa).hom := by
        simp only [refLUUa, τLUU, κ₅, tensorLeftIso₁₁, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_hom,
          PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv]
        bicategory

/-- **`â_{(L_I,U,U)}(σ₁L) = 0`.** -/
theorem aHatLUU_σ₁L_eq_zero : aHatLUU (σ₁L : LUU ≫ La B ≅ (La₁ B ≫ La₃ B) ≫ UUL) = 0 := by
  unfold aHatLUU
  rw [σ₁L_eq_assocNat_refLUUa, relClass_self_src]
  rfl

end Cattrace.BraidedMonoidalBicategory.Shuffle22
