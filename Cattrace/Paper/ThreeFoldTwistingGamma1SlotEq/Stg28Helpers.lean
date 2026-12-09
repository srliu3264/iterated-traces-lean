import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.EqStepsB28
import Cattrace.Bicategory.Monoidal.SlotUnitForms.ZsRenest
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BoxOverTNest
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkUnitCarryInv

/-! # Step 28: the helpers of the body (M7: the lift of the bare core to G4's stage square)

The `stg28_` helper module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.Stg28Helpers` between the cells (`EqStepsB28`) and the
body (`EqStepsB28p2`): M7's lemmas and `stg28_of_core`
(G1 worker A), from the delivery of the frozen `Step28_M7_stmt.lean` (41de45de, delivery 1d8f9de2) with the cell definitions
removed and its copy of the landed `sj_bicategoricalIsoComp_hom` (SinkUnitCarryInv) replaced by the landed lemma. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- a547f's point 1: G4's `Word.transport` cell of step 28 is `sinkCrossR` at the box on the first strand. -/
theorem stg28_g1eBD28F5Aux1_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eBD28F5Aux1 d M N P =
      sinkCrossR (P ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual))) (𝟙 d.dual ⊗ₘ 𝟙 A)
        (compNat (whiskerNatLeft P
            (compNat (whiskerNatLeft (𝟙 d.dual) (assocInvNat (𝟙 A) (𝟙 d.dual) (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ 𝟙 A))))
              (assocInvNat (𝟙 d.dual) (𝟙 A ⊗ₘ 𝟙 d.dual) (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ 𝟙 A)))))
          (assocInvNat P (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual)) (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ 𝟙 A))))
        (compNat (assocNat P (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual)) (𝟙 d.dual ⊗ₘ 𝟙 A))
          (whiskerNatLeft P
            (compNat (assocNat (𝟙 d.dual) (𝟙 A ⊗ₘ 𝟙 d.dual) (𝟙 d.dual ⊗ₘ 𝟙 A))
              (whiskerNatLeft (𝟙 d.dual) (assocNat (𝟙 A) (𝟙 d.dual) (𝟙 d.dual ⊗ₘ 𝟙 A)))))) := by
  unfold g1eBD28F5Aux1
  simp only [sinkCrossR, Word.transport, Word.fill, Obj.fill, Word.eval, Obj.eval, Obj.hom, compNat, whiskerNatLeft,
    whiskerNatRight]
  rfl


/-- The core of G4's `g1eBD28F5` (the cell under its thirteen whiskers and `tlComp₂₂ A`), verbatim. -/
def stg28_g1eBD28F5Core (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (((((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A)))) ≫
              assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (d.dual ⊗ A))) ≫ assocInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual (d.dual ⊗ A)) ≫
            (braid (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫
          (assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A) ≫
            (𝟙 d.dual ⊗ₘ (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫
              (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)))))))) ≫
        (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≅
      (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫
        (((((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A)))) ≫
              assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (d.dual ⊗ A))) ≫ assocInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual (d.dual ⊗ A)) ≫
            (braid (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫
          (assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A) ≫
            (𝟙 d.dual ⊗ₘ (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫
              (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)))))))) :=
  whiskerLeftIso (((((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))))) ≪≫ (g1eBD28F5Aux1 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))))).symm (((((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))))

/-- G4's `g1eBD28F5` is its core under thirteen whiskers and `tlComp₂₂ A`. -/
theorem stg28_g1eBD28F5_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eBD28F5 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (stg28_g1eBD28F5Core d M N P)) _ ≪≫ α_ _ _ _)))))))))))))) := rfl

/-- **Item x5 (to prove)**: the core of `g1eBD28F5`, reversed, is the box across the nested crossing for the pair
`(A, A* ⊗ (A ⊗ A*))`, `z = A*`, `T = A* ⊗ A`, `E_r = (U ⊗ a•) ⊙ a•`, `E'_r = a ⊙ (U ⊗ a)`. -/
theorem stg28_g1eBD28F5Core_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (stg28_g1eBD28F5Core d M N P).symm =
      boxOverTNest P d.dual (d.dual ⊗ A)
        ((𝟙 d.dual ⊗ₘ assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A)))
        (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))) := by
  rw [stg28_g1eBD28F5Core]
  simp only [Iso.trans_symm, Iso.symm_symm_eq, whiskerRightIso_symm_eq, whiskerLeftIso_symm_eq, Iso.trans_assoc]
  rw [stg28_g1eBD28F5Aux1_eq]
  exact (boxOverTNest_eq_transport P d.dual A d.dual d.dual d.dual A).symm

/-- `(tlComp₂₂ A core)⁻¹` is the lifted `boxOverTNest` (X5b's `g1eBD28F5Core_eq` with `tlComp₂₂_symm`). -/
theorem stg28_tlComp₂₂_inv_core (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (tlComp₂₂ A (stg28_g1eBD28F5Core d M N P)).inv =
      (tlComp₂₂ A (boxOverTNest P d.dual (d.dual ⊗ A)
        ((𝟙 d.dual ⊗ₘ assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A)))
        (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))))).hom := by
  rw [← stg28_g1eBD28F5Core_eq, tlComp₂₂_symm]; rfl

section Stg28Shape
universe w₁ v₁ u₁ w₂ v₂ u₂
variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {D : Type u₂} [Bicategory.{w₂, v₂} D] (F : C ⥤ᵖ D)
variable {S₀ S₁ T N₁ N₂ N₅ M₁ M₂ M₃ M₄ K₆ : C}
  {a : S₀ ⟶ S₁} {b : S₁ ⟶ T} {a' : S₀ ⟶ N₁} {b' : N₁ ⟶ N₂} {c' : N₂ ⟶ T}
  {u₁ : N₂ ⟶ N₂} {u₂ : N₂ ⟶ N₂} {u₃ : N₂ ⟶ T} {o₁ : N₂ ⟶ N₅} {o₂ : N₅ ⟶ N₂}
  {v₁ : S₁ ⟶ M₁} {v₂ : M₁ ⟶ M₂} {v₃ : M₂ ⟶ T} {p₁ : S₁ ⟶ M₃} {p₂ : M₃ ⟶ M₁}
  {p₁' : S₀ ⟶ M₄} {a₂ : M₄ ⟶ M₃} {p₂' : M₄ ⟶ S₀} {a₃ : S₀ ⟶ M₁} {v₂' : S₀ ⟶ S₀} {a₄ : S₀ ⟶ M₂}
  {w₅ : N₁ ⟶ N₁} {n₆ : M₄ ⟶ K₆} {q₆ : K₆ ⟶ N₁} {q₇ : N₁ ⟶ K₆} {b₉ : K₆ ⟶ N₅}
  (ESOZ : a ≫ b ≅ a' ≫ b' ≫ c') (fz : u₁ ≫ u₂ ≫ u₃ ≅ c') (oz : u₁ ≅ o₁ ≫ o₂)
  (fT : v₁ ≫ v₂ ≫ v₃ ≅ b) (oT : v₁ ≅ p₁ ≫ p₂) (s₁ : a ≫ p₁ ≅ p₁' ≫ a₂) (s₂ : a₂ ≫ p₂ ≅ p₂' ≫ a₃)
  (s₃ : a₃ ≫ v₂ ≅ v₂' ≫ a₄) (ESO : a₄ ≫ v₃ ≅ a' ≫ b' ≫ u₃) (s₅ : v₂' ≫ a' ≅ a' ≫ w₅)
  (s₆ : n₆ ≫ q₆ ≅ p₂' ≫ a') (s₇ : a' ≫ q₇ ≅ p₁' ≫ n₆) (s₈ : b' ≫ u₂ ≅ w₅ ≫ b') (s₉ : b₉ ≫ o₂ ≅ q₆ ≫ b')
  (s₁₀ : b' ≫ o₁ ≅ q₇ ≫ b₉)

/-- A pseudofunctor on the left side of the core (mixed bracketing: prefix letters as nested left whiskers, suffix
letters as nested right whiskers): the lifted cells are `F.map₂` of the bare composite between the total splittings. -/
theorem stg28_shape_L' :
    (F.mapComp a b).inv ≫ F.map₂ ESOZ.hom ≫ (F.mapComp a' (b' ≫ c')).hom ≫ F.map a' ◁ (F.mapComp b' c').hom ≫
      F.map a' ◁ F.map b' ◁ (F.map₂ fz.inv ≫ (F.mapComp u₁ (u₂ ≫ u₃)).hom ≫ F.map u₁ ◁ (F.mapComp u₂ u₃).hom ≫
        (F.map₂ oz.hom ≫ (F.mapComp o₁ o₂).hom) ▷ (F.map u₂ ≫ F.map u₃) ≫
        (α_ (F.map o₁) (F.map o₂) (F.map u₂ ≫ F.map u₃)).hom) =
    (F.mapComp a b).inv ≫
      F.map₂ (ESOZ.hom ≫ a' ◁ b' ◁ fz.inv ≫ a' ◁ b' ◁ (α_ u₁ u₂ u₃).inv ≫ a' ◁ b' ◁ ((oz.hom ▷ u₂) ▷ u₃) ≫
        a' ◁ b' ◁ (α_ (o₁ ≫ o₂) u₂ u₃).hom) ≫
      (F.mapComp a' (b' ≫ ((o₁ ≫ o₂) ≫ (u₂ ≫ u₃)))).hom ≫
      F.map a' ◁ ((F.mapComp b' ((o₁ ≫ o₂) ≫ (u₂ ≫ u₃))).hom ≫
        F.map b' ◁ ((F.mapComp (o₁ ≫ o₂) (u₂ ≫ u₃)).hom ≫ F.map (o₁ ≫ o₂) ◁ (F.mapComp u₂ u₃).hom ≫
          (F.mapComp o₁ o₂).hom ▷ (F.map u₂ ≫ F.map u₃) ≫
          (α_ (F.map o₁) (F.map o₂) (F.map u₂ ≫ F.map u₃)).hom)) := by
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_associator, Pseudofunctor.map₂_associator_inv, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.hom_inv_id_assoc, whiskerLeft_comp, comp_whiskerRight]
  simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, ← comp_whiskerRight_assoc, ← comp_whiskerRight,
    Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Iso.hom_inv_id, whiskerLeft_id, id_whiskerRight,
    Category.id_comp, Category.comp_id]
  bicategory

set_option maxRecDepth 20000 in
/-- A pseudofunctor on the right side of the core (same conventions as `stg28_shape_L'`). -/
theorem stg28_shape_R' :
    F.map a ◁ (F.map₂ fT.inv ≫ (F.mapComp v₁ (v₂ ≫ v₃)).hom ≫ F.map v₁ ◁ (F.mapComp v₂ v₃).hom ≫
        (F.map₂ oT.hom ≫ (F.mapComp p₁ p₂).hom) ▷ (F.map v₂ ≫ F.map v₃) ≫
        (α_ (F.map p₁) (F.map p₂) (F.map v₂ ≫ F.map v₃)).hom) ≫
      (α_ (F.map a) (F.map p₁) (F.map p₂ ≫ F.map v₂ ≫ F.map v₃)).inv ≫
      ((F.mapComp a p₁).inv ≫ F.map₂ s₁.hom ≫ (F.mapComp p₁' a₂).hom) ▷ (F.map p₂ ≫ F.map v₂ ≫ F.map v₃) ≫
      (α_ (F.map p₁') (F.map a₂) (F.map p₂ ≫ F.map v₂ ≫ F.map v₃)).hom ≫
      F.map p₁' ◁ ((α_ (F.map a₂) (F.map p₂) (F.map v₂ ≫ F.map v₃)).inv ≫
        ((F.mapComp a₂ p₂).inv ≫ F.map₂ s₂.hom ≫ (F.mapComp p₂' a₃).hom) ▷ (F.map v₂ ≫ F.map v₃) ≫
        (α_ (F.map p₂') (F.map a₃) (F.map v₂ ≫ F.map v₃)).hom) ≫
      F.map p₁' ◁ F.map p₂' ◁ ((α_ (F.map a₃) (F.map v₂) (F.map v₃)).inv ≫
        ((F.mapComp a₃ v₂).inv ≫ F.map₂ s₃.hom ≫ (F.mapComp v₂' a₄).hom) ▷ F.map v₃ ≫
        (α_ (F.map v₂') (F.map a₄) (F.map v₃)).hom) ≫
      F.map p₁' ◁ F.map p₂' ◁ F.map v₂' ◁ ((F.mapComp a₄ v₃).inv ≫ F.map₂ ESO.hom ≫
        (F.mapComp a' (b' ≫ u₃)).hom ≫ F.map a' ◁ (F.mapComp b' u₃).hom) ≫
      F.map p₁' ◁ F.map p₂' ◁ ((α_ (F.map v₂') (F.map a') (F.map b' ≫ F.map u₃)).inv ≫
        ((F.mapComp v₂' a').inv ≫ F.map₂ s₅.hom ≫ (F.mapComp a' w₅).hom) ▷ (F.map b' ≫ F.map u₃) ≫
        (α_ (F.map a') (F.map w₅) (F.map b' ≫ F.map u₃)).hom) ≫
      F.map p₁' ◁ ((α_ (F.map p₂') (F.map a') (F.map w₅ ≫ F.map b' ≫ F.map u₃)).inv ≫
        ((F.mapComp p₂' a').inv ≫ F.map₂ s₆.inv ≫ (F.mapComp n₆ q₆).hom) ▷ (F.map w₅ ≫ F.map b' ≫ F.map u₃) ≫
        (α_ (F.map n₆) (F.map q₆) (F.map w₅ ≫ F.map b' ≫ F.map u₃)).hom) ≫
      (α_ (F.map p₁') (F.map n₆) (F.map q₆ ≫ F.map w₅ ≫ F.map b' ≫ F.map u₃)).inv ≫
      ((F.mapComp p₁' n₆).inv ≫ F.map₂ s₇.inv ≫ (F.mapComp a' q₇).hom) ▷
        (F.map q₆ ≫ F.map w₅ ≫ F.map b' ≫ F.map u₃) ≫
      (α_ (F.map a') (F.map q₇) (F.map q₆ ≫ F.map w₅ ≫ F.map b' ≫ F.map u₃)).hom ≫
      F.map a' ◁ (F.map q₇ ◁ F.map q₆ ◁ ((α_ (F.map w₅) (F.map b') (F.map u₃)).inv ≫
          ((F.mapComp w₅ b').inv ≫ F.map₂ s₈.inv ≫ (F.mapComp b' u₂).hom) ▷ F.map u₃ ≫
          (α_ (F.map b') (F.map u₂) (F.map u₃)).hom) ≫
        F.map q₇ ◁ ((α_ (F.map q₆) (F.map b') (F.map u₂ ≫ F.map u₃)).inv ≫
          ((F.mapComp q₆ b').inv ≫ F.map₂ s₉.inv ≫ (F.mapComp b₉ o₂).hom) ▷ (F.map u₂ ≫ F.map u₃) ≫
          (α_ (F.map b₉) (F.map o₂) (F.map u₂ ≫ F.map u₃)).hom) ≫
        (α_ (F.map q₇) (F.map b₉) (F.map o₂ ≫ F.map u₂ ≫ F.map u₃)).inv ≫
        ((F.mapComp q₇ b₉).inv ≫ F.map₂ s₁₀.inv ≫ (F.mapComp b' o₁).hom) ▷ (F.map o₂ ≫ F.map u₂ ≫ F.map u₃) ≫
        (α_ (F.map b') (F.map o₁) (F.map o₂ ≫ F.map u₂ ≫ F.map u₃)).hom) =
    (F.mapComp a b).inv ≫
      F.map₂ (a ◁ fT.inv ≫ a ◁ (α_ v₁ v₂ v₃).inv ≫ a ◁ ((oT.hom ▷ v₂) ▷ v₃) ≫
        (α_ a ((p₁ ≫ p₂) ≫ v₂) v₃).inv ≫ (α_ a (p₁ ≫ p₂) v₂).inv ▷ v₃ ≫ ((α_ a p₁ p₂).inv ▷ v₂) ▷ v₃ ≫
        ((s₁.hom ▷ p₂) ▷ v₂) ▷ v₃ ≫
        ((α_ p₁' a₂ p₂).hom ▷ v₂) ▷ v₃ ≫ (α_ p₁' (a₂ ≫ p₂) v₂).hom ▷ v₃ ≫ (α_ p₁' ((a₂ ≫ p₂) ≫ v₂) v₃).hom ≫
        p₁' ◁ ((s₂.hom ▷ v₂) ▷ v₃) ≫
        p₁' ◁ ((α_ p₂' a₃ v₂).hom ▷ v₃) ≫ p₁' ◁ (α_ p₂' (a₃ ≫ v₂) v₃).hom ≫
        p₁' ◁ p₂' ◁ (s₃.hom ▷ v₃) ≫
        p₁' ◁ p₂' ◁ (α_ v₂' a₄ v₃).hom ≫
        p₁' ◁ p₂' ◁ v₂' ◁ ESO.hom ≫
        p₁' ◁ p₂' ◁ v₂' ◁ (α_ a' b' u₃).inv ≫ p₁' ◁ p₂' ◁ (α_ v₂' (a' ≫ b') u₃).inv ≫
        p₁' ◁ p₂' ◁ ((α_ v₂' a' b').inv ▷ u₃) ≫
        p₁' ◁ p₂' ◁ ((s₅.hom ▷ b') ▷ u₃) ≫
        p₁' ◁ (α_ p₂' ((a' ≫ w₅) ≫ b') u₃).inv ≫ p₁' ◁ ((α_ p₂' (a' ≫ w₅) b').inv ▷ u₃) ≫
        p₁' ◁ (((α_ p₂' a' w₅).inv ▷ b') ▷ u₃) ≫
        p₁' ◁ (((s₆.inv ▷ w₅) ▷ b') ▷ u₃) ≫
        (α_ p₁' (((n₆ ≫ q₆) ≫ w₅) ≫ b') u₃).inv ≫ (α_ p₁' ((n₆ ≫ q₆) ≫ w₅) b').inv ▷ u₃ ≫
        ((α_ p₁' (n₆ ≫ q₆) w₅).inv ▷ b') ▷ u₃ ≫ (((α_ p₁' n₆ q₆).inv ▷ w₅) ▷ b') ▷ u₃ ≫
        (((s₇.inv ▷ q₆) ▷ w₅) ▷ b') ▷ u₃ ≫
        (((α_ a' q₇ q₆).hom ▷ w₅) ▷ b') ▷ u₃ ≫ ((α_ a' (q₇ ≫ q₆) w₅).hom ▷ b') ▷ u₃ ≫
        (α_ a' ((q₇ ≫ q₆) ≫ w₅) b').hom ▷ u₃ ≫ (α_ a' (((q₇ ≫ q₆) ≫ w₅) ≫ b') u₃).hom ≫
        a' ◁ (((α_ q₇ q₆ w₅).hom ▷ b') ▷ u₃) ≫ a' ◁ ((α_ q₇ (q₆ ≫ w₅) b').hom ▷ u₃) ≫
        a' ◁ (α_ q₇ ((q₆ ≫ w₅) ≫ b') u₃).hom ≫
        a' ◁ q₇ ◁ ((α_ q₆ w₅ b').hom ▷ u₃) ≫ a' ◁ q₇ ◁ (α_ q₆ (w₅ ≫ b') u₃).hom ≫
        a' ◁ q₇ ◁ q₆ ◁ (s₈.inv ▷ u₃) ≫
        a' ◁ q₇ ◁ (α_ q₆ (b' ≫ u₂) u₃).inv ≫ a' ◁ q₇ ◁ ((α_ q₆ b' u₂).inv ▷ u₃) ≫
        a' ◁ q₇ ◁ ((s₉.inv ▷ u₂) ▷ u₃) ≫
        a' ◁ (α_ q₇ ((b₉ ≫ o₂) ≫ u₂) u₃).inv ≫ a' ◁ ((α_ q₇ (b₉ ≫ o₂) u₂).inv ▷ u₃) ≫
        a' ◁ (((α_ q₇ b₉ o₂).inv ▷ u₂) ▷ u₃) ≫
        a' ◁ (((s₁₀.inv ▷ o₂) ▷ u₂) ▷ u₃) ≫
        a' ◁ (((α_ b' o₁ o₂).hom ▷ u₂) ▷ u₃) ≫ a' ◁ ((α_ b' (o₁ ≫ o₂) u₂).hom ▷ u₃) ≫
        a' ◁ (α_ b' ((o₁ ≫ o₂) ≫ u₂) u₃).hom ≫ a' ◁ b' ◁ (α_ (o₁ ≫ o₂) u₂ u₃).hom) ≫
      (F.mapComp a' (b' ≫ ((o₁ ≫ o₂) ≫ (u₂ ≫ u₃)))).hom ≫
      F.map a' ◁ ((F.mapComp b' ((o₁ ≫ o₂) ≫ (u₂ ≫ u₃))).hom ≫
        F.map b' ◁ ((F.mapComp (o₁ ≫ o₂) (u₂ ≫ u₃)).hom ≫ F.map (o₁ ≫ o₂) ◁ (F.mapComp u₂ u₃).hom ≫
          (F.mapComp o₁ o₂).hom ▷ (F.map u₂ ≫ F.map u₃) ≫
          (α_ (F.map o₁) (F.map o₂) (F.map u₂ ≫ F.map u₃)).hom)) := by
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_associator, Pseudofunctor.map₂_associator_inv, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.hom_inv_id_assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory_nf
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_id,
    id_whiskerRight, Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, ← comp_whiskerRight_assoc, ← comp_whiskerRight,
    Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Iso.hom_inv_id, whiskerLeft_id, id_whiskerRight,
    Category.id_comp, Category.comp_id]
  bicategory

end Stg28Shape

section Stg28Lift

variable (W : B) {S₀ S₁ T N₁ N₂ N₅ M₁ M₂ M₃ M₄ K₆ : B}
  {a : S₀ ⟶ S₁} {b : S₁ ⟶ T} {a' : S₀ ⟶ N₁} {b' : N₁ ⟶ N₂} {c' : N₂ ⟶ T}
  {u₁ : N₂ ⟶ N₂} {u₂ : N₂ ⟶ N₂} {u₃ : N₂ ⟶ T} {o₁ : N₂ ⟶ N₅} {o₂ : N₅ ⟶ N₂}
  {v₁ : S₁ ⟶ M₁} {v₂ : M₁ ⟶ M₂} {v₃ : M₂ ⟶ T} {p₁ : S₁ ⟶ M₃} {p₂ : M₃ ⟶ M₁}
  {p₁' : S₀ ⟶ M₄} {a₂ : M₄ ⟶ M₃} {p₂' : M₄ ⟶ S₀} {a₃ : S₀ ⟶ M₁} {v₂' : S₀ ⟶ S₀} {a₄ : S₀ ⟶ M₂}
  {w₅ : N₁ ⟶ N₁} {n₆ : M₄ ⟶ K₆} {q₆ : K₆ ⟶ N₁} {q₇ : N₁ ⟶ K₆} {b₉ : K₆ ⟶ N₅}
  {ESOZ : a ≫ b ≅ a' ≫ b' ≫ c'} {fz : u₁ ≫ u₂ ≫ u₃ ≅ c'} {oz : u₁ ≅ o₁ ≫ o₂}
  {fT : v₁ ≫ v₂ ≫ v₃ ≅ b} {oT : v₁ ≅ p₁ ≫ p₂} {s₁ : a ≫ p₁ ≅ p₁' ≫ a₂} {s₂ : a₂ ≫ p₂ ≅ p₂' ≫ a₃}
  {s₃ : a₃ ≫ v₂ ≅ v₂' ≫ a₄} {ESO : a₄ ≫ v₃ ≅ a' ≫ b' ≫ u₃} {s₅ : v₂' ≫ a' ≅ a' ≫ w₅}
  {s₆ : n₆ ≫ q₆ ≅ p₂' ≫ a'} {s₇ : a' ≫ q₇ ≅ p₁' ≫ n₆} {s₈ : b' ≫ u₂ ≅ w₅ ≫ b'} {s₉ : b₉ ≫ o₂ ≅ q₆ ≫ b'}
  {s₁₀ : b' ≫ o₁ ≅ q₇ ≫ b₉}

/-- (L0) the lifted left side of the core (no rest) is `U_W ⊗ −` of the bare left side between the end constraints
(`stg28_shape_L'` at `tensorLeft W`). -/
theorem stg28_L0 :
    (tlComp₂₃ W ESOZ).hom ≫ (𝟙 W ⊗ₘ a') ◁ (𝟙 W ⊗ₘ b') ◁
        ((tlComp₃₁ W fz).inv ≫ (tlComp₁₂ W oz).hom ▷ ((𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃)) ≫
          (α_ (𝟙 W ⊗ₘ o₁) (𝟙 W ⊗ₘ o₂) ((𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃))).hom) =
    (tensorLeftComp W a b).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (ESOZ.hom ≫ a' ◁ b' ◁ fz.inv ≫ a' ◁ b' ◁ (α_ u₁ u₂ u₃).inv ≫ a' ◁ b' ◁ ((oz.hom ▷ u₂) ▷ u₃) ≫
        a' ◁ b' ◁ (α_ (o₁ ≫ o₂) u₂ u₃).hom)) ≫
      (tensorLeftComp W a' (b' ≫ ((o₁ ≫ o₂) ≫ (u₂ ≫ u₃)))).inv ≫
      (𝟙 W ⊗ₘ a') ◁ ((tensorLeftComp W b' ((o₁ ≫ o₂) ≫ (u₂ ≫ u₃))).inv ≫
        (𝟙 W ⊗ₘ b') ◁ ((tensorLeftComp W (o₁ ≫ o₂) (u₂ ≫ u₃)).inv ≫
          (𝟙 W ⊗ₘ (o₁ ≫ o₂)) ◁ (tensorLeftComp W u₂ u₃).inv ≫
          (tensorLeftComp W o₁ o₂).inv ▷ ((𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃)) ≫
          (α_ (𝟙 W ⊗ₘ o₁) (𝟙 W ⊗ₘ o₂) ((𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃))).hom)) := by
  have h := stg28_shape_L' (tensorLeft W) ESOZ fz oz
  have e : ∀ {Y Y' Y'' : B} (f : Y ⟶ Y') (g : Y' ⟶ Y''),
      ((tensorLeft W).mapComp f g).hom = (tensorLeftComp W f g).inv := fun f g => by
    rw [tensorLeft_mapComp_eq]; rfl
  simp only [e, tensorLeft_mapComp_inv_eq, tensorLeft_map, tensorLeft_map₂] at h
  simp only [tlComp₁₂, tlComp₂₂, tlComp₂₃, tlComp₃₁, tensorLeftComp₃, tlWhisk, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
  exact h

set_option maxRecDepth 20000 in
/-- (R0) the lifted right side of the core (no rest) is `U_W ⊗ −` of the bare right side between the end constraints
(`stg28_shape_R'` at `tensorLeft W`). -/
theorem stg28_R0 :
    (𝟙 W ⊗ₘ a) ◁ ((tlComp₃₁ W fT).inv ≫ (tlComp₁₂ W oT).hom ▷ ((𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₃)) ≫
        (α_ (𝟙 W ⊗ₘ p₁) (𝟙 W ⊗ₘ p₂) ((𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₃))).hom) ≫
      (α_ (𝟙 W ⊗ₘ a) (𝟙 W ⊗ₘ p₁) ((𝟙 W ⊗ₘ p₂) ≫ (𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₃))).inv ≫
      (tlComp₂₂ W s₁).hom ▷ ((𝟙 W ⊗ₘ p₂) ≫ (𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₃)) ≫
      (α_ (𝟙 W ⊗ₘ p₁') (𝟙 W ⊗ₘ a₂) ((𝟙 W ⊗ₘ p₂) ≫ (𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₃))).hom ≫
      (𝟙 W ⊗ₘ p₁') ◁ ((α_ (𝟙 W ⊗ₘ a₂) (𝟙 W ⊗ₘ p₂) ((𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₃))).inv ≫
        (tlComp₂₂ W s₂).hom ▷ ((𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₃)) ≫
        (α_ (𝟙 W ⊗ₘ p₂') (𝟙 W ⊗ₘ a₃) ((𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₃))).hom) ≫
      (𝟙 W ⊗ₘ p₁') ◁ (𝟙 W ⊗ₘ p₂') ◁ ((α_ (𝟙 W ⊗ₘ a₃) (𝟙 W ⊗ₘ v₂) (𝟙 W ⊗ₘ v₃)).inv ≫
        (tlComp₂₂ W s₃).hom ▷ (𝟙 W ⊗ₘ v₃) ≫ (α_ (𝟙 W ⊗ₘ v₂') (𝟙 W ⊗ₘ a₄) (𝟙 W ⊗ₘ v₃)).hom) ≫
      (𝟙 W ⊗ₘ p₁') ◁ (𝟙 W ⊗ₘ p₂') ◁ (𝟙 W ⊗ₘ v₂') ◁ (tlComp₂₃ W ESO).hom ≫
      (𝟙 W ⊗ₘ p₁') ◁ (𝟙 W ⊗ₘ p₂') ◁ ((α_ (𝟙 W ⊗ₘ v₂') (𝟙 W ⊗ₘ a') ((𝟙 W ⊗ₘ b') ≫ (𝟙 W ⊗ₘ u₃))).inv ≫
        (tlComp₂₂ W s₅).hom ▷ ((𝟙 W ⊗ₘ b') ≫ (𝟙 W ⊗ₘ u₃)) ≫
        (α_ (𝟙 W ⊗ₘ a') (𝟙 W ⊗ₘ w₅) ((𝟙 W ⊗ₘ b') ≫ (𝟙 W ⊗ₘ u₃))).hom) ≫
      (𝟙 W ⊗ₘ p₁') ◁ ((α_ (𝟙 W ⊗ₘ p₂') (𝟙 W ⊗ₘ a') ((𝟙 W ⊗ₘ w₅) ≫ (𝟙 W ⊗ₘ b') ≫ (𝟙 W ⊗ₘ u₃))).inv ≫
        (tlComp₂₂ W s₆).inv ▷ ((𝟙 W ⊗ₘ w₅) ≫ (𝟙 W ⊗ₘ b') ≫ (𝟙 W ⊗ₘ u₃)) ≫
        (α_ (𝟙 W ⊗ₘ n₆) (𝟙 W ⊗ₘ q₆) ((𝟙 W ⊗ₘ w₅) ≫ (𝟙 W ⊗ₘ b') ≫ (𝟙 W ⊗ₘ u₃))).hom) ≫
      (α_ (𝟙 W ⊗ₘ p₁') (𝟙 W ⊗ₘ n₆) ((𝟙 W ⊗ₘ q₆) ≫ (𝟙 W ⊗ₘ w₅) ≫ (𝟙 W ⊗ₘ b') ≫ (𝟙 W ⊗ₘ u₃))).inv ≫
      (tlComp₂₂ W s₇).inv ▷ ((𝟙 W ⊗ₘ q₆) ≫ (𝟙 W ⊗ₘ w₅) ≫ (𝟙 W ⊗ₘ b') ≫ (𝟙 W ⊗ₘ u₃)) ≫
      (α_ (𝟙 W ⊗ₘ a') (𝟙 W ⊗ₘ q₇) ((𝟙 W ⊗ₘ q₆) ≫ (𝟙 W ⊗ₘ w₅) ≫ (𝟙 W ⊗ₘ b') ≫ (𝟙 W ⊗ₘ u₃))).hom ≫
      (𝟙 W ⊗ₘ a') ◁ ((𝟙 W ⊗ₘ q₇) ◁ (𝟙 W ⊗ₘ q₆) ◁ ((α_ (𝟙 W ⊗ₘ w₅) (𝟙 W ⊗ₘ b') (𝟙 W ⊗ₘ u₃)).inv ≫
          (tlComp₂₂ W s₈).inv ▷ (𝟙 W ⊗ₘ u₃) ≫ (α_ (𝟙 W ⊗ₘ b') (𝟙 W ⊗ₘ u₂) (𝟙 W ⊗ₘ u₃)).hom) ≫
        (𝟙 W ⊗ₘ q₇) ◁ ((α_ (𝟙 W ⊗ₘ q₆) (𝟙 W ⊗ₘ b') ((𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃))).inv ≫
          (tlComp₂₂ W s₉).inv ▷ ((𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃)) ≫
          (α_ (𝟙 W ⊗ₘ b₉) (𝟙 W ⊗ₘ o₂) ((𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃))).hom) ≫
        (α_ (𝟙 W ⊗ₘ q₇) (𝟙 W ⊗ₘ b₉) ((𝟙 W ⊗ₘ o₂) ≫ (𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃))).inv ≫
        (tlComp₂₂ W s₁₀).inv ▷ ((𝟙 W ⊗ₘ o₂) ≫ (𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃)) ≫
        (α_ (𝟙 W ⊗ₘ b') (𝟙 W ⊗ₘ o₁) ((𝟙 W ⊗ₘ o₂) ≫ (𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃))).hom) =
    (tensorLeftComp W a b).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (a ◁ fT.inv ≫ a ◁ (α_ v₁ v₂ v₃).inv ≫ a ◁ ((oT.hom ▷ v₂) ▷ v₃) ≫
        (α_ a ((p₁ ≫ p₂) ≫ v₂) v₃).inv ≫ (α_ a (p₁ ≫ p₂) v₂).inv ▷ v₃ ≫ ((α_ a p₁ p₂).inv ▷ v₂) ▷ v₃ ≫
        ((s₁.hom ▷ p₂) ▷ v₂) ▷ v₃ ≫
        ((α_ p₁' a₂ p₂).hom ▷ v₂) ▷ v₃ ≫ (α_ p₁' (a₂ ≫ p₂) v₂).hom ▷ v₃ ≫ (α_ p₁' ((a₂ ≫ p₂) ≫ v₂) v₃).hom ≫
        p₁' ◁ ((s₂.hom ▷ v₂) ▷ v₃) ≫
        p₁' ◁ ((α_ p₂' a₃ v₂).hom ▷ v₃) ≫ p₁' ◁ (α_ p₂' (a₃ ≫ v₂) v₃).hom ≫
        p₁' ◁ p₂' ◁ (s₃.hom ▷ v₃) ≫
        p₁' ◁ p₂' ◁ (α_ v₂' a₄ v₃).hom ≫
        p₁' ◁ p₂' ◁ v₂' ◁ ESO.hom ≫
        p₁' ◁ p₂' ◁ v₂' ◁ (α_ a' b' u₃).inv ≫ p₁' ◁ p₂' ◁ (α_ v₂' (a' ≫ b') u₃).inv ≫
        p₁' ◁ p₂' ◁ ((α_ v₂' a' b').inv ▷ u₃) ≫
        p₁' ◁ p₂' ◁ ((s₅.hom ▷ b') ▷ u₃) ≫
        p₁' ◁ (α_ p₂' ((a' ≫ w₅) ≫ b') u₃).inv ≫ p₁' ◁ ((α_ p₂' (a' ≫ w₅) b').inv ▷ u₃) ≫
        p₁' ◁ (((α_ p₂' a' w₅).inv ▷ b') ▷ u₃) ≫
        p₁' ◁ (((s₆.inv ▷ w₅) ▷ b') ▷ u₃) ≫
        (α_ p₁' (((n₆ ≫ q₆) ≫ w₅) ≫ b') u₃).inv ≫ (α_ p₁' ((n₆ ≫ q₆) ≫ w₅) b').inv ▷ u₃ ≫
        ((α_ p₁' (n₆ ≫ q₆) w₅).inv ▷ b') ▷ u₃ ≫ (((α_ p₁' n₆ q₆).inv ▷ w₅) ▷ b') ▷ u₃ ≫
        (((s₇.inv ▷ q₆) ▷ w₅) ▷ b') ▷ u₃ ≫
        (((α_ a' q₇ q₆).hom ▷ w₅) ▷ b') ▷ u₃ ≫ ((α_ a' (q₇ ≫ q₆) w₅).hom ▷ b') ▷ u₃ ≫
        (α_ a' ((q₇ ≫ q₆) ≫ w₅) b').hom ▷ u₃ ≫ (α_ a' (((q₇ ≫ q₆) ≫ w₅) ≫ b') u₃).hom ≫
        a' ◁ (((α_ q₇ q₆ w₅).hom ▷ b') ▷ u₃) ≫ a' ◁ ((α_ q₇ (q₆ ≫ w₅) b').hom ▷ u₃) ≫
        a' ◁ (α_ q₇ ((q₆ ≫ w₅) ≫ b') u₃).hom ≫
        a' ◁ q₇ ◁ ((α_ q₆ w₅ b').hom ▷ u₃) ≫ a' ◁ q₇ ◁ (α_ q₆ (w₅ ≫ b') u₃).hom ≫
        a' ◁ q₇ ◁ q₆ ◁ (s₈.inv ▷ u₃) ≫
        a' ◁ q₇ ◁ (α_ q₆ (b' ≫ u₂) u₃).inv ≫ a' ◁ q₇ ◁ ((α_ q₆ b' u₂).inv ▷ u₃) ≫
        a' ◁ q₇ ◁ ((s₉.inv ▷ u₂) ▷ u₃) ≫
        a' ◁ (α_ q₇ ((b₉ ≫ o₂) ≫ u₂) u₃).inv ≫ a' ◁ ((α_ q₇ (b₉ ≫ o₂) u₂).inv ▷ u₃) ≫
        a' ◁ (((α_ q₇ b₉ o₂).inv ▷ u₂) ▷ u₃) ≫
        a' ◁ (((s₁₀.inv ▷ o₂) ▷ u₂) ▷ u₃) ≫
        a' ◁ (((α_ b' o₁ o₂).hom ▷ u₂) ▷ u₃) ≫ a' ◁ ((α_ b' (o₁ ≫ o₂) u₂).hom ▷ u₃) ≫
        a' ◁ (α_ b' ((o₁ ≫ o₂) ≫ u₂) u₃).hom ≫ a' ◁ b' ◁ (α_ (o₁ ≫ o₂) u₂ u₃).hom)) ≫
      (tensorLeftComp W a' (b' ≫ ((o₁ ≫ o₂) ≫ (u₂ ≫ u₃)))).inv ≫
      (𝟙 W ⊗ₘ a') ◁ ((tensorLeftComp W b' ((o₁ ≫ o₂) ≫ (u₂ ≫ u₃))).inv ≫
        (𝟙 W ⊗ₘ b') ◁ ((tensorLeftComp W (o₁ ≫ o₂) (u₂ ≫ u₃)).inv ≫
          (𝟙 W ⊗ₘ (o₁ ≫ o₂)) ◁ (tensorLeftComp W u₂ u₃).inv ≫
          (tensorLeftComp W o₁ o₂).inv ▷ ((𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃)) ≫
          (α_ (𝟙 W ⊗ₘ o₁) (𝟙 W ⊗ₘ o₂) ((𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃))).hom)) := by
  have h := stg28_shape_R' (tensorLeft W) fT oT s₁ s₂ s₃ ESO s₅ s₆ s₇ s₈ s₉ s₁₀
  have e : ∀ {Y Y' Y'' : B} (f : Y ⟶ Y') (g : Y' ⟶ Y''),
      ((tensorLeft W).mapComp f g).hom = (tensorLeftComp W f g).inv := fun f g => by
    rw [tensorLeft_mapComp_eq]; rfl
  simp only [e, tensorLeft_mapComp_inv_eq, tensorLeft_map, tensorLeft_map₂] at h
  simp only [tlComp₁₂, tlComp₂₂, tlComp₂₃, tlComp₃₁, tensorLeftComp₃, tlWhisk, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
  exact h

set_option maxRecDepth 20000 in
/-- **The bare core lifted through `U_W ⊗ −` and whiskered by the rest `r`**: from the bare identity in its hom-level
canonical form (prefix letters as nested left whiskers, suffix letters as nested right whiskers) to the hom-level stage
square. -/
theorem stg28_lift {Y : B} (r : W ⊗ T ⟶ Y)
    (H : ESOZ.hom ≫ a' ◁ b' ◁ fz.inv ≫ a' ◁ b' ◁ (α_ u₁ u₂ u₃).inv ≫ a' ◁ b' ◁ ((oz.hom ▷ u₂) ▷ u₃) ≫
        a' ◁ b' ◁ (α_ (o₁ ≫ o₂) u₂ u₃).hom =
      a ◁ fT.inv ≫ a ◁ (α_ v₁ v₂ v₃).inv ≫ a ◁ ((oT.hom ▷ v₂) ▷ v₃) ≫
        (α_ a ((p₁ ≫ p₂) ≫ v₂) v₃).inv ≫ (α_ a (p₁ ≫ p₂) v₂).inv ▷ v₃ ≫ ((α_ a p₁ p₂).inv ▷ v₂) ▷ v₃ ≫
        ((s₁.hom ▷ p₂) ▷ v₂) ▷ v₃ ≫
        ((α_ p₁' a₂ p₂).hom ▷ v₂) ▷ v₃ ≫ (α_ p₁' (a₂ ≫ p₂) v₂).hom ▷ v₃ ≫ (α_ p₁' ((a₂ ≫ p₂) ≫ v₂) v₃).hom ≫
        p₁' ◁ ((s₂.hom ▷ v₂) ▷ v₃) ≫
        p₁' ◁ ((α_ p₂' a₃ v₂).hom ▷ v₃) ≫ p₁' ◁ (α_ p₂' (a₃ ≫ v₂) v₃).hom ≫
        p₁' ◁ p₂' ◁ (s₃.hom ▷ v₃) ≫
        p₁' ◁ p₂' ◁ (α_ v₂' a₄ v₃).hom ≫
        p₁' ◁ p₂' ◁ v₂' ◁ ESO.hom ≫
        p₁' ◁ p₂' ◁ v₂' ◁ (α_ a' b' u₃).inv ≫ p₁' ◁ p₂' ◁ (α_ v₂' (a' ≫ b') u₃).inv ≫
        p₁' ◁ p₂' ◁ ((α_ v₂' a' b').inv ▷ u₃) ≫
        p₁' ◁ p₂' ◁ ((s₅.hom ▷ b') ▷ u₃) ≫
        p₁' ◁ (α_ p₂' ((a' ≫ w₅) ≫ b') u₃).inv ≫ p₁' ◁ ((α_ p₂' (a' ≫ w₅) b').inv ▷ u₃) ≫
        p₁' ◁ (((α_ p₂' a' w₅).inv ▷ b') ▷ u₃) ≫
        p₁' ◁ (((s₆.inv ▷ w₅) ▷ b') ▷ u₃) ≫
        (α_ p₁' (((n₆ ≫ q₆) ≫ w₅) ≫ b') u₃).inv ≫ (α_ p₁' ((n₆ ≫ q₆) ≫ w₅) b').inv ▷ u₃ ≫
        ((α_ p₁' (n₆ ≫ q₆) w₅).inv ▷ b') ▷ u₃ ≫ (((α_ p₁' n₆ q₆).inv ▷ w₅) ▷ b') ▷ u₃ ≫
        (((s₇.inv ▷ q₆) ▷ w₅) ▷ b') ▷ u₃ ≫
        (((α_ a' q₇ q₆).hom ▷ w₅) ▷ b') ▷ u₃ ≫ ((α_ a' (q₇ ≫ q₆) w₅).hom ▷ b') ▷ u₃ ≫
        (α_ a' ((q₇ ≫ q₆) ≫ w₅) b').hom ▷ u₃ ≫ (α_ a' (((q₇ ≫ q₆) ≫ w₅) ≫ b') u₃).hom ≫
        a' ◁ (((α_ q₇ q₆ w₅).hom ▷ b') ▷ u₃) ≫ a' ◁ ((α_ q₇ (q₆ ≫ w₅) b').hom ▷ u₃) ≫
        a' ◁ (α_ q₇ ((q₆ ≫ w₅) ≫ b') u₃).hom ≫
        a' ◁ q₇ ◁ ((α_ q₆ w₅ b').hom ▷ u₃) ≫ a' ◁ q₇ ◁ (α_ q₆ (w₅ ≫ b') u₃).hom ≫
        a' ◁ q₇ ◁ q₆ ◁ (s₈.inv ▷ u₃) ≫
        a' ◁ q₇ ◁ (α_ q₆ (b' ≫ u₂) u₃).inv ≫ a' ◁ q₇ ◁ ((α_ q₆ b' u₂).inv ▷ u₃) ≫
        a' ◁ q₇ ◁ ((s₉.inv ▷ u₂) ▷ u₃) ≫
        a' ◁ (α_ q₇ ((b₉ ≫ o₂) ≫ u₂) u₃).inv ≫ a' ◁ ((α_ q₇ (b₉ ≫ o₂) u₂).inv ▷ u₃) ≫
        a' ◁ (((α_ q₇ b₉ o₂).inv ▷ u₂) ▷ u₃) ≫
        a' ◁ (((s₁₀.inv ▷ o₂) ▷ u₂) ▷ u₃) ≫
        a' ◁ (((α_ b' o₁ o₂).hom ▷ u₂) ▷ u₃) ≫ a' ◁ ((α_ b' (o₁ ≫ o₂) u₂).hom ▷ u₃) ≫
        a' ◁ (α_ b' ((o₁ ≫ o₂) ≫ u₂) u₃).hom ≫ a' ◁ b' ◁ (α_ (o₁ ≫ o₂) u₂ u₃).hom) :
    (α_ (𝟙 W ⊗ₘ a) (𝟙 W ⊗ₘ b) r).inv ≫ (tlComp₂₃ W ESOZ).hom ▷ r ≫
      (α_ (𝟙 W ⊗ₘ a') ((𝟙 W ⊗ₘ b') ≫ (𝟙 W ⊗ₘ c')) r).hom ≫
      (𝟙 W ⊗ₘ a') ◁ ((α_ (𝟙 W ⊗ₘ b') (𝟙 W ⊗ₘ c') r).hom ≫
        (𝟙 W ⊗ₘ b') ◁ ((tlComp₃₁ W fz).inv ▷ r ≫ (α_ (𝟙 W ⊗ₘ u₁) ((𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃)) r).hom ≫
          (𝟙 W ⊗ₘ u₁) ◁ (α_ (𝟙 W ⊗ₘ u₂) (𝟙 W ⊗ₘ u₃) r).hom ≫
          (tlComp₁₂ W oz).hom ▷ ((𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃) ≫ r) ≫
          (α_ (𝟙 W ⊗ₘ o₁) (𝟙 W ⊗ₘ o₂) ((𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃) ≫ r)).hom)) =
    (𝟙 W ⊗ₘ a) ◁ ((tlComp₃₁ W fT).inv ▷ r ≫ (α_ (𝟙 W ⊗ₘ v₁) ((𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₃)) r).hom ≫
        (𝟙 W ⊗ₘ v₁) ◁ (α_ (𝟙 W ⊗ₘ v₂) (𝟙 W ⊗ₘ v₃) r).hom) ≫
      (𝟙 W ⊗ₘ a) ◁ ((tlComp₁₂ W oT).hom ▷ ((𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₃) ≫ r) ≫
        (α_ (𝟙 W ⊗ₘ p₁) (𝟙 W ⊗ₘ p₂) ((𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₃) ≫ r)).hom) ≫
      (α_ (𝟙 W ⊗ₘ a) (𝟙 W ⊗ₘ p₁) ((𝟙 W ⊗ₘ p₂) ≫ (𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₃) ≫ r)).inv ≫
      (tlComp₂₂ W s₁).hom ▷ ((𝟙 W ⊗ₘ p₂) ≫ (𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₃) ≫ r) ≫
      (α_ (𝟙 W ⊗ₘ p₁') (𝟙 W ⊗ₘ a₂) ((𝟙 W ⊗ₘ p₂) ≫ (𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₃) ≫ r)).hom ≫
      (𝟙 W ⊗ₘ p₁') ◁ ((α_ (𝟙 W ⊗ₘ a₂) (𝟙 W ⊗ₘ p₂) ((𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₃) ≫ r)).inv ≫
        (tlComp₂₂ W s₂).hom ▷ ((𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₃) ≫ r) ≫
        (α_ (𝟙 W ⊗ₘ p₂') (𝟙 W ⊗ₘ a₃) ((𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₃) ≫ r)).hom) ≫
      (𝟙 W ⊗ₘ p₁') ◁ (𝟙 W ⊗ₘ p₂') ◁ ((α_ (𝟙 W ⊗ₘ a₃) (𝟙 W ⊗ₘ v₂) ((𝟙 W ⊗ₘ v₃) ≫ r)).inv ≫
        (tlComp₂₂ W s₃).hom ▷ ((𝟙 W ⊗ₘ v₃) ≫ r) ≫
        (α_ (𝟙 W ⊗ₘ v₂') (𝟙 W ⊗ₘ a₄) ((𝟙 W ⊗ₘ v₃) ≫ r)).hom) ≫
      (𝟙 W ⊗ₘ p₁') ◁ (𝟙 W ⊗ₘ p₂') ◁ (𝟙 W ⊗ₘ v₂') ◁ ((α_ (𝟙 W ⊗ₘ a₄) (𝟙 W ⊗ₘ v₃) r).inv ≫
        (tlComp₂₃ W ESO).hom ▷ r ≫ (α_ (𝟙 W ⊗ₘ a') ((𝟙 W ⊗ₘ b') ≫ (𝟙 W ⊗ₘ u₃)) r).hom ≫
        (𝟙 W ⊗ₘ a') ◁ (α_ (𝟙 W ⊗ₘ b') (𝟙 W ⊗ₘ u₃) r).hom) ≫
      (𝟙 W ⊗ₘ p₁') ◁ (𝟙 W ⊗ₘ p₂') ◁ ((α_ (𝟙 W ⊗ₘ v₂') (𝟙 W ⊗ₘ a') ((𝟙 W ⊗ₘ b') ≫ (𝟙 W ⊗ₘ u₃) ≫ r)).inv ≫
        (tlComp₂₂ W s₅).hom ▷ ((𝟙 W ⊗ₘ b') ≫ (𝟙 W ⊗ₘ u₃) ≫ r) ≫
        (α_ (𝟙 W ⊗ₘ a') (𝟙 W ⊗ₘ w₅) ((𝟙 W ⊗ₘ b') ≫ (𝟙 W ⊗ₘ u₃) ≫ r)).hom) ≫
      (𝟙 W ⊗ₘ p₁') ◁ ((α_ (𝟙 W ⊗ₘ p₂') (𝟙 W ⊗ₘ a') ((𝟙 W ⊗ₘ w₅) ≫ (𝟙 W ⊗ₘ b') ≫ (𝟙 W ⊗ₘ u₃) ≫ r)).inv ≫
        (tlComp₂₂ W s₆).inv ▷ ((𝟙 W ⊗ₘ w₅) ≫ (𝟙 W ⊗ₘ b') ≫ (𝟙 W ⊗ₘ u₃) ≫ r) ≫
        (α_ (𝟙 W ⊗ₘ n₆) (𝟙 W ⊗ₘ q₆) ((𝟙 W ⊗ₘ w₅) ≫ (𝟙 W ⊗ₘ b') ≫ (𝟙 W ⊗ₘ u₃) ≫ r)).hom) ≫
      (α_ (𝟙 W ⊗ₘ p₁') (𝟙 W ⊗ₘ n₆) ((𝟙 W ⊗ₘ q₆) ≫ (𝟙 W ⊗ₘ w₅) ≫ (𝟙 W ⊗ₘ b') ≫ (𝟙 W ⊗ₘ u₃) ≫ r)).inv ≫
      (tlComp₂₂ W s₇).inv ▷ ((𝟙 W ⊗ₘ q₆) ≫ (𝟙 W ⊗ₘ w₅) ≫ (𝟙 W ⊗ₘ b') ≫ (𝟙 W ⊗ₘ u₃) ≫ r) ≫
      (α_ (𝟙 W ⊗ₘ a') (𝟙 W ⊗ₘ q₇) ((𝟙 W ⊗ₘ q₆) ≫ (𝟙 W ⊗ₘ w₅) ≫ (𝟙 W ⊗ₘ b') ≫ (𝟙 W ⊗ₘ u₃) ≫ r)).hom ≫
      (𝟙 W ⊗ₘ a') ◁ ((𝟙 W ⊗ₘ q₇) ◁ (𝟙 W ⊗ₘ q₆) ◁ ((α_ (𝟙 W ⊗ₘ w₅) (𝟙 W ⊗ₘ b') ((𝟙 W ⊗ₘ u₃) ≫ r)).inv ≫
          (tlComp₂₂ W s₈).inv ▷ ((𝟙 W ⊗ₘ u₃) ≫ r) ≫
          (α_ (𝟙 W ⊗ₘ b') (𝟙 W ⊗ₘ u₂) ((𝟙 W ⊗ₘ u₃) ≫ r)).hom) ≫
        (𝟙 W ⊗ₘ q₇) ◁ ((α_ (𝟙 W ⊗ₘ q₆) (𝟙 W ⊗ₘ b') ((𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃) ≫ r)).inv ≫
          (tlComp₂₂ W s₉).inv ▷ ((𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃) ≫ r) ≫
          (α_ (𝟙 W ⊗ₘ b₉) (𝟙 W ⊗ₘ o₂) ((𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃) ≫ r)).hom) ≫
        (α_ (𝟙 W ⊗ₘ q₇) (𝟙 W ⊗ₘ b₉) ((𝟙 W ⊗ₘ o₂) ≫ (𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃) ≫ r)).inv ≫
        (tlComp₂₂ W s₁₀).inv ▷ ((𝟙 W ⊗ₘ o₂) ≫ (𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃) ≫ r) ≫
        (α_ (𝟙 W ⊗ₘ b') (𝟙 W ⊗ₘ o₁) ((𝟙 W ⊗ₘ o₂) ≫ (𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃) ≫ r)).hom) := by
  calc (α_ (𝟙 W ⊗ₘ a) (𝟙 W ⊗ₘ b) r).inv ≫ (tlComp₂₃ W ESOZ).hom ▷ r ≫
      (α_ (𝟙 W ⊗ₘ a') ((𝟙 W ⊗ₘ b') ≫ (𝟙 W ⊗ₘ c')) r).hom ≫
      (𝟙 W ⊗ₘ a') ◁ ((α_ (𝟙 W ⊗ₘ b') (𝟙 W ⊗ₘ c') r).hom ≫
        (𝟙 W ⊗ₘ b') ◁ ((tlComp₃₁ W fz).inv ▷ r ≫ (α_ (𝟙 W ⊗ₘ u₁) ((𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃)) r).hom ≫
          (𝟙 W ⊗ₘ u₁) ◁ (α_ (𝟙 W ⊗ₘ u₂) (𝟙 W ⊗ₘ u₃) r).hom ≫
          (tlComp₁₂ W oz).hom ▷ ((𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃) ≫ r) ≫
          (α_ (𝟙 W ⊗ₘ o₁) (𝟙 W ⊗ₘ o₂) ((𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃) ≫ r)).hom)) =
      𝟙 ((𝟙 W ⊗ₘ a) ≫ ((𝟙 W ⊗ₘ b) ≫ r)) ⊗≫ ((tlComp₂₃ W ESOZ).hom ≫ (𝟙 W ⊗ₘ a') ◁ (𝟙 W ⊗ₘ b') ◁
        ((tlComp₃₁ W fz).inv ≫ (tlComp₁₂ W oz).hom ▷ ((𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃)) ≫
          (α_ (𝟙 W ⊗ₘ o₁) (𝟙 W ⊗ₘ o₂) ((𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃))).hom)) ▷ r ⊗≫ 𝟙 ((𝟙 W ⊗ₘ a') ≫ ((𝟙 W ⊗ₘ b') ≫ ((𝟙 W ⊗ₘ o₁) ≫ ((𝟙 W ⊗ₘ o₂) ≫ ((𝟙 W ⊗ₘ u₂) ≫ ((𝟙 W ⊗ₘ u₃) ≫ r)))))) := by
        bicategory
    _ = 𝟙 ((𝟙 W ⊗ₘ a) ≫ ((𝟙 W ⊗ₘ b) ≫ r)) ⊗≫ ((tensorLeftComp W a b).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (ESOZ.hom ≫ a' ◁ b' ◁ fz.inv ≫ a' ◁ b' ◁ (α_ u₁ u₂ u₃).inv ≫ a' ◁ b' ◁ ((oz.hom ▷ u₂) ▷ u₃) ≫
        a' ◁ b' ◁ (α_ (o₁ ≫ o₂) u₂ u₃).hom)) ≫
          (tensorLeftComp W a' (b' ≫ ((o₁ ≫ o₂) ≫ (u₂ ≫ u₃)))).inv ≫
      (𝟙 W ⊗ₘ a') ◁ ((tensorLeftComp W b' ((o₁ ≫ o₂) ≫ (u₂ ≫ u₃))).inv ≫
        (𝟙 W ⊗ₘ b') ◁ ((tensorLeftComp W (o₁ ≫ o₂) (u₂ ≫ u₃)).inv ≫
          (𝟙 W ⊗ₘ (o₁ ≫ o₂)) ◁ (tensorLeftComp W u₂ u₃).inv ≫
          (tensorLeftComp W o₁ o₂).inv ▷ ((𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃)) ≫
          (α_ (𝟙 W ⊗ₘ o₁) (𝟙 W ⊗ₘ o₂) ((𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃))).hom))) ▷ r ⊗≫ 𝟙 ((𝟙 W ⊗ₘ a') ≫ ((𝟙 W ⊗ₘ b') ≫ ((𝟙 W ⊗ₘ o₁) ≫ ((𝟙 W ⊗ₘ o₂) ≫ ((𝟙 W ⊗ₘ u₂) ≫ ((𝟙 W ⊗ₘ u₃) ≫ r)))))) := by
        rw [stg28_L0]
    _ = 𝟙 ((𝟙 W ⊗ₘ a) ≫ ((𝟙 W ⊗ₘ b) ≫ r)) ⊗≫ ((tensorLeftComp W a b).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (a ◁ fT.inv ≫ a ◁ (α_ v₁ v₂ v₃).inv ≫ a ◁ ((oT.hom ▷ v₂) ▷ v₃) ≫
        (α_ a ((p₁ ≫ p₂) ≫ v₂) v₃).inv ≫ (α_ a (p₁ ≫ p₂) v₂).inv ▷ v₃ ≫ ((α_ a p₁ p₂).inv ▷ v₂) ▷ v₃ ≫
        ((s₁.hom ▷ p₂) ▷ v₂) ▷ v₃ ≫
        ((α_ p₁' a₂ p₂).hom ▷ v₂) ▷ v₃ ≫ (α_ p₁' (a₂ ≫ p₂) v₂).hom ▷ v₃ ≫ (α_ p₁' ((a₂ ≫ p₂) ≫ v₂) v₃).hom ≫
        p₁' ◁ ((s₂.hom ▷ v₂) ▷ v₃) ≫
        p₁' ◁ ((α_ p₂' a₃ v₂).hom ▷ v₃) ≫ p₁' ◁ (α_ p₂' (a₃ ≫ v₂) v₃).hom ≫
        p₁' ◁ p₂' ◁ (s₃.hom ▷ v₃) ≫
        p₁' ◁ p₂' ◁ (α_ v₂' a₄ v₃).hom ≫
        p₁' ◁ p₂' ◁ v₂' ◁ ESO.hom ≫
        p₁' ◁ p₂' ◁ v₂' ◁ (α_ a' b' u₃).inv ≫ p₁' ◁ p₂' ◁ (α_ v₂' (a' ≫ b') u₃).inv ≫
        p₁' ◁ p₂' ◁ ((α_ v₂' a' b').inv ▷ u₃) ≫
        p₁' ◁ p₂' ◁ ((s₅.hom ▷ b') ▷ u₃) ≫
        p₁' ◁ (α_ p₂' ((a' ≫ w₅) ≫ b') u₃).inv ≫ p₁' ◁ ((α_ p₂' (a' ≫ w₅) b').inv ▷ u₃) ≫
        p₁' ◁ (((α_ p₂' a' w₅).inv ▷ b') ▷ u₃) ≫
        p₁' ◁ (((s₆.inv ▷ w₅) ▷ b') ▷ u₃) ≫
        (α_ p₁' (((n₆ ≫ q₆) ≫ w₅) ≫ b') u₃).inv ≫ (α_ p₁' ((n₆ ≫ q₆) ≫ w₅) b').inv ▷ u₃ ≫
        ((α_ p₁' (n₆ ≫ q₆) w₅).inv ▷ b') ▷ u₃ ≫ (((α_ p₁' n₆ q₆).inv ▷ w₅) ▷ b') ▷ u₃ ≫
        (((s₇.inv ▷ q₆) ▷ w₅) ▷ b') ▷ u₃ ≫
        (((α_ a' q₇ q₆).hom ▷ w₅) ▷ b') ▷ u₃ ≫ ((α_ a' (q₇ ≫ q₆) w₅).hom ▷ b') ▷ u₃ ≫
        (α_ a' ((q₇ ≫ q₆) ≫ w₅) b').hom ▷ u₃ ≫ (α_ a' (((q₇ ≫ q₆) ≫ w₅) ≫ b') u₃).hom ≫
        a' ◁ (((α_ q₇ q₆ w₅).hom ▷ b') ▷ u₃) ≫ a' ◁ ((α_ q₇ (q₆ ≫ w₅) b').hom ▷ u₃) ≫
        a' ◁ (α_ q₇ ((q₆ ≫ w₅) ≫ b') u₃).hom ≫
        a' ◁ q₇ ◁ ((α_ q₆ w₅ b').hom ▷ u₃) ≫ a' ◁ q₇ ◁ (α_ q₆ (w₅ ≫ b') u₃).hom ≫
        a' ◁ q₇ ◁ q₆ ◁ (s₈.inv ▷ u₃) ≫
        a' ◁ q₇ ◁ (α_ q₆ (b' ≫ u₂) u₃).inv ≫ a' ◁ q₇ ◁ ((α_ q₆ b' u₂).inv ▷ u₃) ≫
        a' ◁ q₇ ◁ ((s₉.inv ▷ u₂) ▷ u₃) ≫
        a' ◁ (α_ q₇ ((b₉ ≫ o₂) ≫ u₂) u₃).inv ≫ a' ◁ ((α_ q₇ (b₉ ≫ o₂) u₂).inv ▷ u₃) ≫
        a' ◁ (((α_ q₇ b₉ o₂).inv ▷ u₂) ▷ u₃) ≫
        a' ◁ (((s₁₀.inv ▷ o₂) ▷ u₂) ▷ u₃) ≫
        a' ◁ (((α_ b' o₁ o₂).hom ▷ u₂) ▷ u₃) ≫ a' ◁ ((α_ b' (o₁ ≫ o₂) u₂).hom ▷ u₃) ≫
        a' ◁ (α_ b' ((o₁ ≫ o₂) ≫ u₂) u₃).hom ≫ a' ◁ b' ◁ (α_ (o₁ ≫ o₂) u₂ u₃).hom)) ≫
          (tensorLeftComp W a' (b' ≫ ((o₁ ≫ o₂) ≫ (u₂ ≫ u₃)))).inv ≫
      (𝟙 W ⊗ₘ a') ◁ ((tensorLeftComp W b' ((o₁ ≫ o₂) ≫ (u₂ ≫ u₃))).inv ≫
        (𝟙 W ⊗ₘ b') ◁ ((tensorLeftComp W (o₁ ≫ o₂) (u₂ ≫ u₃)).inv ≫
          (𝟙 W ⊗ₘ (o₁ ≫ o₂)) ◁ (tensorLeftComp W u₂ u₃).inv ≫
          (tensorLeftComp W o₁ o₂).inv ▷ ((𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃)) ≫
          (α_ (𝟙 W ⊗ₘ o₁) (𝟙 W ⊗ₘ o₂) ((𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃))).hom))) ▷ r ⊗≫ 𝟙 ((𝟙 W ⊗ₘ a') ≫ ((𝟙 W ⊗ₘ b') ≫ ((𝟙 W ⊗ₘ o₁) ≫ ((𝟙 W ⊗ₘ o₂) ≫ ((𝟙 W ⊗ₘ u₂) ≫ ((𝟙 W ⊗ₘ u₃) ≫ r)))))) := by
        rw [H]
    _ = 𝟙 ((𝟙 W ⊗ₘ a) ≫ ((𝟙 W ⊗ₘ b) ≫ r)) ⊗≫ ((𝟙 W ⊗ₘ a) ◁ ((tlComp₃₁ W fT).inv ≫ (tlComp₁₂ W oT).hom ▷ ((𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₃)) ≫
        (α_ (𝟙 W ⊗ₘ p₁) (𝟙 W ⊗ₘ p₂) ((𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₃))).hom) ≫
      (α_ (𝟙 W ⊗ₘ a) (𝟙 W ⊗ₘ p₁) ((𝟙 W ⊗ₘ p₂) ≫ (𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₃))).inv ≫
      (tlComp₂₂ W s₁).hom ▷ ((𝟙 W ⊗ₘ p₂) ≫ (𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₃)) ≫
      (α_ (𝟙 W ⊗ₘ p₁') (𝟙 W ⊗ₘ a₂) ((𝟙 W ⊗ₘ p₂) ≫ (𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₃))).hom ≫
      (𝟙 W ⊗ₘ p₁') ◁ ((α_ (𝟙 W ⊗ₘ a₂) (𝟙 W ⊗ₘ p₂) ((𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₃))).inv ≫
        (tlComp₂₂ W s₂).hom ▷ ((𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₃)) ≫
        (α_ (𝟙 W ⊗ₘ p₂') (𝟙 W ⊗ₘ a₃) ((𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₃))).hom) ≫
      (𝟙 W ⊗ₘ p₁') ◁ (𝟙 W ⊗ₘ p₂') ◁ ((α_ (𝟙 W ⊗ₘ a₃) (𝟙 W ⊗ₘ v₂) (𝟙 W ⊗ₘ v₃)).inv ≫
        (tlComp₂₂ W s₃).hom ▷ (𝟙 W ⊗ₘ v₃) ≫ (α_ (𝟙 W ⊗ₘ v₂') (𝟙 W ⊗ₘ a₄) (𝟙 W ⊗ₘ v₃)).hom) ≫
      (𝟙 W ⊗ₘ p₁') ◁ (𝟙 W ⊗ₘ p₂') ◁ (𝟙 W ⊗ₘ v₂') ◁ (tlComp₂₃ W ESO).hom ≫
      (𝟙 W ⊗ₘ p₁') ◁ (𝟙 W ⊗ₘ p₂') ◁ ((α_ (𝟙 W ⊗ₘ v₂') (𝟙 W ⊗ₘ a') ((𝟙 W ⊗ₘ b') ≫ (𝟙 W ⊗ₘ u₃))).inv ≫
        (tlComp₂₂ W s₅).hom ▷ ((𝟙 W ⊗ₘ b') ≫ (𝟙 W ⊗ₘ u₃)) ≫
        (α_ (𝟙 W ⊗ₘ a') (𝟙 W ⊗ₘ w₅) ((𝟙 W ⊗ₘ b') ≫ (𝟙 W ⊗ₘ u₃))).hom) ≫
      (𝟙 W ⊗ₘ p₁') ◁ ((α_ (𝟙 W ⊗ₘ p₂') (𝟙 W ⊗ₘ a') ((𝟙 W ⊗ₘ w₅) ≫ (𝟙 W ⊗ₘ b') ≫ (𝟙 W ⊗ₘ u₃))).inv ≫
        (tlComp₂₂ W s₆).inv ▷ ((𝟙 W ⊗ₘ w₅) ≫ (𝟙 W ⊗ₘ b') ≫ (𝟙 W ⊗ₘ u₃)) ≫
        (α_ (𝟙 W ⊗ₘ n₆) (𝟙 W ⊗ₘ q₆) ((𝟙 W ⊗ₘ w₅) ≫ (𝟙 W ⊗ₘ b') ≫ (𝟙 W ⊗ₘ u₃))).hom) ≫
      (α_ (𝟙 W ⊗ₘ p₁') (𝟙 W ⊗ₘ n₆) ((𝟙 W ⊗ₘ q₆) ≫ (𝟙 W ⊗ₘ w₅) ≫ (𝟙 W ⊗ₘ b') ≫ (𝟙 W ⊗ₘ u₃))).inv ≫
      (tlComp₂₂ W s₇).inv ▷ ((𝟙 W ⊗ₘ q₆) ≫ (𝟙 W ⊗ₘ w₅) ≫ (𝟙 W ⊗ₘ b') ≫ (𝟙 W ⊗ₘ u₃)) ≫
      (α_ (𝟙 W ⊗ₘ a') (𝟙 W ⊗ₘ q₇) ((𝟙 W ⊗ₘ q₆) ≫ (𝟙 W ⊗ₘ w₅) ≫ (𝟙 W ⊗ₘ b') ≫ (𝟙 W ⊗ₘ u₃))).hom ≫
      (𝟙 W ⊗ₘ a') ◁ ((𝟙 W ⊗ₘ q₇) ◁ (𝟙 W ⊗ₘ q₆) ◁ ((α_ (𝟙 W ⊗ₘ w₅) (𝟙 W ⊗ₘ b') (𝟙 W ⊗ₘ u₃)).inv ≫
          (tlComp₂₂ W s₈).inv ▷ (𝟙 W ⊗ₘ u₃) ≫ (α_ (𝟙 W ⊗ₘ b') (𝟙 W ⊗ₘ u₂) (𝟙 W ⊗ₘ u₃)).hom) ≫
        (𝟙 W ⊗ₘ q₇) ◁ ((α_ (𝟙 W ⊗ₘ q₆) (𝟙 W ⊗ₘ b') ((𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃))).inv ≫
          (tlComp₂₂ W s₉).inv ▷ ((𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃)) ≫
          (α_ (𝟙 W ⊗ₘ b₉) (𝟙 W ⊗ₘ o₂) ((𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃))).hom) ≫
        (α_ (𝟙 W ⊗ₘ q₇) (𝟙 W ⊗ₘ b₉) ((𝟙 W ⊗ₘ o₂) ≫ (𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃))).inv ≫
        (tlComp₂₂ W s₁₀).inv ▷ ((𝟙 W ⊗ₘ o₂) ≫ (𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃)) ≫
        (α_ (𝟙 W ⊗ₘ b') (𝟙 W ⊗ₘ o₁) ((𝟙 W ⊗ₘ o₂) ≫ (𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃))).hom)) ▷ r ⊗≫ 𝟙 ((𝟙 W ⊗ₘ a') ≫ ((𝟙 W ⊗ₘ b') ≫ ((𝟙 W ⊗ₘ o₁) ≫ ((𝟙 W ⊗ₘ o₂) ≫ ((𝟙 W ⊗ₘ u₂) ≫ ((𝟙 W ⊗ₘ u₃) ≫ r)))))) := by
        rw [← stg28_R0]
    _ = (𝟙 W ⊗ₘ a) ◁ ((tlComp₃₁ W fT).inv ▷ r ≫ (α_ (𝟙 W ⊗ₘ v₁) ((𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₃)) r).hom ≫
        (𝟙 W ⊗ₘ v₁) ◁ (α_ (𝟙 W ⊗ₘ v₂) (𝟙 W ⊗ₘ v₃) r).hom) ≫
      (𝟙 W ⊗ₘ a) ◁ ((tlComp₁₂ W oT).hom ▷ ((𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₃) ≫ r) ≫
        (α_ (𝟙 W ⊗ₘ p₁) (𝟙 W ⊗ₘ p₂) ((𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₃) ≫ r)).hom) ≫
      (α_ (𝟙 W ⊗ₘ a) (𝟙 W ⊗ₘ p₁) ((𝟙 W ⊗ₘ p₂) ≫ (𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₃) ≫ r)).inv ≫
      (tlComp₂₂ W s₁).hom ▷ ((𝟙 W ⊗ₘ p₂) ≫ (𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₃) ≫ r) ≫
      (α_ (𝟙 W ⊗ₘ p₁') (𝟙 W ⊗ₘ a₂) ((𝟙 W ⊗ₘ p₂) ≫ (𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₃) ≫ r)).hom ≫
      (𝟙 W ⊗ₘ p₁') ◁ ((α_ (𝟙 W ⊗ₘ a₂) (𝟙 W ⊗ₘ p₂) ((𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₃) ≫ r)).inv ≫
        (tlComp₂₂ W s₂).hom ▷ ((𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₃) ≫ r) ≫
        (α_ (𝟙 W ⊗ₘ p₂') (𝟙 W ⊗ₘ a₃) ((𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₃) ≫ r)).hom) ≫
      (𝟙 W ⊗ₘ p₁') ◁ (𝟙 W ⊗ₘ p₂') ◁ ((α_ (𝟙 W ⊗ₘ a₃) (𝟙 W ⊗ₘ v₂) ((𝟙 W ⊗ₘ v₃) ≫ r)).inv ≫
        (tlComp₂₂ W s₃).hom ▷ ((𝟙 W ⊗ₘ v₃) ≫ r) ≫
        (α_ (𝟙 W ⊗ₘ v₂') (𝟙 W ⊗ₘ a₄) ((𝟙 W ⊗ₘ v₃) ≫ r)).hom) ≫
      (𝟙 W ⊗ₘ p₁') ◁ (𝟙 W ⊗ₘ p₂') ◁ (𝟙 W ⊗ₘ v₂') ◁ ((α_ (𝟙 W ⊗ₘ a₄) (𝟙 W ⊗ₘ v₃) r).inv ≫
        (tlComp₂₃ W ESO).hom ▷ r ≫ (α_ (𝟙 W ⊗ₘ a') ((𝟙 W ⊗ₘ b') ≫ (𝟙 W ⊗ₘ u₃)) r).hom ≫
        (𝟙 W ⊗ₘ a') ◁ (α_ (𝟙 W ⊗ₘ b') (𝟙 W ⊗ₘ u₃) r).hom) ≫
      (𝟙 W ⊗ₘ p₁') ◁ (𝟙 W ⊗ₘ p₂') ◁ ((α_ (𝟙 W ⊗ₘ v₂') (𝟙 W ⊗ₘ a') ((𝟙 W ⊗ₘ b') ≫ (𝟙 W ⊗ₘ u₃) ≫ r)).inv ≫
        (tlComp₂₂ W s₅).hom ▷ ((𝟙 W ⊗ₘ b') ≫ (𝟙 W ⊗ₘ u₃) ≫ r) ≫
        (α_ (𝟙 W ⊗ₘ a') (𝟙 W ⊗ₘ w₅) ((𝟙 W ⊗ₘ b') ≫ (𝟙 W ⊗ₘ u₃) ≫ r)).hom) ≫
      (𝟙 W ⊗ₘ p₁') ◁ ((α_ (𝟙 W ⊗ₘ p₂') (𝟙 W ⊗ₘ a') ((𝟙 W ⊗ₘ w₅) ≫ (𝟙 W ⊗ₘ b') ≫ (𝟙 W ⊗ₘ u₃) ≫ r)).inv ≫
        (tlComp₂₂ W s₆).inv ▷ ((𝟙 W ⊗ₘ w₅) ≫ (𝟙 W ⊗ₘ b') ≫ (𝟙 W ⊗ₘ u₃) ≫ r) ≫
        (α_ (𝟙 W ⊗ₘ n₆) (𝟙 W ⊗ₘ q₆) ((𝟙 W ⊗ₘ w₅) ≫ (𝟙 W ⊗ₘ b') ≫ (𝟙 W ⊗ₘ u₃) ≫ r)).hom) ≫
      (α_ (𝟙 W ⊗ₘ p₁') (𝟙 W ⊗ₘ n₆) ((𝟙 W ⊗ₘ q₆) ≫ (𝟙 W ⊗ₘ w₅) ≫ (𝟙 W ⊗ₘ b') ≫ (𝟙 W ⊗ₘ u₃) ≫ r)).inv ≫
      (tlComp₂₂ W s₇).inv ▷ ((𝟙 W ⊗ₘ q₆) ≫ (𝟙 W ⊗ₘ w₅) ≫ (𝟙 W ⊗ₘ b') ≫ (𝟙 W ⊗ₘ u₃) ≫ r) ≫
      (α_ (𝟙 W ⊗ₘ a') (𝟙 W ⊗ₘ q₇) ((𝟙 W ⊗ₘ q₆) ≫ (𝟙 W ⊗ₘ w₅) ≫ (𝟙 W ⊗ₘ b') ≫ (𝟙 W ⊗ₘ u₃) ≫ r)).hom ≫
      (𝟙 W ⊗ₘ a') ◁ ((𝟙 W ⊗ₘ q₇) ◁ (𝟙 W ⊗ₘ q₆) ◁ ((α_ (𝟙 W ⊗ₘ w₅) (𝟙 W ⊗ₘ b') ((𝟙 W ⊗ₘ u₃) ≫ r)).inv ≫
          (tlComp₂₂ W s₈).inv ▷ ((𝟙 W ⊗ₘ u₃) ≫ r) ≫
          (α_ (𝟙 W ⊗ₘ b') (𝟙 W ⊗ₘ u₂) ((𝟙 W ⊗ₘ u₃) ≫ r)).hom) ≫
        (𝟙 W ⊗ₘ q₇) ◁ ((α_ (𝟙 W ⊗ₘ q₆) (𝟙 W ⊗ₘ b') ((𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃) ≫ r)).inv ≫
          (tlComp₂₂ W s₉).inv ▷ ((𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃) ≫ r) ≫
          (α_ (𝟙 W ⊗ₘ b₉) (𝟙 W ⊗ₘ o₂) ((𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃) ≫ r)).hom) ≫
        (α_ (𝟙 W ⊗ₘ q₇) (𝟙 W ⊗ₘ b₉) ((𝟙 W ⊗ₘ o₂) ≫ (𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃) ≫ r)).inv ≫
        (tlComp₂₂ W s₁₀).inv ▷ ((𝟙 W ⊗ₘ o₂) ≫ (𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃) ≫ r) ≫
        (α_ (𝟙 W ⊗ₘ b') (𝟙 W ⊗ₘ o₁) ((𝟙 W ⊗ₘ o₂) ≫ (𝟙 W ⊗ₘ u₂) ≫ (𝟙 W ⊗ₘ u₃) ≫ r)).hom) := by
        bicategory

end Stg28Lift

/-- **The lift of the bare core of step 28 to G4's stage square** (M7). The hypothesis `h` is the bare identity
`step28_core` (G3's part, in work): the enclosed slide of the fused slot sink `Zs ⊙ (P ⊗ U) ⊙ C2` followed by the unfuse and
the opening under `U_{A*}` at the rest `T`, against G4's cells x1–x10 at the bare level (below the eleven common whiskers and
the lift `U_A ⊗ −`: every `tlComp₂₂ A (c)`, `tlComp₂₃ A (ESO)`, `tlComp₃₁ A (fuse)`, `tlComp₁₂ A (open)` of the stage cells is
the bare cell `c` lifted). The conclusion is the stage square `g1eBStg28` verbatim. Pure pseudofunctor coherence of
`tensorLeft A` (as 24B's `tlComp_lift_split₂` and `split₂_rest_of`): unfold the cells, `iterate 11 congr 1`, and the lift of
the bare equation with the composition constraints at the splits.

FROZEN (G3 worker a3502c, 2026-10-26): the taker replaces only the `sorry`; helpers go above with the prefix `stg28_`
(G4's protocol for this file); nothing here may be renamed or restated. -/
theorem stg28_of_core (d : TwoDualizableData A) (M N P : A ⟶ A)
    (h : 
    enclosedSlideOverT d.ev ((d.TStar ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual) d.dual (d.dual ⊗ A) ≪⊗≫
      whiskerLeftIso ((((((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A)))) ≫ assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (d.dual ⊗ A))) ≫ assocInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual (d.dual ⊗ A)) ≫ (braid (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))))))))) (whiskerLeftIso (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A)))))
        ((tlComp₃₁ d.dual ((Iso.refl ((assocInv A d.dual (d.dual ⊗ A) ≫ ((d.TStar ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A)) ≫ (P ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ sinkAtF d.coevDual (d.dual ⊗ A)) ≪⊗≫ slotBoxSinkFuse (d.TStar ⊗ₘ 𝟙 d.dual) P d.coevDual (d.dual ⊗ A) ≪⊗≫ Iso.refl (assocInv A d.dual (d.dual ⊗ A) ≫ (((d.TStar ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A))).symm).symm).symm ≪≫
          whiskerRightIso (tlComp₁₂ d.dual ((slotIso (upperTriangleOpen d d.dual) (d.dual ⊗ A) ≪≫ d.slotEventsUnnest (d.dual ⊗ A))))
            ((𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ sinkAtF d.coevDual (d.dual ⊗ A))))) =
    whiskerLeftIso ((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ lunit (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))))
        ((Iso.refl ((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A)) ≫ ((d.TStar ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ assoc A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ (P ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ sinkAtF d.coevDual (d.dual ⊗ (d.dual ⊗ A))) ≪⊗≫ slotBoxSinkFuse (d.TStar ⊗ₘ 𝟙 d.dual) P d.coevDual (d.dual ⊗ (d.dual ⊗ A)) ≪⊗≫ Iso.refl (assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A)) ≫ (((d.TStar ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫
          whiskerRightIso ((slotIso (upperTriangleOpen d d.dual) (d.dual ⊗ (d.dual ⊗ A)) ≪≫ d.slotEventsUnnest (d.dual ⊗ (d.dual ⊗ A))))
            ((P ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ sinkAtF d.coevDual (d.dual ⊗ (d.dual ⊗ A)))) ≪⊗≫
      whiskerRightIso (tlComp₂₂ A (srcBottomPast d.evDual ((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ lunit (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))
        (sinkAtF d.coevDual (A ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫
          ((P ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ sinkAtF d.coevDual (d.dual ⊗ (d.dual ⊗ A)))) ≪⊗≫
      whiskerLeftIso ((𝟙 A ⊗ₘ srcAt d.evDual (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))
        (whiskerRightIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ lunit (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))))
          ((P ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ sinkAtF d.coevDual (d.dual ⊗ (d.dual ⊗ A)))) ≪⊗≫
      whiskerLeftIso ((𝟙 A ⊗ₘ srcAt d.evDual (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫
          sinkAtF d.coevDual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))
        (whiskerRightIso (blockInterchange P ((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ lunit (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))))
          (sinkAtF d.coevDual (d.dual ⊗ (d.dual ⊗ A)))) ≪⊗≫
      whiskerLeftIso ((𝟙 A ⊗ₘ srcAt d.evDual (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫
          sinkAtF d.coevDual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫
          (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))
        (enclosedSlideOverT d.ev d.coevDual d.dual (d.dual ⊗ A)) ≪⊗≫
      whiskerLeftIso ((𝟙 A ⊗ₘ srcAt d.evDual (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫
          sinkAtF d.coevDual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))
        (whiskerRightIso (boxOverTNest P d.dual (d.dual ⊗ A) (((𝟙 d.dual ⊗ₘ assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A)))) ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)))))
          ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ sinkAtF d.coevDual (d.dual ⊗ A)))) ≪⊗≫
      whiskerLeftIso ((𝟙 A ⊗ₘ srcAt d.evDual (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))
        (whiskerRightIso (sinkAcrossZF d.coevDual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual (d.dual ⊗ A)
            ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A)))) ≫ assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (d.dual ⊗ A)))
            (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)))))).symm
          ((𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫
            ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ sinkAtF d.coevDual (d.dual ⊗ A))))) ≪⊗≫
      whiskerRightIso (srcAcrossZNestF d.evDual A (d.dual ⊗ (A ⊗ d.dual)) d.dual (d.dual ⊗ A) (((𝟙 d.dual ⊗ₘ assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A)))) ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))))).symm
        ((𝟙 d.dual ⊗ₘ sinkAtF d.coevDual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫
          ((𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫
            ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ sinkAtF d.coevDual (d.dual ⊗ A))))) ≪⊗≫
      whiskerLeftIso ((((((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A)))) ≫ assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (d.dual ⊗ A))) ≫ assocInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual (d.dual ⊗ A)) ≫ (braid (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))))))))) (whiskerLeftIso
        ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ srcAt d.evDual (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫
          (𝟙 d.dual ⊗ₘ sinkAtF d.coevDual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))
        (whiskerRightIso (tlComp₂₂ d.dual (blockInterchange P ((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A))))).symm)
          (𝟙 d.dual ⊗ₘ sinkAtF d.coevDual (d.dual ⊗ A)))) ≪⊗≫
      whiskerLeftIso ((((((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A)))) ≫ assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (d.dual ⊗ A))) ≫ assocInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual (d.dual ⊗ A)) ≫ (braid (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))))))))) (whiskerLeftIso (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ srcAt d.evDual (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))
        (whiskerRightIso (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A))))).symm)
          ((𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ sinkAtF d.coevDual (d.dual ⊗ A))))) ≪⊗≫
      whiskerLeftIso ((((((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A)))) ≫ assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (d.dual ⊗ A))) ≫ assocInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual (d.dual ⊗ A)) ≫ (braid (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)))))))))
        (whiskerRightIso (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.evDual ((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A))))).symm))
          ((𝟙 d.dual ⊗ₘ sinkAtF d.coevDual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫
            ((𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ sinkAtF d.coevDual (d.dual ⊗ A))))) ≪⊗≫
      Iso.refl _) :
    (g1sBStep28 d M N P (gamma1SlotZ1 d)).hom ≫ (g1eBOp28A d M N P).hom ≫ (g1eBOp28B d M N P).hom =
      (g1eBOp27A d M N P).hom ≫ (g1eBOp27B d M N P).hom ≫ (g1eBD28x1 d M N P).hom ≫ (g1eBD28x2 d M N P).hom ≫ (g1eBD28x3 d M N P).hom ≫ (g1eBD28x4 d M N P).hom ≫ (g1eBD28x5 d M N P).hom ≫ (g1eBD28x6 d M N P).hom ≫ (g1eBD28x7 d M N P).hom ≫ (g1eBD28x8 d M N P).hom ≫ (g1eBD28x9 d M N P).hom ≫ (g1eBD28x10 d M N P).hom := by
  simp only [g1sBStep28, g1eBOp28A, g1eBOp28B, g1eBOp27A, g1eBOp27B, g1eBFuse28, g1eBFuse27, g1eBD28x1, g1eBD28x2,
    g1eBD28x3, g1eBD28x4, g1eBD28x5, g1eBD28x6, g1eBD28x7, g1eBD28x8, g1eBD28x9, g1eBD28x10, g1eBD28F1, g1eBD28F2,
    g1eBD28F3, stg28_g1eBD28F5_eq, g1eBD28F6, g1eBD28F7, tlComp₂₂_symm, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc,
    ← Bicategory.whiskerLeft_comp]
  iterate 11 congr 1
  rw [stg28_tlComp₂₂_inv_core]
  refine stg28_lift A _ ?_
  have h₀ := congrArg Iso.hom h
  simp only [sj_bicategoricalIsoComp_hom, tlComp₂₂_symm, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_hom, Category.assoc, comp_whiskerRight, whiskerLeft_comp] at h₀
  dsimp only [gamma1SlotZ1, sinkAtF, srcAt, g1eBSinkZAcross2, g1eBSrcZAcross2, sinkAcrossZ, srcAcrossZNest] at h₀ ⊢
  refine Eq.trans ?_ (h₀.trans ?_)
  · simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv,
      Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
      comp_whiskerRight, whiskerLeft_comp, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory
  · simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv,
      Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
      comp_whiskerRight, whiskerLeft_comp, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory


end

end TwoDualizableData

end Cattrace
