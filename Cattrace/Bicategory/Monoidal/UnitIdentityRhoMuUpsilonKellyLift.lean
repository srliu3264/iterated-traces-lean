import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.EquivalenceCancel
import Cattrace.Bicategory.EquivalenceCancelSection
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeakBricks
import Cattrace.Bicategory.Monoidal.UnitIdentityLambdaMuUpsilonUnit

/-!
# The Kelly lift of the unit identity `ρ/μ/υ` (DAG node `lem_unit_identity_rho_mu_upsilon_weak`), part module

G4 hand SY2, 2026-11-17 (probe under the maintainer's 2-hd stop budget; paper derivation lean/.sandbox/G4/sy2_plan/probe/DERIVATION.md).
The named steps of the DIRECT proof of `unit_identity_rho_mu_upsilon_weak` from Stay's unit equations (U2) `unit_XIZW Z I I`,
(U3) `unit_XYIW Z I I`, the modification axiom of `μ` at `(R_Z, U_I)` and at `(U_Z, L_I)`, the 2-cell naturality of `a` and
the elementary `Z = I` case of the λ-identity (G1's `unit_identity_lambda_mu_upsilon_unit`), replacing the Coherence-II citation.
Private names carry `_g4` until the lead renames them at the landing.

Notation: `I = unitObj B`; `a = assoc Z I I`; `ρ = rightTwoUnitor Z I : R_{Z⊗I} ≅ a ⊙ (U_Z ⊗ R_I)`; `μ = middleTwoUnitor Z I :
R_Z ⊗ U_I ≅ a ⊙ (U_Z ⊗ L_I)`; `θ_Z = R_{R_Z}⁻¹ / R_Z`; `K_Z = ρ ; (a ◁ (U_Z ⊗ υ_I⁻¹)) ; μ⁻¹`. The claim (★') is `θ_Z = K_Z`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.BraidedMonoidalBicategory (tensorRightHom₁₁ tensorLeftHom₁₁ tensorLeftChi tensorLeftIota eq_of_tensorRightHom₁₁_eq
  eq_of_tensorLeftHom₁₁_eq tensorLeftHom₁₁_comp tensorLeftHom₁₁_whiskerLeft tensorLeftHom₁₁_whiskerRight
  tensorLeftHom₁₁_associator tensorLeftHom₁₁_leftUnitor lunitNat_natural₂ runitNat_natural₂)

section Bricks

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- `− ⊗ W` on a vertical composite (the mirror of `tensorLeftHom₁₁_comp`). -/
theorem tensorRightHom₁₁_comp_g4 {X Y : B} {f g h : X ⟶ Y} (θ : f ⟶ g) (θ' : g ⟶ h) (W : B) :
    tensorRightHom₁₁ (θ ≫ θ') W = tensorRightHom₁₁ θ W ≫ tensorRightHom₁₁ θ' W :=
  (tensorRight W).map₂_comp θ θ'

/-- `− ⊗ W` on a left whiskering (the mirror of `tensorLeftHom₁₁_whiskerLeft`), through Struct's tensorator
`tensorRightComp f g W : (f ⊗ₘ 𝟙 W) ≫ (g ⊗ₘ 𝟙 W) ≅ (f ≫ g) ⊗ₘ 𝟙 W` (= `((tensorRight W).mapComp f g).symm`). -/
theorem tensorRightHom₁₁_whiskerLeft_g4 {X Y Z : B} (f : X ⟶ Y) {g h : Y ⟶ Z} (θ : g ⟶ h) (W : B) :
    tensorRightHom₁₁ (f ◁ θ) W =
      (tensorRightComp f g W).inv ≫ (f ⊗ₘ 𝟙 W) ◁ tensorRightHom₁₁ θ W ≫ (tensorRightComp f h W).hom := by
  have := Pseudofunctor.map₂_whisker_left (tensorRight W) f θ
  rw [tensorRight_mapComp_eq, tensorRight_mapComp_eq] at this
  exact this

/-- `− ⊗ W` on a right whiskering (the mirror of `tensorLeftHom₁₁_whiskerRight`). -/
theorem tensorRightHom₁₁_whiskerRight_g4 {X Y Z : B} {f g : X ⟶ Y} (θ : f ⟶ g) (h : Y ⟶ Z) (W : B) :
    tensorRightHom₁₁ (θ ▷ h) W =
      (tensorRightComp f h W).inv ≫ tensorRightHom₁₁ θ W ▷ (h ⊗ₘ 𝟙 W) ≫ (tensorRightComp g h W).hom := by
  have := Pseudofunctor.map₂_whisker_right (tensorRight W) θ h
  rw [tensorRight_mapComp_eq, tensorRight_mapComp_eq] at this
  exact this

/-- `− ⊗ W` on the associator of `B` (the mirror of `tensorLeftHom₁₁_associator`). -/
theorem tensorRightHom₁₁_associator_g4 {X Y Z V : B} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ V) (W : B) :
    tensorRightHom₁₁ (α_ f g h).hom W =
      (tensorRightComp (f ≫ g) h W).inv ≫ (tensorRightComp f g W).inv ▷ (h ⊗ₘ 𝟙 W) ≫
        (α_ _ _ _).hom ≫ (f ⊗ₘ 𝟙 W) ◁ (tensorRightComp g h W).hom ≫ (tensorRightComp f (g ≫ h) W).hom := by
  have := Pseudofunctor.map₂_associator (tensorRight W) f g h
  rw [tensorRight_mapComp_eq, tensorRight_mapComp_eq, tensorRight_mapComp_eq, tensorRight_mapComp_eq] at this
  exact this

omit [MonoidalBicategoryStruct B] in
/-- Injectivity of `− ▷ e` for a 1-cell `e` with a right inverse up to an isomorphism `η : 𝟙 ≅ e ≫ e'`
(`Bicategory.rightCancel_whiskerRight`; no triangle identity needed). -/
theorem eq_of_whiskerRight_eq_g4 {X Y W : B} {e : X ⟶ Y} {e' : Y ⟶ X} (η : 𝟙 X ≅ e ≫ e')
    {g h : W ⟶ X} {α β : g ⟶ h} (hαβ : α ▷ e = β ▷ e) : α = β := by
  rw [← Bicategory.rightCancel_whiskerRight η α, hαβ, Bicategory.rightCancel_whiskerRight η β]

/-- The naturality cell `whiskerNatRight n (𝟙 W)` of `− ⊗ W` at a 2-cell `n`, written through `tensorRightHom₁₁`
and the tensorator `tensorRightComp` (`ρ_ (𝟙 W) = λ_ (𝟙 W)` absorbs the unitor of the identity). -/
theorem whiskerNatRight_id_hom_g4 {X X' Y Y' : B} {x : X ⟶ X'} {s' : X' ⟶ Y'} {s : X ⟶ Y} {y : Y ⟶ Y'}
    (n : x ≫ s' ≅ s ≫ y) (W : B) :
    (whiskerNatRight n (𝟙 W)).hom =
      (tensorRightComp x s' W).hom ≫ tensorRightHom₁₁ n.hom W ≫ (tensorRightComp s y W).inv := by
  simp only [whiskerNatRight, tensorRightComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Category.assoc,
    tensorRightHom₁₁]
  rw [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  have key : (((𝟙 (x ≫ s') ×ₘ (λ_ (𝟙 W)).hom) ≫ (n.hom ×ₘ 𝟙 (𝟙 W))) ≫ (𝟙 (s ≫ y) ×ₘ (λ_ (𝟙 W)).inv) :
      ((x ≫ s') ×ₘ (𝟙 W ≫ 𝟙 W)) ⟶ ((s ≫ y) ×ₘ (𝟙 W ≫ 𝟙 W))) = n.hom ×ₘ 𝟙 (𝟙 W ≫ 𝟙 W) :=
    Prod.ext (by simp) (by simp)
  simp only [Iso.refl_hom, Iso.refl_inv, ← Bicategory.unitors_equal, Iso.hom_inv_id]
  rw [key]

/-- The inverse of `whiskerNatRight n (𝟙 W)`, through `tensorRightHom₁₁ n.inv` (the mirror statement of
`whiskerNatRight_id_hom_g4` for the inverse cell). -/
theorem whiskerNatRight_id_inv_g4 {X X' Y Y' : B} {x : X ⟶ X'} {s' : X' ⟶ Y'} {s : X ⟶ Y} {y : Y ⟶ Y'}
    (n : x ≫ s' ≅ s ≫ y) (W : B) :
    (whiskerNatRight n (𝟙 W)).inv =
      (tensorRightComp s y W).hom ≫ tensorRightHom₁₁ n.inv W ≫ (tensorRightComp x s' W).inv := by
  simp only [whiskerNatRight, tensorRightComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Category.assoc,
    tensorRightHom₁₁]
  rw [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  have key : (((𝟙 (s ≫ y) ×ₘ (λ_ (𝟙 W)).hom) ≫ (n.inv ×ₘ 𝟙 (𝟙 W))) ≫ (𝟙 (x ≫ s') ×ₘ (λ_ (𝟙 W)).inv) :
      ((s ≫ y) ×ₘ (𝟙 W ≫ 𝟙 W)) ⟶ ((x ≫ s') ×ₘ (𝟙 W ≫ 𝟙 W))) = n.inv ×ₘ 𝟙 (𝟙 W ≫ 𝟙 W) :=
    Prod.ext (by simp) (by simp)
  simp only [Iso.refl_hom, Iso.refl_inv, ← Bicategory.unitors_inv_equal, Iso.hom_inv_id]
  rw [key]

/-- The naturality cell `whiskerNatLeft (𝟙 X) n` of `X ⊗ −` at a 2-cell `n`, written through `tensorLeftHom₁₁`
and the tensorator `tensorLeftComp`. -/
theorem whiskerNatLeft_id_hom_g4 (X : B) {Y Y' Z Z' : B} {x : Y ⟶ Y'} {s' : Y' ⟶ Z'} {s : Y ⟶ Z} {y : Z ⟶ Z'}
    (n : x ≫ s' ≅ s ≫ y) :
    (whiskerNatLeft (𝟙 X) n).hom =
      (tensorLeftComp X x s').hom ≫ tensorLeftHom₁₁ X n.hom ≫ (tensorLeftComp X s y).inv := by
  simp only [whiskerNatLeft, tensorLeftComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Category.assoc,
    tensorLeftHom₁₁]
  rw [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  have key : ((((λ_ (𝟙 X)).hom ×ₘ 𝟙 (x ≫ s')) ≫ (𝟙 (𝟙 X) ×ₘ n.hom)) ≫ ((λ_ (𝟙 X)).inv ×ₘ 𝟙 (s ≫ y)) :
      ((𝟙 X ≫ 𝟙 X) ×ₘ (x ≫ s')) ⟶ ((𝟙 X ≫ 𝟙 X) ×ₘ (s ≫ y))) = 𝟙 (𝟙 X ≫ 𝟙 X) ×ₘ n.hom :=
    Prod.ext (by simp) (by simp)
  simp only [Iso.refl_hom, Iso.refl_inv, ← Bicategory.unitors_equal, Iso.hom_inv_id]
  rw [key]

end Bricks

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `K_Z := ρ_{Z,I} ; (a_{Z,I,I} ◁ (U_Z ⊗ υ_I⁻¹)) ; μ_{Z,I}⁻¹ : R_{Z⊗I} ⟶ R_Z ⊗ U_I` — the unit-cell composite the claim compares
with the self-naturality cell of `R` (DERIVATION.md §1). -/
def kellyK_g4 (Z : B) : runit (Z ⊗ unitObj B) ⟶ runit Z ⊗ₘ 𝟙 (unitObj B) :=
  (rightTwoUnitor Z (unitObj B)).hom ≫
    assoc Z (unitObj B) (unitObj B) ◁ tensorLeftHom₁₁ Z unitorsAgreeInv ≫
    (middleTwoUnitor Z (unitObj B)).inv

/-- `θ_Z := R_{R_Z}⁻¹ / R_Z : R_{Z⊗I} ⟶ R_Z ⊗ U_I`, the right cancellation along the adjoint equivalence `R_Z` of the inverse
pseudonaturality cell of `R` at its own component (the node's B0). -/
def kellyTheta_g4 (Z : B) : runit (Z ⊗ unitObj B) ⟶ runit Z ⊗ₘ 𝟙 (unitObj B) :=
  Bicategory.rightCancel (e := runit Z) (e' := runitInv Z)
    (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) Z) (runitNat (runit Z)).inv

/-- The section identity `θ_Z ▷ R_Z = R_{R_Z}⁻¹` (`lem_whisker_cancel_equivalence_section` (a)). -/
theorem kellyTheta_g4_whiskerRight (Z : B) :
    kellyTheta_g4 Z ▷ runit Z = (runitNat (runit Z)).inv :=
  Bicategory.whiskerRight_rightCancel (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) Z)
    (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) Z)
    (Pseudofunctor.AdjEquiv.app (runitEquiv B) Z).left_triangle_hom _

/-- (L1) `K_Z ⊗ U_I` through the cells of the unit equations: `(ρ ⊗ U_I) ; ((a ⊗ U_I) ◁ ((U_Z ⊗ υ⁻¹) ⊗ U_I)) ; (μ ⊗ U_I)⁻¹`
with `tensorRightIso₁₂ ρ I`, `tensorRightIso₁₂ μ I` exactly the cells of (U3) `unit_XYIW Z I I` and (U2) `unit_XIZW Z I I`. -/
theorem kellyK_g4_tensorRight (Z : B) :
    tensorRightHom₁₁ (kellyK_g4 Z) (unitObj B) =
      (tensorRightIso₁₂ (rightTwoUnitor Z (unitObj B)) (unitObj B)).hom ≫
        (assoc Z (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁
          tensorRightHom₁₁ (tensorLeftHom₁₁ Z unitorsAgreeInv) (unitObj B) ≫
        (tensorRightIso₁₂ (middleTwoUnitor Z (unitObj B)) (unitObj B)).inv := by
  rw [kellyK_g4, tensorRightHom₁₁_comp_g4, tensorRightHom₁₁_comp_g4, tensorRightHom₁₁_whiskerLeft_g4]
  simp only [tensorRightIso₁₂, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]

/-- (L3a) `(θ_Z ⊗ U_I) ▷ (R_Z ⊗ U_I) = (R_{R_Z} ⊗ U_I)⁻¹`: the section identity `θ_Z ▷ R_Z = R_{R_Z}⁻¹` tensored with `U_I`;
the tensorators of `− ⊗ U_I` cancel against those inside `whiskerNatRight`. -/
theorem kellyTheta_g4_tensorRight_whiskerRight (Z : B) :
    tensorRightHom₁₁ (kellyTheta_g4 Z) (unitObj B) ▷ (runit Z ⊗ₘ 𝟙 (unitObj B)) =
      (whiskerNatRight (runitNat (runit Z)) (𝟙 (unitObj B))).inv := by
  have h := tensorRightHom₁₁_whiskerRight_g4 (kellyTheta_g4 Z) (runit Z) (unitObj B)
  rw [kellyTheta_g4_whiskerRight, whiskerNatRight_id_inv_g4] at *
  rw [h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- (M1), the modification axiom of `μ` at `(R_Z, U_I)`, solved for `(R_{R_Z} ⊗ U_I)⁻¹`. -/
theorem kelly_M1_g4 (Z : B) :
    (whiskerNatRight (runitNat (runit Z)) (𝟙 (unitObj B))).inv =
      (middleTwoUnitor (Z ⊗ unitObj B) (unitObj B)).hom ▷ (runit Z ⊗ₘ 𝟙 (unitObj B)) ≫
        (middleTwoUnitorTgtNat (runit Z) (𝟙 (unitObj B))).inv ≫
        ((runit Z ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 (unitObj B)) ◁ (middleTwoUnitor Z (unitObj B)).inv := by
  have h := middleTwoUnitor_naturality (runit Z) (𝟙 (unitObj B))
  have hS : middleTwoUnitorSrcNat (runit Z) (𝟙 (unitObj B)) =
      whiskerNatRight (runitNat (runit Z)) (𝟙 (unitObj B)) := rfl
  rw [hS] at h
  rw [← cancel_epi (whiskerNatRight (runitNat (runit Z)) (𝟙 (unitObj B))).hom, Iso.hom_inv_id, ← Category.assoc,
    ← h]
  simp

/-- `E_K`, the right side of (K): the unit cells `μ_{Z⊗I,I}`, `μ_{Z,I⊗I}`, `U_Z ⊗ θ₁`, the naturality cells of `a` at
`(U_Z,U_I,L_I)` and `(R_Z,U_I,U_I)` and the unit constraints `ι` of `⊗` (DERIVATION.md §3). -/
def kellyEK_g4 (Z : B) :
    (runit (Z ⊗ unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc Z (unitObj B) (unitObj B) ⟶
      ((runit Z ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc Z (unitObj B) (unitObj B) :=
  𝟙 _ ⊗≫ (middleTwoUnitor (Z ⊗ unitObj B) (unitObj B)).hom ▷ assoc Z (unitObj B) (unitObj B) ⊗≫
    assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ◁
      ((tensorIdLeft Z (unitObj B) (lunit (unitObj B))).inv ▷ assoc Z (unitObj B) (unitObj B) ≫
        (assocNat (𝟙 Z) (𝟙 (unitObj B)) (lunit (unitObj B))).hom ≫
        assoc Z (unitObj B) (unitObj B ⊗ unitObj B) ◁ tensorLeftHom₁₁ Z unitorsAgreeStep₁.hom ≫
        (middleTwoUnitor Z (unitObj B ⊗ unitObj B)).inv ≫
        (tensorIdRight (runit Z) (unitObj B) (unitObj B)).inv) ⊗≫
    (assocNat (runit Z) (𝟙 (unitObj B)) (𝟙 (unitObj B))).inv ⊗≫ 𝟙 _

/-- `E_Θ`, the common value of (Θ) and (H): `μ_{Z,I}⁻¹` on the second factor, `μ_{Z⊗I,I}`, the inverse of `R_Z ⊗ L_{U_I}`
and the inverse naturality cell of `a` at `(R_Z,U_I,U_I)` (DERIVATION.md §5). -/
def kellyETheta_g4 (Z : B) :
    ((runit (Z ⊗ unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc Z (unitObj B) (unitObj B)) ≫ (𝟙 Z ⊗ₘ lunit (unitObj B)) ⟶
      (((runit Z ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc Z (unitObj B) (unitObj B)) ≫
        (𝟙 Z ⊗ₘ lunit (unitObj B)) :=
  𝟙 _ ⊗≫ (runit (Z ⊗ unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (middleTwoUnitor Z (unitObj B)).inv ⊗≫
    (middleTwoUnitor (Z ⊗ unitObj B) (unitObj B)).hom ▷ (runit Z ⊗ₘ 𝟙 (unitObj B)) ⊗≫
    assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ◁ (whiskerNatLeft (runit Z) (lunitNat (𝟙 (unitObj B)))).inv ⊗≫
    (assocNat (runit Z) (𝟙 (unitObj B)) (𝟙 (unitObj B))).inv ▷ (𝟙 Z ⊗ₘ lunit (unitObj B)) ⊗≫ 𝟙 _

/-- (Θ) `(θ_Z ⊗ U_I) ▷ a ▷ (U_Z ⊗ L_I) = E_Θ` (DERIVATION.md §5): from (L3a) and (M1). -/
theorem kelly_Theta_g4 (Z : B) :
    tensorRightHom₁₁ (kellyTheta_g4 Z) (unitObj B) ▷ assoc Z (unitObj B) (unitObj B) ▷
        (𝟙 Z ⊗ₘ lunit (unitObj B)) = kellyETheta_g4 Z := by
  -- (L3a) + (M1): `(θ_Z ⊗ U_I) ▷ (R_Z ⊗ U_I)` through the μ-axiom
  have h1 : tensorRightHom₁₁ (kellyTheta_g4 Z) (unitObj B) ▷ (runit Z ⊗ₘ 𝟙 (unitObj B)) =
      (middleTwoUnitor (Z ⊗ unitObj B) (unitObj B)).hom ▷ (runit Z ⊗ₘ 𝟙 (unitObj B)) ≫
        (middleTwoUnitorTgtNat (runit Z) (𝟙 (unitObj B))).inv ≫
        ((runit Z ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 (unitObj B)) ◁ (middleTwoUnitor Z (unitObj B)).inv :=
    (kellyTheta_g4_tensorRight_whiskerRight Z).trans (kelly_M1_g4 Z)
  -- the context `▷ (a ⊙ (U_Z ⊗ L_I))` through `μ` (interchange)
  have h2 := (whisker_exchange (tensorRightHom₁₁ (kellyTheta_g4 Z) (unitObj B))
    (middleTwoUnitor Z (unitObj B)).inv).symm
  have h3 : tensorRightHom₁₁ (kellyTheta_g4 Z) (unitObj B) ▷
        (assoc Z (unitObj B) (unitObj B) ≫ (𝟙 Z ⊗ₘ lunit (unitObj B))) =
      (runit (Z ⊗ unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (middleTwoUnitor Z (unitObj B)).inv ≫
        tensorRightHom₁₁ (kellyTheta_g4 Z) (unitObj B) ▷ (runit Z ⊗ₘ 𝟙 (unitObj B)) ≫
        ((runit Z ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 (unitObj B)) ◁ (middleTwoUnitor Z (unitObj B)).hom := by
    rw [← Category.assoc, ← h2]; simp
  calc _ = 𝟙 _ ⊗≫ tensorRightHom₁₁ (kellyTheta_g4 Z) (unitObj B) ▷
          (assoc Z (unitObj B) (unitObj B) ≫ (𝟙 Z ⊗ₘ lunit (unitObj B))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((runit (Z ⊗ unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (middleTwoUnitor Z (unitObj B)).inv ≫
          ((middleTwoUnitor (Z ⊗ unitObj B) (unitObj B)).hom ▷ (runit Z ⊗ₘ 𝟙 (unitObj B)) ≫
            (middleTwoUnitorTgtNat (runit Z) (𝟙 (unitObj B))).inv ≫
            ((runit Z ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 (unitObj B)) ◁ (middleTwoUnitor Z (unitObj B)).inv) ≫
          ((runit Z ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 (unitObj B)) ◁ (middleTwoUnitor Z (unitObj B)).hom) ⊗≫ 𝟙 _ := by
        rw [h3, h1]
    _ = kellyETheta_g4 Z := by
        simp only [kellyETheta_g4, middleTwoUnitorTgtNat, compNat, Iso.trans_inv, Iso.symm_inv,
          whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc, whiskerLeft_inv_hom_assoc, whiskerLeft_inv_hom,
          Category.comp_id]
        bicategory

/-- (T2) `U_Z ⊗ θ₂⁻¹` through the cells of (U2)/(U3): `(U_Z ⊗ (υ⁻¹ ⊗ U_I)) ; (U_Z ⊗ λ_{I,I}) = (U_Z ⊗ μ_{I,I}) ; ((U_Z ⊗ a_{I,I,I}) ◁ (U_Z ⊗ θ₁))`
— the `Z = I` case of the λ-identity, `θ₂ = υ ⊗ U_I` (G1's `unitorsAgreeStep₂_hom_eq`), under `U_Z ⊗ −`, with
`θ₂⁻¹ = μ_{I,I} ; (a ◁ θ₁) ; λ_{I,I}⁻¹` (`unitorsAgreeStep₂_inv`). -/
theorem kelly_T2_g4 (Z : B) :
    tensorLeftHom₁₁ Z (tensorRightHom₁₁ unitorsAgreeInv (unitObj B)) ≫
        (tensorLeftIso₁₂ Z (leftTwoUnitor (unitObj B) (unitObj B))).hom =
      (tensorLeftIso₁₂ Z (middleTwoUnitor (unitObj B) (unitObj B))).hom ≫
        (𝟙 Z ⊗ₘ assoc (unitObj B) (unitObj B) (unitObj B)) ◁ tensorLeftHom₁₁ Z unitorsAgreeStep₁.hom := by
  have hθ₂ : tensorRightHom₁₁ unitorsAgreeInv (unitObj B) = unitorsAgreeStep₂.inv := by
    rw [← cancel_mono unitorsAgreeStep₂.hom, Iso.inv_hom_id, unitorsAgreeStep₂_hom_eq]
    change tensorRightHom₁₁ unitorsAgreeInv (unitObj B) ≫ tensorRightHom₁₁ unitorsAgree (unitObj B) = 𝟙 _
    rw [← tensorRightHom₁₁_comp_g4, unitorsAgreeInv, unitorsAgree, Iso.inv_hom_id]
    exact (tensorRight (unitObj B)).map₂_id _
  have hc : (tensorFun B).map₂ ((𝟙 (𝟙 Z) ×ₘ (leftTwoUnitor (unitObj B) (unitObj B)).inv :
        (𝟙 Z ×ₘ leftTwoUnitorTgt (unitObj B) (unitObj B)) ⟶ (𝟙 Z ×ₘ leftTwoUnitorSrc (unitObj B) (unitObj B)))) ≫
      (tensorFun B).map₂ ((𝟙 (𝟙 Z) ×ₘ (leftTwoUnitor (unitObj B) (unitObj B)).hom :
        (𝟙 Z ×ₘ leftTwoUnitorSrc (unitObj B) (unitObj B)) ⟶ (𝟙 Z ×ₘ leftTwoUnitorTgt (unitObj B) (unitObj B)))) =
      𝟙 _ := by
    change tensorLeftHom₁₁ Z (leftTwoUnitor (unitObj B) (unitObj B)).inv ≫
      tensorLeftHom₁₁ Z (leftTwoUnitor (unitObj B) (unitObj B)).hom = 𝟙 _
    rw [← tensorLeftHom₁₁_comp, Iso.inv_hom_id]
    exact (tensorLeft Z).map₂_id _
  rw [hθ₂, unitorsAgreeStep₂_inv, tensorLeftHom₁₁_comp, tensorLeftHom₁₁_comp, tensorLeftHom₁₁_whiskerLeft]
  simp only [tensorLeftIso₁₂, tensorLeftChi, tensorLeft_mapComp_eq, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc, tensorLeftHom₁₁, reassoc_of% hc,
    Category.comp_id, Iso.hom_inv_id_assoc, Iso.hom_inv_id]

/-- (aN) the 2-cell naturality of the associator at `(𝟙_{U_Z}, υ⁻¹, 𝟙_{U_I})`: `((U_Z ⊗ υ⁻¹) ⊗ U_I) ▷ a ; a_{(U_Z,L_I,U_I)} =
a_{(U_Z,R_I,U_I)} ; a_{Z,I⊗I,I} ◁ (U_Z ⊗ (υ⁻¹ ⊗ U_I))` (Mathlib `StrongTrans.naturality_naturality` of `a`). -/
theorem kelly_aN_g4 (Z : B) :
    tensorRightHom₁₁ (tensorLeftHom₁₁ Z unitorsAgreeInv) (unitObj B) ▷ assoc Z (unitObj B) (unitObj B) ≫
        (assocNat (𝟙 Z) (lunit (unitObj B)) (𝟙 (unitObj B))).hom =
      (assocNat (𝟙 Z) (runit (unitObj B)) (𝟙 (unitObj B))).hom ≫
        assoc Z (unitObj B ⊗ unitObj B) (unitObj B) ◁
          tensorLeftHom₁₁ Z (tensorRightHom₁₁ unitorsAgreeInv (unitObj B)) :=
  (assocEquiv B).hom.naturality_naturality
    ((𝟙 (𝟙 Z) ×ₘ (unitorsAgreeInv ×ₘ 𝟙 (𝟙 (unitObj B)))) :
      (𝟙 Z ×ₘ (runit (unitObj B) ×ₘ 𝟙 (unitObj B))) ⟶ (𝟙 Z ×ₘ (lunit (unitObj B) ×ₘ 𝟙 (unitObj B))))

/-- (K) `(K_Z ⊗ U_I) ▷ a = E_K`: determined by (U2) `unit_XIZW Z I I`, (U3) `unit_XYIW Z I I`, the 2-cell naturality of `a`
at `(𝟙, υ⁻¹, 𝟙)` and `θ₂ = υ ⊗ U_I` (DERIVATION.md §3). The two unit equations enter verbatim (`rw`), each side pasted as a
parenthesised `⊗≫`-chain between structural steps closed by `bicategory`. -/
theorem kelly_K_g4 (Z : B) :
    tensorRightHom₁₁ (kellyK_g4 Z) (unitObj B) ▷ assoc Z (unitObj B) (unitObj B) = kellyEK_g4 Z := by
  have hU2 := unit_XIZW Z (unitObj B) (unitObj B)
  have hU3 := unit_XYIW Z (unitObj B) (unitObj B)
  calc tensorRightHom₁₁ (kellyK_g4 Z) (unitObj B) ▷ assoc Z (unitObj B) (unitObj B)
      = 𝟙 _ ⊗≫ (tensorRightIso₁₂ (rightTwoUnitor Z (unitObj B)) (unitObj B)).hom ▷ assoc Z (unitObj B) (unitObj B) ⊗≫
          ((assoc Z (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁
            tensorRightHom₁₁ (tensorLeftHom₁₁ Z unitorsAgreeInv) (unitObj B)) ▷ assoc Z (unitObj B) (unitObj B) ⊗≫
          (tensorRightIso₁₂ (middleTwoUnitor Z (unitObj B)) (unitObj B)).inv ▷ assoc Z (unitObj B) (unitObj B) ⊗≫ 𝟙 _ := by
        rw [kellyK_g4_tensorRight]; bicategory
    -- insert `aN_UL'⁻¹ ; aN_UL'` and `aN_R ; tIR ; tIR⁻¹ ; aN_R⁻¹`
    _ = 𝟙 _ ⊗≫ (tensorRightIso₁₂ (rightTwoUnitor Z (unitObj B)) (unitObj B)).hom ▷ assoc Z (unitObj B) (unitObj B) ⊗≫
          ((assoc Z (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁
            tensorRightHom₁₁ (tensorLeftHom₁₁ Z unitorsAgreeInv) (unitObj B)) ▷ assoc Z (unitObj B) (unitObj B) ⊗≫
          ((assoc Z (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (assocNat (𝟙 Z) (lunit (unitObj B)) (𝟙 (unitObj B))).hom ≫
            (assoc Z (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (assocNat (𝟙 Z) (lunit (unitObj B)) (𝟙 (unitObj B))).inv) ⊗≫
          (tensorRightIso₁₂ (middleTwoUnitor Z (unitObj B)) (unitObj B)).inv ▷ assoc Z (unitObj B) (unitObj B) ⊗≫
          ((assocNat (runit Z) (𝟙 (unitObj B)) (𝟙 (unitObj B))).hom ≫
            assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ◁ (tensorIdRight (runit Z) (unitObj B) (unitObj B)).hom ≫
            assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ◁ (tensorIdRight (runit Z) (unitObj B) (unitObj B)).inv ≫
            (assocNat (runit Z) (𝟙 (unitObj B)) (𝟙 (unitObj B))).inv) ⊗≫ 𝟙 _ := by
        simp only [whiskerLeft_hom_inv, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id, Category.id_comp, Category.comp_id]
        bicategory
    -- the right side of (U2), verbatim
    _ = 𝟙 _ ⊗≫ (tensorRightIso₁₂ (rightTwoUnitor Z (unitObj B)) (unitObj B)).hom ▷ assoc Z (unitObj B) (unitObj B) ⊗≫
          ((assoc Z (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁
            tensorRightHom₁₁ (tensorLeftHom₁₁ Z unitorsAgreeInv) (unitObj B)) ▷ assoc Z (unitObj B) (unitObj B) ⊗≫
          (assoc Z (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (assocNat (𝟙 Z) (lunit (unitObj B)) (𝟙 (unitObj B))).hom ⊗≫
          ((assoc Z (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (assocNat (𝟙 Z) (lunit (unitObj B)) (𝟙 (unitObj B))).inv ⊗≫
            (tensorRightIso₁₂ (middleTwoUnitor Z (unitObj B)) (unitObj B)).inv ▷ assoc Z (unitObj B) (unitObj B) ⊗≫
            ((assocNat (runit Z) (𝟙 (unitObj B)) (𝟙 (unitObj B))).hom ≫
              assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ◁ (tensorIdRight (runit Z) (unitObj B) (unitObj B)).hom)) ⊗≫
          assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ◁ (tensorIdRight (runit Z) (unitObj B) (unitObj B)).inv ⊗≫
          (assocNat (runit Z) (𝟙 (unitObj B)) (𝟙 (unitObj B))).inv ⊗≫ 𝟙 _ := by
        bicategory
    -- (U2): its left side, verbatim
    _ = 𝟙 _ ⊗≫ (tensorRightIso₁₂ (rightTwoUnitor Z (unitObj B)) (unitObj B)).hom ▷ assoc Z (unitObj B) (unitObj B) ⊗≫
          ((assoc Z (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁
            tensorRightHom₁₁ (tensorLeftHom₁₁ Z unitorsAgreeInv) (unitObj B)) ▷ assoc Z (unitObj B) (unitObj B) ⊗≫
          (assoc Z (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (assocNat (𝟙 Z) (lunit (unitObj B)) (𝟙 (unitObj B))).hom ⊗≫
          ((assoc Z (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ assoc Z (unitObj B ⊗ unitObj B) (unitObj B) ◁
              (tensorLeftIso₁₂ Z (leftTwoUnitor (unitObj B) (unitObj B))).hom ⊗≫
            (pentagonator Z (unitObj B) (unitObj B) (unitObj B)).hom ▷ (𝟙 Z ⊗ₘ lunit (unitObj B ⊗ unitObj B)) ⊗≫
            assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ◁ (middleTwoUnitor Z (unitObj B ⊗ unitObj B)).inv) ⊗≫
          assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ◁ (tensorIdRight (runit Z) (unitObj B) (unitObj B)).inv ⊗≫
          (assocNat (runit Z) (𝟙 (unitObj B)) (𝟙 (unitObj B))).inv ⊗≫ 𝟙 _ := by
        rw [hU2]
    -- (aN)
    _ = 𝟙 _ ⊗≫ (tensorRightIso₁₂ (rightTwoUnitor Z (unitObj B)) (unitObj B)).hom ▷ assoc Z (unitObj B) (unitObj B) ⊗≫
          (assoc Z (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁
            (tensorRightHom₁₁ (tensorLeftHom₁₁ Z unitorsAgreeInv) (unitObj B) ▷ assoc Z (unitObj B) (unitObj B) ≫
              (assocNat (𝟙 Z) (lunit (unitObj B)) (𝟙 (unitObj B))).hom) ⊗≫
          (assoc Z (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ assoc Z (unitObj B ⊗ unitObj B) (unitObj B) ◁
            (tensorLeftIso₁₂ Z (leftTwoUnitor (unitObj B) (unitObj B))).hom ⊗≫
          (pentagonator Z (unitObj B) (unitObj B) (unitObj B)).hom ▷ (𝟙 Z ⊗ₘ lunit (unitObj B ⊗ unitObj B)) ⊗≫
          assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ◁ (middleTwoUnitor Z (unitObj B ⊗ unitObj B)).inv ⊗≫
          assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ◁ (tensorIdRight (runit Z) (unitObj B) (unitObj B)).inv ⊗≫
          (assocNat (runit Z) (𝟙 (unitObj B)) (𝟙 (unitObj B))).inv ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (tensorRightIso₁₂ (rightTwoUnitor Z (unitObj B)) (unitObj B)).hom ▷ assoc Z (unitObj B) (unitObj B) ⊗≫
          (assoc Z (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁
            ((assocNat (𝟙 Z) (runit (unitObj B)) (𝟙 (unitObj B))).hom ≫
              assoc Z (unitObj B ⊗ unitObj B) (unitObj B) ◁
                tensorLeftHom₁₁ Z (tensorRightHom₁₁ unitorsAgreeInv (unitObj B))) ⊗≫
          (assoc Z (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ assoc Z (unitObj B ⊗ unitObj B) (unitObj B) ◁
            (tensorLeftIso₁₂ Z (leftTwoUnitor (unitObj B) (unitObj B))).hom ⊗≫
          (pentagonator Z (unitObj B) (unitObj B) (unitObj B)).hom ▷ (𝟙 Z ⊗ₘ lunit (unitObj B ⊗ unitObj B)) ⊗≫
          assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ◁ (middleTwoUnitor Z (unitObj B ⊗ unitObj B)).inv ⊗≫
          assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ◁ (tensorIdRight (runit Z) (unitObj B) (unitObj B)).inv ⊗≫
          (assocNat (runit Z) (𝟙 (unitObj B)) (𝟙 (unitObj B))).inv ⊗≫ 𝟙 _ := by
        rw [kelly_aN_g4]
    -- (T2)
    _ = 𝟙 _ ⊗≫ (tensorRightIso₁₂ (rightTwoUnitor Z (unitObj B)) (unitObj B)).hom ▷ assoc Z (unitObj B) (unitObj B) ⊗≫
          (assoc Z (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (assocNat (𝟙 Z) (runit (unitObj B)) (𝟙 (unitObj B))).hom ⊗≫
          (assoc Z (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ assoc Z (unitObj B ⊗ unitObj B) (unitObj B) ◁
            (tensorLeftHom₁₁ Z (tensorRightHom₁₁ unitorsAgreeInv (unitObj B)) ≫
              (tensorLeftIso₁₂ Z (leftTwoUnitor (unitObj B) (unitObj B))).hom) ⊗≫
          (pentagonator Z (unitObj B) (unitObj B) (unitObj B)).hom ▷ (𝟙 Z ⊗ₘ lunit (unitObj B ⊗ unitObj B)) ⊗≫
          assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ◁ (middleTwoUnitor Z (unitObj B ⊗ unitObj B)).inv ⊗≫
          assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ◁ (tensorIdRight (runit Z) (unitObj B) (unitObj B)).inv ⊗≫
          (assocNat (runit Z) (𝟙 (unitObj B)) (𝟙 (unitObj B))).inv ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (tensorRightIso₁₂ (rightTwoUnitor Z (unitObj B)) (unitObj B)).hom ▷ assoc Z (unitObj B) (unitObj B) ⊗≫
          (assoc Z (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (assocNat (𝟙 Z) (runit (unitObj B)) (𝟙 (unitObj B))).hom ⊗≫
          (assoc Z (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ assoc Z (unitObj B ⊗ unitObj B) (unitObj B) ◁
            ((tensorLeftIso₁₂ Z (middleTwoUnitor (unitObj B) (unitObj B))).hom ≫
              (𝟙 Z ⊗ₘ assoc (unitObj B) (unitObj B) (unitObj B)) ◁ tensorLeftHom₁₁ Z unitorsAgreeStep₁.hom) ⊗≫
          (pentagonator Z (unitObj B) (unitObj B) (unitObj B)).hom ▷ (𝟙 Z ⊗ₘ lunit (unitObj B ⊗ unitObj B)) ⊗≫
          assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ◁ (middleTwoUnitor Z (unitObj B ⊗ unitObj B)).inv ⊗≫
          assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ◁ (tensorIdRight (runit Z) (unitObj B) (unitObj B)).inv ⊗≫
          (assocNat (runit Z) (𝟙 (unitObj B)) (𝟙 (unitObj B))).inv ⊗≫ 𝟙 _ := by
        rw [kelly_T2_g4]
    -- the interchange of `π` with `U_Z ⊗ θ₁`
    _ = 𝟙 _ ⊗≫ (tensorRightIso₁₂ (rightTwoUnitor Z (unitObj B)) (unitObj B)).hom ▷ assoc Z (unitObj B) (unitObj B) ⊗≫
          (assoc Z (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (assocNat (𝟙 Z) (runit (unitObj B)) (𝟙 (unitObj B))).hom ⊗≫
          (assoc Z (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ assoc Z (unitObj B ⊗ unitObj B) (unitObj B) ◁
            (tensorLeftIso₁₂ Z (middleTwoUnitor (unitObj B) (unitObj B))).hom ⊗≫
          (((assoc Z (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc Z (unitObj B ⊗ unitObj B) (unitObj B) ≫
              (𝟙 Z ⊗ₘ assoc (unitObj B) (unitObj B) (unitObj B))) ◁ tensorLeftHom₁₁ Z unitorsAgreeStep₁.hom ≫
            (pentagonator Z (unitObj B) (unitObj B) (unitObj B)).hom ▷ (𝟙 Z ⊗ₘ lunit (unitObj B ⊗ unitObj B))) ⊗≫
          assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ◁ (middleTwoUnitor Z (unitObj B ⊗ unitObj B)).inv ⊗≫
          assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ◁ (tensorIdRight (runit Z) (unitObj B) (unitObj B)).inv ⊗≫
          (assocNat (runit Z) (𝟙 (unitObj B)) (𝟙 (unitObj B))).inv ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (tensorRightIso₁₂ (rightTwoUnitor Z (unitObj B)) (unitObj B)).hom ▷ assoc Z (unitObj B) (unitObj B) ⊗≫
          (assoc Z (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (assocNat (𝟙 Z) (runit (unitObj B)) (𝟙 (unitObj B))).hom ⊗≫
          (assoc Z (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ assoc Z (unitObj B ⊗ unitObj B) (unitObj B) ◁
            (tensorLeftIso₁₂ Z (middleTwoUnitor (unitObj B) (unitObj B))).hom ⊗≫
          ((pentagonator Z (unitObj B) (unitObj B) (unitObj B)).hom ▷ (𝟙 Z ⊗ₘ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B))) ≫
            (assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ≫ assoc Z (unitObj B) (unitObj B ⊗ unitObj B)) ◁
              tensorLeftHom₁₁ Z unitorsAgreeStep₁.hom) ⊗≫
          assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ◁ (middleTwoUnitor Z (unitObj B ⊗ unitObj B)).inv ⊗≫
          assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ◁ (tensorIdRight (runit Z) (unitObj B) (unitObj B)).inv ⊗≫
          (assocNat (runit Z) (𝟙 (unitObj B)) (𝟙 (unitObj B))).inv ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    -- (U3): its left side, verbatim
    _ = 𝟙 _ ⊗≫ (tensorRightIso₁₂ (rightTwoUnitor Z (unitObj B)) (unitObj B)).hom ▷ assoc Z (unitObj B) (unitObj B) ⊗≫
          (assoc Z (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (assocNat (𝟙 Z) (runit (unitObj B)) (𝟙 (unitObj B))).hom ⊗≫
          ((assoc Z (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ assoc Z (unitObj B ⊗ unitObj B) (unitObj B) ◁
              (tensorLeftIso₁₂ Z (middleTwoUnitor (unitObj B) (unitObj B))).hom ⊗≫
            (pentagonator Z (unitObj B) (unitObj B) (unitObj B)).hom ▷
              (𝟙 Z ⊗ₘ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B))) ⊗≫
            𝟙 (assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ≫ assoc Z (unitObj B) (unitObj B ⊗ unitObj B) ≫
              (𝟙 Z ⊗ₘ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B))))) ⊗≫
          (assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ≫ assoc Z (unitObj B) (unitObj B ⊗ unitObj B)) ◁
            tensorLeftHom₁₁ Z unitorsAgreeStep₁.hom ⊗≫
          assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ◁ (middleTwoUnitor Z (unitObj B ⊗ unitObj B)).inv ⊗≫
          assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ◁ (tensorIdRight (runit Z) (unitObj B) (unitObj B)).inv ⊗≫
          (assocNat (runit Z) (𝟙 (unitObj B)) (𝟙 (unitObj B))).inv ⊗≫ 𝟙 _ := by
        bicategory
    -- (U3): its right side, verbatim
    _ = 𝟙 _ ⊗≫ (tensorRightIso₁₂ (rightTwoUnitor Z (unitObj B)) (unitObj B)).hom ▷ assoc Z (unitObj B) (unitObj B) ⊗≫
          (assoc Z (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (assocNat (𝟙 Z) (runit (unitObj B)) (𝟙 (unitObj B))).hom ⊗≫
          ((assoc Z (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (assocNat (𝟙 Z) (runit (unitObj B)) (𝟙 (unitObj B))).inv ⊗≫
            (tensorRightIso₁₂ (rightTwoUnitor Z (unitObj B)) (unitObj B)).inv ▷ assoc Z (unitObj B) (unitObj B) ⊗≫
            (middleTwoUnitor (Z ⊗ unitObj B) (unitObj B)).hom ▷ assoc Z (unitObj B) (unitObj B) ⊗≫
            assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ◁
              ((tensorIdLeft Z (unitObj B) (lunit (unitObj B))).inv ▷ assoc Z (unitObj B) (unitObj B) ≫
                (assocNat (𝟙 Z) (𝟙 (unitObj B)) (lunit (unitObj B))).hom)) ⊗≫
          (assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ≫ assoc Z (unitObj B) (unitObj B ⊗ unitObj B)) ◁
            tensorLeftHom₁₁ Z unitorsAgreeStep₁.hom ⊗≫
          assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ◁ (middleTwoUnitor Z (unitObj B ⊗ unitObj B)).inv ⊗≫
          assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ◁ (tensorIdRight (runit Z) (unitObj B) (unitObj B)).inv ⊗≫
          (assocNat (runit Z) (𝟙 (unitObj B)) (𝟙 (unitObj B))).inv ⊗≫ 𝟙 _ := by
        rw [hU3]
    -- cancel `aN_UR ; aN_UR⁻¹` and `(ρ ⊗ U_I) ; (ρ ⊗ U_I)⁻¹`
    _ = 𝟙 _ ⊗≫ ((tensorRightIso₁₂ (rightTwoUnitor Z (unitObj B)) (unitObj B)).hom ▷ assoc Z (unitObj B) (unitObj B) ≫
            (α_ _ _ _).hom ≫
            (assoc Z (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (assocNat (𝟙 Z) (runit (unitObj B)) (𝟙 (unitObj B))).hom ≫
            (assoc Z (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (assocNat (𝟙 Z) (runit (unitObj B)) (𝟙 (unitObj B))).inv ≫
            (α_ _ _ _).inv ≫
            (tensorRightIso₁₂ (rightTwoUnitor Z (unitObj B)) (unitObj B)).inv ▷ assoc Z (unitObj B) (unitObj B)) ⊗≫
          (middleTwoUnitor (Z ⊗ unitObj B) (unitObj B)).hom ▷ assoc Z (unitObj B) (unitObj B) ⊗≫
          assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ◁
            ((tensorIdLeft Z (unitObj B) (lunit (unitObj B))).inv ▷ assoc Z (unitObj B) (unitObj B) ≫
              (assocNat (𝟙 Z) (𝟙 (unitObj B)) (lunit (unitObj B))).hom) ⊗≫
          (assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ≫ assoc Z (unitObj B) (unitObj B ⊗ unitObj B)) ◁
            tensorLeftHom₁₁ Z unitorsAgreeStep₁.hom ⊗≫
          assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ◁ (middleTwoUnitor Z (unitObj B ⊗ unitObj B)).inv ⊗≫
          assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ◁ (tensorIdRight (runit Z) (unitObj B) (unitObj B)).inv ⊗≫
          (assocNat (runit Z) (𝟙 (unitObj B)) (𝟙 (unitObj B))).inv ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (middleTwoUnitor (Z ⊗ unitObj B) (unitObj B)).hom ▷ assoc Z (unitObj B) (unitObj B) ⊗≫
          assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ◁
            ((tensorIdLeft Z (unitObj B) (lunit (unitObj B))).inv ▷ assoc Z (unitObj B) (unitObj B) ≫
              (assocNat (𝟙 Z) (𝟙 (unitObj B)) (lunit (unitObj B))).hom) ⊗≫
          (assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ≫ assoc Z (unitObj B) (unitObj B ⊗ unitObj B)) ◁
            tensorLeftHom₁₁ Z unitorsAgreeStep₁.hom ⊗≫
          assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ◁ (middleTwoUnitor Z (unitObj B ⊗ unitObj B)).inv ⊗≫
          assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ◁ (tensorIdRight (runit Z) (unitObj B) (unitObj B)).inv ⊗≫
          (assocNat (runit Z) (𝟙 (unitObj B)) (𝟙 (unitObj B))).inv ⊗≫ 𝟙 _ := by
        simp only [whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight, Category.comp_id,
          Category.id_comp]
        bicategory
    _ = kellyEK_g4 Z := by
        simp only [kellyEK_g4]; bicategory

/-- (J) the residual: a square of the constraint cells `ι`, `χ` of `⊗` and the identity-1-cell pseudonaturality cells
`R_{U_Z}`, `L_{U_I}` (DERIVATION.md §6; pseudofunctor coherence, no Stay axiom). -/
theorem kelly_J_g4 (Z : B) :
    (tensorIdLeft Z (unitObj B) (lunit (unitObj B))).inv ▷ (runit Z ⊗ₘ 𝟙 (unitObj B)) ≫
      (whiskerNatRight (runitNat (𝟙 Z)) (lunit (unitObj B))).hom ≫
      (tensorIdRight (runit Z) (unitObj B) (unitObj B)).inv ▷ (𝟙 Z ⊗ₘ lunit (unitObj B)) =
    (whiskerNatLeft (runit Z) (lunitNat (𝟙 (unitObj B)))).inv := by
  -- the identity-1-cell pseudonaturality cells are the unit constraints (`StrongTrans.naturality_id`)
  have hn : (runitNat (𝟙 Z)).hom =
      ((tensorFun B).mapId (Z, unitObj B)).hom ▷ runit Z ≫ (λ_ (runit Z)).hom ≫ (ρ_ (runit Z)).inv := by
    have h := (runitEquiv B).hom.naturality_id Z
    have h2 : (rightUnitSource B (tensorFun B) (unitObj B)).mapId Z = (tensorFun B).mapId (Z, unitObj B) :=
      tensorRight_mapId (unitObj B) Z
    rw [h2] at h
    simp only [Pseudofunctor.id] at h
    erw [Bicategory.whiskerLeft_id, Category.comp_id] at h
    exact h
  have hn' : (lunitNat (𝟙 (unitObj B))).hom =
      ((tensorFun B).mapId (unitObj B, unitObj B)).hom ▷ lunit (unitObj B) ≫ (λ_ (lunit (unitObj B))).hom ≫
        (ρ_ (lunit (unitObj B))).inv := by
    have h := (lunitEquiv B).hom.naturality_id (unitObj B)
    have h2 : (leftUnitSource B (tensorFun B) (unitObj B)).mapId (unitObj B) =
        (tensorFun B).mapId (unitObj B, unitObj B) :=
      tensorLeft_mapId (unitObj B) (unitObj B)
    rw [h2] at h
    simp only [Pseudofunctor.id] at h
    erw [Bicategory.whiskerLeft_id, Category.comp_id] at h
    exact h
  -- the two whiskered unit constraints through the tensorator (`map₂_whisker_right`)
  have hw1 : (tensorFun B).map₂ (((tensorFun B).mapId (Z, unitObj B)).inv ×ₘ 𝟙 (lunit (unitObj B))) ▷
        (runit Z ⊗ₘ 𝟙 (unitObj B)) =
      ((tensorFun B).mapComp (𝟙 (Z ⊗ unitObj B) ×ₘ lunit (unitObj B)) (runit Z ×ₘ 𝟙 (unitObj B))).inv ≫
        (tensorFun B).map₂ ((((tensorFun B).mapId (Z, unitObj B)).inv ×ₘ 𝟙 (lunit (unitObj B))) ▷
          (runit Z ×ₘ 𝟙 (unitObj B))) ≫
        ((tensorFun B).mapComp ((𝟙 Z ⊗ₘ 𝟙 (unitObj B)) ×ₘ lunit (unitObj B)) (runit Z ×ₘ 𝟙 (unitObj B))).hom := by
    rw [Pseudofunctor.map₂_whisker_right]; simp
  have hw2 : (tensorFun B).map₂ (𝟙 (runit Z) ×ₘ ((tensorFun B).mapId (unitObj B, unitObj B)).inv) ▷
        (𝟙 Z ⊗ₘ lunit (unitObj B)) =
      ((tensorFun B).mapComp (runit Z ×ₘ 𝟙 (unitObj B ⊗ unitObj B)) (𝟙 Z ×ₘ lunit (unitObj B))).inv ≫
        (tensorFun B).map₂ ((𝟙 (runit Z) ×ₘ ((tensorFun B).mapId (unitObj B, unitObj B)).inv) ▷
          (𝟙 Z ×ₘ lunit (unitObj B))) ≫
        ((tensorFun B).mapComp (runit Z ×ₘ (𝟙 (unitObj B) ⊗ₘ 𝟙 (unitObj B))) (𝟙 Z ×ₘ lunit (unitObj B))).hom := by
    rw [Pseudofunctor.map₂_whisker_right]; simp
  simp only [tensorIdLeft, tensorIdRight, whiskerNatRight, whiskerNatLeft, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Iso.refl_hom, Iso.refl_inv, Category.assoc]
  rw [hw1, hw2]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  apply Prod.ext
  · simp [hn]
  · rw [← cancel_mono (lunitNat (𝟙 (unitObj B))).hom, Iso.inv_hom_id, hn']
    simp

/-- (L4a) the naturality cell of `U_Z ⊗ −` at `L_{L_I}` is `(U_Z ⊗ θ₁) ▷ (U_Z ⊗ L_I)`: the section identity
`θ₁ ▷ L_I = L_{L_I}` (`θ₁ = L_{L_I} / L_I`) under `U_Z ⊗ −`, the tensorators cancelling. -/
theorem kelly_L4a_g4 (Z : B) :
    (whiskerNatLeft (𝟙 Z) (lunitNat (lunit (unitObj B)))).hom =
      tensorLeftHom₁₁ Z unitorsAgreeStep₁.hom ▷ (𝟙 Z ⊗ₘ lunit (unitObj B)) := by
  have hθ : unitorsAgreeStep₁.hom ▷ lunit (unitObj B) = (lunitNat (lunit (unitObj B))).hom :=
    Bicategory.whiskerRight_rightCancel (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (unitObj B))
      (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) (unitObj B))
      (Pseudofunctor.AdjEquiv.app (lunitEquiv B) (unitObj B)).left_triangle_hom _
  rw [whiskerNatLeft_id_hom_g4, ← hθ, tensorLeftHom₁₁_whiskerRight]
  simp only [tensorLeftChi, tensorLeft_mapComp_eq, Iso.symm_hom, Iso.symm_inv, Category.assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- (M2') the modification axiom of `μ` at `(U_Z, L_I)` (`middleTwoUnitor_naturality (𝟙 Z) (lunit I)`), solved for
`μ_{Z,I⊗I}⁻¹ ▷ (U_Z ⊗ L_I)`, with the target cell written through (L4a). -/
theorem kelly_M2_g4 (Z : B) :
    (α_ ((𝟙 Z ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ lunit (unitObj B)) (assoc Z (unitObj B) (unitObj B))
        (𝟙 Z ⊗ₘ lunit (unitObj B))).inv ≫
      (assocNat (𝟙 Z) (𝟙 (unitObj B)) (lunit (unitObj B))).hom ▷ (𝟙 Z ⊗ₘ lunit (unitObj B)) ≫
      (α_ _ _ _).hom ≫
      assoc Z (unitObj B) (unitObj B ⊗ unitObj B) ◁
        (tensorLeftHom₁₁ Z unitorsAgreeStep₁.hom ▷ (𝟙 Z ⊗ₘ lunit (unitObj B))) ≫
      (α_ _ _ _).inv ≫ (middleTwoUnitor Z (unitObj B ⊗ unitObj B)).inv ▷ (𝟙 Z ⊗ₘ lunit (unitObj B)) =
    ((𝟙 Z ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ lunit (unitObj B)) ◁ (middleTwoUnitor Z (unitObj B)).inv ≫
      (whiskerNatRight (runitNat (𝟙 Z)) (lunit (unitObj B))).hom := by
  have h := middleTwoUnitor_naturality (𝟙 Z) (lunit (unitObj B))
  have hS : middleTwoUnitorSrcNat (𝟙 Z) (lunit (unitObj B)) =
      whiskerNatRight (runitNat (𝟙 Z)) (lunit (unitObj B)) := rfl
  have hT : (middleTwoUnitorTgtNat (𝟙 Z) (lunit (unitObj B))).hom =
      (α_ _ _ _).inv ≫ (assocNat (𝟙 Z) (𝟙 (unitObj B)) (lunit (unitObj B))).hom ▷ (𝟙 Z ⊗ₘ lunit (unitObj B)) ≫
        (α_ _ _ _).hom ≫
        assoc Z (unitObj B) (unitObj B ⊗ unitObj B) ◁
          (tensorLeftHom₁₁ Z unitorsAgreeStep₁.hom ▷ (𝟙 Z ⊗ₘ lunit (unitObj B))) ≫ (α_ _ _ _).inv := by
    simp only [middleTwoUnitorTgtNat, compNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      kelly_L4a_g4, Category.assoc]
  rw [hS, hT] at h
  rw [← cancel_epi (((𝟙 Z ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ lunit (unitObj B)) ◁ (middleTwoUnitor Z (unitObj B)).hom),
    whiskerLeft_hom_inv_assoc]
  simp only [← Category.assoc] at h ⊢
  rw [h]
  simp

/-- (H) `E_K ▷ (U_Z ⊗ L_I) = E_Θ`: the μ-axiom at `(U_Z, L_I)`, `θ₁ ▷ L_I = L_{L_I}` and (J) (DERIVATION.md §5-6). -/
theorem kelly_H_g4 (Z : B) :
    kellyEK_g4 Z ▷ (𝟙 Z ⊗ₘ lunit (unitObj B)) = kellyETheta_g4 Z := by
  calc kellyEK_g4 Z ▷ (𝟙 Z ⊗ₘ lunit (unitObj B))
      = 𝟙 _ ⊗≫ (middleTwoUnitor (Z ⊗ unitObj B) (unitObj B)).hom ▷
            (assoc Z (unitObj B) (unitObj B) ≫ (𝟙 Z ⊗ₘ lunit (unitObj B))) ⊗≫
          assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ◁
            ((tensorIdLeft Z (unitObj B) (lunit (unitObj B))).inv ▷
                (assoc Z (unitObj B) (unitObj B) ≫ (𝟙 Z ⊗ₘ lunit (unitObj B))) ≫
              ((α_ _ _ _).inv ≫
                (assocNat (𝟙 Z) (𝟙 (unitObj B)) (lunit (unitObj B))).hom ▷ (𝟙 Z ⊗ₘ lunit (unitObj B)) ≫
                (α_ _ _ _).hom ≫
                assoc Z (unitObj B) (unitObj B ⊗ unitObj B) ◁
                  (tensorLeftHom₁₁ Z unitorsAgreeStep₁.hom ▷ (𝟙 Z ⊗ₘ lunit (unitObj B))) ≫
                (α_ _ _ _).inv ≫
                (middleTwoUnitor Z (unitObj B ⊗ unitObj B)).inv ▷ (𝟙 Z ⊗ₘ lunit (unitObj B))) ≫
              (tensorIdRight (runit Z) (unitObj B) (unitObj B)).inv ▷ (𝟙 Z ⊗ₘ lunit (unitObj B))) ⊗≫
          (assocNat (runit Z) (𝟙 (unitObj B)) (𝟙 (unitObj B))).inv ▷ (𝟙 Z ⊗ₘ lunit (unitObj B)) ⊗≫ 𝟙 _ := by
        simp only [kellyEK_g4]; bicategory
    _ = 𝟙 _ ⊗≫ (middleTwoUnitor (Z ⊗ unitObj B) (unitObj B)).hom ▷
            (assoc Z (unitObj B) (unitObj B) ≫ (𝟙 Z ⊗ₘ lunit (unitObj B))) ⊗≫
          assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ◁
            ((tensorIdLeft Z (unitObj B) (lunit (unitObj B))).inv ▷
                (assoc Z (unitObj B) (unitObj B) ≫ (𝟙 Z ⊗ₘ lunit (unitObj B))) ≫
              (((𝟙 Z ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ lunit (unitObj B)) ◁ (middleTwoUnitor Z (unitObj B)).inv ≫
                (whiskerNatRight (runitNat (𝟙 Z)) (lunit (unitObj B))).hom) ≫
              (tensorIdRight (runit Z) (unitObj B) (unitObj B)).inv ▷ (𝟙 Z ⊗ₘ lunit (unitObj B))) ⊗≫
          (assocNat (runit Z) (𝟙 (unitObj B)) (𝟙 (unitObj B))).inv ▷ (𝟙 Z ⊗ₘ lunit (unitObj B)) ⊗≫ 𝟙 _ := by
        rw [kelly_M2_g4]
    _ = 𝟙 _ ⊗≫ (middleTwoUnitor (Z ⊗ unitObj B) (unitObj B)).hom ▷
            (assoc Z (unitObj B) (unitObj B) ≫ (𝟙 Z ⊗ₘ lunit (unitObj B))) ⊗≫
          assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ◁
            ((𝟙 (Z ⊗ unitObj B) ⊗ₘ lunit (unitObj B)) ◁ (middleTwoUnitor Z (unitObj B)).inv ≫
              (whiskerNatLeft (runit Z) (lunitNat (𝟙 (unitObj B)))).inv) ⊗≫
          (assocNat (runit Z) (𝟙 (unitObj B)) (𝟙 (unitObj B))).inv ▷ (𝟙 Z ⊗ₘ lunit (unitObj B)) ⊗≫ 𝟙 _ := by
        simp only [Category.assoc]
        rw [← whisker_exchange_assoc, kelly_J_g4]
    _ = 𝟙 _ ⊗≫ ((middleTwoUnitor (Z ⊗ unitObj B) (unitObj B)).hom ▷
            (assoc Z (unitObj B) (unitObj B) ≫ (𝟙 Z ⊗ₘ lunit (unitObj B))) ≫
          (assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ≫ (𝟙 (Z ⊗ unitObj B) ⊗ₘ lunit (unitObj B))) ◁
            (middleTwoUnitor Z (unitObj B)).inv) ⊗≫
          assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ◁ (whiskerNatLeft (runit Z) (lunitNat (𝟙 (unitObj B)))).inv ⊗≫
          (assocNat (runit Z) (𝟙 (unitObj B)) (𝟙 (unitObj B))).inv ▷ (𝟙 Z ⊗ₘ lunit (unitObj B)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((runit (Z ⊗ unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (middleTwoUnitor Z (unitObj B)).inv ≫
            (middleTwoUnitor (Z ⊗ unitObj B) (unitObj B)).hom ▷ (runit Z ⊗ₘ 𝟙 (unitObj B))) ⊗≫
          assoc (Z ⊗ unitObj B) (unitObj B) (unitObj B) ◁ (whiskerNatLeft (runit Z) (lunitNat (𝟙 (unitObj B)))).inv ⊗≫
          (assocNat (runit Z) (𝟙 (unitObj B)) (𝟙 (unitObj B))).inv ▷ (𝟙 Z ⊗ₘ lunit (unitObj B)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = kellyETheta_g4 Z := by
        simp only [kellyETheta_g4]; bicategory

/-- **(★') θ_Z = K_Z** — the content of `lem_unit_identity_rho_mu_upsilon_weak` (DERIVATION.md §2-6). -/
theorem kellyTheta_eq_K_g4 (Z : B) : kellyTheta_g4 Z = kellyK_g4 Z := by
  apply eq_of_tensorRightHom₁₁_eq
  apply eq_of_whiskerRight_eq_g4 (assocUnit Z (unitObj B) (unitObj B))
  apply eq_of_whiskerRight_eq_g4
    (whiskerLeftEquivUnit Z (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (unitObj B)))
  exact (kelly_Theta_g4 Z).trans
    ((kelly_H_g4 Z).symm.trans (congrArg (fun t => t ▷ (𝟙 Z ⊗ₘ lunit (unitObj B))) (kelly_K_g4 Z).symm))

end Cattrace.MonoidalBicategory
