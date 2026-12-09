import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitMates
import Cattrace.Bicategory.Monoidal.SlotUnitForms.HandStage

/-!
# U1: the letter `lunitInvTensor` at a bundle (the mated form of Stay's `unit_IYZW`)

`lunitInvTensor_tensor u t T` is the first of the three unit letters consumed by the bundle-jump lemma L1 (statements by
a36fb, `JumpUnitLetters_stmt.lean` 05:40Z; the statement here is byte-identical): from `(L•_u ⊗ U_t) ⊗ U_T` followed by
`a_{I,u,t} ⊗ U_T`, absorbing into `L•_{u⊗t} ⊗ U_T` (`lunitInvTensor'`) and then the bundle letter `λ•_{u⊗t,T}`
(`lunitInvTensor (u ⊗ t) T`) equals the route through the strands: `a_{(L•_u,U_t,U_T)}` with `tensorIdRight` (the unit of
`a_{I⊗u,t,T}` inserted), the strand letter `λ•_{u,t⊗T}`, the naturality of `L•` at `a_{u,t,T}` and the mated pentagonator
`pentMate₃ I u t T`. It is the mate of Stay's axiom `unit_IYZW u t T` (the prism of `λ_{u,t⊗T}`, `π_{I,u,t,T}`,
`λ_{u⊗t,T}`, `λ_{u,t}`) through the adjoint equivalences `assocEquiv`, `lunitEquiv`.

## The proof

Every letter is de-mated by the injective reduction
`Φ'(θ) := λ⁻¹ ≫ ηF ▷ _ ≫ α ≫ f⁺ ◁ (α⁻¹ ≫ θ ▷ e ≫ εE) ≫ ρ`, with `f⁺ = (L_u ⊗ U_t) ⊗ U_T` (its unit `ηF` is
`whiskerRightEquivUnit` twice) and `e = a_{I,u⊗t,T} ≫ L_{(u⊗t)⊗T}` (its counit `εE` is a `compCounit₂`).
* `Φ'` of the left side is `N₀ := (a_{I,u,t} ⊗ U_T) ◁ (leftTwoUnitor (u ⊗ t) T)⁻¹ ≫ (trComp₁₂ (leftTwoUnitor u t) T)⁻¹`:
  `lunitInvTensor_tensor_lhs_demate` in `SlotUnitForms.UnitMates` (from D1 `lunitInvTensor_demate` and D2
  `lunitInvTensor'_trComp_demate`).
* `Φ'` of the right side is `N₀` too: `lunitInvTensor_tensor_rhs_demate` below, proved under the injective
  `rightCancel (assocUnit u t T)` (whisker by `a_{u,t,T}`). The route: unfold the six letters; exchange `ηF` past the
  inserted unit; D7' `assocNat_lunitInv_demate` turns `a_{(L•_u,U_t,U_T)}` with `tensorIdRight` into the unit of `L_u ⊗ U_{t⊗T}`
  and `a_{(L_u,U_t,U_T)}⁻¹`; D1'' `lunitInvTensor_unit_eq` turns that unit with `λ•_{u,t⊗T}` into the composite unit of
  `a_{I,u,t⊗T} ≫ L_{u⊗(t⊗T)}` and `leftTwoUnitor⁻¹`; Ψ₁ `rhsTail_demate` de-mates the tail `L•_{a_{u,t,T}}`, `pentMate₃`,
  `εE` into the pentagonator and `λ_{a_{u,t,T}}` closed by the composite counit of `a_{I⊗u,t,T} ≫ a_{I,u,t⊗T} ≫ L_{u⊗(t⊗T)}`
  (it uses D5 `pentMate₃_demate`, D6 `lunitInvNaturality_hom_eq` and the rotation `rhsTail_rotation`); one more exchange
  brings the composite unit next to that counit, the composite left triangle (`compUnit₂_left_triangle` of Syllepsis,
  twice) cancels them, and what is left is exactly Stay's `unit_IYZW u t T` (`tensorRightIso₁₂ = trComp₁₂` by `rfl`)
  followed by the cancellation of the inverse pairs `λ_{a}⁻¹ ≫ λ_{a}` and `a_{(L_u,…)} ≫ … ≫ a_{(L_u,…)}⁻¹`.
* `Φ'` is injective: `cancel_epi`/`cancel_mono` on its invertible letters, `leftCancel_whiskerLeft` for `f⁺ ◁ _` (with the
  counit `whiskerRightEquivCounit (whiskerRightEquivCounit (lunitCounit u) t) T`), `rightCancel_whiskerRight` for `_ ▷ e`
  (with the unit `compUnit₂ (assocUnit I (u⊗t) T) (lunitUnit ((u⊗t)⊗T))`); `Iso.ext` closes U1.

Names: `pentMate₁`, `pentMate₃` (the mated pentagonators of the statement file; `pentMate₁` has the type of
`pentagonInvPair` in `ShadowRearrangement` but a different body, through `whiskerRightEquivCounit`), `pentMate₃_demate`
(D5), `rhsTail_demate` (Ψ₁), `lunitInvTensor_tensor_rhs_demate` (hR), `lunitInvTensor_tensor` (U1).

Axioms: `#print axioms lunitInvTensor_tensor` gives `propext`, `Classical.choice`, `Quot.sound`; no `sorry`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

noncomputable section

/-- The pentagonator with its first two letters mated: `X ⊗ a_{Y,Z,W} ≅ a•_{X,Y⊗Z,W} ⊙ (a•_{X,Y,Z} ⊗ W) ⊙ a_{X⊗Y,Z,W} ⊙ a_{X,Y,Z⊗W}`. -/
def pentMate₁ (X Y Z W : B) :
    𝟙 X ⊗ₘ assoc Y Z W ≅
      assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W) :=
  (λ_ _).symm ≪≫ whiskerRightIso (assocCounit X (Y ⊗ Z) W).symm (𝟙 X ⊗ₘ assoc Y Z W) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W) ((λ_ _).symm ≪≫
      whiskerRightIso (whiskerRightEquivCounit (assocCounit X Y Z) W).symm
        (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W) (whiskerLeftIso (assocInv X Y Z ⊗ₘ 𝟙 W) (pentagonator X Y Z W))


/-- The pentagonator with four letters mated: `(X ⊗ a_{Y,Z,W}) ⊙ a•_{X,Y,Z⊗W} ⊙ a•_{X⊗Y,Z,W} ⊙ (a_{X,Y,Z} ⊗ W) ≅ a•_{X,Y⊗Z,W}`. -/
def pentMate₃ (X Y Z W : B) :
    (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≅
      assocInv X (Y ⊗ Z) W :=
  whiskerRightIso (pentMate₁ X Y Z W) (assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W)
      (whiskerRightIso (assocUnit X Y (Z ⊗ W)).symm (assocInv (X ⊗ Y) Z W ≫ (assoc X Y Z ⊗ₘ 𝟙 W))) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W))
      (whiskerRightIso (assocUnit (X ⊗ Y) Z W).symm (assoc X Y Z ⊗ₘ 𝟙 W)) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W) (whiskerRightEquivCounit (assocCounit X Y Z) W) ≪⊗≫
    Iso.refl _


/-! ## The de-mated letters that mention `pentMate₃` (the rest is in `SlotUnitForms.UnitMates`) -/

section PentMateDemate

variable (X Y Z W : B)

set_option hygiene false in
local notation "eA" => (𝟙 X ⊗ₘ assoc Y Z W)
set_option hygiene false in
local notation "eAi" => (𝟙 X ⊗ₘ assocInv Y Z W)
set_option hygiene false in
local notation "Gi" => (assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W)
set_option hygiene false in
local notation "Pw" => ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W)
set_option hygiene false in
local notation "Pi" => (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W))
set_option hygiene false in
local notation "Sw" => (((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) ≫
  assoc X (Y ⊗ Z) W)
set_option hygiene false in
local notation "ηe" => (whiskerLeftEquivUnit X (assocUnit Y Z W))
set_option hygiene false in
local notation "εG" => (compCounit₂ (assocCounit (X ⊗ Y) Z W) (assocCounit X Y (Z ⊗ W)))
set_option hygiene false in
local notation "ηG" => (compUnit₂ (assocUnit (X ⊗ Y) Z W) (assocUnit X Y (Z ⊗ W)))
set_option hygiene false in
local notation "πh" => (pentagonator X Y Z W).hom
set_option hygiene false in
local notation "εPinv" => ((assocCounit X (Y ⊗ Z) W).inv ≫ assocInv X (Y ⊗ Z) W ◁ ((λ_ (assoc X (Y ⊗ Z) W)).inv ≫
  (whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ assoc X (Y ⊗ Z) W))
set_option hygiene false in
local notation "εPhom" => (assocInv X (Y ⊗ Z) W ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).hom ▷ assoc X (Y ⊗ Z) W ≫
  (λ_ (assoc X (Y ⊗ Z) W)).hom) ≫ (assocCounit X (Y ⊗ Z) W).hom)
set_option hygiene false in
local notation "Y₀" => (𝟙 (Sw ≫ eA) ⊗≫ (eA ≫ Gi) ◁ πh ⊗≫ eA ◁ (εG).hom ⊗≫ 𝟙 (𝟙 (X ⊗ ((Y ⊗ Z) ⊗ W)) ≫ eA))

/-- **D5: `pentMate₃` de-mated.** `Π₃ : (U_X ⊗ a_{Y,Z,W}) ⊙ a•_{X,Y,Z⊗W} ⊙ a•_{X⊗Y,Z,W} ⊙ (a_{X,Y,Z} ⊗ U_W) ≅ a•_{X,Y⊗Z,W}`, whiskered by
`a_{X,Y⊗Z,W}` and closed by its counit, is the pentagonator `π` applied to `(a_{X,Y,Z} ⊗ U_W) ⊙ a_{X,Y⊗Z,W} ⊙ (U_X ⊗ a_{Y,Z,W})` with
the last letter supplied by the unit of `U_X ⊗ a_{Y,Z,W}`, the result `a_{X⊗Y,Z,W} ⊙ a_{X,Y,Z⊗W}` cancelled against
`a•_{X,Y,Z⊗W} ⊙ a•_{X⊗Y,Z,W}` by the composite counit (`whiskerRight_unit_inv_transfer` for the pentagon's target,
`whiskerLeft_unit_transfer` for `U_X ⊗ a_{Y,Z,W}`, the counit insertions of `pentMate₁` cancelled). -/
theorem pentMate₃_demate :
    (pentMate₃ X Y Z W).hom ▷ assoc X (Y ⊗ Z) W ≫ (assocCounit X (Y ⊗ Z) W).hom =
      𝟙 Sw ⊗≫ Sw ◁ (ηe).hom ⊗≫ (eA ≫ Gi) ◁ (πh ▷ eAi) ⊗≫ eA ◁ ((εG).hom ▷ eAi) ⊗≫ (ηe).inv := by
  have tri₃ := whiskerLeftEquiv_left_triangle X (assocUnit Y Z W) (assocCounit Y Z W)
    ((assocEquiv B).app (Y, Z, W)).adj.left_triangle_explicit
  have triG := compUnit₂_left_triangle (assocUnit (X ⊗ Y) Z W) (assocCounit (X ⊗ Y) Z W) (assocUnit X Y (Z ⊗ W))
    (assocCounit X Y (Z ⊗ W)) ((assocEquiv B).app (X ⊗ Y, Z, W)).adj.left_triangle_explicit
    ((assocEquiv B).app (X, Y, Z ⊗ W)).adj.left_triangle_explicit
  have tr := whiskerRight_unit_inv_transfer _ _ triG (pentagonator X Y Z W)
  have hε : εPinv ≫ εPhom = 𝟙 _ := by
    simp only [Category.assoc, ← whiskerLeft_comp_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id,
      whiskerLeft_id, Category.id_comp]
  have hA : ((pentMate₃ X Y Z W).hom ▷ assoc X (Y ⊗ Z) W ≫ (assocCounit X (Y ⊗ Z) W).hom) ▷ eA = Y₀ := by
    calc _ = 𝟙 (Sw ≫ eA) ⊗≫ εPinv ▷ (eA ≫ Gi ≫ pentSrc X Y Z W) ⊗≫
            Pi ◁ ((πh ▷ Gi ≫ (ηG).inv) ▷ pentSrc X Y Z W ≫ (λ_ (pentSrc X Y Z W)).hom) ⊗≫
            εPhom ▷ eA := by
          simp only [pentMate₃, pentMate₁, compUnit₂, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
            Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, whiskerRightIso_inv, whiskerLeftIso_inv,
            bicategoricalIsoComp, Category.assoc]
          bicategory
      _ = 𝟙 (Sw ≫ eA) ⊗≫ εPinv ▷ (eA ≫ Gi ≫ pentSrc X Y Z W) ⊗≫
            Pi ◁ ((pentSrc X Y Z W ≫ Gi) ◁ πh ≫ (α_ _ _ _).hom ≫ pentSrc X Y Z W ◁ (εG).hom ≫ (ρ_ _).hom) ⊗≫
            εPhom ▷ eA := by
          rw [tr]
      _ = 𝟙 (Sw ≫ eA) ⊗≫ (εPinv ▷ (eA ≫ Gi ≫ pentSrc X Y Z W) ≫
            (assocInv X (Y ⊗ Z) W ≫ (((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) ≫ assoc X (Y ⊗ Z) W)) ◁
              (eA ◁ (Gi ◁ πh ≫ (εG).hom))) ⊗≫ εPhom ▷ eA := by
          bicategory
      _ = 𝟙 (Sw ≫ eA) ⊗≫ (𝟙 (X ⊗ ((Y ⊗ Z) ⊗ W)) ◁ (eA ◁ (Gi ◁ πh ≫ (εG).hom)) ≫
            εPinv ▷ (eA ≫ 𝟙 (X ⊗ (Y ⊗ (Z ⊗ W))))) ⊗≫ εPhom ▷ eA := by
          rw [← whisker_exchange]
      _ = 𝟙 (Sw ≫ eA) ⊗≫ (eA ≫ Gi) ◁ πh ⊗≫ eA ◁ (εG).hom ⊗≫ (εPinv ≫ εPhom) ▷ eA ⊗≫
            𝟙 (𝟙 (X ⊗ ((Y ⊗ Z) ⊗ W)) ≫ eA) := by
          bicategory
      _ = Y₀ := by rw [hε]; bicategory
  have hB : (𝟙 Sw ⊗≫ Sw ◁ (ηe).hom ⊗≫ (eA ≫ Gi) ◁ (πh ▷ eAi) ⊗≫ eA ◁ ((εG).hom ▷ eAi) ⊗≫ (ηe).inv) ▷ eA = Y₀ := by
    have mir := whiskerLeft_unit_transfer ηe (whiskerLeftEquivCounit X (assocCounit Y Z W)) tri₃
      (Y₀ ≫ (λ_ eA).hom)
    calc _ = Sw ◁ (λ_ eA).inv ≫ (Sw ◁ ((ηe).hom ▷ eA) ≫ Sw ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
            (Y₀ ≫ (λ_ eA).hom) ▷ (eAi ≫ eA) ≫ (α_ _ _ _).inv ≫ (ηe).inv ▷ eA ≫ (λ_ eA).hom) ≫ (λ_ eA).inv := by
          bicategory
      _ = Sw ◁ (λ_ eA).inv ≫ (Sw ◁ (λ_ eA).hom ≫ (Y₀ ≫ (λ_ eA).hom)) ≫ (λ_ eA).inv := by rw [mir]
      _ = Y₀ := by bicategory
  calc _ = rightCancel ηe (((pentMate₃ X Y Z W).hom ▷ assoc X (Y ⊗ Z) W ≫ (assocCounit X (Y ⊗ Z) W).hom) ▷ eA) :=
        (rightCancel_whiskerRight _ _).symm
    _ = rightCancel ηe (_ ▷ eA) := by rw [hA, ← hB]
    _ = _ := rightCancel_whiskerRight _ _

end PentMateDemate

section RhsTail

variable (u t T : B)

set_option hygiene false in
local notation "A₁" => (assoc (unitObj B) u t ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "a₂" => (assoc (unitObj B) (u ⊗ t) T)
set_option hygiene false in
local notation "a₂i" => (assocInv (unitObj B) (u ⊗ t) T)
set_option hygiene false in
local notation "a₃" => (assoc u t T)
set_option hygiene false in
local notation "a₄" => (assoc (unitObj B ⊗ u) t T)
set_option hygiene false in
local notation "a₄i" => (assocInv (unitObj B ⊗ u) t T)
set_option hygiene false in
local notation "a₅" => (assoc (unitObj B) u (t ⊗ T))
set_option hygiene false in
local notation "a₅i" => (assocInv (unitObj B) u (t ⊗ T))
set_option hygiene false in
local notation "L₁" => (lunit ((u ⊗ t) ⊗ T))
set_option hygiene false in
local notation "L₁i" => (lunitInv ((u ⊗ t) ⊗ T))
set_option hygiene false in
local notation "L₂" => (lunit (u ⊗ (t ⊗ T)))
set_option hygiene false in
local notation "L₂i" => (lunitInv (u ⊗ (t ⊗ T)))
set_option hygiene false in
local notation "eA" => (𝟙 (unitObj B) ⊗ₘ assoc u t T)
set_option hygiene false in
local notation "eAi" => (𝟙 (unitObj B) ⊗ₘ assocInv u t T)
set_option hygiene false in
local notation "Gi" => (assocInv (unitObj B) u (t ⊗ T) ≫ assocInv (unitObj B ⊗ u) t T)
set_option hygiene false in
local notation "Wr" => (lunitInv (u ⊗ (t ⊗ T)) ≫ (assocInv (unitObj B) u (t ⊗ T) ≫ assocInv (unitObj B ⊗ u) t T) ≫
  (assoc (unitObj B) u t ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) (u ⊗ t) T)
set_option hygiene false in
local notation "Sw" => (((𝟙 (unitObj B) ⊗ₘ assoc u t T) ≫ assocInv (unitObj B) u (t ⊗ T) ≫ assocInv (unitObj B ⊗ u) t T ≫
  (assoc (unitObj B) u t ⊗ₘ 𝟙 T)) ≫ assoc (unitObj B) (u ⊗ t) T)
set_option hygiene false in
local notation "ηe" => (whiskerLeftEquivUnit (unitObj B) (assocUnit u t T))
set_option hygiene false in
local notation "εe" => (whiskerLeftEquivCounit (unitObj B) (assocCounit u t T))
set_option hygiene false in
local notation "ηL₂" => (lunitUnit (u ⊗ (t ⊗ T)))
set_option hygiene false in
local notation "εL₂" => (lunitCounit (u ⊗ (t ⊗ T)))
set_option hygiene false in
local notation "εL₁" => (lunitCounit ((u ⊗ t) ⊗ T))
set_option hygiene false in
local notation "εa₂" => (assocCounit (unitObj B) (u ⊗ t) T)
set_option hygiene false in
local notation "εG" => (compCounit₂ (assocCounit (unitObj B ⊗ u) t T) (assocCounit (unitObj B) u (t ⊗ T)))
set_option hygiene false in
local notation "ε₃" => (compCounit₂ (assocCounit (unitObj B ⊗ u) t T)
  (compCounit₂ (assocCounit (unitObj B) u (t ⊗ T)) (lunitCounit (u ⊗ (t ⊗ T)))))
set_option hygiene false in
local notation "ηE" => (compUnit₂ (whiskerLeftEquivUnit (unitObj B) (assocUnit u t T)) (lunitUnit (u ⊗ (t ⊗ T))))
set_option hygiene false in
local notation "πh" => (pentagonator (unitObj B) u t T).hom
set_option hygiene false in
local notation "Z₂" => (𝟙 (Wr ≫ (eA ≫ L₂)) ⊗≫ (L₂i ≫ Gi) ◁ (πh ▷ L₂) ⊗≫ (ε₃).hom)

set_option hygiene false in
local notation "εE" => (compCounit₂ (whiskerLeftEquivCounit (unitObj B) (assocCounit u t T)) (lunitCounit (u ⊗ (t ⊗ T))))
set_option hygiene false in
local notation "Θh" => (lunitNat (assoc u t T)).inv
set_option hygiene false in
local notation "Ψ₁" => (𝟙 ((a₃ ≫ L₂i) ≫ (Gi ≫ A₁ ≫ a₂ ≫ L₁)) ⊗≫ (lunitInvNaturality (assoc u t T)).hom ▷ (Gi ≫ A₁ ≫ a₂ ≫ L₁) ⊗≫
  L₁i ◁ ((pentMate₃ (unitObj B) u t T).hom ▷ (a₂ ≫ L₁)) ⊗≫ (compCounit₂ εa₂ εL₁).hom)
set_option hygiene false in
local notation "T₁" => (𝟙 ((A₁ ≫ (a₂ ≫ L₁)) ≫ a₃) ⊗≫ (A₁ ≫ a₂) ◁ Θh ⊗≫ πh ▷ L₂ ⊗≫ 𝟙 (a₄ ≫ (a₅ ≫ L₂)))

/-- **The tail of Φ'(RHS) de-mated (Ψ₁).** The letters `L•_{a_{u,t,T}}`, `pentMate₃` and the counit of `a_{I,u⊗t,T} ⊙ L_{(u⊗t)⊗T}`,
whiskered by `a_{u,t,T}` on the right, are the axiom's head `L_{a}⁻¹ ; π` on the whiskered copy of `L_{(u⊗t)⊗T} ⊙ a_{u,t,T}`
closed by the composite counit of `a_{I⊗u,t,T} ⊙ a_{I,u,t⊗T} ⊙ L_{u⊗(t⊗T)}` (`lunitInvNaturality_hom_eq`, `pentMate₃_demate`,
`rhsTail_rotation`, two transfers `whiskerRight_unit_inv_transfer` for `(U_I ⊗ a) ⊙ L`, the left triangle of that
composite). -/
theorem rhsTail_demate :
    Ψ₁ ▷ a₃ ≫ (λ_ a₃).hom =
      𝟙 (((a₃ ≫ L₂i) ≫ (Gi ≫ A₁ ≫ a₂ ≫ L₁)) ≫ a₃) ⊗≫ (a₃ ≫ (L₂i ≫ Gi)) ◁ T₁ ⊗≫ a₃ ◁ (ε₃).hom ⊗≫ 𝟙 a₃ := by
  have tri_e := whiskerLeftEquiv_left_triangle (unitObj B) (assocUnit u t T) (assocCounit u t T)
    ((assocEquiv B).app (u, t, T)).adj.left_triangle_explicit
  have triE := compUnit₂_left_triangle (whiskerLeftEquivUnit (unitObj B) (assocUnit u t T))
    (whiskerLeftEquivCounit (unitObj B) (assocCounit u t T)) (lunitUnit (u ⊗ (t ⊗ T))) (lunitCounit (u ⊗ (t ⊗ T)))
    tri_e (lunit_left_triangle (u ⊗ (t ⊗ T)))
  calc _ = 𝟙 _ ⊗≫ (lunitInvNaturality (assoc u t T)).hom ▷ (Gi ≫ A₁ ≫ a₂ ≫ L₁ ≫ a₃) ⊗≫
          L₁i ◁ (((pentMate₃ (unitObj B) u t T).hom ▷ a₂ ≫ (εa₂).hom) ▷ (L₁ ≫ a₃)) ⊗≫ (εL₁).hom ▷ a₃ ⊗≫ 𝟙 _ := by
        simp only [compCounit₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (εL₁).inv ▷ (a₃ ≫ L₂i ≫ Gi ≫ A₁ ≫ a₂ ≫ L₁ ≫ a₃) ⊗≫
          L₁i ◁ (Θh ▷ (Wr ≫ (L₁ ≫ a₃)) ≫ (α_ _ _ _).inv ≫
            (𝟙 ((eA ≫ L₂) ≫ Wr) ⊗≫ eA ◁ ((ηL₂).inv ▷ (Gi ≫ A₁ ≫ a₂)) ⊗≫ Sw ◁ (ηe).hom ⊗≫
              (eA ≫ Gi) ◁ (πh ▷ eAi) ⊗≫ eA ◁ ((εG).hom ▷ eAi) ⊗≫ (ηe).inv) ▷ (L₁ ≫ a₃)) ⊗≫
          (εL₁).hom ▷ a₃ ⊗≫ 𝟙 _ := by
        rw [pentMate₃_demate, lunitInvNaturality_hom_eq]
        bicategory
    _ = 𝟙 _ ⊗≫ (εL₁).inv ▷ (a₃ ≫ L₂i ≫ Gi ≫ A₁ ≫ a₂ ≫ L₁ ≫ a₃) ⊗≫
          L₁i ◁ (Θh ▷ (Wr ≫ (L₁ ≫ a₃)) ≫ (α_ _ _ _).inv ≫
            (𝟙 ((eA ≫ L₂) ≫ Wr) ⊗≫ ((eA ≫ L₂) ≫ Wr) ◁ (ηE).hom ⊗≫
              (eA ≫ L₂) ◁ (Z₂ ▷ (L₂i ≫ eAi)) ⊗≫ (ηE).inv) ▷ (L₁ ≫ a₃)) ⊗≫
          (εL₁).hom ▷ a₃ ⊗≫ 𝟙 _ := by
        rw [rhsTail_rotation]
    _ = 𝟙 _ ⊗≫ ((λ_ (a₃ ≫ (Wr ≫ (L₁ ≫ a₃)))).inv ≫ (εL₁).inv ▷ (a₃ ≫ (Wr ≫ (L₁ ≫ a₃))) ≫ (α_ _ _ _).hom ≫
          L₁i ◁ ((α_ _ _ _).inv ≫
            (Θh ▷ (Wr ≫ L₁ ≫ a₃) ≫ (α_ (eA ≫ L₂) Wr (L₁ ≫ a₃)).inv ≫ ((eA ≫ L₂) ≫ Wr) ◁ (λ_ (L₁ ≫ a₃)).inv ≫
              ((eA ≫ L₂) ≫ Wr) ◁ ((ηE).hom ▷ (L₁ ≫ a₃)) ≫
              (α_ ((eA ≫ L₂) ≫ Wr) ((eA ≫ L₂) ≫ (L₂i ≫ eAi)) (L₁ ≫ a₃)).inv ≫
              ((α_ (eA ≫ L₂) Wr ((eA ≫ L₂) ≫ (L₂i ≫ eAi))).hom ≫ (eA ≫ L₂) ◁ (α_ Wr (eA ≫ L₂) (L₂i ≫ eAi)).inv) ▷
                (L₁ ≫ a₃) ≫
              ((eA ≫ L₂) ◁ (Z₂ ▷ (L₂i ≫ eAi))) ▷ (L₁ ≫ a₃) ≫ ((eA ≫ L₂) ◁ (λ_ (L₂i ≫ eAi)).hom) ▷ (L₁ ≫ a₃) ≫
              (ηE).inv ▷ (L₁ ≫ a₃) ≫ (λ_ (L₁ ≫ a₃)).hom)) ≫
          (α_ _ _ _).inv ≫ (εL₁).hom ▷ a₃ ≫ (λ_ a₃).hom) := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((λ_ (a₃ ≫ (Wr ≫ (L₁ ≫ a₃)))).inv ≫ (εL₁).inv ▷ (a₃ ≫ (Wr ≫ (L₁ ≫ a₃))) ≫ (α_ _ _ _).hom ≫
          L₁i ◁ ((α_ _ _ _).inv ≫ ((L₁ ≫ a₃) ◁ (Wr ◁ Θh) ≫ (L₁ ≫ a₃) ◁ Z₂ ≫ (ρ_ (L₁ ≫ a₃)).hom)) ≫
          (α_ _ _ _).inv ≫ (εL₁).hom ▷ a₃ ≫ (λ_ a₃).hom) := by
        have Mt := mateTail_transfer (ηE) (εE) triE (lunitNat (assoc u t T)).symm Z₂
        simp only [Iso.symm_hom] at Mt
        rw [Mt]
    _ = 𝟙 _ ⊗≫ ((λ_ (a₃ ≫ (Wr ≫ (L₁ ≫ a₃)))).inv ≫ (εL₁).inv ▷ (a₃ ≫ (Wr ≫ (L₁ ≫ a₃))) ≫ (α_ _ _ _).hom ≫
          L₁i ◁ ((α_ _ _ _).inv ≫ (L₁ ≫ a₃) ◁ (Wr ◁ Θh ≫ Z₂) ≫ (ρ_ (L₁ ≫ a₃)).hom) ≫
          (α_ _ _ _).inv ≫ (εL₁).hom ▷ a₃ ≫ (λ_ a₃).hom) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (a₃ ◁ (Wr ◁ Θh ≫ Z₂) ≫ (ρ_ a₃).hom) := by
        rw [counit_conj_transfer (εL₁) (Wr ◁ Θh ≫ Z₂)]
    _ = _ := by
        bicategory


set_option hygiene false in
local notation "fP" => ((lunit u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "fM" => ((lunitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "ηF" => (whiskerRightEquivUnit (whiskerRightEquivUnit (lunitUnit u) t) T)
set_option hygiene false in
local notation "εE₂" => (compCounit₂ (assocCounit (unitObj B) (u ⊗ t) T) (lunitCounit ((u ⊗ t) ⊗ T)))
set_option hygiene false in
local notation "ηE₂" => (compUnit₂ (assocUnit (unitObj B) (u ⊗ t) T) (lunitUnit ((u ⊗ t) ⊗ T)))
set_option hygiene false in
local notation "e₂" => (assoc (unitObj B) (u ⊗ t) T ≫ lunit ((u ⊗ t) ⊗ T))
set_option hygiene false in
local notation "sI" => (lunitInv u ⊗ₘ 𝟙 (t ⊗ T))
set_option hygiene false in
local notation "pI" => (lunit u ⊗ₘ 𝟙 (t ⊗ T))
set_option hygiene false in
local notation "sII" => (lunitInv u ⊗ₘ (𝟙 t ⊗ₘ 𝟙 T))
set_option hygiene false in
local notation "pII" => (lunit u ⊗ₘ (𝟙 t ⊗ₘ 𝟙 T))
set_option hygiene false in
local notation "η₄" => (assocUnit (unitObj B ⊗ u) t T)
set_option hygiene false in
local notation "aN'" => (assocNat (lunitInv u) (𝟙 t) (𝟙 T))
set_option hygiene false in
local notation "aN" => (assocNat (lunit u) (𝟙 t) (𝟙 T))
set_option hygiene false in
local notation "tIR'" => (tensorIdRight (lunitInv u) t T)
set_option hygiene false in
local notation "tIR" => (tensorIdRight (lunit u) t T)
set_option hygiene false in
local notation "wRU" => (whiskerRightEquivUnit (lunitUnit u) (t ⊗ T))
set_option hygiene false in
local notation "ηE₅" => (compUnit₂ (assocUnit (unitObj B) u (t ⊗ T)) (lunitUnit (u ⊗ (t ⊗ T))))
set_option hygiene false in
local notation "λiU" => (leftTwoUnitor u (t ⊗ T)).inv
set_option hygiene false in
local notation "N₀" => ((assoc (unitObj B) u t ⊗ₘ 𝟙 T) ◁ (leftTwoUnitor (u ⊗ t) T).inv ≫ (trComp₁₂ (leftTwoUnitor u t) T).inv)
set_option hygiene false in
local notation "RHSiso" => (whiskerRightIso ((ρ_ _).symm ≪≫
          whiskerLeftIso ((lunitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) (assocUnit (unitObj B ⊗ u) t T))
        (assoc (unitObj B) u t ⊗ₘ 𝟙 T) ≪⊗≫
      whiskerRightIso (whiskerRightIso (assocNat (lunitInv u) (𝟙 t) (𝟙 T)) (assocInv (unitObj B ⊗ u) t T))
        (assoc (unitObj B) u t ⊗ₘ 𝟙 T) ≪⊗≫
      whiskerLeftIso (assoc u t T) (whiskerRightIso (tensorIdRight (lunitInv u) t T)
        (assocInv (unitObj B ⊗ u) t T ≫ (assoc (unitObj B) u t ⊗ₘ 𝟙 T))) ≪⊗≫
      whiskerLeftIso (assoc u t T) (whiskerRightIso (lunitInvTensor u (t ⊗ T))
        (assocInv (unitObj B ⊗ u) t T ≫ (assoc (unitObj B) u t ⊗ₘ 𝟙 T))) ≪⊗≫
      whiskerRightIso (lunitInvNaturality (assoc u t T))
        (assocInv (unitObj B) u (t ⊗ T) ≫ assocInv (unitObj B ⊗ u) t T ≫ (assoc (unitObj B) u t ⊗ₘ 𝟙 T)) ≪⊗≫
      whiskerLeftIso (lunitInv ((u ⊗ t) ⊗ T)) (pentMate₃ (unitObj B) u t T))

set_option hygiene false in
local notation "η₃" => (compUnit₂ (assocUnit (unitObj B ⊗ u) t T)
  (compUnit₂ (assocUnit (unitObj B) u (t ⊗ T)) (lunitUnit (u ⊗ (t ⊗ T)))))
set_option hygiene false in
local notation "E₃" => (assoc (unitObj B ⊗ u) t T ≫ (assoc (unitObj B) u (t ⊗ T) ≫ lunit (u ⊗ (t ⊗ T))))
set_option hygiene false in
local notation "E₃i" => ((lunitInv (u ⊗ (t ⊗ T)) ≫ assocInv (unitObj B) u (t ⊗ T)) ≫ assocInv (unitObj B ⊗ u) t T)
set_option hygiene false in
local notation "T₂e" => (a₄ ◁ (leftTwoUnitor u (t ⊗ T)).inv ≫ a₄ ◁ (tensorIdRight (lunit u) t T).inv ≫
  (assocNat (lunit u) (𝟙 t) (𝟙 T)).inv)
set_option hygiene false in
local notation "Qc" => ((assocUnit (unitObj B ⊗ u) t T).hom ≫
  a₄ ◁ ((λ_ a₄i).inv ≫ ((compUnit₂ (assocUnit (unitObj B) u (t ⊗ T)) (lunitUnit (u ⊗ (t ⊗ T)))).hom ≫
    (leftTwoUnitor u (t ⊗ T)).inv ▷ (L₂i ≫ a₅i) ≫ (tensorIdRight (lunit u) t T).inv ▷ (L₂i ≫ a₅i)) ▷ a₄i) ≫
  (α_ a₄ (pII ≫ (L₂i ≫ a₅i)) a₄i).inv ≫
  ((α_ a₄ pII (L₂i ≫ a₅i)).inv ≫ (assocNat (lunit u) (𝟙 t) (𝟙 T)).inv ▷ (L₂i ≫ a₅i)) ▷ a₄i ≫
  (α_ (fP ≫ a₃) (L₂i ≫ a₅i) a₄i).hom)

/-- **The right side of U1 de-mated (hR).** `Φ'` of the right side of `lunitInvTensor_tensor` is `(a_{I,u,t} ⊗ U_T) ◁ λ⁻¹_{u⊗t,T}`
followed by `(trComp₁₂ λ_{u,t} T)⁻¹`, the same as `Φ'` of the left side: after `▷ a_{u,t,T}` the letters de-mate
(`assocNat_lunitInv_demate`, `lunitInvTensor_unit_eq`, `rhsTail_demate`) to the two sides of Stay's `unit_IYZW`
conjugated by `L_{a}` and `a_{(L_u,U,U)}`, with the composite left triangle of `a_{I⊗u,t,T} ⊙ a_{I,u,t⊗T} ⊙ L_{u⊗(t⊗T)}`
closing the units against the counits. -/
theorem lunitInvTensor_tensor_rhs_demate :
    (λ_ _).inv ≫ (ηF).hom ▷ (A₁ ≫ e₂) ≫ (α_ _ _ _).hom ≫
      fP ◁ ((α_ _ _ _).inv ≫ (RHSiso).hom ▷ e₂ ≫ (εE₂).hom) ≫ (ρ_ _).hom = N₀ := by
  have tri₄ := ((assocEquiv B).app (unitObj B ⊗ u, t, T)).adj.left_triangle_explicit
  have tri₅ := ((assocEquiv B).app (unitObj B, u, t ⊗ T)).adj.left_triangle_explicit
  have triE₅ := compUnit₂_left_triangle (assocUnit (unitObj B) u (t ⊗ T)) (assocCounit (unitObj B) u (t ⊗ T))
    (lunitUnit (u ⊗ (t ⊗ T))) (lunitCounit (u ⊗ (t ⊗ T))) tri₅ (lunit_left_triangle (u ⊗ (t ⊗ T)))
  have tri₃ := compUnit₂_left_triangle (assocUnit (unitObj B ⊗ u) t T) (assocCounit (unitObj B ⊗ u) t T) (ηE₅)
    (compCounit₂ (assocCounit (unitObj B) u (t ⊗ T)) (lunitCounit (u ⊗ (t ⊗ T)))) tri₄ triE₅
  have ax := unit_IYZW u t T
  have e0 : tensorRightIso₁₂ (leftTwoUnitor u t) T = trComp₁₂ (leftTwoUnitor u t) T := rfl
  rw [e0] at ax
  have c1 : A₁ ◁ a₂ ◁ (lunitNat (assoc u t T)).inv ≫ A₁ ◁ a₂ ◁ (lunitNat (assoc u t T)).hom = 𝟙 _ := by
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, whiskerLeft_id]
  have c2 : (aN).hom ≫ a₄ ◁ (tIR).hom ≫ a₄ ◁ (tIR).inv ≫ (aN).inv = 𝟙 _ := by simp
  have key : ((λ_ _).inv ≫ (ηF).hom ▷ (A₁ ≫ e₂) ≫ (α_ _ _ _).hom ≫
      fP ◁ ((α_ _ _ _).inv ≫ (RHSiso).hom ▷ e₂ ≫ (εE₂).hom) ≫ (ρ_ _).hom) ▷ a₃ = N₀ ▷ a₃ := by
    calc _ = 𝟙 _ ⊗≫ ((ηF).hom ▷ (𝟙 (((unitObj B ⊗ u) ⊗ t) ⊗ T) ≫ (A₁ ≫ e₂ ≫ a₃)) ≫
              (fP ≫ fM) ◁ ((η₄).hom ▷ (A₁ ≫ e₂ ≫ a₃))) ⊗≫
            fP ◁ ((aN').hom ▷ (a₄i ≫ A₁ ≫ e₂ ≫ a₃)) ⊗≫ fP ◁ (a₃ ◁ ((tIR').hom ▷ (a₄i ≫ A₁ ≫ e₂ ≫ a₃))) ⊗≫
            fP ◁ (a₃ ◁ ((lunitInvTensor u (t ⊗ T)).hom ▷ (a₄i ≫ A₁ ≫ e₂ ≫ a₃))) ⊗≫
            fP ◁ ((lunitInvNaturality (assoc u t T)).hom ▷ (a₅i ≫ a₄i ≫ A₁ ≫ e₂ ≫ a₃)) ⊗≫
            fP ◁ (L₁i ◁ ((pentMate₃ (unitObj B) u t T).hom ▷ (e₂ ≫ a₃))) ⊗≫ fP ◁ ((εE₂).hom ▷ a₃) ⊗≫ 𝟙 _ := by
          simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, bicategoricalIsoComp]
          bicategory
      _ = 𝟙 _ ⊗≫ (𝟙 (((unitObj B ⊗ u) ⊗ t) ⊗ T) ◁ ((η₄).hom ▷ (A₁ ≫ e₂ ≫ a₃)) ≫
              (ηF).hom ▷ ((a₄ ≫ a₄i) ≫ (A₁ ≫ e₂ ≫ a₃))) ⊗≫
            fP ◁ ((aN').hom ▷ (a₄i ≫ A₁ ≫ e₂ ≫ a₃)) ⊗≫ fP ◁ (a₃ ◁ ((tIR').hom ▷ (a₄i ≫ A₁ ≫ e₂ ≫ a₃))) ⊗≫
            fP ◁ (a₃ ◁ ((lunitInvTensor u (t ⊗ T)).hom ▷ (a₄i ≫ A₁ ≫ e₂ ≫ a₃))) ⊗≫
            fP ◁ ((lunitInvNaturality (assoc u t T)).hom ▷ (a₅i ≫ a₄i ≫ A₁ ≫ e₂ ≫ a₃)) ⊗≫
            fP ◁ (L₁i ◁ ((pentMate₃ (unitObj B) u t T).hom ▷ (e₂ ≫ a₃))) ⊗≫ fP ◁ ((εE₂).hom ▷ a₃) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫ (η₄).hom ▷ (A₁ ≫ e₂ ≫ a₃) ⊗≫
            ((λ_ a₄).inv ≫ (ηF).hom ▷ a₄ ≫ (α_ _ _ _).hom ≫ fP ◁ (aN').hom ≫ fP ◁ (a₃ ◁ (tIR').hom)) ▷
              (a₄i ≫ A₁ ≫ e₂ ≫ a₃) ⊗≫
            fP ◁ (a₃ ◁ ((lunitInvTensor u (t ⊗ T)).hom ▷ (a₄i ≫ A₁ ≫ e₂ ≫ a₃))) ⊗≫
            fP ◁ ((lunitInvNaturality (assoc u t T)).hom ▷ (a₅i ≫ a₄i ≫ A₁ ≫ e₂ ≫ a₃)) ⊗≫
            fP ◁ (L₁i ◁ ((pentMate₃ (unitObj B) u t T).hom ▷ (e₂ ≫ a₃))) ⊗≫ fP ◁ ((εE₂).hom ▷ a₃) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ (η₄).hom ▷ (A₁ ≫ e₂ ≫ a₃) ⊗≫
            ((ρ_ a₄).inv ≫ a₄ ◁ (wRU).hom ≫ a₄ ◁ ((tIR).inv ▷ sI) ≫ (α_ _ _ _).inv ≫ (aN).inv ▷ sI ≫ (α_ _ _ _).hom) ▷
              (a₄i ≫ A₁ ≫ e₂ ≫ a₃) ⊗≫
            fP ◁ (a₃ ◁ ((lunitInvTensor u (t ⊗ T)).hom ▷ (a₄i ≫ A₁ ≫ e₂ ≫ a₃))) ⊗≫
            fP ◁ ((lunitInvNaturality (assoc u t T)).hom ▷ (a₅i ≫ a₄i ≫ A₁ ≫ e₂ ≫ a₃)) ⊗≫
            fP ◁ (L₁i ◁ ((pentMate₃ (unitObj B) u t T).hom ▷ (e₂ ≫ a₃))) ⊗≫ fP ◁ ((εE₂).hom ▷ a₃) ⊗≫ 𝟙 _ := by
          rw [assocNat_lunitInv_demate]
      _ = 𝟙 _ ⊗≫ (η₄).hom ▷ (A₁ ≫ e₂ ≫ a₃) ⊗≫ a₄ ◁ ((wRU).hom ▷ (a₄i ≫ A₁ ≫ e₂ ≫ a₃)) ⊗≫
            a₄ ◁ ((tIR).inv ▷ (sI ≫ a₄i ≫ A₁ ≫ e₂ ≫ a₃)) ⊗≫
            ((aN).inv ▷ (sI ≫ a₄i ≫ A₁ ≫ e₂ ≫ a₃) ≫
              (fP ≫ a₃) ◁ ((lunitInvTensor u (t ⊗ T)).hom ▷ (a₄i ≫ A₁ ≫ e₂ ≫ a₃))) ⊗≫
            fP ◁ ((lunitInvNaturality (assoc u t T)).hom ▷ (a₅i ≫ a₄i ≫ A₁ ≫ e₂ ≫ a₃)) ⊗≫
            fP ◁ (L₁i ◁ ((pentMate₃ (unitObj B) u t T).hom ▷ (e₂ ≫ a₃))) ⊗≫ fP ◁ ((εE₂).hom ▷ a₃) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ (η₄).hom ▷ (A₁ ≫ e₂ ≫ a₃) ⊗≫ a₄ ◁ ((wRU).hom ▷ (a₄i ≫ A₁ ≫ e₂ ≫ a₃)) ⊗≫
            a₄ ◁ ((tIR).inv ▷ (sI ≫ a₄i ≫ A₁ ≫ e₂ ≫ a₃)) ⊗≫
            ((a₄ ≫ pII) ◁ ((lunitInvTensor u (t ⊗ T)).hom ▷ (a₄i ≫ A₁ ≫ e₂ ≫ a₃)) ≫
              (aN).inv ▷ ((L₂i ≫ a₅i) ≫ a₄i ≫ A₁ ≫ e₂ ≫ a₃)) ⊗≫
            fP ◁ ((lunitInvNaturality (assoc u t T)).hom ▷ (a₅i ≫ a₄i ≫ A₁ ≫ e₂ ≫ a₃)) ⊗≫
            fP ◁ (L₁i ◁ ((pentMate₃ (unitObj B) u t T).hom ▷ (e₂ ≫ a₃))) ⊗≫ fP ◁ ((εE₂).hom ▷ a₃) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫ (η₄).hom ▷ (A₁ ≫ e₂ ≫ a₃) ⊗≫ a₄ ◁ ((wRU).hom ▷ (a₄i ≫ A₁ ≫ e₂ ≫ a₃)) ⊗≫
            a₄ ◁ ((tIR).inv ▷ (sI ≫ a₄i ≫ A₁ ≫ e₂ ≫ a₃) ≫
              pII ◁ ((lunitInvTensor u (t ⊗ T)).hom ▷ (a₄i ≫ A₁ ≫ e₂ ≫ a₃))) ⊗≫
            (aN).inv ▷ ((L₂i ≫ a₅i) ≫ a₄i ≫ A₁ ≫ e₂ ≫ a₃) ⊗≫
            fP ◁ ((lunitInvNaturality (assoc u t T)).hom ▷ (a₅i ≫ a₄i ≫ A₁ ≫ e₂ ≫ a₃)) ⊗≫
            fP ◁ (L₁i ◁ ((pentMate₃ (unitObj B) u t T).hom ▷ (e₂ ≫ a₃))) ⊗≫ fP ◁ ((εE₂).hom ▷ a₃) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ (η₄).hom ▷ (A₁ ≫ e₂ ≫ a₃) ⊗≫ a₄ ◁ ((wRU).hom ▷ (a₄i ≫ A₁ ≫ e₂ ≫ a₃)) ⊗≫
            a₄ ◁ (pI ◁ ((lunitInvTensor u (t ⊗ T)).hom ▷ (a₄i ≫ A₁ ≫ e₂ ≫ a₃)) ≫
              (tIR).inv ▷ ((L₂i ≫ a₅i) ≫ a₄i ≫ A₁ ≫ e₂ ≫ a₃)) ⊗≫
            (aN).inv ▷ ((L₂i ≫ a₅i) ≫ a₄i ≫ A₁ ≫ e₂ ≫ a₃) ⊗≫
            fP ◁ ((lunitInvNaturality (assoc u t T)).hom ▷ (a₅i ≫ a₄i ≫ A₁ ≫ e₂ ≫ a₃)) ⊗≫
            fP ◁ (L₁i ◁ ((pentMate₃ (unitObj B) u t T).hom ▷ (e₂ ≫ a₃))) ⊗≫ fP ◁ ((εE₂).hom ▷ a₃) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫ (η₄).hom ▷ (A₁ ≫ e₂ ≫ a₃) ⊗≫
            a₄ ◁ (((wRU).hom ≫ pI ◁ (lunitInvTensor u (t ⊗ T)).hom) ▷ (a₄i ≫ A₁ ≫ e₂ ≫ a₃)) ⊗≫
            a₄ ◁ ((tIR).inv ▷ ((L₂i ≫ a₅i) ≫ a₄i ≫ A₁ ≫ e₂ ≫ a₃)) ⊗≫
            (aN).inv ▷ ((L₂i ≫ a₅i) ≫ a₄i ≫ A₁ ≫ e₂ ≫ a₃) ⊗≫
            fP ◁ ((lunitInvNaturality (assoc u t T)).hom ▷ (a₅i ≫ a₄i ≫ A₁ ≫ e₂ ≫ a₃)) ⊗≫
            fP ◁ (L₁i ◁ ((pentMate₃ (unitObj B) u t T).hom ▷ (e₂ ≫ a₃))) ⊗≫ fP ◁ ((εE₂).hom ▷ a₃) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ (η₄).hom ▷ (A₁ ≫ e₂ ≫ a₃) ⊗≫
            a₄ ◁ (((ηE₅).hom ≫ λiU ▷ (L₂i ≫ a₅i)) ▷ (a₄i ≫ A₁ ≫ e₂ ≫ a₃)) ⊗≫
            a₄ ◁ ((tIR).inv ▷ ((L₂i ≫ a₅i) ≫ a₄i ≫ A₁ ≫ e₂ ≫ a₃)) ⊗≫
            (aN).inv ▷ ((L₂i ≫ a₅i) ≫ a₄i ≫ A₁ ≫ e₂ ≫ a₃) ⊗≫
            fP ◁ ((lunitInvNaturality (assoc u t T)).hom ▷ (a₅i ≫ a₄i ≫ A₁ ≫ e₂ ≫ a₃)) ⊗≫
            fP ◁ (L₁i ◁ ((pentMate₃ (unitObj B) u t T).hom ▷ (e₂ ≫ a₃))) ⊗≫ fP ◁ ((εE₂).hom ▷ a₃) ⊗≫ 𝟙 _ := by
          rw [lunitInvTensor_unit_eq]
      _ = 𝟙 _ ⊗≫ (η₄).hom ▷ (A₁ ≫ e₂ ≫ a₃) ⊗≫
            a₄ ◁ (((ηE₅).hom ≫ λiU ▷ (L₂i ≫ a₅i)) ▷ (a₄i ≫ A₁ ≫ e₂ ≫ a₃)) ⊗≫
            a₄ ◁ ((tIR).inv ▷ ((L₂i ≫ a₅i) ≫ a₄i ≫ A₁ ≫ e₂ ≫ a₃)) ⊗≫
            (aN).inv ▷ ((L₂i ≫ a₅i) ≫ a₄i ≫ A₁ ≫ e₂ ≫ a₃) ⊗≫
            fP ◁ (Ψ₁ ▷ a₃ ≫ (λ_ a₃).hom) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ (η₄).hom ▷ (A₁ ≫ e₂ ≫ a₃) ⊗≫
            a₄ ◁ (((ηE₅).hom ≫ λiU ▷ (L₂i ≫ a₅i)) ▷ (a₄i ≫ A₁ ≫ e₂ ≫ a₃)) ⊗≫
            a₄ ◁ ((tIR).inv ▷ ((L₂i ≫ a₅i) ≫ a₄i ≫ A₁ ≫ e₂ ≫ a₃)) ⊗≫
            (aN).inv ▷ ((L₂i ≫ a₅i) ≫ a₄i ≫ A₁ ≫ e₂ ≫ a₃) ⊗≫
            fP ◁ (𝟙 _ ⊗≫ (a₃ ≫ (L₂i ≫ Gi)) ◁ T₁ ⊗≫ a₃ ◁ (ε₃).hom ⊗≫ 𝟙 a₃) ⊗≫ 𝟙 _ := by
          rw [rhsTail_demate]
      _ = 𝟙 _ ⊗≫ (Qc ▷ ((A₁ ≫ (a₂ ≫ L₁)) ≫ a₃) ≫ ((fP ≫ a₃) ≫ ((L₂i ≫ a₅i) ≫ a₄i)) ◁ T₁) ⊗≫
            (fP ≫ a₃) ◁ (ε₃).hom ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ (𝟙 (((unitObj B ⊗ u) ⊗ t) ⊗ T) ◁ T₁ ≫ Qc ▷ E₃) ⊗≫ (fP ≫ a₃) ◁ (ε₃).hom ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫ T₁ ⊗≫ (η₃).hom ▷ E₃ ⊗≫ (T₂e ▷ (E₃i ≫ E₃) ≫ (fP ≫ a₃) ◁ (ε₃).hom) ⊗≫ 𝟙 _ := by
          simp only [compUnit₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
          bicategory
      _ = 𝟙 _ ⊗≫ T₁ ⊗≫ (η₃).hom ▷ E₃ ⊗≫ (E₃ ◁ (ε₃).hom ≫ T₂e ▷ 𝟙 _) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫ T₁ ⊗≫ ((η₃).hom ▷ E₃ ≫ (α_ _ _ _).hom ≫ E₃ ◁ (ε₃).hom) ⊗≫ T₂e ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ T₁ ⊗≫ ((λ_ E₃).hom ≫ (ρ_ E₃).inv) ⊗≫ T₂e ⊗≫ 𝟙 _ := by
          rw [tri₃]
      _ = 𝟙 _ ⊗≫ A₁ ◁ a₂ ◁ (lunitNat (assoc u t T)).inv ⊗≫
            ((pentagonator (unitObj B) u t T).hom ▷ lunit (u ⊗ (t ⊗ T)) ⊗≫
              assoc (unitObj B ⊗ u) t T ◁ (leftTwoUnitor u (t ⊗ T)).inv) ⊗≫
            a₄ ◁ (tIR).inv ⊗≫ (aN).inv ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ A₁ ◁ a₂ ◁ (lunitNat (assoc u t T)).inv ⊗≫
            (𝟙 (pentSrc (unitObj B) u t T ≫ lunit (u ⊗ (t ⊗ T))) ⊗≫
              (assoc (unitObj B) u t ⊗ₘ 𝟙 T) ◁ assoc (unitObj B) (u ⊗ t) T ◁ (lunitNat (assoc u t T)).hom ⊗≫
              (assoc (unitObj B) u t ⊗ₘ 𝟙 T) ◁ ((leftTwoUnitor (u ⊗ t) T).inv ▷ assoc u t T) ⊗≫
              (trComp₁₂ (leftTwoUnitor u t) T).inv ▷ assoc u t T ⊗≫
              ((assocNat (lunit u) (𝟙 t) (𝟙 T)).hom ≫
                assoc (unitObj B ⊗ u) t T ◁ (tensorIdRight (lunit u) t T).hom)) ⊗≫
            a₄ ◁ (tIR).inv ⊗≫ (aN).inv ⊗≫ 𝟙 _ := by
          rw [ax]
      _ = 𝟙 _ ⊗≫ (A₁ ◁ a₂ ◁ (lunitNat (assoc u t T)).inv ≫ A₁ ◁ a₂ ◁ (lunitNat (assoc u t T)).hom) ⊗≫
            A₁ ◁ ((leftTwoUnitor (u ⊗ t) T).inv ▷ a₃) ⊗≫ (trComp₁₂ (leftTwoUnitor u t) T).inv ▷ a₃ ⊗≫
            ((aN).hom ≫ a₄ ◁ (tIR).hom ≫ a₄ ◁ (tIR).inv ≫ (aN).inv) ⊗≫ 𝟙 _ := by
          bicategory
      _ = _ := by
          rw [c1, c2]; bicategory
  calc _ = rightCancel (assocUnit u t T) (_ ▷ a₃) := (rightCancel_whiskerRight _ _).symm
    _ = rightCancel (assocUnit u t T) (N₀ ▷ a₃) := by rw [key]
    _ = _ := rightCancel_whiskerRight _ _

/-- **(U1, mated) `lunitInvTensor` at a bundle.** From `(L•_u ⊗ U_t) ⊗ U_T` followed by `a_{I,u,t} ⊗ U_T`: absorbing
into `L•_{u⊗t} ⊗ U_T` (`lunitInvTensor'`) and the bundle letter `λ•_{u⊗t,T}` equals `a_{(L•_u,U_t,U_T)}` with
`tensorIdRight` (the unit of `a_{I⊗u,t,T}` inserted), the strand letter `λ•_{u,t⊗T}`, the naturality of `L•` at
`a_{u,t,T}` and the mated pentagon `pentMate₃ I u t T`. The mate of Stay's `unit_IYZW u t T` (the prism of
`λ_{u,t⊗T}`, `π_{I,u,t,T}`, `λ_{u⊗t,T}`, `λ_{u,t}`) through `assocEquiv`, `lunitEquiv`. -/
theorem lunitInvTensor_tensor (u t T : B) :
    trComp₂₁ (lunitInvTensor' u t).symm T ≪≫ lunitInvTensor (u ⊗ t) T =
      whiskerRightIso ((ρ_ _).symm ≪≫
          whiskerLeftIso ((lunitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) (assocUnit (unitObj B ⊗ u) t T))
        (assoc (unitObj B) u t ⊗ₘ 𝟙 T) ≪⊗≫
      whiskerRightIso (whiskerRightIso (assocNat (lunitInv u) (𝟙 t) (𝟙 T)) (assocInv (unitObj B ⊗ u) t T))
        (assoc (unitObj B) u t ⊗ₘ 𝟙 T) ≪⊗≫
      whiskerLeftIso (assoc u t T) (whiskerRightIso (tensorIdRight (lunitInv u) t T)
        (assocInv (unitObj B ⊗ u) t T ≫ (assoc (unitObj B) u t ⊗ₘ 𝟙 T))) ≪⊗≫
      whiskerLeftIso (assoc u t T) (whiskerRightIso (lunitInvTensor u (t ⊗ T))
        (assocInv (unitObj B ⊗ u) t T ≫ (assoc (unitObj B) u t ⊗ₘ 𝟙 T))) ≪⊗≫
      whiskerRightIso (lunitInvNaturality (assoc u t T))
        (assocInv (unitObj B) u (t ⊗ T) ≫ assocInv (unitObj B ⊗ u) t T ≫ (assoc (unitObj B) u t ⊗ₘ 𝟙 T)) ≪⊗≫
      whiskerLeftIso (lunitInv ((u ⊗ t) ⊗ T)) (pentMate₃ (unitObj B) u t T) := by
  -- Both sides have the same image under the injective reduction `Φ'` (hL, hR); cancel its letters.
  have h₁ := (lunitInvTensor_tensor_lhs_demate u t T).trans (lunitInvTensor_tensor_rhs_demate u t T).symm
  rw [cancel_epi, cancel_epi, cancel_epi, cancel_mono] at h₁
  have h₂ := congrArg (leftCancel (whiskerRightEquivCounit (whiskerRightEquivCounit (lunitCounit u) t) T)) h₁
  rw [leftCancel_whiskerLeft, leftCancel_whiskerLeft, cancel_epi, cancel_mono] at h₂
  have h₃ := congrArg (rightCancel (ηE₂)) h₂
  rw [rightCancel_whiskerRight, rightCancel_whiskerRight] at h₃
  exact Iso.ext h₃

end RhsTail

end

end MonoidalBicategory
end Cattrace
