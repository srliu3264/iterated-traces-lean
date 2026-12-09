import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevGen
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitMates

/-!
# Stay's `λ` for `L•` against the pentagon, weak form (G1, step (E), input (W2))

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). One identity with fixed boundary cells, needed by the two-factor
front (`SortBotLevelsCoevPeel.pextF₂_assocInv`, B2): Stay's unit axiom (U1) for the adjoint inverse `L•` of the left unitor. Reading
`(L•_u ⊗ U_t) ⊗ U_T` through `lunitInvTensor u t ⊗ U_T` and `lunitInvTensor (u ⊗ t) T` gives `L•_{(u⊗t)⊗T} ⊙ a•_{I,u⊗t,T} ⊙ (a•_{I,u,t} ⊗ U_T)`;
reading it through `a_{u,t,T}` (the naturality of `a•` at `(L•_u, U_t, U_T)`, `tensorIdRight`), `lunitInvTensor u (t ⊗ T)`, the naturality of
`L•` at `a_{u,t,T}` and the pentagon gives the same. It is the weak twin of `SlotUnitForms/LunitTensor.lean`'s `lunitInvTensor_tensor`
(stated there over the quasistrict class), i.e. the mate of `MonoidalBicategoryWeak.unit_IYZW` through `lunitEquiv` and `assocEquiv`.
Source: Campbell–Ponto, proof of Proposition 6.11; Stay, *Compact closed bicategories*, axiom (U1).
Proof: G1's hand EF (2026-11-15, text protocol; statement, `lunitPentCell` and docstrings by lv), by de-mating `unit_IYZW` along
`(L_u ⊗ U_t) ⊗ U_T` through `lunitEquiv`/`assocEquiv` (`lhs_demate`, `rhs_demate`, `phi_injective`; helpers private).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The pentagon for `a•` at `(I, u, t, T)` in the form `(U_I ⊗ a_{u,t,T}) ⊙ a•_{I,u,t⊗T} ⊙ a•_{I⊗u,t,T} ≅ a•_{I,u⊗t,T} ⊙ (a•_{I,u,t} ⊗ U_T)`:
`pentagonCell I u t T` inverted, then `a_{I⊗u,t,T} ⊙ a•_{I⊗u,t,T}` removed by the unit of `a` (`assocUnit`). -/
def lunitPentCell (u t T : B) :
    (𝟙 (unitObj B) ⊗ₘ assoc u t T) ≫ assocInv (unitObj B) u (t ⊗ T) ≫ assocInv (unitObj B ⊗ u) t T ≅
      assocInv (unitObj B) (u ⊗ t) T ≫ (assocInv (unitObj B) u t ⊗ₘ 𝟙 T) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (pentagonCell (unitObj B) u t T).symm (assocInv (unitObj B ⊗ u) t T) ≪⊗≫
    whiskerLeftIso (assocInv (unitObj B) (u ⊗ t) T)
      (whiskerLeftIso (assocInv (unitObj B) u t ⊗ₘ 𝟙 T) (assocUnit (unitObj B ⊗ u) t T).symm) ≪⊗≫ Iso.refl _


/-! ### The proof of (W2): private helpers (G1 hand EF).

The de-mating route of `SlotUnitForms/UnitMates.lean` and `SlotUnitForms/LunitTensor.lean` (quasistrict), redone for the shapes of the
statement above over `MonoidalBicategoryWeak`: every letter of both sides is the mate of a letter of Stay's axiom `unit_IYZW u t T`
through `lunitEquiv` and `assocEquiv`, the injective reduction `Φ` (de-mating along `(L_u ⊗ U_t) ⊗ U_T` and
`(a_{I,u,t} ⊗ U_T) ⊙ a_{I,u⊗t,T} ⊙ L_{(u⊗t)⊗T}`) sends both sides to the same normal form, and `Φ` is injective. -/

section EFProof

open scoped CategoryTheory.Pseudofunctor.StrongTrans

-- the unused-simp-argument and unused-section-variable linters are off for the private helpers of this section (their proofs
-- are long `calc`s whose `simp only` sets are shared between steps; the warnings are noise, the compile time is unchanged)
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-- The counit `ε^L_X : L•_X ⊙ L_X ≅ 𝟙 X` of the left unitor, typed on the component 1-cells. -/
private abbrev εL (X : B) : lunitInv X ≫ lunit X ≅ 𝟙 X := Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) X

/-- The unit `η^L_X : 𝟙 ≅ L_X ⊙ L•_X` of the left unitor, typed on the component 1-cells. -/
private abbrev ηL (X : B) : 𝟙 (unitObj B ⊗ X) ≅ lunit X ≫ lunitInv X :=
  Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) X

/-- The left triangle identity of `L_X`. -/
private theorem lunit_tri (X : B) :
    (ηL X).hom ▷ lunit X ≫ (α_ _ _ _).hom ≫ lunit X ◁ (εL X).hom = (λ_ (lunit X)).hom ≫ (ρ_ (lunit X)).inv :=
  ((lunitEquiv B).app X).adj.left_triangle_explicit

/-- `Swallowtail.lunitAssocInv` on `hom`, its cells typed on the component 1-cells (`rfl`). -/
private theorem lunitAssocInv_hom_comp' (X Y : B) :
    (Swallowtail.lunitAssocInv X Y).hom =
      (λ_ (lunit (X ⊗ Y))).inv ▷ (lunitInv X ⊗ₘ 𝟙 Y) ≫
        ((assocCounit (unitObj B) X Y).inv ▷ lunit (X ⊗ Y)) ▷ (lunitInv X ⊗ₘ 𝟙 Y) ≫
        (α_ (assocInv (unitObj B) X Y) (assoc (unitObj B) X Y) (lunit (X ⊗ Y))).hom ▷ (lunitInv X ⊗ₘ 𝟙 Y) ≫
        (assocInv (unitObj B) X Y ◁ (leftTwoUnitor X Y).inv) ▷ (lunitInv X ⊗ₘ 𝟙 Y) ≫
        (α_ (assocInv (unitObj B) X Y) (lunit X ⊗ₘ 𝟙 Y) (lunitInv X ⊗ₘ 𝟙 Y)).hom ≫
        assocInv (unitObj B) X Y ◁ (tensorRightComp (lunit X) (lunitInv X) Y).hom ≫
        assocInv (unitObj B) X Y ◁ (tensorFun B).map₂ ((ηL X).inv ×ₘ 𝟙 (𝟙 Y)) ≫
        assocInv (unitObj B) X Y ◁ ((tensorFun B).mapId (unitObj B ⊗ X, Y)).hom ≫
        (ρ_ (assocInv (unitObj B) X Y)).hom := rfl

/-- `lunitInvTensor` on `hom`, its cells typed on the component 1-cells (`rfl`). -/
private theorem lunitInvTensor_hom_comp' (X Y : B) :
    (lunitInvTensor X Y).hom =
      (λ_ (lunitInv X ⊗ₘ 𝟙 Y)).inv ≫ (εL (X ⊗ Y)).inv ▷ (lunitInv X ⊗ₘ 𝟙 Y) ≫
        (α_ (lunitInv (X ⊗ Y)) (lunit (X ⊗ Y)) (lunitInv X ⊗ₘ 𝟙 Y)).hom ≫
        lunitInv (X ⊗ Y) ◁ (Swallowtail.lunitAssocInv X Y).hom := rfl

/-- **D1: `lunitInvTensor` de-mated** (UnitMates `lunitInvTensor_demate`, over the weak class). `λ•_{X,Y}` whiskered by
`a_{I,X,Y} ⊙ L_{X⊗Y}` and closed by the counits of `a` and `L` is `(L•_X ⊗ U_Y) ◁ λ_{X,Y}⁻¹` closed by the whiskered counit of `L_X`. -/
private theorem lunitInvTensor_demate' (X Y : B) :
    (lunitInvTensor X Y).hom ▷ (assoc (unitObj B) X Y ≫ lunit (X ⊗ Y)) ≫
        (compCounit₂ (assocCounit (unitObj B) X Y) (εL (X ⊗ Y))).hom =
      (lunitInv X ⊗ₘ 𝟙 Y) ◁ (leftTwoUnitor X Y).inv ≫ (whiskerRightEquivCounit (εL X) Y).hom := by
  have tri := whiskerRightEquiv_left_triangle (ηL X) (εL X) (lunit_tri X) Y
  have tr : ((leftTwoUnitor X Y).inv ▷ (lunitInv X ⊗ₘ 𝟙 Y) ≫ (whiskerRightEquivUnit (ηL X) Y).inv) ▷
        (assoc (unitObj B) X Y ≫ lunit (X ⊗ Y)) ≫ (λ_ (assoc (unitObj B) X Y ≫ lunit (X ⊗ Y))).hom =
      ((assoc (unitObj B) X Y ≫ lunit (X ⊗ Y)) ≫ (lunitInv X ⊗ₘ 𝟙 Y)) ◁ (leftTwoUnitor X Y).inv ≫
        (α_ _ _ _).hom ≫ (assoc (unitObj B) X Y ≫ lunit (X ⊗ Y)) ◁ (whiskerRightEquivCounit (εL X) Y).hom ≫
        (ρ_ _).hom :=
    whiskerRight_unit_inv_transfer _ _ tri (leftTwoUnitor X Y).symm
  have hW : (tensorRightComp (lunit X) (lunitInv X) Y).hom ≫
      (tensorFun B).map₂ ((ηL X).inv ×ₘ 𝟙 (𝟙 Y)) ≫ ((tensorFun B).mapId (unitObj B ⊗ X, Y)).hom =
      (whiskerRightEquivUnit (ηL X) Y).inv := by
    simp only [whiskerRightEquivUnit, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv,
      Iso.refl_inv, Category.assoc]
  have hι : ((εL (X ⊗ Y)).inv ≫
        lunitInv (X ⊗ Y) ◁ ((λ_ _).inv ≫ (assocCounit (unitObj B) X Y).inv ▷ lunit (X ⊗ Y))) ≫
      (lunitInv (X ⊗ Y) ◁ ((assocCounit (unitObj B) X Y).hom ▷ lunit (X ⊗ Y) ≫ (λ_ _).hom) ≫
        (εL (X ⊗ Y)).hom) = 𝟙 _ := by
    simp only [Category.assoc, ← whiskerLeft_comp_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id,
      whiskerLeft_id, Category.id_comp]
  calc (lunitInvTensor X Y).hom ▷ (assoc (unitObj B) X Y ≫ lunit (X ⊗ Y)) ≫
        (compCounit₂ (assocCounit (unitObj B) X Y) (εL (X ⊗ Y))).hom
      = 𝟙 _ ⊗≫ (εL (X ⊗ Y)).inv ▷ ((lunitInv X ⊗ₘ 𝟙 Y) ≫ (assoc (unitObj B) X Y ≫ lunit (X ⊗ Y))) ⊗≫
          lunitInv (X ⊗ Y) ◁ ((assocCounit (unitObj B) X Y).inv ▷ (lunit (X ⊗ Y) ≫ (lunitInv X ⊗ₘ 𝟙 Y) ≫
            (assoc (unitObj B) X Y ≫ lunit (X ⊗ Y)))) ⊗≫
          (lunitInv (X ⊗ Y) ≫ assocInv (unitObj B) X Y) ◁
            (((leftTwoUnitor X Y).inv ▷ (lunitInv X ⊗ₘ 𝟙 Y) ≫
                ((tensorRightComp (lunit X) (lunitInv X) Y).hom ≫
                  (tensorFun B).map₂ ((ηL X).inv ×ₘ 𝟙 (𝟙 Y)) ≫
                  ((tensorFun B).mapId (unitObj B ⊗ X, Y)).hom)) ▷
                (assoc (unitObj B) X Y ≫ lunit (X ⊗ Y)) ≫
              (λ_ (assoc (unitObj B) X Y ≫ lunit (X ⊗ Y))).hom) ⊗≫
          lunitInv (X ⊗ Y) ◁ ((assocCounit (unitObj B) X Y).hom ▷ lunit (X ⊗ Y)) ⊗≫ (εL (X ⊗ Y)).hom := by
        rw [lunitInvTensor_hom_comp', lunitAssocInv_hom_comp']
        simp only [compCounit₂, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (εL (X ⊗ Y)).inv ▷ ((lunitInv X ⊗ₘ 𝟙 Y) ≫ (assoc (unitObj B) X Y ≫ lunit (X ⊗ Y))) ⊗≫
          lunitInv (X ⊗ Y) ◁ ((assocCounit (unitObj B) X Y).inv ▷ (lunit (X ⊗ Y) ≫ (lunitInv X ⊗ₘ 𝟙 Y) ≫
            (assoc (unitObj B) X Y ≫ lunit (X ⊗ Y)))) ⊗≫
          (lunitInv (X ⊗ Y) ≫ assocInv (unitObj B) X Y) ◁
            (((assoc (unitObj B) X Y ≫ lunit (X ⊗ Y)) ≫ (lunitInv X ⊗ₘ 𝟙 Y)) ◁ (leftTwoUnitor X Y).inv ≫
              (α_ _ _ _).hom ≫
              (assoc (unitObj B) X Y ≫ lunit (X ⊗ Y)) ◁ (whiskerRightEquivCounit (εL X) Y).hom ≫
              (ρ_ _).hom) ⊗≫
          lunitInv (X ⊗ Y) ◁ ((assocCounit (unitObj B) X Y).hom ▷ lunit (X ⊗ Y)) ⊗≫ (εL (X ⊗ Y)).hom := by
        rw [hW, tr]
    _ = 𝟙 _ ⊗≫ (((εL (X ⊗ Y)).inv ≫
            lunitInv (X ⊗ Y) ◁ ((λ_ _).inv ≫ (assocCounit (unitObj B) X Y).inv ▷ lunit (X ⊗ Y))) ▷
            ((lunitInv X ⊗ₘ 𝟙 Y) ≫ (assoc (unitObj B) X Y ≫ lunit (X ⊗ Y))) ≫
          (lunitInv (X ⊗ Y) ≫ ((assocInv (unitObj B) X Y ≫ assoc (unitObj B) X Y) ≫ lunit (X ⊗ Y))) ◁
            ((lunitInv X ⊗ₘ 𝟙 Y) ◁ (leftTwoUnitor X Y).inv ≫ (whiskerRightEquivCounit (εL X) Y).hom)) ⊗≫
          (lunitInv (X ⊗ Y) ◁ ((assocCounit (unitObj B) X Y).hom ▷ lunit (X ⊗ Y) ≫ (λ_ _).hom) ≫
            (εL (X ⊗ Y)).hom) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ ((lunitInv X ⊗ₘ 𝟙 Y) ◁ (leftTwoUnitor X Y).inv ≫ (whiskerRightEquivCounit (εL X) Y).hom) ≫
          ((εL (X ⊗ Y)).inv ≫
            lunitInv (X ⊗ Y) ◁ ((λ_ _).inv ≫ (assocCounit (unitObj B) X Y).inv ▷ lunit (X ⊗ Y))) ▷ 𝟙 _) ⊗≫
          (lunitInv (X ⊗ Y) ◁ ((assocCounit (unitObj B) X Y).hom ▷ lunit (X ⊗ Y) ≫ (λ_ _).hom) ≫
            (εL (X ⊗ Y)).hom) := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((lunitInv X ⊗ₘ 𝟙 Y) ◁ (leftTwoUnitor X Y).inv ≫ (whiskerRightEquivCounit (εL X) Y).hom) ⊗≫
          (((εL (X ⊗ Y)).inv ≫
            lunitInv (X ⊗ Y) ◁ ((λ_ _).inv ≫ (assocCounit (unitObj B) X Y).inv ▷ lunit (X ⊗ Y))) ≫
          (lunitInv (X ⊗ Y) ◁ ((assocCounit (unitObj B) X Y).hom ▷ lunit (X ⊗ Y) ≫ (λ_ _).hom) ≫
            (εL (X ⊗ Y)).hom)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by rw [hι]; bicategory

/-- `L_X ◁ ε⁻¹` through the left triangle identity of `L_X`. -/
private theorem lunit_whiskerLeft_counit_inv' (X : B) :
    lunit X ◁ (εL X).inv =
      (ρ_ (lunit X)).hom ≫ (λ_ (lunit X)).inv ≫ (ηL X).hom ▷ lunit X ≫ (α_ _ _ _).hom := by
  rw [← cancel_mono (lunit X ◁ (εL X).hom), whiskerLeft_inv_hom]
  have h := lunit_tri X
  calc 𝟙 (lunit X ≫ 𝟙 X) = (ρ_ (lunit X)).hom ≫ (λ_ (lunit X)).inv ≫ ((λ_ (lunit X)).hom ≫ (ρ_ (lunit X)).inv) := by
        simp
    _ = (ρ_ (lunit X)).hom ≫ (λ_ (lunit X)).inv ≫
          ((ηL X).hom ▷ lunit X ≫ (α_ _ _ _).hom ≫ lunit X ◁ (εL X).hom) := by rw [h]
    _ = _ := by simp

/-- **D6: the naturality of `L•` is the mate of the naturality of `L`** (UnitMates `lunitInvNaturality_hom_eq`, for
`lunitInvNaturalityWeak`): `(L•)_E` is "insert `L•_R ⊙ L_R` by the counit at `R`, apply `L_E⁻¹`, remove `L_{R'} ⊙ L•_{R'}` by the unit
at `R'`" (`lunitUnit_isModif`, the left triangle identity of `L_R`). -/
private theorem lunitInvNaturalityWeak_hom_eq {R R' : B} (E : R ⟶ R') :
    (lunitInvNaturalityWeak E).hom =
      (λ_ _).inv ≫ (εL R).inv ▷ (E ≫ lunitInv R') ≫ (α_ _ _ _).hom ≫
        lunitInv R ◁ ((α_ _ _ _).inv ≫ (lunitNat E).inv ▷ lunitInv R' ≫ (α_ _ _ _).hom ≫
          (𝟙 (unitObj B) ⊗ₘ E) ◁ (ηL R').inv ≫ (ρ_ _).hom) := by
  have M : (𝟙 (unitObj B) ⊗ₘ E) ◁ (ηL R').hom ≫ ((α_ _ _ _).inv ≫ (lunitNat E).hom ▷ lunitInv R' ≫
      (α_ _ _ _).hom ≫ lunit R ◁ (lunitInvNaturalityWeak E).hom ≫ (α_ _ _ _).inv) =
      ((ρ_ _).hom ≫ (λ_ _).inv) ≫ (ηL R).hom ▷ (𝟙 (unitObj B) ⊗ₘ E) := (lunitUnit_isModif E).eq
  simp only [Category.assoc] at M
  have hX : lunit R ◁ (lunitInvNaturalityWeak E).hom =
      (α_ _ _ _).inv ≫ (lunitNat E).inv ▷ lunitInv R' ≫ (α_ _ _ _).hom ≫
        (𝟙 (unitObj B) ⊗ₘ E) ◁ (ηL R').inv ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫
        (ηL R).hom ▷ (𝟙 (unitObj B) ⊗ₘ E) ≫ (α_ _ _ _).hom := by
    rw [← cancel_epi ((𝟙 (unitObj B) ⊗ₘ E) ◁ (ηL R').hom ≫ (α_ _ _ _).inv ≫
      (lunitNat E).hom ▷ lunitInv R' ≫ (α_ _ _ _).hom), ← cancel_mono (α_ _ _ _).inv]
    simp only [Category.assoc]
    rw [M]
    simp only [Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, hom_inv_whiskerRight_assoc,
      whiskerLeft_hom_inv_assoc, Iso.hom_inv_id, Category.comp_id]
  have hR : lunit R ◁ ((λ_ _).inv ≫ (εL R).inv ▷ (E ≫ lunitInv R') ≫ (α_ _ _ _).hom ≫
        lunitInv R ◁ ((α_ _ _ _).inv ≫ (lunitNat E).inv ▷ lunitInv R' ≫ (α_ _ _ _).hom ≫
          (𝟙 (unitObj B) ⊗ₘ E) ◁ (ηL R').inv ≫ (ρ_ _).hom)) =
      (α_ _ _ _).inv ≫ (lunitNat E).inv ▷ lunitInv R' ≫ (α_ _ _ _).hom ≫
        (𝟙 (unitObj B) ⊗ₘ E) ◁ (ηL R').inv ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫
        (ηL R).hom ▷ (𝟙 (unitObj B) ⊗ₘ E) ≫ (α_ _ _ _).hom := by
    calc _ = 𝟙 _ ⊗≫ (lunit R ◁ (εL R).inv) ▷ (E ≫ lunitInv R') ⊗≫
            (lunit R ≫ lunitInv R) ◁ ((α_ _ _ _).inv ≫ (lunitNat E).inv ▷ lunitInv R' ≫ (α_ _ _ _).hom ≫
              (𝟙 (unitObj B) ⊗ₘ E) ◁ (ηL R').inv ≫ (ρ_ _).hom) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ ((ρ_ (lunit R)).hom ≫ (λ_ (lunit R)).inv ≫ (ηL R).hom ▷ lunit R ≫ (α_ _ _ _).hom) ▷
              (E ≫ lunitInv R') ⊗≫
            (lunit R ≫ lunitInv R) ◁ ((α_ _ _ _).inv ≫ (lunitNat E).inv ▷ lunitInv R' ≫ (α_ _ _ _).hom ≫
              (𝟙 (unitObj B) ⊗ₘ E) ◁ (ηL R').inv ≫ (ρ_ _).hom) ⊗≫ 𝟙 _ := by
          rw [lunit_whiskerLeft_counit_inv']
      _ = 𝟙 _ ⊗≫ ((ηL R).hom ▷ (lunit R ≫ E ≫ lunitInv R') ≫
            (lunit R ≫ lunitInv R) ◁ ((α_ _ _ _).inv ≫ (lunitNat E).inv ▷ lunitInv R' ≫ (α_ _ _ _).hom ≫
              (𝟙 (unitObj B) ⊗ₘ E) ◁ (ηL R').inv ≫ (ρ_ _).hom)) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ ((α_ _ _ _).inv ≫ (lunitNat E).inv ▷ lunitInv R' ≫ (α_ _ _ _).hom ≫
              (𝟙 (unitObj B) ⊗ₘ E) ◁ (ηL R').inv ≫ (ρ_ _).hom) ≫
            (ηL R).hom ▷ (𝟙 (unitObj B) ⊗ₘ E)) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
      _ = _ := by bicategory
  calc (lunitInvNaturalityWeak E).hom = leftCancel (εL R) (lunit R ◁ (lunitInvNaturalityWeak E).hom) :=
        (leftCancel_whiskerLeft _ _).symm
    _ = leftCancel (εL R) (lunit R ◁ _) := by rw [hX, ← hR]
    _ = _ := leftCancel_whiskerLeft _ _


/-- **D1'': `λ•_{u,R}` behind the unit of `L_u ⊗ U_R` is the unit of `a_{I,u,R} ⊙ L_{u⊗R}` followed by `λ_{u,R}⁻¹`** (UnitMates
`lunitInvTensor_unit_eq`, over the weak class): `η_{L_u⊗U_R} ; ((L_u⊗U_R) ◁ λ•_{u,R}) = compUnit₂ η_a η_L ; (λ_{u,R}⁻¹ ▷ _)`. -/
private theorem lunitInvTensor_unit_eq' (u R : B) :
    (whiskerRightEquivUnit (ηL u) R).hom ≫ (lunit u ⊗ₘ 𝟙 R) ◁ (lunitInvTensor u R).hom =
      (compUnit₂ (assocUnit (unitObj B) u R) (ηL (u ⊗ R))).hom ≫
        (leftTwoUnitor u R).inv ▷ (lunitInv (u ⊗ R) ≫ assocInv (unitObj B) u R) := by
  have tri_e := whiskerRightEquiv_left_triangle (ηL u) (εL u) (lunit_tri u) R
  have tri_E := compUnit₂_left_triangle (assocUnit (unitObj B) u R) (assocCounit (unitObj B) u R) (ηL (u ⊗ R))
    (εL (u ⊗ R)) ((assocEquiv B).app (unitObj B, u, R)).adj.left_triangle_explicit (lunit_tri (u ⊗ R))
  have D1 := lunitInvTensor_demate' u R
  have hA : ((whiskerRightEquivUnit (ηL u) R).hom ≫ (lunit u ⊗ₘ 𝟙 R) ◁ (lunitInvTensor u R).hom) ▷
        (assoc (unitObj B) u R ≫ lunit (u ⊗ R)) =
      (λ_ _).hom ≫ (leftTwoUnitor u R).inv ≫ (ρ_ _).inv ≫
        (lunit u ⊗ₘ 𝟙 R) ◁ (compCounit₂ (assocCounit (unitObj B) u R) (εL (u ⊗ R))).inv ≫ (α_ _ _ _).inv := by
    have D1' : (lunitInvTensor u R).hom ▷ (assoc (unitObj B) u R ≫ lunit (u ⊗ R)) =
        ((lunitInv u ⊗ₘ 𝟙 R) ◁ (leftTwoUnitor u R).inv ≫ (whiskerRightEquivCounit (εL u) R).hom) ≫
          (compCounit₂ (assocCounit (unitObj B) u R) (εL (u ⊗ R))).inv := by
      rw [← D1]; simp
    calc _ = 𝟙 _ ⊗≫ ((whiskerRightEquivUnit (ηL u) R).hom ▷ (assoc (unitObj B) u R ≫ lunit (u ⊗ R)) ≫
            ((lunit u ⊗ₘ 𝟙 R) ≫ (lunitInv u ⊗ₘ 𝟙 R)) ◁ (leftTwoUnitor u R).inv) ⊗≫
            (lunit u ⊗ₘ 𝟙 R) ◁ (whiskerRightEquivCounit (εL u) R).hom ⊗≫
            (lunit u ⊗ₘ 𝟙 R) ◁ (compCounit₂ (assocCounit (unitObj B) u R) (εL (u ⊗ R))).inv ⊗≫ 𝟙 _ := by
          rw [comp_whiskerRight, whisker_assoc, D1']
          bicategory
      _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ (leftTwoUnitor u R).inv ≫ (whiskerRightEquivUnit (ηL u) R).hom ▷ (lunit u ⊗ₘ 𝟙 R)) ⊗≫
            (lunit u ⊗ₘ 𝟙 R) ◁ (whiskerRightEquivCounit (εL u) R).hom ⊗≫
            (lunit u ⊗ₘ 𝟙 R) ◁ (compCounit₂ (assocCounit (unitObj B) u R) (εL (u ⊗ R))).inv ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫ (leftTwoUnitor u R).inv ⊗≫
            ((whiskerRightEquivUnit (ηL u) R).hom ▷ (lunit u ⊗ₘ 𝟙 R) ≫ (α_ _ _ _).hom ≫
              (lunit u ⊗ₘ 𝟙 R) ◁ (whiskerRightEquivCounit (εL u) R).hom) ⊗≫
            (lunit u ⊗ₘ 𝟙 R) ◁ (compCounit₂ (assocCounit (unitObj B) u R) (εL (u ⊗ R))).inv ⊗≫ 𝟙 _ := by
          bicategory
      _ = _ := by rw [tri_e]; bicategory
  have hB : ((compUnit₂ (assocUnit (unitObj B) u R) (ηL (u ⊗ R))).hom ≫
        (leftTwoUnitor u R).inv ▷ (lunitInv (u ⊗ R) ≫ assocInv (unitObj B) u R)) ▷
        (assoc (unitObj B) u R ≫ lunit (u ⊗ R)) =
      (λ_ _).hom ≫ (leftTwoUnitor u R).inv ≫ (ρ_ _).inv ≫
        (lunit u ⊗ₘ 𝟙 R) ◁ (compCounit₂ (assocCounit (unitObj B) u R) (εL (u ⊗ R))).inv ≫ (α_ _ _ _).inv := by
    have tri_E' : (compUnit₂ (assocUnit (unitObj B) u R) (ηL (u ⊗ R))).hom ▷ (assoc (unitObj B) u R ≫ lunit (u ⊗ R)) =
        (λ_ _).hom ≫ (ρ_ _).inv ≫
          (assoc (unitObj B) u R ≫ lunit (u ⊗ R)) ◁ (compCounit₂ (assocCounit (unitObj B) u R) (εL (u ⊗ R))).inv ≫
          (α_ _ _ _).inv := by
      rw [← cancel_mono ((α_ _ _ _).hom ≫ (assoc (unitObj B) u R ≫ lunit (u ⊗ R)) ◁
        (compCounit₂ (assocCounit (unitObj B) u R) (εL (u ⊗ R))).hom), tri_E]
      simp
    calc _ = 𝟙 _ ⊗≫ ((assoc (unitObj B) u R ≫ lunit (u ⊗ R)) ◁
              (compCounit₂ (assocCounit (unitObj B) u R) (εL (u ⊗ R))).inv ≫
            (leftTwoUnitor u R).inv ▷ ((lunitInv (u ⊗ R) ≫ assocInv (unitObj B) u R) ≫
              (assoc (unitObj B) u R ≫ lunit (u ⊗ R)))) ⊗≫ 𝟙 _ := by
          rw [comp_whiskerRight, tri_E']; bicategory
      _ = 𝟙 _ ⊗≫ ((leftTwoUnitor u R).inv ▷ 𝟙 _ ≫ (lunit u ⊗ₘ 𝟙 R) ◁
              (compCounit₂ (assocCounit (unitObj B) u R) (εL (u ⊗ R))).inv) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = _ := by bicategory
  calc _ = rightCancel (compUnit₂ (assocUnit (unitObj B) u R) (ηL (u ⊗ R))) (_ ▷ (assoc (unitObj B) u R ≫ lunit (u ⊗ R))) :=
        (rightCancel_whiskerRight _ _).symm
    _ = rightCancel (compUnit₂ (assocUnit (unitObj B) u R) (ηL (u ⊗ R))) (_ ▷ (assoc (unitObj B) u R ≫ lunit (u ⊗ R))) := by
        rw [hA, ← hB]
    _ = _ := rightCancel_whiskerRight _ _

section Head

variable (u t T : B)

set_option hygiene false in
local notation "fM" => ((lunitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "fP" => ((lunit u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "a₃" => (assoc u t T)
set_option hygiene false in
local notation "a₃i" => (assocInv u t T)
set_option hygiene false in
local notation "a₄" => (assoc (unitObj B ⊗ u) t T)
set_option hygiene false in
local notation "a₄i" => (assocInv (unitObj B ⊗ u) t T)
set_option hygiene false in
local notation "sI" => (lunitInv u ⊗ₘ 𝟙 (t ⊗ T))
set_option hygiene false in
local notation "pI" => (lunit u ⊗ₘ 𝟙 (t ⊗ T))
set_option hygiene false in
local notation "sII" => (lunitInv u ⊗ₘ (𝟙 t ⊗ₘ 𝟙 T))
set_option hygiene false in
local notation "pII" => (lunit u ⊗ₘ (𝟙 t ⊗ₘ 𝟙 T))
set_option hygiene false in
local notation "aN" => (assocNat (lunit u) (𝟙 t) (𝟙 T))
set_option hygiene false in
local notation "aN'" => (assocNat (lunitInv u) (𝟙 t) (𝟙 T))
set_option hygiene false in
local notation "tIR" => (tensorIdRight (lunit u) t T)
set_option hygiene false in
local notation "tIR'" => (tensorIdRight (lunitInv u) t T)
set_option hygiene false in
local notation "wRU" => (whiskerRightEquivUnit (ηL u) (t ⊗ T))
set_option hygiene false in
local notation "ηF" => (whiskerRightEquivUnit (whiskerRightEquivUnit (ηL u) t) T)
set_option hygiene false in
local notation "mI₁" => ((tensorFun B).mapId ((unitObj B ⊗ u) ⊗ t, T))
set_option hygiene false in
local notation "mI₂" => ((tensorFun B).mapId (unitObj B ⊗ u, t ⊗ T))
set_option hygiene false in
local notation "tIL" => (tensorIdLeft (unitObj B ⊗ u) t (𝟙 T))
set_option hygiene false in
local notation "tlW" => ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (unitObj B ⊗ u))) ((tensorFun B).mapId (t, T))))
set_option hygiene false in
local notation "J₀" => ((tensorFun B).map₂ (((tensorFun B).map₂ (𝟙 ((lunit u ≫ lunitInv u) ×ₘ (𝟙 t ≫ 𝟙 t))) ×ₘ 𝟙 (𝟙 T ≫ 𝟙 T) :
  (((lunit u ≫ lunitInv u) ⊗ₘ (𝟙 t ≫ 𝟙 t)) ×ₘ (𝟙 T ≫ 𝟙 T)) ⟶ (((lunit u ≫ lunitInv u) ⊗ₘ (𝟙 t ≫ 𝟙 t)) ×ₘ (𝟙 T ≫ 𝟙 T)))))
set_option hygiene false in
local notation "J₀'" => ((tensorFun B).map₂ (((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B ⊗ u) ×ₘ 𝟙 t)) ×ₘ 𝟙 (𝟙 T) :
  ((𝟙 (unitObj B ⊗ u) ⊗ₘ 𝟙 t) ×ₘ 𝟙 T) ⟶ ((𝟙 (unitObj B ⊗ u) ⊗ₘ 𝟙 t) ×ₘ 𝟙 T))))
set_option hygiene false in
local notation "J₁" => ((tensorFun B).map₂ ((tensorFun B).map₂ ((ηL u).hom ×ₘ (λ_ (𝟙 t)).inv) ×ₘ (λ_ (𝟙 T)).inv))
set_option hygiene false in
local notation "J₂" => ((tensorFun B).map₂ (((tensorFun B).mapComp (lunit u ×ₘ 𝟙 t) (lunitInv u ×ₘ 𝟙 t)).hom ×ₘ 𝟙 (𝟙 T ≫ 𝟙 T)))
set_option hygiene false in
local notation "J₃" => (((tensorFun B).mapComp ((lunit u ⊗ₘ 𝟙 t) ×ₘ 𝟙 T) ((lunitInv u ⊗ₘ 𝟙 t) ×ₘ 𝟙 T)).hom)
set_option hygiene false in
local notation "K₀" => (((tensorFun B).mapComp (lunit u ×ₘ (𝟙 t ⊗ₘ 𝟙 T)) (lunitInv u ×ₘ (𝟙 t ⊗ₘ 𝟙 T))).inv)
set_option hygiene false in
local notation "K₀'" => ((tensorFun B).map₂ (𝟙 (lunit u ≫ lunitInv u) ×ₘ ((tensorFun B).mapComp (𝟙 t ×ₘ 𝟙 T) (𝟙 t ×ₘ 𝟙 T)).inv))
set_option hygiene false in
local notation "K₁" => ((tensorFun B).map₂ ((ηL u).inv ×ₘ (tensorFun B).map₂ ((λ_ (𝟙 t)).hom ×ₘ (λ_ (𝟙 T)).hom)))
set_option hygiene false in
local notation "KjunkInv" => ((tensorFun B).map₂ ((ηL u).hom ×ₘ (tensorFun B).map₂ ((λ_ (𝟙 t)).inv ×ₘ (λ_ (𝟙 T)).inv)) ≫
  (tensorFun B).map₂ (𝟙 (lunit u ≫ lunitInv u) ×ₘ ((tensorFun B).mapComp (𝟙 t ×ₘ 𝟙 T) (𝟙 t ×ₘ 𝟙 T)).hom) ≫
  ((tensorFun B).mapComp (lunit u ×ₘ (𝟙 t ⊗ₘ 𝟙 T)) (lunitInv u ×ₘ (𝟙 t ⊗ₘ 𝟙 T))).hom)
set_option hygiene false in
local notation "mI₀" => ((tensorFun B).mapId (unitObj B ⊗ u, t))
set_option hygiene false in
local notation "mIt" => ((tensorFun B).mapId (t, T))

/-- The naturality of `a` at the composite `(L_u, U_t, U_T) ⊙ (L•_u, U_t, U_T) ≅ (U, U, U)` (its unit `η^L_u`), raw: Mathlib's
`naturality_comp`, `naturality_naturality` and `naturality_id` for `(assocEquiv B).hom`, the constraints of the source and target
pseudofunctors of `a` written out as they come from `Pseudofunctor.comp` (by `rfl`), the identity constraints of `prodAssocInv` removed. -/
private theorem head_raw :
    J₁ ▷ a₄ ≫ J₂ ▷ a₄ ≫ J₃ ▷ a₄ ≫ (α_ fP fM a₄).hom ≫ fP ◁ (aN').hom ≫ (α_ fP a₃ sII).inv ≫ (aN).hom ▷ sII ≫
        (α_ a₄ pII sII).hom ≫ a₄ ◁ K₀ ≫ a₄ ◁ K₀' ≫ a₄ ◁ K₁ =
      (tensorFun B).map₂ ((mI₀).hom ×ₘ 𝟙 (𝟙 T)) ▷ a₄ ≫ (mI₁).hom ▷ a₄ ≫ (λ_ a₄).hom ≫ (ρ_ a₄).inv ≫
        a₄ ◁ (mI₂).inv ≫ a₄ ◁ (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B ⊗ u)) ×ₘ (mIt).inv) := by
  have h1 : (assocNat (lunit u ≫ lunitInv u) (𝟙 t ≫ 𝟙 t) (𝟙 T ≫ 𝟙 T)).hom =
      (J₀ ≫ J₂ ≫ J₃) ▷ a₄ ≫ (α_ fP fM a₄).hom ≫ fP ◁ (aN').hom ≫ (α_ fP a₃ sII).inv ≫ (aN).hom ▷ sII ≫
        (α_ a₄ pII sII).hom ≫ a₄ ◁ (K₀ ≫ K₀') :=
    (assocEquiv B).hom.naturality_comp_hom (lunit u ×ₘ (𝟙 t ×ₘ 𝟙 T)) (lunitInv u ×ₘ (𝟙 t ×ₘ 𝟙 T))
  have h2 : (assocNat (𝟙 (unitObj B ⊗ u)) (𝟙 t) (𝟙 T)).hom =
      (J₀' ≫ (tensorFun B).map₂ ((mI₀).hom ×ₘ 𝟙 (𝟙 T)) ≫ (mI₁).hom) ▷ a₄ ≫ (λ_ a₄).hom ≫ (ρ_ a₄).inv ≫
        a₄ ◁ ((mI₂).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B ⊗ u)) ×ₘ (mIt).inv)) :=
    (assocEquiv B).hom.naturality_id_hom (unitObj B ⊗ u, t, T)
  have h3 : (assocNat (𝟙 (unitObj B ⊗ u)) (𝟙 t) (𝟙 T)).hom =
      J₁ ▷ a₄ ≫ (assocNat (lunit u ≫ lunitInv u) (𝟙 t ≫ 𝟙 t) (𝟙 T ≫ 𝟙 T)).hom ≫ a₄ ◁ K₁ :=
    (assocEquiv B).hom.naturality_naturality_hom
      (Iso.prod (ηL u).symm (Iso.prod (λ_ (𝟙 t)) (λ_ (𝟙 T))) :
        (lunit u ×ₘ (𝟙 t ×ₘ 𝟙 T)) ≫ (lunitInv u ×ₘ (𝟙 t ×ₘ 𝟙 T)) ≅ 𝟙 (unitObj B ⊗ u, t, T))
  have hJ₀ : J₀ = 𝟙 _ := by
    rw [PrelaxFunctor.map₂_id]; exact (tensorFun B).map₂_id _
  have hJ₀' : J₀' = 𝟙 _ := by
    rw [PrelaxFunctor.map₂_id]; exact (tensorFun B).map₂_id _
  rw [h1, h2, hJ₀, hJ₀', Category.id_comp, Category.id_comp] at h3
  simpa only [Category.assoc, comp_whiskerRight, whiskerLeft_comp] using h3.symm

/-- (B1) The doubly whiskered unit of `L_u`, against the source constraint of `a` at the composite (UnitMates
`whiskerRightEquivUnit_twice_eq`, in the raw form). -/
private theorem B1raw :
    (ηF).hom = (mI₁).inv ≫ (tensorFun B).map₂ ((mI₀).inv ×ₘ 𝟙 (𝟙 T)) ≫ J₁ ≫ J₂ ≫ J₃ := by
  simp only [whiskerRightEquivUnit, tensorRightComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Iso.refl_hom, Iso.refl_inv, Category.assoc]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  have e1 : ((ηL u).hom ×ₘ 𝟙 (𝟙 t)) ≫ (𝟙 (lunit u ≫ lunitInv u) ×ₘ (λ_ (𝟙 t)).inv) =
      (ηL u).hom ×ₘ (λ_ (𝟙 t)).inv := Prod.ext (Category.comp_id _) (by simp)
  rw [e1]
  congr 3
  exact Prod.ext (by simp) (by simp)

/-- (B2) The whiskered unit of `L_u` by `t ⊗ T`, against the target constraint of `a` at the composite and the unit constraints
`tensorIdRight` (UnitMates `whiskerRightEquivUnit_tensorIdRight_eq`, in the raw form). -/
private theorem B2raw :
    ((mI₂).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B ⊗ u)) ×ₘ (mIt).inv)) ≫ KjunkInv =
      (wRU).hom ≫ (tIR).inv ▷ sI ≫ pII ◁ (tIR').inv := by
  simp only [whiskerRightEquivUnit, tensorRightComp, tensorIdRight, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Iso.refl_hom, Iso.refl_inv, Category.assoc]
  have n1 : ((tensorFun B).mapComp (lunit u ×ₘ 𝟙 (t ⊗ T)) (lunitInv u ×ₘ 𝟙 (t ⊗ T))).hom ≫
      (tensorFun B).map₂ (𝟙 (lunit u) ×ₘ (mIt).inv) ▷ (lunitInv u ⊗ₘ 𝟙 (t ⊗ T)) =
      (tensorFun B).map₂ ((𝟙 (lunit u) ×ₘ (mIt).inv) ▷ (lunitInv u ×ₘ 𝟙 (t ⊗ T))) ≫
      ((tensorFun B).mapComp (lunit u ×ₘ (𝟙 t ⊗ₘ 𝟙 T)) (lunitInv u ×ₘ 𝟙 (t ⊗ T))).hom := by
    rw [(tensorFun B).map₂_whisker_right]; simp
  have n2 : ((tensorFun B).mapComp (lunit u ×ₘ (𝟙 t ⊗ₘ 𝟙 T)) (lunitInv u ×ₘ 𝟙 (t ⊗ T))).hom ≫
      (lunit u ⊗ₘ (𝟙 t ⊗ₘ 𝟙 T)) ◁ (tensorFun B).map₂ (𝟙 (lunitInv u) ×ₘ (mIt).inv) =
      (tensorFun B).map₂ ((lunit u ×ₘ (𝟙 t ⊗ₘ 𝟙 T)) ◁ (𝟙 (lunitInv u) ×ₘ (mIt).inv)) ≫
      ((tensorFun B).mapComp (lunit u ×ₘ (𝟙 t ⊗ₘ 𝟙 T)) (lunitInv u ×ₘ (𝟙 t ⊗ₘ 𝟙 T))).hom := by
    rw [(tensorFun B).map₂_whisker_left]; simp
  rw [reassoc_of% n1, n2]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  refine Prod.ext ?_ ?_
  · simp
  · simp
    have ax := (tensorFun B).map₂_right_unitor (𝟙 t ×ₘ 𝟙 T)
    have key : (tensorFun B).map₂ (ρ_ (𝟙 t ×ₘ 𝟙 T)).inv ≫ ((tensorFun B).mapComp (𝟙 t ×ₘ 𝟙 T) (𝟙 (t, T))).hom =
        (ρ_ ((tensorFun B).map (𝟙 t ×ₘ 𝟙 T))).inv ≫ (tensorFun B).map (𝟙 t ×ₘ 𝟙 T) ◁ (mIt).inv := by
      rw [← cancel_epi ((tensorFun B).map₂ (ρ_ (𝟙 t ×ₘ 𝟙 T)).hom), ← PrelaxFunctor.map₂_comp_assoc, Iso.hom_inv_id,
        PrelaxFunctor.map₂_id, Category.id_comp, ax]
      simp
    exact key

/-- The two halves of the target constraint of `a` at the composite cancel. -/
private theorem kjunk_cancel : (K₀ ≫ K₀' ≫ K₁) ≫ KjunkInv = 𝟙 _ := by
  simp only [Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  have hmid : (((𝟙 (lunit u ≫ lunitInv u) ×ₘ ((tensorFun B).mapComp (𝟙 t ×ₘ 𝟙 T) (𝟙 t ×ₘ 𝟙 T)).inv) ≫
        ((ηL u).inv ×ₘ (tensorFun B).map₂ ((λ_ (𝟙 t)).hom ×ₘ (λ_ (𝟙 T)).hom))) ≫
        ((ηL u).hom ×ₘ (tensorFun B).map₂ ((λ_ (𝟙 t)).inv ×ₘ (λ_ (𝟙 T)).inv))) ≫
        (𝟙 (lunit u ≫ lunitInv u) ×ₘ ((tensorFun B).mapComp (𝟙 t ×ₘ 𝟙 T) (𝟙 t ×ₘ 𝟙 T)).hom) = 𝟙 _ := by
    refine Prod.ext ?_ ?_
    · simp only [CategoryTheory.prod_comp_fst, Category.id_comp, Category.comp_id, Iso.inv_hom_id]
      rfl
    · simp only [CategoryTheory.prod_comp_snd, Category.assoc, ← PrelaxFunctor.map₂_comp_assoc]
      have h2 : ((λ_ (𝟙 t)).hom ×ₘ (λ_ (𝟙 T)).hom) ≫ ((λ_ (𝟙 t)).inv ×ₘ (λ_ (𝟙 T)).inv) = 𝟙 _ :=
        Prod.ext (by simp) (by simp)
      rw [h2]
      erw [(tensorFun B).map₂_id, Category.id_comp, Iso.inv_hom_id]
      rfl
  rw [hmid]
  erw [(tensorFun B).map₂_id, Category.id_comp, Iso.inv_hom_id]

/-- **D7': the naturality square of `a` at `L•_u` is the mate of the square at `L_u`** (UnitMates `assocNat_lunitInv_demate`, over
the weak class). With the doubly whiskered unit of `L_u` in front, `(L_u ⊗ U_t) ⊗ U_T` whiskered on `a_{(L•_u,U_t,U_T)}` followed by
the unit constraint `tensorIdRight` equals the unit of `L_u ⊗ U_{t⊗T}`, the inverse unit constraint, and `a_{(L_u,U_t,U_T)}⁻¹`. -/
private theorem assocNat_lunitInv_demate' :
    (λ_ a₄).inv ≫ (ηF).hom ▷ a₄ ≫ (α_ _ _ _).hom ≫ fP ◁ (aN').hom ≫ fP ◁ (assoc u t T ◁ (tIR').hom) =
      (ρ_ a₄).inv ≫ a₄ ◁ (wRU).hom ≫ a₄ ◁ ((tIR).inv ▷ sI) ≫ (α_ _ _ _).inv ≫ (aN).inv ▷ sI ≫ (α_ _ _ _).hom := by
  have S4 := head_raw u t T
  have hK := kjunk_cancel u t T
  have B2 := B2raw u t T
  rw [B1raw, ← cancel_mono ((α_ _ _ _).inv ≫ (aN).hom ▷ sI ≫ (α_ _ _ _).hom)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id, Category.comp_id]
  calc _ = 𝟙 _ ⊗≫ ((mI₁).inv ≫ (tensorFun B).map₂ ((mI₀).inv ×ₘ 𝟙 (𝟙 T))) ▷ a₄ ⊗≫
          (J₁ ≫ J₂ ≫ J₃) ▷ a₄ ⊗≫ fP ◁ (aN').hom ⊗≫ ((fP ≫ a₃) ◁ (tIR').hom ≫ (aN).hom ▷ sI) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((mI₁).inv ≫ (tensorFun B).map₂ ((mI₀).inv ×ₘ 𝟙 (𝟙 T))) ▷ a₄ ⊗≫
          (J₁ ≫ J₂ ≫ J₃) ▷ a₄ ⊗≫ fP ◁ (aN').hom ⊗≫ ((aN).hom ▷ sII ≫ (a₄ ≫ pII) ◁ (tIR').hom) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((mI₁).inv ≫ (tensorFun B).map₂ ((mI₀).inv ×ₘ 𝟙 (𝟙 T))) ▷ a₄ ⊗≫
          (J₁ ≫ J₂ ≫ J₃) ▷ a₄ ⊗≫ fP ◁ (aN').hom ⊗≫ (aN).hom ▷ sII ⊗≫
          a₄ ◁ (((K₀ ≫ K₀' ≫ K₁) ≫ KjunkInv) ≫ pII ◁ (tIR').hom) ⊗≫ 𝟙 _ := by
        rw [hK, Category.id_comp]; bicategory
    _ = 𝟙 _ ⊗≫ ((mI₁).inv ≫ (tensorFun B).map₂ ((mI₀).inv ×ₘ 𝟙 (𝟙 T))) ▷ a₄ ⊗≫
          (J₁ ▷ a₄ ≫ J₂ ▷ a₄ ≫ J₃ ▷ a₄ ≫ (α_ fP fM a₄).hom ≫ fP ◁ (aN').hom ≫ (α_ fP a₃ sII).inv ≫
            (aN).hom ▷ sII ≫ (α_ a₄ pII sII).hom ≫ a₄ ◁ K₀ ≫ a₄ ◁ K₀' ≫ a₄ ◁ K₁) ⊗≫
          a₄ ◁ (KjunkInv ≫ pII ◁ (tIR').hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (((mI₁).inv ≫ (tensorFun B).map₂ ((mI₀).inv ×ₘ 𝟙 (𝟙 T))) ≫
            ((tensorFun B).map₂ ((mI₀).hom ×ₘ 𝟙 (𝟙 T)) ≫ (mI₁).hom)) ▷ a₄ ⊗≫
          a₄ ◁ ((((mI₂).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B ⊗ u)) ×ₘ (mIt).inv)) ≫ KjunkInv) ≫
            pII ◁ (tIR').hom) ⊗≫ 𝟙 _ := by
        rw [S4]; bicategory
    _ = 𝟙 _ ⊗≫ a₄ ◁ (((wRU).hom ≫ (tIR).inv ▷ sI ≫ pII ◁ (tIR').inv) ≫ pII ◁ (tIR').hom) ⊗≫ 𝟙 _ := by
        rw [B2]
        have hι : ((mI₁).inv ≫ (tensorFun B).map₂ ((mI₀).inv ×ₘ 𝟙 (𝟙 T))) ≫
            ((tensorFun B).map₂ ((mI₀).hom ×ₘ 𝟙 (𝟙 T)) ≫ (mI₁).hom) = 𝟙 _ := by
          simp only [Category.assoc, ← PrelaxFunctor.map₂_comp_assoc, Iso.inv_hom_id_assoc]
          have : ((mI₀).inv ×ₘ 𝟙 (𝟙 T)) ≫ ((mI₀).hom ×ₘ 𝟙 (𝟙 T)) = 𝟙 _ := Prod.ext (by simp) (by simp)
          rw [this]
          erw [(tensorFun B).map₂_id, Category.id_comp, Iso.inv_hom_id]
        rw [hι]; bicategory
    _ = _ := by
        simp only [Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]
        bicategory

/-- **(M′) The head of the right side of `lunitInvTensor_tensor_weak` is the head of the quasistrict `lunitInvTensor_tensor`:**
inserting `a_{u,t,T} ⊙ a•_{u,t,T}` on the left and the naturality of `a•` at `(L•_u, U_t, U_T)` equals inserting
`a_{I⊗u,t,T} ⊙ a•_{I⊗u,t,T}` on the right and the naturality of `a` at `(L•_u, U_t, U_T)` (the modification axiom of the unit of `a`,
`assocUnit_isModif`). -/
private theorem head_eq :
    (assocUnit u t T).hom ▷ fM ≫ (α_ _ _ _).hom ≫ a₃ ◁ (assocInvNat (lunitInv u) (𝟙 t) (𝟙 T)).inv =
      (λ_ fM).hom ≫ (ρ_ fM).inv ≫ fM ◁ (assocUnit (unitObj B ⊗ u) t T).hom ≫ (α_ _ _ _).inv ≫
        (aN').hom ▷ a₄i ≫ (α_ _ _ _).hom := by
  have M := (assocUnit_isModif (lunitInv u) (𝟙 t) (𝟙 T)).eq
  simp only [compNat_hom, idNat_hom, Category.assoc] at M
  have M' : (assocUnit u t T).hom ▷ fM =
      (λ_ fM).hom ≫ (ρ_ fM).inv ≫ fM ◁ (assocUnit (unitObj B ⊗ u) t T).hom ≫ (α_ _ _ _).inv ≫
        (aN').hom ▷ a₄i ≫ (α_ _ _ _).hom ≫ a₃ ◁ (assocInvNat (lunitInv u) (𝟙 t) (𝟙 T)).hom ≫ (α_ _ _ _).inv := by
    rw [M]; simp
  rw [M']; simp

end Head

section Tail

variable (u t T : B)

set_option hygiene false in
local notation "A₁" => (assoc (unitObj B) u t ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "A₁i" => (assocInv (unitObj B) u t ⊗ₘ 𝟙 T)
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
local notation "εA₁" => (whiskerRightEquivCounit (assocCounit (unitObj B) u t) T)
set_option hygiene false in
local notation "εV" => (compCounit₂ (whiskerRightEquivCounit (assocCounit (unitObj B) u t) T) (assocCounit (unitObj B) (u ⊗ t) T))
set_option hygiene false in
local notation "ηe" => (whiskerLeftEquivUnit (unitObj B) (assocUnit u t T))
set_option hygiene false in
local notation "εe" => (whiskerLeftEquivCounit (unitObj B) (assocCounit u t T))
set_option hygiene false in
local notation "εG" => (compCounit₂ (assocCounit (unitObj B ⊗ u) t T) (assocCounit (unitObj B) u (t ⊗ T)))
set_option hygiene false in
local notation "ηG" => (compUnit₂ (assocUnit (unitObj B ⊗ u) t T) (assocUnit (unitObj B) u (t ⊗ T)))
set_option hygiene false in
local notation "πh" => (pentagonator (unitObj B) u t T).hom
set_option hygiene false in
local notation "Pn" => (lunitPentCell u t T)
set_option hygiene false in
local notation "Pi" => (assocInv (unitObj B) (u ⊗ t) T ≫ (assocInv (unitObj B) u t ⊗ₘ 𝟙 T))
set_option hygiene false in
local notation "SwP" => (((𝟙 (unitObj B) ⊗ₘ assoc u t T) ≫ assocInv (unitObj B) u (t ⊗ T) ≫ assocInv (unitObj B ⊗ u) t T) ≫
  ((assoc (unitObj B) u t ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) (u ⊗ t) T))
set_option hygiene false in
local notation "εPinv" => ((assocCounit (unitObj B) (u ⊗ t) T).inv ≫ assocInv (unitObj B) (u ⊗ t) T ◁
  ((λ_ (assoc (unitObj B) (u ⊗ t) T)).inv ≫
    (whiskerRightEquivCounit (assocCounit (unitObj B) u t) T).inv ▷ assoc (unitObj B) (u ⊗ t) T))
set_option hygiene false in
local notation "εPhom" => (assocInv (unitObj B) (u ⊗ t) T ◁
  ((whiskerRightEquivCounit (assocCounit (unitObj B) u t) T).hom ▷ assoc (unitObj B) (u ⊗ t) T ≫
    (λ_ (assoc (unitObj B) (u ⊗ t) T)).hom) ≫ (assocCounit (unitObj B) (u ⊗ t) T).hom)
set_option hygiene false in
local notation "Y₀" => (𝟙 (SwP ≫ eA) ⊗≫ (eA ≫ Gi) ◁ πh ⊗≫ eA ◁ (εG).hom ⊗≫
  𝟙 (𝟙 (unitObj B ⊗ ((u ⊗ t) ⊗ T)) ≫ eA))

/-- **The pentagon letter `lunitPentCell` de-mated** (the analogue of LunitTensor's `pentMate₃_demate`, D5): `Π`, whiskered by
`(a_{I,u,t} ⊗ U_T) ⊙ a_{I,u⊗t,T}` and closed by the composite counit, is the pentagonator `π` on
`(a_{I,u,t} ⊗ U_T) ⊙ a_{I,u⊗t,T} ⊙ (U_I ⊗ a_{u,t,T})` with the last letter supplied by the unit of `U_I ⊗ a_{u,t,T}`, the result
`a_{I⊗u,t,T} ⊙ a_{I,u,t⊗T}` cancelled against `a•_{I,u,t⊗T} ⊙ a•_{I⊗u,t,T}` by the composite counit. -/
private theorem lunitPentCell_demate :
    (Pn).hom ▷ (A₁ ≫ a₂) ≫ (εV).hom =
      𝟙 SwP ⊗≫ SwP ◁ (ηe).hom ⊗≫ (eA ≫ Gi) ◁ (πh ▷ eAi) ⊗≫ eA ◁ ((εG).hom ▷ eAi) ⊗≫ (ηe).inv := by
  have tri₃ := whiskerLeftEquiv_left_triangle (unitObj B) (assocUnit u t T) (assocCounit u t T)
    ((assocEquiv B).app (u, t, T)).adj.left_triangle_explicit
  have triG := compUnit₂_left_triangle (assocUnit (unitObj B ⊗ u) t T) (assocCounit (unitObj B ⊗ u) t T)
    (assocUnit (unitObj B) u (t ⊗ T)) (assocCounit (unitObj B) u (t ⊗ T))
    ((assocEquiv B).app (unitObj B ⊗ u, t, T)).adj.left_triangle_explicit
    ((assocEquiv B).app (unitObj B, u, t ⊗ T)).adj.left_triangle_explicit
  have tr := whiskerRight_unit_inv_transfer _ _ triG (pentagonator (unitObj B) u t T)
  have hε : εPinv ≫ εPhom = 𝟙 _ := by
    simp only [Category.assoc, ← whiskerLeft_comp_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id,
      whiskerLeft_id, Category.id_comp]
  have hA : ((Pn).hom ▷ (A₁ ≫ a₂) ≫ (εV).hom) ▷ eA = Y₀ := by
    calc _ = 𝟙 (SwP ≫ eA) ⊗≫ εPinv ▷ (eA ≫ Gi ≫ pentSrc (unitObj B) u t T) ⊗≫
            Pi ◁ ((πh ▷ Gi ≫ (ηG).inv) ▷ pentSrc (unitObj B) u t T ≫ (λ_ (pentSrc (unitObj B) u t T)).hom) ⊗≫
            εPhom ▷ eA := by
          simp only [lunitPentCell, pentagonCell, varSrcLast, compUnit₂, compCounit₂, Iso.trans_hom, Iso.symm_hom,
            Iso.trans_inv, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerRightIso_hom, whiskerLeftIso_hom,
            whiskerRightIso_inv, whiskerLeftIso_inv, bicategoricalIsoComp, Category.assoc]
          bicategory
      _ = 𝟙 (SwP ≫ eA) ⊗≫ εPinv ▷ (eA ≫ Gi ≫ pentSrc (unitObj B) u t T) ⊗≫
            Pi ◁ ((pentSrc (unitObj B) u t T ≫ Gi) ◁ πh ≫ (α_ _ _ _).hom ≫
              pentSrc (unitObj B) u t T ◁ (εG).hom ≫ (ρ_ _).hom) ⊗≫
            εPhom ▷ eA := by
          rw [tr]
      _ = 𝟙 (SwP ≫ eA) ⊗≫ (εPinv ▷ (eA ≫ Gi ≫ pentSrc (unitObj B) u t T) ≫
            (assocInv (unitObj B) (u ⊗ t) T ≫
              (((assocInv (unitObj B) u t ⊗ₘ 𝟙 T) ≫ (assoc (unitObj B) u t ⊗ₘ 𝟙 T)) ≫ assoc (unitObj B) (u ⊗ t) T)) ◁
              (eA ◁ (Gi ◁ πh ≫ (εG).hom))) ⊗≫ εPhom ▷ eA := by
          bicategory
      _ = 𝟙 (SwP ≫ eA) ⊗≫ (𝟙 (unitObj B ⊗ ((u ⊗ t) ⊗ T)) ◁ (eA ◁ (Gi ◁ πh ≫ (εG).hom)) ≫
            εPinv ▷ (eA ≫ 𝟙 (unitObj B ⊗ (u ⊗ (t ⊗ T))))) ⊗≫ εPhom ▷ eA := by
          rw [← whisker_exchange]
      _ = 𝟙 (SwP ≫ eA) ⊗≫ (eA ≫ Gi) ◁ πh ⊗≫ eA ◁ (εG).hom ⊗≫ (εPinv ≫ εPhom) ▷ eA ⊗≫
            𝟙 (𝟙 (unitObj B ⊗ ((u ⊗ t) ⊗ T)) ≫ eA) := by
          bicategory
      _ = Y₀ := by rw [hε]; bicategory
  have hB : (𝟙 SwP ⊗≫ SwP ◁ (ηe).hom ⊗≫ (eA ≫ Gi) ◁ (πh ▷ eAi) ⊗≫ eA ◁ ((εG).hom ▷ eAi) ⊗≫ (ηe).inv) ▷ eA = Y₀ := by
    have mir := whiskerLeft_unit_transfer ηe (whiskerLeftEquivCounit (unitObj B) (assocCounit u t T)) tri₃
      (Y₀ ≫ (λ_ eA).hom)
    calc _ = SwP ◁ (λ_ eA).inv ≫ (SwP ◁ ((ηe).hom ▷ eA) ≫ SwP ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
            (Y₀ ≫ (λ_ eA).hom) ▷ (eAi ≫ eA) ≫ (α_ _ _ _).inv ≫ (ηe).inv ▷ eA ≫ (λ_ eA).hom) ≫ (λ_ eA).inv := by
          bicategory
      _ = SwP ◁ (λ_ eA).inv ≫ (SwP ◁ (λ_ eA).hom ≫ (Y₀ ≫ (λ_ eA).hom)) ≫ (λ_ eA).inv := by rw [mir]
      _ = Y₀ := by bicategory
  calc _ = rightCancel ηe (((Pn).hom ▷ (A₁ ≫ a₂) ≫ (εV).hom) ▷ eA) :=
        (rightCancel_whiskerRight _ _).symm
    _ = rightCancel ηe (_ ▷ eA) := by rw [hA, ← hB]
    _ = _ := rightCancel_whiskerRight _ _


set_option hygiene false in
local notation "εL₁" => (εL ((u ⊗ t) ⊗ T))
set_option hygiene false in
local notation "ηL₂" => (ηL (u ⊗ (t ⊗ T)))
set_option hygiene false in
local notation "εL₂" => (εL (u ⊗ (t ⊗ T)))
set_option hygiene false in
local notation "Wr" => (lunitInv (u ⊗ (t ⊗ T)) ≫ (assocInv (unitObj B) u (t ⊗ T) ≫ assocInv (unitObj B ⊗ u) t T) ≫
  (assoc (unitObj B) u t ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) (u ⊗ t) T)
set_option hygiene false in
local notation "SwR" => (((𝟙 (unitObj B) ⊗ₘ assoc u t T) ≫ assocInv (unitObj B) u (t ⊗ T) ≫ assocInv (unitObj B ⊗ u) t T ≫
  (assoc (unitObj B) u t ⊗ₘ 𝟙 T)) ≫ assoc (unitObj B) (u ⊗ t) T)
set_option hygiene false in
local notation "ε₃" => (compCounit₂ (assocCounit (unitObj B ⊗ u) t T)
  (compCounit₂ (assocCounit (unitObj B) u (t ⊗ T)) (εL (u ⊗ (t ⊗ T)))))
set_option hygiene false in
local notation "ηE" => (compUnit₂ (whiskerLeftEquivUnit (unitObj B) (assocUnit u t T)) (ηL (u ⊗ (t ⊗ T))))
set_option hygiene false in
local notation "εE'" => (compCounit₂ (whiskerLeftEquivCounit (unitObj B) (assocCounit u t T)) (εL (u ⊗ (t ⊗ T))))
set_option hygiene false in
local notation "Z₂" => (𝟙 (Wr ≫ (eA ≫ L₂)) ⊗≫ (L₂i ≫ Gi) ◁ (πh ▷ L₂) ⊗≫ (ε₃).hom)
set_option hygiene false in
local notation "Θh" => (lunitNat (assoc u t T)).inv
set_option hygiene false in
local notation "Ew" => (((assoc (unitObj B) u t ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) (u ⊗ t) T) ≫ lunit ((u ⊗ t) ⊗ T))
set_option hygiene false in
local notation "εE" => (compCounit₂ (compCounit₂ (whiskerRightEquivCounit (assocCounit (unitObj B) u t) T)
  (assocCounit (unitObj B) (u ⊗ t) T)) (εL ((u ⊗ t) ⊗ T)))
set_option hygiene false in
local notation "Ψ₁" => (𝟙 ((a₃ ≫ L₂i) ≫ (Gi ≫ Ew)) ⊗≫ (lunitInvNaturalityWeak (assoc u t T)).hom ▷ (Gi ≫ Ew) ⊗≫
  L₁i ◁ ((Pn).hom ▷ Ew) ⊗≫ (εE).hom)
set_option hygiene false in
local notation "T₁" => (𝟙 ((A₁ ≫ (a₂ ≫ L₁)) ≫ a₃) ⊗≫ (A₁ ≫ a₂) ◁ Θh ⊗≫ πh ▷ L₂ ⊗≫ 𝟙 (a₄ ≫ (a₅ ≫ L₂)))

/-- The right triangle identity of `L_{u⊗(t⊗T)}`. -/
private theorem lunit_right_tri' :
    L₂i ◁ (ηL₂).hom ⊗≫ (εL₂).hom ▷ L₂i = (ρ_ L₂i).hom ≫ (λ_ L₂i).inv :=
  ((lunitEquiv B).app (u ⊗ (t ⊗ T))).right_triangle_hom

/-- **The rotation of the de-mated pentagon letter through the unit of `(U_I ⊗ a_{u,t,T}) ⊙ L_{u⊗(t⊗T)}`** (UnitMates
`rhsTail_rotation`, over the weak class): two interchanges and the right triangle identity of `L_{u⊗(t⊗T)}`. -/
private theorem rhsTail_rotation' :
    𝟙 ((eA ≫ L₂) ≫ Wr) ⊗≫ eA ◁ ((ηL₂).inv ▷ (Gi ≫ A₁ ≫ a₂)) ⊗≫ SwR ◁ (ηe).hom ⊗≫ (eA ≫ Gi) ◁ (πh ▷ eAi) ⊗≫
        eA ◁ ((εG).hom ▷ eAi) ⊗≫ (ηe).inv =
      𝟙 ((eA ≫ L₂) ≫ Wr) ⊗≫ ((eA ≫ L₂) ≫ Wr) ◁ (ηE).hom ⊗≫ (eA ≫ L₂) ◁ (Z₂ ▷ (L₂i ≫ eAi)) ⊗≫ (ηE).inv := by
  symm
  calc _ = 𝟙 ((eA ≫ L₂) ≫ Wr) ⊗≫ ((eA ≫ L₂) ≫ Wr) ◁ (ηe).hom ⊗≫
          ((eA ≫ L₂) ≫ L₂i ≫ Gi) ◁ ((A₁ ≫ a₂ ≫ eA) ◁ ((ηL₂).hom ▷ eAi) ≫ πh ▷ ((L₂ ≫ L₂i) ≫ eAi)) ⊗≫
          ((eA ≫ L₂) ≫ L₂i) ◁ ((εG).hom ▷ ((L₂ ≫ L₂i) ≫ eAi)) ⊗≫ (eA ≫ L₂) ◁ ((εL₂).hom ▷ (L₂i ≫ eAi)) ⊗≫
          eA ◁ ((ηL₂).inv ▷ eAi) ⊗≫ (ηe).inv := by
        simp only [compUnit₂, compCounit₂, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
          whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
        bicategory
    _ = 𝟙 ((eA ≫ L₂) ≫ Wr) ⊗≫ ((eA ≫ L₂) ≫ Wr) ◁ (ηe).hom ⊗≫
          ((eA ≫ L₂) ≫ L₂i ≫ Gi) ◁ (πh ▷ (𝟙 _ ≫ eAi) ≫ (a₄ ≫ a₅) ◁ ((ηL₂).hom ▷ eAi)) ⊗≫
          ((eA ≫ L₂) ≫ L₂i) ◁ ((εG).hom ▷ ((L₂ ≫ L₂i) ≫ eAi)) ⊗≫ (eA ≫ L₂) ◁ ((εL₂).hom ▷ (L₂i ≫ eAi)) ⊗≫
          eA ◁ ((ηL₂).inv ▷ eAi) ⊗≫ (ηe).inv := by
        rw [whisker_exchange]
    _ = 𝟙 ((eA ≫ L₂) ≫ Wr) ⊗≫ ((eA ≫ L₂) ≫ Wr) ◁ (ηe).hom ⊗≫ ((eA ≫ L₂) ≫ L₂i ≫ Gi) ◁ (πh ▷ eAi) ⊗≫
          ((eA ≫ L₂) ≫ L₂i) ◁ ((Gi ≫ a₄ ≫ a₅) ◁ ((ηL₂).hom ▷ eAi) ≫ (εG).hom ▷ ((L₂ ≫ L₂i) ≫ eAi)) ⊗≫
          (eA ≫ L₂) ◁ ((εL₂).hom ▷ (L₂i ≫ eAi)) ⊗≫ eA ◁ ((ηL₂).inv ▷ eAi) ⊗≫ (ηe).inv := by
        bicategory
    _ = 𝟙 ((eA ≫ L₂) ≫ Wr) ⊗≫ ((eA ≫ L₂) ≫ Wr) ◁ (ηe).hom ⊗≫ ((eA ≫ L₂) ≫ L₂i ≫ Gi) ◁ (πh ▷ eAi) ⊗≫
          ((eA ≫ L₂) ≫ L₂i) ◁ ((εG).hom ▷ (𝟙 _ ≫ eAi) ≫ 𝟙 _ ◁ ((ηL₂).hom ▷ eAi)) ⊗≫
          (eA ≫ L₂) ◁ ((εL₂).hom ▷ (L₂i ≫ eAi)) ⊗≫ eA ◁ ((ηL₂).inv ▷ eAi) ⊗≫ (ηe).inv := by
        rw [whisker_exchange]
    _ = 𝟙 ((eA ≫ L₂) ≫ Wr) ⊗≫ ((eA ≫ L₂) ≫ Wr) ◁ (ηe).hom ⊗≫ ((eA ≫ L₂) ≫ L₂i ≫ Gi) ◁ (πh ▷ eAi) ⊗≫
          ((eA ≫ L₂) ≫ L₂i) ◁ ((εG).hom ▷ eAi) ⊗≫
          (eA ≫ L₂) ◁ ((L₂i ◁ (ηL₂).hom ⊗≫ (εL₂).hom ▷ L₂i) ▷ eAi) ⊗≫
          eA ◁ ((ηL₂).inv ▷ eAi) ⊗≫ (ηe).inv := by
        bicategory
    _ = 𝟙 ((eA ≫ L₂) ≫ Wr) ⊗≫ eA ◁ ((L₂ ≫ L₂i) ◁
          (𝟙 ((Gi ≫ A₁ ≫ a₂) ≫ 𝟙 (unitObj B ⊗ ((u ⊗ t) ⊗ T))) ⊗≫ (Gi ≫ A₁ ≫ a₂) ◁ (ηe).hom ⊗≫ Gi ◁ (πh ▷ eAi) ⊗≫
            (εG).hom ▷ eAi ⊗≫ 𝟙 (𝟙 (unitObj B ⊗ (u ⊗ (t ⊗ T))) ≫ eAi)) ≫
          (ηL₂).inv ▷ (𝟙 (unitObj B ⊗ (u ⊗ (t ⊗ T))) ≫ eAi)) ⊗≫ (ηe).inv := by
        rw [lunit_right_tri' u t T]
        bicategory
    _ = 𝟙 ((eA ≫ L₂) ≫ Wr) ⊗≫ eA ◁ ((ηL₂).inv ▷ ((Gi ≫ A₁ ≫ a₂) ≫ 𝟙 (unitObj B ⊗ ((u ⊗ t) ⊗ T))) ≫
          𝟙 (unitObj B ⊗ (u ⊗ (t ⊗ T))) ◁
          (𝟙 ((Gi ≫ A₁ ≫ a₂) ≫ 𝟙 (unitObj B ⊗ ((u ⊗ t) ⊗ T))) ⊗≫ (Gi ≫ A₁ ≫ a₂) ◁ (ηe).hom ⊗≫ Gi ◁ (πh ▷ eAi) ⊗≫
            (εG).hom ▷ eAi ⊗≫ 𝟙 (𝟙 (unitObj B ⊗ (u ⊗ (t ⊗ T))) ≫ eAi))) ⊗≫ (ηe).inv := by
        rw [whisker_exchange]
    _ = _ := by bicategory

/-- The `hom` of `compCounit₂`, written out. -/
private theorem compCounit₂_hom' {a b c : B} {s₁ : a ⟶ b} {t₁ : b ⟶ a} {s₂ : b ⟶ c} {t₂ : c ⟶ b}
    (ε₁ : t₁ ≫ s₁ ≅ 𝟙 b) (ε₂ : t₂ ≫ s₂ ≅ 𝟙 c) :
    (compCounit₂ ε₁ ε₂).hom =
      (α_ t₂ t₁ (s₁ ≫ s₂)).hom ≫ t₂ ◁ ((α_ t₁ s₁ s₂).inv ≫ ε₁.hom ▷ s₂ ≫ (λ_ s₂).hom) ≫ ε₂.hom := by
  simp only [compCounit₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]

/-- **The tail of `Φ`(right side) de-mated (Ψ₁)** (LunitTensor `rhsTail_demate`, for the shapes of `lunitInvTensor_tensor_weak`): the
letters `L•_{a_{u,t,T}}`, `lunitPentCell` and the counit of `(a_{I,u,t} ⊗ U_T) ⊙ a_{I,u⊗t,T} ⊙ L_{(u⊗t)⊗T}`, whiskered by `a_{u,t,T}` on
the right, are the axiom's head `L_{a}⁻¹ ; π` on the whiskered copy of `L_{(u⊗t)⊗T} ⊙ a_{u,t,T}` closed by the composite counit of
`a_{I⊗u,t,T} ⊙ a_{I,u,t⊗T} ⊙ L_{u⊗(t⊗T)}`. -/
private theorem rhsTail_demate' :
    Ψ₁ ▷ a₃ ≫ (λ_ a₃).hom =
      𝟙 (((a₃ ≫ L₂i) ≫ (Gi ≫ Ew)) ≫ a₃) ⊗≫ (a₃ ≫ (L₂i ≫ Gi)) ◁ T₁ ⊗≫ a₃ ◁ (ε₃).hom ⊗≫ 𝟙 a₃ := by
  have tri_e := whiskerLeftEquiv_left_triangle (unitObj B) (assocUnit u t T) (assocCounit u t T)
    ((assocEquiv B).app (u, t, T)).adj.left_triangle_explicit
  have triE := compUnit₂_left_triangle (whiskerLeftEquivUnit (unitObj B) (assocUnit u t T))
    (whiskerLeftEquivCounit (unitObj B) (assocCounit u t T)) (ηL (u ⊗ (t ⊗ T))) (εL (u ⊗ (t ⊗ T)))
    tri_e (lunit_tri (u ⊗ (t ⊗ T)))
  calc _ = 𝟙 _ ⊗≫ (lunitInvNaturalityWeak (assoc u t T)).hom ▷ (Gi ≫ A₁ ≫ a₂ ≫ L₁ ≫ a₃) ⊗≫
          L₁i ◁ (((Pn).hom ▷ (A₁ ≫ a₂) ≫ (εV).hom) ▷ (L₁ ≫ a₃)) ⊗≫ (εL₁).hom ▷ a₃ ⊗≫ 𝟙 _ := by
        rw [compCounit₂_hom' (εV) (εL₁)]
        bicategory
    _ = 𝟙 _ ⊗≫ (εL₁).inv ▷ (a₃ ≫ L₂i ≫ Gi ≫ A₁ ≫ a₂ ≫ L₁ ≫ a₃) ⊗≫
          L₁i ◁ (Θh ▷ (Wr ≫ (L₁ ≫ a₃)) ≫ (α_ _ _ _).inv ≫
            (𝟙 ((eA ≫ L₂) ≫ Wr) ⊗≫ eA ◁ ((ηL₂).inv ▷ (Gi ≫ A₁ ≫ a₂)) ⊗≫ SwR ◁ (ηe).hom ⊗≫
              (eA ≫ Gi) ◁ (πh ▷ eAi) ⊗≫ eA ◁ ((εG).hom ▷ eAi) ⊗≫ (ηe).inv) ▷ (L₁ ≫ a₃)) ⊗≫
          (εL₁).hom ▷ a₃ ⊗≫ 𝟙 _ := by
        rw [lunitPentCell_demate, lunitInvNaturalityWeak_hom_eq]
        bicategory
    _ = 𝟙 _ ⊗≫ (εL₁).inv ▷ (a₃ ≫ L₂i ≫ Gi ≫ A₁ ≫ a₂ ≫ L₁ ≫ a₃) ⊗≫
          L₁i ◁ (Θh ▷ (Wr ≫ (L₁ ≫ a₃)) ≫ (α_ _ _ _).inv ≫
            (𝟙 ((eA ≫ L₂) ≫ Wr) ⊗≫ ((eA ≫ L₂) ≫ Wr) ◁ (ηE).hom ⊗≫
              (eA ≫ L₂) ◁ (Z₂ ▷ (L₂i ≫ eAi)) ⊗≫ (ηE).inv) ▷ (L₁ ≫ a₃)) ⊗≫
          (εL₁).hom ▷ a₃ ⊗≫ 𝟙 _ := by
        rw [rhsTail_rotation']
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
        have Mt := mateTail_transfer (ηE) (εE') triE (lunitNat (assoc u t T)).symm Z₂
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

end Tail

section LHS

/-- Transport of a de-mating identity through a pseudofunctor `F : B ⥤ᵖ B` (the variant of UnitMates' `Pseudofunctor.map₂_demate`
without the middle factor): if `θ : p' ⟶ q'` de-mates to `D : q ⟶ p` along the unit `η` of `p ⊣ p'` and the counit `ε` of
`q' ⊣ q`, then `F.map₂ θ` de-mates to `F.map₂ D` along the carried unit and counit. -/
private theorem map₂_demate₀ (F : B ⥤ᵖ B) {X Y : B} {p : X ⟶ Y} {p' : Y ⟶ X} (η : 𝟙 X ≅ p ≫ p') {q : X ⟶ Y}
    {q' : Y ⟶ X} (ε : q' ≫ q ≅ 𝟙 Y) (θ : p' ⟶ q') (D : q ⟶ p)
    (h : (λ_ q).inv ≫ η.hom ▷ q ≫ (α_ p p' q).hom ≫ p ◁ (θ ▷ q ≫ ε.hom) ≫ (ρ_ p).hom = D) :
    (λ_ (F.map q)).inv ≫ ((F.mapId X).inv ≫ F.map₂ η.hom ≫ (F.mapComp p p').hom) ▷ F.map q ≫
      (α_ (F.map p) (F.map p') (F.map q)).hom ≫
      F.map p ◁ (F.map₂ θ ▷ F.map q ≫ ((F.mapComp q' q).inv ≫ F.map₂ ε.hom ≫ (F.mapId Y).hom)) ≫
      (ρ_ (F.map p)).hom =
    F.map₂ D := by
  have h2 : η.hom ▷ q ≫ (α_ p p' q).hom ≫ p ◁ (θ ▷ q ≫ ε.hom) ≫ (ρ_ p).hom = (λ_ q).hom ≫ D := by
    rw [← h]; simp
  have h3 := congrArg F.map₂ h2
  simp only [F.map₂_comp, F.map₂_whisker_left, F.map₂_whisker_right, F.map₂_associator, F.map₂_left_unitor,
    F.map₂_right_unitor, Category.assoc, whiskerLeft_comp, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc] at h3
  rw [cancel_epi] at h3
  calc _ = (λ_ (F.map q)).inv ≫ (F.mapId X).inv ▷ F.map q ≫ (F.map₂ η.hom ▷ F.map q ≫ (F.mapComp p p').hom ▷ F.map q ≫
          (α_ (F.map p) (F.map p') (F.map q)).hom ≫ F.map p ◁ F.map₂ θ ▷ F.map q ≫ F.map p ◁ (F.mapComp q' q).inv ≫
          F.map p ◁ F.map₂ ε.hom ≫ F.map p ◁ (F.mapId Y).hom ≫ (ρ_ (F.map p)).hom) := by
        simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    _ = _ := by rw [h3]; simp

/-- A pseudofunctor `F : B ⥤ᵖ B` carries the composite counit `compCounit₂ ε₁ ε₂` to the composite of the carried counits, the
composition constraints of `F` at the two composites in front. -/
private theorem map₂_compCounit₂ (F : B ⥤ᵖ B) {a b c : B} {s₁ : a ⟶ b} {t₁ : b ⟶ a} {s₂ : b ⟶ c} {t₂ : c ⟶ b}
    (ε₁ : t₁ ≫ s₁ ≅ 𝟙 b) (ε₂ : t₂ ≫ s₂ ≅ 𝟙 c) :
    (F.mapComp (t₂ ≫ t₁) (s₁ ≫ s₂)).inv ≫ F.map₂ (compCounit₂ ε₁ ε₂).hom ≫ (F.mapId c).hom =
      (F.mapComp t₂ t₁).hom ▷ F.map (s₁ ≫ s₂) ≫ (F.map t₂ ≫ F.map t₁) ◁ (F.mapComp s₁ s₂).hom ≫
        (α_ _ _ _).hom ≫ F.map t₂ ◁ ((α_ _ _ _).inv ≫
          ((F.mapComp t₁ s₁).inv ≫ F.map₂ ε₁.hom ≫ (F.mapId b).hom) ▷ F.map s₂ ≫ (λ_ _).hom) ≫
        ((F.mapComp t₂ s₂).inv ≫ F.map₂ ε₂.hom ≫ (F.mapId c).hom) := by
  simp only [compCounit₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, F.map₂_comp,
    F.map₂_whisker_left, F.map₂_whisker_right, F.map₂_associator, Pseudofunctor.map₂_associator_inv,
    F.map₂_left_unitor, Category.assoc]
  simp only [Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, whiskerLeft_inv_hom_assoc, whiskerLeft_hom_inv_assoc,
    inv_hom_whiskerRight_assoc, hom_inv_whiskerRight_assoc, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  bicategory

/-- **D2°: `lunitInvTensor u t` de-mated along `L_u ⊗ U_t` and `a_{I,u,t} ⊙ L_{u⊗t}` is `λ_{u,t}⁻¹`** (the `lunitInvTensor'_demate` of
UnitMates for `λ•` itself). -/
private theorem lunitInvTensor_demate₀ (u t : B) :
    (λ_ (assoc (unitObj B) u t ≫ lunit (u ⊗ t))).inv ≫
        (whiskerRightEquivUnit (ηL u) t).hom ▷ (assoc (unitObj B) u t ≫ lunit (u ⊗ t)) ≫ (α_ _ _ _).hom ≫
        (lunit u ⊗ₘ 𝟙 t) ◁ ((lunitInvTensor u t).hom ▷ (assoc (unitObj B) u t ≫ lunit (u ⊗ t)) ≫
          (compCounit₂ (assocCounit (unitObj B) u t) (εL (u ⊗ t))).hom) ≫ (ρ_ _).hom =
      (leftTwoUnitor u t).inv := by
  have tri := whiskerRightEquiv_left_triangle (ηL u) (εL u) (lunit_tri u) t
  have D := lunitInvTensor_demate' u t
  calc _ = 𝟙 _ ⊗≫ ((whiskerRightEquivUnit (ηL u) t).hom ▷ (assoc (unitObj B) u t ≫ lunit (u ⊗ t)) ≫
          ((lunit u ⊗ₘ 𝟙 t) ≫ (lunitInv u ⊗ₘ 𝟙 t)) ◁ (leftTwoUnitor u t).inv) ⊗≫
          (lunit u ⊗ₘ 𝟙 t) ◁ (whiskerRightEquivCounit (εL u) t).hom ⊗≫ 𝟙 _ := by
        rw [D]; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ (leftTwoUnitor u t).inv ≫
          (whiskerRightEquivUnit (ηL u) t).hom ▷ (lunit u ⊗ₘ 𝟙 t)) ⊗≫
          (lunit u ⊗ₘ 𝟙 t) ◁ (whiskerRightEquivCounit (εL u) t).hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (leftTwoUnitor u t).inv ⊗≫
          ((whiskerRightEquivUnit (ηL u) t).hom ▷ (lunit u ⊗ₘ 𝟙 t) ≫ (α_ _ _ _).hom ≫
            (lunit u ⊗ₘ 𝟙 t) ◁ (whiskerRightEquivCounit (εL u) t).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by rw [tri]; bicategory

end LHS

section Final

variable (u t T : B)

set_option hygiene false in
local notation "fM" => ((lunitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "fP" => ((lunit u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "a₁" => (assoc (unitObj B) u t)
set_option hygiene false in
local notation "a₁i" => (assocInv (unitObj B) u t)
set_option hygiene false in
local notation "A₁" => (assoc (unitObj B) u t ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "A₁i" => (assocInv (unitObj B) u t ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "a₂" => (assoc (unitObj B) (u ⊗ t) T)
set_option hygiene false in
local notation "a₂i" => (assocInv (unitObj B) (u ⊗ t) T)
set_option hygiene false in
local notation "a₃" => (assoc u t T)
set_option hygiene false in
local notation "a₃i" => (assocInv u t T)
set_option hygiene false in
local notation "a₄" => (assoc (unitObj B ⊗ u) t T)
set_option hygiene false in
local notation "a₄i" => (assocInv (unitObj B ⊗ u) t T)
set_option hygiene false in
local notation "a₅" => (assoc (unitObj B) u (t ⊗ T))
set_option hygiene false in
local notation "a₅i" => (assocInv (unitObj B) u (t ⊗ T))
set_option hygiene false in
local notation "L₀" => (lunit (u ⊗ t))
set_option hygiene false in
local notation "L₀i" => (lunitInv (u ⊗ t))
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
local notation "Gi" => (assocInv (unitObj B) u (t ⊗ T) ≫ assocInv (unitObj B ⊗ u) t T)
set_option hygiene false in
local notation "sI" => (lunitInv u ⊗ₘ 𝟙 (t ⊗ T))
set_option hygiene false in
local notation "pI" => (lunit u ⊗ₘ 𝟙 (t ⊗ T))
set_option hygiene false in
local notation "sII" => (lunitInv u ⊗ₘ (𝟙 t ⊗ₘ 𝟙 T))
set_option hygiene false in
local notation "pII" => (lunit u ⊗ₘ (𝟙 t ⊗ₘ 𝟙 T))
set_option hygiene false in
local notation "aN" => (assocNat (lunit u) (𝟙 t) (𝟙 T))
set_option hygiene false in
local notation "aN'" => (assocNat (lunitInv u) (𝟙 t) (𝟙 T))
set_option hygiene false in
local notation "tIR" => (tensorIdRight (lunit u) t T)
set_option hygiene false in
local notation "tIR'" => (tensorIdRight (lunitInv u) t T)
set_option hygiene false in
local notation "wRU" => (whiskerRightEquivUnit (ηL u) (t ⊗ T))
set_option hygiene false in
local notation "ηF" => (whiskerRightEquivUnit (whiskerRightEquivUnit (ηL u) t) T)
set_option hygiene false in
local notation "εF" => (whiskerRightEquivCounit (whiskerRightEquivCounit (εL u) t) T)
set_option hygiene false in
local notation "εA₁" => (whiskerRightEquivCounit (assocCounit (unitObj B) u t) T)
set_option hygiene false in
local notation "ηA₁" => (whiskerRightEquivUnit (assocUnit (unitObj B) u t) T)
set_option hygiene false in
local notation "εV" => (compCounit₂ (whiskerRightEquivCounit (assocCounit (unitObj B) u t) T) (assocCounit (unitObj B) (u ⊗ t) T))
set_option hygiene false in
local notation "ηV" => (compUnit₂ (whiskerRightEquivUnit (assocUnit (unitObj B) u t) T) (assocUnit (unitObj B) (u ⊗ t) T))
set_option hygiene false in
local notation "εL₁" => (εL ((u ⊗ t) ⊗ T))
set_option hygiene false in
local notation "Ew" => (((assoc (unitObj B) u t ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) (u ⊗ t) T) ≫ lunit ((u ⊗ t) ⊗ T))
set_option hygiene false in
local notation "Gw" => (lunitInv ((u ⊗ t) ⊗ T) ≫ assocInv (unitObj B) (u ⊗ t) T ≫ (assocInv (unitObj B) u t ⊗ₘ 𝟙 T))
set_option hygiene false in
local notation "εE" => (compCounit₂ (compCounit₂ (whiskerRightEquivCounit (assocCounit (unitObj B) u t) T)
  (assocCounit (unitObj B) (u ⊗ t) T)) (εL ((u ⊗ t) ⊗ T)))
set_option hygiene false in
local notation "ηE" => (compUnit₂ (compUnit₂ (whiskerRightEquivUnit (assocUnit (unitObj B) u t) T)
  (assocUnit (unitObj B) (u ⊗ t) T)) (ηL ((u ⊗ t) ⊗ T)))
set_option hygiene false in
local notation "Pn" => (lunitPentCell u t T)
set_option hygiene false in
local notation "πh" => (pentagonator (unitObj B) u t T).hom
set_option hygiene false in
local notation "ηE₅" => (compUnit₂ (assocUnit (unitObj B) u (t ⊗ T)) (ηL (u ⊗ (t ⊗ T))))
set_option hygiene false in
local notation "λiU" => (leftTwoUnitor u (t ⊗ T)).inv
set_option hygiene false in
local notation "Θh" => (lunitNat (assoc u t T)).inv
set_option hygiene false in
local notation "ε₃" => (compCounit₂ (assocCounit (unitObj B ⊗ u) t T)
  (compCounit₂ (assocCounit (unitObj B) u (t ⊗ T)) (εL (u ⊗ (t ⊗ T)))))
set_option hygiene false in
local notation "η₃'" => (compUnit₂ (assocUnit (unitObj B ⊗ u) t T)
  (compUnit₂ (assocUnit (unitObj B) u (t ⊗ T)) (ηL (u ⊗ (t ⊗ T)))))
set_option hygiene false in
local notation "E₃" => (assoc (unitObj B ⊗ u) t T ≫ (assoc (unitObj B) u (t ⊗ T) ≫ lunit (u ⊗ (t ⊗ T))))
set_option hygiene false in
local notation "E₃i" => ((lunitInv (u ⊗ (t ⊗ T)) ≫ assocInv (unitObj B) u (t ⊗ T)) ≫ assocInv (unitObj B ⊗ u) t T)
set_option hygiene false in
local notation "T₁" => (𝟙 ((A₁ ≫ (a₂ ≫ L₁)) ≫ a₃) ⊗≫ (A₁ ≫ a₂) ◁ Θh ⊗≫ πh ▷ L₂ ⊗≫ 𝟙 (a₄ ≫ (a₅ ≫ L₂)))
set_option hygiene false in
local notation "T₂e" => (a₄ ◁ (leftTwoUnitor u (t ⊗ T)).inv ≫ a₄ ◁ (tensorIdRight (lunit u) t T).inv ≫
  (assocNat (lunit u) (𝟙 t) (𝟙 T)).inv)
set_option hygiene false in
local notation "Ψ₁" => (𝟙 ((a₃ ≫ L₂i) ≫ (Gi ≫ Ew)) ⊗≫ (lunitInvNaturalityWeak (assoc u t T)).hom ▷ (Gi ≫ Ew) ⊗≫
  L₁i ◁ ((Pn).hom ▷ Ew) ⊗≫ (εE).hom)
set_option hygiene false in
local notation "N₀" => ((α_ (assoc (unitObj B) u t ⊗ₘ 𝟙 T) (assoc (unitObj B) (u ⊗ t) T) (lunit ((u ⊗ t) ⊗ T))).hom ≫
  (assoc (unitObj B) u t ⊗ₘ 𝟙 T) ◁ (leftTwoUnitor (u ⊗ t) T).inv ≫ (tensorRightIso₁₂ (leftTwoUnitor u t) T).inv)
set_option hygiene false in
local notation "Φ[" θ "]" => ((λ_ Ew).inv ≫ (ηF).hom ▷ Ew ≫ (α_ fP fM Ew).hom ≫ fP ◁ (θ ▷ Ew ≫ (εE).hom) ≫ (ρ_ fP).hom)
set_option hygiene false in
local notation "LHSc" => ((𝟙 _ ⊗≫ (tensorFun B).map₂ ((lunitInvTensor u t).hom ×ₘ 𝟙 (𝟙 T)) ⊗≫
        (tensorRightComp (lunitInv (u ⊗ t)) (assocInv (unitObj B) u t) T).inv ⊗≫
        (lunitInvTensor (u ⊗ t) T).hom ▷ (assocInv (unitObj B) u t ⊗ₘ 𝟙 T) ⊗≫ 𝟙 _ :
      (lunitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T ⟶
        lunitInv ((u ⊗ t) ⊗ T) ≫ assocInv (unitObj B) (u ⊗ t) T ≫ (assocInv (unitObj B) u t ⊗ₘ 𝟙 T)))
set_option hygiene false in
local notation "RHSc" => ((𝟙 _ ⊗≫ (assocUnit u t T).hom ▷ ((lunitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ⊗≫
        assoc u t T ◁ (assocInvNat (lunitInv u) (𝟙 t) (𝟙 T)).inv ⊗≫
        assoc u t T ◁ ((tensorIdRight (lunitInv u) t T).hom ▷ assocInv (unitObj B ⊗ u) t T) ⊗≫
        assoc u t T ◁ ((lunitInvTensor u (t ⊗ T)).hom ▷ assocInv (unitObj B ⊗ u) t T) ⊗≫
        (lunitInvNaturalityWeak (assoc u t T)).hom ▷ (assocInv (unitObj B) u (t ⊗ T) ≫ assocInv (unitObj B ⊗ u) t T) ⊗≫
        lunitInv ((u ⊗ t) ⊗ T) ◁ (lunitPentCell u t T).hom ⊗≫ 𝟙 _ :
      (lunitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T ⟶
        lunitInv ((u ⊗ t) ⊗ T) ≫ assocInv (unitObj B) (u ⊗ t) T ≫ (assocInv (unitObj B) u t ⊗ₘ 𝟙 T)))

set_option hygiene false in
local notation "η₄" => (assocUnit (unitObj B ⊗ u) t T)
set_option hygiene false in
local notation "Qc" => ((η₄).hom ≫
  a₄ ◁ ((λ_ a₄i).inv ≫ ((ηE₅).hom ≫ λiU ▷ (L₂i ≫ a₅i) ≫ (tIR).inv ▷ (L₂i ≫ a₅i)) ▷ a₄i) ≫
  (α_ a₄ (pII ≫ (L₂i ≫ a₅i)) a₄i).inv ≫
  ((α_ a₄ pII (L₂i ≫ a₅i)).inv ≫ (aN).inv ▷ (L₂i ≫ a₅i)) ▷ a₄i ≫
  (α_ (fP ≫ a₃) (L₂i ≫ a₅i) a₄i).hom)
set_option hygiene false in
local notation "ℓ₁" => ((tensorFun B).map₂ ((lunitInvTensor u t).hom ×ₘ 𝟙 (𝟙 T)))
set_option hygiene false in
local notation "ℓ₂" => ((tensorRightComp (lunitInv (u ⊗ t)) (assocInv (unitObj B) u t) T).inv)
set_option hygiene false in
local notation "λ•₁" => ((lunitInvTensor (u ⊗ t) T).hom)
set_option hygiene false in
local notation "λi₁" => ((leftTwoUnitor (u ⊗ t) T).inv)
set_option hygiene false in
local notation "wRE₀" => ((whiskerRightEquivCounit (εL (u ⊗ t)) T).hom)
set_option hygiene false in
local notation "tRC₁" => ((tensorRightComp (assoc (unitObj B) u t) (lunit (u ⊗ t)) T))
set_option hygiene false in
local notation "s₀" => (lunitInv (u ⊗ t) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "p₀" => (lunit (u ⊗ t) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "q₀" => ((assoc (unitObj B) u t ≫ lunit (u ⊗ t)) ⊗ₘ 𝟙 T)

/-- `whiskerRightEquivCounit` on `hom`, written out. -/
private theorem wREC_hom' {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (ε : s' ≫ s ≅ 𝟙 Z) (W : B) :
    (tensorRightComp s' s W).hom ≫ (tensorFun B).map₂ (ε.hom ×ₘ 𝟙 (𝟙 W)) ≫ ((tensorFun B).mapId (Z, W)).hom =
      (whiskerRightEquivCounit ε W).hom := by
  simp only [whiskerRightEquivCounit, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    Category.assoc]

/-- `(tensorRightIso₁₂ e W)⁻¹` is the tensorator followed by `⊗` of `(e⁻¹, 𝟙)`. -/
private theorem tRI_inv' {X Y U : B} {s : X ⟶ Y} {t₁ : X ⟶ U} {t₂ : U ⟶ Y} (e : s ≅ t₁ ≫ t₂) (W : B) :
    (tensorRightIso₁₂ e W).inv = (tensorRightComp t₁ t₂ W).hom ≫ (tensorFun B).map₂ (e.inv ×ₘ 𝟙 (𝟙 W)) := by
  simp only [tensorRightIso₁₂, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv]

set_option hygiene false in
local notation "q₀'" => ((lunitInv (u ⊗ t) ≫ assocInv (unitObj B) u t) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "εA₁h" => ((tensorRightComp (assocInv (unitObj B) u t) (assoc (unitObj B) u t) T).hom ≫
  (tensorFun B).map₂ ((assocCounit (unitObj B) u t).hom ×ₘ 𝟙 (𝟙 T)) ≫
  ((tensorFun B).mapId (unitObj B ⊗ (u ⊗ t), T)).hom)
set_option hygiene false in
local notation "wRE₀h" => ((tensorRightComp (lunitInv (u ⊗ t)) (lunit (u ⊗ t)) T).hom ≫
  (tensorFun B).map₂ ((εL (u ⊗ t)).hom ×ₘ 𝟙 (𝟙 T)) ≫ ((tensorFun B).mapId (u ⊗ t, T)).hom)

/-- **The left side of `lunitInvTensor_tensor_weak` de-mated (hL):** `Φ` of the left side is `(a_{I,u,t} ⊗ U_T) ◁ λ_{u⊗t,T}⁻¹` followed by
`(λ_{u,t} ⊗ U_T)⁻¹` (`tensorRightIso₁₂`): D1 at `(u ⊗ t, T)`, D2° at `(u, t)` carried by `− ⊗ T` (`map₂_demate₀`, `map₂_compCounit₂`),
and the interchanges. -/
private theorem lhs_demate : Φ[LHSc] = N₀ := by
  have D1 := lunitInvTensor_demate' (u ⊗ t) T
  rw [← wREC_hom'] at D1
  have D2 := map₂_demate₀ (tensorRight T) (whiskerRightEquivUnit (ηL u) t)
    (compCounit₂ (assocCounit (unitObj B) u t) (εL (u ⊗ t))) (lunitInvTensor u t).hom (leftTwoUnitor u t).inv
    (lunitInvTensor_demate₀ u t)
  rw [← whiskerRightEquivUnit_hom_eq, map₂_compCounit₂] at D2
  simp only [tensorRight_map, tensorRight_map₂, tensorRight_mapComp_eq, tensorRight_mapId, Iso.symm_hom, Iso.symm_inv,
    Category.assoc] at D2
  have ex₀ : λ•₁ ▷ ((A₁i ≫ A₁) ≫ (a₂ ≫ L₁)) ≫ (L₁i ≫ a₂i) ◁ (εA₁h ▷ (a₂ ≫ L₁)) =
      s₀ ◁ (εA₁h ▷ (a₂ ≫ L₁)) ≫ λ•₁ ▷ (𝟙 _ ≫ (a₂ ≫ L₁)) := by
    rw [← whisker_exchange]
  have ex₁ : fP ◁ (ℓ₂ ▷ (A₁ ≫ p₀)) ≫ fP ◁ ((s₀ ≫ A₁i) ◁ (tRC₁).hom) =
      fP ◁ (q₀' ◁ (tRC₁).hom) ≫ fP ◁ (ℓ₂ ▷ q₀) := by
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, whisker_exchange]
  have ex₂ : fP ◁ (ℓ₁ ▷ (A₁ ≫ p₀)) ≫ fP ◁ (q₀' ◁ (tRC₁).hom) = fP ◁ (fM ◁ (tRC₁).hom) ≫ fP ◁ (ℓ₁ ▷ q₀) := by
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, whisker_exchange]
  have ex₃ : (ηF).hom ▷ (A₁ ≫ p₀) ≫ (fP ≫ fM) ◁ (tRC₁).hom = 𝟙 _ ◁ (tRC₁).hom ≫ (ηF).hom ▷ q₀ := by
    rw [← whisker_exchange]
  calc _ = 𝟙 _ ⊗≫ (ηF).hom ▷ Ew ⊗≫ fP ◁ (ℓ₁ ▷ Ew) ⊗≫ fP ◁ (ℓ₂ ▷ Ew) ⊗≫
          fP ◁ (λ•₁ ▷ ((A₁i ≫ A₁) ≫ (a₂ ≫ L₁)) ≫ (L₁i ≫ a₂i) ◁ (εA₁h ▷ (a₂ ≫ L₁))) ⊗≫
          fP ◁ (L₁i ◁ ((assocCounit (unitObj B) (u ⊗ t) T).hom ▷ L₁)) ⊗≫ fP ◁ (εL₁).hom ⊗≫ 𝟙 _ := by
        rw [compCounit₂_hom' (εV) (εL₁), compCounit₂_hom' (εA₁) (assocCounit (unitObj B) (u ⊗ t) T),
          ← wREC_hom' (assocCounit (unitObj B) u t) T]
        bicategory
    _ = 𝟙 _ ⊗≫ (ηF).hom ▷ Ew ⊗≫ fP ◁ (ℓ₁ ▷ Ew) ⊗≫ fP ◁ (ℓ₂ ▷ Ew) ⊗≫
          fP ◁ (s₀ ◁ (εA₁h ▷ (a₂ ≫ L₁)) ≫ λ•₁ ▷ (𝟙 _ ≫ (a₂ ≫ L₁))) ⊗≫
          fP ◁ (L₁i ◁ ((assocCounit (unitObj B) (u ⊗ t) T).hom ▷ L₁)) ⊗≫ fP ◁ (εL₁).hom ⊗≫ 𝟙 _ := by
        rw [ex₀]
    _ = 𝟙 _ ⊗≫ (ηF).hom ▷ Ew ⊗≫ fP ◁ (ℓ₁ ▷ Ew) ⊗≫ fP ◁ (ℓ₂ ▷ Ew) ⊗≫
          fP ◁ (s₀ ◁ (εA₁h ▷ (a₂ ≫ L₁))) ⊗≫
          fP ◁ (λ•₁ ▷ (a₂ ≫ L₁) ≫ (compCounit₂ (assocCounit (unitObj B) (u ⊗ t) T) (εL₁)).hom) ⊗≫ 𝟙 _ := by
        rw [compCounit₂_hom' (assocCounit (unitObj B) (u ⊗ t) T) (εL₁)]
        bicategory
    _ = 𝟙 _ ⊗≫ (ηF).hom ▷ Ew ⊗≫ fP ◁ (ℓ₁ ▷ Ew) ⊗≫ fP ◁ (ℓ₂ ▷ Ew) ⊗≫
          fP ◁ (s₀ ◁ (εA₁h ▷ (a₂ ≫ L₁))) ⊗≫ fP ◁ (s₀ ◁ λi₁ ≫ wRE₀h) ⊗≫ 𝟙 _ := by
        rw [D1]
    _ = 𝟙 _ ⊗≫ ((𝟙 A₁ ⊗≫ (ηF).hom ▷ A₁ ⊗≫ fP ◁ (ℓ₁ ▷ A₁) ⊗≫ fP ◁ (ℓ₂ ▷ A₁) ⊗≫
            fP ◁ (s₀ ◁ εA₁h) ⊗≫ 𝟙 (fP ≫ s₀)) ▷ (a₂ ≫ L₁) ≫ (fP ≫ s₀) ◁ λi₁) ⊗≫
          fP ◁ wRE₀h ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (A₁ ◁ λi₁ ≫ (𝟙 A₁ ⊗≫ (ηF).hom ▷ A₁ ⊗≫ fP ◁ (ℓ₁ ▷ A₁) ⊗≫ fP ◁ (ℓ₂ ▷ A₁) ⊗≫
            fP ◁ (s₀ ◁ εA₁h) ⊗≫ 𝟙 (fP ≫ s₀)) ▷ p₀) ⊗≫
          fP ◁ wRE₀h ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = (α_ A₁ a₂ L₁).hom ≫ A₁ ◁ λi₁ ≫ (𝟙 _ ⊗≫ (ηF).hom ▷ (A₁ ≫ p₀) ⊗≫ fP ◁ (ℓ₁ ▷ (A₁ ≫ p₀)) ⊗≫
          fP ◁ (ℓ₂ ▷ (A₁ ≫ p₀)) ⊗≫ fP ◁ ((s₀ ≫ A₁i) ◁ ((tRC₁).hom ≫ (tRC₁).inv)) ⊗≫
          fP ◁ (s₀ ◁ (εA₁h ▷ p₀)) ⊗≫ fP ◁ wRE₀h ⊗≫ 𝟙 _) := by
        rw [Iso.hom_inv_id, whiskerLeft_id]; bicategory
    _ = (α_ A₁ a₂ L₁).hom ≫ A₁ ◁ λi₁ ≫ (𝟙 _ ⊗≫ (ηF).hom ▷ (A₁ ≫ p₀) ⊗≫ fP ◁ (ℓ₁ ▷ (A₁ ≫ p₀)) ⊗≫
          (fP ◁ (ℓ₂ ▷ (A₁ ≫ p₀)) ≫ fP ◁ ((s₀ ≫ A₁i) ◁ (tRC₁).hom)) ⊗≫ fP ◁ ((s₀ ≫ A₁i) ◁ (tRC₁).inv) ⊗≫
          fP ◁ (s₀ ◁ (εA₁h ▷ p₀)) ⊗≫ fP ◁ wRE₀h ⊗≫ 𝟙 _) := by
        bicategory
    _ = (α_ A₁ a₂ L₁).hom ≫ A₁ ◁ λi₁ ≫ (𝟙 _ ⊗≫ (ηF).hom ▷ (A₁ ≫ p₀) ⊗≫
          (fP ◁ (ℓ₁ ▷ (A₁ ≫ p₀)) ≫ fP ◁ (q₀' ◁ (tRC₁).hom)) ⊗≫ fP ◁ (ℓ₂ ▷ q₀) ⊗≫
          fP ◁ ((s₀ ≫ A₁i) ◁ (tRC₁).inv) ⊗≫ fP ◁ (s₀ ◁ (εA₁h ▷ p₀)) ⊗≫ fP ◁ wRE₀h ⊗≫ 𝟙 _) := by
        rw [ex₁]; bicategory
    _ = (α_ A₁ a₂ L₁).hom ≫ A₁ ◁ λi₁ ≫ (𝟙 _ ⊗≫ ((ηF).hom ▷ (A₁ ≫ p₀) ≫ (fP ≫ fM) ◁ (tRC₁).hom) ⊗≫
          fP ◁ (ℓ₁ ▷ q₀) ⊗≫ fP ◁ (ℓ₂ ▷ q₀) ⊗≫
          fP ◁ ((s₀ ≫ A₁i) ◁ (tRC₁).inv) ⊗≫ fP ◁ (s₀ ◁ (εA₁h ▷ p₀)) ⊗≫ fP ◁ wRE₀h ⊗≫ 𝟙 _) := by
        rw [ex₂]; bicategory
    _ = (α_ A₁ a₂ L₁).hom ≫ A₁ ◁ λi₁ ≫ (𝟙 _ ⊗≫ (𝟙 _ ◁ (tRC₁).hom ≫ (ηF).hom ▷ q₀) ⊗≫
          fP ◁ (ℓ₁ ▷ q₀) ⊗≫ fP ◁ (ℓ₂ ▷ q₀) ⊗≫
          fP ◁ ((s₀ ≫ A₁i) ◁ (tRC₁).inv) ⊗≫ fP ◁ (s₀ ◁ (εA₁h ▷ p₀)) ⊗≫ fP ◁ wRE₀h ⊗≫ 𝟙 _) := by
        rw [ex₃]
    _ = (α_ A₁ a₂ L₁).hom ≫ A₁ ◁ λi₁ ≫ (tRC₁).hom ≫
          ((λ_ q₀).inv ≫ (ηF).hom ▷ q₀ ≫ (α_ fP fM q₀).hom ≫
            fP ◁ (ℓ₁ ▷ q₀ ≫ ℓ₂ ▷ q₀ ≫ (s₀ ≫ A₁i) ◁ (tRC₁).inv ≫ (α_ _ _ _).hom ≫
              s₀ ◁ ((α_ _ _ _).inv ≫ εA₁h ▷ p₀ ≫ (λ_ p₀).hom) ≫ wRE₀h) ≫ (ρ_ fP).hom) := by
        bicategory
    _ = (α_ A₁ a₂ L₁).hom ≫ A₁ ◁ λi₁ ≫ (tRC₁).hom ≫ (tensorFun B).map₂ ((leftTwoUnitor u t).inv ×ₘ 𝟙 (𝟙 T)) := by
        exact congrArg (fun x => (α_ A₁ a₂ L₁).hom ≫ A₁ ◁ λi₁ ≫ (tRC₁).hom ≫ x) D2
    _ = _ := by rw [tRI_inv']

/-- **The right side of `lunitInvTensor_tensor_weak` de-mated (hR):** `Φ` of the right side is the same normal form as that of the left
side (LunitTensor `lunitInvTensor_tensor_rhs_demate`, for the shapes of the weak statement): after `▷ a_{u,t,T}` the letters de-mate
(`head_eq`, `assocNat_lunitInv_demate'`, `lunitInvTensor_unit_eq'`, `rhsTail_demate'`) to the two sides of Stay's `unit_IYZW`, with the
composite left triangle of `a_{I⊗u,t,T} ⊙ a_{I,u,t⊗T} ⊙ L_{u⊗(t⊗T)}` closing the units against the counits. -/
private theorem rhs_demate : Φ[RHSc] = N₀ := by
  have tri₄ := ((assocEquiv B).app (unitObj B ⊗ u, t, T)).adj.left_triangle_explicit
  have tri₅ := ((assocEquiv B).app (unitObj B, u, t ⊗ T)).adj.left_triangle_explicit
  have triE₅ := compUnit₂_left_triangle (assocUnit (unitObj B) u (t ⊗ T)) (assocCounit (unitObj B) u (t ⊗ T))
    (ηL (u ⊗ (t ⊗ T))) (εL (u ⊗ (t ⊗ T))) tri₅ (lunit_tri (u ⊗ (t ⊗ T)))
  have tri₃ := compUnit₂_left_triangle (assocUnit (unitObj B ⊗ u) t T) (assocCounit (unitObj B ⊗ u) t T) (ηE₅)
    (compCounit₂ (assocCounit (unitObj B) u (t ⊗ T)) (εL (u ⊗ (t ⊗ T)))) tri₄ triE₅
  have ax := unit_IYZW u t T
  have c1 : A₁ ◁ a₂ ◁ (lunitNat (assoc u t T)).inv ≫ A₁ ◁ a₂ ◁ (lunitNat (assoc u t T)).hom = 𝟙 _ := by
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, whiskerLeft_id]
  have c2 : (aN).hom ≫ a₄ ◁ (tIR).hom ≫ a₄ ◁ (tIR).inv ≫ (aN).inv = 𝟙 _ := by simp
  have key : Φ[RHSc] ▷ a₃ = N₀ ▷ a₃ := by
    calc _ = 𝟙 _ ⊗≫ (ηF).hom ▷ (Ew ≫ a₃) ⊗≫
              fP ◁ (((assocUnit u t T).hom ▷ fM ≫ (α_ _ _ _).hom ≫
                a₃ ◁ (assocInvNat (lunitInv u) (𝟙 t) (𝟙 T)).inv) ▷ (Ew ≫ a₃)) ⊗≫
              fP ◁ (a₃ ◁ ((tIR').hom ▷ (a₄i ≫ Ew ≫ a₃))) ⊗≫
              fP ◁ (a₃ ◁ ((lunitInvTensor u (t ⊗ T)).hom ▷ (a₄i ≫ Ew ≫ a₃))) ⊗≫
              fP ◁ ((lunitInvNaturalityWeak (assoc u t T)).hom ▷ (a₅i ≫ a₄i ≫ Ew ≫ a₃)) ⊗≫
              fP ◁ (L₁i ◁ ((Pn).hom ▷ (Ew ≫ a₃))) ⊗≫ fP ◁ ((εE).hom ▷ a₃) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ ((ηF).hom ▷ (𝟙 (((unitObj B ⊗ u) ⊗ t) ⊗ T) ≫ (Ew ≫ a₃)) ≫
              (fP ≫ fM) ◁ ((η₄).hom ▷ (Ew ≫ a₃))) ⊗≫
            fP ◁ ((aN').hom ▷ (a₄i ≫ Ew ≫ a₃)) ⊗≫ fP ◁ (a₃ ◁ ((tIR').hom ▷ (a₄i ≫ Ew ≫ a₃))) ⊗≫
            fP ◁ (a₃ ◁ ((lunitInvTensor u (t ⊗ T)).hom ▷ (a₄i ≫ Ew ≫ a₃))) ⊗≫
            fP ◁ ((lunitInvNaturalityWeak (assoc u t T)).hom ▷ (a₅i ≫ a₄i ≫ Ew ≫ a₃)) ⊗≫
            fP ◁ (L₁i ◁ ((Pn).hom ▷ (Ew ≫ a₃))) ⊗≫ fP ◁ ((εE).hom ▷ a₃) ⊗≫ 𝟙 _ := by
          rw [head_eq]; bicategory
      _ = 𝟙 _ ⊗≫ (𝟙 (((unitObj B ⊗ u) ⊗ t) ⊗ T) ◁ ((η₄).hom ▷ (Ew ≫ a₃)) ≫
              (ηF).hom ▷ ((a₄ ≫ a₄i) ≫ (Ew ≫ a₃))) ⊗≫
            fP ◁ ((aN').hom ▷ (a₄i ≫ Ew ≫ a₃)) ⊗≫ fP ◁ (a₃ ◁ ((tIR').hom ▷ (a₄i ≫ Ew ≫ a₃))) ⊗≫
            fP ◁ (a₃ ◁ ((lunitInvTensor u (t ⊗ T)).hom ▷ (a₄i ≫ Ew ≫ a₃))) ⊗≫
            fP ◁ ((lunitInvNaturalityWeak (assoc u t T)).hom ▷ (a₅i ≫ a₄i ≫ Ew ≫ a₃)) ⊗≫
            fP ◁ (L₁i ◁ ((Pn).hom ▷ (Ew ≫ a₃))) ⊗≫ fP ◁ ((εE).hom ▷ a₃) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫ (η₄).hom ▷ (Ew ≫ a₃) ⊗≫
            ((λ_ a₄).inv ≫ (ηF).hom ▷ a₄ ≫ (α_ _ _ _).hom ≫ fP ◁ (aN').hom ≫ fP ◁ (assoc u t T ◁ (tIR').hom)) ▷
              (a₄i ≫ Ew ≫ a₃) ⊗≫
            fP ◁ (a₃ ◁ ((lunitInvTensor u (t ⊗ T)).hom ▷ (a₄i ≫ Ew ≫ a₃))) ⊗≫
            fP ◁ ((lunitInvNaturalityWeak (assoc u t T)).hom ▷ (a₅i ≫ a₄i ≫ Ew ≫ a₃)) ⊗≫
            fP ◁ (L₁i ◁ ((Pn).hom ▷ (Ew ≫ a₃))) ⊗≫ fP ◁ ((εE).hom ▷ a₃) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ (η₄).hom ▷ (Ew ≫ a₃) ⊗≫
            ((ρ_ a₄).inv ≫ a₄ ◁ (wRU).hom ≫ a₄ ◁ ((tIR).inv ▷ sI) ≫ (α_ _ _ _).inv ≫ (aN).inv ▷ sI ≫ (α_ _ _ _).hom) ▷
              (a₄i ≫ Ew ≫ a₃) ⊗≫
            fP ◁ (a₃ ◁ ((lunitInvTensor u (t ⊗ T)).hom ▷ (a₄i ≫ Ew ≫ a₃))) ⊗≫
            fP ◁ ((lunitInvNaturalityWeak (assoc u t T)).hom ▷ (a₅i ≫ a₄i ≫ Ew ≫ a₃)) ⊗≫
            fP ◁ (L₁i ◁ ((Pn).hom ▷ (Ew ≫ a₃))) ⊗≫ fP ◁ ((εE).hom ▷ a₃) ⊗≫ 𝟙 _ := by
          rw [assocNat_lunitInv_demate']
      _ = 𝟙 _ ⊗≫ (η₄).hom ▷ (Ew ≫ a₃) ⊗≫ a₄ ◁ ((wRU).hom ▷ (a₄i ≫ Ew ≫ a₃)) ⊗≫
            a₄ ◁ ((tIR).inv ▷ (sI ≫ a₄i ≫ Ew ≫ a₃)) ⊗≫
            ((aN).inv ▷ (sI ≫ a₄i ≫ Ew ≫ a₃) ≫
              (fP ≫ a₃) ◁ ((lunitInvTensor u (t ⊗ T)).hom ▷ (a₄i ≫ Ew ≫ a₃))) ⊗≫
            fP ◁ ((lunitInvNaturalityWeak (assoc u t T)).hom ▷ (a₅i ≫ a₄i ≫ Ew ≫ a₃)) ⊗≫
            fP ◁ (L₁i ◁ ((Pn).hom ▷ (Ew ≫ a₃))) ⊗≫ fP ◁ ((εE).hom ▷ a₃) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ (η₄).hom ▷ (Ew ≫ a₃) ⊗≫ a₄ ◁ ((wRU).hom ▷ (a₄i ≫ Ew ≫ a₃)) ⊗≫
            a₄ ◁ ((tIR).inv ▷ (sI ≫ a₄i ≫ Ew ≫ a₃)) ⊗≫
            ((a₄ ≫ pII) ◁ ((lunitInvTensor u (t ⊗ T)).hom ▷ (a₄i ≫ Ew ≫ a₃)) ≫
              (aN).inv ▷ ((L₂i ≫ a₅i) ≫ a₄i ≫ Ew ≫ a₃)) ⊗≫
            fP ◁ ((lunitInvNaturalityWeak (assoc u t T)).hom ▷ (a₅i ≫ a₄i ≫ Ew ≫ a₃)) ⊗≫
            fP ◁ (L₁i ◁ ((Pn).hom ▷ (Ew ≫ a₃))) ⊗≫ fP ◁ ((εE).hom ▷ a₃) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫ (η₄).hom ▷ (Ew ≫ a₃) ⊗≫ a₄ ◁ ((wRU).hom ▷ (a₄i ≫ Ew ≫ a₃)) ⊗≫
            a₄ ◁ ((tIR).inv ▷ (sI ≫ a₄i ≫ Ew ≫ a₃) ≫
              pII ◁ ((lunitInvTensor u (t ⊗ T)).hom ▷ (a₄i ≫ Ew ≫ a₃))) ⊗≫
            (aN).inv ▷ ((L₂i ≫ a₅i) ≫ a₄i ≫ Ew ≫ a₃) ⊗≫
            fP ◁ ((lunitInvNaturalityWeak (assoc u t T)).hom ▷ (a₅i ≫ a₄i ≫ Ew ≫ a₃)) ⊗≫
            fP ◁ (L₁i ◁ ((Pn).hom ▷ (Ew ≫ a₃))) ⊗≫ fP ◁ ((εE).hom ▷ a₃) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ (η₄).hom ▷ (Ew ≫ a₃) ⊗≫ a₄ ◁ ((wRU).hom ▷ (a₄i ≫ Ew ≫ a₃)) ⊗≫
            a₄ ◁ (pI ◁ ((lunitInvTensor u (t ⊗ T)).hom ▷ (a₄i ≫ Ew ≫ a₃)) ≫
              (tIR).inv ▷ ((L₂i ≫ a₅i) ≫ a₄i ≫ Ew ≫ a₃)) ⊗≫
            (aN).inv ▷ ((L₂i ≫ a₅i) ≫ a₄i ≫ Ew ≫ a₃) ⊗≫
            fP ◁ ((lunitInvNaturalityWeak (assoc u t T)).hom ▷ (a₅i ≫ a₄i ≫ Ew ≫ a₃)) ⊗≫
            fP ◁ (L₁i ◁ ((Pn).hom ▷ (Ew ≫ a₃))) ⊗≫ fP ◁ ((εE).hom ▷ a₃) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫ (η₄).hom ▷ (Ew ≫ a₃) ⊗≫
            a₄ ◁ (((wRU).hom ≫ pI ◁ (lunitInvTensor u (t ⊗ T)).hom) ▷ (a₄i ≫ Ew ≫ a₃)) ⊗≫
            a₄ ◁ ((tIR).inv ▷ ((L₂i ≫ a₅i) ≫ a₄i ≫ Ew ≫ a₃)) ⊗≫
            (aN).inv ▷ ((L₂i ≫ a₅i) ≫ a₄i ≫ Ew ≫ a₃) ⊗≫
            fP ◁ ((lunitInvNaturalityWeak (assoc u t T)).hom ▷ (a₅i ≫ a₄i ≫ Ew ≫ a₃)) ⊗≫
            fP ◁ (L₁i ◁ ((Pn).hom ▷ (Ew ≫ a₃))) ⊗≫ fP ◁ ((εE).hom ▷ a₃) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ (η₄).hom ▷ (Ew ≫ a₃) ⊗≫
            a₄ ◁ (((ηE₅).hom ≫ λiU ▷ (L₂i ≫ a₅i)) ▷ (a₄i ≫ Ew ≫ a₃)) ⊗≫
            a₄ ◁ ((tIR).inv ▷ ((L₂i ≫ a₅i) ≫ a₄i ≫ Ew ≫ a₃)) ⊗≫
            (aN).inv ▷ ((L₂i ≫ a₅i) ≫ a₄i ≫ Ew ≫ a₃) ⊗≫
            fP ◁ ((lunitInvNaturalityWeak (assoc u t T)).hom ▷ (a₅i ≫ a₄i ≫ Ew ≫ a₃)) ⊗≫
            fP ◁ (L₁i ◁ ((Pn).hom ▷ (Ew ≫ a₃))) ⊗≫ fP ◁ ((εE).hom ▷ a₃) ⊗≫ 𝟙 _ := by
          rw [lunitInvTensor_unit_eq']
      _ = 𝟙 _ ⊗≫ (η₄).hom ▷ (Ew ≫ a₃) ⊗≫
            a₄ ◁ (((ηE₅).hom ≫ λiU ▷ (L₂i ≫ a₅i)) ▷ (a₄i ≫ Ew ≫ a₃)) ⊗≫
            a₄ ◁ ((tIR).inv ▷ ((L₂i ≫ a₅i) ≫ a₄i ≫ Ew ≫ a₃)) ⊗≫
            (aN).inv ▷ ((L₂i ≫ a₅i) ≫ a₄i ≫ Ew ≫ a₃) ⊗≫
            fP ◁ (Ψ₁ ▷ a₃ ≫ (λ_ a₃).hom) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ (η₄).hom ▷ (Ew ≫ a₃) ⊗≫
            a₄ ◁ (((ηE₅).hom ≫ λiU ▷ (L₂i ≫ a₅i)) ▷ (a₄i ≫ Ew ≫ a₃)) ⊗≫
            a₄ ◁ ((tIR).inv ▷ ((L₂i ≫ a₅i) ≫ a₄i ≫ Ew ≫ a₃)) ⊗≫
            (aN).inv ▷ ((L₂i ≫ a₅i) ≫ a₄i ≫ Ew ≫ a₃) ⊗≫
            fP ◁ (𝟙 (((a₃ ≫ L₂i) ≫ (Gi ≫ Ew)) ≫ a₃) ⊗≫ (a₃ ≫ (L₂i ≫ Gi)) ◁ T₁ ⊗≫ a₃ ◁ (ε₃).hom ⊗≫ 𝟙 a₃) ⊗≫ 𝟙 _ := by
          rw [rhsTail_demate']
      _ = 𝟙 _ ⊗≫ (Qc ▷ ((A₁ ≫ (a₂ ≫ L₁)) ≫ a₃) ≫ ((fP ≫ a₃) ≫ ((L₂i ≫ a₅i) ≫ a₄i)) ◁ T₁) ⊗≫
            (fP ≫ a₃) ◁ (ε₃).hom ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ (𝟙 (((unitObj B ⊗ u) ⊗ t) ⊗ T) ◁ T₁ ≫ Qc ▷ E₃) ⊗≫ (fP ≫ a₃) ◁ (ε₃).hom ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫ T₁ ⊗≫ (η₃').hom ▷ E₃ ⊗≫ (T₂e ▷ (E₃i ≫ E₃) ≫ (fP ≫ a₃) ◁ (ε₃).hom) ⊗≫ 𝟙 _ := by
          simp only [compUnit₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
          bicategory
      _ = 𝟙 _ ⊗≫ T₁ ⊗≫ (η₃').hom ▷ E₃ ⊗≫ (E₃ ◁ (ε₃).hom ≫ T₂e ▷ 𝟙 _) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫ T₁ ⊗≫ ((η₃').hom ▷ E₃ ≫ (α_ _ _ _).hom ≫ E₃ ◁ (ε₃).hom) ⊗≫ T₂e ⊗≫ 𝟙 _ := by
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
              (tensorRightIso₁₂ (leftTwoUnitor u t) T).inv ▷ assoc u t T ⊗≫
              ((assocNat (lunit u) (𝟙 t) (𝟙 T)).hom ≫
                assoc (unitObj B ⊗ u) t T ◁ (tensorIdRight (lunit u) t T).hom)) ⊗≫
            a₄ ◁ (tIR).inv ⊗≫ (aN).inv ⊗≫ 𝟙 _ := by
          rw [ax]
      _ = 𝟙 _ ⊗≫ (A₁ ◁ a₂ ◁ (lunitNat (assoc u t T)).inv ≫ A₁ ◁ a₂ ◁ (lunitNat (assoc u t T)).hom) ⊗≫
            A₁ ◁ ((leftTwoUnitor (u ⊗ t) T).inv ▷ a₃) ⊗≫ (tensorRightIso₁₂ (leftTwoUnitor u t) T).inv ▷ a₃ ⊗≫
            ((aN).hom ≫ a₄ ◁ (tIR).hom ≫ a₄ ◁ (tIR).inv ≫ (aN).inv) ⊗≫ 𝟙 _ := by
          bicategory
      _ = _ := by
          rw [c1, c2]; bicategory
  calc _ = rightCancel (assocUnit u t T) (Φ[RHSc] ▷ a₃) := (rightCancel_whiskerRight _ _).symm
    _ = rightCancel (assocUnit u t T) (N₀ ▷ a₃) := by rw [key]
    _ = _ := rightCancel_whiskerRight _ _

/-- `Φ` is injective: its letters are isomorphisms, and whiskering with the equivalence 1-cells `(L_u ⊗ U_t) ⊗ U_T` (on the left) and
`(a_{I,u,t} ⊗ U_T) ⊙ a_{I,u⊗t,T} ⊙ L_{(u⊗t)⊗T}` (on the right) is injective. -/
private theorem phi_injective {θ₁ θ₂ : fM ⟶ Gw} (h : Φ[θ₁] = Φ[θ₂]) : θ₁ = θ₂ := by
  rw [cancel_epi, cancel_epi, cancel_epi, cancel_mono] at h
  have h₂ := congrArg (leftCancel (εF)) h
  rw [leftCancel_whiskerLeft, leftCancel_whiskerLeft, cancel_mono] at h₂
  have h₃ := congrArg (rightCancel (ηE)) h₂
  rw [rightCancel_whiskerRight, rightCancel_whiskerRight] at h₃
  exact h₃

end Final

end EFProof
/-- **(W2)** Stay's `λ` for `L•` against the pentagon (the weak twin of `SlotUnitForms/LunitTensor.lean`'s `lunitInvTensor_tensor u t T`):
`lunitInvTensor u t` in the strand `T` followed by `lunitInvTensor (u ⊗ t) T` equals `a_{u,t,T} ⊙ a•_{u,t,T}` inserted (`assocUnit`), the
naturality of `a•` at `(L•_u, U_t, U_T)` with the unit constraint `tensorIdRight`, `lunitInvTensor u (t ⊗ T)`, the naturality of `L•` at
`a_{u,t,T}` (`lunitInvNaturalityWeak`) and the pentagon `lunitPentCell u t T`. Both sides are 2-cells
`(L•_u ⊗ U_t) ⊗ U_T ⟹ L•_{(u⊗t)⊗T} ⊙ a•_{I,u⊗t,T} ⊙ (a•_{I,u,t} ⊗ U_T)`.
PROOF (natural language): `lunitInvTensor X Y` is the mate of Stay's 2-unitor `λ_{X,Y} : L_X ⊗ U_Y ≅ a_{I,X,Y} ⊙ L_{X⊗Y}` (`leftTwoUnitor`)
through the adjoint equivalence `lunitEquiv`; the axiom `MonoidalBicategoryWeak.unit_IYZW u t T` (Stay's (U1), the prism of `λ_{u,t⊗T}`,
`π_{I,u,t,T}`, `λ_{u⊗t,T}`, `λ_{u,t}`) is exactly this equation before mating. Mate both sides of `unit_IYZW` through `lunitEquiv` (the
counit of `L` at `(u ⊗ t) ⊗ T`, at `u ⊗ (t ⊗ T)`) and `assocEquiv` (the counits of `a` at `(I, u, t)`, `(I, u ⊗ t, T)`, `(I, u, t ⊗ T)`,
`(I ⊗ u, t, T)`): `λ` becomes `lunitInvTensor`, `π` becomes `lunitPentCell` (via `pentagonCell`, which is `π` mated through `assocEquiv`),
`assocNat (lunit u) (𝟙 t) (𝟙 T)` becomes `assocInvNat (lunitInv u) (𝟙 t) (𝟙 T)` with the same `tensorIdRight`, `lunitNat (assoc u t T)`
becomes `lunitInvNaturalityWeak (assoc u t T)`, `tensorRightIso₁₂ (leftTwoUnitor u t) T` becomes `⊗` applied to `(lunitInvTensor u t, 𝟙 (𝟙 T))`
with the tensorator `tensorRightComp`. In the quasistrict class this derivation is `lunitInvTensor_tensor_lhs_demate` (UnitMates),
`lunitInvTensor_tensor_rhs_demate` (LunitTensor.lean 377) and the cancellations in `lunitInvTensor_tensor` (LunitTensor.lean 520); over
`MonoidalBicategoryWeak` the same steps go through with the weak cells (`assocUnit`/`assocCounit` for the `a`-adjunction,
`lunitEquiv`'s unit and counit), the quasistrict normalisation fields being unused there. -/
theorem lunitInvTensor_tensor_weak (u t T : B) :
    (𝟙 _ ⊗≫ (tensorFun B).map₂ ((lunitInvTensor u t).hom ×ₘ 𝟙 (𝟙 T)) ⊗≫
        (tensorRightComp (lunitInv (u ⊗ t)) (assocInv (unitObj B) u t) T).inv ⊗≫
        (lunitInvTensor (u ⊗ t) T).hom ▷ (assocInv (unitObj B) u t ⊗ₘ 𝟙 T) ⊗≫ 𝟙 _ :
      (lunitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T ⟶
        lunitInv ((u ⊗ t) ⊗ T) ≫ assocInv (unitObj B) (u ⊗ t) T ≫ (assocInv (unitObj B) u t ⊗ₘ 𝟙 T)) =
      𝟙 _ ⊗≫ (assocUnit u t T).hom ▷ ((lunitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ⊗≫
        assoc u t T ◁ (assocInvNat (lunitInv u) (𝟙 t) (𝟙 T)).inv ⊗≫
        assoc u t T ◁ ((tensorIdRight (lunitInv u) t T).hom ▷ assocInv (unitObj B ⊗ u) t T) ⊗≫
        assoc u t T ◁ ((lunitInvTensor u (t ⊗ T)).hom ▷ assocInv (unitObj B ⊗ u) t T) ⊗≫
        (lunitInvNaturalityWeak (assoc u t T)).hom ▷ (assocInv (unitObj B) u (t ⊗ T) ≫ assocInv (unitObj B ⊗ u) t T) ⊗≫
        lunitInv ((u ⊗ t) ⊗ T) ◁ (lunitPentCell u t T).hom ⊗≫ 𝟙 _ := by
  exact phi_injective u t T ((lhs_demate u t T).trans (rhs_demate u t T).symm)

end Cattrace.MonoidalBicategory
