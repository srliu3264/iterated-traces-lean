import Cattrace.Bicategory.Monoidal.SlotUnitForms.StageSquares
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Unnest
import Cattrace.Bicategory.Monoidal.SlotUnitForms.ZsOpenLift
import Cattrace.Bicategory.Monoidal.SlotGenericCells
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpNaturality
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkCrossAboveNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UpperOpenRegroup
import Cattrace.Bicategory.Monoidal.SlotUnitForms.TlCompPaste

/-!
# The slot bricks at the closed slot, part `StageAcrossTools`: the generic cells of a slot stage square across a crossing

A part module of `Cattrace.Bicategory.Monoidal.SlotUnitForms` (G2, 2026-10-26): the generic lemmas of the side-B stage
square `g1eBStg15` of `lem_3_fold_twisting_gamma1_eq_slot` (the closed slot `T*_A ⊗ U` carried across the crossing of the
strand `A` by `slotAcrossCrossW` and opened by `upperTriangleOpen` on both sides, against the walk bricks `srcAcrossWR` and
`sinkAcrossCrossAbove`), stated for an arbitrary slot content, letter, template or pseudofunctor so that the body of the
square only instantiates them.

* The modification axiom in its inverse square form: `IsModif.of_inv_square`, `IsModif.inv_square`.
* The box `f` opened inside the slot against the first and last letters of a crossing word (`slotBoxUpper_tri`,
  `slotBoxUpper_front₀`, `slotBoxUpper_tri'`, `slotBoxUpper_back₁`); the five letter squares of `slotAcrossCrossW`
  (`sacwF₁`, `sacwL₄`, `sacwB₅`, `sacwF₀`, `sacwF₀_box`, `sacwF₁_eq_tlComp₂₂`, `sacw_assocNat_tensorIdRight`,
  `slotAcrossCrossW_eq_compNat₅`, `sacwB₅_box`, `slotAcrossCrossW_box_eq`); the box in the slot as a modification from the
  slot square to the transport of the box along the crossing template (`crossTemplate`, `slotAcrossCrossW_box_isModif`).
* The naturality of `Word.transport` in the hole letter and its compatibility with composition, as modifications
  (`IsModif.of_transport_natural`, `IsModif.of_transport_comp`).
* `compNat` bookkeeping (`tlComp₂₂_front_merge`, `compNat_conj_src`, `compNat_idle_right`) and the pasting of two opened
  bricks against the pasting of two half-transports (`paste_dict`).
* `Obj.homMap` and `Obj.homComp` on the templates `hole ⊗ R`, `W ⊗ t`, `hole ⊗ (X ⊗ Y)` (`homComp_hole_rest`,
  `homComp_strand`, `homMap_hole_pair`, `homCompPair`, `homComp_hole_pair_hom`), the split against the unit constraint
  `tensorIdRight` (`homCompPair_tensorIdRight`), and the unnesting of two splits through a pseudofunctor (`pf_unnest_T`,
  `pf_unnest_S`).
* Two interchanges past an inverse associator (`whisker_exchange_assocInv_left`, `whisker_exchange_assocInv_right`) and
  two re-associations (`assoc_T8`, `assoc_S7`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option maxHeartbeats 1000000

section InvSquare

/-- From the square form `θ' ▷ y ≫ n'.inv = n.inv ≫ x ◁ θ` to the modification axiom. -/
theorem IsModif.of_inv_square {C : Type*} [Bicategory C] {P Q R S : C} {x : P ⟶ Q} {s s' : Q ⟶ R} {t t' : P ⟶ S}
    {y : S ⟶ R} {n : x ≫ s ≅ t ≫ y} {n' : x ≫ s' ≅ t' ≫ y} {θ : s ⟶ s'} {θ' : t ⟶ t'}
    (h : θ' ▷ y ≫ n'.inv = n.inv ≫ x ◁ θ) : IsModif n n' θ θ' := by
  unfold IsModif
  rw [← cancel_epi n.inv, ← Category.assoc, ← h, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Iso.inv_hom_id_assoc]

/-- The modification axiom in the square form `θ' ▷ y ≫ n'.inv = n.inv ≫ x ◁ θ`. -/
theorem IsModif.inv_square {C : Type*} [Bicategory C] {P Q R S : C} {x : P ⟶ Q} {s s' : Q ⟶ R} {t t' : P ⟶ S}
    {y : S ⟶ R} {n : x ≫ s ≅ t ≫ y} {n' : x ≫ s' ≅ t' ≫ y} {θ : s ⟶ s'} {θ' : t ⟶ t'}
    (h : IsModif n n' θ θ') : θ' ▷ y ≫ n'.inv = n.inv ≫ x ◁ θ := by
  have e := h.eq
  rw [← cancel_epi n.hom, ← Category.assoc, ← e, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Iso.hom_inv_id_assoc]
end InvSquare

section Front

variable {y₁ y₂ : B}

/-- The triangle `ε ▷ a• = a• ◁ η⁻¹` of the adjoint equivalence `a` (its right triangle identity). -/
theorem slotBoxUpper_tri (y₁ y₂ R : B) :
    (assocCounit y₁ y₂ R).hom ▷ assocInv y₁ y₂ R =
      (α_ _ _ _).hom ≫ assocInv y₁ y₂ R ◁ (assocUnit y₁ y₂ R).inv ≫ (ρ_ _).hom ≫ (λ_ _).inv := by
  have T : assocInv y₁ y₂ R ◁ (assocUnit y₁ y₂ R).hom ⊗≫ (assocCounit y₁ y₂ R).hom ▷ assocInv y₁ y₂ R =
      (ρ_ (assocInv y₁ y₂ R)).hom ≫ (λ_ (assocInv y₁ y₂ R)).inv :=
    ((assocEquiv B).app (y₁, y₂, R)).right_triangle_hom
  rw [← T]
  simp only [bicategoricalComp, whiskerLeft_inv_hom_assoc]
  bicategory

/-- **FRONT (inner)**: `slotBoxUpper` followed by the naturality of `a•` at the box is the cancellation of
`a ⊙ a•` after the slot content. -/
theorem slotBoxUpper_front₀ (f : y₂ ⟶ y₂) (R : B) :
    (slotBoxUpper f R).hom ▷ assocInv y₁ y₂ R ≫ (assocInvNat (𝟙 y₁) f (𝟙 R)).hom =
      (α_ _ _ _).hom ≫ assocInv y₁ y₂ R ◁ ((α_ _ _ _).hom ≫ ((𝟙 y₁ ⊗ₘ f) ⊗ₘ 𝟙 R) ◁ (assocUnit y₁ y₂ R).inv ≫ (ρ_ _).hom) := by
  have ex : (𝟙 y₁ ⊗ₘ (f ⊗ₘ 𝟙 R)) ◁ (assocInv y₁ y₂ R ◁ (assocUnit y₁ y₂ R).inv) ⊗≫ (assocInvNat (𝟙 y₁) f (𝟙 R)).hom =
      𝟙 _ ⊗≫ (assocInvNat (𝟙 y₁) f (𝟙 R)).hom ▷ (assoc y₁ y₂ R ≫ assocInv y₁ y₂ R) ⊗≫
        (assocInv y₁ y₂ R ≫ ((𝟙 y₁ ⊗ₘ f) ⊗ₘ 𝟙 R)) ◁ (assocUnit y₁ y₂ R).inv ⊗≫ 𝟙 _ := by
    have w := whisker_exchange (assocInvNat (𝟙 y₁) f (𝟙 R)).hom (assocUnit y₁ y₂ R).inv
    calc _ = 𝟙 _ ⊗≫ (((𝟙 y₁ ⊗ₘ (f ⊗ₘ 𝟙 R)) ≫ assocInv y₁ y₂ R) ◁ (assocUnit y₁ y₂ R).inv ≫
          (assocInvNat (𝟙 y₁) f (𝟙 R)).hom ▷ 𝟙 _) ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [w]; bicategory
  calc _ = 𝟙 _ ⊗≫ (assocInvNat (𝟙 y₁) f (𝟙 R)).inv ▷ (assoc y₁ y₂ R ≫ assocInv y₁ y₂ R) ⊗≫
          (𝟙 y₁ ⊗ₘ (f ⊗ₘ 𝟙 R)) ◁ ((assocCounit y₁ y₂ R).hom ▷ assocInv y₁ y₂ R) ⊗≫
          (assocInvNat (𝟙 y₁) f (𝟙 R)).hom := by
        simp only [slotBoxUpper, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
          whiskerRightIso_hom, BicategoricalCoherence.whiskerRight_iso,
          BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
          BicategoricalCoherence.right_iso,
          Category.id_comp, Category.comp_id, Category.assoc, 
          comp_whiskerRight]
        bicategory
    _ = 𝟙 _ ⊗≫ (assocInvNat (𝟙 y₁) f (𝟙 R)).inv ▷ (assoc y₁ y₂ R ≫ assocInv y₁ y₂ R) ⊗≫
          ((𝟙 y₁ ⊗ₘ (f ⊗ₘ 𝟙 R)) ◁ (assocInv y₁ y₂ R ◁ (assocUnit y₁ y₂ R).inv) ⊗≫
            (assocInvNat (𝟙 y₁) f (𝟙 R)).hom) := by
        rw [slotBoxUpper_tri]; bicategory
    _ = 𝟙 _ ⊗≫ ((assocInvNat (𝟙 y₁) f (𝟙 R)).inv ▷ (assoc y₁ y₂ R ≫ assocInv y₁ y₂ R) ≫
          (assocInvNat (𝟙 y₁) f (𝟙 R)).hom ▷ (assoc y₁ y₂ R ≫ assocInv y₁ y₂ R)) ⊗≫
          (assocInv y₁ y₂ R ≫ ((𝟙 y₁ ⊗ₘ f) ⊗ₘ 𝟙 R)) ◁ (assocUnit y₁ y₂ R).inv ⊗≫ 𝟙 _ := by
        rw [ex]; bicategory
    _ = _ := by rw [inv_hom_whiskerRight]; bicategory

/-- The other triangle `η ▷ a = a ◁ ε⁻¹` of the adjoint equivalence `a` (its left triangle identity). -/
theorem slotBoxUpper_tri' (y₁ y₂ R : B) :
    (assocUnit y₁ y₂ R).hom ▷ assoc y₁ y₂ R =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ assoc y₁ y₂ R ◁ (assocCounit y₁ y₂ R).inv ≫ (α_ _ _ _).inv := by
  have T : (assocUnit y₁ y₂ R).hom ▷ assoc y₁ y₂ R ⊗≫ assoc y₁ y₂ R ◁ (assocCounit y₁ y₂ R).hom =
      (λ_ (assoc y₁ y₂ R)).hom ≫ (ρ_ (assoc y₁ y₂ R)).inv :=
    ((assocEquiv B).app (y₁, y₂, R)).left_triangle_hom
  rw [← Category.assoc, ← T]
  simp only [bicategoricalComp, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, id_whiskerRight,
    Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id, Category.comp_id]

/-- **BACK (inner)**: the naturality of `a` at the box followed by the inverse of `slotBoxUpper` is the insertion of
`a ⊙ a•` before the slot content (the unit of `a`). -/
theorem slotBoxUpper_back₁ (f : y₂ ⟶ y₂) (R : B) :
    (assocNat (𝟙 y₁) f (𝟙 R)).hom ≫ assoc y₁ y₂ R ◁ (slotBoxUpper f R).inv =
      (λ_ _).inv ▷ assoc y₁ y₂ R ≫ ((assocUnit y₁ y₂ R).hom ▷ ((𝟙 y₁ ⊗ₘ f) ⊗ₘ 𝟙 R)) ▷ assoc y₁ y₂ R ≫
        (α_ _ _ _).hom ≫ (α_ _ _ _).hom := by
  have hU := (assocUnit_isModif (𝟙 y₁) f (𝟙 R)).eq
  simp only [compNat_hom, idNat_hom, Category.assoc] at hU
  have hη : (assocUnit y₁ y₂ R).hom ▷ ((𝟙 y₁ ⊗ₘ f) ⊗ₘ 𝟙 R) =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ ((𝟙 y₁ ⊗ₘ f) ⊗ₘ 𝟙 R) ◁ (assocUnit y₁ y₂ R).hom ≫ (α_ _ _ _).inv ≫
        (assocNat (𝟙 y₁) f (𝟙 R)).hom ▷ assocInv y₁ y₂ R ≫ (α_ _ _ _).hom ≫
        assoc y₁ y₂ R ◁ (assocInvNat (𝟙 y₁) f (𝟙 R)).hom ≫ (α_ _ _ _).inv := by
    calc _ = (λ_ _).hom ≫ (ρ_ _).inv ≫ ((ρ_ _).hom ≫ (λ_ _).inv ≫ (assocUnit y₁ y₂ R).hom ▷ ((𝟙 y₁ ⊗ₘ f) ⊗ₘ 𝟙 R)) := by
          simp only [Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
      _ = _ := by rw [← hU]
  have ex : ((𝟙 y₁ ⊗ₘ f) ⊗ₘ 𝟙 R) ◁ ((assocUnit y₁ y₂ R).hom ▷ assoc y₁ y₂ R) ⊗≫
        (assocNat (𝟙 y₁) f (𝟙 R)).hom ▷ (assocInv y₁ y₂ R ≫ assoc y₁ y₂ R) =
      𝟙 _ ⊗≫ (assocNat (𝟙 y₁) f (𝟙 R)).hom ⊗≫
        assoc y₁ y₂ R ◁ ((𝟙 y₁ ⊗ₘ (f ⊗ₘ 𝟙 R)) ◁ (assocCounit y₁ y₂ R).inv) ⊗≫ 𝟙 _ := by
    have w := whisker_exchange (assocNat (𝟙 y₁) f (𝟙 R)).hom (assocCounit y₁ y₂ R).inv
    rw [slotBoxUpper_tri']
    calc _ = 𝟙 _ ⊗≫ ((((𝟙 y₁ ⊗ₘ f) ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) ◁ (assocCounit y₁ y₂ R).inv ≫
          (assocNat (𝟙 y₁) f (𝟙 R)).hom ▷ (assocInv y₁ y₂ R ≫ assoc y₁ y₂ R)) ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [w]; bicategory
  calc _ = 𝟙 _ ⊗≫ (assocNat (𝟙 y₁) f (𝟙 R)).hom ⊗≫
        assoc y₁ y₂ R ◁ ((𝟙 y₁ ⊗ₘ (f ⊗ₘ 𝟙 R)) ◁ (assocCounit y₁ y₂ R).inv) ⊗≫
        assoc y₁ y₂ R ◁ ((assocInvNat (𝟙 y₁) f (𝟙 R)).hom ▷ assoc y₁ y₂ R) ⊗≫ 𝟙 _ := by
        simp only [slotBoxUpper, bicategoricalIsoComp, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_inv,
          whiskerRightIso_inv, BicategoricalCoherence.whiskerRight_iso,
          BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
          BicategoricalCoherence.right_iso,
          Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp]
        bicategory
    _ = 𝟙 _ ⊗≫ (((𝟙 y₁ ⊗ₘ f) ⊗ₘ 𝟙 R) ◁ ((assocUnit y₁ y₂ R).hom ▷ assoc y₁ y₂ R) ⊗≫
          (assocNat (𝟙 y₁) f (𝟙 R)).hom ▷ (assocInv y₁ y₂ R ≫ assoc y₁ y₂ R)) ⊗≫
        assoc y₁ y₂ R ◁ ((assocInvNat (𝟙 y₁) f (𝟙 R)).hom ▷ assoc y₁ y₂ R) ⊗≫ 𝟙 _ := by
        rw [ex]; bicategory
    _ = _ := by rw [hη]; bicategory

end Front

section SlotChain

variable {y₁ y₂ : B} (z : B) (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (T : B)

/-- The front square of `slotAcrossCrossW`: the slot letter under `U_z` meets the first letter `U_z ⊗ a•` of the crossing;
the slot letter splits (`tensorLeftComp₃`) and `(U_z ⊗ a) ⊙ (U_z ⊗ a•)` cancels (`whiskerLeftEquivUnit` of the unit of `a`). -/
noncomputable def sacwF₁ :
    (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)) ≫ (𝟙 z ⊗ₘ assocInv y₁ y₂ T) ≅
      (𝟙 z ⊗ₘ assocInv y₁ y₂ T) ≫ (𝟙 z ⊗ₘ (Z ⊗ₘ 𝟙 T)) :=
  whiskerRightIso (tensorLeftComp₃ z (assocInv y₁ y₂ T) (Z ⊗ₘ 𝟙 T) (assoc y₁ y₂ T)).symm (𝟙 z ⊗ₘ assocInv y₁ y₂ T) ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 z ⊗ₘ assocInv y₁ y₂ T) (α_ _ _ _) ≪≫
    whiskerLeftIso (𝟙 z ⊗ₘ assocInv y₁ y₂ T)
      (whiskerLeftIso (𝟙 z ⊗ₘ (Z ⊗ₘ 𝟙 T)) (whiskerLeftEquivUnit z (assocUnit y₁ y₂ T)).symm) ≪≫
    whiskerLeftIso (𝟙 z ⊗ₘ assocInv y₁ y₂ T) (ρ_ _)

/-- The fourth square of `slotAcrossCrossW`: `a_{(Z, U_z, U_T)}` with the unit constraint `Z ⊗ (U ⊗ U) ≅ Z ⊗ U`. -/
noncomputable def sacwL₄ :
    ((Z ⊗ₘ 𝟙 z) ⊗ₘ 𝟙 T) ≫ assoc (y₁ ⊗ y₂) z T ≅ assoc (y₁ ⊗ y₂) z T ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) :=
  assocNat Z (𝟙 z) (𝟙 T) ≪≫ whiskerLeftIso (assoc (y₁ ⊗ y₂) z T) (tensorIdRight Z z T)

/-- The back square of `slotAcrossCrossW`: the pair `a ⊙ a•` inserted by the unit of `a` before the slot content. -/
noncomputable def sacwB₅ :
    (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T) ≅
      assoc y₁ y₂ (z ⊗ T) ≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) :=
  whiskerRightIso ((λ_ _).symm ≪≫ whiskerRightIso (assocUnit y₁ y₂ (z ⊗ T)) (Z ⊗ₘ 𝟙 (z ⊗ T))) (assoc y₁ y₂ (z ⊗ T)) ≪≫
    α_ _ _ _ ≪≫ α_ _ _ _

/-- The front square at the inner level: the slot letter meets `a•`, `a ⊙ a•` cancels by the unit of `a`. -/
noncomputable def sacwF₀ :
    (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ≫ assocInv y₁ y₂ T ≅ assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) :=
  α_ _ _ _ ≪≫ whiskerLeftIso (assocInv y₁ y₂ T)
    (α_ _ _ _ ≪≫ whiskerLeftIso (Z ⊗ₘ 𝟙 T) (assocUnit y₁ y₂ T).symm ≪≫ ρ_ _)

/-- **FRONT, inner, as isos**: for a box content `U_{y₁} ⊗ f` the front square is `slotBoxUpper` followed by the
naturality of `a•` at the box (`slotBoxUpper_front₀`). -/
theorem sacwF₀_box (f : y₂ ⟶ y₂) :
    sacwF₀ (𝟙 y₁ ⊗ₘ f) T = whiskerRightIso (slotBoxUpper f T) (assocInv y₁ y₂ T) ≪≫ assocInvNat (𝟙 y₁) f (𝟙 T) := by
  ext
  simp only [sacwF₀, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  exact (slotBoxUpper_front₀ f T).symm

/-- **The front square is the lift of the inner front square through `U_z ⊗ −`** (tensorator coherence). -/
theorem sacwF₁_eq_tlComp₂₂ : sacwF₁ z Z T = tlComp₂₂ z (sacwF₀ Z T) := by
  ext
  simp only [sacwF₁, sacwF₀, tlComp₂₂, tlWhisk, tensorLeftComp₃, whiskerLeftEquivUnit, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, 
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [map₂_id_prod_comp, map₂_id_prod_associator_hom, map₂_id_prod_comp, map₂_id_prod_comp,
    map₂_id_prod_whiskerLeft, map₂_id_prod_whiskerLeft, map₂_id_prod_whiskerLeft, map₂_id_prod_associator_hom,
    map₂_id_prod_whiskerLeft, map₂_id_prod_rightUnitor_hom]
  simp only [tensorIdIso, Category.assoc, whiskerLeft_comp, Iso.hom_inv_id_assoc,
    whiskerLeft_hom_inv_assoc, Iso.hom_inv_id, Category.comp_id]
  bicategory

/-- Probe: the naturality of `a_{(U, f, −)}` along the unit constraint `U ⊗ U ≅ U` (`naturality_naturality`). -/
theorem sacw_assocNat_tensorIdRight {y₂' : B} (f : y₂ ⟶ y₂') :
    (tensorIdRight (𝟙 y₁ ⊗ₘ f) z T).hom ▷ assoc y₁ y₂' (z ⊗ T) ≫ (assocNat (𝟙 y₁) f (𝟙 (z ⊗ T))).hom =
      (assocNat (𝟙 y₁) f (𝟙 z ⊗ₘ 𝟙 T)).hom ≫ assoc y₁ y₂ (z ⊗ T) ◁ (tlWhisk y₁ (tensorIdRight f z T)).hom := by
  let κ : (𝟙 z ⊗ₘ 𝟙 T) ⟶ 𝟙 (z ⊗ T) := ((tensorFun B).mapId (z, T)).hom
  let ψ : ((𝟙 y₁ ×ₘ (f ×ₘ (𝟙 z ⊗ₘ 𝟙 T)) : (y₁, y₂, z ⊗ T) ⟶ (y₁, y₂', z ⊗ T))) ⟶ (𝟙 y₁ ×ₘ (f ×ₘ 𝟙 (z ⊗ T))) :=
    ⟨𝟙 (𝟙 y₁), 𝟙 f, κ⟩
  have h := (assocEquiv B).hom.naturality_naturality (a := (y₁, y₂, z ⊗ T)) (b := (y₁, y₂', z ⊗ T))
    (f := 𝟙 y₁ ×ₘ (f ×ₘ (𝟙 z ⊗ₘ 𝟙 T))) (g := 𝟙 y₁ ×ₘ (f ×ₘ 𝟙 (z ⊗ T))) ψ
  have e₁ : (assocSource B (tensorFun B)).map₂ ψ = (tensorIdRight (𝟙 y₁ ⊗ₘ f) z T).hom := by
    have e₀ : (tensorFun B).map₂ (a := (y₁, y₂)) (b := (y₁, y₂')) (f := (𝟙 y₁, f)) (g := (𝟙 y₁, f)) (𝟙 (𝟙 y₁), 𝟙 f) =
        𝟙 (𝟙 y₁ ⊗ₘ f) := (tensorFun B).map₂_id _
    exact congrArg (fun θ : (𝟙 y₁ ⊗ₘ f) ⟶ (𝟙 y₁ ⊗ₘ f) => (tensorFun B).map₂ (a := (y₁ ⊗ y₂, z ⊗ T))
      (b := (y₁ ⊗ y₂', z ⊗ T)) (f := (𝟙 y₁ ⊗ₘ f, 𝟙 z ⊗ₘ 𝟙 T)) (g := (𝟙 y₁ ⊗ₘ f, 𝟙 (z ⊗ T))) (θ, κ)) e₀
  have e₂ : (assocTarget B (tensorFun B)).map₂ ψ = (tlWhisk y₁ (tensorIdRight f z T)).hom := rfl
  rw [e₁, e₂] at h
  exact h


/-- **`slotAcrossCrossW` as the pasting of its five letter-squares.** -/
theorem slotAcrossCrossW_eq_compNat₅ :
    slotAcrossCrossW z Z T =
      compNat (compNat (compNat (sacwF₁ z Z T) (assocInvNat (𝟙 z) Z (𝟙 T))) (whiskerNatRight (braidNat (𝟙 z) Z) (𝟙 T)))
        (compNat (sacwL₄ z Z T) (sacwB₅ z Z T)) := by
  ext
  simp only [slotAcrossCrossW, sacwF₁, sacwL₄, sacwB₅, compNat_hom, bicategoricalIsoComp, whiskerNatRight_id_hom,
    tensorRightIso₁₁, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, 
    Category.comp_id,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- **BACK, as isos**: `a_{(U,f,U⊗U)}` followed by the unit constraint and the inverse of `slotBoxUpper` is the unit
constraint on the slot content followed by the back square (`sacw_assocNat_tensorIdRight`, `slotBoxUpper_back₁`). -/
theorem sacwB₅_box (f : y₂ ⟶ y₂) :
    assocNat (𝟙 y₁) f (𝟙 z ⊗ₘ 𝟙 T) ≪≫
        whiskerLeftIso (assoc y₁ y₂ (z ⊗ T)) (tlWhisk y₁ (tensorIdRight f z T) ≪≫ (slotBoxUpper f (z ⊗ T)).symm) =
      whiskerRightIso (tensorIdRight (𝟙 y₁ ⊗ₘ f) z T) (assoc y₁ y₂ (z ⊗ T)) ≪≫ sacwB₅ z (𝟙 y₁ ⊗ₘ f) T := by
  ext
  simp only [sacwB₅, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  rw [← Category.assoc, ← sacw_assocNat_tensorIdRight z T f, Category.assoc, slotBoxUpper_back₁]

/-- **Step 2 as isos**: for a box content `U_{y₁} ⊗ f`, `slotAcrossCrossW` is the transport of `f` along the crossing
(the five-letter `compNat` chain, with the unit constraint on the box after) conjugated by `slotBoxUpper` at both ends. -/
theorem slotAcrossCrossW_box_eq (f : y₂ ⟶ y₂) :
    slotAcrossCrossW z (𝟙 y₁ ⊗ₘ f) T =
      whiskerRightIso (tlWhisk z (slotBoxUpper f T))
          ((((𝟙 z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv z (y₁ ⊗ y₂) T) ≫ (braid z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T)) ≫
            (assoc (y₁ ⊗ y₂) z T ≫ assoc y₁ y₂ (z ⊗ T))) ≪≫
        compNat (compNat (compNat (whiskerNatLeft (𝟙 z) (assocInvNat (𝟙 y₁) f (𝟙 T)))
              (assocInvNat (𝟙 z) (𝟙 y₁ ⊗ₘ f) (𝟙 T))) (whiskerNatRight (braidNat (𝟙 z) (𝟙 y₁ ⊗ₘ f)) (𝟙 T)))
          (compNat (assocNat (𝟙 y₁ ⊗ₘ f) (𝟙 z) (𝟙 T)) (assocNat (𝟙 y₁) f (𝟙 z ⊗ₘ 𝟙 T))) ≪≫
        whiskerLeftIso ((((𝟙 z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv z (y₁ ⊗ y₂) T) ≫ (braid z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T)) ≫
            (assoc (y₁ ⊗ y₂) z T ≫ assoc y₁ y₂ (z ⊗ T)))
          (tlWhisk y₁ (tensorIdRight f z T) ≪≫ (slotBoxUpper f (z ⊗ T)).symm) := by
  rw [← Iso.trans_assoc, ← compNat_conj_first, ← compNat_conj_first, ← compNat_conj_first, ← compNat_conj_last,
    ← compNat_conj_last,
    sacwB₅_box, ← compNat_conj_middle, whiskerNatLeft_id_eq, ← tlComp₂₂_whiskerRight, ← sacwF₀_box,
    ← sacwF₁_eq_tlComp₂₂, slotAcrossCrossW_eq_compNat₅]
  rfl

/-- The crossing template `⟦z ▷ (y₁ ∘)⟧` with the hole on the second strand of the pair, rest `T`, in the bracketing of
the generated words. -/
abbrev crossTemplate (z y₁ T : B) :
    Word (Obj.tensor (Obj.atom (some z)) (Obj.tensor (Obj.atom (some y₁)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some T)))))
      (Obj.tensor (Obj.atom (some y₁)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some z)) (Obj.atom (some T))))) :=
  Word.comp (Word.comp (Word.comp
      (Word.whiskerL (Obj.atom (some z)) (Word.assocInv (Obj.atom (some y₁)) (Obj.atom none) (Obj.atom (some T))))
      (Word.assocInv (Obj.atom (some z)) (Obj.tensor (Obj.atom (some y₁)) (Obj.atom none)) (Obj.atom (some T))))
      (Word.whiskerR (Word.braid (Obj.atom (some z)) (Obj.tensor (Obj.atom (some y₁)) (Obj.atom none))) (Obj.atom (some T))))
    (Word.comp (Word.assoc (Obj.tensor (Obj.atom (some y₁)) (Obj.atom none)) (Obj.atom (some z)) (Obj.atom (some T)))
      (Word.assoc (Obj.atom (some y₁)) (Obj.atom none) (Obj.tensor (Obj.atom (some z)) (Obj.atom (some T)))))

/-- **Step 2 as a modification**: for a box content `U_{y₁} ⊗ f`, `slotBoxUpper` (with the unit constraint on the box
after the crossing) is a modification from the slot square to the transport of `f` along the crossing. -/
theorem slotAcrossCrossW_box_isModif (f : y₂ ⟶ y₂) :
    IsModif (slotAcrossCrossW z (𝟙 y₁ ⊗ₘ f) T).symm (Word.transport f (crossTemplate z y₁ T)).symm
      ((slotBoxUpper f (z ⊗ T)).hom ≫ (tlWhisk y₁ (tensorIdRight f z T)).inv) (tlWhisk z (slotBoxUpper f T)).hom := by
  refine IsModif.of_conj_eq (tlWhisk y₁ (tensorIdRight f z T) ≪≫ (slotBoxUpper f (z ⊗ T)).symm)
    (tlWhisk z (slotBoxUpper f T)).symm ?_
  rw [slotAcrossCrossW_box_eq]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.assoc]
  rfl

end SlotChain

section TransportModif

/-- The naturality of the transport in the hole 1-cell, as a modification (`Word.transport_natural`). -/
theorem IsModif.of_transport_natural {X X' : B} {f f' : X ⟶ X'} (α : f ⟶ f') {s t : Obj (Option B)} (w : Word s t) :
    IsModif (Word.transport f w).symm (Word.transport f' w).symm (Obj.homMap α t) (Obj.homMap α s) :=
  IsModif.of_inv_square (by simpa only [Iso.symm_inv] using Word.transport_natural α w)

/-- The transport along a composite is the pasting of the two transports, as a modification
(`Word.transport_comp`). -/
theorem IsModif.of_transport_comp {X X' X'' : B} (f : X ⟶ X') (g : X' ⟶ X'') {s t : Obj (Option B)} (w : Word s t) :
    IsModif (Word.transport (f ≫ g) w).symm (squarePaste (Word.transport f w) (Word.transport g w)).symm
      (Obj.homComp f g t).hom (Obj.homComp f g s).hom := by
  refine IsModif.of_conj_eq (Obj.homComp f g t).symm (Obj.homComp f g s).symm ?_
  rw [Word.transport_comp f g w]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]

end TransportModif

section CompNatTools


/-- `tlComp₂₂` of a square whose source composite is merged at the front (`a ⊙ (r ⊙ b) ≅ (a ⊙ r) ⊙ b`, then `v : a ⊙ r ≅ c`
on the first two letters): the tensorator splits the second letter, and `tlComp₂₁ W v` merges the first two. -/
theorem tlComp₂₂_front_merge (W : B) {P Q R S : B} {a : P ⟶ Q} {r : Q ⟶ R} {b : R ⟶ S} {c : P ⟶ R} (v : a ≫ r ≅ c) :
    tlComp₂₂ W ((α_ a r b).symm ≪≫ whiskerRightIso v b) =
      whiskerLeftIso (𝟙 W ⊗ₘ a) (tensorLeftComp W r b).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (tlComp₂₁ W v) (𝟙 W ⊗ₘ b) := by
  ext
  simp only [tlComp₂₂, tlComp₂₁, tlWhisk, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [map₂_id_prod_comp, map₂_id_prod_associator_inv, map₂_id_prod_whiskerRight]
  simp only [Category.comp_id,
    Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
  bicategory

/-- `compNat` with the first square conjugated by an isomorphism of its source composite. -/
theorem compNat_conj_src {C : Type*} [Bicategory C] {P Q Q' R S T U : C} {x : P ⟶ Q} {x' : P ⟶ Q'} {s₁ : Q ⟶ R}
    {s₁' : Q' ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T} {y₁ : T ⟶ R} {t₂ : T ⟶ U} {y : U ⟶ S}
    (φ : x ≫ s₁ ≅ x' ≫ s₁') (n : x' ≫ s₁' ≅ t₁ ≫ y₁) (m : y₁ ≫ s₂ ≅ t₂ ≫ y) :
    compNat (φ ≪≫ n) m = ((α_ x s₁ s₂).symm ≪≫ whiskerRightIso φ s₂ ≪≫ α_ x' s₁' s₂) ≪≫ compNat n m := by
  ext
  simp only [compNat_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, comp_whiskerRight, Category.assoc,
    Iso.hom_inv_id_assoc]

/-- `compNat` whose second square carries an idle letter `r` on its horizontal: the idle letter comes out as a whiskering
of the whole pasting. -/
theorem compNat_idle_right {C : Type*} [Bicategory C] {P Q R S S' T U : C} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S}
    {t₁ : P ⟶ T} {y₁ : T ⟶ R} {t₂ : T ⟶ U} {y : U ⟶ S} (n : x ≫ s₁ ≅ t₁ ≫ y₁) (m : y₁ ≫ s₂ ≅ t₂ ≫ y) (r : S ⟶ S') :
    compNat n ((α_ y₁ s₂ r).symm ≪≫ whiskerRightIso m r ≪≫ α_ t₂ y r) =
      whiskerLeftIso x (α_ s₁ s₂ r).symm ≪≫ (α_ x (s₁ ≫ s₂) r).symm ≪≫ whiskerRightIso (compNat n m) r ≪≫
        α_ (t₁ ≫ t₂) y r := by
  ext
  simp only [compNat_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, comp_whiskerRight,
    whiskerLeft_comp, Category.assoc]
  bicategory

end CompNatTools

section PasteGeneric

variable {C : Type*} [Bicategory C]

/-- **The pasting of the two opened bricks against the pasting of the two half-transports** (generic in the letters):
the source brick is the transport of the first half conjugated by the regrouping `φ` and the regrouping `χ` behind, with
the idle regrouping `reg'`; the sink brick is the transport of the second half conjugated by `Φ` in front and `bk` behind,
with the merge `un⁻¹` of the regroupings into the crossing. Two `whisker_exchange`s and three cancellations. -/
theorem paste_dict {O₁ O₂ O₃ O₄ O₅ O₆ : C} {EL : O₁ ⟶ O₂} {regA : O₂ ⟶ O₃} {BLX : O₁ ⟶ O₃} {BLC : O₃ ⟶ O₁}
    {CL : O₂ ⟶ O₁} {X : O₁ ⟶ O₄} {Xa : O₃ ⟶ O₅} {BLC' : O₅ ⟶ O₄} {BLX' : O₄ ⟶ O₅} {reg' : O₅ ⟶ O₆} {CL' : O₆ ⟶ O₄}
    {EL' : O₄ ⟶ O₆} {X₁ : O₂ ⟶ O₆}
    (φ : EL ≫ regA ≅ BLX) (Φ : CL ≅ regA ≫ BLC) (T₇ : BLC ≫ X ≅ Xa ≫ BLC') (T₂ : BLX ≫ Xa ≅ X ≫ BLX')
    (bk : BLC' ≅ reg' ≫ CL') (χ : BLX' ≫ reg' ≅ EL') (un : X₁ ≅ regA ≫ (Xa ≫ reg')) :
    (φ.inv ▷ BLC ≫ (α_ _ _ _).hom ≫ EL ◁ Φ.inv) ▷ X ≫
        (squarePaste
          (whiskerLeftIso EL un ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso φ _ ≪≫ (α_ _ _ _).symm ≪≫
            whiskerRightIso T₂ reg' ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso X χ)
          (whiskerRightIso Φ X ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso regA T₇ ≪≫ whiskerLeftIso regA (whiskerLeftIso Xa bk) ≪≫
            whiskerLeftIso regA (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso un.symm CL')).hom =
      (squarePaste T₂ T₇).hom ≫ X ◁ (BLX' ◁ bk.hom ≫ (α_ _ _ _).inv ≫ χ.hom ▷ CL') := by
  have ex₁ := whisker_exchange φ.inv T₇.hom
  have ex₂ := whisker_exchange φ.inv (Xa ◁ bk.hom)
  have ex₃ := whisker_exchange T₂.hom bk.hom
  simp only [squarePaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  calc _ = 𝟙 _ ⊗≫ φ.inv ▷ (BLC ≫ X) ⊗≫ EL ◁ ((Φ.inv ≫ Φ.hom) ▷ X) ⊗≫ (EL ≫ regA) ◁ T₇.hom ⊗≫
        (EL ≫ regA) ◁ (Xa ◁ bk.hom) ⊗≫ EL ◁ ((un.inv ≫ un.hom) ▷ CL') ⊗≫ φ.hom ▷ (Xa ≫ (reg' ≫ CL')) ⊗≫
        T₂.hom ▷ (reg' ≫ CL') ⊗≫ X ◁ (χ.hom ▷ CL') ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (φ.inv ▷ (BLC ≫ X) ≫ (EL ≫ regA) ◁ T₇.hom) ⊗≫ (EL ≫ regA) ◁ (Xa ◁ bk.hom) ⊗≫
        φ.hom ▷ (Xa ≫ (reg' ≫ CL')) ⊗≫ T₂.hom ▷ (reg' ≫ CL') ⊗≫ X ◁ (χ.hom ▷ CL') ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id, Iso.inv_hom_id]
        simp only [id_whiskerRight, whiskerLeft_id]
        bicategory
    _ = 𝟙 _ ⊗≫ BLX ◁ T₇.hom ⊗≫ (φ.inv ▷ (Xa ≫ BLC') ≫ (EL ≫ regA) ◁ (Xa ◁ bk.hom)) ⊗≫
        φ.hom ▷ (Xa ≫ (reg' ≫ CL')) ⊗≫ T₂.hom ▷ (reg' ≫ CL') ⊗≫ X ◁ (χ.hom ▷ CL') ⊗≫ 𝟙 _ := by
        rw [← ex₁]; bicategory
    _ = 𝟙 _ ⊗≫ BLX ◁ T₇.hom ⊗≫ BLX ◁ (Xa ◁ bk.hom) ⊗≫
        (φ.inv ▷ (Xa ≫ (reg' ≫ CL')) ≫ φ.hom ▷ (Xa ≫ (reg' ≫ CL'))) ⊗≫ T₂.hom ▷ (reg' ≫ CL') ⊗≫
        X ◁ (χ.hom ▷ CL') ⊗≫ 𝟙 _ := by
        rw [← ex₂]; bicategory
    _ = 𝟙 _ ⊗≫ BLX ◁ T₇.hom ⊗≫ ((BLX ≫ Xa) ◁ bk.hom ≫ T₂.hom ▷ (reg' ≫ CL')) ⊗≫ X ◁ (χ.hom ▷ CL') ⊗≫ 𝟙 _ := by
        rw [inv_hom_whiskerRight]; bicategory
    _ = 𝟙 _ ⊗≫ BLX ◁ T₇.hom ⊗≫ T₂.hom ▷ BLC' ⊗≫ (X ≫ BLX') ◁ bk.hom ⊗≫ X ◁ (χ.hom ▷ CL') ⊗≫ 𝟙 _ := by
        rw [ex₃]; bicategory
    _ = _ := by bicategory

end PasteGeneric

section Step6Tools

omit [SymmetricMonoidalBicategory B] in
/-- Target-side unnesting through a pseudofunctor: a split `h`, a split `k` of the second factor, a rewriting `m` of the
first factor and a merge `n` of the first two factors, with the constraints of `F` outside, is `F.map₂` of the composite
with one constraint at the end. -/
theorem pf_unnest_T (F : B ⥤ᵖ B) {P Q M N : B} {a : P ⟶ Q} {b : P ⟶ M} {c : M ⟶ Q} {c₁ : M ⟶ N} {c₂ : N ⟶ Q}
    {b₁ : P ⟶ M} {b₂ : P ⟶ N} (h : a ⟶ b ≫ c) (k : c ⟶ c₁ ≫ c₂) (m : b ⟶ b₁) (n : b₁ ≫ c₁ ⟶ b₂) :
    F.map₂ h ≫ (F.mapComp b c).hom ≫ F.map b ◁ (F.map₂ k ≫ (F.mapComp c₁ c₂).hom) ≫ (α_ _ _ _).inv ≫
        (F.map₂ m ▷ F.map c₁ ≫ (F.mapComp b₁ c₁).inv ≫ F.map₂ n) ▷ F.map c₂ =
      F.map₂ (h ≫ b ◁ k ≫ (α_ b c₁ c₂).inv ≫ (m ▷ c₁ ≫ n) ▷ c₂) ≫ (F.mapComp b₂ c₂).hom := by
  have hα : F.map₂ (α_ b c₁ c₂).inv =
      (F.mapComp b (c₁ ≫ c₂)).hom ≫ F.map b ◁ (F.mapComp c₁ c₂).hom ≫ (α_ _ _ _).inv ≫
        (F.mapComp b c₁).inv ▷ F.map c₂ ≫ (F.mapComp (b ≫ c₁) c₂).inv := by
    rw [F.mapComp_assoc_right_hom_assoc]
    simp only [Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [PrelaxFunctor.map₂_comp, F.map₂_whisker_left, F.map₂_whisker_right, hα, Category.assoc,
    Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc, whiskerLeft_comp, comp_whiskerRight, Iso.inv_hom_id,
    Category.comp_id]

omit [SymmetricMonoidalBicategory B] in
/-- Source-side unnesting through a pseudofunctor: a split `h`, a split `m` of the first factor and a merge `n` of the
last two, with the constraints of `F` outside, is `F.map₂` of the composite with one constraint at the end. -/
theorem pf_unnest_S (F : B ⥤ᵖ B) {P Q M N : B} {a : P ⟶ Q} {b : P ⟶ M} {c : M ⟶ Q} {b₁ : P ⟶ N} {b₂ : N ⟶ M}
    {c₂ : N ⟶ Q} (h : a ⟶ b ≫ c) (m : b ⟶ b₁ ≫ b₂) (n : b₂ ≫ c ⟶ c₂) :
    F.map₂ h ≫ (F.mapComp b c).hom ≫ (F.map₂ m ≫ (F.mapComp b₁ b₂).hom) ▷ F.map c ≫ (α_ _ _ _).hom ≫
        F.map b₁ ◁ ((F.mapComp b₂ c).inv ≫ F.map₂ n) =
      F.map₂ (h ≫ m ▷ c ≫ (α_ b₁ b₂ c).hom ≫ b₁ ◁ n) ≫ (F.mapComp b₁ c₂).hom := by
  simp only [PrelaxFunctor.map₂_comp, F.map₂_whisker_left, F.map₂_whisker_right, F.map₂_associator, Category.assoc,
    Iso.inv_hom_id_assoc, whiskerLeft_comp, comp_whiskerRight, Iso.inv_hom_id, Category.comp_id]

/-- `Obj.homComp` on the template `hole ⊗ R` is the inverse tensorator of `− ⊗ U_R`. -/
theorem homComp_hole_rest {X X' X'' : B} (f : X ⟶ X') (g : X' ⟶ X'') (R : B) :
    Obj.homComp f g (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some R))) = (tensorRightComp f g R).symm :=
  Iso.ext rfl

/-- `Obj.homComp` on a template with a strand `W` outside is `tlComp₁₂ W` of the inner one. -/
theorem homComp_strand {X X' X'' : B} (f : X ⟶ X') (g : X' ⟶ X'') (W : B) (t : Obj (Option B)) :
    tlComp₁₂ W (Obj.homComp f g t) = Obj.homComp f g (Obj.tensor (Obj.atom (some W)) t) := by
  ext
  simp only [Obj.homComp, tlComp₁₂, tlWhisk, tensorLeftComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
  rw [← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  refine Prod.ext ?_ ?_
  · show 𝟙 (𝟙 W) ≫ (λ_ (𝟙 W)).inv = (λ_ (𝟙 W)).inv
    exact Category.id_comp _
  · show (Obj.homComp f g t).hom ≫ 𝟙 _ = (Obj.homComp f g t).hom
    exact Category.comp_id _

/-- `Obj.homMap` on the template `hole ⊗ (X ⊗ Y)` of two strands. -/
theorem homMap_hole_pair {X X' : B} {f f' : X ⟶ X'} (θ : f ⟶ f') (Y Z : B) :
    Obj.homMap θ (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some Y)) (Obj.atom (some Z)))) =
      (tensorFun B).map₂ (a := (X, Y ⊗ Z)) (b := (X', Y ⊗ Z)) (θ ×ₘ 𝟙 (𝟙 Y ⊗ₘ 𝟙 Z)) := by
  show (tensorFun B).map₂ (a := (X, Y ⊗ Z)) (b := (X', Y ⊗ Z))
      (θ ×ₘ (tensorFun B).map₂ (a := (Y, Z)) (b := (Y, Z)) (𝟙 (𝟙 Y) ×ₘ 𝟙 (𝟙 Z))) = _
  rw [← prod_id, PrelaxFunctor.map₂_id]

/-- The explicit split of `f ≫ g` on the template `hole ⊗ (X ⊗ Y)` (`Obj.homComp` written out, `homComp_hole_pair_hom`). -/
abbrev homCompPair {P Q S : B} (f : P ⟶ Q) (g : Q ⟶ S) (X Y : B) :
    (f ≫ g) ⊗ₘ (𝟙 X ⊗ₘ 𝟙 Y) ⟶ (f ⊗ₘ (𝟙 X ⊗ₘ 𝟙 Y)) ≫ (g ⊗ₘ (𝟙 X ⊗ₘ 𝟙 Y)) :=
  (tensorFun B).map₂ (a := (P, X ⊗ Y)) (b := (S, X ⊗ Y)) (𝟙 (f ≫ g) ×ₘ
      ((tensorFun B).map₂ (a := (X, Y)) (b := (X, Y)) ((λ_ (𝟙 X)).inv ×ₘ (λ_ (𝟙 Y)).inv) ≫
        ((tensorFun B).mapComp (𝟙 X ×ₘ 𝟙 Y) (𝟙 X ×ₘ 𝟙 Y)).hom)) ≫
    ((tensorFun B).mapComp (f ×ₘ (𝟙 X ⊗ₘ 𝟙 Y)) (g ×ₘ (𝟙 X ⊗ₘ 𝟙 Y))).hom

theorem homComp_hole_pair_hom {P Q S : B} (f : P ⟶ Q) (g : Q ⟶ S) (X Y : B) :
    (Obj.homComp f g (Obj.tensor (Obj.atom (none : Option B))
        (Obj.tensor (Obj.atom (some X)) (Obj.atom (some Y))))).hom = homCompPair f g X Y := rfl

/-- The split of `f ≫ g` on the template `hole ⊗ (X ⊗ Y)` against the unit constraint `tensorIdRight`: it is the inverse
tensorator of `− ⊗ U_{X⊗Y}` conjugated by `tensorIdRight` on the three letters (the unit law of the pseudofunctor `⊗`
at `(U_X, U_Y)` and the naturality of its tensorator). -/
theorem homCompPair_tensorIdRight {P Q S : B} (f : P ⟶ Q) (g : Q ⟶ S) (X Y : B) :
    homCompPair f g X Y ≫ (f ⊗ₘ (𝟙 X ⊗ₘ 𝟙 Y)) ◁ (tensorIdRight g X Y).hom ≫
        (tensorIdRight f X Y).hom ▷ (g ⊗ₘ 𝟙 (X ⊗ Y)) =
      (tensorIdRight (f ≫ g) X Y).hom ≫ (tensorRightComp f g (X ⊗ Y)).inv := by
  simp only [homCompPair, tensorIdRight, tensorRightComp, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, Category.assoc]
  -- the two unit constraints through the tensorator (`map₂_whisker_left`, `map₂_whisker_right`)
  have n1 : ((tensorFun B).mapComp (f ×ₘ (𝟙 X ⊗ₘ 𝟙 Y)) (g ×ₘ (𝟙 X ⊗ₘ 𝟙 Y))).hom ≫
      (f ⊗ₘ (𝟙 X ⊗ₘ 𝟙 Y)) ◁ (tensorFun B).map₂ (a := (Q, X ⊗ Y)) (b := (S, X ⊗ Y))
        (𝟙 g ×ₘ ((tensorFun B).mapId (X, Y)).hom) =
      (tensorFun B).map₂ ((f ×ₘ (𝟙 X ⊗ₘ 𝟙 Y)) ◁ (𝟙 g ×ₘ ((tensorFun B).mapId (X, Y)).hom)) ≫
      ((tensorFun B).mapComp (f ×ₘ (𝟙 X ⊗ₘ 𝟙 Y)) (g ×ₘ 𝟙 (X ⊗ Y))).hom := by
    rw [(tensorFun B).map₂_whisker_left]; simp
  have n2 : ((tensorFun B).mapComp (f ×ₘ (𝟙 X ⊗ₘ 𝟙 Y)) (g ×ₘ 𝟙 (X ⊗ Y))).hom ≫
      (tensorFun B).map₂ (a := (P, X ⊗ Y)) (b := (Q, X ⊗ Y)) (𝟙 f ×ₘ ((tensorFun B).mapId (X, Y)).hom) ▷
        (g ⊗ₘ 𝟙 (X ⊗ Y)) =
      (tensorFun B).map₂ ((𝟙 f ×ₘ ((tensorFun B).mapId (X, Y)).hom) ▷ (g ×ₘ 𝟙 (X ⊗ Y))) ≫
      ((tensorFun B).mapComp (f ×ₘ 𝟙 (X ⊗ Y)) (g ×ₘ 𝟙 (X ⊗ Y))).hom := by
    rw [(tensorFun B).map₂_whisker_right]; simp
  rw [reassoc_of% n1, n2]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  refine Prod.ext ?_ ?_
  · show 𝟙 (f ≫ g) ≫ (f ◁ 𝟙 g) ≫ (𝟙 f ▷ g) = 𝟙 (f ≫ g) ≫ 𝟙 (f ≫ g)
    simp
  · show ((tensorFun B).map₂ (a := (X, Y)) (b := (X, Y)) ((λ_ (𝟙 X)).inv ×ₘ (λ_ (𝟙 Y)).inv) ≫
          ((tensorFun B).mapComp (𝟙 X ×ₘ 𝟙 Y) (𝟙 X ×ₘ 𝟙 Y)).hom) ≫
        (𝟙 X ⊗ₘ 𝟙 Y) ◁ ((tensorFun B).mapId (X, Y)).hom ≫ ((tensorFun B).mapId (X, Y)).hom ▷ 𝟙 (X ⊗ Y) =
      ((tensorFun B).mapId (X, Y)).hom ≫ (λ_ (𝟙 (X ⊗ Y))).inv
    have hlam : (λ_ (𝟙 X ×ₘ 𝟙 Y)).inv = (λ_ (𝟙 X)).inv ×ₘ (λ_ (𝟙 Y)).inv := rfl
    have key : (tensorFun B).map₂ (λ_ (𝟙 X ×ₘ 𝟙 Y)).inv ≫
          ((tensorFun B).mapComp (𝟙 X ×ₘ 𝟙 Y) (𝟙 X ×ₘ 𝟙 Y)).hom =
        (λ_ (𝟙 X ⊗ₘ 𝟙 Y)).inv ≫ ((tensorFun B).mapId (X, Y)).inv ▷ (𝟙 X ⊗ₘ 𝟙 Y) := by
      rw [← cancel_epi ((tensorFun B).map₂ (λ_ (𝟙 X ×ₘ 𝟙 Y)).hom), ← PrelaxFunctor.map₂_comp_assoc, Iso.hom_inv_id,
        PrelaxFunctor.map₂_id, Category.id_comp, (tensorFun B).map₂_left_unitor]
      simp
    have ex : ((tensorFun B).mapId (X, Y)).inv ▷ (𝟙 X ⊗ₘ 𝟙 Y) ≫ (𝟙 X ⊗ₘ 𝟙 Y) ◁ ((tensorFun B).mapId (X, Y)).hom =
        𝟙 (X ⊗ Y) ◁ ((tensorFun B).mapId (X, Y)).hom ≫ ((tensorFun B).mapId (X, Y)).inv ▷ 𝟙 (X ⊗ Y) :=
      (whisker_exchange _ _).symm
    rw [← hlam, Category.assoc, reassoc_of% key, reassoc_of% ex, inv_hom_whiskerRight, Category.comp_id,
      ← leftUnitor_inv_naturality]

end Step6Tools

section Interchange

omit [SymmetricMonoidalBicategory B] in
/-- Interchange past an inverse associator: a rewriting `θ` of the first factor, whiskered on the two factors of a split of
the second, moves before the split. -/
theorem whisker_exchange_assocInv_left {P Q R T : B} {x x' : P ⟶ Q} (θ : x ⟶ x') {c : Q ⟶ T} {s : Q ⟶ R}
    {c' : R ⟶ T} (ψ : c ⟶ s ≫ c') {y : P ⟶ R} (φ : x' ≫ s ⟶ y) :
    x ◁ ψ ≫ (α_ x s c').inv ≫ (θ ▷ s ≫ φ) ▷ c' = θ ▷ c ≫ x' ◁ ψ ≫ (α_ x' s c').inv ≫ φ ▷ c' := by
  rw [comp_whiskerRight, ← associator_inv_naturality_left_assoc, whisker_exchange_assoc]

omit [SymmetricMonoidalBicategory B] in
/-- Interchange past an inverse associator: a rewriting `η` of the last factor moves after a merge `θ` of the first two. -/
theorem whisker_exchange_assocInv_right {P Q R T : B} (x : P ⟶ Q) (s : Q ⟶ R) {c c' : R ⟶ T} (η : c ⟶ c')
    {y : P ⟶ R} (θ : x ≫ s ⟶ y) :
    x ◁ (s ◁ η) ≫ (α_ x s c').inv ≫ θ ▷ c' = (α_ x s c).inv ≫ θ ▷ c ≫ y ◁ η := by
  rw [associator_inv_naturality_right_assoc, whisker_exchange]

end Interchange

section Reassoc

/-- Re-association of the target-side chain (generic). -/
theorem assoc_T8 {C : Type*} [Category C] {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ : C} (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃)
    (d : X₃ ⟶ X₄) (e : X₄ ⟶ X₅) (f : X₅ ⟶ X₆) (g : X₆ ⟶ X₇) (h : X₇ ⟶ X₈) :
    (a ≫ (b ≫ c) ≫ d ≫ e) ≫ (f ≫ g ≫ h) = a ≫ b ≫ c ≫ d ≫ e ≫ f ≫ g ≫ h := by
  simp only [Category.assoc]

/-- Re-association of the source-side chain (generic). -/
theorem assoc_S7 {C : Type*} [Category C] {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ : C} (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃)
    (d : X₃ ⟶ X₄) (e : X₄ ⟶ X₅) (f : X₅ ⟶ X₆) (g : X₆ ⟶ X₇) :
    (a ≫ b ≫ c ≫ d) ≫ (e ≫ f ≫ g) = a ≫ b ≫ c ≫ d ≫ e ≫ f ≫ g := by
  simp only [Category.assoc]

end Reassoc

end TwoDualizableData

end Cattrace
