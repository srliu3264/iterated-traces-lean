import Cattrace.Bicategory.Monoidal.CreationOpeningNatural
import Cattrace.Bicategory.Monoidal.AnnihilationOpeningNatural
import Cattrace.Bicategory.Monoidal.BraidCreationPass
import Cattrace.Bicategory.Monoidal.SlotUnitForms.AcrossSq
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif

/-!
# `lem_right_composite_opening_core`, part `OpeningBridge.GlueGeneric`: the generic lemmas of the glue (G1, stage 3)

The generic (`X Y E P`) lemmas that the glue of `openingCoreR_eq` uses, each a region of the core where `κ'`/`conn'`'s route
and the generator's route are compared:

* `MonoidalBicategory.glue2_eq` (the N-region: `κ°`'s k2°-k8° equal `creationOpen` under the block with k5°, k7°),
  `MonoidalBicategory.glue3a_eq` (k9°-k11° are `U_Y ⊗ sinkBottomPast⁻¹` with the tensorators),
  `BraidedMonoidalBicategory.glue4_eq` (the block `(U_X ⊗ (U_Y ⊗ P)) ⊗ U_Y` through the hexagon `R`, the modification axiom
  `hexR_isModif`), statements by G1 and proofs by four G2 workers (handoff 2026-10-26; `glue3c` is the landed
  `braidNat_id_comp` of `SlotUnitForms.AcrossSq`);
* `MonoidalBicategory.glueN_cancel`: the eight cells k5°, k7° and their inverses in s3, s5 cancel;
* `BraidedMonoidalBicategory.s14_split`: `conn'`'s cell s14 (the five `U_X ⊗ −` factors merged, the inner braid cells, two factors
  split: `s14Big`) in two-factor form (`s14Split`: `glue4L`'s last cell and the last seven cells of `braidCreationPassL`);
* the pair-cancellation and interchange lemmas of a bicategory in `≫` form (`exch_left_first`, `cross_sandwich`,
  `coreA_generic`, …) that the chain manipulations use.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

/-! ### Glue 2 (the N-region), statement G1, proof by a G2 worker (handoff 2026-10-26) -/

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] (X Y : B) (E : unitObj B ⟶ Y ⊗ X) (N : X ⟶ X)

/-- The word before: `E ⊙ (U_Y ⊗ N) ⊙ (U_Y ⊗ R•_X) ⊙ (U_Y ⊗ (U_X ⊗ E))`. -/
abbrev glue2Src : unitObj B ⟶ Y ⊗ (X ⊗ (Y ⊗ X)) := E ≫ (𝟙 Y ⊗ₘ N) ≫ (𝟙 Y ⊗ₘ runitInv X) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E))

/-- The word after: `R•_I ⊙ (E ⊗ E) ⊙ ((U_Y ⊗ N) ⊗ U_{Y⊗X}) ⊙ a_{Y,X,Y⊗X}`. -/
abbrev glue2Tgt : unitObj B ⟶ Y ⊗ (X ⊗ (Y ⊗ X)) := runitInv (unitObj B) ≫ (E ⊗ₘ E) ≫ ((𝟙 Y ⊗ₘ N) ⊗ₘ 𝟙 (Y ⊗ X)) ≫ assoc Y X (Y ⊗ X)

/-- `κ°`'s route k2°-k8°. -/
noncomputable def glue2L : glue2Src X Y E N ⟶ glue2Tgt X Y E N :=
  𝟙 (glue2Src X Y E N) ⊗≫
    (E ◁ ((blockPassRunitInv X Y N).hom ▷ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E)))) ⊗≫
    (E ◁ ((𝟙 Y ⊗ₘ runitInv X) ◁ (blockPassSource X Y E N).hom)) ⊗≫
    (E ◁ ((runitInvTensor Y X).hom ▷ ((𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E)) ≫ (𝟙 Y ⊗ₘ (N ⊗ₘ 𝟙 (Y ⊗ X)))))) ⊗≫
    ((runitInvNaturality E).hom ▷ (assoc Y X (unitObj B) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E)) ≫ (𝟙 Y ⊗ₘ (N ⊗ₘ 𝟙 (Y ⊗ X))))) ⊗≫
    (runitInv (unitObj B) ◁ ((E ⊗ₘ 𝟙 (unitObj B)) ◁ (((assocNat (𝟙 Y) (𝟙 X) E).symm ≪≫ whiskerRightIso (tensorIdLeft Y X E) (assoc Y X (Y ⊗ X))).hom ▷ (𝟙 Y ⊗ₘ (N ⊗ₘ 𝟙 (Y ⊗ X)))))) ⊗≫
    (runitInv (unitObj B) ◁ ((blockUnitMerge E E).hom ▷ (assoc Y X (Y ⊗ X) ≫ (𝟙 Y ⊗ₘ (N ⊗ₘ 𝟙 (Y ⊗ X)))))) ⊗≫
    (runitInv (unitObj B) ◁ ((E ⊗ₘ E) ◁ (assocNat (𝟙 Y) N (𝟙 (Y ⊗ X))).inv)) ⊗≫
    𝟙 (glue2Tgt X Y E N)

/-- `conn'⁻¹`'s route: the opening under the block, (s6°)⁻¹, (s4°)⁻¹, then k5°, k7°. -/
noncomputable def glue2R : glue2Src X Y E N ⟶ glue2Tgt X Y E N :=
  𝟙 (glue2Src X Y E N) ⊗≫
    (E ◁ ((𝟙 Y ⊗ₘ N) ◁ (creationOpen X Y E).hom)) ⊗≫
    (E ◁ ((runitInvNaturality (𝟙 Y ⊗ₘ N)).hom ▷ ((𝟙 (Y ⊗ X) ⊗ₘ E) ≫ assoc Y X (Y ⊗ X)))) ⊗≫
    (E ◁ (runitInv (Y ⊗ X) ◁ ((blockInterchange (𝟙 Y ⊗ₘ N) E).inv ▷ assoc Y X (Y ⊗ X)))) ⊗≫
    ((runitInvNaturality E).hom ▷ ((𝟙 (Y ⊗ X) ⊗ₘ E) ≫ ((𝟙 Y ⊗ₘ N) ⊗ₘ 𝟙 (Y ⊗ X)) ≫ assoc Y X (Y ⊗ X))) ⊗≫
    (runitInv (unitObj B) ◁ ((blockUnitMerge E E).hom ▷ (((𝟙 Y ⊗ₘ N) ⊗ₘ 𝟙 (Y ⊗ X)) ≫ assoc Y X (Y ⊗ X)))) ⊗≫
    𝟙 (glue2Tgt X Y E N)

/-- The N-region: `κ°`'s k2°-k8° equal the opening under the block followed by (s6°)⁻¹, (s4°)⁻¹, k5°, k7°. -/
theorem glue2_eq : glue2L X Y E N = glue2R X Y E N := by
  -- (x1) k7° past k8°: they act on disjoint factors (the interchange law)
  have x1 : (blockUnitMerge E E).hom ▷ (assoc Y X (Y ⊗ X) ≫ (𝟙 Y ⊗ₘ (N ⊗ₘ 𝟙 (Y ⊗ X)))) ≫
        (E ⊗ₘ E) ◁ (assocNat (𝟙 Y) N (𝟙 (Y ⊗ X))).inv =
      ((E ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (Y ⊗ X) ⊗ₘ E)) ◁ (assocNat (𝟙 Y) N (𝟙 (Y ⊗ X))).inv ≫
        (blockUnitMerge E E).hom ▷ (((𝟙 Y ⊗ₘ N) ⊗ₘ 𝟙 (Y ⊗ X)) ≫ assoc Y X (Y ⊗ X)) :=
    (whisker_exchange _ _).symm
  -- (x2) k5° past k6°, k8°: the outer `E` against the block's cells
  have x2 : (runitInvNaturality E).hom ▷
          ((assoc Y X (unitObj B) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E))) ≫ (𝟙 Y ⊗ₘ (N ⊗ₘ 𝟙 (Y ⊗ X)))) ≫
        (runitInv (unitObj B) ≫ (E ⊗ₘ 𝟙 (unitObj B))) ◁
          (((assocNat (𝟙 Y) (𝟙 X) E).symm ≪≫ whiskerRightIso (tensorIdLeft Y X E) (assoc Y X (Y ⊗ X))).hom ▷
              (𝟙 Y ⊗ₘ (N ⊗ₘ 𝟙 (Y ⊗ X))) ≫
            (α_ _ _ _).hom ≫ (𝟙 (Y ⊗ X) ⊗ₘ E) ◁ (assocNat (𝟙 Y) N (𝟙 (Y ⊗ X))).inv) =
      (E ≫ runitInv (Y ⊗ X)) ◁
          (((assocNat (𝟙 Y) (𝟙 X) E).symm ≪≫ whiskerRightIso (tensorIdLeft Y X E) (assoc Y X (Y ⊗ X))).hom ▷
              (𝟙 Y ⊗ₘ (N ⊗ₘ 𝟙 (Y ⊗ X))) ≫
            (α_ _ _ _).hom ≫ (𝟙 (Y ⊗ X) ⊗ₘ E) ◁ (assocNat (𝟙 Y) N (𝟙 (Y ⊗ X))).inv) ≫
        (runitInvNaturality E).hom ▷
          ((𝟙 (Y ⊗ X) ⊗ₘ E) ≫ ((𝟙 Y ⊗ₘ N) ⊗ₘ 𝟙 (Y ⊗ X)) ≫ assoc Y X (Y ⊗ X)) :=
    (whisker_exchange _ _).symm
  -- (1) the last two cells of `κ°`'s route grouped under `R•_I ◁`
  have e1 : glue2L X Y E N =
      𝟙 (glue2Src X Y E N) ⊗≫
        (E ◁ ((blockPassRunitInv X Y N).hom ▷ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E)))) ⊗≫
        (E ◁ ((𝟙 Y ⊗ₘ runitInv X) ◁ (blockPassSource X Y E N).hom)) ⊗≫
        (E ◁ ((runitInvTensor Y X).hom ▷ ((𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E)) ≫ (𝟙 Y ⊗ₘ (N ⊗ₘ 𝟙 (Y ⊗ X)))))) ⊗≫
        ((runitInvNaturality E).hom ▷ (assoc Y X (unitObj B) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E)) ≫ (𝟙 Y ⊗ₘ (N ⊗ₘ 𝟙 (Y ⊗ X))))) ⊗≫
        (runitInv (unitObj B) ◁ ((E ⊗ₘ 𝟙 (unitObj B)) ◁
          (((assocNat (𝟙 Y) (𝟙 X) E).symm ≪≫ whiskerRightIso (tensorIdLeft Y X E) (assoc Y X (Y ⊗ X))).hom ▷
            (𝟙 Y ⊗ₘ (N ⊗ₘ 𝟙 (Y ⊗ X)))))) ⊗≫
        (runitInv (unitObj B) ◁ ((blockUnitMerge E E).hom ▷ (assoc Y X (Y ⊗ X) ≫ (𝟙 Y ⊗ₘ (N ⊗ₘ 𝟙 (Y ⊗ X)))) ≫
          (E ⊗ₘ E) ◁ (assocNat (𝟙 Y) N (𝟙 (Y ⊗ X))).inv)) ⊗≫
        𝟙 (glue2Tgt X Y E N) := by
    simp only [glue2L, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.comp_id,
      Category.id_comp]
    bicategory
  rw [e1, x1]
  -- (2) k5° grouped with k6°, k8° under `(R•_I ⊙ (E ⊗ U_I)) ◁`
  have e2 : (𝟙 (glue2Src X Y E N) ⊗≫
        (E ◁ ((blockPassRunitInv X Y N).hom ▷ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E)))) ⊗≫
        (E ◁ ((𝟙 Y ⊗ₘ runitInv X) ◁ (blockPassSource X Y E N).hom)) ⊗≫
        (E ◁ ((runitInvTensor Y X).hom ▷ ((𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E)) ≫ (𝟙 Y ⊗ₘ (N ⊗ₘ 𝟙 (Y ⊗ X)))))) ⊗≫
        ((runitInvNaturality E).hom ▷ (assoc Y X (unitObj B) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E)) ≫ (𝟙 Y ⊗ₘ (N ⊗ₘ 𝟙 (Y ⊗ X))))) ⊗≫
        (runitInv (unitObj B) ◁ ((E ⊗ₘ 𝟙 (unitObj B)) ◁
          (((assocNat (𝟙 Y) (𝟙 X) E).symm ≪≫ whiskerRightIso (tensorIdLeft Y X E) (assoc Y X (Y ⊗ X))).hom ▷
            (𝟙 Y ⊗ₘ (N ⊗ₘ 𝟙 (Y ⊗ X)))))) ⊗≫
        (runitInv (unitObj B) ◁ (((E ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (Y ⊗ X) ⊗ₘ E)) ◁ (assocNat (𝟙 Y) N (𝟙 (Y ⊗ X))).inv ≫
          (blockUnitMerge E E).hom ▷ (((𝟙 Y ⊗ₘ N) ⊗ₘ 𝟙 (Y ⊗ X)) ≫ assoc Y X (Y ⊗ X)))) ⊗≫
        𝟙 (glue2Tgt X Y E N) : glue2Src X Y E N ⟶ glue2Tgt X Y E N) =
      𝟙 (glue2Src X Y E N) ⊗≫
        (E ◁ ((blockPassRunitInv X Y N).hom ▷ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E)))) ⊗≫
        (E ◁ ((𝟙 Y ⊗ₘ runitInv X) ◁ (blockPassSource X Y E N).hom)) ⊗≫
        (E ◁ ((runitInvTensor Y X).hom ▷ ((𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E)) ≫ (𝟙 Y ⊗ₘ (N ⊗ₘ 𝟙 (Y ⊗ X)))))) ⊗≫
        ((runitInvNaturality E).hom ▷
            ((assoc Y X (unitObj B) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E))) ≫ (𝟙 Y ⊗ₘ (N ⊗ₘ 𝟙 (Y ⊗ X)))) ≫
          (runitInv (unitObj B) ≫ (E ⊗ₘ 𝟙 (unitObj B))) ◁
            (((assocNat (𝟙 Y) (𝟙 X) E).symm ≪≫ whiskerRightIso (tensorIdLeft Y X E) (assoc Y X (Y ⊗ X))).hom ▷
                (𝟙 Y ⊗ₘ (N ⊗ₘ 𝟙 (Y ⊗ X))) ≫
              (α_ _ _ _).hom ≫ (𝟙 (Y ⊗ X) ⊗ₘ E) ◁ (assocNat (𝟙 Y) N (𝟙 (Y ⊗ X))).inv)) ⊗≫
        (runitInv (unitObj B) ◁ ((blockUnitMerge E E).hom ▷ (((𝟙 Y ⊗ₘ N) ⊗ₘ 𝟙 (Y ⊗ X)) ≫ assoc Y X (Y ⊗ X)))) ⊗≫
        𝟙 (glue2Tgt X Y E N) := by
    simp only [bicategoricalComp, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp,
      Category.assoc]
    bicategory
  rw [e2, x2]
  -- (3) what is left of `κ°`'s route is the creation pass under `E ◁`, then k5°, k7°; `conn'⁻¹`'s is the other pass
  have e3 : (𝟙 (glue2Src X Y E N) ⊗≫
        (E ◁ ((blockPassRunitInv X Y N).hom ▷ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E)))) ⊗≫
        (E ◁ ((𝟙 Y ⊗ₘ runitInv X) ◁ (blockPassSource X Y E N).hom)) ⊗≫
        (E ◁ ((runitInvTensor Y X).hom ▷ ((𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ E)) ≫ (𝟙 Y ⊗ₘ (N ⊗ₘ 𝟙 (Y ⊗ X)))))) ⊗≫
        ((E ≫ runitInv (Y ⊗ X)) ◁
            (((assocNat (𝟙 Y) (𝟙 X) E).symm ≪≫ whiskerRightIso (tensorIdLeft Y X E) (assoc Y X (Y ⊗ X))).hom ▷
                (𝟙 Y ⊗ₘ (N ⊗ₘ 𝟙 (Y ⊗ X))) ≫
              (α_ _ _ _).hom ≫ (𝟙 (Y ⊗ X) ⊗ₘ E) ◁ (assocNat (𝟙 Y) N (𝟙 (Y ⊗ X))).inv) ≫
          (runitInvNaturality E).hom ▷
            ((𝟙 (Y ⊗ X) ⊗ₘ E) ≫ ((𝟙 Y ⊗ₘ N) ⊗ₘ 𝟙 (Y ⊗ X)) ≫ assoc Y X (Y ⊗ X))) ⊗≫
        (runitInv (unitObj B) ◁ ((blockUnitMerge E E).hom ▷ (((𝟙 Y ⊗ₘ N) ⊗ₘ 𝟙 (Y ⊗ X)) ≫ assoc Y X (Y ⊗ X)))) ⊗≫
        𝟙 (glue2Tgt X Y E N) : glue2Src X Y E N ⟶ glue2Tgt X Y E N) =
      E ◁ creationPassL X Y E N ⊗≫
        ((runitInvNaturality E).hom ▷ ((𝟙 (Y ⊗ X) ⊗ₘ E) ≫ ((𝟙 Y ⊗ₘ N) ⊗ₘ 𝟙 (Y ⊗ X)) ≫ assoc Y X (Y ⊗ X))) ⊗≫
        (runitInv (unitObj B) ◁ ((blockUnitMerge E E).hom ▷ (((𝟙 Y ⊗ₘ N) ⊗ₘ 𝟙 (Y ⊗ X)) ≫ assoc Y X (Y ⊗ X)))) ⊗≫
        𝟙 (glue2Tgt X Y E N) := by
    simp only [creationPassL, creationOpen_hom, creationSrc, creationTgt, bicategoricalComp, Iso.trans_hom, Iso.symm_hom,
      whiskerRightIso_hom, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp]
    bicategory
  have eR : glue2R X Y E N =
      E ◁ creationPassR X Y E N ⊗≫
        ((runitInvNaturality E).hom ▷ ((𝟙 (Y ⊗ X) ⊗ₘ E) ≫ ((𝟙 Y ⊗ₘ N) ⊗ₘ 𝟙 (Y ⊗ X)) ≫ assoc Y X (Y ⊗ X))) ⊗≫
        (runitInv (unitObj B) ◁ ((blockUnitMerge E E).hom ▷ (((𝟙 Y ⊗ₘ N) ⊗ₘ 𝟙 (Y ⊗ X)) ≫ assoc Y X (Y ⊗ X)))) ⊗≫
        𝟙 (glue2Tgt X Y E N) := by
    simp only [glue2R, creationPassR, creationSrc, creationTgt, bicategoricalComp, Category.comp_id, Category.id_comp,
      Category.assoc, whiskerLeft_comp]
    bicategory
  rw [e3, eR, creationOpen_natural]

end MonoidalBicategory

namespace MonoidalBicategory

/-! ### Glue 3a (k9°-k11° are `U_Y ⊗ sinkBottomPast⁻¹`), statement G1, proof by a G2 worker (handoff 2026-10-26) -/

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] (X Y : B) (F : X ⊗ Y ⟶ unitObj B) (P : X ⟶ X)

/-- The word before: `(U_Y ⊗ a•) ⊙ (U_Y ⊗ (F ⊗ U)) ⊙ (U_Y ⊗ L_X) ⊙ (U_Y ⊗ P)`. -/
abbrev glue3aSrc : Y ⊗ (X ⊗ (Y ⊗ X)) ⟶ Y ⊗ X := (𝟙 Y ⊗ₘ assocInv X Y X) ≫ (𝟙 Y ⊗ₘ (F ⊗ₘ 𝟙 X)) ≫ (𝟙 Y ⊗ₘ lunit X) ≫ (𝟙 Y ⊗ₘ P)

/-- The word after: `(U_Y ⊗ (U_X ⊗ (U_Y ⊗ P))) ⊙ (U_Y ⊗ a•) ⊙ (U_Y ⊗ (F ⊗ U)) ⊙ (U_Y ⊗ L_X)`. -/
abbrev glue3aTgt : Y ⊗ (X ⊗ (Y ⊗ X)) ⟶ Y ⊗ X := (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P))) ≫ (𝟙 Y ⊗ₘ assocInv X Y X) ≫ (𝟙 Y ⊗ₘ (F ⊗ₘ 𝟙 X)) ≫ (𝟙 Y ⊗ₘ lunit X)

/-- `κ°`'s route: (k9°), (k10°), (k11°) under `U_Y ⊗ −`. -/
noncomputable def glue3aL : glue3aSrc X Y F P ⟶ glue3aTgt X Y F P :=
  𝟙 (glue3aSrc X Y F P) ⊗≫
    ((𝟙 Y ⊗ₘ assocInv X Y X) ◁ ((𝟙 Y ⊗ₘ (F ⊗ₘ 𝟙 X)) ◁ (tensorLeftComp Y (lunit X) P ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 Y)) (lunitNat P).symm) ≪≫ (tensorLeftComp Y (𝟙 (unitObj B) ⊗ₘ P) (lunit X)).symm).hom)) ⊗≫
    ((𝟙 Y ⊗ₘ assocInv X Y X) ◁ ((tensorLeftComp Y (F ⊗ₘ 𝟙 X) (𝟙 (unitObj B) ⊗ₘ P) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 Y)) (blockInterchange F P).symm) ≪≫ (tensorLeftComp Y (𝟙 (X ⊗ Y) ⊗ₘ P) (F ⊗ₘ 𝟙 X)).symm).hom ▷ (𝟙 Y ⊗ₘ lunit X))) ⊗≫
    ((tensorLeftComp Y (assocInv X Y X) (𝟙 (X ⊗ Y) ⊗ₘ P) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 Y)) (whiskerLeftIso (assocInv X Y X) (tensorIdLeft X Y P).symm ≪≫ (assocInvNat (𝟙 X) (𝟙 Y) P).symm)) ≪≫ (tensorLeftComp Y (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) (assocInv X Y X)).symm).hom ▷ ((𝟙 Y ⊗ₘ (F ⊗ₘ 𝟙 X)) ≫ (𝟙 Y ⊗ₘ lunit X))) ⊗≫
    𝟙 (glue3aTgt X Y F P)

/-- The merged route: the factors merged, `U_Y ⊗ (sinkBottomPast F P)⁻¹`, the factors split. -/
noncomputable def glue3aR : glue3aSrc X Y F P ⟶ glue3aTgt X Y F P :=
  𝟙 (glue3aSrc X Y F P) ⊗≫
    ((tensorLeftComp₃ Y (assocInv X Y X) (F ⊗ₘ 𝟙 X) (lunit X)).hom ▷ (𝟙 Y ⊗ₘ P)) ⊗≫
    (tensorLeftComp Y (annihilation X Y F) P).hom ⊗≫
    (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ (sinkBottomPast F P).inv) ⊗≫
    (tensorLeftComp Y (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) (annihilation X Y F)).inv ⊗≫
    ((𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P))) ◁ (tensorLeftComp₃ Y (assocInv X Y X) (F ⊗ₘ 𝟙 X) (lunit X)).inv) ⊗≫
    𝟙 (glue3aTgt X Y F P)

/-- `κ°`'s k9°-k11° under `U_Y ⊗ −` are `U_Y ⊗ (sinkBottomPast F P)⁻¹` with the tensorators. -/
theorem glue3a_eq : glue3aL X Y F P = glue3aR X Y F P := by
  -- the three squares under `U_Y ⊗ −` paste to `U_Y ⊗ (their pasting)` up to the tensorator `tensorLeftComp₃`
  -- (`tensorLeftComp₃_isModif`); the pasting is `sinkBottomPast F P` (`sinkBottomPast_eq_compNat`)
  have H := (tensorLeftComp₃_isModif Y (slotKappaInv X Y P) (blockInterchange F P) (lunitNat P)).eq
  rw [← sinkBottomPast_eq_compNat] at H
  simp only [← tlComp₂₂_eq_whiskerNatLeft] at H
  -- `κ°`'s route is the inverse of the pasting of the three whiskered squares
  have hL : glue3aL X Y F P =
      (𝟙 Y ⊗ₘ assocInv X Y X) ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫
        (compNat (tlComp₂₂ Y (slotKappaInv X Y P))
          (compNat (tlComp₂₂ Y (blockInterchange F P)) (tlComp₂₂ Y (lunitNat P)))).inv := by
    simp only [glue3aL, compNat, tlComp₂₂, tlWhisk, slotKappaInv, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
      Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv,
      PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
      Category.assoc]
    bicategory
  -- the merged route is the inverse of `U_Y ⊗ sinkBottomPast F P` between the tensorators `tensorLeftComp₃`
  have hR : glue3aR X Y F P =
      (𝟙 Y ⊗ₘ assocInv X Y X) ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫
        (tensorLeftComp₃ Y (assocInv X Y X) (F ⊗ₘ 𝟙 X) (lunit X)).hom ▷ (𝟙 Y ⊗ₘ P) ≫
        (tlComp₂₂ Y (sinkBottomPast F P)).inv ≫
        (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P))) ◁ (tensorLeftComp₃ Y (assocInv X Y X) (F ⊗ₘ 𝟙 X) (lunit X)).inv := by
    simp only [glue3aR, tlComp₂₂, tlWhisk, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv,
      Iso.refl_inv, Category.assoc]
    bicategory
  rw [hL, hR, ← (Iso.inv_comp_eq _).mpr H]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv, Category.comp_id]

end MonoidalBicategory

namespace BraidedMonoidalBicategory

/-! ### Glue 4 (the block through the hexagon), statement G1, proof by a G2 worker (handoff 2026-10-26) -/

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] (X Y : B) (P : X ⟶ X)

/-- The word before: `a ⊙ b_{Y,X⊗(Y⊗X)} ⊙ ((U_X ⊗ (U_Y ⊗ P)) ⊗ U_Y) ⊙ a_{X,Y⊗X,Y}`. -/
abbrev glue4Src : (Y ⊗ X) ⊗ (Y ⊗ X) ⟶ X ⊗ ((Y ⊗ X) ⊗ Y) := assoc Y X (Y ⊗ X) ≫ braid Y (X ⊗ (Y ⊗ X)) ≫ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ assoc X (Y ⊗ X) Y

/-- The word after: `(b_{Y,X} ⊗ U) ⊙ a_{X,Y,Y⊗X} ⊙ (U_X ⊗ b_{Y,Y⊗X}) ⊙ (U_X ⊗ ((U_Y ⊗ P) ⊗ U_Y))`. -/
abbrev glue4Tgt : (Y ⊗ X) ⊗ (Y ⊗ X) ⟶ X ⊗ ((Y ⊗ X) ⊗ Y) := (braid Y X ⊗ₘ 𝟙 (Y ⊗ X)) ≫ assoc X Y (Y ⊗ X) ≫ (𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ (𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y))

/-- `κ°`/`conn'`'s route: the block back through the braid, (k12°), the hexagon, (s7°), (s11°), (s14°)'s braid cell. -/
noncomputable def glue4L : glue4Src X Y P ⟶ glue4Tgt X Y P :=
  𝟙 (glue4Src X Y P) ⊗≫
    (assoc Y X (Y ⊗ X) ◁ ((braidNat (𝟙 Y) (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P))).inv ▷ assoc X (Y ⊗ X) Y)) ⊗≫
    (((assocNat (𝟙 Y) (𝟙 X) (𝟙 Y ⊗ₘ P)).inv ≫ (tensorIdLeft Y X (𝟙 Y ⊗ₘ P)).hom ▷ assoc Y X (Y ⊗ X)) ▷ (braid Y (X ⊗ (Y ⊗ X)) ≫ assoc X (Y ⊗ X) Y)) ⊗≫
    ((𝟙 (Y ⊗ X) ⊗ₘ (𝟙 Y ⊗ₘ P)) ◁ (hexR Y X (Y ⊗ X)).hom) ⊗≫
    ((blockInterchange (braid Y X) (𝟙 Y ⊗ₘ P)).hom ▷ (assoc X Y (Y ⊗ X) ≫ (𝟙 X ⊗ₘ braid Y (Y ⊗ X)))) ⊗≫
    ((braid Y X ⊗ₘ 𝟙 (Y ⊗ X)) ◁ (((tensorIdLeft X Y (𝟙 Y ⊗ₘ P)).inv ▷ assoc X Y (Y ⊗ X) ≫ (assocNat (𝟙 X) (𝟙 Y) (𝟙 Y ⊗ₘ P)).hom) ▷ (𝟙 X ⊗ₘ braid Y (Y ⊗ X)))) ⊗≫
    ((braid Y X ⊗ₘ 𝟙 (Y ⊗ X)) ◁ (assoc X Y (Y ⊗ X) ◁ ((tensorLeftComp X (𝟙 Y ⊗ₘ (𝟙 Y ⊗ₘ P)) (braid Y (Y ⊗ X))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (braidNat (𝟙 Y) (𝟙 Y ⊗ₘ P)).hom) ≫ (tensorLeftComp X (braid Y (Y ⊗ X)) ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)).inv))) ⊗≫
    𝟙 (glue4Tgt X Y P)

/-- The block through `a_{X,Y⊗X,Y}`, then the hexagon. -/
noncomputable def glue4R : glue4Src X Y P ⟶ glue4Tgt X Y P :=
  𝟙 (glue4Src X Y P) ⊗≫
    ((assoc Y X (Y ⊗ X) ≫ braid Y (X ⊗ (Y ⊗ X))) ◁ (assocNat (𝟙 X) (𝟙 Y ⊗ₘ P) (𝟙 Y)).hom) ⊗≫
    ((hexR Y X (Y ⊗ X)).hom ▷ (𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y))) ⊗≫
    𝟙 (glue4Tgt X Y P)

/-- The hexagon target's first naturality factor at `(U_Y, U_X)`: `whiskerNatRight (braidNat (𝟙 Y) (𝟙 X)) (U_Y ⊗ P)` is
`blockInterchange (braid Y X) (U_Y ⊗ P)` between the unit constraints `tensorIdLeft` (`braidNat_id_id_hom`,
`whiskerNatRight_unitSwapIso`). -/
private theorem glue4_whiskerNatRight_eq :
    (whiskerNatRight (braidNat (𝟙 Y) (𝟙 X)) (𝟙 Y ⊗ₘ P)).hom =
      (tensorIdLeft Y X (𝟙 Y ⊗ₘ P)).hom ▷ (braid Y X ⊗ₘ 𝟙 (Y ⊗ X)) ≫ (blockInterchange (braid Y X) (𝟙 Y ⊗ₘ P)).hom ≫
        (braid Y X ⊗ₘ 𝟙 (Y ⊗ X)) ◁ (tensorIdLeft X Y (𝟙 Y ⊗ₘ P)).inv := by
  have e : braidNat (𝟙 Y) (𝟙 X) =
      unitSwapIso ((tensorFun B).mapId (Y, X)) ((tensorFun B).mapId (X, Y)) (braid Y X) := by
    ext
    rw [braidNat_id_id_hom]
    simp only [unitSwapIso, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
  rw [e, whiskerNatRight_unitSwapIso]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, tensorIdLeft, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv]

/-- The hexagon target's last naturality factor at `U_X`: `whiskerNatLeft (𝟙 X) (braidNat (𝟙 Y) (U_Y ⊗ P))` is the
`tensorLeftComp`-conjugated `map₂` (`tlComp₂₂_eq_whiskerNatLeft`). -/
private theorem glue4_whiskerNatLeft_eq :
    (whiskerNatLeft (𝟙 X) (braidNat (𝟙 Y) (𝟙 Y ⊗ₘ P))).hom =
      (tensorLeftComp X (𝟙 Y ⊗ₘ (𝟙 Y ⊗ₘ P)) (braid Y (Y ⊗ X))).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (braidNat (𝟙 Y) (𝟙 Y ⊗ₘ P)).hom) ≫
        (tensorLeftComp X (braid Y (Y ⊗ X)) ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)).inv := by
  rw [← tlComp₂₂_eq_whiskerNatLeft]
  simp only [tlComp₂₂, tlWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]

/-- The block through the hexagon: `κ°`/`conn'`'s route equals the block through `a_{X,Y⊗X,Y}` followed by the hexagon. -/
theorem glue4_eq : glue4L X Y P = glue4R X Y P := by
  -- the modification axiom of the hexagon `R` at `(U_Y, U_X, U_Y ⊗ P)`
  have H := (hexR_isModif (𝟙 Y) (𝟙 X) (𝟙 Y ⊗ₘ P)).eq
  -- (S1) the left side, with the unit constraint `tensorIdLeft` moved next to the hexagon
  have S1 : glue4L X Y P =
      𝟙 (glue4Src X Y P) ⊗≫
        (assoc Y X (Y ⊗ X) ◁ ((braidNat (𝟙 Y) (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P))).inv ▷ assoc X (Y ⊗ X) Y)) ⊗≫
        ((assocNat (𝟙 Y) (𝟙 X) (𝟙 Y ⊗ₘ P)).inv ▷ (braid Y (X ⊗ (Y ⊗ X)) ≫ assoc X (Y ⊗ X) Y)) ⊗≫
        ((tensorIdLeft Y X (𝟙 Y ⊗ₘ P)).hom ▷ hexRSrc Y X (Y ⊗ X) ≫
          (𝟙 (Y ⊗ X) ⊗ₘ (𝟙 Y ⊗ₘ P)) ◁ (hexR Y X (Y ⊗ X)).hom) ⊗≫
        ((blockInterchange (braid Y X) (𝟙 Y ⊗ₘ P)).hom ▷ (assoc X Y (Y ⊗ X) ≫ (𝟙 X ⊗ₘ braid Y (Y ⊗ X)))) ⊗≫
        ((braid Y X ⊗ₘ 𝟙 (Y ⊗ X)) ◁ (((tensorIdLeft X Y (𝟙 Y ⊗ₘ P)).inv ▷ assoc X Y (Y ⊗ X) ≫
          (assocNat (𝟙 X) (𝟙 Y) (𝟙 Y ⊗ₘ P)).hom) ▷ (𝟙 X ⊗ₘ braid Y (Y ⊗ X)))) ⊗≫
        ((braid Y X ⊗ₘ 𝟙 (Y ⊗ X)) ◁ (assoc X Y (Y ⊗ X) ◁
          ((tensorLeftComp X (𝟙 Y ⊗ₘ (𝟙 Y ⊗ₘ P)) (braid Y (Y ⊗ X))).hom ≫
            (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (braidNat (𝟙 Y) (𝟙 Y ⊗ₘ P)).hom) ≫
            (tensorLeftComp X (braid Y (Y ⊗ X)) ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)).inv))) ⊗≫
        𝟙 (glue4Tgt X Y P) := by
    unfold glue4L
    bicategory
  -- (S2) the exchange of the unit constraint with the hexagon, then (S3) the tail is the target naturality of `R`
  have S3 : (((𝟙 Y ⊗ₘ 𝟙 X) ⊗ₘ (𝟙 Y ⊗ₘ P)) ◁ (hexR Y X (Y ⊗ X)).hom ≫
          (tensorIdLeft Y X (𝟙 Y ⊗ₘ P)).hom ▷ hexRTgt Y X (Y ⊗ X)) ⊗≫
        ((blockInterchange (braid Y X) (𝟙 Y ⊗ₘ P)).hom ▷ (assoc X Y (Y ⊗ X) ≫ (𝟙 X ⊗ₘ braid Y (Y ⊗ X)))) ⊗≫
        ((braid Y X ⊗ₘ 𝟙 (Y ⊗ X)) ◁ (((tensorIdLeft X Y (𝟙 Y ⊗ₘ P)).inv ▷ assoc X Y (Y ⊗ X) ≫
          (assocNat (𝟙 X) (𝟙 Y) (𝟙 Y ⊗ₘ P)).hom) ▷ (𝟙 X ⊗ₘ braid Y (Y ⊗ X)))) ⊗≫
        ((braid Y X ⊗ₘ 𝟙 (Y ⊗ X)) ◁ (assoc X Y (Y ⊗ X) ◁
          ((tensorLeftComp X (𝟙 Y ⊗ₘ (𝟙 Y ⊗ₘ P)) (braid Y (Y ⊗ X))).hom ≫
            (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (braidNat (𝟙 Y) (𝟙 Y ⊗ₘ P)).hom) ≫
            (tensorLeftComp X (braid Y (Y ⊗ X)) ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)).inv))) ⊗≫
        𝟙 (glue4Tgt X Y P) =
      (((𝟙 Y ⊗ₘ 𝟙 X) ⊗ₘ (𝟙 Y ⊗ₘ P)) ◁ (hexR Y X (Y ⊗ X)).hom ≫
          (hexRTgtNat (𝟙 Y) (𝟙 X) (𝟙 Y ⊗ₘ P)).hom) ⊗≫ 𝟙 (glue4Tgt X Y P) := by
    simp only [hexRTgtNat, compNat_hom, glue4_whiskerNatRight_eq, glue4_whiskerNatLeft_eq]
    bicategory
  rw [S1, ← whisker_exchange (tensorIdLeft Y X (𝟙 Y ⊗ₘ P)).hom (hexR Y X (Y ⊗ X)).hom, S3, H]
  -- (S4) the source naturality of `R` cancels the block's return and (k12°)
  simp only [hexRSrcNat, compNat_hom]
  have S4 : 𝟙 (glue4Src X Y P) ⊗≫
        (assoc Y X (Y ⊗ X) ◁ ((braidNat (𝟙 Y) (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P))).inv ▷ assoc X (Y ⊗ X) Y)) ⊗≫
        ((assocNat (𝟙 Y) (𝟙 X) (𝟙 Y ⊗ₘ P)).inv ▷ (braid Y (X ⊗ (Y ⊗ X)) ≫ assoc X (Y ⊗ X) Y)) ⊗≫
        (((α_ _ _ _).inv ≫ (assocNat (𝟙 Y) (𝟙 X) (𝟙 Y ⊗ₘ P)).hom ▷ (braid Y (X ⊗ (Y ⊗ X)) ≫ assoc X (Y ⊗ X) Y) ≫
          (α_ _ _ _).hom ≫ assoc Y X (Y ⊗ X) ◁ ((α_ _ _ _).inv ≫
            (braidNat (𝟙 Y) (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P))).hom ▷ assoc X (Y ⊗ X) Y ≫ (α_ _ _ _).hom ≫
            braid Y (X ⊗ (Y ⊗ X)) ◁ (assocNat (𝟙 X) (𝟙 Y ⊗ₘ P) (𝟙 Y)).hom ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv) ≫
          (hexR Y X (Y ⊗ X)).hom ▷ (𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y))) ⊗≫ 𝟙 (glue4Tgt X Y P) =
      𝟙 (glue4Src X Y P) ⊗≫
        (assoc Y X (Y ⊗ X) ◁ ((braidNat (𝟙 Y) (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P))).inv ▷ assoc X (Y ⊗ X) Y)) ⊗≫
        (((assocNat (𝟙 Y) (𝟙 X) (𝟙 Y ⊗ₘ P)).inv ≫ (assocNat (𝟙 Y) (𝟙 X) (𝟙 Y ⊗ₘ P)).hom) ▷
          (braid Y (X ⊗ (Y ⊗ X)) ≫ assoc X (Y ⊗ X) Y)) ⊗≫
        (assoc Y X (Y ⊗ X) ◁ ((braidNat (𝟙 Y) (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P))).hom ▷ assoc X (Y ⊗ X) Y)) ⊗≫
        ((assoc Y X (Y ⊗ X) ≫ braid Y (X ⊗ (Y ⊗ X))) ◁ (assocNat (𝟙 X) (𝟙 Y ⊗ₘ P) (𝟙 Y)).hom) ⊗≫
        ((hexR Y X (Y ⊗ X)).hom ▷ (𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y))) ⊗≫ 𝟙 (glue4Tgt X Y P) := by
    bicategory
  rw [S4, Iso.inv_hom_id, id_whiskerRight]
  have S5 : 𝟙 (glue4Src X Y P) ⊗≫
        (assoc Y X (Y ⊗ X) ◁ ((braidNat (𝟙 Y) (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P))).inv ▷ assoc X (Y ⊗ X) Y)) ⊗≫
        𝟙 ((assoc Y X (Y ⊗ X) ≫ (𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P)))) ≫ (braid Y (X ⊗ (Y ⊗ X)) ≫ assoc X (Y ⊗ X) Y)) ⊗≫
        (assoc Y X (Y ⊗ X) ◁ ((braidNat (𝟙 Y) (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P))).hom ▷ assoc X (Y ⊗ X) Y)) ⊗≫
        ((assoc Y X (Y ⊗ X) ≫ braid Y (X ⊗ (Y ⊗ X))) ◁ (assocNat (𝟙 X) (𝟙 Y ⊗ₘ P) (𝟙 Y)).hom) ⊗≫
        ((hexR Y X (Y ⊗ X)).hom ▷ (𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y))) ⊗≫ 𝟙 (glue4Tgt X Y P) =
      𝟙 (glue4Src X Y P) ⊗≫
        (assoc Y X (Y ⊗ X) ◁ (((braidNat (𝟙 Y) (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P))).inv ≫
          (braidNat (𝟙 Y) (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ P))).hom) ▷ assoc X (Y ⊗ X) Y)) ⊗≫
        ((assoc Y X (Y ⊗ X) ≫ braid Y (X ⊗ (Y ⊗ X))) ◁ (assocNat (𝟙 X) (𝟙 Y ⊗ₘ P) (𝟙 Y)).hom) ⊗≫
        ((hexR Y X (Y ⊗ X)).hom ▷ (𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y))) ⊗≫ 𝟙 (glue4Tgt X Y P) := by
    bicategory
  rw [S5, Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id]
  unfold glue4R
  bicategory

end BraidedMonoidalBicategory

/-! ### Generic tools: `⊗≫` under whiskering and associativity, the interchange law on blocks -/

section Tools

variable {C : Type u} [Bicategory.{w, v} C]

/-- `⊗≫` distributes over a right whiskering. -/
theorem bicomp_whiskerRight {a b c : C} {f g g' i : a ⟶ b} [BicategoricalCoherence g g'] (x : f ⟶ g) (y : g' ⟶ i)
    (h : b ⟶ c) : (x ⊗≫ y) ▷ h = x ▷ h ⊗≫ y ▷ h := by
  simp only [bicategoricalComp, comp_whiskerRight, BicategoricalCoherence.whiskerRight_iso, whiskerRightIso_hom, Category.assoc]

/-- `⊗≫` distributes over a left whiskering. -/
theorem bicomp_whiskerLeft {a b c : C} (h : a ⟶ b) {f g g' i : b ⟶ c} [BicategoricalCoherence g g'] (x : f ⟶ g) (y : g' ⟶ i) :
    h ◁ (x ⊗≫ y) = h ◁ x ⊗≫ h ◁ y := by
  simp only [bicategoricalComp, Bicategory.whiskerLeft_comp, BicategoricalCoherence.whiskerLeft_iso, whiskerLeftIso_hom,
    Category.assoc]

/-- `⊗≫` is associative. -/
theorem bicomp_assoc {a b : C} {f g g' i i' j : a ⟶ b} [BicategoricalCoherence g g'] [BicategoricalCoherence i i']
    (x : f ⟶ g) (y : g' ⟶ i) (z : i' ⟶ j) : (x ⊗≫ y) ⊗≫ z = x ⊗≫ (y ⊗≫ z) := by
  simp only [bicategoricalComp, Category.assoc]

/-- The interchange law for a cell on a left factor and a cell on the right factor, in `≫` form (Mathlib's
`whisker_exchange`, oriented for a left-first composite). -/
theorem exch_left_first {a b c : C} {f g : a ⟶ b} (η : f ⟶ g) {u v : b ⟶ c} (θ : u ⟶ v) :
    η ▷ u ≫ g ◁ θ = f ◁ θ ≫ η ▷ v := (whisker_exchange η θ).symm

/-- Two inverse cells in the same whiskering context cancel (`x ◁ (η ▷ w)` form). -/
theorem wl_wr_pair_same {p a b c : C} (x : p ⟶ a) {f g : a ⟶ b} (η : f ≅ g) (w : b ⟶ c) :
    x ◁ (η.hom ▷ w) ≫ x ◁ (η.inv ▷ w) = 𝟙 _ := by
  rw [← Bicategory.whiskerLeft_comp, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Bicategory.whiskerLeft_id]

theorem wl_wr_pair_same' {p a b c : C} (x : p ⟶ a) {f g : a ⟶ b} (η : f ≅ g) (w : b ⟶ c) :
    x ◁ (η.inv ▷ w) ≫ x ◁ (η.hom ▷ w) = 𝟙 _ := by
  rw [← Bicategory.whiskerLeft_comp, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Bicategory.whiskerLeft_id]

/-- Two inverse cells under two left whiskerings cancel. -/
theorem wl2_wr_pair_same {p q a b c : C} (x : p ⟶ q) (y : q ⟶ a) {f g : a ⟶ b} (η : f ≅ g) (w : b ⟶ c) :
    x ◁ (y ◁ (η.hom ▷ w)) ≫ x ◁ (y ◁ (η.inv ▷ w)) = 𝟙 _ := by
  rw [← Bicategory.whiskerLeft_comp, ← Bicategory.whiskerLeft_comp, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight,
    Bicategory.whiskerLeft_id, Bicategory.whiskerLeft_id]

/-- Two inverse cells whiskered on the right cancel. -/
theorem wr_pair_same {a b c : C} {f g : a ⟶ b} (η : f ≅ g) (w : b ⟶ c) : η.hom ▷ w ≫ η.inv ▷ w = 𝟙 _ := by
  rw [← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight]

/-- (iii) the N-trick -/
theorem cross_sandwich {a c e : C} {u : a ⟶ a} {w : a ⟶ c} {u' : c ⟶ c} (β : u ≫ w ≅ w ≫ u') {g g' : c ⟶ e} (θ : g ⟶ g') :
    β.inv ▷ g ≫ (α_ u w g).hom ≫ u ◁ (w ◁ θ) ≫ (α_ u w g').inv ≫ β.hom ▷ g' =
      (α_ w u' g).hom ≫ w ◁ (u' ◁ θ) ≫ (α_ w u' g').inv := by
  rw [← comp_whiskerLeft, ← comp_whiskerLeft_assoc, ← whisker_exchange_assoc]
  simp only [Category.assoc, inv_hom_whiskerRight, Category.comp_id]

/-- (iv) the P-crossing identity, abstractly -/
theorem coreA_generic {o₁ o₂ o₃ o₄ : C} {oF : o₁ ⟶ o₂} {Pp : o₂ ⟶ o₂} {x : o₁ ⟶ o₁} {w : o₂ ⟶ o₃} {w' : o₁ ⟶ o₄}
    {f : o₄ ⟶ o₃} {p : o₃ ⟶ o₃} {bl : o₄ ⟶ o₄} {oFP oBF : o₁ ⟶ o₂} {FP1 BF1 : o₄ ⟶ o₃}
    (β₁ : oF ≫ w ≅ w' ≫ f) (β₂ : Pp ≫ w ≅ w ≫ p) (β₃ : x ≫ w' ≅ w' ≫ bl)
    (m₁ : oF ≫ Pp ≅ oFP) (m₂ : x ≫ oF ≅ oBF) (n₁ : f ≫ p ≅ FP1) (n₂ : bl ≫ f ≅ BF1) (u : oFP ⟶ oBF) (v : FP1 ⟶ BF1)
    (hn : u ▷ w ≫ m₂.inv ▷ w ≫ (α_ _ _ _).hom ≫ x ◁ β₁.hom ≫ (α_ _ _ _).inv ≫ β₃.hom ▷ f ≫ (α_ _ _ _).hom ≫ w' ◁ n₂.hom =
      m₁.inv ▷ w ≫ (α_ _ _ _).hom ≫ oF ◁ β₂.hom ≫ (α_ _ _ _).inv ≫ β₁.hom ▷ p ≫ (α_ _ _ _).hom ≫ w' ◁ n₁.hom ≫ w' ◁ v) :
    oF ◁ β₂.inv ≫ (α_ _ _ _).inv ≫ m₁.hom ▷ w ≫ u ▷ w ≫ m₂.inv ▷ w ≫ (α_ _ _ _).hom ≫ x ◁ β₁.hom =
      (α_ _ _ _).inv ≫ β₁.hom ▷ p ≫ (α_ _ _ _).hom ≫ w' ◁ n₁.hom ≫ w' ◁ v ≫ w' ◁ n₂.inv ≫ (α_ _ _ _).inv ≫
        β₃.inv ▷ f ≫ (α_ _ _ _).hom := by
  rw [← cancel_epi (m₁.inv ▷ w ≫ (α_ _ _ _).hom ≫ oF ◁ β₂.hom)]
  rw [← cancel_mono ((α_ _ _ _).inv ≫ β₃.hom ▷ f ≫ (α_ _ _ _).hom ≫ w' ◁ n₂.hom)]
  simp only [Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
    inv_hom_whiskerRight_assoc, hom_inv_whiskerRight_assoc, whiskerLeft_inv_hom_assoc, whiskerLeft_inv_hom,
    whiskerLeft_hom_inv, inv_hom_whiskerRight, hom_inv_whiskerRight, Iso.hom_inv_id, Iso.inv_hom_id, Category.comp_id]
  exact hn

end Tools

namespace MonoidalBicategory

/-! ### The cancellation after Glue 2: `conn'⁻¹`'s (s6°)⁻¹, (s4°)⁻¹, k5°, k7° against `conn'`'s s3-s6 -/

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] {X Y W : B} (E : unitObj B ⟶ Y ⊗ X) (N : X ⟶ X)
  (Z : (Y ⊗ X) ⊗ (Y ⊗ X) ⟶ W)

/-- `glue2R`'s last four cells followed by s3-s6 compose to the identity: k7° against s3 (`blockUnitMerge E E`), k5° carried past
s4 by the interchange law and cancelled against s5 (`runitInvNaturality E`), (s4°)⁻¹ against s4 (`blockInterchange`), (s6°)⁻¹
against s6 (`runitInvNaturality (U ⊗ N)`). -/
theorem glueN_cancel :
    (E ◁ ((runitInvNaturality (𝟙 Y ⊗ₘ N)).hom ▷ ((𝟙 (Y ⊗ X) ⊗ₘ E) ≫ Z))) ⊗≫ ((E ≫ runitInv (Y ⊗ X)) ◁ ((blockInterchange (𝟙 Y ⊗ₘ N) E).inv ▷ Z)) ⊗≫ ((runitInvNaturality E).hom ▷ (((𝟙 (Y ⊗ X) ⊗ₘ E) ≫ ((𝟙 Y ⊗ₘ N) ⊗ₘ 𝟙 (Y ⊗ X))) ≫ Z)) ⊗≫ (runitInv (unitObj B) ◁ ((blockUnitMerge E E).hom ▷ (((𝟙 Y ⊗ₘ N) ⊗ₘ 𝟙 (Y ⊗ X)) ≫ Z))) ⊗≫ (runitInv (unitObj B) ◁ ((blockUnitMerge E E).inv ▷ (((𝟙 Y ⊗ₘ N) ⊗ₘ 𝟙 (Y ⊗ X)) ≫ Z))) ⊗≫ ((runitInv (unitObj B) ≫ (E ⊗ₘ 𝟙 (unitObj B))) ◁ ((blockInterchange (𝟙 Y ⊗ₘ N) E).hom ▷ Z)) ⊗≫ ((runitInvNaturality E).inv ▷ ((((𝟙 Y ⊗ₘ N) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (Y ⊗ X) ⊗ₘ E)) ≫ Z)) ⊗≫ (E ◁ ((runitInvNaturality (𝟙 Y ⊗ₘ N)).inv ▷ ((𝟙 (Y ⊗ X) ⊗ₘ E) ≫ Z))) = 𝟙 (E ≫ (((𝟙 Y ⊗ₘ N) ≫ runitInv (Y ⊗ X)) ≫ ((𝟙 (Y ⊗ X) ⊗ₘ E) ≫ Z))) := by
  trans ((E ◁ ((runitInvNaturality (𝟙 Y ⊗ₘ N)).hom ▷ ((𝟙 (Y ⊗ X) ⊗ₘ E) ≫ Z))) ⊗≫ ((E ≫ runitInv (Y ⊗ X)) ◁ ((blockInterchange (𝟙 Y ⊗ₘ N) E).inv ▷ Z)) ⊗≫ ((runitInvNaturality E).hom ▷ (((𝟙 (Y ⊗ X) ⊗ₘ E) ≫ ((𝟙 Y ⊗ₘ N) ⊗ₘ 𝟙 (Y ⊗ X))) ≫ Z)) ⊗≫ ((runitInv (unitObj B) ◁ ((blockUnitMerge E E).hom ▷ (((𝟙 Y ⊗ₘ N) ⊗ₘ 𝟙 (Y ⊗ X)) ≫ Z))) ≫ (runitInv (unitObj B) ◁ ((blockUnitMerge E E).inv ▷ (((𝟙 Y ⊗ₘ N) ⊗ₘ 𝟙 (Y ⊗ X)) ≫ Z)))) ⊗≫ ((runitInv (unitObj B) ≫ (E ⊗ₘ 𝟙 (unitObj B))) ◁ ((blockInterchange (𝟙 Y ⊗ₘ N) E).hom ▷ Z)) ⊗≫ ((runitInvNaturality E).inv ▷ ((((𝟙 Y ⊗ₘ N) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (Y ⊗ X) ⊗ₘ E)) ≫ Z)) ⊗≫ (E ◁ ((runitInvNaturality (𝟙 Y ⊗ₘ N)).inv ▷ ((𝟙 (Y ⊗ X) ⊗ₘ E) ≫ Z))))
  · simp only [bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory
  rw [wl_wr_pair_same]
  trans ((E ◁ ((runitInvNaturality (𝟙 Y ⊗ₘ N)).hom ▷ ((𝟙 (Y ⊗ X) ⊗ₘ E) ≫ Z))) ⊗≫ ((E ≫ runitInv (Y ⊗ X)) ◁ ((blockInterchange (𝟙 Y ⊗ₘ N) E).inv ▷ Z)) ⊗≫ (((runitInvNaturality E).hom ▷ (((𝟙 (Y ⊗ X) ⊗ₘ E) ≫ ((𝟙 Y ⊗ₘ N) ⊗ₘ 𝟙 (Y ⊗ X))) ≫ Z)) ≫ ((runitInv (unitObj B) ≫ (E ⊗ₘ 𝟙 (unitObj B))) ◁ ((blockInterchange (𝟙 Y ⊗ₘ N) E).hom ▷ Z))) ⊗≫ ((runitInvNaturality E).inv ▷ ((((𝟙 Y ⊗ₘ N) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (Y ⊗ X) ⊗ₘ E)) ≫ Z)) ⊗≫ (E ◁ ((runitInvNaturality (𝟙 Y ⊗ₘ N)).inv ▷ ((𝟙 (Y ⊗ X) ⊗ₘ E) ≫ Z))))
  · simp only [bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory
  rw [exch_left_first]
  trans ((E ◁ ((runitInvNaturality (𝟙 Y ⊗ₘ N)).hom ▷ ((𝟙 (Y ⊗ X) ⊗ₘ E) ≫ Z))) ⊗≫ (((E ≫ runitInv (Y ⊗ X)) ◁ ((blockInterchange (𝟙 Y ⊗ₘ N) E).inv ▷ Z)) ≫ ((E ≫ runitInv (Y ⊗ X)) ◁ ((blockInterchange (𝟙 Y ⊗ₘ N) E).hom ▷ Z))) ⊗≫ (((runitInvNaturality E).hom ▷ ((((𝟙 Y ⊗ₘ N) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (Y ⊗ X) ⊗ₘ E)) ≫ Z)) ≫ ((runitInvNaturality E).inv ▷ ((((𝟙 Y ⊗ₘ N) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (Y ⊗ X) ⊗ₘ E)) ≫ Z))) ⊗≫ (E ◁ ((runitInvNaturality (𝟙 Y ⊗ₘ N)).inv ▷ ((𝟙 (Y ⊗ X) ⊗ₘ E) ≫ Z))))
  · simp only [bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory
  rw [wl_wr_pair_same', wr_pair_same]
  trans ((E ◁ ((runitInvNaturality (𝟙 Y ⊗ₘ N)).hom ▷ ((𝟙 (Y ⊗ X) ⊗ₘ E) ≫ Z))) ≫ (E ◁ ((runitInvNaturality (𝟙 Y ⊗ₘ N)).inv ▷ ((𝟙 (Y ⊗ X) ⊗ₘ E) ≫ Z))))
  · simp only [bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
    bicategory
  rw [wl_wr_pair_same]

end MonoidalBicategory

namespace MonoidalBicategory

/-! ### Generic tools for the s14 cell: the merges of `U_X ⊗ −` against `U_X ⊗ (cell)`, the pull-back of a cell through
`α⁻¹ ; T ▷`, and three whiskered forms of the bicategory axioms -/

section S14Generic
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] (X : B)

/-- Merge, then `U_X ⊗ (u ◁ θ)`, is `(U_X ⊗ u) ◁ (U_X ⊗ θ)`, then merge (`map₂_id_prod_whiskerLeft`). -/
@[reassoc] theorem s14_mwl {a b c : B} (u : a ⟶ b) {v v' : b ⟶ c} (θ : v ⟶ v') :
    (tensorLeftComp X u v).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (u ◁ θ)) =
      (𝟙 X ⊗ₘ u) ◁ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ θ) ≫ (tensorLeftComp X u v').hom := by
  rw [BraidedMonoidalBicategory.map₂_id_prod_whiskerLeft, Iso.hom_inv_id_assoc]

/-- Merge, then `U_X ⊗ (η ▷ v)`, is `(U_X ⊗ η) ▷ (U_X ⊗ v)`, then merge (`map₂_id_prod_whiskerRight`). -/
@[reassoc] theorem s14_mwr {a b c : B} {u u' : a ⟶ b} (η : u ⟶ u') (v : b ⟶ c) :
    (tensorLeftComp X u v).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (η ▷ v)) =
      (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ η) ▷ (𝟙 X ⊗ₘ v) ≫ (tensorLeftComp X u' v).hom := by
  rw [BraidedMonoidalBicategory.map₂_id_prod_whiskerRight, Iso.hom_inv_id_assoc]

/-- Merge `u ⊙ (v ⊙ x)`, then `U_X ⊗ α⁻¹`: split `v ⊙ x`, the associator, merge `u ⊙ v`, merge
(`map₂_id_prod_associator_inv`). -/
@[reassoc] theorem s14_mai {a b c e : B} (u : a ⟶ b) (v : b ⟶ c) (x : c ⟶ e) :
    (tensorLeftComp X u (v ≫ x)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (α_ u v x).inv) =
      (𝟙 X ⊗ₘ u) ◁ (tensorLeftComp X v x).inv ≫ (α_ (𝟙 X ⊗ₘ u) (𝟙 X ⊗ₘ v) (𝟙 X ⊗ₘ x)).inv ≫
        (tensorLeftComp X u v).hom ▷ (𝟙 X ⊗ₘ x) ≫ (tensorLeftComp X (u ≫ v) x).hom := by
  rw [BraidedMonoidalBicategory.map₂_id_prod_associator_inv, Iso.hom_inv_id_assoc]

/-- Merge `(u ⊙ v) ⊙ x`, then `U_X ⊗ α`: split `u ⊙ v`, the associator, merge `v ⊙ x`, merge
(`map₂_id_prod_associator_hom`). -/
@[reassoc] theorem s14_mah {a b c e : B} (u : a ⟶ b) (v : b ⟶ c) (x : c ⟶ e) :
    (tensorLeftComp X (u ≫ v) x).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (α_ u v x).hom) =
      (tensorLeftComp X u v).inv ▷ (𝟙 X ⊗ₘ x) ≫ (α_ (𝟙 X ⊗ₘ u) (𝟙 X ⊗ₘ v) (𝟙 X ⊗ₘ x)).hom ≫
        (𝟙 X ⊗ₘ u) ◁ (tensorLeftComp X v x).hom ≫ (tensorLeftComp X u (v ≫ x)).hom := by
  rw [BraidedMonoidalBicategory.map₂_id_prod_associator_hom, Iso.hom_inv_id_assoc]

/-- A cell under the merged context `U_X ⊗ (u ⊙ v)`, pulled back through `α⁻¹ ; T ▷` into the unmerged context
(the interchange and the naturality of the associator). -/
@[reassoc] theorem s14_pull {a b c : B} (u : a ⟶ b) (v : b ⟶ c) {e : B} {Z Z' : X ⊗ c ⟶ e} (θ : Z ⟶ Z') :
    (α_ (𝟙 X ⊗ₘ u) (𝟙 X ⊗ₘ v) Z).inv ≫ (tensorLeftComp X u v).hom ▷ Z ≫ (𝟙 X ⊗ₘ (u ≫ v)) ◁ θ =
      (𝟙 X ⊗ₘ u) ◁ ((𝟙 X ⊗ₘ v) ◁ θ) ≫ (α_ (𝟙 X ⊗ₘ u) (𝟙 X ⊗ₘ v) Z').inv ≫ (tensorLeftComp X u v).hom ▷ Z' := by
  rw [← whisker_exchange, ← associator_inv_naturality_right_assoc]

/-- `s14_pull` with the pulled cell folded into the inner group. -/
@[reassoc] theorem s14_pullg {a b c : B} (u : a ⟶ b) (v : b ⟶ c) {e : B} {Z₀ Z Z' : X ⊗ c ⟶ e} (ι : Z₀ ⟶ Z)
    (θ : Z ⟶ Z') :
    (𝟙 X ⊗ₘ u) ◁ ((𝟙 X ⊗ₘ v) ◁ ι) ≫ (α_ (𝟙 X ⊗ₘ u) (𝟙 X ⊗ₘ v) Z).inv ≫ (tensorLeftComp X u v).hom ▷ Z ≫
        (𝟙 X ⊗ₘ (u ≫ v)) ◁ θ =
      (𝟙 X ⊗ₘ u) ◁ ((𝟙 X ⊗ₘ v) ◁ (ι ≫ θ)) ≫ (α_ (𝟙 X ⊗ₘ u) (𝟙 X ⊗ₘ v) Z').inv ≫ (tensorLeftComp X u v).hom ▷ Z' := by
  rw [s14_pull, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp]

/-- `s14_mwr` under a left whisker. -/
@[reassoc] theorem s14_mwr₁ {d a b c : B} (W : d ⟶ X ⊗ a) {u u' : a ⟶ b} (η : u ⟶ u') (v : b ⟶ c) :
    W ◁ (tensorLeftComp X u v).hom ≫ W ◁ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (η ▷ v)) =
      W ◁ ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ η) ▷ (𝟙 X ⊗ₘ v)) ≫ W ◁ (tensorLeftComp X u' v).hom := by
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, s14_mwr]

/-- `s14_mai` under a left whisker. -/
@[reassoc] theorem s14_mai₁ {d a b c e : B} (W : d ⟶ X ⊗ a) (u : a ⟶ b) (v : b ⟶ c) (x : c ⟶ e) :
    W ◁ (tensorLeftComp X u (v ≫ x)).hom ≫ W ◁ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (α_ u v x).inv) =
      W ◁ ((𝟙 X ⊗ₘ u) ◁ (tensorLeftComp X v x).inv) ≫ W ◁ (α_ (𝟙 X ⊗ₘ u) (𝟙 X ⊗ₘ v) (𝟙 X ⊗ₘ x)).inv ≫
        W ◁ ((tensorLeftComp X u v).hom ▷ (𝟙 X ⊗ₘ x)) ≫ W ◁ (tensorLeftComp X (u ≫ v) x).hom := by
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp, s14_mai]

/-- `s14_mah` under a left whisker. -/
@[reassoc] theorem s14_mah₁ {d a b c e : B} (W : d ⟶ X ⊗ a) (u : a ⟶ b) (v : b ⟶ c) (x : c ⟶ e) :
    W ◁ (tensorLeftComp X (u ≫ v) x).hom ≫ W ◁ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (α_ u v x).hom) =
      W ◁ ((tensorLeftComp X u v).inv ▷ (𝟙 X ⊗ₘ x)) ≫ W ◁ (α_ (𝟙 X ⊗ₘ u) (𝟙 X ⊗ₘ v) (𝟙 X ⊗ₘ x)).hom ≫
        W ◁ ((𝟙 X ⊗ₘ u) ◁ (tensorLeftComp X v x).hom) ≫ W ◁ (tensorLeftComp X u (v ≫ x)).hom := by
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp, s14_mah]

/-- `s14_pull` under a left whisker. -/
@[reassoc] theorem s14_pull₁ {d a b c : B} (W : d ⟶ X ⊗ a) (u : a ⟶ b) (v : b ⟶ c) {e : B} {Z Z' : X ⊗ c ⟶ e}
    (θ : Z ⟶ Z') :
    W ◁ (α_ (𝟙 X ⊗ₘ u) (𝟙 X ⊗ₘ v) Z).inv ≫ W ◁ ((tensorLeftComp X u v).hom ▷ Z) ≫ W ◁ ((𝟙 X ⊗ₘ (u ≫ v)) ◁ θ) =
      W ◁ ((𝟙 X ⊗ₘ u) ◁ ((𝟙 X ⊗ₘ v) ◁ θ)) ≫ W ◁ (α_ (𝟙 X ⊗ₘ u) (𝟙 X ⊗ₘ v) Z').inv ≫
        W ◁ ((tensorLeftComp X u v).hom ▷ Z') := by
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp, s14_pull]

end S14Generic

section S14Bicat
variable {C : Type u} [Bicategory.{w, v} C]

/-- The interchange under a left whisker. -/
@[reassoc] theorem s14_exch₁ {a b c d : C} (W : a ⟶ b) {f g : b ⟶ c} (η : f ⟶ g) {h i : c ⟶ d} (θ : h ⟶ i) :
    W ◁ (f ◁ θ) ≫ W ◁ (η ▷ i) = W ◁ (η ▷ h) ≫ W ◁ (g ◁ θ) := by
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, whisker_exchange]

/-- The naturality of the associator in its last factor, under a left whisker. -/
@[reassoc] theorem s14_anat₁ {a b c d e : C} (W : a ⟶ b) (f : b ⟶ c) (g : c ⟶ d) {h h' : d ⟶ e} (η : h ⟶ h') :
    W ◁ ((f ≫ g) ◁ η) ≫ W ◁ (α_ f g h').hom = W ◁ (α_ f g h).hom ≫ W ◁ (f ◁ (g ◁ η)) := by
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, associator_naturality_right]

/-- Two cells under the same two left whiskers, folded. -/
@[reassoc] theorem s14_fold₂ {a b c d : C} (W : a ⟶ b) (V : b ⟶ c) {f g h : c ⟶ d} (η : f ⟶ g) (θ : g ⟶ h) :
    W ◁ (V ◁ η) ≫ W ◁ (V ◁ θ) = W ◁ (V ◁ (η ≫ θ)) := by
  rw [← whiskerLeft_comp, ← whiskerLeft_comp]

end S14Bicat

end MonoidalBicategory

namespace BraidedMonoidalBicategory

/-! ### The s14 cell of `conn'` in two-factor form (statement G1) -/

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] (X Y : B) (E : unitObj B ⟶ Y ⊗ X) (P : X ⟶ X)

/-- The word before s14: `(U_X ⊗ R•_Y) ⊙ (U_X ⊗ (U_Y ⊗ E)) ⊙ (U_X ⊗ (U_Y ⊗ (U_Y ⊗ P))) ⊙ (U_X ⊗ b_{Y,Y⊗X}) ⊙ (U_X ⊗ a_{Y,X,Y})`. -/
abbrev s14Src : X ⊗ Y ⟶ X ⊗ (Y ⊗ (X ⊗ Y)) :=
  (𝟙 X ⊗ₘ runitInv Y) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Y ⊗ₘ P))) ≫ (𝟙 X ⊗ₘ braid Y (Y ⊗ X)) ≫ (𝟙 X ⊗ₘ assoc Y X Y)

/-- The word after s14: `(U_X ⊗ (L•_Y ⊙ (E ⊗ U_Y) ⊙ a_{Y,X,Y})) ⊙ (U_X ⊗ (U_Y ⊗ (P ⊗ U_Y)))`. -/
abbrev s14Tgt : X ⊗ Y ⟶ X ⊗ (Y ⊗ (X ⊗ Y)) :=
  (𝟙 X ⊗ₘ (lunitInv Y ≫ (E ⊗ₘ 𝟙 Y) ≫ assoc Y X Y)) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (P ⊗ₘ 𝟙 Y)))

/-- `conn'`'s cell s14 (the iso of `connRCore`'s last cell, generic): the five factors merged under `U_X ⊗ −`, inside it
`braidNat (𝟙 Y) (U_Y ⊗ P)`, `braidNat (𝟙 Y) E`, `braidUnitInvZeta Y`, `assocNat (𝟙 Y) P (𝟙 Y)`, then the two factors split. -/
def s14Big : s14Src X Y E P ≅ s14Tgt X Y E P :=
  (whiskerLeftIso (𝟙 X ⊗ₘ runitInv Y) (whiskerLeftIso (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) (whiskerLeftIso (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Y ⊗ₘ P))) (tensorLeftComp X (braid Y (Y ⊗ X)) (assoc Y X Y)) ≪≫ tensorLeftComp X (𝟙 Y ⊗ₘ (𝟙 Y ⊗ₘ P)) (braid Y (Y ⊗ X) ≫ assoc Y X Y)) ≪≫ tensorLeftComp X (𝟙 Y ⊗ₘ E) ((𝟙 Y ⊗ₘ (𝟙 Y ⊗ₘ P)) ≫ braid Y (Y ⊗ X) ≫ assoc Y X Y)) ≪≫ (tensorLeftComp X (runitInv Y) ((𝟙 Y ⊗ₘ E) ≫ (𝟙 Y ⊗ₘ (𝟙 Y ⊗ₘ P)) ≫ braid Y (Y ⊗ X) ≫ assoc Y X Y) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) (Iso.refl _ ≪⊗≫ (whiskerLeftIso (runitInv Y ≫ (𝟙 Y ⊗ₘ E)) (whiskerRightIso (braidNat (𝟙 Y) (𝟙 Y ⊗ₘ P)) (assoc Y X Y)) ≪⊗≫ whiskerLeftIso (runitInv Y) (whiskerRightIso (braidNat (𝟙 Y) E) ((((𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ assoc Y X Y)) ≪⊗≫ whiskerRightIso (braidUnitInvZeta Y) ((E ⊗ₘ 𝟙 Y) ≫ (((𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ assoc Y X Y) ≪⊗≫ whiskerLeftIso (lunitInv Y ≫ (E ⊗ₘ 𝟙 Y)) (assocNat (𝟙 Y) P (𝟙 Y)) ≪⊗≫ Iso.refl _))) ≪≫ (tensorLeftComp X (lunitInv Y ≫ (E ⊗ₘ 𝟙 Y) ≫ assoc Y X Y) (𝟙 Y ⊗ₘ (P ⊗ₘ 𝟙 Y))).symm))

/-- The same cell in two-factor form: each inner cell between its own pair of tensorators (`glue4`'s last cell and the
last seven cells of `braidCreationPassL`). -/
noncomputable def s14Split : s14Src X Y E P ⟶ s14Tgt X Y E P :=
  𝟙 (s14Src X Y E P) ⊗≫
    ((𝟙 X ⊗ₘ runitInv Y) ◁ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) ◁ (((tensorLeftComp X (𝟙 Y ⊗ₘ (𝟙 Y ⊗ₘ P)) (braid Y (Y ⊗ X))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (braidNat (𝟙 Y) (𝟙 Y ⊗ₘ P)).hom) ≫ (tensorLeftComp X (braid Y (Y ⊗ X)) ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)).inv) ▷ (𝟙 X ⊗ₘ assoc Y X Y)))) ⊗≫
    ((𝟙 X ⊗ₘ runitInv Y) ◁ ((tensorLeftComp X (𝟙 Y ⊗ₘ E) (braid Y (Y ⊗ X))).hom ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Y X Y)))) ⊗≫
    ((𝟙 X ⊗ₘ runitInv Y) ◁ (((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) (braidNat (𝟙 Y) E))).hom ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Y X Y)))) ⊗≫
    ((𝟙 X ⊗ₘ runitInv Y) ◁ ((tensorLeftComp X (braid Y (unitObj B)) (E ⊗ₘ 𝟙 Y)).inv ▷ ((𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Y X Y)))) ⊗≫
    ((tensorLeftComp X (runitInv Y) (braid Y (unitObj B))).hom ▷ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Y X Y))) ⊗≫
    (((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) (braidUnitInvZeta Y))).hom ▷ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Y X Y))) ⊗≫
    ((𝟙 X ⊗ₘ lunitInv Y) ◁ ((𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ (tensorLeftComp X ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y) (assoc Y X Y) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) (assocNat (𝟙 Y) P (𝟙 Y))) ≪≫ (tensorLeftComp X (assoc Y X Y) (𝟙 Y ⊗ₘ (P ⊗ₘ 𝟙 Y))).symm).hom)) ⊗≫
    ((tensorLeftComp₃ X (lunitInv Y) (E ⊗ₘ 𝟙 Y) (assoc Y X Y)).hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (P ⊗ₘ 𝟙 Y)))) ⊗≫
    𝟙 (s14Tgt X Y E P)

/-- Step 0 of `s14_split`: the five-factor merge `M5` of `s14Big` reaches `U_X ⊗ (r• ⊙ (U ⊗ E) ⊙ (U ⊗ (U ⊗ P)) ⊙ b ⊙ a)`. -/
noncomputable def s14M5 : s14Src X Y E P ⟶ 𝟙 X ⊗ₘ (runitInv Y ≫ (𝟙 Y ⊗ₘ E) ≫ (𝟙 Y ⊗ₘ (𝟙 Y ⊗ₘ P)) ≫ braid Y (Y ⊗ X) ≫ assoc Y X Y) :=
  (𝟙 X ⊗ₘ runitInv Y) ◁ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) ◁ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Y ⊗ₘ P))) ◁ (tensorLeftComp X (braid Y (Y ⊗ X)) (assoc Y X Y)).hom ≫
      (tensorLeftComp X (𝟙 Y ⊗ₘ (𝟙 Y ⊗ₘ P)) (braid Y (Y ⊗ X) ≫ assoc Y X Y)).hom) ≫
    (tensorLeftComp X (𝟙 Y ⊗ₘ E) ((𝟙 Y ⊗ₘ (𝟙 Y ⊗ₘ P)) ≫ braid Y (Y ⊗ X) ≫ assoc Y X Y)).hom) ≫
    (tensorLeftComp X (runitInv Y) ((𝟙 Y ⊗ₘ E) ≫ (𝟙 Y ⊗ₘ (𝟙 Y ⊗ₘ P)) ≫ braid Y (Y ⊗ X) ≫ assoc Y X Y)).hom

/-- The inner 2-cell of s14 (in `B(Y, Y ⊗ (X ⊗ Y))`). -/
noncomputable def s14Phi : runitInv Y ≫ (𝟙 Y ⊗ₘ E) ≫ (𝟙 Y ⊗ₘ (𝟙 Y ⊗ₘ P)) ≫ braid Y (Y ⊗ X) ≫ assoc Y X Y ⟶
    (lunitInv Y ≫ (E ⊗ₘ 𝟙 Y) ≫ assoc Y X Y) ≫ (𝟙 Y ⊗ₘ (P ⊗ₘ 𝟙 Y)) :=
  (Iso.refl _ ≪⊗≫ (whiskerLeftIso (runitInv Y ≫ (𝟙 Y ⊗ₘ E)) (whiskerRightIso (braidNat (𝟙 Y) (𝟙 Y ⊗ₘ P)) (assoc Y X Y)) ≪⊗≫ whiskerLeftIso (runitInv Y) (whiskerRightIso (braidNat (𝟙 Y) E) ((((𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ assoc Y X Y)) ≪⊗≫ whiskerRightIso (braidUnitInvZeta Y) ((E ⊗ₘ 𝟙 Y) ≫ (((𝟙 Y ⊗ₘ P)) ⊗ₘ 𝟙 Y) ≫ assoc Y X Y) ≪⊗≫ whiskerLeftIso (lunitInv Y ≫ (E ⊗ₘ 𝟙 Y)) (assocNat (𝟙 Y) P (𝟙 Y)) ≪⊗≫ Iso.refl _)).hom

theorem s14Big_hom : (s14Big X Y E P).hom = s14M5 X Y E P ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ s14Phi X Y E P) ≫
    (tensorLeftComp X (lunitInv Y ≫ (E ⊗ₘ 𝟙 Y) ≫ assoc Y X Y) (𝟙 Y ⊗ₘ (P ⊗ₘ 𝟙 Y))).inv := by
  simp only [s14Big, s14M5, s14Phi, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc]


/-! ### The inner cell of s14 with its associators written out -/

/-- The inner cell of s14 as a plain chain: the four cells and the associators between them. -/
noncomputable def s14Phi' : runitInv Y ≫ (𝟙 Y ⊗ₘ E) ≫ (𝟙 Y ⊗ₘ (𝟙 Y ⊗ₘ P)) ≫ braid Y (Y ⊗ X) ≫ assoc Y X Y ⟶ (lunitInv Y ≫ (E ⊗ₘ 𝟙 Y) ≫ assoc Y X Y) ≫ (𝟙 Y ⊗ₘ (P ⊗ₘ 𝟙 Y)) :=
  (α_ (runitInv Y) (𝟙 Y ⊗ₘ E) ((𝟙 Y ⊗ₘ (𝟙 Y ⊗ₘ P)) ≫ (braid Y (Y ⊗ X) ≫ assoc Y X Y))).inv ≫ (runitInv Y ≫ (𝟙 Y ⊗ₘ E)) ◁ (α_ (𝟙 Y ⊗ₘ (𝟙 Y ⊗ₘ P)) (braid Y (Y ⊗ X)) (assoc Y X Y)).inv ≫
    ((runitInv Y ≫ (𝟙 Y ⊗ₘ E)) ◁ ((braidNat (𝟙 Y) (𝟙 Y ⊗ₘ P)).hom ▷ assoc Y X Y)) ≫ (runitInv Y ≫ (𝟙 Y ⊗ₘ E)) ◁ (α_ (braid Y (Y ⊗ X)) ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y) (assoc Y X Y)).hom ≫ (α_ (runitInv Y) (𝟙 Y ⊗ₘ E) (braid Y (Y ⊗ X) ≫ (((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y) ≫ assoc Y X Y))).hom ≫
    runitInv Y ◁ (α_ (𝟙 Y ⊗ₘ E) (braid Y (Y ⊗ X)) (((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y) ≫ assoc Y X Y)).inv ≫ (runitInv Y ◁ ((braidNat (𝟙 Y) E).hom ▷ (((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y) ≫ assoc Y X Y))) ≫ runitInv Y ◁ (α_ (braid Y (unitObj B)) (E ⊗ₘ 𝟙 Y) (((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y) ≫ assoc Y X Y)).hom ≫
    (α_ (runitInv Y) (braid Y (unitObj B)) ((E ⊗ₘ 𝟙 Y) ≫ (((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y) ≫ assoc Y X Y))).inv ≫ ((braidUnitInvZeta Y).hom ▷ ((E ⊗ₘ 𝟙 Y) ≫ (((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y) ≫ assoc Y X Y))) ≫ (α_ (lunitInv Y) (E ⊗ₘ 𝟙 Y) (((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y) ≫ assoc Y X Y)).inv ≫
    ((lunitInv Y ≫ (E ⊗ₘ 𝟙 Y)) ◁ (assocNat (𝟙 Y) P (𝟙 Y)).hom) ≫ (α_ (lunitInv Y) (E ⊗ₘ 𝟙 Y) (assoc Y X Y ≫ (𝟙 Y ⊗ₘ (P ⊗ₘ 𝟙 Y)))).hom ≫ lunitInv Y ◁ (α_ (E ⊗ₘ 𝟙 Y) (assoc Y X Y) (𝟙 Y ⊗ₘ (P ⊗ₘ 𝟙 Y))).inv ≫ (α_ (lunitInv Y) ((E ⊗ₘ 𝟙 Y) ≫ assoc Y X Y) (𝟙 Y ⊗ₘ (P ⊗ₘ 𝟙 Y))).inv

theorem s14Phi_eq : s14Phi X Y E P = s14Phi' X Y E P := by
  simp only [s14Phi, s14Phi', bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory


/-! ### The walk -/

section Walk

set_option quotPrecheck false

local notation "r₀" => runitInv Y
local notation "e₀" => (𝟙 Y ⊗ₘ E)
local notation "p₀" => (𝟙 Y ⊗ₘ (𝟙 Y ⊗ₘ P))
local notation "b₀" => braid Y (Y ⊗ X)
local notation "a₀" => assoc Y X Y
local notation "p₁" => ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y)
local notation "b₁" => braid Y (unitObj B)
local notation "e₁" => (E ⊗ₘ 𝟙 Y)
local notation "l₀" => lunitInv Y
local notation "q₀" => (𝟙 Y ⊗ₘ (P ⊗ₘ 𝟙 Y))
local notation "R₀" => (𝟙 X ⊗ₘ runitInv Y)
local notation "E₀" => (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E))
local notation "P₀" => (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Y ⊗ₘ P)))
local notation "B₀" => (𝟙 X ⊗ₘ braid Y (Y ⊗ X))
local notation "A₀" => (𝟙 X ⊗ₘ assoc Y X Y)
local notation "P₁" => (𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ P) ⊗ₘ 𝟙 Y))
local notation "B₁" => (𝟙 X ⊗ₘ braid Y (unitObj B))
local notation "E₁" => (𝟙 X ⊗ₘ (E ⊗ₘ 𝟙 Y))
local notation "L₀" => (𝟙 X ⊗ₘ lunitInv Y)
local notation "Q₀" => (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (P ⊗ₘ 𝟙 Y)))
local notation "𝒯" => tensorLeftComp X
local notation:max "𝔽" θ:max => (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ θ)
local notation "βP" => (braidNat (𝟙 Y) (𝟙 Y ⊗ₘ P)).hom
local notation "βE" => (braidNat (𝟙 Y) E).hom
local notation "ζ₀" => (braidUnitInvZeta Y).hom
local notation "αP" => (assocNat (𝟙 Y) P (𝟙 Y)).hom

/-- The five-factor merge with its outer group split. -/
theorem s14M5_eq : s14M5 X Y E P =
    R₀ ◁ (E₀ ◁ (P₀ ◁ (𝒯 b₀ a₀).hom ≫ (𝒯 p₀ (b₀ ≫ a₀)).hom)) ≫ R₀ ◁ (𝒯 e₀ (p₀ ≫ b₀ ≫ a₀)).hom ≫
      (𝒯 r₀ (e₀ ≫ p₀ ≫ b₀ ≫ a₀)).hom := by
  simp only [s14M5, whiskerLeft_comp, Category.assoc]

/-- c1: `α⁻¹_{r,e,X₁}`. -/
@[reassoc] theorem s14_S1 : s14M5 X Y E P ≫ 𝔽 (α_ r₀ e₀ (p₀ ≫ b₀ ≫ a₀)).inv =
    R₀ ◁ (E₀ ◁ (P₀ ◁ (𝒯 b₀ a₀).hom ≫ (𝒯 p₀ (b₀ ≫ a₀)).hom)) ≫
      (α_ R₀ E₀ (𝟙 X ⊗ₘ (p₀ ≫ b₀ ≫ a₀))).inv ≫ (𝒯 r₀ e₀).hom ▷ (𝟙 X ⊗ₘ (p₀ ≫ b₀ ≫ a₀)) ≫
      (𝒯 (r₀ ≫ e₀) (p₀ ≫ b₀ ≫ a₀)).hom := by
  rw [s14M5_eq]
  simp only [Category.assoc]
  rw [s14_mai, whiskerLeft_hom_inv_assoc]

/-- c2: `(r ⊙ e) ◁ α⁻¹_{p,b,a}`. -/
@[reassoc] theorem s14_S2 :
    (R₀ ◁ (E₀ ◁ (P₀ ◁ (𝒯 b₀ a₀).hom ≫ (𝒯 p₀ (b₀ ≫ a₀)).hom)) ≫
      (α_ R₀ E₀ (𝟙 X ⊗ₘ (p₀ ≫ b₀ ≫ a₀))).inv ≫ (𝒯 r₀ e₀).hom ▷ (𝟙 X ⊗ₘ (p₀ ≫ b₀ ≫ a₀)) ≫
      (𝒯 (r₀ ≫ e₀) (p₀ ≫ b₀ ≫ a₀)).hom) ≫ 𝔽 ((r₀ ≫ e₀) ◁ (α_ p₀ b₀ a₀).inv) =
    R₀ ◁ (E₀ ◁ ((α_ P₀ B₀ A₀).inv ≫ (𝒯 p₀ b₀).hom ▷ A₀ ≫ (𝒯 (p₀ ≫ b₀) a₀).hom)) ≫
      (α_ R₀ E₀ (𝟙 X ⊗ₘ ((p₀ ≫ b₀) ≫ a₀))).inv ≫ (𝒯 r₀ e₀).hom ▷ (𝟙 X ⊗ₘ ((p₀ ≫ b₀) ≫ a₀)) ≫
      (𝒯 (r₀ ≫ e₀) ((p₀ ≫ b₀) ≫ a₀)).hom := by
  simp only [Category.assoc]
  rw [s14_mwl, s14_pullg_assoc]
  simp only [Category.assoc]
  rw [s14_mai, whiskerLeft_hom_inv_assoc]

/-- c3: `(r ⊙ e) ◁ (βP ▷ a)`. -/
@[reassoc] theorem s14_S3 :
    (R₀ ◁ (E₀ ◁ ((α_ P₀ B₀ A₀).inv ≫ (𝒯 p₀ b₀).hom ▷ A₀ ≫ (𝒯 (p₀ ≫ b₀) a₀).hom)) ≫
      (α_ R₀ E₀ (𝟙 X ⊗ₘ ((p₀ ≫ b₀) ≫ a₀))).inv ≫ (𝒯 r₀ e₀).hom ▷ (𝟙 X ⊗ₘ ((p₀ ≫ b₀) ≫ a₀)) ≫
      (𝒯 (r₀ ≫ e₀) ((p₀ ≫ b₀) ≫ a₀)).hom) ≫ 𝔽 ((r₀ ≫ e₀) ◁ (βP ▷ a₀)) =
    R₀ ◁ (E₀ ◁ ((α_ P₀ B₀ A₀).inv ≫ (𝒯 p₀ b₀).hom ▷ A₀ ≫ 𝔽 βP ▷ A₀ ≫ (𝒯 (b₀ ≫ p₁) a₀).hom)) ≫
      (α_ R₀ E₀ (𝟙 X ⊗ₘ ((b₀ ≫ p₁) ≫ a₀))).inv ≫ (𝒯 r₀ e₀).hom ▷ (𝟙 X ⊗ₘ ((b₀ ≫ p₁) ≫ a₀)) ≫
      (𝒯 (r₀ ≫ e₀) ((b₀ ≫ p₁) ≫ a₀)).hom := by
  simp only [Category.assoc]
  rw [s14_mwl, s14_pullg_assoc]
  simp only [Category.assoc]
  rw [s14_mwr]

/-- c4: `(r ⊙ e) ◁ α_{b,p',a}`. -/
@[reassoc] theorem s14_S4 :
    (R₀ ◁ (E₀ ◁ ((α_ P₀ B₀ A₀).inv ≫ (𝒯 p₀ b₀).hom ▷ A₀ ≫ 𝔽 βP ▷ A₀ ≫ (𝒯 (b₀ ≫ p₁) a₀).hom)) ≫
      (α_ R₀ E₀ (𝟙 X ⊗ₘ ((b₀ ≫ p₁) ≫ a₀))).inv ≫ (𝒯 r₀ e₀).hom ▷ (𝟙 X ⊗ₘ ((b₀ ≫ p₁) ≫ a₀)) ≫
      (𝒯 (r₀ ≫ e₀) ((b₀ ≫ p₁) ≫ a₀)).hom) ≫ 𝔽 ((r₀ ≫ e₀) ◁ (α_ b₀ p₁ a₀).hom) =
    R₀ ◁ (E₀ ◁ ((α_ P₀ B₀ A₀).inv ≫ (𝒯 p₀ b₀).hom ▷ A₀ ≫ 𝔽 βP ▷ A₀ ≫ (𝒯 b₀ p₁).inv ▷ A₀ ≫
        (α_ B₀ P₁ A₀).hom ≫ B₀ ◁ (𝒯 p₁ a₀).hom ≫ (𝒯 b₀ (p₁ ≫ a₀)).hom)) ≫
      (α_ R₀ E₀ (𝟙 X ⊗ₘ (b₀ ≫ p₁ ≫ a₀))).inv ≫ (𝒯 r₀ e₀).hom ▷ (𝟙 X ⊗ₘ (b₀ ≫ p₁ ≫ a₀)) ≫
      (𝒯 (r₀ ≫ e₀) (b₀ ≫ p₁ ≫ a₀)).hom := by
  simp only [Category.assoc]
  rw [s14_mwl, s14_pullg_assoc]
  simp only [Category.assoc]
  rw [s14_mah]

/-- c5: `α_{r,e,X₄}`. -/
@[reassoc] theorem s14_S5 :
    (R₀ ◁ (E₀ ◁ ((α_ P₀ B₀ A₀).inv ≫ (𝒯 p₀ b₀).hom ▷ A₀ ≫ 𝔽 βP ▷ A₀ ≫ (𝒯 b₀ p₁).inv ▷ A₀ ≫
        (α_ B₀ P₁ A₀).hom ≫ B₀ ◁ (𝒯 p₁ a₀).hom ≫ (𝒯 b₀ (p₁ ≫ a₀)).hom)) ≫
      (α_ R₀ E₀ (𝟙 X ⊗ₘ (b₀ ≫ p₁ ≫ a₀))).inv ≫ (𝒯 r₀ e₀).hom ▷ (𝟙 X ⊗ₘ (b₀ ≫ p₁ ≫ a₀)) ≫
      (𝒯 (r₀ ≫ e₀) (b₀ ≫ p₁ ≫ a₀)).hom) ≫ 𝔽 (α_ r₀ e₀ (b₀ ≫ p₁ ≫ a₀)).hom =
    R₀ ◁ (E₀ ◁ ((α_ P₀ B₀ A₀).inv ≫ (𝒯 p₀ b₀).hom ▷ A₀ ≫ 𝔽 βP ▷ A₀ ≫ (𝒯 b₀ p₁).inv ▷ A₀ ≫
        (α_ B₀ P₁ A₀).hom ≫ B₀ ◁ (𝒯 p₁ a₀).hom ≫ (𝒯 b₀ (p₁ ≫ a₀)).hom)) ≫
      R₀ ◁ (𝒯 e₀ (b₀ ≫ p₁ ≫ a₀)).hom ≫ (𝒯 r₀ (e₀ ≫ b₀ ≫ p₁ ≫ a₀)).hom := by
  simp only [Category.assoc]
  rw [s14_mah, hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc]

/-- c6: `r ◁ α⁻¹_{e,b,p'⊙a}`. -/
@[reassoc] theorem s14_S6 :
    R₀ ◁ (E₀ ◁ ((α_ P₀ B₀ A₀).inv ≫ (𝒯 p₀ b₀).hom ▷ A₀ ≫ 𝔽 βP ▷ A₀ ≫ (𝒯 b₀ p₁).inv ▷ A₀ ≫
        (α_ B₀ P₁ A₀).hom ≫ B₀ ◁ (𝒯 p₁ a₀).hom ≫ (𝒯 b₀ (p₁ ≫ a₀)).hom)) ≫
      R₀ ◁ (𝒯 e₀ (b₀ ≫ p₁ ≫ a₀)).hom ≫ (𝒯 r₀ (e₀ ≫ b₀ ≫ p₁ ≫ a₀)).hom ≫ 𝔽 (r₀ ◁ (α_ e₀ b₀ (p₁ ≫ a₀)).inv) =
    R₀ ◁ (E₀ ◁ ((α_ P₀ B₀ A₀).inv ≫ (𝒯 p₀ b₀).hom ▷ A₀ ≫ 𝔽 βP ▷ A₀ ≫ (𝒯 b₀ p₁).inv ▷ A₀ ≫
        (α_ B₀ P₁ A₀).hom ≫ B₀ ◁ (𝒯 p₁ a₀).hom) ≫
      (α_ E₀ B₀ (𝟙 X ⊗ₘ (p₁ ≫ a₀))).inv ≫ (𝒯 e₀ b₀).hom ▷ (𝟙 X ⊗ₘ (p₁ ≫ a₀)) ≫ (𝒯 (e₀ ≫ b₀) (p₁ ≫ a₀)).hom) ≫
      (𝒯 r₀ ((e₀ ≫ b₀) ≫ p₁ ≫ a₀)).hom := by
  simp only [Category.assoc]
  rw [s14_mwl, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc]
  simp only [Category.assoc]
  rw [s14_mai, ← whiskerLeft_comp_assoc]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The merge `T(p', a)` pushed out of the `E₀`-group into the merged context (`s14_pull₁` backwards). -/
@[reassoc] theorem s14_S6' :
    R₀ ◁ (E₀ ◁ ((α_ P₀ B₀ A₀).inv ≫ (𝒯 p₀ b₀).hom ▷ A₀ ≫ 𝔽 βP ▷ A₀ ≫ (𝒯 b₀ p₁).inv ▷ A₀ ≫
        (α_ B₀ P₁ A₀).hom ≫ B₀ ◁ (𝒯 p₁ a₀).hom) ≫
      (α_ E₀ B₀ (𝟙 X ⊗ₘ (p₁ ≫ a₀))).inv ≫ (𝒯 e₀ b₀).hom ▷ (𝟙 X ⊗ₘ (p₁ ≫ a₀)) ≫ (𝒯 (e₀ ≫ b₀) (p₁ ≫ a₀)).hom) ≫
      (𝒯 r₀ ((e₀ ≫ b₀) ≫ p₁ ≫ a₀)).hom =
    R₀ ◁ (E₀ ◁ (α_ P₀ B₀ A₀).inv) ≫ R₀ ◁ (E₀ ◁ ((𝒯 p₀ b₀).hom ▷ A₀)) ≫ R₀ ◁ (E₀ ◁ (𝔽 βP ▷ A₀)) ≫
      R₀ ◁ (E₀ ◁ ((𝒯 b₀ p₁).inv ▷ A₀)) ≫ R₀ ◁ (E₀ ◁ (α_ B₀ P₁ A₀).hom) ≫ R₀ ◁ (α_ E₀ B₀ (P₁ ≫ A₀)).inv ≫
      R₀ ◁ ((𝒯 e₀ b₀).hom ▷ (P₁ ≫ A₀)) ≫ R₀ ◁ ((𝟙 X ⊗ₘ (e₀ ≫ b₀)) ◁ (𝒯 p₁ a₀).hom) ≫
      R₀ ◁ (𝒯 (e₀ ≫ b₀) (p₁ ≫ a₀)).hom ≫ (𝒯 r₀ ((e₀ ≫ b₀) ≫ p₁ ≫ a₀)).hom := by
  simp only [whiskerLeft_comp, Category.assoc]
  rw [← s14_pull₁_assoc]

/-- c7: `r ◁ (βE ▷ (p' ⊙ a))`. -/
@[reassoc] theorem s14_S7 :
    R₀ ◁ (E₀ ◁ (α_ P₀ B₀ A₀).inv) ≫ R₀ ◁ (E₀ ◁ ((𝒯 p₀ b₀).hom ▷ A₀)) ≫ R₀ ◁ (E₀ ◁ (𝔽 βP ▷ A₀)) ≫
      R₀ ◁ (E₀ ◁ ((𝒯 b₀ p₁).inv ▷ A₀)) ≫ R₀ ◁ (E₀ ◁ (α_ B₀ P₁ A₀).hom) ≫ R₀ ◁ (α_ E₀ B₀ (P₁ ≫ A₀)).inv ≫
      R₀ ◁ ((𝒯 e₀ b₀).hom ▷ (P₁ ≫ A₀)) ≫ R₀ ◁ ((𝟙 X ⊗ₘ (e₀ ≫ b₀)) ◁ (𝒯 p₁ a₀).hom) ≫
      R₀ ◁ (𝒯 (e₀ ≫ b₀) (p₁ ≫ a₀)).hom ≫ (𝒯 r₀ ((e₀ ≫ b₀) ≫ p₁ ≫ a₀)).hom ≫ 𝔽 (r₀ ◁ (βE ▷ (p₁ ≫ a₀))) =
    R₀ ◁ (E₀ ◁ (α_ P₀ B₀ A₀).inv) ≫ R₀ ◁ (E₀ ◁ ((𝒯 p₀ b₀).hom ▷ A₀)) ≫ R₀ ◁ (E₀ ◁ (𝔽 βP ▷ A₀)) ≫
      R₀ ◁ (E₀ ◁ ((𝒯 b₀ p₁).inv ▷ A₀)) ≫ R₀ ◁ (E₀ ◁ (α_ B₀ P₁ A₀).hom) ≫ R₀ ◁ (α_ E₀ B₀ (P₁ ≫ A₀)).inv ≫
      R₀ ◁ ((𝒯 e₀ b₀).hom ▷ (P₁ ≫ A₀)) ≫ R₀ ◁ (𝔽 βE ▷ (P₁ ≫ A₀)) ≫ R₀ ◁ ((𝟙 X ⊗ₘ (b₁ ≫ e₁)) ◁ (𝒯 p₁ a₀).hom) ≫
      R₀ ◁ (𝒯 (b₁ ≫ e₁) (p₁ ≫ a₀)).hom ≫ (𝒯 r₀ ((b₁ ≫ e₁) ≫ p₁ ≫ a₀)).hom := by
  simp only [Category.assoc]
  rw [s14_mwl, s14_mwr₁_assoc, s14_exch₁_assoc]

/-- c8: `r ◁ α_{b_I,E1,p'⊙a}`. -/
@[reassoc] theorem s14_S8 :
    R₀ ◁ (E₀ ◁ (α_ P₀ B₀ A₀).inv) ≫ R₀ ◁ (E₀ ◁ ((𝒯 p₀ b₀).hom ▷ A₀)) ≫ R₀ ◁ (E₀ ◁ (𝔽 βP ▷ A₀)) ≫
      R₀ ◁ (E₀ ◁ ((𝒯 b₀ p₁).inv ▷ A₀)) ≫ R₀ ◁ (E₀ ◁ (α_ B₀ P₁ A₀).hom) ≫ R₀ ◁ (α_ E₀ B₀ (P₁ ≫ A₀)).inv ≫
      R₀ ◁ ((𝒯 e₀ b₀).hom ▷ (P₁ ≫ A₀)) ≫ R₀ ◁ (𝔽 βE ▷ (P₁ ≫ A₀)) ≫ R₀ ◁ ((𝟙 X ⊗ₘ (b₁ ≫ e₁)) ◁ (𝒯 p₁ a₀).hom) ≫
      R₀ ◁ (𝒯 (b₁ ≫ e₁) (p₁ ≫ a₀)).hom ≫ (𝒯 r₀ ((b₁ ≫ e₁) ≫ p₁ ≫ a₀)).hom ≫ 𝔽 (r₀ ◁ (α_ b₁ e₁ (p₁ ≫ a₀)).hom) =
    R₀ ◁ (E₀ ◁ (α_ P₀ B₀ A₀).inv) ≫ R₀ ◁ (E₀ ◁ ((𝒯 p₀ b₀).hom ▷ A₀)) ≫ R₀ ◁ (E₀ ◁ (𝔽 βP ▷ A₀)) ≫
      R₀ ◁ (E₀ ◁ ((𝒯 b₀ p₁).inv ▷ A₀)) ≫ R₀ ◁ (E₀ ◁ (α_ B₀ P₁ A₀).hom) ≫ R₀ ◁ (α_ E₀ B₀ (P₁ ≫ A₀)).inv ≫
      R₀ ◁ ((𝒯 e₀ b₀).hom ▷ (P₁ ≫ A₀)) ≫ R₀ ◁ (𝔽 βE ▷ (P₁ ≫ A₀)) ≫ R₀ ◁ ((𝒯 b₁ e₁).inv ▷ (P₁ ≫ A₀)) ≫
      R₀ ◁ (α_ B₁ E₁ (P₁ ≫ A₀)).hom ≫ R₀ ◁ (B₁ ◁ (E₁ ◁ (𝒯 p₁ a₀).hom)) ≫ R₀ ◁ (B₁ ◁ (𝒯 e₁ (p₁ ≫ a₀)).hom) ≫
      R₀ ◁ (𝒯 b₁ (e₁ ≫ p₁ ≫ a₀)).hom ≫ (𝒯 r₀ (b₁ ≫ e₁ ≫ p₁ ≫ a₀)).hom := by
  simp only [Category.assoc]
  rw [s14_mwl, s14_mah₁_assoc, s14_exch₁_assoc, s14_anat₁_assoc]

/-- The prefix of the walk after c9: the `βP` block, the `βE` block, the merge `T(r, b_I)`. -/
noncomputable def s14Pre : R₀ ≫ E₀ ≫ P₀ ≫ B₀ ≫ A₀ ⟶ (𝟙 X ⊗ₘ (r₀ ≫ b₁)) ≫ E₁ ≫ P₁ ≫ A₀ :=
  R₀ ◁ (E₀ ◁ (α_ P₀ B₀ A₀).inv) ≫ R₀ ◁ (E₀ ◁ ((𝒯 p₀ b₀).hom ▷ A₀)) ≫ R₀ ◁ (E₀ ◁ (𝔽 βP ▷ A₀)) ≫
    R₀ ◁ (E₀ ◁ ((𝒯 b₀ p₁).inv ▷ A₀)) ≫ R₀ ◁ (E₀ ◁ (α_ B₀ P₁ A₀).hom) ≫ R₀ ◁ (α_ E₀ B₀ (P₁ ≫ A₀)).inv ≫
    R₀ ◁ ((𝒯 e₀ b₀).hom ▷ (P₁ ≫ A₀)) ≫ R₀ ◁ (𝔽 βE ▷ (P₁ ≫ A₀)) ≫ R₀ ◁ ((𝒯 b₁ e₁).inv ▷ (P₁ ≫ A₀)) ≫
    R₀ ◁ (α_ B₁ E₁ (P₁ ≫ A₀)).hom ≫ (α_ R₀ B₁ (E₁ ≫ P₁ ≫ A₀)).inv ≫ (𝒯 r₀ b₁).hom ▷ (E₁ ≫ P₁ ≫ A₀)

/-- c9: `α⁻¹_{r,b_I,Z₁}`. -/
@[reassoc] theorem s14_S9 :
    R₀ ◁ (E₀ ◁ (α_ P₀ B₀ A₀).inv) ≫ R₀ ◁ (E₀ ◁ ((𝒯 p₀ b₀).hom ▷ A₀)) ≫ R₀ ◁ (E₀ ◁ (𝔽 βP ▷ A₀)) ≫
      R₀ ◁ (E₀ ◁ ((𝒯 b₀ p₁).inv ▷ A₀)) ≫ R₀ ◁ (E₀ ◁ (α_ B₀ P₁ A₀).hom) ≫ R₀ ◁ (α_ E₀ B₀ (P₁ ≫ A₀)).inv ≫
      R₀ ◁ ((𝒯 e₀ b₀).hom ▷ (P₁ ≫ A₀)) ≫ R₀ ◁ (𝔽 βE ▷ (P₁ ≫ A₀)) ≫ R₀ ◁ ((𝒯 b₁ e₁).inv ▷ (P₁ ≫ A₀)) ≫
      R₀ ◁ (α_ B₁ E₁ (P₁ ≫ A₀)).hom ≫ R₀ ◁ (B₁ ◁ (E₁ ◁ (𝒯 p₁ a₀).hom)) ≫ R₀ ◁ (B₁ ◁ (𝒯 e₁ (p₁ ≫ a₀)).hom) ≫
      R₀ ◁ (𝒯 b₁ (e₁ ≫ p₁ ≫ a₀)).hom ≫ (𝒯 r₀ (b₁ ≫ e₁ ≫ p₁ ≫ a₀)).hom ≫ 𝔽 (α_ r₀ b₁ (e₁ ≫ p₁ ≫ a₀)).inv =
    s14Pre X Y E P ≫ (𝟙 X ⊗ₘ (r₀ ≫ b₁)) ◁ (E₁ ◁ (𝒯 p₁ a₀).hom) ≫ (𝟙 X ⊗ₘ (r₀ ≫ b₁)) ◁ (𝒯 e₁ (p₁ ≫ a₀)).hom ≫
      (𝒯 (r₀ ≫ b₁) (e₁ ≫ p₁ ≫ a₀)).hom := by
  simp only [s14Pre, Category.assoc]
  rw [s14_mai, whiskerLeft_hom_inv_assoc, ← s14_pull_assoc, ← s14_pull_assoc]

/-- c10: `ζ ▷ Z₁`. -/
@[reassoc] theorem s14_S10 :
    s14Pre X Y E P ≫ (𝟙 X ⊗ₘ (r₀ ≫ b₁)) ◁ (E₁ ◁ (𝒯 p₁ a₀).hom) ≫ (𝟙 X ⊗ₘ (r₀ ≫ b₁)) ◁ (𝒯 e₁ (p₁ ≫ a₀)).hom ≫
      (𝒯 (r₀ ≫ b₁) (e₁ ≫ p₁ ≫ a₀)).hom ≫ 𝔽 (ζ₀ ▷ (e₁ ≫ p₁ ≫ a₀)) =
    s14Pre X Y E P ≫ 𝔽 ζ₀ ▷ (E₁ ≫ P₁ ≫ A₀) ≫ L₀ ◁ (E₁ ◁ (𝒯 p₁ a₀).hom) ≫ L₀ ◁ (𝒯 e₁ (p₁ ≫ a₀)).hom ≫
      (𝒯 l₀ (e₁ ≫ p₁ ≫ a₀)).hom := by
  simp only [Category.assoc]
  rw [s14_mwr, whisker_exchange_assoc, whisker_exchange_assoc]

/-- c11: `α⁻¹_{l,E1,p'⊙a}`. -/
@[reassoc] theorem s14_S11 :
    s14Pre X Y E P ≫ 𝔽 ζ₀ ▷ (E₁ ≫ P₁ ≫ A₀) ≫ L₀ ◁ (E₁ ◁ (𝒯 p₁ a₀).hom) ≫ L₀ ◁ (𝒯 e₁ (p₁ ≫ a₀)).hom ≫
      (𝒯 l₀ (e₁ ≫ p₁ ≫ a₀)).hom ≫ 𝔽 (α_ l₀ e₁ (p₁ ≫ a₀)).inv =
    s14Pre X Y E P ≫ 𝔽 ζ₀ ▷ (E₁ ≫ P₁ ≫ A₀) ≫ L₀ ◁ (E₁ ◁ (𝒯 p₁ a₀).hom) ≫
      (α_ L₀ E₁ (𝟙 X ⊗ₘ (p₁ ≫ a₀))).inv ≫ (𝒯 l₀ e₁).hom ▷ (𝟙 X ⊗ₘ (p₁ ≫ a₀)) ≫ (𝒯 (l₀ ≫ e₁) (p₁ ≫ a₀)).hom := by
  simp only [Category.assoc]
  rw [s14_mai, whiskerLeft_hom_inv_assoc]

/-- c12: `(l ⊙ E1) ◁ αP`. -/
@[reassoc] theorem s14_S12 :
    s14Pre X Y E P ≫ 𝔽 ζ₀ ▷ (E₁ ≫ P₁ ≫ A₀) ≫ L₀ ◁ (E₁ ◁ (𝒯 p₁ a₀).hom) ≫
      (α_ L₀ E₁ (𝟙 X ⊗ₘ (p₁ ≫ a₀))).inv ≫ (𝒯 l₀ e₁).hom ▷ (𝟙 X ⊗ₘ (p₁ ≫ a₀)) ≫ (𝒯 (l₀ ≫ e₁) (p₁ ≫ a₀)).hom ≫
      𝔽 ((l₀ ≫ e₁) ◁ αP) =
    s14Pre X Y E P ≫ 𝔽 ζ₀ ▷ (E₁ ≫ P₁ ≫ A₀) ≫ L₀ ◁ (E₁ ◁ ((𝒯 p₁ a₀).hom ≫ 𝔽 αP)) ≫
      (α_ L₀ E₁ (𝟙 X ⊗ₘ (a₀ ≫ q₀))).inv ≫ (𝒯 l₀ e₁).hom ▷ (𝟙 X ⊗ₘ (a₀ ≫ q₀)) ≫ (𝒯 (l₀ ≫ e₁) (a₀ ≫ q₀)).hom := by
  simp only [Category.assoc]
  rw [s14_mwl, s14_pullg_assoc]

/-- c13: `α_{l,E1,a⊙q}`. -/
@[reassoc] theorem s14_S13 :
    s14Pre X Y E P ≫ 𝔽 ζ₀ ▷ (E₁ ≫ P₁ ≫ A₀) ≫ L₀ ◁ (E₁ ◁ ((𝒯 p₁ a₀).hom ≫ 𝔽 αP)) ≫
      (α_ L₀ E₁ (𝟙 X ⊗ₘ (a₀ ≫ q₀))).inv ≫ (𝒯 l₀ e₁).hom ▷ (𝟙 X ⊗ₘ (a₀ ≫ q₀)) ≫ (𝒯 (l₀ ≫ e₁) (a₀ ≫ q₀)).hom ≫
      𝔽 (α_ l₀ e₁ (a₀ ≫ q₀)).hom =
    s14Pre X Y E P ≫ 𝔽 ζ₀ ▷ (E₁ ≫ P₁ ≫ A₀) ≫ L₀ ◁ (E₁ ◁ ((𝒯 p₁ a₀).hom ≫ 𝔽 αP)) ≫
      L₀ ◁ (𝒯 e₁ (a₀ ≫ q₀)).hom ≫ (𝒯 l₀ (e₁ ≫ a₀ ≫ q₀)).hom := by
  simp only [Category.assoc]
  rw [s14_mah, hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc]

/-- c14: `l ◁ α⁻¹_{E1,a,q}`. -/
@[reassoc] theorem s14_S14 :
    s14Pre X Y E P ≫ 𝔽 ζ₀ ▷ (E₁ ≫ P₁ ≫ A₀) ≫ L₀ ◁ (E₁ ◁ ((𝒯 p₁ a₀).hom ≫ 𝔽 αP)) ≫
      L₀ ◁ (𝒯 e₁ (a₀ ≫ q₀)).hom ≫ (𝒯 l₀ (e₁ ≫ a₀ ≫ q₀)).hom ≫ 𝔽 (l₀ ◁ (α_ e₁ a₀ q₀).inv) =
    s14Pre X Y E P ≫ 𝔽 ζ₀ ▷ (E₁ ≫ P₁ ≫ A₀) ≫ L₀ ◁ (E₁ ◁ ((𝒯 p₁ a₀).hom ≫ 𝔽 αP ≫ (𝒯 a₀ q₀).inv)) ≫
      L₀ ◁ (α_ E₁ A₀ Q₀).inv ≫ L₀ ◁ ((𝒯 e₁ a₀).hom ▷ Q₀) ≫ L₀ ◁ (𝒯 (e₁ ≫ a₀) q₀).hom ≫
      (𝒯 l₀ ((e₁ ≫ a₀) ≫ q₀)).hom := by
  simp only [Category.assoc]
  rw [s14_mwl, s14_mai₁_assoc, s14_fold₂_assoc]
  simp only [Category.assoc]

/-- c15: `α⁻¹_{l,E1⊙a,q}`. -/
@[reassoc] theorem s14_S15 :
    s14Pre X Y E P ≫ 𝔽 ζ₀ ▷ (E₁ ≫ P₁ ≫ A₀) ≫ L₀ ◁ (E₁ ◁ ((𝒯 p₁ a₀).hom ≫ 𝔽 αP ≫ (𝒯 a₀ q₀).inv)) ≫
      L₀ ◁ (α_ E₁ A₀ Q₀).inv ≫ L₀ ◁ ((𝒯 e₁ a₀).hom ▷ Q₀) ≫ L₀ ◁ (𝒯 (e₁ ≫ a₀) q₀).hom ≫
      (𝒯 l₀ ((e₁ ≫ a₀) ≫ q₀)).hom ≫ 𝔽 (α_ l₀ (e₁ ≫ a₀) q₀).inv =
    s14Pre X Y E P ≫ 𝔽 ζ₀ ▷ (E₁ ≫ P₁ ≫ A₀) ≫ L₀ ◁ (E₁ ◁ ((𝒯 p₁ a₀).hom ≫ 𝔽 αP ≫ (𝒯 a₀ q₀).inv)) ≫
      L₀ ◁ (α_ E₁ A₀ Q₀).inv ≫ L₀ ◁ ((𝒯 e₁ a₀).hom ▷ Q₀) ≫ (α_ L₀ (𝟙 X ⊗ₘ (e₁ ≫ a₀)) Q₀).inv ≫
      (𝒯 l₀ (e₁ ≫ a₀)).hom ▷ Q₀ ≫ (𝒯 (l₀ ≫ e₁ ≫ a₀) q₀).hom := by
  simp only [Category.assoc]
  rw [s14_mai, whiskerLeft_hom_inv_assoc]

/-- s14 in the five-factor form is s14 in the two-factor form: the walk of the five-factor merge through the fifteen
cells of the inner 2-cell (`s14_S1`–`s14_S15`), then the bookkeeping. -/
theorem s14_split : (s14Big X Y E P).hom = s14Split X Y E P := by
  rw [s14Big_hom, s14Phi_eq]
  simp only [s14Phi']
  repeat rw [map₂_id_prod_comp]
  simp only [Category.assoc]
  rw [s14_S1_assoc, s14_S2_assoc, s14_S3_assoc, s14_S4_assoc, s14_S5_assoc, s14_S6_assoc, s14_S6'_assoc,
    s14_S7_assoc, s14_S8_assoc, s14_S9_assoc, s14_S10_assoc, s14_S11_assoc, s14_S12_assoc, s14_S13_assoc,
    s14_S14_assoc, s14_S15_assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [s14Pre, s14Split, tensorLeftComp₃, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Bicategory.whiskerLeft_comp,
    comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory


end Walk

end BraidedMonoidalBicategory


end Cattrace
