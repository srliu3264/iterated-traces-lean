import Cattrace.Bicategory.Monoidal.SlotUnitForms.FuseLift
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitLayer
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit
import Cattrace.Bicategory.Monoidal.NecklaceSlotOpenUnits
import Cattrace.Bicategory.Monoidal.NecklaceSlotMoveSinkSrc.TopSinkPastRows

/-!
# The rows of `slotTopInsert_sinkSrc` (G3; the mirror of `TopSinkPastRows`)

The insert kind's unit layer is the right unitor's INVERSE on the top pair (`slotUnitInsert Z : (U ⊗ R•) ⊙ (a• ⊙ (Z ⊗ U_I) ⊙ a) ≅ Z ⊙ (U ⊗ R•)`,
the squares `unitSqIns₁`, `R•`'s naturality at `Z`, `unitSqIns₃`); at the content `Z = F ⊙ S` it splits by `compNat_split` with the seam
axiom `rluSq_rluSqInv` (the right triangle identity of `L ⊣ L•` at `I`) into the unit forms `topSinkInsUnitSq F` and `topSrcInsUnitSq S`
(`slotUnitInsert_sinkSrc`). The three cells of the statement are written as 2×3 grids of squares (`slotTopInsert_eq_compNat`,
`srcEmptyPast_eq_compNat`, `sinkSrcSwapBelow_eq_compNat`; one whisker exchange each, `assocUnit_slotKappa`) and then as the pasting of
their unit row and event row (`slotTopInsert_eq`, `srcEmptyPast_eq`, `sinkSrcSwapBelow_eq`, through `compNat_squarePaste`). The openings
enter by `slotPast_sinkSrc_left` and `slotUnitInsert_sinkSrc_left`; the generic `topInsert_assembly` (any bicategory, one whisker exchange)
glues the rows into the statement's `≪⊗≫` form. `TopInsert.lean` then proves `slotTopInsert_sinkSrc` by one `rw` chain.
-/

universe w v u

set_option linter.unusedSimpArgs false

open CategoryTheory Bicategory

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- `L•_I ⊙ L_I ≅ U_I` (the counit of the adjoint equivalence `L` at `I`, with its type written out). -/
abbrev lunitCounitIsoI : lunitInv (unitObj B) ≫ lunit (unitObj B) ≅ 𝟙 (unitObj B) :=
  Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) (unitObj B)

theorem runitInvLunitCounit_eq :
    (runitInvLunitCounit : runitInv (unitObj B) ≫ lunit (unitObj B) ≅ 𝟙 (unitObj B)) =
      whiskerRightIso Swallowtail.lunitInvIsoRunitInv.symm (lunit (unitObj B)) ≪≫ lunitCounitIsoI := rfl

/-- The right triangle identity of `L ⊣ L•` at `I`, with typed unit and counit. -/
theorem lunit_right_triangle_I :
    (α_ (lunitInv (unitObj B)) (lunit (unitObj B)) (lunitInv (unitObj B))).hom ≫
        lunitInv (unitObj B) ◁ (lunitUnitIso' (unitObj B)).inv ≫ (ρ_ (lunitInv (unitObj B))).hom =
      lunitCounitIsoI.hom ▷ lunitInv (unitObj B) ≫ (λ_ (lunitInv (unitObj B))).hom :=
  CategoryTheory.Bicategory.Equivalence.right_triangle_hom' ((lunitEquiv B).app (unitObj B))

/-- `R•_I ⊙ L_I ≅ U_I ⊙ U_I`: the seam square of the sink half of the insert kind's unit layer (the twin of `lruSq`). -/
def rluSq : runitInv (unitObj B) ≫ lunit (unitObj B) ≅ 𝟙 (unitObj B) ≫ 𝟙 (unitObj B) :=
  runitInvLunitCounit ≪≫ (λ_ _).symm

/-- `U_I ⊙ L•_I ≅ U_I ⊙ R•_I`: the seam square of the source half (the twin of `lruSqInv`). -/
def rluSqInv : 𝟙 (unitObj B) ≫ lunitInv (unitObj B) ≅ 𝟙 (unitObj B) ≫ runitInv (unitObj B) :=
  whiskerLeftIso (𝟙 (unitObj B)) Swallowtail.lunitInvIsoRunitInv

/-- The seam axiom of the insert kind's unit layer: `rluSq` then `rluSqInv` is the unit swap of `U ⊙ U ≅ U` and `L_I ⊙ L•_I ≅ U` past `R•_I`
(the right triangle identity of `L ⊣ L•` at `I` and one whisker exchange). -/
theorem rluSq_rluSqInv :
    compNat (rluSq (B := B)) rluSqInv =
      (unitSwapIso (λ_ (𝟙 (unitObj B))).symm.symm (lunitUnitIso' (unitObj B)).symm (runitInv (unitObj B))).symm := by
  have hε : lunitCounitIsoI.hom ▷ lunitInv (unitObj B) =
      ((α_ (lunitInv (unitObj B)) (lunit (unitObj B)) (lunitInv (unitObj B))).hom ≫
        lunitInv (unitObj B) ◁ (lunitUnitIso' (unitObj B)).inv ≫ (ρ_ (lunitInv (unitObj B))).hom) ≫
        (λ_ (lunitInv (unitObj B))).inv :=
    (Iso.eq_comp_inv _).mpr lunit_right_triangle_I.symm
  ext
  simp only [compNat_hom, rluSq, rluSqInv, runitInvLunitCounit_eq, unitSwapIso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_symm_eq,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [hε]
  simp only [Category.assoc]
  calc _ = 𝟙 _ ⊗≫ (Swallowtail.lunitInvIsoRunitInv.inv ▷ (lunit (unitObj B) ≫ lunitInv (unitObj B)) ≫
        lunitInv (unitObj B) ◁ (lunitUnitIso' (unitObj B)).inv) ⊗≫ Swallowtail.lunitInvIsoRunitInv.hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ runitInv (unitObj B) ◁ (lunitUnitIso' (unitObj B)).inv ⊗≫
        (Swallowtail.lunitInvIsoRunitInv.inv ≫ Swallowtail.lunitInvIsoRunitInv.hom) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = _ := by
        rw [Iso.inv_hom_id]; bicategory

/-- The unit square of the insert kind at `a•`: `(U ⊗ R•) ⊙ a• ≅ U ⊙ R•_{y₁⊗y₂}` (`runitInvTensor`, the unit of `a`). -/
def unitSqIns₁ (y₁ y₂ : B) :
    (𝟙 y₁ ⊗ₘ runitInv y₂) ≫ assocInv y₁ y₂ (unitObj B) ≅ 𝟙 (y₁ ⊗ y₂) ≫ runitInv (y₁ ⊗ y₂) :=
  whiskerRightIso (runitInvTensor y₁ y₂) _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (assocUnit y₁ y₂ (unitObj B)).symm ≪≫
    ρ_ _ ≪≫ (λ_ _).symm

/-- The unit square of the insert kind at `a`: `R•_{y₁⊗y₂} ⊙ a ≅ U ⊙ (U ⊗ R•)` (`runitInvTensor`⁻¹). -/
def unitSqIns₃ (y₁ y₂ : B) :
    runitInv (y₁ ⊗ y₂) ≫ assoc y₁ y₂ (unitObj B) ≅ 𝟙 (y₁ ⊗ y₂) ≫ (𝟙 y₁ ⊗ₘ runitInv y₂) :=
  (runitInvTensor y₁ y₂).symm ≪≫ (λ_ _).symm

/-- **The unit layer of `slotTopInsert`**: the right unitor's inverse on the top pair passing the slot `Z`, from the canonical form at the
empty rest `I` to the bare slot: `(U ⊗ R•) ⊙ (a• ⊙ (Z ⊗ U_I) ⊙ a) ≅ Z ⊙ (U ⊗ R•)` (the squares `unitSqIns₁`, `R•`'s naturality at `Z`,
`unitSqIns₃`; the twin of `slotUnitPast`). -/
def slotUnitInsert {y₁ y₂ : B} (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) :
    (𝟙 y₁ ⊗ₘ runitInv y₂) ≫ (assocInv y₁ y₂ (unitObj B) ≫ (Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc y₁ y₂ (unitObj B)) ≅
      Z ≫ (𝟙 y₁ ⊗ₘ runitInv y₂) :=
  compNat (unitSqIns₁ y₁ y₂) (compNat (runitInvNaturality Z).symm (unitSqIns₃ y₁ y₂)) ≪≫
    whiskerRightIso (λ_ _ ≪≫ ρ_ Z) (𝟙 y₁ ⊗ₘ runitInv y₂)

/-- `runitInvNaturality_comp` for the inverse squares, in the form `compNat_split` takes. -/
theorem runitInvNaturality_symm_comp {R R' R'' : B} (E₁ : R ⟶ R') (E₂ : R' ⟶ R'') :
    (runitInvNaturality (E₁ ≫ E₂)).symm =
      whiskerLeftIso (runitInv R) (tensorRightComp E₁ E₂ (unitObj B)).symm ≪≫
        compNat (runitInvNaturality E₁).symm (runitInvNaturality E₂).symm ≪≫
        whiskerRightIso (Iso.refl (E₁ ≫ E₂)) (runitInv R'') := by
  rw [runitInvNaturality_comp, Iso.trans_symm, compNat_symm_symm]
  ext; simp

/-- The sink's unit form of the insert kind as a square: `(U ⊗ R•) ⊙ sinkEv F I ≅ F ⊙ U_I` (`unitSqIns₁`, `R•`'s naturality at `F`, `rluSq`). -/
def topSinkInsUnitSq {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) :
    (𝟙 y₁ ⊗ₘ runitInv y₂) ≫ sinkEv F (unitObj B) ≅ F ≫ 𝟙 (unitObj B) :=
  compNat (unitSqIns₁ y₁ y₂) (compNat (runitInvNaturality F).symm rluSq) ≪≫ whiskerRightIso (λ_ _ ≪≫ ρ_ F) _

/-- The source's unit form of the insert kind as a square: `U_I ⊙ srcEv S I ≅ S ⊙ (U ⊗ R•)` (`rluSqInv`, `R•`'s naturality at `S`, `unitSqIns₃`). -/
def topSrcInsUnitSq {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    𝟙 (unitObj B) ≫ srcEv S (unitObj B) ≅ S ≫ (𝟙 z₁ ⊗ₘ runitInv z₂) :=
  compNat rluSqInv (compNat (runitInvNaturality S).symm (unitSqIns₃ z₁ z₂)) ≪≫ whiskerRightIso (λ_ _ ≪≫ ρ_ S) _

/-- `compNat_split` for the insert kind's unit layer at `F ⊙ S`: the top row opened by `slotSinkSrc F S I`, the bare row split trivially. -/
theorem slotUnitInsert_sinkSrc_split {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ y₁ ⊗ y₂) :
    compNat (unitSqIns₁ y₁ y₂) (compNat (runitInvNaturality (F ≫ S)).symm (unitSqIns₃ y₁ y₂)) ≪≫
        whiskerRightIso (splitSq (Iso.refl (F ≫ S)) (λ_ (𝟙 (unitObj B))).symm) (𝟙 y₁ ⊗ₘ runitInv y₂) =
      whiskerLeftIso (𝟙 y₁ ⊗ₘ runitInv y₂) (slotSinkSrc F S (unitObj B)) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (compNat (unitSqIns₁ y₁ y₂) (compNat (runitInvNaturality F).symm rluSq)) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (compNat rluSqInv (compNat (runitInvNaturality S).symm (unitSqIns₃ y₁ y₂))) ≪≫ (α_ _ _ _).symm := by
  rw [runitInvNaturality_symm_comp, slotSinkSrc_eq_splitSq]
  exact compNat_split _ _ _ _ _ _ _ _ _ _ rluSq_rluSqInv

/-- **The unit layer at the content `F ⊙ S`** (the insert kind): `slotUnitInsert (F ⊙ S)` is the opening `slotSinkSrc F S I` followed by the
unit forms `topSinkInsUnitSq F` and `topSrcInsUnitSq S` (the twin of `slotUnitPast_sinkSrc`). -/
theorem slotUnitInsert_sinkSrc {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ y₁ ⊗ y₂) :
    slotUnitInsert (F ≫ S) =
      whiskerLeftIso (𝟙 y₁ ⊗ₘ runitInv y₂) (slotSinkSrc F S (unitObj B)) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (topSinkInsUnitSq F) (srcEv S (unitObj B)) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso F (topSrcInsUnitSq S) ≪≫ (α_ _ _ _).symm := by
  have h := congrArg Iso.hom (slotUnitInsert_sinkSrc_split F S)
  rw [Iso.trans_hom] at h
  have h2 := (Iso.eq_comp_inv _).mpr h
  unfold slotUnitInsert topSinkInsUnitSq topSrcInsUnitSq
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc, comp_whiskerRight,
    whiskerLeft_comp]
  rw [h2]
  simp only [splitSq, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, Iso.symm_inv, Iso.trans_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left'_iso, Category.id_comp, Category.comp_id, Category.assoc,
    whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id]
  bicategory

/-- `topInsertUnnest` with its last two constituents read as `(slotKappa X Y S).symm`. -/
theorem topInsertUnnest_eq_slotKappa (X Y : B) {W : B} (S : unitObj B ⟶ W) :
    topInsertUnnest X Y S =
      (tensorLeftComp X (runitInv Y) (𝟙 Y ⊗ₘ S)).symm ≪≫ whiskerRightIso (runitInvTensor X Y) (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ S)) ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (X ⊗ Y)) (slotKappa X Y S).symm := by
  rw [topInsertUnnest_eq]
  ext
  simp [topInsertUnnest', slotKappa]

set_option hygiene false in
local notation "tS" => tensorLeftComp y₁ (runitInv y₂) (𝟙 y₂ ⊗ₘ S')
set_option hygiene false in
local notation "rT" => runitInvTensor y₁ y₂
set_option hygiene false in
local notation "S″" => (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ S'))
set_option hygiene false in
local notation "US" => (𝟙 (y₁ ⊗ y₂) ⊗ₘ S')
set_option hygiene false in
local notation "RUi" => (𝟙 y₁ ⊗ₘ runitInv y₂)
set_option hygiene false in
local notation "rI" => runitInv (y₁ ⊗ y₂)
set_option hygiene false in
local notation "Zc" => (assocInv y₁ y₂ z ≫ (Z ⊗ₘ 𝟙 z) ≫ assoc y₁ y₂ z)
set_option hygiene false in
local notation "rest" => ((Z ⊗ₘ 𝟙 z) ≫ assoc y₁ y₂ z)

/-- `slotTopInsert Z S'` as the 2×3 grid of squares read backwards (the twin of `slotTopSinkPast_eq_compNat`): the columns `a•`,
`Z ⊗ U`, `a`, each pasted from the unit layer (`unitSqIns₁`, `R•`'s naturality at `Z`, `unitSqIns₃`) and the event layer (`κ⁻`,
`blockInterchange Z S'`, `κ`); the unit of `a` at `z` against `κ` is `assocUnit_slotKappa`, and `κ⁻` passes `runitInvTensor` by one
whisker exchange. -/
theorem slotTopInsert_eq_compNat {y₁ y₂ z : B} (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (S' : unitObj B ⟶ z) :
    slotTopInsert Z S' =
      (whiskerRightIso (tS).symm Zc ≪≫
        compNat (squarePaste (unitSqIns₁ y₁ y₂) (slotKappaInv y₁ y₂ S'))
          (compNat (squarePaste (runitInvNaturality Z).symm (blockInterchange Z S'))
            (squarePaste (unitSqIns₃ y₁ y₂) (slotKappa y₁ y₂ S'))) ≪≫
        whiskerRightIso (λ_ _ ≪≫ ρ_ Z) (RUi ≫ S″) ≪≫ whiskerLeftIso Z tS).symm := by
  ext
  simp only [slotTopInsert, topInsertUnnest_eq_slotKappa, unitSqIns₁, unitSqIns₃, compNat, squarePaste, bicategoricalIsoComp,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_symm_eq, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left'_iso, Category.id_comp, Category.comp_id, Category.assoc,
    whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id]
  calc _ = 𝟙 _ ⊗≫ Z ◁ (tS).inv ⊗≫ Z ◁ (rT).hom ▷ S″ ⊗≫ Z ◁ rI ◁ (slotKappa y₁ y₂ S').inv ⊗≫
        (runitInvNaturality Z).hom ▷ (US ≫ assoc y₁ y₂ z) ⊗≫ rI ◁ (blockInterchange Z S').inv ▷ assoc y₁ y₂ z ⊗≫
        rI ◁ (((λ_ US).hom ≫ (ρ_ US).inv ≫ US ◁ (assocUnit y₁ y₂ z).hom ≫ (α_ _ _ _).inv ≫
          (slotKappa y₁ y₂ S').hom ▷ assocInv y₁ y₂ z ≫ (α_ _ _ _).hom) ▷ rest) ⊗≫
        (rT).inv ▷ (S″ ≫ Zc) ⊗≫ (tS).hom ▷ Zc := by
        bicategory
    _ = 𝟙 _ ⊗≫ Z ◁ (tS).inv ⊗≫ Z ◁ (rT).hom ▷ S″ ⊗≫ Z ◁ rI ◁ (slotKappa y₁ y₂ S').inv ⊗≫
        (runitInvNaturality Z).hom ▷ (US ≫ assoc y₁ y₂ z) ⊗≫ rI ◁ (blockInterchange Z S').inv ▷ assoc y₁ y₂ z ⊗≫
        rI ◁ ((assocUnit y₁ y₂ (unitObj B)).hom ▷ US) ▷ rest ⊗≫
        ((rI ≫ assoc y₁ y₂ (unitObj B)) ◁ ((slotKappaInv y₁ y₂ S').inv ▷ rest) ≫
          (rT).inv ▷ ((S″ ≫ assocInv y₁ y₂ z) ≫ rest)) ⊗≫ (tS).hom ▷ Zc := by
        rw [← assocUnit_slotKappa]; bicategory
    _ = _ := by
        rw [whisker_exchange]; bicategory


/-- **`slotTopInsert` as the pasting of its two rows** (the twin of `slotTopSinkPast_eq`): the unit layer `slotUnitInsert Z` and the
event layer `slotPast Z S'`, read backwards. -/
theorem slotTopInsert_eq {y₁ y₂ z : B} (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (S' : unitObj B ⟶ z) :
    slotTopInsert Z S' =
      (whiskerRightIso (tS).symm Zc ≪≫ squarePaste (slotUnitInsert Z) (slotPast Z S') ≪≫ whiskerLeftIso Z tS).symm := by
  rw [slotTopInsert_eq_compNat, compNat_squarePaste, compNat_squarePaste, ← slotPast_eq_compNat,
    ← Iso.trans_assoc (squarePaste _ _), squarePaste_conj_left]
  rfl

/-- `srcEmptyPast S' S` as the 2×3 grid of squares (the twin of `sinkSrcSwapAbove_eq_compNat`): the columns `L•`, `S ⊗ U`, `a`, each
pasted from the unit layer (`rluSqInv`, `R•`'s naturality at `S`, `unitSqIns₃`) and the event layer (`L•`'s naturality at `S'`,
`blockInterchange S S'`, `κ`); `υ•_I` passes `blockInterchange S S'` by one whisker exchange. -/
theorem srcEmptyPast_eq_compNat {y₁ y₂ z : B} (S : unitObj B ⟶ y₁ ⊗ y₂) (S' : unitObj B ⟶ z) :
    srcEmptyPast S' S =
      whiskerRightIso (λ_ S').symm (srcEv S z) ≪≫
        compNat (squarePaste rluSqInv (lunitInvNaturality S'))
          (compNat (squarePaste (runitInvNaturality S).symm (blockInterchange S S'))
            (squarePaste (unitSqIns₃ y₁ y₂) (slotKappa y₁ y₂ S'))) ≪≫
        whiskerRightIso (λ_ _ ≪≫ ρ_ S) (RUi ≫ S″) ≪≫ whiskerLeftIso S tS := by
  ext
  simp only [srcEmptyPast, topInsertUnnest_eq_slotKappa, rluSqInv, unitSqIns₃, compNat, squarePaste, bicategoricalIsoComp,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_symm_eq, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left'_iso, Category.id_comp, Category.comp_id, Category.assoc,
    whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id]
  calc _ = 𝟙 _ ⊗≫ (lunitInvNaturality S').hom ▷ ((S ⊗ₘ 𝟙 z) ≫ assoc y₁ y₂ z) ⊗≫
        (lunitInv (unitObj B) ◁ (blockInterchange S S').hom ▷ assoc y₁ y₂ z ≫
          Swallowtail.lunitInvIsoRunitInv.hom ▷ (((S ⊗ₘ 𝟙 (unitObj B)) ≫ US) ≫ assoc y₁ y₂ z)) ⊗≫
        (runitInvNaturality S).inv ▷ (US ≫ assoc y₁ y₂ z) ⊗≫ S ◁ rI ◁ (slotKappa y₁ y₂ S').hom ⊗≫
        S ◁ (rT).inv ▷ S″ ⊗≫ S ◁ (tS).hom := by
        bicategory
    _ = _ := by
        rw [whisker_exchange]
        bicategory

/-- **The source brick split** (the twin of `sinkSrcSwapAbove_eq_squarePaste`/`sinkTopEmptyPast_eq`): `srcEmptyPast S' S` is the
unit form `topSrcInsUnitSq S` pasted with the carry `srcBottomPast S S'`. -/
theorem srcEmptyPast_eq {y₁ y₂ z : B} (S : unitObj B ⟶ y₁ ⊗ y₂) (S' : unitObj B ⟶ z) :
    srcEmptyPast S' S =
      whiskerRightIso (λ_ S').symm (srcEv S z) ≪≫ squarePaste (topSrcInsUnitSq S) (srcBottomPast S S') ≪≫
        whiskerLeftIso S tS := by
  rw [srcEmptyPast_eq_compNat, compNat_squarePaste, compNat_squarePaste, ← srcBottomPast_eq_compNat,
    ← Iso.trans_assoc (squarePaste _ _), squarePaste_conj_left]
  rfl

/-- `sinkSrcSwapBelow F S'` as the 2×3 grid of squares read backwards (the twin of `slotTopInsert_eq_compNat` with the content `F`
and the column `L` in place of `a`): the unit layer (`unitSqIns₁`, `R•`'s naturality at `F`, `rluSq`) and the event layer (`κ⁻`,
`blockInterchange F S'`, `L`'s naturality at `S'`); `assocUnit_slotKappa` and one whisker exchange. -/
theorem sinkSrcSwapBelow_eq_compNat {y₁ y₂ z : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S' : unitObj B ⟶ z) :
    sinkSrcSwapBelow F S' =
      (whiskerRightIso (tS).symm (sinkEv F z) ≪≫
        compNat (squarePaste (unitSqIns₁ y₁ y₂) (slotKappaInv y₁ y₂ S'))
          (compNat (squarePaste (runitInvNaturality F).symm (blockInterchange F S'))
            (squarePaste rluSq (lunitNat S'))) ≪≫
        whiskerRightIso (λ_ _ ≪≫ ρ_ F) (𝟙 (unitObj B) ≫ S') ≪≫ whiskerLeftIso F (λ_ S')).symm := by
  ext
  simp only [sinkSrcSwapBelow, topInsertUnnest_eq_slotKappa, unitSqIns₁, rluSq, compNat, squarePaste, bicategoricalIsoComp,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_symm_eq, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left'_iso, Category.id_comp, Category.comp_id, Category.assoc,
    whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id]
  calc _ = 𝟙 _ ⊗≫ F ◁ runitInvLunitCounit.inv ▷ S' ⊗≫ F ◁ runitInv (unitObj B) ◁ (lunitNat S').inv ⊗≫
        (runitInvNaturality F).hom ▷ ((𝟙 (unitObj B) ⊗ₘ S') ≫ lunit z) ⊗≫ rI ◁ (blockInterchange F S').inv ▷ lunit z ⊗≫
        rI ◁ (((λ_ US).hom ≫ (ρ_ US).inv ≫ US ◁ (assocUnit y₁ y₂ z).hom ≫ (α_ _ _ _).inv ≫
          (slotKappa y₁ y₂ S').hom ▷ assocInv y₁ y₂ z ≫ (α_ _ _ _).hom) ▷ ((F ⊗ₘ 𝟙 z) ≫ lunit z)) ⊗≫
        (rT).inv ▷ (S″ ≫ sinkEv F z) ⊗≫ (tS).hom ▷ sinkEv F z := by
        bicategory
    _ = 𝟙 _ ⊗≫ F ◁ runitInvLunitCounit.inv ▷ S' ⊗≫ F ◁ runitInv (unitObj B) ◁ (lunitNat S').inv ⊗≫
        (runitInvNaturality F).hom ▷ ((𝟙 (unitObj B) ⊗ₘ S') ≫ lunit z) ⊗≫ rI ◁ (blockInterchange F S').inv ▷ lunit z ⊗≫
        rI ◁ ((assocUnit y₁ y₂ (unitObj B)).hom ▷ US) ▷ ((F ⊗ₘ 𝟙 z) ≫ lunit z) ⊗≫
        ((rI ≫ assoc y₁ y₂ (unitObj B)) ◁ ((slotKappaInv y₁ y₂ S').inv ▷ ((F ⊗ₘ 𝟙 z) ≫ lunit z)) ≫
          (rT).inv ▷ ((S″ ≫ assocInv y₁ y₂ z) ≫ ((F ⊗ₘ 𝟙 z) ≫ lunit z))) ⊗≫ (tS).hom ▷ sinkEv F z := by
        rw [← assocUnit_slotKappa]; bicategory
    _ = _ := by
        rw [whisker_exchange]; bicategory

/-- **The sink brick split** (the twin of `sinkTopEmptyPast_eq'`): `sinkSrcSwapBelow F S'` is the unit form `topSinkInsUnitSq F`
pasted with the carry `sinkBottomPast F S'`, read backwards. -/
theorem sinkSrcSwapBelow_eq {y₁ y₂ z : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S' : unitObj B ⟶ z) :
    sinkSrcSwapBelow F S' =
      (whiskerRightIso (tS).symm (sinkEv F z) ≪≫ squarePaste (topSinkInsUnitSq F) (sinkBottomPast F S') ≪≫
        whiskerLeftIso F (λ_ S')).symm := by
  rw [sinkSrcSwapBelow_eq_compNat, compNat_squarePaste, compNat_squarePaste, ← sinkBottomPast_eq_compNat,
    ← Iso.trans_assoc (squarePaste _ _), squarePaste_conj_left]
  rfl

/-- `slotPast_sinkSrc` at the source `S'`, solved for the opening on the left: the form the insert kind's assembly reads. -/
theorem slotPast_sinkSrc_left {y₁ y₂ z : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ y₁ ⊗ y₂) (S' : unitObj B ⟶ z) :
    whiskerLeftIso S″ (slotSinkSrc F S z).symm ≪≫ slotPast (F ≫ S) S' =
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast F S') _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (srcBottomPast S S') ≪≫
        (α_ _ _ _).symm) ≪≫ whiskerRightIso (slotSinkSrc F S (unitObj B)).symm S″ := by
  have h2 : slotPast (F ≫ S) S' =
      whiskerLeftIso S″ (slotSinkSrc F S z) ≪≫
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast F S') _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (srcBottomPast S S') ≪≫
          (α_ _ _ _).symm) ≪≫ (whiskerRightIso (slotSinkSrc F S (unitObj B)) S″).symm := by
    rw [← Iso.trans_assoc, ← slotPast_sinkSrc, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  rw [h2, ← whiskerLeftIso_symm'', Iso.symm_self_id_assoc, whiskerRightIso_symm'']

/-- `slotUnitInsert_sinkSrc` solved for the opening on the left. -/
theorem slotUnitInsert_sinkSrc_left {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ y₁ ⊗ y₂) :
    whiskerLeftIso RUi (slotSinkSrc F S (unitObj B)).symm ≪≫ slotUnitInsert (F ≫ S) =
      (α_ _ _ _).symm ≪≫ whiskerRightIso (topSinkInsUnitSq F) (srcEv S (unitObj B)) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso F (topSrcInsUnitSq S) ≪≫ (α_ _ _ _).symm := by
  rw [slotUnitInsert_sinkSrc, ← whiskerLeftIso_symm'', Iso.symm_self_id_assoc]

section SquareShapes

variable {C : Type u} [Bicategory.{w, v} C]

/-- **The assembly of the insert kind** (any bicategory; the twin of `topSinkPast_assembly`): the two rows of
`slotTopInsert_sinkSrc`, pasted as `squarePaste` with the openings' bricks, equal the two bricks `srcEmptyPast` and
`sinkSrcSwapBelow` in their split forms glued by `≪⊗≫`, read backwards. One whisker exchange (`τ₁` past `σ₂`). -/
theorem topInsert_assembly {X₀ X₁ X₂ I₀ W : C} {RU : X₀ ⟶ X₁} {E'' : X₁ ⟶ X₂} {A : X₀ ⟶ X₂} (t : RU ≫ E'' ≅ A)
    {F : X₀ ⟶ I₀} {S : I₀ ⟶ X₀} {k : X₁ ⟶ I₀} {l : I₀ ⟶ X₁} {k' : X₂ ⟶ W} {l' : W ⟶ X₂} {e : I₀ ⟶ W}
    (τ₁ : RU ≫ k ≅ F ≫ 𝟙 I₀) (τ₂ : 𝟙 I₀ ≫ l ≅ S ≫ RU) (σ₁ : E'' ≫ k' ≅ k ≫ e) (σ₂ : e ≫ l' ≅ l ≫ E'') :
    whiskerRightIso t.symm (k' ≫ l') ≪≫
      squarePaste ((α_ _ _ _).symm ≪≫ whiskerRightIso τ₁ l ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso F τ₂ ≪≫ (α_ _ _ _).symm)
        ((α_ _ _ _).symm ≪≫ whiskerRightIso σ₁ l' ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso k σ₂ ≪≫ (α_ _ _ _).symm) ≪≫
      whiskerLeftIso (F ≫ S) t =
    (Iso.refl ((F ≫ S) ≫ A) ≪⊗≫
      whiskerLeftIso F (whiskerRightIso (λ_ e).symm l' ≪≫ squarePaste τ₂ σ₂ ≪≫ whiskerLeftIso S t).symm ≪⊗≫
      whiskerRightIso (whiskerRightIso t.symm k' ≪≫ squarePaste τ₁ σ₁ ≪≫ whiskerLeftIso F (λ_ e)).symm l' ≪⊗≫
      Iso.refl (A ≫ (k' ≫ l'))).symm := by
  ext
  simp only [squarePaste, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom,
    Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_symm_eq,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Category.id_comp, Category.comp_id, Category.assoc,
    whiskerLeft_comp, comp_whiskerRight]
  calc _ = 𝟙 _ ⊗≫ t.inv ▷ (k' ≫ l') ⊗≫ RU ◁ σ₁.hom ▷ l' ⊗≫ ((RU ≫ k) ◁ σ₂.hom ≫ τ₁.hom ▷ (l ≫ E'')) ⊗≫
        F ◁ τ₂.hom ▷ E'' ⊗≫ (F ≫ S) ◁ t.hom := by
        bicategory
    _ = _ := by
        rw [whisker_exchange]
        bicategory

end SquareShapes

end MonoidalBicategory

end Cattrace
