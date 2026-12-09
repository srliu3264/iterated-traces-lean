import Cattrace.Bicategory.Monoidal.Gray
import Cattrace.Bicategory.Monoidal.CoherentDualPair

/-!
# The Gray form of the Swallowtail composites

DAG node `lem_gray_swallowtail_form` (step 1 of `pstragowski_thm_strictification_gray_case`). Source:
P. Pstrągowski, *On dualizable objects in monoidal bicategories, framed surfaces and the Cobordism
Hypothesis* (arXiv:1411.6691; `literature/pstragowski-dualizable-objects/src/on_dualizable_objects_in_monoidal_bicategories.tex`),
proof of Theorem `thm:strictification_for_dual_pairs`, lines 851-870: "the Swallowtail identities take a
very simple form if the background monoidal bicategory is a Gray-monoid", with the two diagrams.

For a dual pair `p = (L, R, e, c, α, β)` (`Cattrace.MonoidalBicategory.DualPair`) in a Gray monoid
(`Cattrace.IsGrayMonoid`), the Swallowtail composites `p.swallowtailEv : e ⟶ e`, `p.swallowtailCoev : c ⟶ c`
of `Cattrace.Bicategory.Monoidal.CoherentDualPair` reduce to their two cusp regions and their interchange
region, every other region being a cast: `swallowtail_gray_form`. The casts are the `eqToHom` of four
equalities of 1-cells, `evLegIn_eq_gray`, `evLegOut_eq_gray`, `coevLegIn_eq_gray`, `coevLegOut_eq_gray`,
proved here from the cast lemmas of `Cattrace.Bicategory.Monoidal.Gray`.

Conventions as in the modules imported: composition is diagrammatic (`f ≫ g` is "`f` then `g`"); `X ⊗ Y`,
`f ⊗ₘ g`; Pstrągowski's `a•, l•, r•` are `assocInv`, `lunitInv`, `runitInv`; his `X ⊗ f` is `𝟙 X ⊗ₘ f`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace.MonoidalBicategory.DualPair

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] [IsGrayMonoid B]
variable {L R : B} (p : DualPair L R)

section GrayForm

/-! ### The Gray form of the Swallowtail composites (DAG node `lem_gray_swallowtail_form`)

In a Gray monoid every structural 1-cell is a cast (`assoc_eqToHom`, `lunit_eqToHom`, …) and the tensor
of 1-cells is strictly associative and unital up to casts (`tensorHom_assoc`, `id_tensorHom`,
`tensorHom_id`), so the two legs of each Swallowtail composite that lead into and out of its interchange
region are, as 1-cells, equal to the source and target of that region. These four equalities are the
casts `eqToHom` of the theorem `swallowtail_gray_form` below. -/

/-- The leg into the interchange region of (E): `(T_L ⊗ U_R) ⊙ e` (the target of `cuspLTensorR`, then `e`)
equals the source of `W ◁ (Σ_{e,e} ▷ l_I)`. -/
theorem evLegIn_eq_gray :
    ((runitInv L ⊗ₘ 𝟙 R) ≫ ((𝟙 L ⊗ₘ p.coev) ⊗ₘ 𝟙 R) ≫ (assocInv L R L ⊗ₘ 𝟙 R) ≫
        ((p.ev ⊗ₘ 𝟙 L) ⊗ₘ 𝟙 R) ≫ (lunit L ⊗ₘ 𝟙 R)) ≫ p.ev =
      (𝟙 L ⊗ₘ lunitInv R) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ≫ (𝟙 L ⊗ₘ assoc R L R) ≫
        assocInv L R (L ⊗ R) ≫ ((p.ev ⊗ₘ 𝟙 (L ⊗ R)) ≫ (𝟙 (unitObj B) ⊗ₘ p.ev)) ≫
        lunit (unitObj B) := by
  simp only [tensorHom_assoc, id_tensorHom, assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom,
    lunitInv_eqToHom, runitInv_eqToHom, eqToHom_tensorHom_id, id_tensorHom_eqToHom, id_tensorHom_id,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id]

/-- The leg out of the interchange region of (E): the target of `W ◁ (Σ_{e,e} ▷ l_I)` equals
`(U_L ⊗ T_R) ⊙ e` (the target of `tensorLCuspR`, then `e`). -/
theorem evLegOut_eq_gray :
    (𝟙 L ⊗ₘ lunitInv R) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ≫ (𝟙 L ⊗ₘ assoc R L R) ≫
        assocInv L R (L ⊗ R) ≫ ((𝟙 (L ⊗ R) ⊗ₘ p.ev) ≫ (p.ev ⊗ₘ 𝟙 (unitObj B))) ≫
        lunit (unitObj B) =
      ((𝟙 L ⊗ₘ lunitInv R) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ≫ (𝟙 L ⊗ₘ assoc R L R) ≫
        (𝟙 L ⊗ₘ (𝟙 R ⊗ₘ p.ev)) ≫ (𝟙 L ⊗ₘ runit R)) ≫ p.ev := by
  rw [← id_tensorHom_id L R, tensorHom_assoc (𝟙 L) (𝟙 R) p.ev]
  simp only [tensorHom_id, assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, lunitInv_eqToHom,
    runit_eqToHom, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The leg into the interchange region of (C): `c ⊙ (T_R ⊗ U_L)` (then the target of `cuspRTensorL`)
equals the source of `r•_I ◁ (Σ_{c,c} ▷ W')`. -/
theorem coevLegIn_eq_gray :
    p.coev ≫ ((lunitInv R ⊗ₘ 𝟙 L) ≫ ((p.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 L) ≫ (assoc R L R ⊗ₘ 𝟙 L) ≫
        ((𝟙 R ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫ (runit R ⊗ₘ 𝟙 L)) =
      runitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ p.coev) ≫ (p.coev ⊗ₘ 𝟙 (R ⊗ L))) ≫
        (assoc R L (R ⊗ L) ≫ (𝟙 R ⊗ₘ assocInv L R L) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫
          (𝟙 R ⊗ₘ lunit L)) := by
  simp only [tensorHom_assoc, id_tensorHom, assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom,
    lunitInv_eqToHom, runit_eqToHom, runitInv_eqToHom, eqToHom_tensorHom_id, id_tensorHom_eqToHom,
    id_tensorHom_id, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

/-- The leg out of the interchange region of (C): the target of `r•_I ◁ (Σ_{c,c} ▷ W')` equals
`c ⊙ (U_R ⊗ T_L)` (then the target of `tensorRCuspL`). -/
theorem coevLegOut_eq_gray :
    runitInv (unitObj B) ≫ ((p.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (R ⊗ L) ⊗ₘ p.coev)) ≫
        (assoc R L (R ⊗ L) ≫ (𝟙 R ⊗ₘ assocInv L R L) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫
          (𝟙 R ⊗ₘ lunit L)) =
      p.coev ≫ ((𝟙 R ⊗ₘ runitInv L) ≫ (𝟙 R ⊗ₘ (𝟙 L ⊗ₘ p.coev)) ≫ (𝟙 R ⊗ₘ assocInv L R L) ≫
        (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫ (𝟙 R ⊗ₘ lunit L)) := by
  rw [← id_tensorHom_id R L, tensorHom_assoc (𝟙 R) (𝟙 L) p.coev]
  simp only [tensorHom_id, assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, runitInv_eqToHom,
    id_tensorHom_eqToHom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]


/-! ### The interchange regions are the interchanger

`evInterchange` and `coevInterchange` of `Cattrace.Bicategory.Monoidal.CoherentDualPair` are built from
the same tensorators and unitor 2-cells as `MonoidalBicategory.interchanger`; their two middle factors
`⊗.map₂ (ρ, λ) ≫ ⊗.map₂ (λ⁻¹, ρ⁻¹)` merge into `⊗.map₂ (ρ ≫ λ⁻¹, λ ≫ ρ⁻¹)` by the functoriality of `map₂`.
These hold in any monoidal bicategory; they let the Gray axioms (GM1)-(GM4), stated for `interchanger`,
apply to the Swallowtail composites (DAG node `lem_gray_swallowtail_form`, step 4). -/

omit [IsGrayMonoid B] in
/-- `Σ_{e,e}`: the interchange region of (E) is the interchanger of `e` with itself. -/
theorem evInterchange_eq_interchanger : p.evInterchange = interchanger p.ev p.ev := by
  ext
  simp only [evInterchange, interchanger, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom]
  rw [← (tensorFun B).map₂_comp_assoc]
  rfl

omit [IsGrayMonoid B] in
/-- `Σ_{c,c}⁻¹`: the interchange region of (C) is the inverse of the interchanger of `c` with itself. -/
theorem coevInterchange_eq_interchanger_symm :
    p.coevInterchange = (interchanger p.coev p.coev).symm := by
  ext
  simp only [coevInterchange, interchanger, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Category.assoc]
  rw [← (tensorFun B).map₂_comp_assoc]
  rfl

section GrayErase

/-! Private scaffolding: the structural 2-cells of a Gray monoid as casts with explicit proof terms, in
the form `simp` can use (the lemmas of `Cattrace.Bicategory.Monoidal.Gray` take the proof as an argument). -/

omit [MonoidalBicategory B] [IsGrayMonoid B] in
private theorem iso_inv_eqToHom {a b : B} {f g : a ⟶ b} (i : f ≅ g) {q : f = g}
    (h : i.hom = eqToHom q) : i.inv = eqToHom q.symm := by
  have : i = eqToIso q := Iso.ext h
  rw [this, eqToIso.inv]

private theorem assocUnit_hom' (X Y Z : B) :
    ((assocEquiv B).unitApp (X, Y, Z)).hom = eqToHom (assoc_comp_assocInv X Y Z).symm :=
  assocEquiv_unitApp_hom X Y Z _
private theorem assocUnit_inv' (X Y Z : B) :
    ((assocEquiv B).unitApp (X, Y, Z)).inv = eqToHom (assoc_comp_assocInv X Y Z) :=
  iso_inv_eqToHom _ (assocUnit_hom' X Y Z)
private theorem assocCounit_hom' (X Y Z : B) :
    ((assocEquiv B).counitApp (X, Y, Z)).hom = eqToHom (assocInv_comp_assoc X Y Z) :=
  assocEquiv_counitApp_hom X Y Z _
private theorem assocCounit_inv' (X Y Z : B) :
    ((assocEquiv B).counitApp (X, Y, Z)).inv = eqToHom (assocInv_comp_assoc X Y Z).symm :=
  iso_inv_eqToHom _ (assocCounit_hom' X Y Z)
private theorem lunitUnit_hom' (X : B) :
    ((lunitEquiv B).unitApp X).hom = eqToHom (lunit_comp_lunitInv X).symm :=
  lunitEquiv_unitApp_hom X _
private theorem lunitUnit_inv' (X : B) :
    ((lunitEquiv B).unitApp X).inv = eqToHom (lunit_comp_lunitInv X) :=
  iso_inv_eqToHom _ (lunitUnit_hom' X)
private theorem lunitCounit_hom' (X : B) :
    ((lunitEquiv B).counitApp X).hom = eqToHom (lunitInv_comp_lunit X) :=
  lunitEquiv_counitApp_hom X _
private theorem lunitCounit_inv' (X : B) :
    ((lunitEquiv B).counitApp X).inv = eqToHom (lunitInv_comp_lunit X).symm :=
  iso_inv_eqToHom _ (lunitCounit_hom' X)
private theorem runitUnit_hom' (X : B) :
    ((runitEquiv B).unitApp X).hom = eqToHom (runit_comp_runitInv X).symm :=
  runitEquiv_unitApp_hom X _
private theorem runitUnit_inv' (X : B) :
    ((runitEquiv B).unitApp X).inv = eqToHom (runit_comp_runitInv X) :=
  iso_inv_eqToHom _ (runitUnit_hom' X)
private theorem runitCounit_hom' (X : B) :
    ((runitEquiv B).counitApp X).hom = eqToHom (runitInv_comp_runit X) :=
  runitEquiv_counitApp_hom X _
private theorem runitCounit_inv' (X : B) :
    ((runitEquiv B).counitApp X).inv = eqToHom (runitInv_comp_runit X).symm :=
  iso_inv_eqToHom _ (runitCounit_hom' X)

private theorem assocNat_hom' {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (assocNat f g h).hom = eqToHom (tensorHom_assoc_comp_assoc f g h) := assocNat_hom f g h _
private theorem assocNat_inv' {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (assocNat f g h).inv = eqToHom (tensorHom_assoc_comp_assoc f g h).symm :=
  iso_inv_eqToHom _ (assocNat_hom' f g h)
private theorem tensorHom_comp_assocInv {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z' = assocInv X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h) := by
  simp [tensorHom_assoc]
private theorem assocInvNat_hom' {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (assocInvNat f g h).hom = eqToHom (tensorHom_comp_assocInv f g h) := by
  generalize tensorHom_comp_assocInv f g h = q
  revert q
  unfold assocInvNat assocInv
  rw [IsGrayMonoid.assocEquiv_eq]
  intro q
  exact Pseudofunctor.AdjEquiv.castId_inv_naturality_hom _ _
private theorem assocInvNat_inv' {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (assocInvNat f g h).inv = eqToHom (tensorHom_comp_assocInv f g h).symm :=
  iso_inv_eqToHom _ (assocInvNat_hom' f g h)
private theorem lunitNat_hom' {X X' : B} (f : X ⟶ X') :
    (lunitNat f).hom = eqToHom (id_tensorHom_comp_lunit f) := lunitNat_hom f _
private theorem lunitNat_inv' {X X' : B} (f : X ⟶ X') :
    (lunitNat f).inv = eqToHom (id_tensorHom_comp_lunit f).symm := iso_inv_eqToHom _ (lunitNat_hom' f)
private theorem runitNat_hom' {X X' : B} (f : X ⟶ X') :
    (runitNat f).hom = eqToHom (tensorHom_id_comp_runit f) := runitNat_hom f _
private theorem runitNat_inv' {X X' : B} (f : X ⟶ X') :
    (runitNat f).inv = eqToHom (tensorHom_id_comp_runit f).symm := iso_inv_eqToHom _ (runitNat_hom' f)


/-- The erasing `simp` set for 1-cell equalities between composites of casts (the set of the leg
lemmas above). -/
local macro "gray_one_cells" : tactic => `(tactic| simp only [tensorHom_assoc, id_tensorHom, tensorHom_id,
  assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, lunitInv_eqToHom, runit_eqToHom, runitInv_eqToHom,
  eqToHom_tensorHom_id, id_tensorHom_eqToHom, id_tensorHom_id, Category.assoc, eqToHom_trans,
  eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id])

/-- The erasing `simp` set for 2-cells: the structural cells of the Gray monoid are casts, casts whisker
and compose to casts. -/
local macro "gray_two_cells" : tactic => `(tactic| simp only [Bicategory.Strict.associator_eqToIso,
  Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
  Iso.refl_hom, Iso.refl_inv, Iso.prod_hom, Iso.prod_inv, PrelaxFunctor.map₂Iso_hom,
  PrelaxFunctor.map₂Iso_inv, assocUnit_hom', assocUnit_inv', assocCounit_hom', assocCounit_inv',
  lunitUnit_hom', lunitUnit_inv', lunitCounit_hom', lunitCounit_inv', runitUnit_hom', runitUnit_inv',
  runitCounit_hom', runitCounit_inv', assocNat_hom', assocNat_inv', assocInvNat_hom', assocInvNat_inv',
  lunitNat_hom', lunitNat_inv', runitNat_hom', runitNat_inv', pentagonator_eqToIso,
  leftTwoUnitor_eqToIso, middleTwoUnitor_eqToIso, rightTwoUnitor_eqToIso,
  IsGrayMonoid.tensor_mapId_eqToIso, IsGrayMonoid.tensor_mapComp_id_left,
  IsGrayMonoid.tensor_mapComp_id_right, whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans,
  eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc,
  Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight])

set_option backward.isDefEq.respectTransparency false in
private theorem evUnitL_hom : p.evUnitL.hom = eqToHom (by gray_one_cells) := by
  dsimp only [evUnitL, Iso.trans, Iso.symm, whiskerLeftIso, whiskerRightIso]
  gray_two_cells

set_option backward.isDefEq.respectTransparency false in
private theorem evUnitR_inv : p.evUnitR.inv = eqToHom (by gray_one_cells) := by
  dsimp only [evUnitR, Iso.trans, Iso.symm, whiskerLeftIso, whiskerRightIso]
  gray_two_cells

set_option backward.isDefEq.respectTransparency false in
private theorem lunitTensorLunitInv_hom (X Y : B) :
    (Swallowtail.lunitTensorLunitInv X Y).hom = eqToHom (by gray_one_cells) := by
  dsimp only [Swallowtail.lunitTensorLunitInv, Iso.trans, Iso.symm, whiskerLeftIso, whiskerRightIso]
  gray_two_cells

set_option backward.isDefEq.respectTransparency false in
private theorem evAssocStep_hom : p.evAssocStep.hom = eqToHom (by gray_one_cells) := by
  dsimp only [evAssocStep, tensorIdRight, Iso.trans, Iso.symm, whiskerLeftIso, whiskerRightIso]
  gray_two_cells
  rw [tensor_map₂_id_eqToHom]
  gray_two_cells

set_option backward.isDefEq.respectTransparency false in
private theorem evAssocInvStep_hom : p.evAssocInvStep.hom = eqToHom (by rw [← id_tensorHom_id L R, tensorHom_assoc (𝟙 L) (𝟙 R) p.ev]; gray_one_cells) := by
  dsimp only [evAssocInvStep, tensorIdLeft, Iso.trans, Iso.symm, whiskerLeftIso, whiskerRightIso]
  gray_two_cells
  rw [tensor_map₂_eqToHom_id]
  gray_two_cells

set_option backward.isDefEq.respectTransparency false in
private theorem pentagonInvRight_inv (X Y Z W : B) :
    (Swallowtail.pentagonInvRight X Y Z W).inv = eqToHom (by gray_one_cells) := by
  dsimp only [Swallowtail.pentagonInvRight, tensorRightComp, Iso.trans, Iso.symm, whiskerLeftIso,
    whiskerRightIso]
  gray_two_cells
  repeat (first | rw [tensor_map₂_id_eqToHom] | rw [tensor_map₂_eqToHom_id])
  gray_two_cells

set_option backward.isDefEq.respectTransparency false in
private theorem runitInvAssoc_hom (X Y : B) :
    (Swallowtail.runitInvAssoc X Y).hom = eqToHom (by gray_one_cells) := by
  dsimp only [Swallowtail.runitInvAssoc, tensorLeftComp, tensorRightComp, Iso.trans, Iso.symm,
    whiskerLeftIso, whiskerRightIso]
  gray_two_cells
  repeat (first | rw [tensor_map₂_id_eqToHom] | rw [tensor_map₂_eqToHom_id])
  gray_two_cells

set_option backward.isDefEq.respectTransparency false in
private theorem tensorRunitRunitInv_inv (X Y : B) :
    (Swallowtail.tensorRunitRunitInv X Y).inv = eqToHom (by gray_one_cells) := by
  dsimp only [Swallowtail.tensorRunitRunitInv, Iso.trans, Iso.symm, whiskerLeftIso, whiskerRightIso]
  gray_two_cells

set_option backward.isDefEq.respectTransparency false in
private theorem unitorsAgree_hom : (unitorsAgreeIso (B := B)).hom = eqToHom (by gray_one_cells) := by
  dsimp only [unitorsAgreeIso, unitorsAgreeStep₁, unitorsAgreeStep₂, unitorsAgreeStep₃,
    Bicategory.leftCancelIso, Bicategory.rightCancelIso, Bicategory.leftCancel, Bicategory.rightCancel,
    Iso.trans, Iso.symm, whiskerLeftIso, whiskerRightIso]
  gray_two_cells

set_option backward.isDefEq.respectTransparency false in
private theorem coevUnitL_hom : p.coevUnitL.hom = eqToHom (by gray_one_cells) := by
  dsimp only [coevUnitL, Iso.trans, Iso.symm, whiskerLeftIso, whiskerRightIso]
  gray_two_cells

set_option backward.isDefEq.respectTransparency false in
private theorem coevUnitR_inv : p.coevUnitR.inv = eqToHom (by gray_one_cells) := by
  dsimp only [coevUnitR, Iso.trans, Iso.symm, whiskerLeftIso, whiskerRightIso]
  gray_two_cells

set_option backward.isDefEq.respectTransparency false in
private theorem lunitAssocInv_hom (X Y : B) :
    (Swallowtail.lunitAssocInv X Y).hom = eqToHom (by gray_one_cells) := by
  dsimp only [Swallowtail.lunitAssocInv, tensorRightComp, Iso.trans, Iso.symm, whiskerLeftIso,
    whiskerRightIso]
  gray_two_cells
  repeat (first | rw [tensor_map₂_id_eqToHom] | rw [tensor_map₂_eqToHom_id])
  gray_two_cells

set_option backward.isDefEq.respectTransparency false in
private theorem coevAssocInvStep_hom : p.coevAssocInvStep.hom = eqToHom (by gray_one_cells) := by
  dsimp only [coevAssocInvStep, tensorIdRight, Iso.trans, Iso.symm, whiskerLeftIso, whiskerRightIso]
  gray_two_cells
  rw [tensor_map₂_id_eqToHom]
  gray_two_cells

set_option backward.isDefEq.respectTransparency false in
private theorem coevAssocStep_hom : p.coevAssocStep.hom =
    eqToHom (by rw [← id_tensorHom_id R L, tensorHom_assoc (𝟙 R) (𝟙 L) p.coev]; gray_one_cells) := by
  dsimp only [coevAssocStep, tensorIdLeft, Iso.trans, Iso.symm, whiskerLeftIso, whiskerRightIso]
  gray_two_cells
  rw [tensor_map₂_eqToHom_id]
  gray_two_cells

set_option backward.isDefEq.respectTransparency false in
private theorem pentagonInvLeft_hom (X Y Z W : B) :
    (Swallowtail.pentagonInvLeft X Y Z W).hom = eqToHom (by gray_one_cells) := by
  dsimp only [Swallowtail.pentagonInvLeft, tensorLeftComp, Iso.trans, Iso.symm, whiskerLeftIso,
    whiskerRightIso]
  gray_two_cells
  repeat (first | rw [tensor_map₂_id_eqToHom] | rw [tensor_map₂_eqToHom_id])
  gray_two_cells

set_option backward.isDefEq.respectTransparency false in
private theorem lunitInvIsoRunitInv_hom :
    (Swallowtail.lunitInvIsoRunitInv (B := B)).hom = eqToHom (by gray_one_cells) := by
  dsimp only [Swallowtail.lunitInvIsoRunitInv, unitorsAgreeIso, unitorsAgreeStep₁, unitorsAgreeStep₂,
    unitorsAgreeStep₃, Bicategory.leftCancelIso, Bicategory.rightCancelIso, Bicategory.leftCancel,
    Bicategory.rightCancel, Iso.trans, Iso.symm, whiskerLeftIso, whiskerRightIso]
  gray_two_cells

set_option backward.isDefEq.respectTransparency false in
private theorem runitAssoc_inv (X Y : B) :
    (Swallowtail.runitAssoc X Y).inv = eqToHom (by gray_one_cells) := by
  dsimp only [Swallowtail.runitAssoc, tensorLeftComp, Iso.trans, Iso.symm, whiskerLeftIso, whiskerRightIso]
  gray_two_cells
  repeat (first | rw [tensor_map₂_id_eqToHom] | rw [tensor_map₂_eqToHom_id])
  gray_two_cells
end GrayErase

set_option backward.isDefEq.respectTransparency false in
/-- **The Gray form of the Swallowtail composites** (DAG node `lem_gray_swallowtail_form`; Pstrągowski,
proof of Theorem `thm:strictification_for_dual_pairs`, lines 852-870: "the Swallowtail identities take a
very simple form if the background monoidal bicategory is a Gray-monoid", the two diagrams there). In a
Gray monoid the composite (E) is `(λ_ e)⁻¹ ; ((α ⊗ U_R) ▷ e) ; cast ; (W ◁ (Σ_{e,e} ▷ l_I)) ; cast ;
((U_L ⊗ β)⁻¹ ▷ e) ; λ_ e`, with `W = (U_L ⊗ l•_R) ⊙ (U_L ⊗ (c ⊗ U_R)) ⊙ (U_L ⊗ a) ⊙ a•` the 1-cell
`U_L ⊗ c ⊗ U_R` up to casts and `Σ_{e,e} = evInterchange`; the composite (C) is `(ρ_ c)⁻¹ ; (c ◁ (β ⊗ U_L)) ;
cast ; (r•_I ◁ (Σ_{c,c} ▷ W')) ; cast ; (c ◁ (U_R ⊗ α)⁻¹) ; ρ_ c` with `W' = a ⊙ (U_R ⊗ a•) ⊙ (U_R ⊗ (e ⊗ U_L))
⊙ (U_R ⊗ l_L)` the 1-cell `U_R ⊗ e ⊗ U_L` up to casts and `coevInterchange = Σ_{c,c}⁻¹ = (interchanger c c)⁻¹`
(`coevInterchange_eq_interchanger_symm`; `evInterchange = Σ_{e,e} = interchanger e e`, `evInterchange_eq_interchanger`). The casts are the
`eqToHom` of `evLegIn_eq_gray`, `evLegOut_eq_gray`, `coevLegIn_eq_gray`, `coevLegOut_eq_gray`.

**Proof.** Every region of `swallowtailEv` (`swallowtailCoev`) other than the two cusp regions
`cuspLTensorR.hom ▷ e`, `tensorLCuspR.inv ▷ e` (`c ◁ cuspRTensorL.hom`, `c ◁ tensorRCuspL.inv`) and the
interchange region is a cast in a Gray monoid: the regions are built from the unit and associativity
constraints of `⊗`, which `IsGrayMonoid` fixes as `castId` (`assocEquiv_eq`, `lunitEquiv_eq`,
`runitEquiv_eq`, so their components, units, counits and naturality 2-cells are `eqToHom`,
`assocEquiv_unitApp_hom`, `assocNat_hom`, `lunitNat_hom`, `runitNat_hom`, …), from the pentagonator and
the three 2-unitors, which are `eqToIso` (`pentagonator_eqToIso`, `leftTwoUnitor_eqToIso`,
`middleTwoUnitor_eqToIso`, `rightTwoUnitor_eqToIso`), from the tensorators at pairs with an identity
component, which are casts (`tensor_mapComp_id_left`, `tensor_mapComp_id_right`: `tensorLeftComp`,
`tensorRightComp`, `tensorIdRight`, …), from `(λ_ I) ≅ (ρ_ I)` (`unitorsAgreeIso`, a cast in a strict
bicategory) and from the associators and unitors of `B` for `≫`, which are `eqToIso` since `B` is strict
(`IsGrayMonoid.strict`), as are the coherence isomorphisms `⊗𝟙` inserted by `⊗≫`. A whiskering or a
composite of casts is a cast (`eqToHom_trans`, `whiskerLeft_eqToHom`, `eqToHom_whiskerRight`), and between
two 1-cells there is exactly one cast; so the stretch of `swallowtailEv` from the target of
`cuspLTensorR.hom ▷ e` to the source of the interchange region equals `eqToHom evLegIn_eq_gray`, and the
stretch from its target to the source of `tensorLCuspR.inv ▷ e` equals `eqToHom evLegOut_eq_gray`; the
two 1-cell equalities hold because the structural 1-cells are casts and `⊗` is strictly associative and
unital up to casts (`tensorHom_assoc`, `id_tensorHom`, `tensorHom_id`, (GM0) of `def_gray_monoid`). The
interchange region is kept as it stands: `evInterchange` is `Σ_{e,e} = interchanger p.ev p.ev` (both are
`mapComp⁻¹ ; map₂(unitors) ; mapComp`, by the functoriality of `map₂`), so the Gray axioms (GM1), (GM2),
(GM4) of `lem_gray_interchanger_naturality`, `lem_gray_interchanger_comp`, `lem_gray_interchanger_tensor`
apply to it in the steps that follow. Likewise for (C) with `coevInterchange = (interchanger c c)⁻¹`. ∎ -/
theorem swallowtail_gray_form :
    p.swallowtailEv =
        (λ_ p.ev).inv ≫ p.cuspLTensorR.hom ▷ p.ev ≫ eqToHom p.evLegIn_eq_gray ≫
          (𝟙 L ⊗ₘ lunitInv R) ◁ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ◁ (𝟙 L ⊗ₘ assoc R L R) ◁
            assocInv L R (L ⊗ R) ◁ (p.evInterchange.hom ▷ lunit (unitObj B)) ≫
          eqToHom p.evLegOut_eq_gray ≫ p.tensorLCuspR.inv ▷ p.ev ≫ (λ_ p.ev).hom ∧
      p.swallowtailCoev =
        (ρ_ p.coev).inv ≫ p.coev ◁ p.cuspRTensorL.hom ≫ eqToHom p.coevLegIn_eq_gray ≫
          runitInv (unitObj B) ◁ (p.coevInterchange.hom ▷
            (assoc R L (R ⊗ L) ≫ (𝟙 R ⊗ₘ assocInv L R L) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫
              (𝟙 R ⊗ₘ lunit L))) ≫
          eqToHom p.coevLegOut_eq_gray ≫ p.coev ◁ p.tensorRCuspL.inv ≫ (ρ_ p.coev).hom := by
  constructor
  · -- (E): every region but the two cusps and the interchanger is a cast, and casts compose.
    simp only [
      swallowtailEv,
      bicategoricalComp,
      BicategoricalCoherence.refl_iso,
      BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.whiskerRight_iso,
      BicategoricalCoherence.assoc_iso,
      BicategoricalCoherence.assoc'_iso,
      Iso.trans_hom,
      Iso.symm_hom,
      Iso.refl_hom,
      whiskerLeftIso_hom,
      whiskerRightIso_hom,
      eqToIso.hom,
      eqToIso.inv,
      Bicategory.Strict.associator_eqToIso,
      Bicategory.Strict.leftUnitor_eqToIso,
      evUnitL_hom,
      evUnitR_inv,
      lunitTensorLunitInv_hom,
      evAssocStep_hom,
      evAssocInvStep_hom,
      pentagonInvRight_inv,
      runitInvAssoc_hom,
      tensorRunitRunitInv_inv,
      unitorsAgree_hom,
      assocNat_hom',
      whiskerLeft_eqToHom,
      eqToHom_whiskerRight,
      eqToHom_trans,
      eqToHom_trans_assoc,
      Category.id_comp,
      Category.comp_id,
      Bicategory.id_whiskerRight]
  · -- (C): likewise.
    simp only [
      swallowtailCoev,
      bicategoricalComp,
      BicategoricalCoherence.refl_iso,
      BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.whiskerRight_iso,
      BicategoricalCoherence.assoc_iso,
      BicategoricalCoherence.assoc'_iso,
      Iso.trans_hom,
      Iso.symm_hom,
      Iso.refl_hom,
      whiskerLeftIso_hom,
      whiskerRightIso_hom,
      eqToIso.hom,
      eqToIso.inv,
      Bicategory.Strict.associator_eqToIso,
      Bicategory.Strict.rightUnitor_eqToIso,
      coevUnitL_hom,
      coevUnitR_inv,
      lunitAssocInv_hom,
      coevAssocInvStep_hom,
      coevAssocStep_hom,
      pentagonInvLeft_hom,
      lunitInvIsoRunitInv_hom,
      runitAssoc_inv,
      middleTwoUnitor_eqToIso,
      assocNat_hom',
      whiskerLeft_eqToHom,
      eqToHom_whiskerRight,
      eqToHom_trans,
      eqToHom_trans_assoc,
      Category.id_comp,
      Category.comp_id,
      Bicategory.id_whiskerRight]
end GrayForm

end Cattrace.MonoidalBicategory.DualPair
