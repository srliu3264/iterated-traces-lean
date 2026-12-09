import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.BraidUnitWordTrivializationMirror
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitMatesMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles

/-!
# `τ°' ≅ a` through `θ₁°` and `runitAssoc`

G3 hand PX, 2026-12-02, for Prefix° of the upper swaps residue (Σ°) (instance of DAG node `lem_three_block_cyclic_shift_compat_weak`). The lower proof
of the split (`lunitInvUnitSplit_eq_stock`, `SwapsResidue.PrefixUnitSplit`) reads `tauIsoAssocInv` as `θ₁ ▷ (L•_I ⊗ U)` followed by
`Swallowtail.lunitAssocInv I I` (its private `tauIsoAssocInv_hom_eq_lunitAssocInv`). The mirror statement,

  `tauIsoAssocInvMirror = θ₁° ▷ (U ⊗ R•_I) ; Swallowtail.runitAssoc I I`   on `hom`,

is the ONE step of the split that is not a token mirror of the lower proof: `Swallowtail.lunitAssocInv` carries the inverse counit of `a` and `λ_{I,I}⁻¹`,
while `Swallowtail.runitAssoc` is built with Stay's `ρ_{I,I}` directly, and the mirrored `θ₂°` carries `ρ_{I,I}` solved along `a`
(`rightTwoUnitorAssocInv`). Proof: unfold; the two `μ̂` cancel; the unit `η^a` inserted by the mirrored `μ` passes `θ₁°` and `ρ_{I,I}` by the
interchange law and meets the counit `ε^a` of `rightTwoUnitorAssocInv` in the left triangle of `a ⊣ a•` (`assocUnit_assocCounit_left`); what is left is
`runitAssoc` letter for letter (`runitAssoc_hom_comp`, with the unit of `U ⊗ R_I` unfolded). Monoidal content; the binder is that of
`tauIsoAssocInvMirror`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

local notation "I" => unitObj B

/-- `τ°' ≅ a` through `θ₁°`: `tauIsoAssocInvMirror` is `θ₁° ▷ (U ⊗ R•_I)` followed by `Swallowtail.runitAssoc I I : R_{I⊗I} ⊙ (U ⊗ R•_I) ≅ a`
(the mirror of `tauIsoAssocInv_hom_eq_lunitAssocInv` of `SwapsResidue.PrefixUnitSplit`; one triangle of `a ⊣ a•`). -/
theorem tauIsoAssocInvMirror_hom_eq_runitAssoc :
    (tauIsoAssocInvMirror (B := B)).hom =
      (unitorsAgreeStep₁Mirror (B := B)).hom ▷ (𝟙 I ⊗ₘ runitInv I) ≫ (Swallowtail.runitAssoc I I).hom := by
  have hη : (whiskerLeftEquivUnit I (runitUnitI (B := B))).inv =
      (tensorLeftComp I (runit I) (runitInv I)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ (runitUnit I).inv) ≫
        ((tensorFun B).mapId (I, I ⊗ I)).hom := by
    simp only [whiskerLeftEquivUnit, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
      Category.assoc]
  have tri := assocUnit_assocCounit_left (B := B) I I I
  rw [runitAssoc_hom_comp]
  simp only [tauIsoAssocInvMirror, unitorsAgreeStep₂Mirror, rightTwoUnitorAssocInv, varTgtFirst, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  trans (𝟙 _ ⊗≫ (assocUnit I I I).hom ▷ ((runit I ⊗ₘ 𝟙 I) ≫ (𝟙 I ⊗ₘ runitInv I)) ⊗≫
      assoc I I I ◁ (((middleTwoUnitorMirror I I).inv ≫ (middleTwoUnitorMirror I I).hom) ▷ (𝟙 I ⊗ₘ runitInv I)) ⊗≫
      (assoc I I I ≫ assocInv I I I) ◁ ((unitorsAgreeStep₁Mirror (B := B)).hom ▷ (𝟙 I ⊗ₘ runitInv I) ≫
        (rightTwoUnitor I I).hom ▷ (𝟙 I ⊗ₘ runitInv I)) ⊗≫
      assoc I I I ◁ ((assocCounit I I I).hom ▷ ((𝟙 I ⊗ₘ runit I) ≫ (𝟙 I ⊗ₘ runitInv I))) ⊗≫
      assoc I I I ◁ (whiskerLeftEquivUnit I runitUnitI).inv ⊗≫ 𝟙 _)
  · bicategory
  rw [Iso.inv_hom_id]
  trans (𝟙 _ ⊗≫ ((assocUnit I I I).hom ▷ ((runit I ⊗ₘ 𝟙 I) ≫ (𝟙 I ⊗ₘ runitInv I)) ≫
        (assoc I I I ≫ assocInv I I I) ◁ ((unitorsAgreeStep₁Mirror (B := B)).hom ▷ (𝟙 I ⊗ₘ runitInv I) ≫
          (rightTwoUnitor I I).hom ▷ (𝟙 I ⊗ₘ runitInv I))) ⊗≫
      assoc I I I ◁ ((assocCounit I I I).hom ▷ ((𝟙 I ⊗ₘ runit I) ≫ (𝟙 I ⊗ₘ runitInv I))) ⊗≫
      assoc I I I ◁ (whiskerLeftEquivUnit I runitUnitI).inv ⊗≫ 𝟙 _)
  · bicategory
  rw [← whisker_exchange]
  trans (𝟙 _ ⊗≫ (unitorsAgreeStep₁Mirror (B := B)).hom ▷ (𝟙 I ⊗ₘ runitInv I) ⊗≫ (rightTwoUnitor I I).hom ▷ (𝟙 I ⊗ₘ runitInv I) ⊗≫
      ((assocUnit I I I).hom ▷ assoc I I I ≫ (α_ (assoc I I I) (assocInv I I I) (assoc I I I)).hom ≫
        assoc I I I ◁ (assocCounit I I I).hom) ▷ ((𝟙 I ⊗ₘ runit I) ≫ (𝟙 I ⊗ₘ runitInv I)) ⊗≫
      assoc I I I ◁ (whiskerLeftEquivUnit I runitUnitI).inv ⊗≫ 𝟙 _)
  · bicategory
  rw [tri, hη]
  bicategory

end Cattrace.BraidedMonoidalBicategory
