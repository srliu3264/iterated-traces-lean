import Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisDefects
import Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisProduct
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorZeta
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorTensor
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.BraidingLeftUnitor
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Struct

/-!
# The two combined unit leaves up to their defects: formal, no hypothesis

Two cells and six theorems, proved, no `sorry` (typed and proved by SHEAF G4 hand UN, 2026-12-02). Generic in two 0-cells: no event
and no syllepsis cell occur.

`I` is the unit 0-cell, `U_W` the identity 1-cell, `b` the braiding, `a`, `a•` the associator and its adjoint inverse, `L_W`, `R_W` the
unitors, `u_W = braidUnitUIso W` and `ζ_W = braidUnitZetaIso W` the two unit cells of the braiding. Two propositions are called the
combined unit leaves:

* (Ξ₁₂) `BraidNatRunitTensorWeak X Z` (`Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorTensor`): the pseudonaturality square
  `braidNat (runit X) (𝟙 Z)`, whiskered on the left by `a•_{I,X,Z} ⊙ (b_{I,X} ⊗ U_Z)`, IS the split chain `braidNatRunitTensorSplitW X Z`;
* (Ξ₃₅), the mirror leaf, `BraidNatLunitTensorWeak Z T` (`Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorZeta`): the square
  `braidNat (𝟙 Z) (lunit T)`, whiskered on the left by `a_{Z,T,I} ⊙ (U_Z ⊗ b_{T,I})`, IS the split chain `braidNatLunitTensorSplitW Z T`.

Each split chain holds a true unit cell at a tensor, `u_{X⊗Z}⁻¹ ▷ b_{X,Z}` or `ζ_{Z⊗T}⁻¹ ▷ b_{Z,T}`, between its first two cells
(`unitUTensorPre X Z`, `unitZetaTensorPre Z T`) and its last four (`unitUTensorPost X Z`, `unitZetaTensorPost Z T`):

* `braidNatRunitTensorSplitW_eq X Z`, `braidNatLunitTensorSplitW_eq Z T` — the two split chains written in that form.

The defects `δ_J(X,Z) = unitUTensorDefect X Z` and `δ_H(Z,T) = unitZetaTensorDefect Z T`
(`Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisDefects`) compare the candidate for the unit cell at a tensor with the true cell.
WITHOUT its leaf, each whiskered square is its split chain PRECEDED BY THE DEFECT, read on the source word of the leaf:

* `unitUTensorDefectAtRunitTensor X Z` — `δ_J(X,Z)⁻¹` conjugated by `unitUTensorPre X Z`: a 2-automorphism of
  `(a•_{I,X,Z} ⊙ (b_{I,X} ⊗ U_Z)) ⊙ ((R_X ⊗ U_Z) ⊙ b_{X,Z})`;
* `unitZetaTensorDefectAtLunitTensor Z T` — `δ_H(Z,T)⁻¹` conjugated by `unitZetaTensorPre Z T`: a 2-automorphism of
  `(a_{Z,T,I} ⊙ (U_Z ⊗ b_{T,I})) ⊙ ((U_Z ⊗ L_T) ⊙ b_{Z,T})`;
* `braidNatRunitTensor_defect_form X Z` — the whiskered square `braidNat (runit X) (𝟙 Z)` is
  `unitUTensorDefectAtRunitTensor X Z ≪≫ braidNatRunitTensorSplitW X Z`;
* `braidNatLunitTensor_defect_form Z T` — the whiskered square `braidNat (𝟙 Z) (lunit T)` is
  `unitZetaTensorDefectAtLunitTensor Z T ≪≫ braidNatLunitTensorSplitW Z T`;
* `unitUTensorDefectAtRunitTensor_eq_refl_of_runitTensor`, `unitZetaTensorDefectAtLunitTensor_eq_refl_of_lunitTensor` — with its leaf as a hypothesis, the defect
  at the leaf is the identity.

Where a proof would rewrite a whiskered square by its split chain, using the leaf, the defect form rewrites it by the defect
followed by the split chain, with no hypothesis.

**The class.** Typed over `BraidedMonoidalBicategoryHexStructWeak`, and the theorems bind it.

**Proof.** Unfolding of the definitions, the cancellation of isomorphisms with their inverses and the tactic `bicategory`; the last
two theorems use `unitUTensorDefect_eq_refl_of_runitTensor` and `unitZetaTensorDefect_eq_refl_of_lunitTensor` of
`Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisDefects`.

**Source.** No document states them; the defects belong to the treatment of the unit cells of the braiding in this formalization.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

noncomputable section

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- The split chain of (Ξ₁₂) through the cells of the candidate: the first two cells, `u_{X⊗Z}⁻¹ ▷ b_{X,Z}`, the last four cells. -/
theorem braidNatRunitTensorSplitW_eq (X Z : B) :
    braidNatRunitTensorSplitW X Z =
      unitUTensorPre X Z ≪≫ (whiskerRightIso (braidUnitUIso (X ⊗ Z)) (braid X Z)).symm ≪≫ unitUTensorPost X Z := by
  ext
  simp only [braidNatRunitTensorSplitW, unitUTensorPre, unitUTensorPost, bicategoricalIsoComp, Iso.trans_hom,
    Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerRightIso_inv]
  bicategory

/-- The split chain of (Ξ₃₅) through the cells of the candidate: the first two cells, `ζ_{Z⊗T}⁻¹ ▷ b_{Z,T}`, the last four cells. -/
theorem braidNatLunitTensorSplitW_eq (Z T : B) :
    braidNatLunitTensorSplitW Z T =
      unitZetaTensorPre Z T ≪≫ (whiskerRightIso (braidUnitZetaIso (Z ⊗ T)) (braid Z T)).symm ≪≫ unitZetaTensorPost Z T := by
  ext
  simp only [braidNatLunitTensorSplitW, unitZetaTensorPre, unitZetaTensorPost, bicategoricalIsoComp, Iso.trans_hom,
    Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerRightIso_inv]
  bicategory

/-- **The defect of `u` at a tensor, read on the source word of the leaf (Ξ₁₂)**: `δ_J(X,Z)⁻¹` conjugated by the first two cells of the chain;
a 2-automorphism of `(a•_{I,X,Z} ⊙ (b_{I,X} ⊗ U_Z)) ⊙ ((R_X ⊗ U_Z) ⊙ b_{X,Z})`. -/
def unitUTensorDefectAtRunitTensor (X Z : B) :
    (assocInv (unitObj B) X Z ≫ (braid (unitObj B) X ⊗ₘ 𝟙 Z)) ≫ ((runit X ⊗ₘ 𝟙 Z) ≫ braid X Z) ≅
      (assocInv (unitObj B) X Z ≫ (braid (unitObj B) X ⊗ₘ 𝟙 Z)) ≫ ((runit X ⊗ₘ 𝟙 Z) ≫ braid X Z) :=
  unitUTensorPre X Z ≪≫ (unitUTensorDefect X Z).symm ≪≫ (unitUTensorPre X Z).symm

/-- **The defect of `ζ` at a tensor, read on the source word of the mirror leaf (Ξ₃₅)**: `δ_H(Z,T)⁻¹` conjugated by the first two cells of the
chain; a 2-automorphism of `(a_{Z,T,I} ⊙ (U_Z ⊗ b_{T,I})) ⊙ ((U_Z ⊗ L_T) ⊙ b_{Z,T})`. -/
def unitZetaTensorDefectAtLunitTensor (Z T : B) :
    (assoc Z T (unitObj B) ≫ (𝟙 Z ⊗ₘ braid T (unitObj B))) ≫ ((𝟙 Z ⊗ₘ lunit T) ≫ braid Z T) ≅
      (assoc Z T (unitObj B) ≫ (𝟙 Z ⊗ₘ braid T (unitObj B))) ≫ ((𝟙 Z ⊗ₘ lunit T) ≫ braid Z T) :=
  unitZetaTensorPre Z T ≪≫ (unitZetaTensorDefect Z T).symm ≪≫ (unitZetaTensorPre Z T).symm

/-- **(Ξ₁₂) up to its defect** (no hypothesis): the square of the braiding at the right unitor, whiskered, is the defect followed by the
split chain. -/
theorem braidNatRunitTensor_defect_form (X Z : B) :
    whiskerLeftIso (assocInv (unitObj B) X Z ≫ (braid (unitObj B) X ⊗ₘ 𝟙 Z)) (braidNat (runit X) (𝟙 Z)) =
      unitUTensorDefectAtRunitTensor X Z ≪≫ braidNatRunitTensorSplitW X Z := by
  rw [braidNatRunitTensorSplitW_eq]
  ext
  simp only [unitUTensorDefectAtRunitTensor, unitUTensorDefect, unitUTensorCandidate, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- **(Ξ₃₅) up to its defect** (no hypothesis): the square of the braiding at the left unitor, whiskered, is the defect followed by the
split chain. -/
theorem braidNatLunitTensor_defect_form (Z T : B) :
    whiskerLeftIso (assoc Z T (unitObj B) ≫ (𝟙 Z ⊗ₘ braid T (unitObj B))) (braidNat (𝟙 Z) (lunit T)) =
      unitZetaTensorDefectAtLunitTensor Z T ≪≫ braidNatLunitTensorSplitW Z T := by
  rw [braidNatLunitTensorSplitW_eq]
  ext
  simp only [unitZetaTensorDefectAtLunitTensor, unitZetaTensorDefect, unitZetaTensorCandidate, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- With the leaf (Ξ₁₂) the defect at the leaf is the identity. -/
theorem unitUTensorDefectAtRunitTensor_eq_refl_of_runitTensor (X Z : B) (h : BraidNatRunitTensorWeak X Z) :
    unitUTensorDefectAtRunitTensor X Z = Iso.refl _ := by
  ext
  simp only [unitUTensorDefectAtRunitTensor, unitUTensorDefect_eq_refl_of_runitTensor X Z h, Iso.trans_hom, Iso.symm_hom, Iso.refl_inv,
    Iso.refl_hom, Category.id_comp, Iso.hom_inv_id]

/-- With the mirror leaf (Ξ₃₅) the defect at the leaf is the identity. -/
theorem unitZetaTensorDefectAtLunitTensor_eq_refl_of_lunitTensor (Z T : B) (h : BraidNatLunitTensorWeak Z T) :
    unitZetaTensorDefectAtLunitTensor Z T = Iso.refl _ := by
  ext
  simp only [unitZetaTensorDefectAtLunitTensor, unitZetaTensorDefect_eq_refl_of_lunitTensor Z T h, Iso.trans_hom, Iso.symm_hom, Iso.refl_inv,
    Iso.refl_hom, Category.id_comp, Iso.hom_inv_id]

end

end BraidedMonoidalBicategory

end Cattrace
