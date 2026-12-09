import Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisProduct
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorZeta
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorTensor
import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeak
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.BraidingLeftUnitor
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Struct

/-!
# The two combined unit statements against the candidates of the unit-syllepsis product

Three theorems, proved, no `sorry`; each takes a combined unit statement as a HYPOTHESIS, and nothing in this module proves one
(typed and proved by SHEAF G4 hand UN, 2026-12-02).

## In words

`I` is the unit 0-cell, `U_W` the identity 1-cell, `b` the braiding, `L_W`, `R_W` the unitors, `ν` the syllepsis,
`u_W : b_{I,W} ⊙ R_W ≅ L_W` the unit cell `braidUnitUIso W` (`Cattrace.Bicategory.Monoidal.BraidingUnit`) and `ζ_W : b_{W,I} ⊙ L_W ≅ R_W` the unit
cell `braidUnitZetaIso W` (`Cattrace.Bicategory.Monoidal.BraidingLeftUnitor`). The candidates `unitUTensorCandidate X Z`,
`unitZetaTensorCandidate Z T`, their halves `unitUTensorPre`, `unitUTensorPost`, `unitZetaTensorPre`, `unitZetaTensorPost` and the
proposition `UnitSyllepsisProduct X Z` — the declaration docstring's (PROD) — are those of
`Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisProduct`. The two combined unit statements are the propositions
`BraidNatRunitTensorWeak X Z` (`Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorTensor`; the declaration docstring's (Ξ₁₂)) and
`BraidNatLunitTensorWeak Z T` (`Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorZeta`): each says that a pseudonaturality square of
`b` at a unitor, whiskered, is a chain of cells through `u`, resp. `ζ`, at a tensor.

* `unitUTensorCandidate_eq_of_runitTensor X Z (h : BraidNatRunitTensorWeak X Z) :
  unitUTensorCandidate X Z = whiskerRightIso (braidUnitUIso (X ⊗ Z)) (braid X Z)` — under the hypothesis the candidate is the true cell
  `u_{X⊗Z}` whiskered by the crossing `b_{X,Z}`.
* `unitZetaTensorCandidate_eq_of_lunitTensor Z T (h : BraidNatLunitTensorWeak Z T) :
  unitZetaTensorCandidate Z T = whiskerRightIso (braidUnitZetaIso (Z ⊗ T)) (braid Z T)` — the mirror: the candidate is `ζ_{Z⊗T}` whiskered
  by `b_{Z,T}`.
* `unitSyllepsisProduct_of_runitTensor_of_lunitTensor X Z (hJ : BraidNatRunitTensorWeak X Z) (hH : BraidNatLunitTensorWeak Z X) :
  UnitSyllepsisProduct X Z` — the two hypotheses, as typed, give the product.

## The classes and the proofs

The two candidate theorems bind `BraidedMonoidalBicategoryHexStructWeak`. In each, the hypothesis rewrites the whiskered square
(`braidNat (runit X) (𝟙 Z)` behind `a•_{I,X,Z} ⊙ (b_{I,X} ⊗ U_Z)`, resp. `braidNat (𝟙 Z) (lunit T)` behind `a_{Z,T,I} ⊙ (U_Z ⊗ b_{T,I})`) as its split
chain; unfolded, that chain is the first half of the candidate, the inverse of the true cell whiskered by the crossing, and the second
half (the tactic `bicategory` proves the re-bracketing); the candidate is the two halves around the inverse of the square, so the
halves cancel.

`unitSyllepsisProduct_of_runitTensor_of_lunitTensor` binds `SymmetricMonoidalBicategoryWeak`, the class over which the landed unit syllepsis relation is
stated. It rewrites the two candidates by the first two theorems and closes with two landed facts: `braidUnitU_naturality (braid X Z)`
(`Cattrace.Bicategory.Monoidal.BraidingUnit`: `u` is natural at the crossing) and `syllepsis_unit_left_weak (Z ⊗ X)`
(`Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeak`: `(b_{I,W} ◁ ζ_W) ; u_W = (ν_{I,W} ▷ L_W) ; l°` up to the associator, at `W = Z ⊗ X`).

**Source.** No document states it (see `Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisProduct`). No datum, no event and no box occurs.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section Candidates

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- (Ξ₁₂) says that the candidate is `u_{X⊗Z} ▷ b_{X,Z}`. -/
theorem unitUTensorCandidate_eq_of_runitTensor (X Z : B) (h : BraidNatRunitTensorWeak X Z) :
    unitUTensorCandidate X Z = whiskerRightIso (braidUnitUIso (X ⊗ Z)) (braid X Z) := by
  unfold BraidNatRunitTensorWeak at h
  have hS : (whiskerLeftIso (assocInv (unitObj B) X Z ≫ (braid (unitObj B) X ⊗ₘ 𝟙 Z))
        (braidNat (runit X) (𝟙 Z))).hom =
      (unitUTensorPre X Z).hom ≫ (braidUnitUIso (X ⊗ Z)).inv ▷ braid X Z ≫ (unitUTensorPost X Z).hom := by
    rw [h]
    simp only [braidNatRunitTensorSplitW, unitUTensorPre, unitUTensorPost, bicategoricalIsoComp, Iso.trans_hom,
      Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  have hSinv : (whiskerLeftIso (assocInv (unitObj B) X Z ≫ (braid (unitObj B) X ⊗ₘ 𝟙 Z))
        (braidNat (runit X) (𝟙 Z))).inv =
      (unitUTensorPost X Z).inv ≫ (braidUnitUIso (X ⊗ Z)).hom ▷ braid X Z ≫ (unitUTensorPre X Z).inv := by
    refine (cancel_epi (whiskerLeftIso (assocInv (unitObj B) X Z ≫ (braid (unitObj B) X ⊗ₘ 𝟙 Z))
      (braidNat (runit X) (𝟙 Z))).hom).1 ?_
    rw [Iso.hom_inv_id, hS]
    simp
  apply Iso.ext
  simp only [unitUTensorCandidate, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  rw [hSinv]
  simp

/-- The mirror combined leaf says that the candidate is `ζ_{Z⊗T} ▷ b_{Z,T}`. -/
theorem unitZetaTensorCandidate_eq_of_lunitTensor (Z T : B) (h : BraidNatLunitTensorWeak Z T) :
    unitZetaTensorCandidate Z T = whiskerRightIso (braidUnitZetaIso (Z ⊗ T)) (braid Z T) := by
  unfold BraidNatLunitTensorWeak at h
  have hS : (whiskerLeftIso (assoc Z T (unitObj B) ≫ (𝟙 Z ⊗ₘ braid T (unitObj B)))
        (braidNat (𝟙 Z) (lunit T))).hom =
      (unitZetaTensorPre Z T).hom ≫ (braidUnitZetaIso (Z ⊗ T)).inv ▷ braid Z T ≫ (unitZetaTensorPost Z T).hom := by
    rw [h]
    simp only [braidNatLunitTensorSplitW, unitZetaTensorPre, unitZetaTensorPost, bicategoricalIsoComp, Iso.trans_hom,
      Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  have hSinv : (whiskerLeftIso (assoc Z T (unitObj B) ≫ (𝟙 Z ⊗ₘ braid T (unitObj B)))
        (braidNat (𝟙 Z) (lunit T))).inv =
      (unitZetaTensorPost Z T).inv ≫ (braidUnitZetaIso (Z ⊗ T)).hom ▷ braid Z T ≫ (unitZetaTensorPre Z T).inv := by
    refine (cancel_epi (whiskerLeftIso (assoc Z T (unitObj B) ≫ (𝟙 Z ⊗ₘ braid T (unitObj B)))
      (braidNat (𝟙 Z) (lunit T))).hom).1 ?_
    rw [Iso.hom_inv_id, hS]
    simp
  apply Iso.ext
  simp only [unitZetaTensorCandidate, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  rw [hSinv]
  simp

end Candidates

section Product

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **Claim (i)**: the two combined unit leaves, as typed, give (PROD). -/
theorem unitSyllepsisProduct_of_runitTensor_of_lunitTensor (X Z : B) (hJ : BraidNatRunitTensorWeak X Z)
    (hH : BraidNatLunitTensorWeak Z X) : UnitSyllepsisProduct X Z := by
  unfold UnitSyllepsisProduct
  rw [unitUTensorCandidate_eq_of_runitTensor X Z hJ, unitZetaTensorCandidate_eq_of_lunitTensor Z X hH]
  have hSig : (α_ (braid (unitObj B) (Z ⊗ X)) (braid (Z ⊗ X) (unitObj B)) (lunit (Z ⊗ X))).hom ≫
        braid (unitObj B) (Z ⊗ X) ◁ (braidUnitZetaIso (Z ⊗ X)).hom ≫ (braidUnitUIso (Z ⊗ X)).hom =
      (syllepsis (unitObj B) (Z ⊗ X)).hom ▷ lunit (Z ⊗ X) ≫ (λ_ (lunit (Z ⊗ X))).hom :=
    syllepsis_unit_left_weak (Z ⊗ X)
  have hN : (𝟙 (unitObj B) ⊗ₘ braid X Z) ◁ (braidUnitUIso (Z ⊗ X)).hom ≫ (lunitNat (braid X Z)).hom =
      (compNat (braidNat (𝟙 (unitObj B)) (braid X Z)) (runitNat (braid X Z))).hom ≫
        (braidUnitUIso (X ⊗ Z)).hom ▷ braid X Z :=
    braidUnitU_naturality (braid X Z)
  apply Iso.ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ (𝟙 (unitObj B) ⊗ₘ braid X Z) ◁
            ((braid (unitObj B) (Z ⊗ X) ◁ (braidUnitZetaIso (Z ⊗ X)).hom) ▷ braid Z X) ⊗≫
          (((compNat (braidNat (𝟙 (unitObj B)) (braid X Z)) (runitNat (braid X Z))).hom ≫
            (braidUnitUIso (X ⊗ Z)).hom ▷ braid X Z) ≫ (lunitNat (braid X Z)).inv) ▷ braid Z X ⊗≫
          𝟙 ((𝟙 (unitObj B) ⊗ₘ braid X Z) ≫ (lunit (Z ⊗ X) ≫ braid Z X)) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 (unitObj B) ⊗ₘ braid X Z) ◁
            ((braid (unitObj B) (Z ⊗ X) ◁ (braidUnitZetaIso (Z ⊗ X)).hom) ▷ braid Z X) ⊗≫
          ((𝟙 (unitObj B) ⊗ₘ braid X Z) ◁ (braidUnitUIso (Z ⊗ X)).hom) ▷ braid Z X ⊗≫
          𝟙 ((𝟙 (unitObj B) ⊗ₘ braid X Z) ≫ (lunit (Z ⊗ X) ≫ braid Z X)) := by
        rw [← hN]
        simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = 𝟙 _ ⊗≫ (𝟙 (unitObj B) ⊗ₘ braid X Z) ◁
            (((α_ (braid (unitObj B) (Z ⊗ X)) (braid (Z ⊗ X) (unitObj B)) (lunit (Z ⊗ X))).hom ≫
              braid (unitObj B) (Z ⊗ X) ◁ (braidUnitZetaIso (Z ⊗ X)).hom ≫ (braidUnitUIso (Z ⊗ X)).hom) ▷ braid Z X) ⊗≫
          𝟙 ((𝟙 (unitObj B) ⊗ₘ braid X Z) ≫ (lunit (Z ⊗ X) ≫ braid Z X)) := by
        bicategory
    _ = _ := by
        rw [hSig]
        bicategory

end Product

end Cattrace.BraidedMonoidalBicategory
