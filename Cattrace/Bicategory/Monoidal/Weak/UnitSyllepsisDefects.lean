import Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisProductOfRunitLunitTensor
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
# The two unit defects, and the unit-syllepsis product as their cancellation

Three cells (the two defects and a carrier), one theorem over an ARBITRARY category and ten theorems about the cells, all proved; no
`sorry`, no new unit statement (typed and proved by SHEAF G4 hand UN, 2026-12-02).

## In words

`I` is the unit 0-cell, `U_W` the identity 1-cell, `b` the braiding, `L_W`, `R_W` the unitors, `ν` the syllepsis,
`u_W : b_{I,W} ⊙ R_W ≅ L_W` the unit cell `braidUnitUIso W` (`Cattrace.Bicategory.Monoidal.BraidingUnit`) and `ζ_W : b_{W,I} ⊙ L_W ≅ R_W` the unit
cell `braidUnitZetaIso W` (`Cattrace.Bicategory.Monoidal.BraidingLeftUnitor`). The candidates `unitUTensorCandidate X Z`,
`unitZetaTensorCandidate Z T` and the proposition `UnitSyllepsisProduct X Z` are those of
`Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisProduct`: the candidates are built from the unit cells at ONE factor and stand where
`u_{X⊗Z} ▷ b_{X,Z}` and `ζ_{Z⊗T} ▷ b_{Z,T}` stand. Their DEFECTS measure candidate against true cell:

* `unitUTensorDefect X Z := (u_{X⊗Z} ▷ b_{X,Z})⁻¹ ; unitUTensorCandidate X Z`, a 2-automorphism of `L_{X⊗Z} ⊙ b_{X,Z}` (the declaration
  docstring's `δ_J(X, Z)`);
* `unitZetaTensorDefect Z T := (ζ_{Z⊗T} ▷ b_{Z,T})⁻¹ ; unitZetaTensorCandidate Z T`, a 2-automorphism of `R_{Z⊗T} ⊙ b_{Z,T}` (the declaration
  docstring's `δ_H(Z, T)`).

`unitUTensorCandidate_eq_defect`, `unitZetaTensorCandidate_eq_defect`: the candidate is the true cell followed by the defect.
`unitUTensorDefect_eq_refl_iff`, `unitZetaTensorDefect_eq_refl_iff`: the defect is the identity exactly when the candidate is the true
cell. `unitUTensorDefect_eq_refl_of_runitTensor`, `unitZetaTensorDefect_eq_refl_of_lunitTensor`: it is the identity under the combined unit
statement — `BraidNatRunitTensorWeak X Z` (`Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorTensor`; the declaration docstring's
(Ξ₁₂)), resp. `BraidNatLunitTensorWeak Z T` (`Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorZeta`; the docstring's (Ξ₃₅)) — by
`unitUTensorCandidate_eq_of_runitTensor`, `unitZetaTensorCandidate_eq_of_lunitTensor` (`Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisProductOfRunitLunitTensor`).

`unitDefectCarrier X Z : (U_I ⊗ b_{X,Z}) ⊙ (b_{I,Z⊗X} ⊙ (R_{Z⊗X} ⊙ b_{Z,X})) ≅ (L_{X⊗Z} ⊙ b_{X,Z}) ⊙ b_{Z,X}` — the true cells of the naturality square of `u`
at the crossing `b_{X,Z}`: the pasting `compNat (braidNat (𝟙 I) (braid X Z)) (runitNat (braid X Z))` of the pseudonaturality squares of `b`
and of `R`, then `u_{X⊗Z} ▷ b_{X,Z}`, both whiskered by `b_{Z,X}`. It leads from the 1-cell on which the `ζ`-defect at `Z ⊗ X` stands (whiskered
in front by `(U_I ⊗ b_{X,Z}) ⊙ b_{I,Z⊗X}`) to the 1-cell on which the `u`-defect at `X ⊗ Z` stands (whiskered behind by `b_{Z,X}`).

## The cancellation

* `unitSyllepsis_transported X Z` — no hypothesis: the chain of `UnitSyllepsisProduct X Z` with the two candidates replaced by the true
  cells `ζ_{Z⊗X} ▷ b_{Z,X}`, `u_{X⊗Z} ▷ b_{X,Z}` equals its right side, `ν_{I,Z⊗X} ▷ L_{Z⊗X}` and the left unitor of the bicategory, whiskered.
* `unitSyllepsisProduct_iff_unitDefects_cancel X Z` — `UnitSyllepsisProduct X Z` holds exactly when the `ζ`-defect at `Z ⊗ X`, whiskered
  by `(U_I ⊗ b_{X,Z}) ⊙ b_{I,Z⊗X}` and conjugated by the carrier, composed with the `u`-defect at `X ⊗ Z` whiskered by `b_{Z,X}`, is the identity of
  `(L_{X⊗Z} ⊙ b_{X,Z}) ⊙ b_{Z,X}`.
* `unitDefects_cancel X Z (h : UnitSyllepsisProduct X Z)` — one direction of it; `unitDefects_transport` — the same as a transport:
  the carrier turns the whiskered `ζ`-defect into the inverse of the whiskered `u`-defect.

## The classes and the proofs

The three cells and the theorems about one defect bind `BraidedMonoidalBicategoryHexStructWeak`; the cancellation binds
`SymmetricMonoidalBicategoryWeak`, the class over which the landed unit syllepsis relation is stated.

* `Cattrace.unitDefects_cancel_abs_iff` — any category, Mathlib only: two chains of isomorphisms with common ends, a common middle and
  a common tail, and the letters `zc`, `uc` against `zt`, `ut`, are equal exactly when the defect of `z`, carried by the middle and
  `ut`, cancels the defect of `u` (cancel the common ends).
* `unitSyllepsis_transported`: the landed `syllepsis_unit_left_weak (Z ⊗ X)` (`Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeak`),
  whiskered, and `braidUnitU_naturality (braid X Z)` (`Cattrace.Bicategory.Monoidal.BraidingUnit`); the tactic `bicategory` proves the
  re-bracketings.
* `unitSyllepsisProduct_iff_unitDefects_cancel`: the product says that the pair of candidates satisfies the relation that the true
  pair satisfies by `unitSyllepsis_transported`; the two chains differ by the two defects, and `unitDefects_cancel_abs_iff` reads the
  equality as their cancellation.

**Source.** No document states it (see `Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisProduct`). No datum, no event and no box occurs.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

/-- **The abstract cancellation** (an identity in any category): two chains with common ends `r₀ ≪≫ c₀`, common middle
`c₁ ≪≫ m ≪≫ c₂`, common tail `c₃ ≪≫ n ≪≫ c₄ ≪≫ r₁` and the letters `zc`, `uc` against `zt`, `ut` are equal iff the defect of `z`, carried by
`c₁ ≪≫ m ≪≫ c₂ ≪≫ ut`, cancels the defect of `u`. -/
theorem unitDefects_cancel_abs_iff {C : Type u} [Category.{v} C] {s₀ s f₁ f₂ m₁ m₂ g₁ g₂ n₁ n₂ t t₀ : C}
    (r₀ : s₀ ≅ s) (c₀ : s ≅ f₁) (zt zc : f₁ ≅ f₂) (c₁ : f₂ ≅ m₁) (m : m₁ ≅ m₂) (c₂ : m₂ ≅ g₁) (ut uc : g₁ ≅ g₂)
    (c₃ : g₂ ≅ n₁) (n : n₁ ≅ n₂) (c₄ : n₂ ≅ t) (r₁ : t ≅ t₀) :
    (r₀ ≪≫ c₀ ≪≫ zc ≪≫ c₁ ≪≫ m ≪≫ c₂ ≪≫ uc ≪≫ c₃ ≪≫ n ≪≫ c₄ ≪≫ r₁ =
        r₀ ≪≫ c₀ ≪≫ zt ≪≫ c₁ ≪≫ m ≪≫ c₂ ≪≫ ut ≪≫ c₃ ≪≫ n ≪≫ c₄ ≪≫ r₁) ↔
      (c₁ ≪≫ m ≪≫ c₂ ≪≫ ut).inv ≫ (zt.symm ≪≫ zc).hom ≫ (c₁ ≪≫ m ≪≫ c₂ ≪≫ ut).hom ≫ (ut.symm ≪≫ uc).hom = 𝟙 g₂ := by
  have key : (r₀ ≪≫ c₀ ≪≫ zc ≪≫ c₁ ≪≫ m ≪≫ c₂ ≪≫ uc ≪≫ c₃ ≪≫ n ≪≫ c₄ ≪≫ r₁ =
        r₀ ≪≫ c₀ ≪≫ zt ≪≫ c₁ ≪≫ m ≪≫ c₂ ≪≫ ut ≪≫ c₃ ≪≫ n ≪≫ c₄ ≪≫ r₁) ↔
      zc.hom ≫ c₁.hom ≫ m.hom ≫ c₂.hom ≫ uc.hom = zt.hom ≫ c₁.hom ≫ m.hom ≫ c₂.hom ≫ ut.hom := by
    constructor
    · intro h
      have h' := congrArg Iso.hom h
      simp only [Iso.trans_hom] at h'
      have h'' := (cancel_epi c₀.hom).1 ((cancel_epi r₀.hom).1 h')
      refine (cancel_mono (c₃.hom ≫ n.hom ≫ c₄.hom ≫ r₁.hom)).1 ?_
      simpa only [Category.assoc] using h''
    · intro h
      apply Iso.ext
      simp only [Iso.trans_hom]
      have h' := congrArg (fun x => r₀.hom ≫ c₀.hom ≫ x ≫ c₃.hom ≫ n.hom ≫ c₄.hom ≫ r₁.hom) h
      simpa only [Category.assoc] using h'
  rw [key]
  constructor
  · intro h
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
    rw [h]
    simp only [Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  · intro h
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc] at h
    have h' := congrArg (fun x => zt.hom ≫ c₁.hom ≫ m.hom ≫ c₂.hom ≫ ut.hom ≫ x) h
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, Category.comp_id] using h'

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

noncomputable section

section Defects

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- **The defect of `u` at a tensor** `δ_J(X, Z)`: the candidate against the true cell `u_{X⊗Z} ▷ b_{X,Z}`; a 2-automorphism of
`L_{X⊗Z} ⊙ b_{X,Z}`. The combined unit leaf `BraidNatRunitTensorWeak X Z` says that it is the identity. -/
def unitUTensorDefect (X Z : B) : lunit (X ⊗ Z) ≫ braid X Z ≅ lunit (X ⊗ Z) ≫ braid X Z :=
  (whiskerRightIso (braidUnitUIso (X ⊗ Z)) (braid X Z)).symm ≪≫ unitUTensorCandidate X Z

/-- **The defect of `ζ` at a tensor** `δ_H(Z, T)`: the candidate against the true cell `ζ_{Z⊗T} ▷ b_{Z,T}`; a 2-automorphism of
`R_{Z⊗T} ⊙ b_{Z,T}`. The mirror combined leaf `BraidNatLunitTensorWeak Z T` says that it is the identity. -/
def unitZetaTensorDefect (Z T : B) : runit (Z ⊗ T) ≫ braid Z T ≅ runit (Z ⊗ T) ≫ braid Z T :=
  (whiskerRightIso (braidUnitZetaIso (Z ⊗ T)) (braid Z T)).symm ≪≫ unitZetaTensorCandidate Z T

/-- The candidate is the true cell followed by the defect. -/
theorem unitUTensorCandidate_eq_defect (X Z : B) :
    unitUTensorCandidate X Z = whiskerRightIso (braidUnitUIso (X ⊗ Z)) (braid X Z) ≪≫ unitUTensorDefect X Z := by
  simp only [unitUTensorDefect, Iso.self_symm_id_assoc]

/-- The candidate is the true cell followed by the defect. -/
theorem unitZetaTensorCandidate_eq_defect (Z T : B) :
    unitZetaTensorCandidate Z T = whiskerRightIso (braidUnitZetaIso (Z ⊗ T)) (braid Z T) ≪≫ unitZetaTensorDefect Z T := by
  simp only [unitZetaTensorDefect, Iso.self_symm_id_assoc]

/-- The defect of `u` at a tensor is the identity iff the candidate is the true cell. -/
theorem unitUTensorDefect_eq_refl_iff (X Z : B) :
    unitUTensorDefect X Z = Iso.refl _ ↔
      unitUTensorCandidate X Z = whiskerRightIso (braidUnitUIso (X ⊗ Z)) (braid X Z) := by
  constructor
  · intro h
    rw [unitUTensorCandidate_eq_defect, h, Iso.trans_refl]
  · intro h
    rw [unitUTensorDefect, h, Iso.symm_self_id]

/-- The defect of `ζ` at a tensor is the identity iff the candidate is the true cell. -/
theorem unitZetaTensorDefect_eq_refl_iff (Z T : B) :
    unitZetaTensorDefect Z T = Iso.refl _ ↔
      unitZetaTensorCandidate Z T = whiskerRightIso (braidUnitZetaIso (Z ⊗ T)) (braid Z T) := by
  constructor
  · intro h
    rw [unitZetaTensorCandidate_eq_defect, h, Iso.trans_refl]
  · intro h
    rw [unitZetaTensorDefect, h, Iso.symm_self_id]

/-- The combined unit leaf (Ξ₁₂) makes the defect of `u` at the tensor the identity. -/
theorem unitUTensorDefect_eq_refl_of_runitTensor (X Z : B) (h : BraidNatRunitTensorWeak X Z) :
    unitUTensorDefect X Z = Iso.refl _ :=
  (unitUTensorDefect_eq_refl_iff X Z).2 (unitUTensorCandidate_eq_of_runitTensor X Z h)

/-- The mirror combined leaf (Ξ₃₅) makes the defect of `ζ` at the tensor the identity. -/
theorem unitZetaTensorDefect_eq_refl_of_lunitTensor (Z T : B) (h : BraidNatLunitTensorWeak Z T) :
    unitZetaTensorDefect Z T = Iso.refl _ :=
  (unitZetaTensorDefect_eq_refl_iff Z T).2 (unitZetaTensorCandidate_eq_of_lunitTensor Z T h)

/-- **The carrier**: the true cells of the naturality square of `u` at the crossing `b_{X,Z}` — `compNat` of Breen's face
`braidNat (𝟙 I) (braid X Z)` with `runitNat (braid X Z)`, then `u_{X⊗Z}`, both whiskered by `b_{Z,X}` — from the 1-cell on which the
`ζ`-defect at `Z ⊗ X` stands (whiskered in front by `(U_I ⊗ b_{X,Z}) ⊙ b_{I,Z⊗X}`) to the 1-cell on which the `u`-defect at `X ⊗ Z` stands
(whiskered behind by `b_{Z,X}`). -/
def unitDefectCarrier (X Z : B) :
    (𝟙 (unitObj B) ⊗ₘ braid X Z) ≫ (braid (unitObj B) (Z ⊗ X) ≫ (runit (Z ⊗ X) ≫ braid Z X)) ≅
      (lunit (X ⊗ Z) ≫ braid X Z) ≫ braid Z X :=
  Iso.refl ((𝟙 (unitObj B) ⊗ₘ braid X Z) ≫ (braid (unitObj B) (Z ⊗ X) ≫ (runit (Z ⊗ X) ≫ braid Z X))) ≪⊗≫
    whiskerRightIso (compNat (braidNat (𝟙 (unitObj B)) (braid X Z)) (runitNat (braid X Z))) (braid Z X) ≪⊗≫
    whiskerRightIso (whiskerRightIso (braidUnitUIso (X ⊗ Z)) (braid X Z)) (braid Z X)

end Defects

section Cancel

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **The true pair satisfies the relation of the product**: the chain of `UnitSyllepsisProduct X Z` with the two candidates replaced by
the true cells `ζ_{Z⊗X} ▷ b_{Z,X}`, `u_{X⊗Z} ▷ b_{X,Z}` equals its right side — the landed `syllepsis_unit_left_weak (Z ⊗ X)`, whiskered,
and `braidUnitU_naturality (braid X Z)`. No hypothesis. -/
theorem unitSyllepsis_transported (X Z : B) :
    Iso.refl ((𝟙 (unitObj B) ⊗ₘ braid X Z) ≫
          ((braid (unitObj B) (Z ⊗ X) ≫ braid (Z ⊗ X) (unitObj B)) ≫ (lunit (Z ⊗ X) ≫ braid Z X))) ≪⊗≫
        whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ braid X Z)
          (whiskerLeftIso (braid (unitObj B) (Z ⊗ X)) (whiskerRightIso (braidUnitZetaIso (Z ⊗ X)) (braid Z X))) ≪⊗≫
        whiskerRightIso (compNat (braidNat (𝟙 (unitObj B)) (braid X Z)) (runitNat (braid X Z))) (braid Z X) ≪⊗≫
        whiskerRightIso (whiskerRightIso (braidUnitUIso (X ⊗ Z)) (braid X Z)) (braid Z X) ≪⊗≫
        whiskerRightIso (lunitNat (braid X Z)).symm (braid Z X) ≪⊗≫
        Iso.refl ((𝟙 (unitObj B) ⊗ₘ braid X Z) ≫ (lunit (Z ⊗ X) ≫ braid Z X)) =
      Iso.refl ((𝟙 (unitObj B) ⊗ₘ braid X Z) ≫
          ((braid (unitObj B) (Z ⊗ X) ≫ braid (Z ⊗ X) (unitObj B)) ≫ (lunit (Z ⊗ X) ≫ braid Z X))) ≪⊗≫
        whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ braid X Z)
          (whiskerRightIso (whiskerRightIso (syllepsis (unitObj B) (Z ⊗ X)) (lunit (Z ⊗ X)) ≪≫ λ_ (lunit (Z ⊗ X)))
            (braid Z X)) ≪⊗≫
        Iso.refl ((𝟙 (unitObj B) ⊗ₘ braid X Z) ≫ (lunit (Z ⊗ X) ≫ braid Z X)) := by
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

/-- **The product is the cancellation of the two defects** (an equivalence): `UnitSyllepsisProduct X Z`
holds iff the `ζ`-defect at `Z ⊗ X`, whiskered by `(U_I ⊗ b_{X,Z}) ⊙ b_{I,Z⊗X}` and conjugated by the carrier, composed with the `u`-defect at
`X ⊗ Z` whiskered by `b_{Z,X}`, is the identity of `(L_{X⊗Z} ⊙ b_{X,Z}) ⊙ b_{Z,X}`. -/
theorem unitSyllepsisProduct_iff_unitDefects_cancel (X Z : B) :
    UnitSyllepsisProduct X Z ↔
      (unitDefectCarrier X Z).inv ≫
          (𝟙 (unitObj B) ⊗ₘ braid X Z) ◁ braid (unitObj B) (Z ⊗ X) ◁ (unitZetaTensorDefect Z X).hom ≫
          (unitDefectCarrier X Z).hom ≫ (unitUTensorDefect X Z).hom ▷ braid Z X =
        𝟙 ((lunit (X ⊗ Z) ≫ braid X Z) ≫ braid Z X) := by
  have hT := unitSyllepsis_transported X Z
  unfold UnitSyllepsisProduct
  rw [← hT]
  simp only [bicategoricalIsoComp]
  rw [unitDefects_cancel_abs_iff]
  simp only [unitDefectCarrier, unitZetaTensorDefect, unitUTensorDefect, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv,
    Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Category.assoc, Category.id_comp, Category.comp_id, Bicategory.whiskerLeft_comp,
    Bicategory.comp_whiskerRight]

/-- **The defects cancel** (the central claim): given the product, the `ζ`-defect at
`Z ⊗ X`, carried along the crossing `b_{X,Z}`, cancels the `u`-defect at `X ⊗ Z`. -/
theorem unitDefects_cancel (X Z : B) (h : UnitSyllepsisProduct X Z) :
    (unitDefectCarrier X Z).inv ≫
        (𝟙 (unitObj B) ⊗ₘ braid X Z) ◁ braid (unitObj B) (Z ⊗ X) ◁ (unitZetaTensorDefect Z X).hom ≫
        (unitDefectCarrier X Z).hom ≫ (unitUTensorDefect X Z).hom ▷ braid Z X =
      𝟙 ((lunit (X ⊗ Z) ≫ braid X Z) ≫ braid Z X) :=
  (unitSyllepsisProduct_iff_unitDefects_cancel X Z).1 h

/-- The transport form of the cancellation: the carrier turns the whiskered `ζ`-defect into the inverse of the whiskered `u`-defect. -/
theorem unitDefects_transport (X Z : B) (h : UnitSyllepsisProduct X Z) :
    (𝟙 (unitObj B) ⊗ₘ braid X Z) ◁ braid (unitObj B) (Z ⊗ X) ◁ (unitZetaTensorDefect Z X).hom ≫
        (unitDefectCarrier X Z).hom =
      (unitDefectCarrier X Z).hom ≫ (unitUTensorDefect X Z).inv ▷ braid Z X := by
  have h' := unitDefects_cancel X Z h
  have h'' := congrArg (fun x => (unitDefectCarrier X Z).hom ≫ x ≫ (unitUTensorDefect X Z).inv ▷ braid Z X) h'
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Category.id_comp, hom_inv_whiskerRight, Category.comp_id] using h''

end Cancel

end

end BraidedMonoidalBicategory

end Cattrace
