import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeak.B6b
import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeak.Z
import Cattrace.Bicategory.Monoidal.UnitIdentityLambdaRhoNaturality

/-!
# Region B6pre: the loop in the ζ-side's own cells — T3's bookkeeping (bricks and the first conjugation level)

Part module of DAG node `lem_syllepsis_unit_left_weak` (G1 hand SU2, 2026-11-18; `PAPER_W.md` §7.4).
* `braidUnitUInsert_eq`: `K = (ε^a⁻¹ ; (a^• ◁ η^{b⊗I} ▷ a)) ▷ (I ⊗ R_Z)` — the insertion `K` of B5a acts before its `(I ⊗ R_Z)`.
* `runitNat_lunit_inv_eq`: T3 (`unit_identity_lambda_rho_naturality`) inverted: `R_{L_Z}⁻¹ = (ρ_{I,Z} ▷ L_Z) ; a° ; (a ◁ L_{R_Z}) ; a°⁻¹ ; (λ_{Z,I}⁻¹ ▷ R_Z)`.
* `braidUnitLoop₂'_mid` (here) and `braidUnitLoop₂'` (B6pre₂): the loop at `Q ⊙ P ⊙ L_{Z⊗I} ⊙ R_Z` in the ζ-side's original cells `λ_{Z,I}⁻¹ ▷ R_Z` (from T3), `ZetaHead ▷ R_Z`, `(R⁻¹ ▷ E_ζ) ▷ R_Z`, `ZetaDress ▷ R_Z`,
  `R_{R_Z}`, `Ω⁻¹`, `L ◁ v`, `L_{b'^•}⁻¹`, then the u-side cells: `λ_{Z,I}⁻¹` passes the head block and cancels `ZetaDress`'s `λ_{Z,I}`; `ZetaDress`'s `ε^a_{I,Z,I}` passes
  the block's second half and meets the head's `η^a_{I,Z,I}` in the left triangle of `a_{I,Z,I}` (`assoc_left_triangle`); what is left is B6b's loop.
(`braidUnitLoop₁`, the next level, is in B6c — split from this module for the ≤ 30 s budget, 03:3xZ.)
Binder: the sylleptic data; no axiom. Conventions as in `SyllepsisUnitLeftWeak`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section Braided

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- **`K` acts before its `I ⊗ R_Z`**: `(braidUnitUInsert Z).hom = (ε^a_{I,Z,I}⁻¹ ; (a^• ◁ (η^{b⊗I} ▷ a))) ▷ (I ⊗ R_Z)`. -/
theorem braidUnitUInsert_eq (Z : B) :
    (braidUnitUInsert Z).hom =
      𝟙 (𝟙 (unitObj B) ⊗ₘ runit Z) ⊗≫ (assocCounit (unitObj B) Z (unitObj B)).inv ▷ (𝟙 (unitObj B) ⊗ₘ runit Z) ⊗≫ (assocInv (unitObj B) Z (unitObj B) ◁ ((whiskerRightEquivUnit (braidUnit (unitObj B) Z) (unitObj B)).hom ▷ assoc (unitObj B) Z (unitObj B))) ▷ (𝟙 (unitObj B) ⊗ₘ runit Z) ⊗≫ 𝟙 (assocInv (unitObj B) Z (unitObj B) ≫ (braid (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit Z))) := by
  simp only [braidUnitUInsert, bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    Iso.refl_hom, Category.assoc]
  bicategory

end Braided

section Monoidal

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **T3 inverted**: `R_{L_Z}⁻¹ = (ρ_{I,Z} ▷ L_Z) ; a° ; (a_{I,Z,I} ◁ L_{R_Z}) ; a°⁻¹ ; (λ_{Z,I}⁻¹ ▷ R_Z)` (`unit_identity_lambda_rho_naturality`). -/
theorem runitNat_lunit_inv_eq (Z : B) :
    (runitNat (lunit Z)).inv =
      (rightTwoUnitor (unitObj B) Z).hom ▷ lunit Z ≫
        (α_ (assoc (unitObj B) Z (unitObj B)) (𝟙 (unitObj B) ⊗ₘ runit Z) (lunit Z)).hom ≫
        assoc (unitObj B) Z (unitObj B) ◁ (lunitNat (runit Z)).hom ≫
        (α_ (assoc (unitObj B) Z (unitObj B)) (lunit (Z ⊗ (unitObj B))) (runit Z)).inv ≫
        (leftTwoUnitor Z (unitObj B)).inv ▷ runit Z := by
  rw [← cancel_epi (runitNat (lunit Z)).hom, Iso.hom_inv_id]
  conv_rhs => rw [← unit_identity_lambda_rho_naturality]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc,
    Iso.hom_inv_id_assoc, hom_inv_whiskerRight]

end Monoidal

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- **The loop in the ζ-side's own cells, first half**: the λ-pair cancelled — `λ_{Z,I}⁻¹` (from T3) passes the head block and meets `ZetaDress`'s `λ_{Z,I}`
(`PAPER_W.md` §7.4). -/
theorem braidUnitLoop₂'_mid (Z : B) :
    𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)) ⊗≫ hexSSrc (unitObj B) (unitObj B) Z ◁ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((leftTwoUnitor Z (unitObj B)).inv ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((braidUnitZetaHead Z).hom ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (((hexR Z (unitObj B) (unitObj B)).inv ▷ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ assocInv (unitObj B) Z (unitObj B) ≫ (lunit Z ⊗ₘ 𝟙 (unitObj B)))) ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((braidUnitZetaDress Z).hom ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (runitNat (runit Z)).hom ⊗≫ (braidUnitOmegaIso Z).inv ▷ runit Z ⊗≫ (lunit ((unitObj B) ⊗ Z) ◁ (syllepsisMate (unitObj B) Z).hom) ▷ runit Z ⊗≫ (lunitNat (braidInv Z (unitObj B))).inv ▷ runit Z ⊗≫
        (𝟙 (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ⊗≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocCounit (unitObj B) Z (unitObj B)).inv ⊗≫
          (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocInv (unitObj B) Z (unitObj B) ◁ ((whiskerRightEquivUnit (braidUnit (unitObj B) Z) (unitObj B)).hom ▷ assoc (unitObj B) Z (unitObj B))) ⊗≫
          (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocInv (unitObj B) Z (unitObj B) ◁ ((tensorRightIso₁₁ (syllepsisMate (unitObj B) Z).symm (unitObj B)).inv ▷ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)))) ⊗≫
          ((hexRRev Z (unitObj B) (unitObj B)).inv ≫ (assocInv (unitObj B) (unitObj B) Z ◁ ((syllepsisMate ((unitObj B) ⊗ (unitObj B)) Z).inv ▷ assocInv Z (unitObj B) (unitObj B)))) ▷ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ⊗≫
          hexSSrc (unitObj B) (unitObj B) Z ◁ ((tensorRightIso₁₁ (syllepsisMateInv (unitObj B) Z) (unitObj B)).hom ▷ assoc (unitObj B) Z (unitObj B)) ⊗≫ 𝟙 (hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)))) ▷ (lunit (Z ⊗ (unitObj B)) ≫ runit Z) ⊗≫
        𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)) =
      𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)) ⊗≫ hexSSrc (unitObj B) (unitObj B) Z ◁ ((𝟙 (braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ⊗≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (assocUnit (unitObj B) Z (unitObj B)).hom) ⊗≫ ((𝟙 ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ⊗≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ◁ (whiskerLeftEquivUnit (unitObj B) (braidUnit Z (unitObj B))).hom ⊗≫ (hexR Z (unitObj B) (unitObj B)).inv ▷ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ⊗≫ 𝟙 (hexRSrc Z (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)))) ▷ assocInv (unitObj B) Z (unitObj B)) ⊗≫ 𝟙 (hexRSrc Z (unitObj B) (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ assocInv (unitObj B) Z (unitObj B)))) ▷ ((assoc (unitObj B) Z (unitObj B) ≫ lunit (Z ⊗ (unitObj B))) ≫ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((hexRSrc Z (unitObj B) (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ assocInv (unitObj B) Z (unitObj B))) ◁ (𝟙 (assoc (unitObj B) Z (unitObj B) ≫ lunit (Z ⊗ (unitObj B))) ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((hexRSrc Z (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B))) ◁ ((assocCounit (unitObj B) Z (unitObj B)).hom ▷ (lunit (Z ⊗ (unitObj B)) ≫ runit Z))) ⊗≫
        (hexSSrc (unitObj B) (unitObj B) Z ≫ hexRSrc Z (unitObj B) (unitObj B)) ◁ ((lunitNat (braidInv Z (unitObj B))).hom ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((assoc Z (unitObj B) (unitObj B) ≫ braid Z ((unitObj B) ⊗ (unitObj B))) ◁ (((leftTwoUnitor (unitObj B) Z).inv ▷ braidInv Z (unitObj B)) ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (assoc Z (unitObj B) (unitObj B) ◁ (((braidNat (𝟙 Z) (lunit (unitObj B))).inv ▷ braidInv Z (unitObj B)) ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((assoc Z (unitObj B) (unitObj B) ≫ (𝟙 Z ⊗ₘ lunit (unitObj B))) ◁ ((braidUnit Z (unitObj B)).inv ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((middleTwoUnitor Z (unitObj B)).inv ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (runitNat (runit Z)).hom ⊗≫
        (braidUnitOmegaIso Z).inv ▷ runit Z ⊗≫
        (lunit ((unitObj B) ⊗ Z) ◁ (syllepsisMate (unitObj B) Z).hom) ▷ runit Z ⊗≫
        (lunitNat (braidInv Z (unitObj B))).inv ▷ runit Z ⊗≫
        (𝟙 (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ⊗≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocCounit (unitObj B) Z (unitObj B)).inv ⊗≫
          (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocInv (unitObj B) Z (unitObj B) ◁ ((whiskerRightEquivUnit (braidUnit (unitObj B) Z) (unitObj B)).hom ▷ assoc (unitObj B) Z (unitObj B))) ⊗≫
          (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocInv (unitObj B) Z (unitObj B) ◁ ((tensorRightIso₁₁ (syllepsisMate (unitObj B) Z).symm (unitObj B)).inv ▷ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)))) ⊗≫
          ((hexRRev Z (unitObj B) (unitObj B)).inv ≫ (assocInv (unitObj B) (unitObj B) Z ◁ ((syllepsisMate ((unitObj B) ⊗ (unitObj B)) Z).inv ▷ assocInv Z (unitObj B) (unitObj B)))) ▷ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ⊗≫
          hexSSrc (unitObj B) (unitObj B) Z ◁ ((tensorRightIso₁₁ (syllepsisMateInv (unitObj B) Z) (unitObj B)).hom ▷ assoc (unitObj B) Z (unitObj B)) ⊗≫ 𝟙 (hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)))) ▷ (lunit (Z ⊗ (unitObj B)) ≫ runit Z) ⊗≫
        𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)) := by
  simp only [braidUnitZetaHead, braidUnitZetaDress, bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom, Iso.refl_hom, Category.assoc]
  calc _ = 𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)) ⊗≫ hexSSrc (unitObj B) (unitObj B) Z ◁ (((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((leftTwoUnitor Z (unitObj B)).inv ▷ runit Z)) ≫ ((𝟙 (braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ⊗≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (assocUnit (unitObj B) Z (unitObj B)).hom) ⊗≫ ((𝟙 ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ⊗≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ◁ (whiskerLeftEquivUnit (unitObj B) (braidUnit Z (unitObj B))).hom ⊗≫ (hexR Z (unitObj B) (unitObj B)).inv ▷ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ⊗≫ 𝟙 (hexRSrc Z (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)))) ▷ assocInv (unitObj B) Z (unitObj B)) ⊗≫ 𝟙 (hexRSrc Z (unitObj B) (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ assocInv (unitObj B) Z (unitObj B)))) ▷ ((lunit Z ⊗ₘ 𝟙 (unitObj B)) ≫ runit Z))) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((hexRSrc Z (unitObj B) (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ assocInv (unitObj B) Z (unitObj B))) ◁ ((leftTwoUnitor Z (unitObj B)).hom ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((hexRSrc Z (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B))) ◁ ((assocCounit (unitObj B) Z (unitObj B)).hom ▷ (lunit (Z ⊗ (unitObj B)) ≫ runit Z))) ⊗≫
        (hexSSrc (unitObj B) (unitObj B) Z ≫ hexRSrc Z (unitObj B) (unitObj B)) ◁ ((lunitNat (braidInv Z (unitObj B))).hom ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((assoc Z (unitObj B) (unitObj B) ≫ braid Z ((unitObj B) ⊗ (unitObj B))) ◁ (((leftTwoUnitor (unitObj B) Z).inv ▷ braidInv Z (unitObj B)) ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (assoc Z (unitObj B) (unitObj B) ◁ (((braidNat (𝟙 Z) (lunit (unitObj B))).inv ▷ braidInv Z (unitObj B)) ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((assoc Z (unitObj B) (unitObj B) ≫ (𝟙 Z ⊗ₘ lunit (unitObj B))) ◁ ((braidUnit Z (unitObj B)).inv ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((middleTwoUnitor Z (unitObj B)).inv ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (runitNat (runit Z)).hom ⊗≫
        (braidUnitOmegaIso Z).inv ▷ runit Z ⊗≫
        (lunit ((unitObj B) ⊗ Z) ◁ (syllepsisMate (unitObj B) Z).hom) ▷ runit Z ⊗≫
        (lunitNat (braidInv Z (unitObj B))).inv ▷ runit Z ⊗≫
        (𝟙 (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ⊗≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocCounit (unitObj B) Z (unitObj B)).inv ⊗≫
          (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocInv (unitObj B) Z (unitObj B) ◁ ((whiskerRightEquivUnit (braidUnit (unitObj B) Z) (unitObj B)).hom ▷ assoc (unitObj B) Z (unitObj B))) ⊗≫
          (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocInv (unitObj B) Z (unitObj B) ◁ ((tensorRightIso₁₁ (syllepsisMate (unitObj B) Z).symm (unitObj B)).inv ▷ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)))) ⊗≫
          ((hexRRev Z (unitObj B) (unitObj B)).inv ≫ (assocInv (unitObj B) (unitObj B) Z ◁ ((syllepsisMate ((unitObj B) ⊗ (unitObj B)) Z).inv ▷ assocInv Z (unitObj B) (unitObj B)))) ▷ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ⊗≫
          hexSSrc (unitObj B) (unitObj B) Z ◁ ((tensorRightIso₁₁ (syllepsisMateInv (unitObj B) Z) (unitObj B)).hom ▷ assoc (unitObj B) Z (unitObj B)) ⊗≫ 𝟙 (hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)))) ▷ (lunit (Z ⊗ (unitObj B)) ≫ runit Z) ⊗≫
        𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)) := by
        bicategory
    _ = 𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)) ⊗≫ hexSSrc (unitObj B) (unitObj B) Z ◁ (((𝟙 (braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ⊗≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (assocUnit (unitObj B) Z (unitObj B)).hom) ⊗≫ ((𝟙 ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ⊗≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ◁ (whiskerLeftEquivUnit (unitObj B) (braidUnit Z (unitObj B))).hom ⊗≫ (hexR Z (unitObj B) (unitObj B)).inv ▷ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ⊗≫ 𝟙 (hexRSrc Z (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)))) ▷ assocInv (unitObj B) Z (unitObj B)) ⊗≫ 𝟙 (hexRSrc Z (unitObj B) (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ assocInv (unitObj B) Z (unitObj B)))) ▷ ((assoc (unitObj B) Z (unitObj B) ≫ lunit (Z ⊗ (unitObj B))) ≫ runit Z)) ≫ ((hexRSrc Z (unitObj B) (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ assocInv (unitObj B) Z (unitObj B))) ◁ ((leftTwoUnitor Z (unitObj B)).inv ▷ runit Z))) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((hexRSrc Z (unitObj B) (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ assocInv (unitObj B) Z (unitObj B))) ◁ ((leftTwoUnitor Z (unitObj B)).hom ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((hexRSrc Z (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B))) ◁ ((assocCounit (unitObj B) Z (unitObj B)).hom ▷ (lunit (Z ⊗ (unitObj B)) ≫ runit Z))) ⊗≫
        (hexSSrc (unitObj B) (unitObj B) Z ≫ hexRSrc Z (unitObj B) (unitObj B)) ◁ ((lunitNat (braidInv Z (unitObj B))).hom ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((assoc Z (unitObj B) (unitObj B) ≫ braid Z ((unitObj B) ⊗ (unitObj B))) ◁ (((leftTwoUnitor (unitObj B) Z).inv ▷ braidInv Z (unitObj B)) ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (assoc Z (unitObj B) (unitObj B) ◁ (((braidNat (𝟙 Z) (lunit (unitObj B))).inv ▷ braidInv Z (unitObj B)) ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((assoc Z (unitObj B) (unitObj B) ≫ (𝟙 Z ⊗ₘ lunit (unitObj B))) ◁ ((braidUnit Z (unitObj B)).inv ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((middleTwoUnitor Z (unitObj B)).inv ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (runitNat (runit Z)).hom ⊗≫
        (braidUnitOmegaIso Z).inv ▷ runit Z ⊗≫
        (lunit ((unitObj B) ⊗ Z) ◁ (syllepsisMate (unitObj B) Z).hom) ▷ runit Z ⊗≫
        (lunitNat (braidInv Z (unitObj B))).inv ▷ runit Z ⊗≫
        (𝟙 (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ⊗≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocCounit (unitObj B) Z (unitObj B)).inv ⊗≫
          (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocInv (unitObj B) Z (unitObj B) ◁ ((whiskerRightEquivUnit (braidUnit (unitObj B) Z) (unitObj B)).hom ▷ assoc (unitObj B) Z (unitObj B))) ⊗≫
          (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocInv (unitObj B) Z (unitObj B) ◁ ((tensorRightIso₁₁ (syllepsisMate (unitObj B) Z).symm (unitObj B)).inv ▷ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)))) ⊗≫
          ((hexRRev Z (unitObj B) (unitObj B)).inv ≫ (assocInv (unitObj B) (unitObj B) Z ◁ ((syllepsisMate ((unitObj B) ⊗ (unitObj B)) Z).inv ▷ assocInv Z (unitObj B) (unitObj B)))) ▷ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ⊗≫
          hexSSrc (unitObj B) (unitObj B) Z ◁ ((tensorRightIso₁₁ (syllepsisMateInv (unitObj B) Z) (unitObj B)).hom ▷ assoc (unitObj B) Z (unitObj B)) ⊗≫ 𝟙 (hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)))) ▷ (lunit (Z ⊗ (unitObj B)) ≫ runit Z) ⊗≫
        𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)) := by
        rw [whisker_exchange]
    _ = 𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)) ⊗≫ hexSSrc (unitObj B) (unitObj B) Z ◁ ((𝟙 (braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ⊗≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (assocUnit (unitObj B) Z (unitObj B)).hom) ⊗≫ ((𝟙 ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ⊗≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ◁ (whiskerLeftEquivUnit (unitObj B) (braidUnit Z (unitObj B))).hom ⊗≫ (hexR Z (unitObj B) (unitObj B)).inv ▷ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ⊗≫ 𝟙 (hexRSrc Z (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)))) ▷ assocInv (unitObj B) Z (unitObj B)) ⊗≫ 𝟙 (hexRSrc Z (unitObj B) (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ assocInv (unitObj B) Z (unitObj B)))) ▷ ((assoc (unitObj B) Z (unitObj B) ≫ lunit (Z ⊗ (unitObj B))) ≫ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((hexRSrc Z (unitObj B) (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ assocInv (unitObj B) Z (unitObj B))) ◁ (((leftTwoUnitor Z (unitObj B)).inv ≫ (leftTwoUnitor Z (unitObj B)).hom) ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((hexRSrc Z (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B))) ◁ ((assocCounit (unitObj B) Z (unitObj B)).hom ▷ (lunit (Z ⊗ (unitObj B)) ≫ runit Z))) ⊗≫
        (hexSSrc (unitObj B) (unitObj B) Z ≫ hexRSrc Z (unitObj B) (unitObj B)) ◁ ((lunitNat (braidInv Z (unitObj B))).hom ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((assoc Z (unitObj B) (unitObj B) ≫ braid Z ((unitObj B) ⊗ (unitObj B))) ◁ (((leftTwoUnitor (unitObj B) Z).inv ▷ braidInv Z (unitObj B)) ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (assoc Z (unitObj B) (unitObj B) ◁ (((braidNat (𝟙 Z) (lunit (unitObj B))).inv ▷ braidInv Z (unitObj B)) ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((assoc Z (unitObj B) (unitObj B) ≫ (𝟙 Z ⊗ₘ lunit (unitObj B))) ◁ ((braidUnit Z (unitObj B)).inv ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((middleTwoUnitor Z (unitObj B)).inv ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (runitNat (runit Z)).hom ⊗≫
        (braidUnitOmegaIso Z).inv ▷ runit Z ⊗≫
        (lunit ((unitObj B) ⊗ Z) ◁ (syllepsisMate (unitObj B) Z).hom) ▷ runit Z ⊗≫
        (lunitNat (braidInv Z (unitObj B))).inv ▷ runit Z ⊗≫
        (𝟙 (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ⊗≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocCounit (unitObj B) Z (unitObj B)).inv ⊗≫
          (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocInv (unitObj B) Z (unitObj B) ◁ ((whiskerRightEquivUnit (braidUnit (unitObj B) Z) (unitObj B)).hom ▷ assoc (unitObj B) Z (unitObj B))) ⊗≫
          (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocInv (unitObj B) Z (unitObj B) ◁ ((tensorRightIso₁₁ (syllepsisMate (unitObj B) Z).symm (unitObj B)).inv ▷ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)))) ⊗≫
          ((hexRRev Z (unitObj B) (unitObj B)).inv ≫ (assocInv (unitObj B) (unitObj B) Z ◁ ((syllepsisMate ((unitObj B) ⊗ (unitObj B)) Z).inv ▷ assocInv Z (unitObj B) (unitObj B)))) ▷ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ⊗≫
          hexSSrc (unitObj B) (unitObj B) Z ◁ ((tensorRightIso₁₁ (syllepsisMateInv (unitObj B) Z) (unitObj B)).hom ▷ assoc (unitObj B) Z (unitObj B)) ⊗≫ 𝟙 (hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)))) ▷ (lunit (Z ⊗ (unitObj B)) ≫ runit Z) ⊗≫
        𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)) := by
        bicategory
    _ = 𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)) ⊗≫ hexSSrc (unitObj B) (unitObj B) Z ◁ ((𝟙 (braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ⊗≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (assocUnit (unitObj B) Z (unitObj B)).hom) ⊗≫ ((𝟙 ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ⊗≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ◁ (whiskerLeftEquivUnit (unitObj B) (braidUnit Z (unitObj B))).hom ⊗≫ (hexR Z (unitObj B) (unitObj B)).inv ▷ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ⊗≫ 𝟙 (hexRSrc Z (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)))) ▷ assocInv (unitObj B) Z (unitObj B)) ⊗≫ 𝟙 (hexRSrc Z (unitObj B) (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ assocInv (unitObj B) Z (unitObj B)))) ▷ ((assoc (unitObj B) Z (unitObj B) ≫ lunit (Z ⊗ (unitObj B))) ≫ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((hexRSrc Z (unitObj B) (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ assocInv (unitObj B) Z (unitObj B))) ◁ (𝟙 (assoc (unitObj B) Z (unitObj B) ≫ lunit (Z ⊗ (unitObj B))) ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((hexRSrc Z (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B))) ◁ ((assocCounit (unitObj B) Z (unitObj B)).hom ▷ (lunit (Z ⊗ (unitObj B)) ≫ runit Z))) ⊗≫
        (hexSSrc (unitObj B) (unitObj B) Z ≫ hexRSrc Z (unitObj B) (unitObj B)) ◁ ((lunitNat (braidInv Z (unitObj B))).hom ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((assoc Z (unitObj B) (unitObj B) ≫ braid Z ((unitObj B) ⊗ (unitObj B))) ◁ (((leftTwoUnitor (unitObj B) Z).inv ▷ braidInv Z (unitObj B)) ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (assoc Z (unitObj B) (unitObj B) ◁ (((braidNat (𝟙 Z) (lunit (unitObj B))).inv ▷ braidInv Z (unitObj B)) ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((assoc Z (unitObj B) (unitObj B) ≫ (𝟙 Z ⊗ₘ lunit (unitObj B))) ◁ ((braidUnit Z (unitObj B)).inv ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((middleTwoUnitor Z (unitObj B)).inv ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (runitNat (runit Z)).hom ⊗≫
        (braidUnitOmegaIso Z).inv ▷ runit Z ⊗≫
        (lunit ((unitObj B) ⊗ Z) ◁ (syllepsisMate (unitObj B) Z).hom) ▷ runit Z ⊗≫
        (lunitNat (braidInv Z (unitObj B))).inv ▷ runit Z ⊗≫
        (𝟙 (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ⊗≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocCounit (unitObj B) Z (unitObj B)).inv ⊗≫
          (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocInv (unitObj B) Z (unitObj B) ◁ ((whiskerRightEquivUnit (braidUnit (unitObj B) Z) (unitObj B)).hom ▷ assoc (unitObj B) Z (unitObj B))) ⊗≫
          (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocInv (unitObj B) Z (unitObj B) ◁ ((tensorRightIso₁₁ (syllepsisMate (unitObj B) Z).symm (unitObj B)).inv ▷ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)))) ⊗≫
          ((hexRRev Z (unitObj B) (unitObj B)).inv ≫ (assocInv (unitObj B) (unitObj B) Z ◁ ((syllepsisMate ((unitObj B) ⊗ (unitObj B)) Z).inv ▷ assocInv Z (unitObj B) (unitObj B)))) ▷ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ⊗≫
          hexSSrc (unitObj B) (unitObj B) Z ◁ ((tensorRightIso₁₁ (syllepsisMateInv (unitObj B) Z) (unitObj B)).hom ▷ assoc (unitObj B) Z (unitObj B)) ⊗≫ 𝟙 (hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)))) ▷ (lunit (Z ⊗ (unitObj B)) ≫ runit Z) ⊗≫
        𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)) := by
        rw [Iso.inv_hom_id]

end BraidedMonoidalBicategory
end Cattrace
