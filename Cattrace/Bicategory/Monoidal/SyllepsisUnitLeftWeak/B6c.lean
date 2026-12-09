import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeak.B6pre₂

/-!
# Region B6c: the loop in the ζ-side's own cells — T3's bookkeeping

Part module of DAG node `lem_syllepsis_unit_left_weak` (G1 hand SU2, 2026-11-18; `PAPER_W.md` §7.4; split from B6pre for the ≤ 30 s budget).
* `braidUnitLoop₁`: the loop at `Q ⊙ P ⊙ (I ⊗ R_Z) ⊙ L_Z`, starting with `a ◁ L_{R_Z}` (from T3) and ending with the u-side cells up to `v̄ ⊗ I`: `L_{R_Z}`
  passes the u-side block (`K` split by `braidUnitUInsert_eq`) and cancels the u-side's `L_{R_Z}⁻¹`; conjugation by `a ◁ L_{R_Z}` gives it from `braidUnitLoop₂'`.
Binder: the sylleptic data; no axiom. Conventions as in `SyllepsisUnitLeftWeak`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- **The loop at `Q ⊙ P ⊙ (I ⊗ R_Z) ⊙ L_Z`** (`PAPER_W.md` §7.4): T3's `a ◁ L_{R_Z}` in front, the u-side's `L_{R_Z}⁻¹`, `K`, `A₃⁻¹`, `R^•⁻¹ ; A₁⁻¹`, `v̄ ⊗ I` at the end. -/
theorem braidUnitLoop₁ (Z : B) :
    𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Z) ≫ lunit Z)) ⊗≫ hexSSrc (unitObj B) (unitObj B) Z ◁ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (assoc (unitObj B) Z (unitObj B) ◁ (lunitNat (runit Z)).hom)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((leftTwoUnitor Z (unitObj B)).inv ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((braidUnitZetaHead Z).hom ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (((hexR Z (unitObj B) (unitObj B)).inv ▷ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ assocInv (unitObj B) Z (unitObj B) ≫ (lunit Z ⊗ₘ 𝟙 (unitObj B)))) ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((braidUnitZetaDress Z).hom ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (runitNat (runit Z)).hom ⊗≫ (braidUnitOmegaIso Z).inv ▷ runit Z ⊗≫ (lunit ((unitObj B) ⊗ Z) ◁ (syllepsisMate (unitObj B) Z).hom) ▷ runit Z ⊗≫ (lunitNat (braidInv Z (unitObj B))).inv ▷ runit Z ⊗≫
        (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (lunitNat (runit Z)).inv ⊗≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (braidUnitUInsert Z).hom) ▷ lunit Z ⊗≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ assocInv (unitObj B) Z (unitObj B) ◁ (tensorRightIso₁₁ (syllepsisMate (unitObj B) Z).symm (unitObj B)).inv) ▷ (((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit Z)) ≫ lunit Z) ⊗≫ (((hexRRev Z (unitObj B) (unitObj B)).inv ≫ (assocInv (unitObj B) (unitObj B) Z ◁ ((syllepsisMate ((unitObj B) ⊗ (unitObj B)) Z).inv ▷ assocInv Z (unitObj B) (unitObj B)))) ▷ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit Z))) ▷ lunit Z ⊗≫ (hexSSrc (unitObj B) (unitObj B) Z ◁ ((tensorRightIso₁₁ (syllepsisMateInv (unitObj B) Z) (unitObj B)).hom ▷ (assoc (unitObj B) Z (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit Z)))) ▷ lunit Z ⊗≫ 𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Z) ≫ lunit Z)) =
      𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Z) ≫ lunit Z)) := by
  have hX : (𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)) ⊗≫ hexSSrc (unitObj B) (unitObj B) Z ◁ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((leftTwoUnitor Z (unitObj B)).inv ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((braidUnitZetaHead Z).hom ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (((hexR Z (unitObj B) (unitObj B)).inv ▷ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ assocInv (unitObj B) Z (unitObj B) ≫ (lunit Z ⊗ₘ 𝟙 (unitObj B)))) ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((braidUnitZetaDress Z).hom ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (runitNat (runit Z)).hom ⊗≫ (braidUnitOmegaIso Z).inv ▷ runit Z ⊗≫ (lunit ((unitObj B) ⊗ Z) ◁ (syllepsisMate (unitObj B) Z).hom) ▷ runit Z ⊗≫ (lunitNat (braidInv Z (unitObj B))).inv ▷ runit Z ⊗≫
        (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (lunitNat (runit Z)).inv ⊗≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (braidUnitUInsert Z).hom) ▷ lunit Z ⊗≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ assocInv (unitObj B) Z (unitObj B) ◁ (tensorRightIso₁₁ (syllepsisMate (unitObj B) Z).symm (unitObj B)).inv) ▷ (((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit Z)) ≫ lunit Z) ⊗≫ (((hexRRev Z (unitObj B) (unitObj B)).inv ≫ (assocInv (unitObj B) (unitObj B) Z ◁ ((syllepsisMate ((unitObj B) ⊗ (unitObj B)) Z).inv ▷ assocInv Z (unitObj B) (unitObj B)))) ▷ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit Z))) ▷ lunit Z ⊗≫ (hexSSrc (unitObj B) (unitObj B) Z ◁ ((tensorRightIso₁₁ (syllepsisMateInv (unitObj B) Z) (unitObj B)).hom ▷ (assoc (unitObj B) Z (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit Z)))) ▷ lunit Z ⊗≫ 𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Z) ≫ lunit Z))) ≫
      ((α_ (hexSSrc (unitObj B) (unitObj B) Z) ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ((𝟙 (unitObj B) ⊗ₘ runit Z) ≫ lunit Z)).hom ≫ hexSSrc (unitObj B) (unitObj B) Z ◁ (α_ (braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (assoc (unitObj B) Z (unitObj B)) ((𝟙 (unitObj B) ⊗ₘ runit Z) ≫ lunit Z)).hom ≫ hexSSrc (unitObj B) (unitObj B) Z ◁ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (assoc (unitObj B) Z (unitObj B) ◁ (lunitNat (runit Z)).hom)) ≫
      hexSSrc (unitObj B) (unitObj B) Z ◁ (α_ (braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (assoc (unitObj B) Z (unitObj B)) (lunit (Z ⊗ (unitObj B)) ≫ runit Z)).inv ≫ (α_ (hexSSrc (unitObj B) (unitObj B) Z) ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) (lunit (Z ⊗ (unitObj B)) ≫ runit Z)).inv) = 𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)) := by
    rw [braidUnitUInsert_eq]
    calc _ = 𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)) ⊗≫ hexSSrc (unitObj B) (unitObj B) Z ◁ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((leftTwoUnitor Z (unitObj B)).inv ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((braidUnitZetaHead Z).hom ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (((hexR Z (unitObj B) (unitObj B)).inv ▷ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ assocInv (unitObj B) Z (unitObj B) ≫ (lunit Z ⊗ₘ 𝟙 (unitObj B)))) ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((braidUnitZetaDress Z).hom ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (runitNat (runit Z)).hom ⊗≫ (braidUnitOmegaIso Z).inv ▷ runit Z ⊗≫ (lunit ((unitObj B) ⊗ Z) ◁ (syllepsisMate (unitObj B) Z).hom) ▷ runit Z ⊗≫ (lunitNat (braidInv Z (unitObj B))).inv ▷ runit Z ⊗≫
        (((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (lunitNat (runit Z)).inv) ≫ ((𝟙 (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ⊗≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocCounit (unitObj B) Z (unitObj B)).inv ⊗≫
          (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocInv (unitObj B) Z (unitObj B) ◁ ((whiskerRightEquivUnit (braidUnit (unitObj B) Z) (unitObj B)).hom ▷ assoc (unitObj B) Z (unitObj B))) ⊗≫
          (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocInv (unitObj B) Z (unitObj B) ◁ ((tensorRightIso₁₁ (syllepsisMate (unitObj B) Z).symm (unitObj B)).inv ▷ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)))) ⊗≫
          ((hexRRev Z (unitObj B) (unitObj B)).inv ≫ (assocInv (unitObj B) (unitObj B) Z ◁ ((syllepsisMate ((unitObj B) ⊗ (unitObj B)) Z).inv ▷ assocInv Z (unitObj B) (unitObj B)))) ▷ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ⊗≫
          hexSSrc (unitObj B) (unitObj B) Z ◁ ((tensorRightIso₁₁ (syllepsisMateInv (unitObj B) Z) (unitObj B)).hom ▷ assoc (unitObj B) Z (unitObj B)) ⊗≫ 𝟙 (hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)))) ▷ ((𝟙 (unitObj B) ⊗ₘ runit Z) ≫ lunit Z))) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (assoc (unitObj B) Z (unitObj B) ◁ (lunitNat (runit Z)).hom)) ⊗≫ 𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)) := by
          bicategory
      _ = 𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)) ⊗≫ hexSSrc (unitObj B) (unitObj B) Z ◁ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((leftTwoUnitor Z (unitObj B)).inv ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((braidUnitZetaHead Z).hom ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (((hexR Z (unitObj B) (unitObj B)).inv ▷ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ assocInv (unitObj B) Z (unitObj B) ≫ (lunit Z ⊗ₘ 𝟙 (unitObj B)))) ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((braidUnitZetaDress Z).hom ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (runitNat (runit Z)).hom ⊗≫ (braidUnitOmegaIso Z).inv ▷ runit Z ⊗≫ (lunit ((unitObj B) ⊗ Z) ◁ (syllepsisMate (unitObj B) Z).hom) ▷ runit Z ⊗≫ (lunitNat (braidInv Z (unitObj B))).inv ▷ runit Z ⊗≫
        (((𝟙 (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ⊗≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocCounit (unitObj B) Z (unitObj B)).inv ⊗≫
          (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocInv (unitObj B) Z (unitObj B) ◁ ((whiskerRightEquivUnit (braidUnit (unitObj B) Z) (unitObj B)).hom ▷ assoc (unitObj B) Z (unitObj B))) ⊗≫
          (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocInv (unitObj B) Z (unitObj B) ◁ ((tensorRightIso₁₁ (syllepsisMate (unitObj B) Z).symm (unitObj B)).inv ▷ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)))) ⊗≫
          ((hexRRev Z (unitObj B) (unitObj B)).inv ≫ (assocInv (unitObj B) (unitObj B) Z ◁ ((syllepsisMate ((unitObj B) ⊗ (unitObj B)) Z).inv ▷ assocInv Z (unitObj B) (unitObj B)))) ▷ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ⊗≫
          hexSSrc (unitObj B) (unitObj B) Z ◁ ((tensorRightIso₁₁ (syllepsisMateInv (unitObj B) Z) (unitObj B)).hom ▷ assoc (unitObj B) Z (unitObj B)) ⊗≫ 𝟙 (hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)))) ▷ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)) ≫ ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ◁ (lunitNat (runit Z)).inv)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (assoc (unitObj B) Z (unitObj B) ◁ (lunitNat (runit Z)).hom)) ⊗≫ 𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)) := by
          rw [whisker_exchange]
      _ = 𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)) ⊗≫ hexSSrc (unitObj B) (unitObj B) Z ◁ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((leftTwoUnitor Z (unitObj B)).inv ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((braidUnitZetaHead Z).hom ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (((hexR Z (unitObj B) (unitObj B)).inv ▷ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ assocInv (unitObj B) Z (unitObj B) ≫ (lunit Z ⊗ₘ 𝟙 (unitObj B)))) ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((braidUnitZetaDress Z).hom ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (runitNat (runit Z)).hom ⊗≫ (braidUnitOmegaIso Z).inv ▷ runit Z ⊗≫ (lunit ((unitObj B) ⊗ Z) ◁ (syllepsisMate (unitObj B) Z).hom) ▷ runit Z ⊗≫ (lunitNat (braidInv Z (unitObj B))).inv ▷ runit Z ⊗≫
        (𝟙 (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ⊗≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocCounit (unitObj B) Z (unitObj B)).inv ⊗≫
          (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocInv (unitObj B) Z (unitObj B) ◁ ((whiskerRightEquivUnit (braidUnit (unitObj B) Z) (unitObj B)).hom ▷ assoc (unitObj B) Z (unitObj B))) ⊗≫
          (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocInv (unitObj B) Z (unitObj B) ◁ ((tensorRightIso₁₁ (syllepsisMate (unitObj B) Z).symm (unitObj B)).inv ▷ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)))) ⊗≫
          ((hexRRev Z (unitObj B) (unitObj B)).inv ≫ (assocInv (unitObj B) (unitObj B) Z ◁ ((syllepsisMate ((unitObj B) ⊗ (unitObj B)) Z).inv ▷ assocInv Z (unitObj B) (unitObj B)))) ▷ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ⊗≫
          hexSSrc (unitObj B) (unitObj B) Z ◁ ((tensorRightIso₁₁ (syllepsisMateInv (unitObj B) Z) (unitObj B)).hom ▷ assoc (unitObj B) Z (unitObj B)) ⊗≫ 𝟙 (hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)))) ▷ (lunit (Z ⊗ (unitObj B)) ≫ runit Z) ⊗≫
        (hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ◁ ((lunitNat (runit Z)).inv ≫ (lunitNat (runit Z)).hom) ⊗≫ 𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)) := by
          bicategory
      _ = 𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)) ⊗≫ hexSSrc (unitObj B) (unitObj B) Z ◁ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((leftTwoUnitor Z (unitObj B)).inv ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((braidUnitZetaHead Z).hom ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (((hexR Z (unitObj B) (unitObj B)).inv ▷ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ assocInv (unitObj B) Z (unitObj B) ≫ (lunit Z ⊗ₘ 𝟙 (unitObj B)))) ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((braidUnitZetaDress Z).hom ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (runitNat (runit Z)).hom ⊗≫ (braidUnitOmegaIso Z).inv ▷ runit Z ⊗≫ (lunit ((unitObj B) ⊗ Z) ◁ (syllepsisMate (unitObj B) Z).hom) ▷ runit Z ⊗≫ (lunitNat (braidInv Z (unitObj B))).inv ▷ runit Z ⊗≫
        (𝟙 (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ⊗≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocCounit (unitObj B) Z (unitObj B)).inv ⊗≫
          (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocInv (unitObj B) Z (unitObj B) ◁ ((whiskerRightEquivUnit (braidUnit (unitObj B) Z) (unitObj B)).hom ▷ assoc (unitObj B) Z (unitObj B))) ⊗≫
          (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocInv (unitObj B) Z (unitObj B) ◁ ((tensorRightIso₁₁ (syllepsisMate (unitObj B) Z).symm (unitObj B)).inv ▷ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)))) ⊗≫
          ((hexRRev Z (unitObj B) (unitObj B)).inv ≫ (assocInv (unitObj B) (unitObj B) Z ◁ ((syllepsisMate ((unitObj B) ⊗ (unitObj B)) Z).inv ▷ assocInv Z (unitObj B) (unitObj B)))) ▷ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ⊗≫
          hexSSrc (unitObj B) (unitObj B) Z ◁ ((tensorRightIso₁₁ (syllepsisMateInv (unitObj B) Z) (unitObj B)).hom ▷ assoc (unitObj B) Z (unitObj B)) ⊗≫ 𝟙 (hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)))) ▷ (lunit (Z ⊗ (unitObj B)) ≫ runit Z) ⊗≫
        𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)) := by
          rw [Iso.inv_hom_id]; bicategory
      _ = _ := braidUnitLoop₂' Z
  have hinv := IsIso.eq_inv_of_inv_hom_id hX
  calc _ = ((α_ (hexSSrc (unitObj B) (unitObj B) Z) ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ((𝟙 (unitObj B) ⊗ₘ runit Z) ≫ lunit Z)).hom ≫ hexSSrc (unitObj B) (unitObj B) Z ◁ (α_ (braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (assoc (unitObj B) Z (unitObj B)) ((𝟙 (unitObj B) ⊗ₘ runit Z) ≫ lunit Z)).hom ≫ hexSSrc (unitObj B) (unitObj B) Z ◁ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (assoc (unitObj B) Z (unitObj B) ◁ (lunitNat (runit Z)).hom)) ≫
      hexSSrc (unitObj B) (unitObj B) Z ◁ (α_ (braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (assoc (unitObj B) Z (unitObj B)) (lunit (Z ⊗ (unitObj B)) ≫ runit Z)).inv ≫ (α_ (hexSSrc (unitObj B) (unitObj B) Z) ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) (lunit (Z ⊗ (unitObj B)) ≫ runit Z)).inv) ≫ (𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)) ⊗≫ hexSSrc (unitObj B) (unitObj B) Z ◁ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((leftTwoUnitor Z (unitObj B)).inv ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((braidUnitZetaHead Z).hom ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (((hexR Z (unitObj B) (unitObj B)).inv ▷ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ assocInv (unitObj B) Z (unitObj B) ≫ (lunit Z ⊗ₘ 𝟙 (unitObj B)))) ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((braidUnitZetaDress Z).hom ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (runitNat (runit Z)).hom ⊗≫ (braidUnitOmegaIso Z).inv ▷ runit Z ⊗≫ (lunit ((unitObj B) ⊗ Z) ◁ (syllepsisMate (unitObj B) Z).hom) ▷ runit Z ⊗≫ (lunitNat (braidInv Z (unitObj B))).inv ▷ runit Z ⊗≫
        (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (lunitNat (runit Z)).inv ⊗≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (braidUnitUInsert Z).hom) ▷ lunit Z ⊗≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ assocInv (unitObj B) Z (unitObj B) ◁ (tensorRightIso₁₁ (syllepsisMate (unitObj B) Z).symm (unitObj B)).inv) ▷ (((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit Z)) ≫ lunit Z) ⊗≫ (((hexRRev Z (unitObj B) (unitObj B)).inv ≫ (assocInv (unitObj B) (unitObj B) Z ◁ ((syllepsisMate ((unitObj B) ⊗ (unitObj B)) Z).inv ▷ assocInv Z (unitObj B) (unitObj B)))) ▷ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit Z))) ▷ lunit Z ⊗≫ (hexSSrc (unitObj B) (unitObj B) Z ◁ ((tensorRightIso₁₁ (syllepsisMateInv (unitObj B) Z) (unitObj B)).hom ▷ (assoc (unitObj B) Z (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit Z)))) ▷ lunit Z ⊗≫ 𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Z) ≫ lunit Z))) := by
        bicategory
    _ = 𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Z) ≫ lunit Z)) := by
        rw [hinv, IsIso.hom_inv_id]

end BraidedMonoidalBicategory
end Cattrace
