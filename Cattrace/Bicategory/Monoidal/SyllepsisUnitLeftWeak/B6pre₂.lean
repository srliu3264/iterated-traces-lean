import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeak.B6pre

/-!
# Region B6pre₂: the loop in the ζ-side's own cells, second half

Part module of DAG node `lem_syllepsis_unit_left_weak` (G1 hand SU2, 2026-11-18; `PAPER_W.md` §7.4; split from B6pre for the ≤ 30 s budget).
* `braidUnitLoop₂'`: from `braidUnitLoop₂'_mid` (B6pre), `ZetaDress`'s `ε^a_{I,Z,I}` passes the block's second half and meets the head's `η^a_{I,Z,I}` in the
  left triangle of `a_{I,Z,I}` (`assoc_left_triangle`); what is left is B6b's loop (`braidUnitLoop₂`).
Binder: the sylleptic data; no axiom. Conventions as in `SyllepsisUnitLeftWeak`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- **The loop at `Q ⊙ P ⊙ L_{Z⊗I} ⊙ R_Z`, in the ζ-side's own cells** (`PAPER_W.md` §7.4). -/
theorem braidUnitLoop₂' (Z : B) :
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
      𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)) := by
  rw [braidUnitLoop₂'_mid]
  calc _ = 𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)) ⊗≫ hexSSrc (unitObj B) (unitObj B) Z ◁ (((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (assocUnit (unitObj B) Z (unitObj B)).hom) ▷ ((assoc (unitObj B) Z (unitObj B) ≫ lunit (Z ⊗ (unitObj B))) ≫ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (((𝟙 ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ⊗≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ◁ (whiskerLeftEquivUnit (unitObj B) (braidUnit Z (unitObj B))).hom ⊗≫ (hexR Z (unitObj B) (unitObj B)).inv ▷ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ⊗≫ 𝟙 (hexRSrc Z (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)))) ▷ ((assocInv (unitObj B) Z (unitObj B) ≫ assoc (unitObj B) Z (unitObj B)) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z))) ≫ ((hexRSrc Z (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B))) ◁ ((assocCounit (unitObj B) Z (unitObj B)).hom ▷ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)))) ⊗≫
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
    _ = 𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)) ⊗≫ hexSSrc (unitObj B) (unitObj B) Z ◁ (((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (assocUnit (unitObj B) Z (unitObj B)).hom) ▷ ((assoc (unitObj B) Z (unitObj B) ≫ lunit (Z ⊗ (unitObj B))) ≫ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ◁ ((assocCounit (unitObj B) Z (unitObj B)).hom ▷ (lunit (Z ⊗ (unitObj B)) ≫ runit Z))) ≫ ((𝟙 ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ⊗≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ◁ (whiskerLeftEquivUnit (unitObj B) (braidUnit Z (unitObj B))).hom ⊗≫ (hexR Z (unitObj B) (unitObj B)).inv ▷ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ⊗≫ 𝟙 (hexRSrc Z (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)))) ▷ (𝟙 ((unitObj B) ⊗ (Z ⊗ (unitObj B))) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)))) ⊗≫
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
    _ = 𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)) ⊗≫ hexSSrc (unitObj B) (unitObj B) Z ◁ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((((assocUnit (unitObj B) Z (unitObj B)).hom ▷ assoc (unitObj B) Z (unitObj B) ≫ (α_ (assoc (unitObj B) Z (unitObj B)) (assocInv (unitObj B) Z (unitObj B)) (assoc (unitObj B) Z (unitObj B))).hom ≫ assoc (unitObj B) Z (unitObj B) ◁ (assocCounit (unitObj B) Z (unitObj B)).hom) ▷ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)))) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((𝟙 ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ⊗≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ◁ (whiskerLeftEquivUnit (unitObj B) (braidUnit Z (unitObj B))).hom ⊗≫ (hexR Z (unitObj B) (unitObj B)).inv ▷ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ⊗≫ 𝟙 (hexRSrc Z (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)))) ▷ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)) ⊗≫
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
    _ = 𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)) ⊗≫ hexSSrc (unitObj B) (unitObj B) Z ◁ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((((λ_ (assoc (unitObj B) Z (unitObj B))).hom ≫ (ρ_ (assoc (unitObj B) Z (unitObj B))).inv) ▷ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)))) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((𝟙 ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ⊗≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ◁ (whiskerLeftEquivUnit (unitObj B) (braidUnit Z (unitObj B))).hom ⊗≫ (hexR Z (unitObj B) (unitObj B)).inv ▷ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ⊗≫ 𝟙 (hexRSrc Z (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)))) ▷ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)) ⊗≫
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
        rw [assoc_left_triangle]
    _ = 𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)) ⊗≫ (hexSSrc (unitObj B) (unitObj B) Z ◁ (((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ◁ (whiskerLeftEquivUnit (unitObj B) (braidUnit Z (unitObj B))).hom)) ▷ (lunit (Z ⊗ (unitObj B)) ≫ runit Z) ⊗≫ (hexSSrc (unitObj B) (unitObj B) Z ◁ ((hexR Z (unitObj B) (unitObj B)).inv ▷ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)))) ▷ (lunit (Z ⊗ (unitObj B)) ≫ runit Z) ⊗≫
        (𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ hexRSrc Z (unitObj B) (unitObj B)) ≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z))) ⊗≫ (hexSSrc (unitObj B) (unitObj B) Z ≫ hexRSrc Z (unitObj B) (unitObj B)) ◁ ((lunitNat (braidInv Z (unitObj B))).hom ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((assoc Z (unitObj B) (unitObj B) ≫ braid Z ((unitObj B) ⊗ (unitObj B))) ◁ (((leftTwoUnitor (unitObj B) Z).inv ▷ braidInv Z (unitObj B)) ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (assoc Z (unitObj B) (unitObj B) ◁ (((braidNat (𝟙 Z) (lunit (unitObj B))).inv ▷ braidInv Z (unitObj B)) ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((assoc Z (unitObj B) (unitObj B) ≫ (𝟙 Z ⊗ₘ lunit (unitObj B))) ◁ ((braidUnit Z (unitObj B)).inv ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((middleTwoUnitor Z (unitObj B)).inv ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (runitNat (runit Z)).hom ⊗≫
        (braidUnitOmegaIso Z).inv ▷ runit Z ⊗≫
        (lunit ((unitObj B) ⊗ Z) ◁ (syllepsisMate (unitObj B) Z).hom) ▷ runit Z ⊗≫
        (lunitNat (braidInv Z (unitObj B))).inv ▷ runit Z ⊗≫ 𝟙 ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z))) ⊗≫
        (𝟙 (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ⊗≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocCounit (unitObj B) Z (unitObj B)).inv ⊗≫
          (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocInv (unitObj B) Z (unitObj B) ◁ ((whiskerRightEquivUnit (braidUnit (unitObj B) Z) (unitObj B)).hom ▷ assoc (unitObj B) Z (unitObj B))) ⊗≫
          (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocInv (unitObj B) Z (unitObj B) ◁ ((tensorRightIso₁₁ (syllepsisMate (unitObj B) Z).symm (unitObj B)).inv ▷ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)))) ⊗≫
          ((hexRRev Z (unitObj B) (unitObj B)).inv ≫ (assocInv (unitObj B) (unitObj B) Z ◁ ((syllepsisMate ((unitObj B) ⊗ (unitObj B)) Z).inv ▷ assocInv Z (unitObj B) (unitObj B)))) ▷ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ⊗≫
          hexSSrc (unitObj B) (unitObj B) Z ◁ ((tensorRightIso₁₁ (syllepsisMateInv (unitObj B) Z) (unitObj B)).hom ▷ assoc (unitObj B) Z (unitObj B)) ⊗≫ 𝟙 (hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)))) ▷ (lunit (Z ⊗ (unitObj B)) ≫ runit Z) ⊗≫
        𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)) := by
        bicategory
    _ = _ := braidUnitLoop₂ Z

end BraidedMonoidalBicategory
end Cattrace
