import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeak.B6c

/-!
# Region B6d: the loop at the base of (W), `Q ⊙ R_{Z⊗I} ⊙ b' ⊙ L_Z`

Part module of DAG node `lem_syllepsis_unit_left_weak` (G1 hand SU2, 2026-11-18; `PAPER_W.md` §7.3–7.4). `braidUnitLoop₀`: the loop (LOOP) of §7.3 in the
cells of `braidUnitZetaPsi_eq_split`, `braidUnitUPsi_eq_slide` and `braidUnitUDress_eq_mateInv` — from `Q ◁ Ψ'_Z` (`R_{b'}⁻¹`, `R_{L_Z}⁻¹`, `ZetaHead`,
`R⁻¹ ▷ E_ζ`, `ZetaDress`, `R_{R_Z}`), `Ω⁻¹ ▷ R_Z`, the slide (`L ◁ v`, `L_{b'^•}⁻¹`, `L_{R_Z}⁻¹`, `K`, `A₃⁻¹`, `R^•⁻¹ ; A₁⁻¹`) and `UDress` through `v̄` up to
`R_{b'}` — is the identity: T3 inverted (`runitNat_lunit_inv_eq`) expands `R_{L_Z}⁻¹` into `ρ_{I,Z} ; L_{R_Z} ; λ_{Z,I}⁻¹`, `v̄ ⊗ I` passes `ρ_{I,Z}⁻¹`, the loop
becomes `(R_{b'}⁻¹ ; ρ_{I,Z}) ; loop₁ ; (ρ_{I,Z}⁻¹ ; R_{b'})` with `loop₁ = 𝟙` (B6c), and the conjugating cells cancel. Conventions as in
`SyllepsisUnitLeftWeak`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- **The loop at `Q ⊙ R_{Z⊗I} ⊙ b' ⊙ L_Z` is the identity** (`PAPER_W.md` §7.3, (LOOP)). -/
theorem braidUnitLoop₀ (Z : B) :
    𝟙 (hexSSrc (unitObj B) (unitObj B) Z ≫ (runit (Z ⊗ (unitObj B)) ≫ (braid Z (unitObj B) ≫ lunit Z))) ⊗≫ hexSSrc (unitObj B) (unitObj B) Z ◁ ((runitNat (braid Z (unitObj B))).inv ▷ lunit Z) ⊗≫ hexSSrc (unitObj B) (unitObj B) Z ◁ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (runitNat (lunit Z)).inv) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((braidUnitZetaHead Z).hom ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (((hexR Z (unitObj B) (unitObj B)).inv ▷ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ assocInv (unitObj B) Z (unitObj B) ≫ (lunit Z ⊗ₘ 𝟙 (unitObj B)))) ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((braidUnitZetaDress Z).hom ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (runitNat (runit Z)).hom ⊗≫ (braidUnitOmegaIso Z).inv ▷ runit Z ⊗≫ (lunit ((unitObj B) ⊗ Z) ◁ (syllepsisMate (unitObj B) Z).hom) ▷ runit Z ⊗≫ (lunitNat (braidInv Z (unitObj B))).inv ▷ runit Z ⊗≫
        (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (lunitNat (runit Z)).inv ⊗≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (braidUnitUInsert Z).hom) ▷ lunit Z ⊗≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ assocInv (unitObj B) Z (unitObj B) ◁ (tensorRightIso₁₁ (syllepsisMate (unitObj B) Z).symm (unitObj B)).inv) ▷ (((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit Z)) ≫ lunit Z) ⊗≫ (((hexRRev Z (unitObj B) (unitObj B)).inv ≫ (assocInv (unitObj B) (unitObj B) Z ◁ ((syllepsisMate ((unitObj B) ⊗ (unitObj B)) Z).inv ▷ assocInv Z (unitObj B) (unitObj B)))) ▷ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit Z))) ▷ lunit Z ⊗≫ (hexSSrc (unitObj B) (unitObj B) Z ◁ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ◁ (rightTwoUnitor (unitObj B) Z).inv)) ▷ lunit Z ⊗≫ (hexSSrc (unitObj B) (unitObj B) Z ◁ ((tensorRightIso₁₁ (syllepsisMateInv (unitObj B) Z) (unitObj B)).hom ▷ runit ((unitObj B) ⊗ Z))) ▷ lunit Z ⊗≫ (hexSSrc (unitObj B) (unitObj B) Z ◁ (runitNat (braid Z (unitObj B))).hom) ▷ lunit Z ⊗≫ 𝟙 (hexSSrc (unitObj B) (unitObj B) Z ≫ (runit (Z ⊗ (unitObj B)) ≫ (braid Z (unitObj B) ≫ lunit Z))) =
      𝟙 (hexSSrc (unitObj B) (unitObj B) Z ≫ (runit (Z ⊗ (unitObj B)) ≫ (braid Z (unitObj B) ≫ lunit Z))) := by
  calc _ = 𝟙 (hexSSrc (unitObj B) (unitObj B) Z ≫ (runit (Z ⊗ (unitObj B)) ≫ (braid Z (unitObj B) ≫ lunit Z))) ⊗≫ hexSSrc (unitObj B) (unitObj B) Z ◁ ((runitNat (braid Z (unitObj B))).inv ▷ lunit Z) ⊗≫ hexSSrc (unitObj B) (unitObj B) Z ◁ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (runitNat (lunit Z)).inv) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((braidUnitZetaHead Z).hom ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (((hexR Z (unitObj B) (unitObj B)).inv ▷ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ assocInv (unitObj B) Z (unitObj B) ≫ (lunit Z ⊗ₘ 𝟙 (unitObj B)))) ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((braidUnitZetaDress Z).hom ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (runitNat (runit Z)).hom ⊗≫ (braidUnitOmegaIso Z).inv ▷ runit Z ⊗≫ (lunit ((unitObj B) ⊗ Z) ◁ (syllepsisMate (unitObj B) Z).hom) ▷ runit Z ⊗≫ (lunitNat (braidInv Z (unitObj B))).inv ▷ runit Z ⊗≫
        (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (lunitNat (runit Z)).inv ⊗≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (braidUnitUInsert Z).hom) ▷ lunit Z ⊗≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ assocInv (unitObj B) Z (unitObj B) ◁ (tensorRightIso₁₁ (syllepsisMate (unitObj B) Z).symm (unitObj B)).inv) ▷ (((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit Z)) ≫ lunit Z) ⊗≫ (((hexRRev Z (unitObj B) (unitObj B)).inv ≫ (assocInv (unitObj B) (unitObj B) Z ◁ ((syllepsisMate ((unitObj B) ⊗ (unitObj B)) Z).inv ▷ assocInv Z (unitObj B) (unitObj B)))) ▷ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit Z))) ▷ lunit Z ⊗≫
        (hexSSrc (unitObj B) (unitObj B) Z ◁ (((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ◁ (rightTwoUnitor (unitObj B) Z).inv) ≫ ((tensorRightIso₁₁ (syllepsisMateInv (unitObj B) Z) (unitObj B)).hom ▷ runit ((unitObj B) ⊗ Z)))) ▷ lunit Z ⊗≫ (hexSSrc (unitObj B) (unitObj B) Z ◁ (runitNat (braid Z (unitObj B))).hom) ▷ lunit Z ⊗≫ 𝟙 (hexSSrc (unitObj B) (unitObj B) Z ≫ (runit (Z ⊗ (unitObj B)) ≫ (braid Z (unitObj B) ≫ lunit Z))) := by
        bicategory
    _ = 𝟙 (hexSSrc (unitObj B) (unitObj B) Z ≫ (runit (Z ⊗ (unitObj B)) ≫ (braid Z (unitObj B) ≫ lunit Z))) ⊗≫ hexSSrc (unitObj B) (unitObj B) Z ◁ ((runitNat (braid Z (unitObj B))).inv ▷ lunit Z) ⊗≫ hexSSrc (unitObj B) (unitObj B) Z ◁ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (runitNat (lunit Z)).inv) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((braidUnitZetaHead Z).hom ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (((hexR Z (unitObj B) (unitObj B)).inv ▷ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ assocInv (unitObj B) Z (unitObj B) ≫ (lunit Z ⊗ₘ 𝟙 (unitObj B)))) ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((braidUnitZetaDress Z).hom ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (runitNat (runit Z)).hom ⊗≫ (braidUnitOmegaIso Z).inv ▷ runit Z ⊗≫ (lunit ((unitObj B) ⊗ Z) ◁ (syllepsisMate (unitObj B) Z).hom) ▷ runit Z ⊗≫ (lunitNat (braidInv Z (unitObj B))).inv ▷ runit Z ⊗≫
        (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (lunitNat (runit Z)).inv ⊗≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (braidUnitUInsert Z).hom) ▷ lunit Z ⊗≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ assocInv (unitObj B) Z (unitObj B) ◁ (tensorRightIso₁₁ (syllepsisMate (unitObj B) Z).symm (unitObj B)).inv) ▷ (((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit Z)) ≫ lunit Z) ⊗≫ (((hexRRev Z (unitObj B) (unitObj B)).inv ≫ (assocInv (unitObj B) (unitObj B) Z ◁ ((syllepsisMate ((unitObj B) ⊗ (unitObj B)) Z).inv ▷ assocInv Z (unitObj B) (unitObj B)))) ▷ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit Z))) ▷ lunit Z ⊗≫
        (hexSSrc (unitObj B) (unitObj B) Z ◁ (((tensorRightIso₁₁ (syllepsisMateInv (unitObj B) Z) (unitObj B)).hom ▷ (assoc (unitObj B) Z (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit Z))) ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (rightTwoUnitor (unitObj B) Z).inv))) ▷ lunit Z ⊗≫ (hexSSrc (unitObj B) (unitObj B) Z ◁ (runitNat (braid Z (unitObj B))).hom) ▷ lunit Z ⊗≫ 𝟙 (hexSSrc (unitObj B) (unitObj B) Z ≫ (runit (Z ⊗ (unitObj B)) ≫ (braid Z (unitObj B) ≫ lunit Z))) := by
        rw [whisker_exchange]
    _ = 𝟙 (hexSSrc (unitObj B) (unitObj B) Z ≫ (runit (Z ⊗ (unitObj B)) ≫ (braid Z (unitObj B) ≫ lunit Z))) ⊗≫ hexSSrc (unitObj B) (unitObj B) Z ◁ ((runitNat (braid Z (unitObj B))).inv ▷ lunit Z) ⊗≫ hexSSrc (unitObj B) (unitObj B) Z ◁ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((rightTwoUnitor (unitObj B) Z).hom ▷ lunit Z)) ⊗≫ (𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Z) ≫ lunit Z)) ⊗≫ hexSSrc (unitObj B) (unitObj B) Z ◁ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (assoc (unitObj B) Z (unitObj B) ◁ (lunitNat (runit Z)).hom)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((leftTwoUnitor Z (unitObj B)).inv ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((braidUnitZetaHead Z).hom ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (((hexR Z (unitObj B) (unitObj B)).inv ▷ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ assocInv (unitObj B) Z (unitObj B) ≫ (lunit Z ⊗ₘ 𝟙 (unitObj B)))) ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((braidUnitZetaDress Z).hom ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (runitNat (runit Z)).hom ⊗≫ (braidUnitOmegaIso Z).inv ▷ runit Z ⊗≫ (lunit ((unitObj B) ⊗ Z) ◁ (syllepsisMate (unitObj B) Z).hom) ▷ runit Z ⊗≫ (lunitNat (braidInv Z (unitObj B))).inv ▷ runit Z ⊗≫
        (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (lunitNat (runit Z)).inv ⊗≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (braidUnitUInsert Z).hom) ▷ lunit Z ⊗≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ assocInv (unitObj B) Z (unitObj B) ◁ (tensorRightIso₁₁ (syllepsisMate (unitObj B) Z).symm (unitObj B)).inv) ▷ (((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit Z)) ≫ lunit Z) ⊗≫ (((hexRRev Z (unitObj B) (unitObj B)).inv ≫ (assocInv (unitObj B) (unitObj B) Z ◁ ((syllepsisMate ((unitObj B) ⊗ (unitObj B)) Z).inv ▷ assocInv Z (unitObj B) (unitObj B)))) ▷ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit Z))) ▷ lunit Z ⊗≫ (hexSSrc (unitObj B) (unitObj B) Z ◁ ((tensorRightIso₁₁ (syllepsisMateInv (unitObj B) Z) (unitObj B)).hom ▷ (assoc (unitObj B) Z (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit Z)))) ▷ lunit Z ⊗≫ 𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Z) ≫ lunit Z))) ⊗≫ hexSSrc (unitObj B) (unitObj B) Z ◁ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((rightTwoUnitor (unitObj B) Z).inv ▷ lunit Z)) ⊗≫ hexSSrc (unitObj B) (unitObj B) Z ◁ ((runitNat (braid Z (unitObj B))).hom ▷ lunit Z) ⊗≫ 𝟙 (hexSSrc (unitObj B) (unitObj B) Z ≫ (runit (Z ⊗ (unitObj B)) ≫ (braid Z (unitObj B) ≫ lunit Z))) := by
        rw [runitNat_lunit_inv_eq]; bicategory
    _ = 𝟙 (hexSSrc (unitObj B) (unitObj B) Z ≫ (runit (Z ⊗ (unitObj B)) ≫ (braid Z (unitObj B) ≫ lunit Z))) ⊗≫ hexSSrc (unitObj B) (unitObj B) Z ◁ ((runitNat (braid Z (unitObj B))).inv ▷ lunit Z) ⊗≫ hexSSrc (unitObj B) (unitObj B) Z ◁ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((rightTwoUnitor (unitObj B) Z).hom ▷ lunit Z)) ⊗≫ 𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ ((𝟙 (unitObj B) ⊗ₘ runit Z) ≫ lunit Z)) ⊗≫ hexSSrc (unitObj B) (unitObj B) Z ◁ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((rightTwoUnitor (unitObj B) Z).inv ▷ lunit Z)) ⊗≫ hexSSrc (unitObj B) (unitObj B) Z ◁ ((runitNat (braid Z (unitObj B))).hom ▷ lunit Z) ⊗≫ 𝟙 (hexSSrc (unitObj B) (unitObj B) Z ≫ (runit (Z ⊗ (unitObj B)) ≫ (braid Z (unitObj B) ≫ lunit Z))) := by
        rw [braidUnitLoop₁]
    _ = 𝟙 (hexSSrc (unitObj B) (unitObj B) Z ≫ (runit (Z ⊗ (unitObj B)) ≫ (braid Z (unitObj B) ≫ lunit Z))) ⊗≫ hexSSrc (unitObj B) (unitObj B) Z ◁ ((runitNat (braid Z (unitObj B))).inv ▷ lunit Z) ⊗≫ (hexSSrc (unitObj B) (unitObj B) Z ◁ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((rightTwoUnitor (unitObj B) Z).hom ▷ lunit Z)) ≫ hexSSrc (unitObj B) (unitObj B) Z ◁ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((rightTwoUnitor (unitObj B) Z).inv ▷ lunit Z))) ⊗≫ hexSSrc (unitObj B) (unitObj B) Z ◁ ((runitNat (braid Z (unitObj B))).hom ▷ lunit Z) ⊗≫ 𝟙 (hexSSrc (unitObj B) (unitObj B) Z ≫ (runit (Z ⊗ (unitObj B)) ≫ (braid Z (unitObj B) ≫ lunit Z))) := by
        bicategory
    _ = 𝟙 (hexSSrc (unitObj B) (unitObj B) Z ≫ (runit (Z ⊗ (unitObj B)) ≫ (braid Z (unitObj B) ≫ lunit Z))) ⊗≫ (hexSSrc (unitObj B) (unitObj B) Z ◁ ((runitNat (braid Z (unitObj B))).inv ▷ lunit Z) ≫ hexSSrc (unitObj B) (unitObj B) Z ◁ ((runitNat (braid Z (unitObj B))).hom ▷ lunit Z)) ⊗≫ 𝟙 (hexSSrc (unitObj B) (unitObj B) Z ≫ (runit (Z ⊗ (unitObj B)) ≫ (braid Z (unitObj B) ≫ lunit Z))) := by
        rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id,
          whiskerLeft_id]
        bicategory
    _ = _ := by
        rw [← whiskerLeft_comp, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id]
        all_goals bicategory

end BraidedMonoidalBicategory
end Cattrace
