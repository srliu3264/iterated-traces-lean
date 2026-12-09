import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeak.U

/-!
# The u-side head `Φ1 ; … ; Φ5` split at its hexagon

Part module of DAG node `lem_syllepsis_unit_left_weak` (G1 hand SU2, 2026-11-17). `braidUnitUPhiHead Z = Φ1 ; Φ2 ; (S⁻¹_{I,I,Z} ▷ E_u) ; Φ4 ; Φ5` (Bricks) is split
at its hexagon, the mirror of `Z.lean`'s split of `Φ'_Z`:
* `braidUnitUHead₁ Z : (I ⊗ b) ⊙ (I ⊗ R_Z) ≅ T_S ⊙ E_u` — the insertions `Φ1 ; Φ2` (`(ε^a_{I,Z,I})⁻¹`, `η^{b⊗I}`), `T_S = hexSTgt I I Z`,
  `E_u = (b^• ⊗ I) ⊙ a_{I,Z,I} ⊙ (I ⊗ R_Z)`;
* `braidUnitUDress Z : Q ⊙ E_u ≅ Q ⊙ R_{Z⊗I} ⊙ b^•` — `Φ4 ; Φ5` (`ρ_{I,Z}⁻¹`, `R_{b^•}`), `Q = hexSSrc I I Z`; the rest of `u_Z`'s dressing is `Ω_Z⁻¹` (Bricks);
* `braidUnitUPhiHead_eq_split`: `Head = UHead₁ ; (S⁻¹ ▷ E_u) ; UDress`.
With `hexS_eq_syllepticForm` (Bricks, B2) the slot `S⁻¹ ▷ E_u` becomes `(A₃⁻¹ ; A₂⁻¹ ; (R^•)⁻¹ ; A₁⁻¹) ▷ E_u`: the three syllepsis cells and the reversed hexagon,
the atoms of regions B5 and B3 (`PAPER_W.md` §4, §6). Binder: the braided data; no axiom here. Conventions as in `SyllepsisUnitLeftWeak`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- The head insertions of `Φ_Z`: `Φ1 ; Φ2` — `a^•_{I,Z,I} ⊙ a_{I,Z,I}` after `I ⊗ b` (`(ε^a)⁻¹`), then `(b ⊗ I) ⊙ (b^• ⊗ I)` after `a^•_{I,Z,I}` (`η^{b⊗I}`):
`(I ⊗ b) ⊙ (I ⊗ R_Z) ≅ T_S ⊙ E_u`. -/
def braidUnitUHead₁ (Z : B) :
    (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) Z) ≫ (𝟙 (unitObj B) ⊗ₘ runit Z) ≅
      hexSTgt (unitObj B) (unitObj B) Z ≫
        ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B) ≫
          (𝟙 (unitObj B) ⊗ₘ runit Z)) :=
  Iso.refl _ ≪⊗≫
  whiskerRightIso (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) Z)
    (assocCounit (unitObj B) Z (unitObj B)).symm) (𝟙 (unitObj B) ⊗ₘ runit Z) ≪⊗≫
  whiskerRightIso (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) Z)
    (whiskerLeftIso (assocInv (unitObj B) Z (unitObj B))
      (whiskerRightEquivUnit (braidUnit (unitObj B) Z) (unitObj B))))
    (assoc (unitObj B) Z (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit Z)) ≪⊗≫
  Iso.refl _

/-- The first two cells of `u_Z`'s dressing: `Φ4 ; Φ5` (`ρ_{I,Z}⁻¹`, `R_{b^•_{I,Z}}`): `Q ⊙ E_u ≅ Q ⊙ R_{Z⊗I} ⊙ b^•`. -/
def braidUnitUDress (Z : B) :
    hexSSrc (unitObj B) (unitObj B) Z ≫
        ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B) ≫
          (𝟙 (unitObj B) ⊗ₘ runit Z)) ≅
      hexSSrc (unitObj B) (unitObj B) Z ≫ runit (Z ⊗ unitObj B) ≫ braidInv (unitObj B) Z :=
  Iso.refl _ ≪⊗≫
  whiskerLeftIso (hexSSrc (unitObj B) (unitObj B) Z)
    (whiskerLeftIso (braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) (rightTwoUnitor (unitObj B) Z).symm) ≪⊗≫
  whiskerLeftIso (hexSSrc (unitObj B) (unitObj B) Z) (runitNat (braidInv (unitObj B) Z)) ≪⊗≫
  Iso.refl _

/-- **`Head` split at its hexagon**: `braidUnitUPhiHead Z = UHead₁ ; (S⁻¹_{I,I,Z} ▷ E_u) ; UDress`. -/
theorem braidUnitUPhiHead_eq_split (Z : B) :
    (braidUnitUPhiHead Z).hom =
      (braidUnitUHead₁ Z).hom ⊗≫
        (hexS (unitObj B) (unitObj B) Z).inv ▷
          ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B) ≫
            (𝟙 (unitObj B) ⊗ₘ runit Z)) ⊗≫
        (braidUnitUDress Z).hom := by
  simp only [braidUnitUPhiHead, braidUnitUHead₁, braidUnitUDress, bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
