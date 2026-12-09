import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeak.Heads

/-!
# The ζ-side segment of (W): `Φ'_Z` split at the hexagon, and `Ψ'_Z` in split form

Part module of DAG node `lem_syllepsis_unit_left_weak` (G1 hand SU2, 2026-11-17). `Φ'_Z = braidUnitZetaPhi Z` (`BraidingLeftUnitor`, ten cells
`Φ1'..Φ10'`) is split at its hexagon `Φ3' = R⁻¹_{Z,I,I} ▷ E_ζ`, `E_ζ = (I ⊗ b'^•) ⊙ a^•_{I,Z,I} ⊙ (L_Z ⊗ I)`:
* `braidUnitZetaHead Z : (b' ⊗ I) ⊙ (L_Z ⊗ I) ≅ T_R ⊙ E_ζ` — the insertions `Φ1' ; Φ2'` (`η^a_{I,Z,I}`, `η^{I⊗b'}`), `T_R = hexRTgt Z I I`;
* `braidUnitZetaDress Z : Q' ⊙ E_ζ ≅ R_Z ⊗ I` — the λ-dressing `D_ζ = Φ4' ; … ; Φ10'` (`λ_{Z,I}`, `ε^a_{I,Z,I}`, `L_{b'^•}`, `λ_{I,Z}⁻¹`, `b_{(U_Z,L_I)}⁻¹`,
  `(η^b_{Z,I})⁻¹`, `μ_{Z,I}⁻¹`), `Q' = hexRSrc Z I I`;
* `braidUnitZetaPhi_eq_split`: `Φ'_Z = ZetaHead ; (R⁻¹ ▷ E_ζ) ; ZetaDress`;
* `braidUnitZetaPsi_eq_split`: `Ψ'_Z = (R_{b'}⁻¹ ▷ L_Z) ; ((b'⊗I) ◁ R_{L_Z}⁻¹) ; (ZetaHead ▷ R_Z) ; ((R⁻¹ ▷ E_ζ) ▷ R_Z) ; (ZetaDress ▷ R_Z) ; R_{R_Z}` up to the
  structure cells of `B` — BB's `braidUnitZetaPsi_eq_heads` with the split.
These are the atoms of the ζ-side of (W) (`PAPER_W.md` §2, §6): the hexagon `R_{Z,I,I}` is isolated between the head and the dressing, as the u-side's
`S_{I,I,Z}` is in `braidUnitUPhiHead`. Binder: the braided data (`BraidedMonoidalBicategoryHexStructWeak`); no axiom. Conventions as in `SyllepsisUnitLeftWeak`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- The head of `Φ'_Z`: `Φ1' ; Φ2'` — insert `a_{I,Z,I} ⊙ a^•_{I,Z,I}` after `b' ⊗ I` (`η^a`), then `(I ⊗ b') ⊙ (I ⊗ b'^•)` after `a_{I,Z,I}` (`η^{I⊗b'}`):
`(b' ⊗ I) ⊙ (L_Z ⊗ I) ≅ T_R ⊙ E_ζ`. -/
def braidUnitZetaHead (Z : B) :
    (braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ (lunit Z ⊗ₘ 𝟙 (unitObj B)) ≅
      hexRTgt Z (unitObj B) (unitObj B) ≫
        ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ assocInv (unitObj B) Z (unitObj B) ≫
          (lunit Z ⊗ₘ 𝟙 (unitObj B))) :=
  Iso.refl _ ≪⊗≫
  whiskerRightIso (whiskerLeftIso (braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B))
    (assocUnit (unitObj B) Z (unitObj B))) (lunit Z ⊗ₘ 𝟙 (unitObj B)) ≪⊗≫
  whiskerRightIso (whiskerLeftIso (braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B))
    (whiskerLeftIso (assoc (unitObj B) Z (unitObj B))
      (whiskerLeftEquivUnit (unitObj B) (braidUnit Z (unitObj B)))))
    (assocInv (unitObj B) Z (unitObj B) ≫ (lunit Z ⊗ₘ 𝟙 (unitObj B))) ≪⊗≫
  Iso.refl _

/-- The λ-dressing of `ζ_Z`: `D_ζ = Φ4' ; … ; Φ10'` of `braidUnitZetaPhiIso` — `λ_{Z,I}`, `ε^a_{I,Z,I}`, `L_{b'^•}`, `λ_{I,Z}⁻¹`, `b_{(U_Z,L_I)}⁻¹`,
`(η^b_{Z,I})⁻¹`, `μ_{Z,I}⁻¹`: `Q' ⊙ E_ζ ≅ R_Z ⊗ I`. -/
def braidUnitZetaDress (Z : B) :
    hexRSrc Z (unitObj B) (unitObj B) ≫
        ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ assocInv (unitObj B) Z (unitObj B) ≫
          (lunit Z ⊗ₘ 𝟙 (unitObj B))) ≅
      runit Z ⊗ₘ 𝟙 (unitObj B) :=
  Iso.refl _ ≪⊗≫
  whiskerLeftIso (hexRSrc Z (unitObj B) (unitObj B))
    (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B))
      (whiskerLeftIso (assocInv (unitObj B) Z (unitObj B)) (leftTwoUnitor Z (unitObj B)))) ≪⊗≫
  whiskerLeftIso (hexRSrc Z (unitObj B) (unitObj B))
    (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B))
      (whiskerRightIso (assocCounit (unitObj B) Z (unitObj B)) (lunit (Z ⊗ unitObj B)))) ≪⊗≫
  whiskerLeftIso (hexRSrc Z (unitObj B) (unitObj B)) (lunitNat (braidInv Z (unitObj B))) ≪⊗≫
  whiskerLeftIso (assoc Z (unitObj B) (unitObj B) ≫ braid Z (unitObj B ⊗ unitObj B))
    (whiskerRightIso (leftTwoUnitor (unitObj B) Z).symm (braidInv Z (unitObj B))) ≪⊗≫
  whiskerLeftIso (assoc Z (unitObj B) (unitObj B))
    (whiskerRightIso (braidNat (𝟙 Z) (lunit (unitObj B))).symm (braidInv Z (unitObj B))) ≪⊗≫
  whiskerLeftIso (assoc Z (unitObj B) (unitObj B) ≫ (𝟙 Z ⊗ₘ lunit (unitObj B)))
    (braidUnit Z (unitObj B)).symm ≪⊗≫
  (middleTwoUnitor Z (unitObj B)).symm ≪⊗≫
  Iso.refl _

/-- **`Φ'_Z` split at its hexagon**: `Φ'_Z = ZetaHead ; (R⁻¹_{Z,I,I} ▷ E_ζ) ; ZetaDress`. -/
theorem braidUnitZetaPhi_eq_split (Z : B) :
    braidUnitZetaPhi Z =
      (braidUnitZetaHead Z).hom ⊗≫
        (hexR Z (unitObj B) (unitObj B)).inv ▷
          ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ assocInv (unitObj B) Z (unitObj B) ≫
            (lunit Z ⊗ₘ 𝟙 (unitObj B))) ⊗≫
        (braidUnitZetaDress Z).hom := by
  simp only [braidUnitZetaPhi, braidUnitZetaPhiIso, braidUnitZetaHead, braidUnitZetaDress, bicategoricalIsoComp,
    Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  bicategory

/-- **`Ψ'_Z` in split form**: `Ψ'_Z = (R_{b'}⁻¹ ▷ L_Z) ; ((b'⊗I) ◁ R_{L_Z}⁻¹) ; (ZetaHead ▷ R_Z) ; ((R⁻¹ ▷ E_ζ) ▷ R_Z) ; (ZetaDress ▷ R_Z) ; R_{R_Z}` up to the
structure cells of `B` (BB's `braidUnitZetaPsi_eq_heads` with `braidUnitZetaPhi_eq_split`). -/
theorem braidUnitZetaPsi_eq_split (Z : B) :
    braidUnitZetaPsi Z =
      𝟙 (runit (Z ⊗ unitObj B) ≫ (braid Z (unitObj B) ≫ lunit Z)) ⊗≫
        (runitNat (braid Z (unitObj B))).inv ▷ lunit Z ⊗≫
        (braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (runitNat (lunit Z)).inv ⊗≫
        (braidUnitZetaHead Z).hom ▷ runit Z ⊗≫
        ((hexR Z (unitObj B) (unitObj B)).inv ▷
          ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ assocInv (unitObj B) Z (unitObj B) ≫
            (lunit Z ⊗ₘ 𝟙 (unitObj B)))) ▷ runit Z ⊗≫
        (braidUnitZetaDress Z).hom ▷ runit Z ⊗≫
        (runitNat (runit Z)).hom := by
  rw [braidUnitZetaPsi_eq_heads, braidUnitZetaPhi_eq_split]
  simp only [bicategoricalComp, comp_whiskerRight, Category.assoc]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
