import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeak.B3a

/-!
# Region B3b: the hexagons gone — the composite unit `ηG` of `T_R` against the counit of `P = (b' ⊗ I) ⊙ a_{I,Z,I}` and `η^{I⊗b'}`

Part module of DAG node `lem_syllepsis_unit_left_weak` (G1 hand SU2, 2026-11-18; `PAPER_W.md` §7.5, the identity (C'')). With `T_R = hexRTgt Z I I = P ⊙ (I ⊗ b')`,
`P = (b' ⊗ I) ⊙ a_{I,Z,I}`, `P^• = a^•_{I,Z,I} ⊙ (b'^• ⊗ I)`, `εP = compCounit₂ ε^{b'⊗I} ε^a_{I,Z,I} : P^• ⊙ P ≅ 𝟙`, `ηG = compUnit₂ η^{b'⊗I} (compUnit₂ η^a_{I,Z,I} η^{I⊗b'}) : 𝟙 ≅ T_R ⊙ T_R^•`
(the unit `hexRRev` is mated along; `T_R^• = (I ⊗ b'^•) ⊙ P^•`):
`braidUnitTR_counit_unit_cancel`: `((T_R ⊙ (I⊗b'^•)) ◁ εP⁻¹) ; (ηG⁻¹ ▷ P) ; (P ◁ η^{I⊗b'}) = 𝟙_{T_R ⊙ (I⊗b'^•)}`.
This is what remains of the u-half of (W) once its two hexagons `R`, `R⁻¹` have been brought face to face (B3c): the innermost component `(η^{I⊗b'})⁻¹` of
`ηG⁻¹` comes off first (`compUnit₂_nest_inv`), passes the insertion `εP⁻¹` by the interchange law and cancels the final `η^{I⊗b'}`; what is left is
the inverse left triangle of `P` (`braidUnitP_zigzag_inv`). Binder: the sylleptic data; no axiom. Conventions as in `SyllepsisUnitLeftWeak`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- **(C''), the hexagons gone**: `((T_R ⊙ (I⊗b'^•)) ◁ εP⁻¹) ; (ηG⁻¹ ▷ P) ; (P ◁ η^{I⊗b'}) = 𝟙` with `P = (b' ⊗ I) ⊙ a_{I,Z,I}`,
`εP = compCounit₂ ε^{b'⊗I} ε^a_{I,Z,I}`, `ηG = compUnit₂ η^{b'⊗I} (compUnit₂ η^a_{I,Z,I} η^{I⊗b'})`. -/
theorem braidUnitTR_counit_unit_cancel (Z : B) :
    𝟙 (hexRTgt Z (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B))) ⊗≫
        (hexRTgt Z (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B))) ◁
          (compCounit₂ (whiskerRightEquivCounit (braidCounit Z (unitObj B)) (unitObj B))
            (assocCounit (unitObj B) Z (unitObj B))).inv ⊗≫
        (compUnit₂ (whiskerRightEquivUnit (braidUnit Z (unitObj B)) (unitObj B))
            (compUnit₂ (assocUnit (unitObj B) Z (unitObj B)) (whiskerLeftEquivUnit (unitObj B) (braidUnit Z (unitObj B))))).inv ▷
          ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ⊗≫
        ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ◁
          (whiskerLeftEquivUnit (unitObj B) (braidUnit Z (unitObj B))).hom ⊗≫
        𝟙 (hexRTgt Z (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B))) =
      𝟙 (hexRTgt Z (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B))) := by
  rw [compUnit₂_nest_inv]
  set εP := (compCounit₂ (whiskerRightEquivCounit (braidCounit Z (unitObj B)) (unitObj B))
    (assocCounit (unitObj B) Z (unitObj B))).inv with hεP
  set ηP := (compUnit₂ (whiskerRightEquivUnit (braidUnit Z (unitObj B)) (unitObj B))
    (assocUnit (unitObj B) Z (unitObj B))).inv with hηP
  set ηI := whiskerLeftEquivUnit (unitObj B) (braidUnit Z (unitObj B)) with hηI
  calc _ = 𝟙 (hexRTgt Z (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B))) ⊗≫
          ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ◁ ((((𝟙 (unitObj B) ⊗ₘ braid Z (unitObj B)) ≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B))) ◁ εP) ≫ (ηI.inv ▷ ((assocInv (unitObj B) Z (unitObj B) ≫ (braidInv Z (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))))) ⊗≫
          ηP ▷ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ⊗≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ◁ ηI.hom ⊗≫ 𝟙 (hexRTgt Z (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B))) := by
        bicategory
    _ = 𝟙 (hexRTgt Z (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B))) ⊗≫
          ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ◁ ((ηI.inv ▷ 𝟙 ((unitObj B) ⊗ (Z ⊗ (unitObj B)))) ≫ (𝟙 ((unitObj B) ⊗ (Z ⊗ (unitObj B))) ◁ εP)) ⊗≫
          ηP ▷ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ⊗≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ◁ ηI.hom ⊗≫ 𝟙 (hexRTgt Z (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B))) := by
        rw [whisker_exchange]
    _ = 𝟙 (hexRTgt Z (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B))) ⊗≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ◁ ηI.inv ⊗≫
          (((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ◁ εP ≫ (α_ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) (assocInv (unitObj B) Z (unitObj B) ≫ (braidInv Z (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))).inv ≫ ηP ▷ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ⊗≫
          ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ◁ ηI.hom ⊗≫ 𝟙 (hexRTgt Z (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B))) := by
        bicategory
    _ = 𝟙 (hexRTgt Z (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B))) ⊗≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ◁ ηI.inv ⊗≫ ((ρ_ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))).hom ≫ (λ_ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))).inv) ⊗≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ◁ ηI.hom ⊗≫ 𝟙 (hexRTgt Z (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B))) := by
        rw [hεP, hηP, braidUnitP_zigzag_inv]
    _ = 𝟙 (hexRTgt Z (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B))) ⊗≫ (((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ◁ ηI.inv ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ◁ ηI.hom) ⊗≫ 𝟙 (hexRTgt Z (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B))) := by
        bicategory
    _ = _ := by
        rw [whiskerLeft_inv_hom]; all_goals bicategory

end BraidedMonoidalBicategory
end Cattrace
