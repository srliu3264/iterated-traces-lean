import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeakBricks

/-!
# The syllepsis at `(I ⊗ I, Z)` against the syllepsis at `(I, Z)`, and Stay's `v_{I,Z}` under `I ⊗ −`, `− ⊗ I` — the B5 bricks (G1)

DAG node `lem_syllepsis_mate_unit_transport` (G1's; shared brick of the direct routes of `lem_syllepsis_unit_left_weak` (region B5, G1) and
`lem_syllepsis_unit_unit_weak` at `Z = I` (G4); drafted by G4 hand SY2 2026-11-17, stated by G1 hand SU2). Over the fully weak sylleptic data
`Cattrace.SyllepticMonoidalBicategoryStructWeak` (`def_sylleptic_monoidal_bicategory_weak` (1); Stay `ccb.tex` l. 1942-1954): no sylleptic axiom,
no symmetry axiom. Every theorem here is an INSTANCE of a field or of a landed generic brick, solved into the form region B5 uses; each is proved
(no `sorry`).

* `syllepsis_tensor_unit_whiskerRight_runit_tensor` (SY2's (i)): the modification axiom of `ν` at the 1-cell `(R_I, U_Z) : (I ⊗ I, Z) → (I, Z)`
  (`syllepsis_naturality (runit I) (𝟙 Z)`, `Weak/Sylleptic.lean` l. 118) solved for `ν_{I⊗I,Z} ▷ (R_I ⊗ U_Z)`:
  `ν_{I⊗I,Z} ▷ (R_I ⊗ U_Z) = (syllepsisSrcNat (R_I) (U_Z))⁻¹ ; ((R_I ⊗ U_Z) ◁ ν_{I,Z}) ; r° ; l°⁻¹`, where `syllepsisSrcNat (R_I) (U_Z) = compNat
  (braidNat R_I U_Z) (braidNat U_Z R_I)` carries `b_{(R_I,U_Z)}` (`Φ8` of `braidUnitUPhiIso`) and `b_{(U_Z,R_I)}`. This is how the hexagon
  middle `b_{I⊗I,Z}`'s syllepsis is carried to `b_{I,Z}`'s.
* `tensorLeftHom₁₁_syllepsisMate_lunitNat` (SY2's (ii), left): `(I ⊗ v_{I,Z}) ▷ L_{Z⊗I} ; L_{b^•_{Z,I}} = L_{b_{I,Z}} ; (L_{I⊗Z} ◁ v_{I,Z})` — the
  pseudonaturality of `L` in the 2-cell `v_{I,Z} : b_{I,Z} ⟹ b^•_{Z,I}` (`lunitNat_natural₂`): the cell `I ⊗ v⁻¹_{I,Z}` of the sylleptic axiom (3)
  (`tensorLeftIso₁₁ I (syllepsisMate I Z).symm`) is carried to `v_{I,Z}` through `L_b` and `L_{b^•}` (the latter is `Φ6'` of `braidUnitZetaPhiIso`).
* `tensorRightHom₁₁_syllepsisMate_runitNat` (SY2's (ii), right): `(v_{I,Z} ⊗ I) ▷ R_{Z⊗I} ; R_{b^•_{Z,I}} = R_{b_{I,Z}} ; (R_{I⊗Z} ◁ v_{I,Z})`
  (`runitNat_natural₂`): the cell `v⁻¹_{I,Z} ⊗ I` of axiom (3) (`tensorRightIso₁₁ (syllepsisMate I Z).symm I`) carried to `v_{I,Z}`.

The mate `v̄_{I,Z} : b^•_{I,Z} ≅ b_{Z,I}` and the ν-forms without the symmetry axiom are G4's kit (`Cattrace.Bicategory.Monoidal.Weak.SyllepsisMateInverse`:
`syllepsisMateInv`, `braid_whiskerLeft_syllepsisMateInv_comp_unit_inv`, `syllepsisMateInv_whiskerRight_braidInv_comp_unit_inv`), not restated here.
Conventions as in `Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeak` (`tensorLeftHom₁₁ X θ = X ⊗ θ`, `tensorRightHom₁₁ θ W = θ ⊗ W`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- **`ν_{I⊗I,Z}` against `ν_{I,Z}` along `(R_I, U_Z)`** (SY2's (i); region B5 of `lem_syllepsis_unit_left_weak`): the modification axiom of the
syllepsis at the 1-cell `(R_I, U_Z)` of `B × B` (`syllepsis_naturality (runit I) (𝟙 Z)`), solved for `ν_{I⊗I,Z} ▷ (R_I ⊗ U_Z)`:
`ν_{I⊗I,Z} ▷ (R_I ⊗ U_Z) = (syllepsisSrcNat R_I U_Z)⁻¹ ; ((R_I ⊗ U_Z) ◁ ν_{I,Z}) ; r° ; l°⁻¹`. -/
theorem syllepsis_tensor_unit_whiskerRight_runit_tensor (Z : B) :
    (syllepsis (unitObj B ⊗ unitObj B) Z).hom ▷ (runit (unitObj B) ⊗ₘ 𝟙 Z) =
      (syllepsisSrcNat (runit (unitObj B)) (𝟙 Z)).inv ≫
        (runit (unitObj B) ⊗ₘ 𝟙 Z) ◁ (syllepsis (unitObj B) Z).hom ≫
        (ρ_ (runit (unitObj B) ⊗ₘ 𝟙 Z)).hom ≫ (λ_ (runit (unitObj B) ⊗ₘ 𝟙 Z)).inv := by
  rw [SyllepticMonoidalBicategoryStructWeak.syllepsis_naturality (runit (unitObj B)) (𝟙 Z), Iso.inv_hom_id_assoc]

/-- **`I ⊗ v_{I,Z}` carried to `v_{I,Z}` by `L`** (SY2's (ii), left): `(I ⊗ v_{I,Z}) ▷ L_{Z⊗I} ; L_{b^•_{Z,I}} = L_{b_{I,Z}} ; (L_{I⊗Z} ◁ v_{I,Z})`
(`lunitNat_natural₂` at `v_{I,Z} = syllepsisMate I Z : b_{I,Z} ≅ b^•_{Z,I}`). -/
theorem tensorLeftHom₁₁_syllepsisMate_lunitNat (Z : B) :
    tensorLeftHom₁₁ (unitObj B) (syllepsisMate (unitObj B) Z).hom ▷ lunit (Z ⊗ unitObj B) ≫
        (lunitNat (braidInv Z (unitObj B))).hom =
      (lunitNat (braid (unitObj B) Z)).hom ≫ lunit (unitObj B ⊗ Z) ◁ (syllepsisMate (unitObj B) Z).hom :=
  lunitNat_natural₂ _

/-- **`v_{I,Z} ⊗ I` carried to `v_{I,Z}` by `R`** (SY2's (ii), right): `(v_{I,Z} ⊗ I) ▷ R_{Z⊗I} ; R_{b^•_{Z,I}} = R_{b_{I,Z}} ; (R_{I⊗Z} ◁ v_{I,Z})`
(`runitNat_natural₂` at `v_{I,Z}`). -/
theorem tensorRightHom₁₁_syllepsisMate_runitNat (Z : B) :
    tensorRightHom₁₁ (syllepsisMate (unitObj B) Z).hom (unitObj B) ▷ runit (Z ⊗ unitObj B) ≫
        (runitNat (braidInv Z (unitObj B))).hom =
      (runitNat (braid (unitObj B) Z)).hom ≫ runit (unitObj B ⊗ Z) ◁ (syllepsisMate (unitObj B) Z).hom :=
  runitNat_natural₂ _

end BraidedMonoidalBicategory
end Cattrace
