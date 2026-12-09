import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeak.U2
import Cattrace.Bicategory.Monoidal.Weak.SyllepsisMateUnitTransport

/-!
# Region B5, first slide: `I ⊗ v_{I,Z}` to the front of the u-side segment, `L_b ⇝ L_{b'^•}`

Part module of DAG node `lem_syllepsis_unit_left_weak` (G1 hand SU2, 2026-11-17; `PAPER_W.md` §4 row 3, §6). The u-side head `UHead₁ = Φ1 ; Φ2`
does not touch the first 1-cell `I ⊗ b` of `(I ⊗ b) ⊙ (I ⊗ R_Z)`: it is `(I ⊗ b) ◁ K` for the fixed insertion
`K = braidUnitUInsert Z : I ⊗ R_Z ≅ a^•_{I,Z,I} ⊙ (b ⊗ I) ⊙ (b^• ⊗ I) ⊙ a_{I,Z,I} ⊙ (I ⊗ R_Z)` (`(ε^a)⁻¹`, then `η^{b⊗I}`) — `braidUnitUHead₁_eq_insert`. Hence
any 2-cell `I ⊗ θ` on that first factor (the sylleptic form's `A₂⁻¹ = (I ⊗ v) ▷ _`) slides past the head by ONE interchange
(`braidUnitUInsert_slide` = `whisker_exchange`), and at the front of the segment it meets `L_b⁻¹ ▷ R_Z`, where the landed brick
`tensorLeftHom₁₁_syllepsisMate_lunitNat` (`lem_syllepsis_mate_unit_transport` (ii)) turns `L_b⁻¹ ; ((I ⊗ v) ▷ L_{Z⊗I})` into `(L ◁ v) ; L_{b'^•}⁻¹`
(`lunitNat_braid_inv_tensorLeft_syllepsisMate`): the u-side's `L_b` becomes the ζ-side's `L_{b'^•}` (Φ6' of `braidUnitZetaDress`) — the first dressing
match — and an `L ◁ v` appears at the front of the segment, to meet the right side's `v̄⁻¹` later. Binder: the braided data for `K`, the sylleptic DATA
(`v = syllepsisMate`) for the front; no axiom. Conventions as in `SyllepsisUnitLeftWeak`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section Insert

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- The insertion of `u_Z`'s head, independent of the first factor: `I ⊗ R_Z ≅ a^•_{I,Z,I} ⊙ (b ⊗ I) ⊙ (b^• ⊗ I) ⊙ a_{I,Z,I} ⊙ (I ⊗ R_Z)` —
`(ε^a_{I,Z,I})⁻¹ ▷ (I ⊗ R_Z)`, then `a^• ◁ (η^{b⊗I} ▷ (a ⊙ (I ⊗ R_Z)))`. -/
def braidUnitUInsert (Z : B) :
    (𝟙 (unitObj B) ⊗ₘ runit Z) ≅
      assocInv (unitObj B) Z (unitObj B) ≫ (braid (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫
        ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B) ≫
          (𝟙 (unitObj B) ⊗ₘ runit Z)) :=
  Iso.refl _ ≪⊗≫
  whiskerRightIso (assocCounit (unitObj B) Z (unitObj B)).symm (𝟙 (unitObj B) ⊗ₘ runit Z) ≪⊗≫
  whiskerLeftIso (assocInv (unitObj B) Z (unitObj B))
    (whiskerRightIso (whiskerRightEquivUnit (braidUnit (unitObj B) Z) (unitObj B))
      (assoc (unitObj B) Z (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit Z))) ≪⊗≫
  Iso.refl _

/-- **`UHead₁ = (I ⊗ b) ◁ K`** up to the structure cells of `B`: the head insertions act after the first factor. -/
theorem braidUnitUHead₁_eq_insert (Z : B) :
    (braidUnitUHead₁ Z).hom =
      (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) Z) ◁ (braidUnitUInsert Z).hom ⊗≫
        𝟙 (((𝟙 (unitObj B) ⊗ₘ braid (unitObj B) Z) ≫ assocInv (unitObj B) Z (unitObj B) ≫
          (braid (unitObj B) Z ⊗ₘ 𝟙 (unitObj B))) ≫
          ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B) ≫
            (𝟙 (unitObj B) ⊗ₘ runit Z))) := by
  simp only [braidUnitUHead₁, braidUnitUInsert, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  bicategory

/-- **The head slides past a 2-cell on its first factor** (the interchange law): for `θ : f ⟶ f'`,
`((I ⊗ θ) ▷ (I ⊗ R_Z)) ; ((I ⊗ f') ◁ K) = ((I ⊗ f) ◁ K) ; ((I ⊗ θ) ▷ (a^• ⊙ (b ⊗ I) ⊙ E_u))`. -/
theorem braidUnitUInsert_slide (Z : B) {f f' : unitObj B ⊗ Z ⟶ Z ⊗ unitObj B} (θ : f ⟶ f') :
    tensorLeftHom₁₁ (unitObj B) θ ▷ (𝟙 (unitObj B) ⊗ₘ runit Z) ≫
        (𝟙 (unitObj B) ⊗ₘ f') ◁ (braidUnitUInsert Z).hom =
      (𝟙 (unitObj B) ⊗ₘ f) ◁ (braidUnitUInsert Z).hom ≫
        tensorLeftHom₁₁ (unitObj B) θ ▷
          (assocInv (unitObj B) Z (unitObj B) ≫ (braid (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫
            ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B) ≫
              (𝟙 (unitObj B) ⊗ₘ runit Z))) :=
  (whisker_exchange _ _).symm

end Insert

section Front

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- **The front of the u-side segment**: `L_b⁻¹ ; ((I ⊗ v) ▷ L_{Z⊗I}) = (L ◁ v) ; L_{b'^•}⁻¹` — the landed `tensorLeftHom₁₁_syllepsisMate_lunitNat`
(`(I ⊗ v) ▷ L_{Z⊗I} ; L_{b'^•} = L_b ; (L ◁ v)`) solved for the inverses. -/
theorem lunitNat_braid_inv_tensorLeft_syllepsisMate (Z : B) :
    (lunitNat (braid (unitObj B) Z)).inv ≫
        tensorLeftHom₁₁ (unitObj B) (syllepsisMate (unitObj B) Z).hom ▷ lunit (Z ⊗ unitObj B) =
      lunit (unitObj B ⊗ Z) ◁ (syllepsisMate (unitObj B) Z).hom ≫ (lunitNat (braidInv Z (unitObj B))).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← tensorLeftHom₁₁_syllepsisMate_lunitNat, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

end Front

end BraidedMonoidalBicategory
end Cattrace
