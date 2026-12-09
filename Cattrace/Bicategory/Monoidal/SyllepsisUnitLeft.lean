import Cattrace.Bicategory.Monoidal.SlotUnitForms
import Cattrace.Bicategory.Monoidal.BraidingUnitAgree
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitCastTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitLeafCasts

/-!
# The syllepsis at the unit, general strand: `ν_{I,Z}` against the unit cells `ζ_Z`, `u_Z`

DAG node `lem_syllepsis_unit_left` (G2). The statement is the general-`Z` form of
`Cattrace.Bicategory.Monoidal.SyllepsisUnitUnit` (`syllepsis_unit_unit`, the instance `Z = I`): the syllepsis
`ν_{I,Z} : b_{I,Z} ⊙ b_{Z,I} ≅ U_{I⊗Z}` is the composite of the two unit cells of the braiding, `b_{I,Z} ◁ ζ_Z`
turning `b_{Z,I} ⊙ L_Z` into `R_Z`, then `u_Z` turning `b_{I,Z} ⊙ R_Z` into `L_Z`; whiskered by `L_Z` this is
`ν_{I,Z} ▷ L_Z`. Statement text and docstring: G3's draft `lean/.sandbox/G3/SlotUnitForms/UnitCoherenceInputs.lean`
(`syllepsis_unit_left`, 2026-10-26), reproduced here with the same name, namespace and statement; the instance is
`SymmetricMonoidalBicategory B` (G3's draft: `SyllepticMonoidalBicategoryStruct B`): the citable context of the coherence
theorem and of the consumer, and the sound one — without the sylleptic axioms the claim can fail (twist `ν` by a nontrivial
invertible modification of the identity transformation of `⊗`; the two sides then differ by the twist whiskered by `L_Z`).

**Footprint.** The proof is a `sorry`: the claim is a coherence input of the same class as `syllepsis_unit_unit`
(no axiom of Stay's sylleptic or symmetric monoidal bicategory states a unit law for `ν`; it holds in the free
symmetric monoidal bicategory by Gurski–Osorno, `gurski_osorno_cor_coherenceset`). It does NOT follow from
`syllepsis_unit_unit` by the naturalities `syllepsis_naturality`, `braidUnitZeta_naturality`, `braidUnitU_naturality`:
these transport the cells along a 1-cell `S : I ⟶ Z` and give only the form whiskered by `(U_I ⊗ S)` (the form the
Ξ-stretch squares consume), never the unwhiskered statement for an arbitrary `Z` (there need be no 1-cell `I ⟶ Z`).
Consumer: the hand-stage rung `hsGen_jumpTopSource` (G4's family (B), (3)), where the strand `X = W₁ ⊗ W₂` is
arbitrary: the hand's syllepsis-free jump `top_insert_cross S X` (`braidUnitInvU X`, `braidNat S (𝟙 X)`) equals
the engine's `jumpUnderCell X S` (`syllepsis X Z`, `braidNat (𝟙 X) S`, `braidUnitInvZeta X`) exactly when
`ν_{X,I}` is the composite of `u_X` and `ζ_X`, which is this statement at `Z := X` read through the symmetry axiom
`syllepsis_symmetry X I`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory

section SyllepsisUnit

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

open SyllepticMonoidalBicategory

/-- **The syllepsis at the unit, general strand** (DAG node `lem_syllepsis_unit_left`; G3's draft statement): the
syllepsis `ν_{I,Z} : b_{I,Z} ⊙ b_{Z,I} ≅ U_{I⊗Z}` (`syllepsis I Z`) is the composite of the two unit cells of
the braiding: `b_{I,Z} ◁ ζ_Z` turns `b_{Z,I} ⊙ L_Z` into `R_Z`, then `u_Z` turns `b_{I,Z} ⊙ R_Z` into `L_Z`;
whiskered by `L_Z`, this is `ν_{I,Z} ▷ L_Z`. The sylleptic structure has no unit axiom for `ν`
(`SyllepticMonoidalBicategory`: Stay's two axioms against `R` and `S` only), and `braidUnitZeta_agree`,
`runitInv_iso_lunitInv_braidUnit` and the naturalities do not mention `ν`; this is the coherence of
sylleptic (symmetric) monoidal bicategories at the unit (Gurski–Osorno, coherence for symmetric monoidal
bicategories; `ν_{I,Z}` and the `u_Z, ζ_Z` composite are parallel constraint 2-cells between the same 1-cells
`b_{I,Z} ⊙ b_{Z,I} ⊙ L_Z → L_Z` with the same underlying permutation). The instance `Z = I` is
`syllepsis_unit_unit`; the general `Z` is the input of `hsGen_jumpTopSource` at the strand `W₁ ⊗ W₂`. -/
theorem syllepsis_unit_left (Z : B) :
    (α_ (braid (unitObj B) Z) (braid Z (unitObj B)) (lunit Z)).hom ≫
        braid (unitObj B) Z ◁ braidUnitZeta Z ≫ braidUnitU Z =
      (syllepsis (unitObj B) Z).hom ▷ lunit Z ≫ (λ_ (lunit Z)).hom := by
  have : Bicategory.Strict B := MonoidalBicategory.strict
  apply IsCast.ext
  · exact IsCast.comp (IsCastIso.associator _ _ _)
      (IsCast.comp (IsCast.whiskerLeft _ (isCast_braidUnitZetaIso Z)) (isCast_braidUnitUIso Z))
  · exact IsCast.comp (IsCast.whiskerRight (SyllepticMonoidalBicategory.isCast_syllepsis _ Z) _) (IsCastIso.leftUnitor _)

end SyllepsisUnit

end BraidedMonoidalBicategory
end Cattrace
