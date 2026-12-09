import Cattrace.Paper.UmbraSquareBWeak.LeftSecondMergerOfSquares
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The centrality of the right scalar box at an identity 1-cell is the two unitors — the proof of `ScalarBoxNatUnit X s`

One theorem, proved, no `sorry` (proved by SHEAF G4 hand RF, 2026-12-02):

`TwoDualizableData.scalarBoxNatUnit (X : B) (s : I ⟶ I) : ScalarBoxNatUnit X s`.

The proposition is that of its statement module, unchanged (`Cattrace.Paper.UmbraSquareBWeak.LeftSecondMergerOfSquares`):
`(Cattrace.ScalarBox.scalarBoxNat (𝟙 X) s).hom = (ρ_ [s]_X).hom ≫ (λ_ [s]_X).inv`, where `[s]_X = R•_X ⊙ (U_X ⊗ s) ⊙ R_X` is the right scalar box
(`Cattrace.ScalarBox.scalarBox`, `Cattrace.Bicategory.Monoidal.ScalarBox`; `R` the right unitor, `R•` its adjoint inverse, `U_X` the
identity 1-cell) and `ρ_`, `λ_` are the unitors of the bicategory.

## The proof

`Cattrace.ScalarBox.scalarBoxNat g s` is the pasting of `R_g⁻¹` (`runitNat g`), the interchange of the blocks `g` and `s` (`blockInterchange g s`)
and `R•_g⁻¹` (`runitInvNaturality g`). At `g = U_X` each of the three is written through a unit swap (`unitSwapIso ι ι' g`: a box
with a unit constraint passes the 1-cell `g` by the two unitors), by three landed unit axioms: `runitNat_id'` (the unit axiom of the
pseudonaturality of `R`), `blockInterchange_id_left_eq` (the unit constraint of the tensorator), `runitInvNaturality_id_unit` (the
unit axiom of the pseudonaturality of `R•`); the box is `U_X ⊗ U_I` with its unit constraint `tensorIdIso X I`. Unit swaps compose
along a composite 1-cell (`unitSwapIso_comp`, used twice: along `R•_X ⊙ ((U_X ⊗ s) ⊙ R_X)`), and the swap of the trivial box `U_X`
past a 1-cell `g` is `λ_g ; ρ_g⁻¹` (`unitSwapIso_refl_refl`). The inverse of the composite is `ρ ; λ⁻¹`; the rest is the coherence of
the bicategory. All six landed facts are in `Cattrace.Bicategory.Monoidal.SlotRemovalSteps`.

## The class

The theorem binds `SymmetricMonoidalBicategoryWeak`, the class over which its statement module types the proposition. The cells and
the landed facts it uses are those of the monoidal structure: no braiding, no syllepsis and no cell of a duality datum occur.

## Use

`scalarBoxNatUnit` is used where a scalar box passes an identity 1-cell: in the assembly of the route (a later module),
`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSqLunitInv` and
`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScBoxSeamCoreProof`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **`Cattrace.ScalarBox.scalarBoxNat` at the identity 1-cell is the two unitors** — `ScalarBoxNatUnit X s` holds for every 0-cell `X`
and every scalar `s`. Steps: `runitNat_id'`, `blockInterchange_id_left_eq`, `runitInvNaturality_id_unit` (the three unit axioms),
`unitSwapIso_comp` twice, `unitSwapIso_refl_refl`, coherence of `B`. -/
theorem scalarBoxNatUnit (X : B) (s : unitObj B ⟶ unitObj B) : ScalarBoxNatUnit X s := by
  have h12 := unitSwapIso_comp (tensorIdIso X (unitObj B)) (tensorIdIso X (unitObj B)) (Iso.refl (𝟙 X))
    (𝟙 X ⊗ₘ s) (runit X)
  have h := unitSwapIso_comp (Iso.refl (𝟙 X)) (tensorIdIso X (unitObj B)) (Iso.refl (𝟙 X)) (runitInv X)
    ((𝟙 X ⊗ₘ s) ≫ runit X)
  rw [← h12, unitSwapIso_refl_refl] at h
  have h' := congrArg Iso.inv h
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc] at h'
  unfold ScalarBoxNatUnit Cattrace.ScalarBox.scalarBoxNat
  rw [runitNat_id', blockInterchange_id_left_eq, runitInvNaturality_id_unit]
  refine Eq.trans ?_ h'
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom]
  bicategory

end TwoDualizableData

end Cattrace
