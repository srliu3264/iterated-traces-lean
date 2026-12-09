import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Struct

/-!
# The pseudonaturality of the braiding at a unitor, and `u` at a tensor, over a WEAK braided monoidal bicategory — STATEMENTS ONLY

Two named PROPOSITIONS and the two split chains they speak of; this module holds no theorem and no `sorry`, and nothing is used from
the propositions here. They are the statements of the nodes `lem_braiding_naturality_runit_weak` ((Ξ₁) `BraidNatRunitWeak`) and
`lem_braiding_unit_u_tensor_weak` ((Ξ₂) `BraidUnitUTensorWeak`), owner group G3 (typed by SHEAF G4 hand S1U, 2026-12-02).

**The class.** The propositions are typed over `BraidedMonoidalBicategoryHexStructWeak` (the braiding with its two hexagon
modifications and their modification axioms, no further axiom) so that customers in every weak class can take them as hypotheses.
They are NOT theorems of that class: rescaling `hexagonS` alone by a natural scalar keeps the structure valid and moves the split
chain of the first (G3 hand KT, 2026-12-02, by hand; a kernel-checked counter-model is in preparation). The theorems bind
`BraidedMonoidalBicategoryWeak`, the class with the shuffle axioms: by G3's fit note the first comes from a bridge from `shuffle_3_1`,
the second from `shuffle_2_2`. The instance of the first at `X = I` is formal (G3's `braidNat_runit_unit_weak`).

**The statements.** Both have a QUASISTRICT twin in the library that is a theorem proved by casts (so its proof gives no hint for the
weak statement); the twin's statement is the template:

* `Cattrace.BraidedMonoidalBicategory.braidNat_runit (X Z) : braidNat (runit X) (𝟙 Z) = braidNatRunitSplit X Z`
  (`Cattrace/Bicategory/Monoidal/BraidingNatRunit.lean`, node `lem_braiding_naturality_runit`);
* `Cattrace.BraidedMonoidalBicategory.braidUnitU_tensor (W₁ W₂) : braidUnitUIso (W₁ ⊗ W₂) = braidUnitUSplit W₁ W₂`
  (`Cattrace/Bicategory/Monoidal/BraidingUnitUTensor.lean`, node `lem_braiding_unit_u_tensor`).

The two split chains are the quasistrict ones LETTER FOR LETTER under the weak binder (names with the suffix `W`, so that they do not
clash with the quasistrict definitions). Every cell of the chains exists in the weak class: `middleTwoUnitor`, `rightTwoUnitor`,
`leftTwoUnitor` (fields of `MonoidalBicategoryWeak`, `Weak/Basic.lean`), `tlComp₁₂`, `tlComp₂₁`, `trComp₂₁` (`NecklaceMoves.lean`),
`rightTwoUnitorAssocInv` (`NecklaceSinkMoves.lean`), `braidUnitUIso` (`BraidingUnit.lean`), `hexSVar₁`, `hexRVar₁`
(`Weak/Braided.lean`), `varTgtFirst` (`Struct.lean`), `runitNat`.

**Customers** (direct route for the weak big square): the scalar-head unit square and the junction of the bridge (U); both take the
propositions as hypotheses at a pair of 0-cells.

Source of the statements: no document states them for Stay's definition; they hold by the coherence theorem for braided monoidal
bicategories (Gurski, *Loop spaces, and coherence for monoidal and braided monoidal bicategories*, Corollary 26 — NOT cited as a
proof: the blocked class). Their proofs, directly from Stay's axioms, belong to the modules of the two nodes, not to this one.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

noncomputable section

/-- The quasistrict `braidNatRunitSplit` under the weak binder, letter for letter: `b_{(R_X, U_Z)}` written through the unit —
`μ_{X,Z}` turns `R_X ⊗ U_Z` into `a ⊙ (U_X ⊗ L_Z)`; `U_X ⊗ u_Z⁻¹` splits `L_Z` into `b_{I,Z} ⊙ R_Z`; `ρ_{X,Z}⁻¹` (solved along `a`) turns
`U_X ⊗ R_Z` into `a• ⊙ R_{X⊗Z}`; `R_{b_{X,Z}}⁻¹` moves `R` past the crossing; `ρ_{Z,X}` splits `R_{Z⊗X}` into `a ⊙ (U_Z ⊗ R_X)`;
`Ŝ(X,I,Z)⁻¹` merges the five letters into `b_{X⊗I,Z}`. -/
def braidNatRunitSplitW (X Z : B) :
    (runit X ⊗ₘ 𝟙 Z) ≫ braid X Z ≅ braid (X ⊗ unitObj B) Z ≫ (𝟙 Z ⊗ₘ runit X) :=
  whiskerRightIso (middleTwoUnitor X Z) (braid X Z) ≪⊗≫
    whiskerLeftIso (assoc X (unitObj B) Z)
      (whiskerRightIso (tlComp₁₂ X (braidUnitUIso Z).symm) (braid X Z)) ≪⊗≫
    whiskerLeftIso (assoc X (unitObj B) Z ≫ (𝟙 X ⊗ₘ braid (unitObj B) Z))
      (whiskerRightIso (rightTwoUnitorAssocInv X Z).symm (braid X Z)) ≪⊗≫
    whiskerLeftIso (assoc X (unitObj B) Z ≫ (𝟙 X ⊗ₘ braid (unitObj B) Z) ≫ assocInv X Z (unitObj B))
      (runitNat (braid X Z)).symm ≪⊗≫
    whiskerLeftIso (assoc X (unitObj B) Z ≫ (𝟙 X ⊗ₘ braid (unitObj B) Z) ≫ assocInv X Z (unitObj B) ≫
        (braid X Z ⊗ₘ 𝟙 (unitObj B)))
      (rightTwoUnitor Z X) ≪⊗≫
    whiskerRightIso (hexSVar₁ X (unitObj B) Z).symm (𝟙 Z ⊗ₘ runit X)

/-- **(Ξ₁), the pseudonaturality of the braiding at the right unitor of its first variable, weak** (a proposition; NOT proved; the
weak twin of `braidNat_runit`): `b_{(R_X, U_Z)} = braidNatRunitSplitW X Z`, 2-cells
`(R_X ⊗ U_Z) ⊙ b_{X,Z} ⟹ b_{X⊗I,Z} ⊙ (U_Z ⊗ R_X)`. No datum; no triangle 2-cell; no syllepsis (a statement of the braided structure). -/
def BraidNatRunitWeak (X Z : B) : Prop :=
  braidNat (runit X) (𝟙 Z) = braidNatRunitSplitW X Z

/-- The quasistrict `braidUnitUSplit` under the weak binder, letter for letter: `u_{W₁⊗W₂}` written through the hexagon at the unit —
`R̂(I,W₁,W₂)` splits `b_{I,W₁⊗W₂}`; `ρ_{W₁,W₂}` (solved along `a`) turns `a• ⊙ R_{W₁⊗W₂}` into `U_{W₁} ⊗ R_{W₂}`; `U_{W₁} ⊗ u_{W₂}`;
`μ_{W₁,W₂}⁻¹`; `u_{W₁} ⊗ U_{W₂}`; `λ_{W₁,W₂}` (solved along `a`). -/
def braidUnitUSplitW (W₁ W₂ : B) :
    braid (unitObj B) (W₁ ⊗ W₂) ≫ runit (W₁ ⊗ W₂) ≅ lunit (W₁ ⊗ W₂) :=
  whiskerRightIso (hexRVar₁ (unitObj B) W₁ W₂) (runit (W₁ ⊗ W₂)) ≪⊗≫
    whiskerLeftIso (assocInv (unitObj B) W₁ W₂ ≫ (braid (unitObj B) W₁ ⊗ₘ 𝟙 W₂) ≫ assoc W₁ (unitObj B) W₂ ≫
        (𝟙 W₁ ⊗ₘ braid (unitObj B) W₂))
      (rightTwoUnitorAssocInv W₁ W₂) ≪⊗≫
    whiskerLeftIso (assocInv (unitObj B) W₁ W₂ ≫ (braid (unitObj B) W₁ ⊗ₘ 𝟙 W₂) ≫ assoc W₁ (unitObj B) W₂)
      (tlComp₂₁ W₁ (braidUnitUIso W₂)) ≪⊗≫
    whiskerLeftIso (assocInv (unitObj B) W₁ W₂ ≫ (braid (unitObj B) W₁ ⊗ₘ 𝟙 W₂)) (middleTwoUnitor W₁ W₂).symm ≪⊗≫
    whiskerLeftIso (assocInv (unitObj B) W₁ W₂) (trComp₂₁ (braidUnitUIso W₁) W₂) ≪⊗≫
    varTgtFirst (assocCounit (unitObj B) W₁ W₂) (leftTwoUnitor W₁ W₂)

/-- **(Ξ₂), the unit cell `u` of the braiding at a tensor, weak** (a proposition; NOT proved; the weak twin of `braidUnitU_tensor`):
`u_{W₁⊗W₂} = braidUnitUSplitW W₁ W₂`, 2-cells `b_{I,W₁⊗W₂} ⊙ R_{W₁⊗W₂} ⟹ L_{W₁⊗W₂}`. No datum; no triangle 2-cell; no syllepsis. -/
def BraidUnitUTensorWeak (W₁ W₂ : B) : Prop :=
  braidUnitUIso (W₁ ⊗ W₂) = braidUnitUSplitW W₁ W₂

end

end Cattrace.BraidedMonoidalBicategory
